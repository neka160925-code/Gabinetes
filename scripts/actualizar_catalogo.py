#!/usr/bin/env python3
"""
Robot de actualización automática diaria del catálogo de PCs (MXN).

Lee `productos_fuente.json`, intenta extraer el precio vigente en MXN y la
fotografía real del producto desde `url_tienda` (og:price:amount, JSON-LD,
etiquetas HTML y og:image).

Si `url_tienda` es una URL de búsqueda o no devuelve fotografía válida, busca
automáticamente la foto real del hardware por su nombre exacto en buscadores
públicos de hardware y APIs abiertas (Cyberpuerta, DDTech, Wikimedia Commons,
Openverse), conservando además en caché las URLs válidas ya guardadas en
`catalogo.json` para no repetir consultas innecesarias.

Si la tienda bloquea, no devuelve precio válido o el producto aparece agotado,
aplica automáticamente `precio_respaldo` para nunca generar precios en cero.
"""

from __future__ import annotations

import json
import math
import re
import time
import unicodedata
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Optional
from urllib.parse import quote_plus, urljoin, urlparse
from zoneinfo import ZoneInfo

import requests
from bs4 import BeautifulSoup

ROOT_DIR = Path(__file__).resolve().parent.parent
FUENTE_PATH = ROOT_DIR / "productos_fuente.json"
SALIDA_PATH = ROOT_DIR / "catalogo.json"

REQUEST_TIMEOUT_SEC = 15
DELAY_BETWEEN_REQUESTS_SEC = 0.6

BROWSER_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/webp,*/*;q=0.8",
    "Accept-Language": "es-MX,es;q=0.9,en-US;q=0.8,en;q=0.7",
    "Cache-Control": "no-cache",
    "DNT": "1",
    "Upgrade-Insecure-Requests": "1",
}

API_BOT_HEADERS = {
    "User-Agent": "SoporteGLCatalogBot/1.0 (+https://github.com/soportegl; contacto@soportegl.mx)",
    "Accept": "application/json",
}

MIN_VALID_PRICE_MXN = 150.0
MAX_VALID_PRICE_MXN = 250000.0

INVALID_IMAGE_TOKENS = (
    "placeholder",
    "no-image",
    "noimage",
    "default-product",
    "social-media",
    "facebook",
    "instagram",
    "tiktok",
    "twitter",
    "discord",
    "appstore",
    "googleplay",
    "favicon",
    "sprite",
    "/brands/",
    "logo.png",
    "logo.svg",
)

STOPWORDS_ES = {
    "de", "del", "la", "el", "los", "las", "con", "sin", "para", "por", "en",
    "y", "o", "a", "ej", "nucleos", "hilos", "est", "caja", "incluido",
    "gamer", "gaming", "oficina", "office", "alambrado", "alambrico",
    "inalambrico", "completo", "ligero", "ultraligero", "curvo", "pro",
}

CATEGORY_HINTS: dict[str, tuple[str, ...]] = {
    "CPU": ("procesador", "ryzen", "core", "core ultra", "cpu", "intel", "amd", "am5", "lga1851"),
    "Tarjeta Madre": ("tarjeta madre", "motherboard", "b550", "b650", "x870", "b760", "b860", "z890", "socket", "lga1851"),
    "RAM": ("memoria", "ram", "ddr4", "ddr5", "dimm", "kit"),
    "GPU": ("tarjeta de video", "grafica", "geforce", "radeon", "rtx", "rx"),
    "Almacenamiento": ("ssd", "nvme", "m.2", "estado solido", "pcie"),
    "Fuente": ("fuente de poder", "psu", "80 plus", "watts", "modular"),
    "Gabinete": ("gabinete", "case", "torre", "mid-tower", "atx", "micro-atx"),
    "Enfriamiento": ("disipador", "enfriamiento", "cooler", "liquido", "aio", "ventilador"),
    "Monitor": ("monitor", "pantalla", "ips", "va", "hz", "fhd", "qhd", "wqhd"),
    "Teclado": ("teclado", "keyboard", "mecanico", "switch", "tkl", "combo"),
    "Mouse": ("mouse", "raton", "inalambrico", "optico", "dpi"),
}

CATEGORY_NEGATIVE_TOKENS: dict[str, tuple[str, ...]] = {
    "CPU": ("computadora", "pc gamer", "pc armada", "laptop", "notebook", "mini pc", "all in one"),
    "Tarjeta Madre": ("computadora", "pc gamer", "laptop", "funda", "cable"),
    "RAM": ("computadora", "pc gamer", "laptop", "so-dimm", "sodimm", "usb"),
    "GPU": (
        "computadora", "pc gamer", "laptop", "notebook", "soporte", "riser", "cable",
        "procesador", "ryzen", "cpu", "threadripper", "athlon", "core i", "core ultra",
        "pentium", "celeron", "tarjeta madre", "motherboard", "b550", "b650", "b760",
        "x670", "memoria ram", "socket am4", "socket am5", "lga1700",
    ),
    "Almacenamiento": ("computadora", "laptop", "adaptador", "carcasa", "enclosure", "case externo"),
    "Fuente": ("computadora", "regulador", "no-break", "ups", "cable", "eliminador", "cargador"),
    "Gabinete": ("computadora", "pc gamer", "armada", "ventilador", "kit de ventiladores"),
    "Enfriamiento": ("pasta termica", "pad termico", "computadora", "laptop", "base enfriadora"),
    "Monitor": ("brazo", "soporte", "cable", "protector", "filtro", "computadora", "all in one"),
    "Teclado": ("keycaps", "teclas", "reposamunecas", "switch suelto", "funda", "sticker"),
    "Mouse": ("mousepad", "tapete", "pad", "skates", "grip", "bungee", "funda"),
}


def strip_accents(text: str) -> str:
    nfkd = unicodedata.normalize("NFKD", text or "")
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))


def tokenize_text(text: str) -> set[str]:
    clean = strip_accents(text).lower()
    raw_tokens = re.findall(r"[a-z0-9]+(?:[.-][a-z0-9]+)*", clean)
    return {t for t in raw_tokens if len(t) >= 2 and t not in STOPWORDS_ES}


def is_valid_image_url(raw_url: Any) -> bool:
    """Valida que la URL sea una imagen http/https usable y no un ícono/logo."""
    if not raw_url:
        return False
    url = str(raw_url).strip()
    if not url or url.lower().startswith("data:"):
        return False
    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https") or not parsed.netloc:
        return False
    lower = url.lower()
    if any(bad in lower for bad in INVALID_IMAGE_TOKENS):
        return False
    if lower.endswith(".svg") or ".svg?" in lower:
        return False
    return True


def parse_price_mxn(raw_value: Any) -> Optional[float]:
    """Convierte cadenas de precio en MXN (ej. '$3,890.00' o '3890') a float válido."""
    if raw_value is None:
        return None
    if isinstance(raw_value, (int, float)):
        val = float(raw_value)
        if math.isfinite(val) and MIN_VALID_PRICE_MXN <= val <= MAX_VALID_PRICE_MXN:
            return round(val, 2)
        return None

    text = str(raw_value).strip()
    if not text:
        return None

    match = re.search(r"(\d{1,3}(?:[.,]\d{3})+(?:[.,]\d{1,2})?|\d+(?:[.,]\d{1,2})?)", text)
    if not match:
        return None

    num_str = match.group(1)

    if "," in num_str and "." in num_str:
        if num_str.rfind(",") > num_str.rfind("."):
            num_str = num_str.replace(".", "").replace(",", ".")
        else:
            num_str = num_str.replace(",", "")
    elif "," in num_str:
        parts = num_str.split(",")
        if len(parts[-1]) == 2:
            num_str = "".join(parts[:-1]) + "." + parts[-1]
        else:
            num_str = num_str.replace(",", "")

    try:
        val = float(num_str)
    except ValueError:
        return None

    if math.isfinite(val) and MIN_VALID_PRICE_MXN <= val <= MAX_VALID_PRICE_MXN:
        return round(val, 2)
    return None


def is_out_of_stock_availability(availability_value: Any) -> bool:
    """Detecta disponibilidad agotada en esquemas JSON-LD / Schema.org."""
    text = str(availability_value or "").lower()
    return any(
        token in text
        for token in ("outofstock", "soldout", "discontinued", "agotado")
    )


def extract_price_from_meta(soup: BeautifulSoup) -> Optional[float]:
    """1) Intenta leer og:price:amount, product:price:amount o meta[itemprop='price']."""
    meta_selectors = [
        ("meta", {"property": "og:price:amount"}),
        ("meta", {"property": "product:price:amount"}),
        ("meta", {"name": "og:price:amount"}),
        ("meta", {"name": "product:price:amount"}),
        ("meta", {"itemprop": "price"}),
        ("meta", {"name": "twitter:data1"}),
    ]

    for tag_name, attrs in meta_selectors:
        tag = soup.find(tag_name, attrs=attrs)
        if tag and tag.get("content"):
            price = parse_price_mxn(tag.get("content"))
            if price:
                return price
    return None


def _extract_from_offer_obj(offer: Any) -> Optional[float]:
    if isinstance(offer, list):
        for entry in offer:
            price = _extract_from_offer_obj(entry)
            if price:
                return price
        return None

    if not isinstance(offer, dict):
        return None

    if is_out_of_stock_availability(offer.get("availability")):
        return None

    for key in ("price", "lowPrice", "highPrice"):
        if key in offer:
            price = parse_price_mxn(offer.get(key))
            if price:
                return price

    price_spec = offer.get("priceSpecification")
    if isinstance(price_spec, dict):
        return parse_price_mxn(price_spec.get("price"))
    if isinstance(price_spec, list):
        for spec in price_spec:
            if isinstance(spec, dict):
                price = parse_price_mxn(spec.get("price"))
                if price:
                    return price
    return None


def _walk_jsonld(node: Any) -> Optional[float]:
    if isinstance(node, list):
        for item in node:
            price = _walk_jsonld(item)
            if price:
                return price
        return None

    if not isinstance(node, dict):
        return None

    if "offers" in node:
        price = _extract_from_offer_obj(node.get("offers"))
        if price:
            return price

    if node.get("@type") in ("Offer", "AggregateOffer"):
        price = _extract_from_offer_obj(node)
        if price:
            return price

    if "@graph" in node:
        price = _walk_jsonld(node.get("@graph"))
        if price:
            return price

    return None


def extract_price_from_jsonld(soup: BeautifulSoup) -> Optional[float]:
    """2) Intenta leer JSON-LD offers.price."""
    scripts = soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)})
    for script in scripts:
        raw = script.string or script.get_text()
        if not raw or not raw.strip():
            continue
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            continue
        price = _walk_jsonld(data)
        if price:
            return price
    return None


def extract_price_from_html_tags(soup: BeautifulSoup) -> Optional[float]:
    """3) Intenta leer etiquetas HTML estándar de precio en tiendas MX."""
    page_availability = soup.select_one("#availability")
    if page_availability:
        avail_text = page_availability.get_text(" ", strip=True).lower()
        if any(phrase in avail_text for phrase in ("no disponible", "agotado", "currently unavailable")):
            return None

    css_selectors = [
        "[itemprop='price']",
        "#corePrice_feature_div .a-price .a-offscreen",
        "#corePriceDisplay_desktop_feature_div .a-price .a-offscreen",
        ".andes-money-amount__fraction",
        ".price-current",
        ".product-price",
        ".woocommerce-Price-amount",
        "[data-price]",
    ]

    for selector in css_selectors:
        element = soup.select_one(selector)
        if not element:
            continue
        candidate = (
            element.get("content")
            or element.get("data-price")
            or element.get_text(" ", strip=True)
        )
        price = parse_price_mxn(candidate)
        if price:
            return price
    return None


def _normalize_image_url(raw_url: Any, base_url: str) -> Optional[str]:
    """Normaliza y valida una URL de imagen http/https."""
    if not raw_url:
        return None
    candidate = str(raw_url).strip()
    if not candidate or candidate.lower().startswith("data:"):
        return None
    resolved = urljoin(base_url, candidate)
    if is_valid_image_url(resolved):
        return resolved
    return None


def extract_image_from_meta(soup: BeautifulSoup, base_url: str) -> Optional[str]:
    """1) Intenta extraer la imagen principal desde og:image / twitter:image."""
    meta_selectors = [
        ("meta", {"property": "og:image:secure_url"}),
        ("meta", {"property": "og:image"}),
        ("meta", {"name": "og:image"}),
        ("meta", {"name": "twitter:image"}),
        ("meta", {"property": "twitter:image"}),
        ("link", {"rel": "image_src"}),
    ]
    for tag_name, attrs in meta_selectors:
        tag = soup.find(tag_name, attrs=attrs)
        if not tag:
            continue
        raw = tag.get("content") or tag.get("href")
        img = _normalize_image_url(raw, base_url)
        if img:
            return img
    return None


def _extract_image_value(image_field: Any, base_url: str) -> Optional[str]:
    if isinstance(image_field, str):
        return _normalize_image_url(image_field, base_url)
    if isinstance(image_field, list):
        for entry in image_field:
            img = _extract_image_value(entry, base_url)
            if img:
                return img
        return None
    if isinstance(image_field, dict):
        for key in ("url", "contentUrl", "@id"):
            if key in image_field:
                img = _normalize_image_url(image_field.get(key), base_url)
                if img:
                    return img
    return None


def _walk_jsonld_image(node: Any, base_url: str) -> Optional[str]:
    if isinstance(node, list):
        for item in node:
            img = _walk_jsonld_image(item, base_url)
            if img:
                return img
        return None

    if not isinstance(node, dict):
        return None

    if "image" in node:
        img = _extract_image_value(node.get("image"), base_url)
        if img:
            return img

    if "@graph" in node:
        img = _walk_jsonld_image(node.get("@graph"), base_url)
        if img:
            return img

    return None


def extract_image_from_jsonld(soup: BeautifulSoup, base_url: str) -> Optional[str]:
    """2) Intenta extraer la propiedad image dentro de bloques JSON-LD."""
    scripts = soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)})
    for script in scripts:
        raw = script.string or script.get_text()
        if not raw or not raw.strip():
            continue
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            continue
        img = _walk_jsonld_image(data, base_url)
        if img:
            return img
    return None


def extract_image_from_product_dom(soup: BeautifulSoup, base_url: str) -> Optional[str]:
    """3) Intenta extraer la imagen principal de producto en etiquetas <img> estándar."""
    img_selectors = [
        "#landingImage",
        "#imgBlkFront",
        "img[itemprop='image']",
        ".product-gallery img",
        ".product-image img",
        ".woocommerce-product-gallery__image img",
        "main img[src*='product']",
    ]
    for selector in img_selectors:
        el = soup.select_one(selector)
        if not el:
            continue
        raw = el.get("data-old-hires") or el.get("data-src") or el.get("src")
        img = _normalize_image_url(raw, base_url)
        if img:
            return img
    return None


def is_search_url(url: str) -> bool:
    """Determina si url_tienda es una página de resultados de búsqueda y no ficha directa."""
    parsed = urlparse(url)
    path_lower = parsed.path.rstrip("/").lower()
    query_lower = parsed.query.lower()
    if path_lower == "/s" and "k=" in query_lower:
        return True
    if any(token in path_lower for token in ("/buscar", "/search")):
        return True
    if "cl=search" in query_lower or "searchparam=" in query_lower:
        return True
    return False


def fetch_store_metadata(
    session: requests.Session,
    url_tienda: str,
    need_image: bool = True,
) -> tuple[Optional[float], Optional[str]]:
    """Descarga url_tienda si es una ficha directa y extrae (precio_mxn, imagen_url)."""
    url = str(url_tienda or "").strip()
    if not url:
        return None, None

    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https"):
        return None, None

    # Las URLs de búsqueda no corresponden a una ficha individual de producto
    if is_search_url(url):
        return None, None

    try:
        response = session.get(url, headers=BROWSER_HEADERS, timeout=REQUEST_TIMEOUT_SEC)
        if response.status_code != 200 or not response.text:
            return None, None
    except requests.RequestException:
        return None, None

    soup = BeautifulSoup(response.text, "html.parser")
    final_url = response.url or url

    extracted_price: Optional[float] = None
    for extractor in (
        extract_price_from_meta,
        extract_price_from_jsonld,
        extract_price_from_html_tags,
    ):
        extracted_price = extractor(soup)
        if extracted_price is not None:
            break

    extracted_image: Optional[str] = None
    if need_image:
        extracted_image = (
            extract_image_from_meta(soup, final_url)
            or extract_image_from_jsonld(soup, final_url)
            or extract_image_from_product_dom(soup, final_url)
        )

    return extracted_price, extracted_image


# =============================================================================
# BUSCADOR AUTOMÁTICO DE FOTOGRAFÍAS REALES DE HARDWARE
# =============================================================================
def build_clean_search_queries(item: dict[str, Any]) -> list[str]:
    """Construye consultas ordenadas desde el modelo exacto hacia una consulta limpia."""
    nombre = str(item.get("nombre") or "").strip()
    marca = str(item.get("marca") or "").strip()
    categoria = str(item.get("categoria") or "").strip()
    es_incluido = bool(item.get("es_incluido"))

    if es_incluido and "wraith" in nombre.lower():
        return ["AMD Wraith Stealth", "Disipador AMD Wraith"]

    queries: list[str] = []

    # Extraer pista entre paréntesis si trae modelo real (ej. "(ej. ASUS TUF / MSI G24)" o "(Logitech G305 / Attack Shark)")
    paren_match = re.search(r"\(([^)]+)\)", nombre)
    base_no_parens = re.sub(r"\s*\([^)]*\)", "", nombre).strip()

    # Limpiar textos genéricos en paréntesis de especificaciones (ej. "6 Núcleos / 12 Hilos")
    if base_no_parens:
        clean_primary = re.sub(r"\s+/\s+", " ", base_no_parens)
        clean_primary = re.sub(r"\s+", " ", clean_primary).strip()
        if categoria == "GPU" and not clean_primary.lower().startswith("tarjeta de video"):
            queries.append(f"Tarjeta de video {clean_primary}")
        queries.append(clean_primary)

    if paren_match:
        inner = paren_match.group(1)
        inner_clean = re.sub(r"^(?:ej\.?\s*)", "", inner, flags=re.I).strip()
        if any(brand_hint in inner_clean.lower() for brand_hint in ("asus", "msi", "hyperx", "logitech", "razer", "wraith")):
            first_example = re.split(r"[/,]", inner_clean)[0].strip()
            if first_example:
                prefix = categoria if categoria in ("Monitor", "Teclado", "Mouse") else ""
                candidate_q = f"{prefix} {first_example}".strip()
                if candidate_q not in queries:
                    queries.insert(0, candidate_q)

    # Segunda consulta compacta con marca + primeras palabras clave
    words = base_no_parens.split()
    if len(words) > 4:
        compact = " ".join(words[:4])
        if compact not in queries:
            queries.append(compact)

    # Tercera consulta con marca + categoría para periféricos o piezas genéricas
    if marca and marca.lower() not in ("otras", "amd / intel"):
        cat_word = categoria if categoria not in ("CPU", "GPU", "RAM") else ""
        fallback_q = f"{cat_word} {marca} {' '.join(words[:3])}".strip()
        fallback_q = re.sub(r"\s+", " ", fallback_q)
        if fallback_q not in queries:
            queries.append(fallback_q)

    return [q for q in queries if q]


def _score_candidate_title(
    candidate_title: str,
    target_name: str,
    categoria: str,
    marca: str,
) -> float:
    """Puntúa qué tan bien coincide un resultado encontrado con el componente buscado."""
    cand_norm = strip_accents(candidate_title).lower()
    target_norm = strip_accents(target_name).lower()
    cand_tokens = tokenize_text(candidate_title)
    target_tokens = tokenize_text(target_name)

    # Penalizar fuertemente resultados de otra categoría (ej. PC armada, procesador o accesorio)
    negatives = CATEGORY_NEGATIVE_TOKENS.get(categoria, ())
    if any(neg in cand_norm for neg in negatives):
        return -100.0

    # Excluir explícitamente "Core Ultra" (caja negra / LGA1851) al buscar Intel Core i5-12400F, i5-14400F o Core i3/i5/i7/i9 clásicos
    if categoria == "CPU" and "ultra" not in target_norm:
        if (
            "i5-12400f" in target_norm
            or "i5-14400f" in target_norm
            or "12400f" in target_norm
            or "14400f" in target_norm
            or re.search(r"\bcore\s+i[3579]\b", target_norm)
        ):
            if "core ultra" in cand_norm or "ultra " in cand_norm or "lga1851" in cand_norm or "lga 1851" in cand_norm:
                return -100.0
        if "12400" in target_norm and "12400" not in cand_norm:
            return -100.0
        if "14400" in target_norm and "14400" not in cand_norm:
            return -100.0

    # Para GPU exigir indicador explícito de tarjeta gráfica (evitar APUs con "Radeon Graphics")
    if categoria == "GPU":
        gpu_markers = ("tarjeta de video", "grafica", "geforce", "rtx", "gtx", "radeon rx", "rx ", "gddr", "video card", "gpu")
        if not any(marker in cand_norm for marker in gpu_markers):
            return -100.0

    score = 0.0

    # Coincidencia de tokens del nombre objetivo (los alfanuméricos tipo "7600x", "b650m", "rm750e" pesan mucho más)
    for tok in target_tokens:
        has_digits = any(ch.isdigit() for ch in tok)
        weight = 5.0 if has_digits else 2.0
        if tok in cand_tokens:
            score += weight
        elif has_digits and tok in cand_norm:
            score += weight * 0.7

    # Bonus por marca
    marca_clean = strip_accents(marca).lower().strip()
    if marca_clean and marca_clean not in ("otras", "amd / intel") and marca_clean in cand_norm:
        score += 3.0

    # Bonus por pistas de categoría
    hints = CATEGORY_HINTS.get(categoria, ())
    if any(h in cand_norm for h in hints):
        score += 2.5

    return score


def search_image_cyberpuerta(
    session: requests.Session,
    query: str,
    target_name: str,
    categoria: str,
    marca: str,
) -> Optional[str]:
    """Busca la fotografía real de hardware en el buscador público de Cyberpuerta (JSON-LD ItemList)."""
    search_url = f"https://www.cyberpuerta.mx/index.php?cl=search&searchparam={quote_plus(query)}"
    try:
        resp = session.get(search_url, headers=BROWSER_HEADERS, timeout=REQUEST_TIMEOUT_SEC)
        if resp.status_code != 200 or not resp.text:
            return None
    except requests.RequestException:
        return None

    soup = BeautifulSoup(resp.text, "html.parser")
    candidates: list[tuple[float, str]] = []

    for script in soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)}):
        raw = script.string or script.get_text()
        if not raw or "itemListElement" not in raw:
            continue
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            continue

        blocks = data if isinstance(data, list) else [data]
        for block in blocks:
            if not isinstance(block, dict):
                continue
            elements = block.get("itemListElement")
            if not isinstance(elements, list):
                continue
            for entry in elements[:12]:
                if not isinstance(entry, dict):
                    continue
                prod = entry.get("item") if isinstance(entry.get("item"), dict) else entry
                title = str(prod.get("name") or "").strip()
                img = _extract_image_value(prod.get("image"), search_url)
                if not img:
                    continue
                # Preferir resolución XL en lugar de S/M si existe
                img = img.replace("/img/product/S/", "/img/product/XL/").replace("/img/product/M/", "/img/product/XL/")
                score = _score_candidate_title(title, target_name, categoria, marca)
                candidates.append((score, img))

    # Respaldo sobre tarjetas HTML de Cyberpuerta si no devolvió JSON-LD ItemList
    if not candidates:
        for card in soup.select(".emproduct, .productData, li.cell")[:12]:
            img_tag = card.select_one("img[src*='/img/product/'], img[data-src*='/img/product/']")
            if not img_tag:
                continue
            raw_img = img_tag.get("data-src") or img_tag.get("src")
            img = _normalize_image_url(raw_img, search_url)
            if not img:
                continue
            img = img.replace("/img/product/S/", "/img/product/XL/").replace("/img/product/M/", "/img/product/XL/")
            title_el = card.select_one(".emproduct_right_title, a[title]")
            title = str((title_el.get("title") if title_el else "") or img_tag.get("alt") or card.get_text(" ", strip=True))[:180]
            score = _score_candidate_title(title, target_name, categoria, marca)
            candidates.append((score, img))

    if not candidates:
        return None

    candidates.sort(key=lambda pair: pair[0], reverse=True)
    best_score, best_img = candidates[0]
    if best_score >= 2.0:
        return best_img
    return None


def search_image_ddtech(
    session: requests.Session,
    query: str,
    target_name: str,
    categoria: str,
    marca: str,
) -> Optional[str]:
    """Busca la fotografía real de hardware en el buscador público de DDTech México."""
    search_url = f"https://ddtech.mx/productos/buscar?q={quote_plus(query)}"
    try:
        resp = session.get(search_url, headers=BROWSER_HEADERS, timeout=REQUEST_TIMEOUT_SEC)
        if resp.status_code != 200 or not resp.text:
            return None
    except requests.RequestException:
        return None

    soup = BeautifulSoup(resp.text, "html.parser")
    candidates: list[tuple[float, str]] = []

    for card in soup.select(".product, .product-item, .item-product, article")[:12]:
        img_tag = card.find("img")
        if not img_tag:
            continue
        raw_img = img_tag.get("data-src") or img_tag.get("src")
        img = _normalize_image_url(raw_img, search_url)
        if not img:
            continue
        title = (img_tag.get("alt") or card.get_text(" ", strip=True))[:180]
        score = _score_candidate_title(title, target_name, categoria, marca)
        candidates.append((score, img))

    if candidates:
        candidates.sort(key=lambda pair: pair[0], reverse=True)
        if candidates[0][0] >= 2.0:
            return candidates[0][1]

    return extract_image_from_jsonld(soup, search_url)


def search_image_wikimedia(
    session: requests.Session,
    query: str,
) -> Optional[str]:
    """Consulta la API abierta de Wikimedia Commons para obtener una foto de hardware."""
    api_url = (
        "https://commons.wikimedia.org/w/api.php"
        f"?action=query&generator=search&gsrnamespace=6&gsrsearch={quote_plus(query)}"
        "&gsrlimit=5&prop=imageinfo&iiprop=url|mime|size&iiurlwidth=640&format=json"
    )
    try:
        resp = session.get(api_url, headers=API_BOT_HEADERS, timeout=REQUEST_TIMEOUT_SEC)
        if resp.status_code != 200:
            return None
        data = resp.json()
    except (requests.RequestException, ValueError):
        return None

    pages = (data.get("query") or {}).get("pages") or {}
    for page in pages.values():
        infos = page.get("imageinfo") or []
        if not infos:
            continue
        info = infos[0]
        mime = str(info.get("mime") or "").lower()
        if mime not in ("image/jpeg", "image/png", "image/webp"):
            continue
        candidate = info.get("thumburl") or info.get("url")
        if is_valid_image_url(candidate):
            return str(candidate)
    return None


def search_image_openverse(
    session: requests.Session,
    query: str,
) -> Optional[str]:
    """Consulta la API abierta de Openverse como respaldo abierto para fotos de hardware."""
    api_url = f"https://api.openverse.org/v1/images/?q={quote_plus(query)}&page_size=5"
    try:
        resp = session.get(api_url, headers=API_BOT_HEADERS, timeout=REQUEST_TIMEOUT_SEC)
        if resp.status_code != 200:
            return None
        data = resp.json()
    except (requests.RequestException, ValueError):
        return None

    for result in data.get("results") or []:
        candidate = result.get("thumbnail") or result.get("url")
        if is_valid_image_url(candidate):
            return str(candidate)
    return None


def search_image_mipc(
    session: requests.Session,
    query: str,
    target_name: str,
    categoria: str,
    marca: str,
) -> Optional[str]:
    """Busca la fotografía real de hardware en el buscador público de MiPC México (Icecat)."""
    search_url = f"https://mipc.com.mx/catalogsearch/result/?q={quote_plus(query)}"
    try:
        resp = session.get(search_url, headers=BROWSER_HEADERS, timeout=REQUEST_TIMEOUT_SEC)
        if resp.status_code != 200 or not resp.text:
            return None
    except requests.RequestException:
        return None

    soup = BeautifulSoup(resp.text, "html.parser")
    candidates: list[tuple[float, str]] = []

    for anchor in soup.select("a.product-item-photo")[:12]:
        img_tag = anchor.select_one("img.product-image-photo")
        if not img_tag:
            continue
        raw_src = img_tag.get("src") or img_tag.get("srcset") or ""
        first_url = str(raw_src).split(",")[0].strip().split(" ")[0].split("?")[0]
        img = _normalize_image_url(first_url, search_url)
        if not img:
            continue
        href = str(anchor.get("href") or "")
        slug_title = urlparse(href).path.rstrip("/").split("/")[-1].replace(".html", "").replace("-", " ")
        alt_text = str(img_tag.get("alt") or "").strip()
        title = alt_text if len(alt_text) > 6 else slug_title
        score = _score_candidate_title(title, target_name, categoria, marca)
        candidates.append((score, img))

    if not candidates:
        return None

    candidates.sort(key=lambda pair: pair[0], reverse=True)
    if candidates[0][0] >= 2.0:
        return candidates[0][1]
    return None


def find_product_image_automatically(
    session: requests.Session,
    item: dict[str, Any],
) -> Optional[str]:
    """Cascada de buscadores públicos para obtener la foto real del componente."""
    target_name = str(item.get("nombre") or "").strip()
    categoria = str(item.get("categoria") or "").strip()
    marca = str(item.get("marca") or "").strip()
    queries = build_clean_search_queries(item)

    # 1. MiPC México (catálogo público de hardware en MX con fotos Icecat oficiales)
    for q in queries[:2]:
        img = search_image_mipc(session, q, target_name, categoria, marca)
        if img:
            return img
        time.sleep(0.25)

    # 2. Cyberpuerta México (catálogo de hardware en MX con fotos XL oficiales)
    for q in queries[:2]:
        img = search_image_cyberpuerta(session, q, target_name, categoria, marca)
        if img:
            return img
        time.sleep(0.4)

    # 3. DDTech México (buscador público de hardware en MX)
    if queries:
        img = search_image_ddtech(session, queries[0], target_name, categoria, marca)
        if img:
            return img

    # 4. Wikimedia Commons (API abierta)
    if queries:
        img = search_image_wikimedia(session, queries[0])
        if img:
            return img

    # 5. Openverse (API abierta de imágenes)
    if queries:
        img = search_image_openverse(session, f"{queries[0]} computer hardware")
        if img:
            return img

    return None


def load_cached_images_from_existing_catalog() -> dict[str, str]:
    """Carga las URLs de imágenes válidas encontradas en ejecuciones anteriores de catalogo.json."""
    cached: dict[str, str] = {}
    if not SALIDA_PATH.exists():
        return cached
    try:
        with SALIDA_PATH.open("r", encoding="utf-8") as fh:
            existing = json.load(fh)
        for prod in existing.get("productos") or []:
            pid = str(prod.get("id") or "").strip()
            img = str(prod.get("imagen_url") or "").strip()
            if pid and is_valid_image_url(img):
                cached[pid] = img
    except (OSError, ValueError, TypeError):
        return {}
    return cached


def build_catalog() -> dict[str, Any]:
    if not FUENTE_PATH.exists():
        raise FileNotFoundError(f"No se encontró el archivo fuente: {FUENTE_PATH}")

    with FUENTE_PATH.open("r", encoding="utf-8") as fh:
        source_products = json.load(fh)

    if not isinstance(source_products, list):
        raise ValueError("productos_fuente.json debe contener una lista JSON de componentes.")

    cached_images = load_cached_images_from_existing_catalog()

    session = requests.Session()
    processed_products: list[dict[str, Any]] = []
    scraped_count = 0
    fallback_count = 0
    images_cached_count = 0
    images_extracted_count = 0
    images_searched_count = 0

    for idx, item in enumerate(source_products):
        prod_id = str(item.get("id") or f"item-{idx + 1}").strip()
        es_incluido = bool(item.get("es_incluido"))
        precio_respaldo = float(item.get("precio_respaldo") or 0)
        if precio_respaldo < 0 or (precio_respaldo == 0 and not es_incluido):
            raise ValueError(
                f"El producto '{prod_id}' tiene un precio_respaldo inválido (<= 0)."
            )

        margen_porcentaje = float(item.get("margen_porcentaje") or 0)
        url_tienda = str(item.get("url_tienda") or "").strip()
        url_afiliado = str(item.get("url_afiliado") or url_tienda).strip()
        manual_imagen_url = str(item.get("imagen_url") or "").strip()
        cached_imagen_url = cached_images.get(prod_id, "")
        marca = str(item.get("marca") or "").strip()
        gama = str(item.get("gama") or "").strip().lower()

        has_known_image = is_valid_image_url(manual_imagen_url) or is_valid_image_url(cached_imagen_url)

        if es_incluido and precio_respaldo == 0:
            live_price, scraped_image = None, None
            precio_base = 0.0
            precio_final = 0
            fuente_precio = "incluido"
            fallback_count += 1
        else:
            live_price, scraped_image = fetch_store_metadata(
                session, url_tienda, need_image=(not has_known_image)
            )

            if live_price is not None and live_price > 0:
                precio_base = live_price
                fuente_precio = "tienda"
                scraped_count += 1
            else:
                precio_base = precio_respaldo
                fuente_precio = "respaldo"
                fallback_count += 1

            precio_final = int(round(precio_base * (1.0 + margen_porcentaje / 100.0)))
            if precio_final <= 0:
                precio_base = precio_respaldo
                precio_final = max(1, int(round(precio_respaldo * (1.0 + margen_porcentaje / 100.0))))
                fuente_precio = "respaldo"

        # Resolución priorizada de fotografía real del producto:
        # 1) Manual en productos_fuente.json
        # 2) Caché previa en catalogo.json
        # 3) Extraída directamente de url_tienda (og:image / JSON-LD / DOM)
        # 4) Buscador público automático por nombre exacto (Cyberpuerta / DDTech / Wikimedia / Openverse)
        searched_image: Optional[str] = None
        if is_valid_image_url(manual_imagen_url):
            imagen_url_final = manual_imagen_url
        elif is_valid_image_url(cached_imagen_url):
            imagen_url_final = cached_imagen_url
            images_cached_count += 1
        elif is_valid_image_url(scraped_image):
            imagen_url_final = str(scraped_image)
            images_extracted_count += 1
        else:
            searched_image = find_product_image_automatically(session, item)
            if is_valid_image_url(searched_image):
                imagen_url_final = str(searched_image)
                images_searched_count += 1
            else:
                imagen_url_final = ""

        raw_dias = item.get("dias_envio_proveedor")
        try:
            dias_envio = int(raw_dias) if raw_dias is not None and int(raw_dias) > 0 else 3
        except (TypeError, ValueError):
            dias_envio = 3

        product_entry: dict[str, Any] = {
            "id": prod_id,
            "categoria": str(item.get("categoria") or "").strip(),
            "nombre": str(item.get("nombre") or "").strip(),
            "marca": marca,
            "gama": gama,
            "socket": str(item.get("socket") or "N/A").strip(),
            "ram_tipo": str(item.get("ram_tipo") or "N/A").strip(),
            "watts": int(round(float(item.get("watts") or 0))),
            "dias_envio_proveedor": dias_envio,
            "precio_base": round(precio_base, 2),
            "precio_respaldo": round(precio_respaldo, 2),
            "margen_porcentaje": margen_porcentaje,
            "precio_final": precio_final,
            "fuente_precio": fuente_precio,
            "url_tienda": url_tienda,
            "url_afiliado": url_afiliado,
            "imagen_url": imagen_url_final,
        }
        if es_incluido:
            product_entry["es_incluido"] = True

        processed_products.append(product_entry)

        if (live_price is not None) or (scraped_image is not None) or (searched_image is not None):
            time.sleep(DELAY_BETWEEN_REQUESTS_SEC)

    now_utc = datetime.now(timezone.utc)
    now_cdmx = now_utc.astimezone(ZoneInfo("America/Mexico_City"))
    fecha_legible = now_cdmx.strftime("%d/%m/%Y %H:%M hrs (CDMX)")

    total_con_foto = sum(1 for p in processed_products if is_valid_image_url(p.get("imagen_url")))

    return {
        "actualizado_iso": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "fecha_actualizacion": fecha_legible,
        "moneda": "MXN",
        "resumen": {
            "total_productos": len(processed_products),
            "actualizados_desde_tienda": scraped_count,
            "con_precio_respaldo": fallback_count,
            "imagenes_con_foto": total_con_foto,
            "imagenes_desde_cache": images_cached_count,
            "imagenes_extraidas": images_extracted_count,
            "imagenes_buscadas": images_searched_count,
        },
        "productos": processed_products,
    }


def main() -> None:
    catalog = build_catalog()
    with SALIDA_PATH.open("w", encoding="utf-8") as fh:
        json.dump(catalog, fh, ensure_ascii=False, indent=2)
        fh.write("\n")

    resumen = catalog["resumen"]
    print(
        f"catalogo.json generado correctamente ({resumen['total_productos']} productos | "
        f"tienda: {resumen['actualizados_desde_tienda']} | respaldo: {resumen['con_precio_respaldo']} | "
        f"fotos reales: {resumen['imagenes_con_foto']}/{resumen['total_productos']} "
        f"[caché: {resumen['imagenes_desde_cache']}, og:image: {resumen['imagenes_extraidas']}, "
        f"buscador: {resumen['imagenes_buscadas']}]) — {catalog['fecha_actualizacion']}"
    )


if __name__ == "__main__":
    main()
