#!/usr/bin/env python3
"""
Robot de actualización automática diaria de precios y stock para SoporteGL (MXN).

Flujo:
1. Lee cada producto desde `catalogo.json` (si no existe, inicializa desde
   `productos_fuente.json`).
2. Consulta la URL de proveedor del componente (DDTech / Cyberpuerta) con
   encabezados reales de navegador (`User-Agent`, `Accept-Language: es-MX`, etc.).
   - Si el producto tiene una URL directa de ficha (`url_proveedor`, `url_ddtech`,
     `url_cyberpuerta` o `url_tienda` de ficha directa), consulta esa página primero.
   - Si no tiene ficha directa o no devolvió datos, busca el modelo exacto
     (limpiando paréntesis técnicos) en Cyberpuerta y DDTech México, validando
     coincidencia de modelo/categoría y rango razonable de precio.
3. Extrae el precio vigente en MXN (`precio_costo` y `precio_base`) y la
   disponibilidad (`en_stock: true/false`).
4. Si alguna tienda no responde temporalmente, bloquea la consulta o no hay
   coincidencia confiable, conserva intactos el precio y stock anteriores para
   nunca corromper el catálogo ni dejar precios en cero.
5. Guarda los cambios actualizados en `catalogo.json`.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import time
import unicodedata
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Optional
from urllib.parse import quote, quote_plus, urljoin, urlparse
from zoneinfo import ZoneInfo

import requests
from bs4 import BeautifulSoup

ROOT_DIR = Path(__file__).resolve().parent.parent
CATALOGO_PATH = ROOT_DIR / "catalogo.json"
FUENTE_PATH = ROOT_DIR / "productos_fuente.json"

REQUEST_TIMEOUT_SEC = 16
DELAY_BETWEEN_REQUESTS_SEC = 0.75

# Encabezados reales de navegador Chrome en Windows (México)
BROWSER_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/132.0.0.0 Safari/537.36"
    ),
    "Accept": (
        "text/html,application/xhtml+xml,application/xml;q=0.9,"
        "image/avif,image/webp,image/apng,*/*;q=0.8"
    ),
    "Accept-Language": "es-MX,es-419;q=0.9,es;q=0.8,en-US;q=0.7,en;q=0.6",
    "Accept-Encoding": "gzip, deflate, br",
    "Cache-Control": "no-cache",
    "Pragma": "no-cache",
    "DNT": "1",
    "Sec-CH-UA": '"Not A(Brand";v="8", "Chromium";v="132", "Google Chrome";v="132"',
    "Sec-CH-UA-Mobile": "?0",
    "Sec-CH-UA-Platform": '"Windows"',
    "Sec-Fetch-Dest": "document",
    "Sec-Fetch-Mode": "navigate",
    "Sec-Fetch-Site": "none",
    "Sec-Fetch-User": "?1",
    "Upgrade-Insecure-Requests": "1",
}

MIN_VALID_PRICE_MXN = 150.0
MAX_VALID_PRICE_MXN = 250000.0

# Banda de seguridad relativa al precio anterior para evitar precios erróneos de accesorios
MIN_PRICE_RATIO = 0.45
MAX_PRICE_RATIO = 2.25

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
    "CPU": ("procesador", "ryzen", "core", "core ultra", "cpu", "intel", "amd", "am4", "am5", "lga1700", "lga1851"),
    "Tarjeta Madre": ("tarjeta madre", "motherboard", "b550", "b650", "x870", "b760", "b860", "z890", "socket", "am4", "am5"),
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
    "CPU": ("computadora", "pc gamer", "pc armada", "laptop", "notebook", "mini pc", "all in one", "disipador", "ventilador"),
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
    "Gabinete": ("computadora", "pc gamer", "armada", "kit de ventiladores"),
    "Enfriamiento": ("pasta termica", "pad termico", "computadora", "laptop", "base enfriadora"),
    "Monitor": ("brazo", "soporte", "cable", "protector", "filtro", "computadora", "all in one"),
    "Teclado": ("keycaps", "teclas", "reposamunecas", "switch suelto", "funda", "sticker"),
    "Mouse": ("mousepad", "tapete", "pad", "skates", "grip", "bungee", "funda"),
}

OUT_OF_STOCK_PHRASES = (
    "outofstock",
    "soldout",
    "discontinued",
    "agotado",
    "sin existencias",
    "sin existencia",
    "no disponible",
    "sin stock",
    "temporalmente agotado",
    "currently unavailable",
)

IN_STOCK_PHRASES = (
    "instock",
    "en existencia",
    "disponible",
    "agregar al carrito",
    "añadir al carrito",
    "anadir al carrito",
    "comprar ahora",
    "piezas disponibles",
    "en stock",
)


def strip_accents(text: str) -> str:
    nfkd = unicodedata.normalize("NFKD", text or "")
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))


def tokenize_text(text: str) -> set[str]:
    clean = strip_accents(text).lower()
    raw_tokens = re.findall(r"[a-z0-9]+(?:[.-][a-z0-9]+)*", clean)
    return {t for t in raw_tokens if len(t) >= 2 and t not in STOPWORDS_ES}


def clean_model_name(nombre: str) -> str:
    """Elimina texto entre paréntesis para buscar el modelo exacto en tiendas."""
    cleaned = re.sub(r"\s*\([^)]*\)", "", str(nombre or ""))
    cleaned = re.sub(r"\s+/\s+", " ", cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    return cleaned


def is_valid_image_url(raw_url: Any) -> bool:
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
    """Convierte cadenas de precio MXN (ej. '$3,890.00' o '3890') a float válido."""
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


def is_price_within_sanity_band(candidate_price: float, reference_price: float) -> bool:
    """Evita sustituir precios por valores absurdos (ej. accesorios o errores de scraping)."""
    if candidate_price < MIN_VALID_PRICE_MXN or candidate_price > MAX_VALID_PRICE_MXN:
        return False
    if reference_price <= 0:
        return True
    return (reference_price * MIN_PRICE_RATIO) <= candidate_price <= (reference_price * MAX_PRICE_RATIO)


def detect_availability_from_value(value: Any) -> Optional[bool]:
    """Devuelve True si hay stock, False si está agotado o None si no es concluyente."""
    if value is None:
        return None
    norm = strip_accents(str(value)).lower()
    if any(tok in norm for tok in OUT_OF_STOCK_PHRASES):
        return False
    if any(tok in norm for tok in IN_STOCK_PHRASES):
        return True
    return None


def is_search_url(url: str) -> bool:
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


def is_amazon_url(url: str) -> bool:
    """Devuelve True si la URL pertenece a Amazon (se salta en el robot para evitar captchas)."""
    host = urlparse(str(url or "")).netloc.lower()
    return "amazon." in host or "amzn." in host


def is_supported_auto_supplier_url(url: str) -> bool:
    """Solo DDTech y Cyberpuerta se consultan de forma automática en GitHub Actions."""
    host = urlparse(str(url or "")).netloc.lower()
    return "cyberpuerta.mx" in host or "ddtech.mx" in host


def detect_supplier_name(url: str) -> str:
    host = urlparse(str(url or "")).netloc.lower()
    if "cyberpuerta" in host:
        return "Cyberpuerta"
    if "ddtech" in host:
        return "DDTech"
    return "Proveedor"


# =============================================================================
# EXTRACTORES DE PRECIO Y STOCK DESDE FICHA DIRECTA (DDTech / Cyberpuerta / Web)
# =============================================================================
def _extract_offer_price_and_stock(offer: Any) -> tuple[Optional[float], Optional[bool]]:
    if isinstance(offer, list):
        best_price: Optional[float] = None
        best_stock: Optional[bool] = None
        for entry in offer:
            p, s = _extract_offer_price_and_stock(entry)
            if p is not None and best_price is None:
                best_price = p
            if s is not None and best_stock is None:
                best_stock = s
            if best_price is not None and best_stock is not None:
                break
        return best_price, best_stock

    if not isinstance(offer, dict):
        return None, None

    stock_state = detect_availability_from_value(offer.get("availability"))

    price: Optional[float] = None
    for key in ("price", "lowPrice", "highPrice"):
        if key in offer:
            price = parse_price_mxn(offer.get(key))
            if price:
                break

    if price is None:
        price_spec = offer.get("priceSpecification")
        if isinstance(price_spec, dict):
            price = parse_price_mxn(price_spec.get("price"))
        elif isinstance(price_spec, list):
            for spec in price_spec:
                if isinstance(spec, dict):
                    price = parse_price_mxn(spec.get("price"))
                    if price:
                        break

    return price, stock_state


def _walk_jsonld_price_and_stock(node: Any) -> tuple[Optional[float], Optional[bool]]:
    if isinstance(node, list):
        for item in node:
            p, s = _walk_jsonld_price_and_stock(item)
            if p is not None or s is not None:
                return p, s
        return None, None

    if not isinstance(node, dict):
        return None, None

    if "offers" in node:
        p, s = _extract_offer_price_and_stock(node.get("offers"))
        if p is not None or s is not None:
            return p, s

    if node.get("@type") in ("Offer", "AggregateOffer"):
        p, s = _extract_offer_price_and_stock(node)
        if p is not None or s is not None:
            return p, s

    if "@graph" in node:
        return _walk_jsonld_price_and_stock(node.get("@graph"))

    return None, None


def extract_direct_page_price_and_stock(
    soup: BeautifulSoup,
    url: str,
) -> tuple[Optional[float], Optional[bool]]:
    """Extrae (precio_mxn, en_stock) de una página de ficha directa de DDTech/Cyberpuerta."""
    price: Optional[float] = None
    in_stock: Optional[bool] = None

    # 1) JSON-LD (fuente más limpia en Cyberpuerta y DDTech)
    for script in soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)}):
        raw = script.string or script.get_text()
        if not raw or not raw.strip():
            continue
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            continue
        p, s = _walk_jsonld_price_and_stock(data)
        if p is not None and price is None:
            price = p
        if s is not None and in_stock is None:
            in_stock = s
        if price is not None and in_stock is not None:
            break

    # 2) Meta tags OpenGraph / Schema.org
    if price is None:
        meta_price_selectors = [
            ("meta", {"property": "og:price:amount"}),
            ("meta", {"property": "product:price:amount"}),
            ("meta", {"name": "og:price:amount"}),
            ("meta", {"name": "product:price:amount"}),
            ("meta", {"itemprop": "price"}),
        ]
        for tag_name, attrs in meta_price_selectors:
            tag = soup.find(tag_name, attrs=attrs)
            if tag and tag.get("content"):
                p = parse_price_mxn(tag.get("content"))
                if p:
                    price = p
                    break

    if in_stock is None:
        meta_avail = (
            soup.find("meta", attrs={"property": "product:availability"})
            or soup.find("meta", attrs={"property": "og:availability"})
            or soup.find("link", attrs={"itemprop": "availability"})
            or soup.find("meta", attrs={"itemprop": "availability"})
        )
        if meta_avail:
            raw_avail = meta_avail.get("content") or meta_avail.get("href")
            in_stock = detect_availability_from_value(raw_avail)

    # 3) Selectores HTML específicos de Cyberpuerta, DDTech y tiendas MX
    if price is None:
        css_selectors = [
            ".priceText",
            ".emproduct_right_price_left .price",
            ".mainPrice",
            ".product-price .price",
            ".price-box .price",
            "[itemprop='price']",
            ".price-current",
            ".product-price",
            ".woocommerce-Price-amount",
            "[data-price]",
        ]
        for selector in css_selectors:
            el = soup.select_one(selector)
            if not el:
                continue
            candidate = el.get("content") or el.get("data-price") or el.get_text(" ", strip=True)
            p = parse_price_mxn(candidate)
            if p:
                price = p
                break

    # 4) Detección de stock en DOM de ficha
    if in_stock is None:
        stock_selectors = [
            ".emstock",
            ".stockFlag",
            ".product-stock",
            ".stock-status",
            ".availability",
            "#availability",
            ".btn-add-to-cart",
            "#toBasket",
            "button[type='submit']",
        ]
        for sel in stock_selectors:
            el = soup.select_one(sel)
            if not el:
                continue
            text = el.get_text(" ", strip=True)
            detected = detect_availability_from_value(text)
            if detected is not None:
                in_stock = detected
                break

    # Si tenemos precio válido y el proveedor es DDTech/Cyberpuerta pero no hubo marca explícita de agotado
    if price is not None and in_stock is None:
        body_snippet = strip_accents(soup.get_text(" ", strip=True)[:4000]).lower()
        if any(phrase in body_snippet for phrase in ("producto agotado", "sin existencias", "actualmente agotado")):
            in_stock = False
        else:
            in_stock = True

    return price, in_stock


def fetch_direct_supplier_url(
    session: requests.Session,
    url: str,
) -> tuple[Optional[float], Optional[bool]]:
    """Consulta una URL directa de producto (DDTech / Cyberpuerta) con headers reales."""
    clean_url = str(url or "").strip()
    if not clean_url or is_search_url(clean_url):
        return None, None
    parsed = urlparse(clean_url)
    if parsed.scheme not in ("http", "https"):
        return None, None

    try:
        headers = dict(BROWSER_HEADERS)
        headers["Referer"] = f"{parsed.scheme}://{parsed.netloc}/"
        response = session.get(clean_url, headers=headers, timeout=REQUEST_TIMEOUT_SEC)
        if response.status_code != 200 or not response.text:
            return None, None
    except requests.RequestException:
        return None, None

    soup = BeautifulSoup(response.text, "html.parser")
    return extract_direct_page_price_and_stock(soup, response.url or clean_url)


# =============================================================================
# PUNTUACIÓN Y BÚSQUEDA EN PROVEEDORES MX (CYBERPUERTA Y DDTECH)
# =============================================================================
def _score_candidate_title(
    candidate_title: str,
    target_name: str,
    categoria: str,
    marca: str,
) -> float:
    cand_norm = strip_accents(candidate_title).lower()
    target_norm = strip_accents(target_name).lower()
    cand_tokens = tokenize_text(candidate_title)
    target_tokens = tokenize_text(target_name)

    negatives = CATEGORY_NEGATIVE_TOKENS.get(categoria, ())
    if any(neg in cand_norm for neg in negatives):
        return -100.0

    # Evitar cruzar Core Ultra (LGA1851) con Core i3/i5/i7/i9 clásicos
    if categoria == "CPU" and "ultra" not in target_norm:
        if re.search(r"\bcore\s+i[3579]\b", target_norm) or "12400" in target_norm or "14400" in target_norm:
            if "core ultra" in cand_norm or "lga1851" in cand_norm or "lga 1851" in cand_norm:
                return -100.0

    # Exigir coincidencia exacta de números de modelo clave (ej. 5600x vs 5600, 5060 vs 5070)
    model_numbers = [
        tok for tok in target_tokens
        if any(ch.isdigit() for ch in tok) and len(tok) >= 3
    ]
    matched_model_nums = 0
    for mtok in model_numbers:
        if mtok in cand_tokens or re.search(rf"\b{re.escape(mtok)}\b", cand_norm):
            matched_model_nums += 1

    if model_numbers and matched_model_nums == 0:
        return -50.0

    if categoria == "GPU":
        gpu_markers = ("tarjeta de video", "grafica", "geforce", "rtx", "gtx", "radeon rx", "rx ", "gddr", "video", "gpu")
        if not any(marker in cand_norm for marker in gpu_markers):
            return -100.0

    score = 0.0
    for tok in target_tokens:
        has_digits = any(ch.isdigit() for ch in tok)
        weight = 6.0 if has_digits else 2.0
        if tok in cand_tokens:
            score += weight
        elif has_digits and re.search(rf"\b{re.escape(tok)}\b", cand_norm):
            score += weight * 0.85

    # Penalizar si el modelo buscado NO termina en X/TI/XT/SUPER pero el candidato sí (o viceversa)
    for suffix in ("5600x", "5700x", "7600x", "7700x", "9600x", "9700x", "9800x3d", "7800x3d"):
        if suffix in target_norm and suffix not in cand_norm:
            return -60.0

    marca_clean = strip_accents(marca).lower().strip()
    if marca_clean and marca_clean not in ("otras", "amd / intel", "incluido") and marca_clean in cand_norm:
        score += 3.0

    hints = CATEGORY_HINTS.get(categoria, ())
    if any(h in cand_norm for h in hints):
        score += 2.5

    return score


def search_price_and_stock_cyberpuerta(
    session: requests.Session,
    query: str,
    target_name: str,
    categoria: str,
    marca: str,
    reference_price: float,
) -> Optional[dict[str, Any]]:
    """Consulta Cyberpuerta MX y extrae mejor coincidencia de precio MXN + existencias."""
    search_url = f"https://www.cyberpuerta.mx/index.php?cl=search&searchparam={quote_plus(query)}"
    try:
        headers = dict(BROWSER_HEADERS)
        headers["Referer"] = "https://www.cyberpuerta.mx/"
        resp = session.get(search_url, headers=headers, timeout=REQUEST_TIMEOUT_SEC)
        if resp.status_code != 200 or not resp.text:
            return None
    except requests.RequestException:
        return None

    soup = BeautifulSoup(resp.text, "html.parser")
    candidates: list[tuple[float, dict[str, Any]]] = []

    # 1) JSON-LD ItemList de resultados en Cyberpuerta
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
                price, stock_state = _extract_offer_price_and_stock(prod.get("offers"))
                if price is None or not is_price_within_sanity_band(price, reference_price):
                    continue
                score = _score_candidate_title(title, target_name, categoria, marca)
                if score < 6.0:
                    continue
                prod_url = str(prod.get("url") or "").strip()
                if prod_url:
                    prod_url = urljoin(search_url, prod_url)
                candidates.append(
                    (
                        score,
                        {
                            "precio": price,
                            "en_stock": True if stock_state is None else stock_state,
                            "proveedor": "Cyberpuerta",
                            "url_proveedor": prod_url,
                        },
                    )
                )

    # 2) Tarjetas HTML de respaldo en Cyberpuerta
    if not candidates:
        for card in soup.select(".emproduct, .productData, li.cell")[:12]:
            title_el = card.select_one(".emproduct_right_title, a[title]")
            if not title_el:
                continue
            title = str(title_el.get("title") or title_el.get_text(" ", strip=True)).strip()
            price_el = card.select_one(".price, .emproduct_right_price_left .price, [itemprop='price']")
            if not price_el:
                continue
            price = parse_price_mxn(price_el.get("content") or price_el.get_text(" ", strip=True))
            if price is None or not is_price_within_sanity_band(price, reference_price):
                continue
            score = _score_candidate_title(title, target_name, categoria, marca)
            if score < 6.0:
                continue

            card_text = card.get_text(" ", strip=True)
            stock_state = detect_availability_from_value(card_text)
            href = title_el.get("href") or ""
            prod_url = urljoin(search_url, str(href)) if href else ""
            candidates.append(
                (
                    score,
                    {
                        "precio": price,
                        "en_stock": True if stock_state is None else stock_state,
                        "proveedor": "Cyberpuerta",
                        "url_proveedor": prod_url,
                    },
                )
            )

    if not candidates:
        return None
    candidates.sort(key=lambda item: item[0], reverse=True)
    return candidates[0][1]


def build_ddtech_search_url(query: str) -> str:
    """Construye la URL exacta de búsqueda de DDTech: https://ddtech.mx/buscar/amd+ryzen+5+5500."""
    norm = strip_accents(str(query or "")).lower()
    slug = re.sub(r"[^a-z0-9\s-]", "", norm).strip()
    slug = re.sub(r"\s+", "+", slug)
    return f"https://ddtech.mx/buscar/{slug}"


def search_price_and_stock_ddtech(
    session: requests.Session,
    query: str,
    target_name: str,
    categoria: str,
    marca: str,
    reference_price: float,
) -> Optional[dict[str, Any]]:
    """Consulta DDTech México y extrae mejor coincidencia de precio MXN + existencias."""
    search_url = build_ddtech_search_url(query)
    try:
        headers = dict(BROWSER_HEADERS)
        headers["Referer"] = "https://ddtech.mx/"
        resp = session.get(search_url, headers=headers, timeout=REQUEST_TIMEOUT_SEC)
        if resp.status_code != 200 or not resp.text:
            return None
    except requests.RequestException:
        return None

    soup = BeautifulSoup(resp.text, "html.parser")
    candidates: list[tuple[float, dict[str, Any]]] = []

    for card in soup.select(".product, .product-item, .item-product, .item, article")[:15]:
        link_el = card.select_one("a[href*='/producto/'], a[title], h2 a, h3 a, .name a")
        title = ""
        if link_el:
            title = str(link_el.get("title") or link_el.get_text(" ", strip=True)).strip()
        if not title:
            img = card.find("img")
            title = str(img.get("alt") if img else "").strip()
        if not title:
            continue

        price_el = card.select_one(".price, .product-price, .price-current, [itemprop='price'], [data-price]")
        if not price_el:
            continue
        price = parse_price_mxn(
            price_el.get("content") or price_el.get("data-price") or price_el.get_text(" ", strip=True)
        )
        if price is None or not is_price_within_sanity_band(price, reference_price):
            continue

        score = _score_candidate_title(title, target_name, categoria, marca)
        if score < 6.0:
            continue

        card_text = card.get_text(" ", strip=True)
        stock_state = detect_availability_from_value(card_text)
        href = link_el.get("href") if link_el else ""
        prod_url = urljoin(search_url, str(href)) if href else ""

        candidates.append(
            (
                score,
                {
                    "precio": price,
                    "en_stock": True if stock_state is None else stock_state,
                    "proveedor": "DDTech",
                    "url_proveedor": prod_url,
                },
            )
        )

    if not candidates:
        return None
    candidates.sort(key=lambda item: item[0], reverse=True)
    return candidates[0][1]


def query_live_supplier_data(
    session: requests.Session,
    item: dict[str, Any],
    reference_price: float,
) -> Optional[dict[str, Any]]:
    """
    Estrategia híbrida (Robot automático):
    - Consulta EXCLUSIVAMENTE DDTech y Cyberpuerta.
    - Salta siempre cualquier URL de Amazon MX para evitar bloqueos por captcha.
    1) URL directa de ficha en Cyberpuerta o DDTech (si ya está guardada)
    2) Búsqueda limpia en Cyberpuerta México
    3) Búsqueda limpia en DDTech México
    """
    direct_candidates = [
        item.get("url_proveedor"),
        item.get("url_cyberpuerta"),
        item.get("url_ddtech"),
        item.get("url_tienda"),
    ]
    for raw_url in direct_candidates:
        url = str(raw_url or "").strip()
        if not url or is_amazon_url(url) or not is_supported_auto_supplier_url(url) or is_search_url(url):
            continue
        live_price, live_stock = fetch_direct_supplier_url(session, url)
        if live_price is not None and is_price_within_sanity_band(live_price, reference_price):
            return {
                "precio": live_price,
                "en_stock": True if live_stock is None else live_stock,
                "proveedor": detect_supplier_name(url),
                "url_proveedor": url,
            }

    nombre = str(item.get("nombre") or "").strip()
    categoria = str(item.get("categoria") or "").strip()
    marca = str(item.get("marca") or "").strip()
    clean_query = clean_model_name(nombre)
    if not clean_query:
        return None

    # Consultar Cyberpuerta primero y DDTech como segundo proveedor automático
    cp_result = search_price_and_stock_cyberpuerta(
        session, clean_query, nombre, categoria, marca, reference_price
    )
    if cp_result is not None:
        return cp_result

    time.sleep(0.35)

    dd_result = search_price_and_stock_ddtech(
        session, clean_query, nombre, categoria, marca, reference_price
    )
    if dd_result is not None:
        return dd_result

    return None


def load_base_catalog_products() -> list[dict[str, Any]]:
    """Lee productos desde catalogo.json; si no existe, carga desde productos_fuente.json."""
    if CATALOGO_PATH.exists():
        with CATALOGO_PATH.open("r", encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict) and isinstance(data.get("productos"), list):
            return data["productos"]
        if isinstance(data, list):
            return data

    if FUENTE_PATH.exists():
        with FUENTE_PATH.open("r", encoding="utf-8") as fh:
            source_products = json.load(fh)
        if isinstance(source_products, list):
            return source_products

    raise FileNotFoundError("No se encontró catalogo.json ni productos_fuente.json en la raíz del proyecto.")


def update_catalog(offline_sync_only: bool = False) -> dict[str, Any]:
    products = load_base_catalog_products()
    session = requests.Session()

    now_utc = datetime.now(timezone.utc)
    now_iso = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    now_cdmx = now_utc.astimezone(ZoneInfo("America/Mexico_City"))
    fecha_legible = now_cdmx.strftime("%d/%m/%Y %H:%M hrs (CDMX)")

    updated_products: list[dict[str, Any]] = []
    updated_from_store = 0
    kept_previous_price = 0
    in_stock_count = 0
    out_of_stock_count = 0

    for idx, item in enumerate(products):
        entry = dict(item)
        prod_id = str(entry.get("id") or f"item-{idx + 1}").strip()
        es_incluido = bool(entry.get("es_incluido"))
        margen_porcentaje = float(entry.get("margen_porcentaje") or 0)

        prev_cost_raw = (
            entry.get("precio_costo")
            if entry.get("precio_costo") is not None
            else entry.get("precio_base")
            if entry.get("precio_base") is not None
            else entry.get("precio_respaldo") or 0
        )
        prev_cost = max(0.0, float(prev_cost_raw or 0))
        prev_stock = False if entry.get("en_stock") is False else True

        if es_incluido and prev_cost == 0:
            entry["precio_costo"] = 0
            entry["precio_base"] = 0
            entry["precio_respaldo"] = 0
            entry["precio_final"] = 0
            entry["en_stock"] = True
            entry["fuente_precio"] = "incluido"
            entry["fuente_automatica"] = "Incluido"
            kept_previous_price += 1
            in_stock_count += 1
            updated_products.append(entry)
            continue

        # Garantizar siempre enlaces automáticos limpios de DDTech y Cyberpuerta (nunca Amazon como fuente automática)
        clean_query = clean_model_name(str(entry.get("nombre") or ""))
        if clean_query:
            cp_search_url = f"https://www.cyberpuerta.mx/index.php?cl=search&searchparam={quote(clean_query)}"
            dd_search_url = build_ddtech_search_url(clean_query)
            if not entry.get("url_cyberpuerta") or is_amazon_url(str(entry.get("url_cyberpuerta"))):
                entry["url_cyberpuerta"] = cp_search_url
            if not entry.get("url_ddtech") or is_amazon_url(str(entry.get("url_ddtech"))):
                entry["url_ddtech"] = dd_search_url
            if not entry.get("url_proveedor") or is_amazon_url(str(entry.get("url_proveedor"))):
                entry["url_proveedor"] = entry["url_cyberpuerta"]
            if not entry.get("fuente_automatica") or "amazon" in str(entry.get("fuente_automatica")).lower():
                entry["fuente_automatica"] = "Cyberpuerta / DDTech"

        live_data: Optional[dict[str, Any]] = None
        if not offline_sync_only:
            try:
                live_data = query_live_supplier_data(session, entry, prev_cost)
            except Exception as exc:
                print(f"[AVISO] Error consultando {prod_id}: {exc}")
                live_data = None

        if live_data is not None and live_data.get("precio"):
            new_cost = int(round(float(live_data["precio"])))
            new_stock = bool(live_data.get("en_stock", True))
            supplier_name = str(live_data.get("proveedor") or "Cyberpuerta")
            supplier_url = str(live_data.get("url_proveedor") or "").strip()

            entry["precio_costo"] = new_cost
            entry["precio_base"] = new_cost
            entry["en_stock"] = new_stock
            entry["fuente_precio"] = supplier_name.lower().replace(" ", "_")
            entry["fuente_automatica"] = supplier_name
            entry["ultima_verificacion_iso"] = now_iso
            if supplier_url and not is_amazon_url(supplier_url):
                entry["url_proveedor"] = supplier_url
                if "cyberpuerta" in supplier_url.lower():
                    entry["url_cyberpuerta"] = supplier_url
                elif "ddtech" in supplier_url.lower():
                    entry["url_ddtech"] = supplier_url
            updated_from_store += 1
            print(f"[OK] {prod_id}: ${new_cost:,} MXN | stock={'SI' if new_stock else 'NO'} ({supplier_name})")
        else:
            # Conservar el precio y stock anteriores si DDTech/Cyberpuerta no respondieron temporalmente
            preserved_cost = int(round(prev_cost)) if prev_cost == int(prev_cost) else round(prev_cost, 2)
            entry["precio_costo"] = preserved_cost
            entry["precio_base"] = preserved_cost
            entry["en_stock"] = prev_stock
            if not entry.get("fuente_precio"):
                entry["fuente_precio"] = "respaldo"
            kept_previous_price += 1

        final_cost = float(entry["precio_costo"] or 0)
        entry["precio_final"] = int(round(final_cost * (1.0 + margen_porcentaje / 100.0)))

        if entry["en_stock"]:
            in_stock_count += 1
        else:
            out_of_stock_count += 1

        updated_products.append(entry)

        if not offline_sync_only:
            time.sleep(DELAY_BETWEEN_REQUESTS_SEC)

    total_con_foto = sum(1 for p in updated_products if is_valid_image_url(p.get("imagen_url")))

    return {
        "actualizado_iso": now_iso,
        "fecha_actualizacion": fecha_legible,
        "moneda": "MXN",
        "resumen": {
            "total_productos": len(updated_products),
            "actualizados_desde_tienda": updated_from_store,
            "con_precio_anterior": kept_previous_price,
            "en_stock": in_stock_count,
            "sin_stock": out_of_stock_count,
            "imagenes_con_foto": total_con_foto,
        },
        "productos": updated_products,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Actualiza precios (precio_costo) y stock (en_stock) en catalogo.json desde DDTech/Cyberpuerta."
    )
    parser.add_argument(
        "--sync-schema-only",
        action="store_true",
        help="Sincroniza campos precio_costo y en_stock en catalogo.json sin consultar tiendas externas.",
    )
    args = parser.parse_args()

    catalog = update_catalog(offline_sync_only=args.sync_schema_only)
    with CATALOGO_PATH.open("w", encoding="utf-8") as fh:
        json.dump(catalog, fh, ensure_ascii=False, indent=2)
        fh.write("\n")

    resumen = catalog["resumen"]
    print(
        f"catalogo.json actualizado ({resumen['total_productos']} productos | "
        f"actualizados en vivo: {resumen['actualizados_desde_tienda']} | "
        f"precio conservado: {resumen['con_precio_anterior']} | "
        f"en stock: {resumen['en_stock']} | sin stock: {resumen['sin_stock']}) — "
        f"{catalog['fecha_actualizacion']}"
    )


if __name__ == "__main__":
    main()
