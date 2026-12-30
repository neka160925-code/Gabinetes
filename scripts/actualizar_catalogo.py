#!/usr/bin/env python3
"""
Robot de actualización automática diaria del catálogo de PCs (MXN).

Lee `productos_fuente.json`, intenta extraer el precio vigente en MXN desde
los metadatos de `url_tienda` (og:price:amount, JSON-LD offers.price o
etiquetas HTML de precio) usando cabeceras estándar de navegador.
Si la tienda bloquea, no devuelve precio válido o el producto aparece agotado,
aplica automáticamente `precio_respaldo` para nunca generar precios en cero.
"""

from __future__ import annotations

import json
import math
import re
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Optional
from urllib.parse import urljoin, urlparse
from zoneinfo import ZoneInfo

import requests
from bs4 import BeautifulSoup

ROOT_DIR = Path(__file__).resolve().parent.parent
FUENTE_PATH = ROOT_DIR / "productos_fuente.json"
SALIDA_PATH = ROOT_DIR / "catalogo.json"

REQUEST_TIMEOUT_SEC = 15
DELAY_BETWEEN_REQUESTS_SEC = 0.8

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

MIN_VALID_PRICE_MXN = 150.0
MAX_VALID_PRICE_MXN = 250000.0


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

    # Extraer el primer bloque numérico con separadores de miles/decimales
    match = re.search(r"(\d{1,3}(?:[.,]\d{3})+(?:[.,]\d{1,2})?|\d+(?:[.,]\d{1,2})?)", text)
    if not match:
        return None

    num_str = match.group(1)

    # Normalizar separadores (formato MX usa coma de miles y punto decimal; maneja ambos casos)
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

    # Algunos sitios anidan priceSpecification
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
    # Evitar marcar precio si la página indica explícitamente producto no disponible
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
    parsed = urlparse(resolved)
    if parsed.scheme in ("http", "https") and parsed.netloc:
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


def fetch_store_metadata(
    session: requests.Session,
    url_tienda: str,
    need_image: bool = True,
) -> tuple[Optional[float], Optional[str]]:
    """Descarga url_tienda una sola vez y extrae (precio_mxn, imagen_url)."""
    url = str(url_tienda or "").strip()
    if not url:
        return None, None

    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https"):
        return None, None

    # Las URLs de búsqueda (/s?k=...) no corresponden a una ficha de producto individual;
    # se omite scraping ambiguo para usar precio_respaldo hasta que se configure la URL exacta del producto.
    if parsed.path.rstrip("/") == "/s" and "k=" in parsed.query:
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
        )

    return extracted_price, extracted_image


def build_catalog() -> dict[str, Any]:
    if not FUENTE_PATH.exists():
        raise FileNotFoundError(f"No se encontró el archivo fuente: {FUENTE_PATH}")

    with FUENTE_PATH.open("r", encoding="utf-8") as fh:
        source_products = json.load(fh)

    if not isinstance(source_products, list):
        raise ValueError("productos_fuente.json debe contener una lista JSON de componentes.")

    session = requests.Session()
    processed_products: list[dict[str, Any]] = []
    scraped_count = 0
    fallback_count = 0
    images_extracted_count = 0

    for idx, item in enumerate(source_products):
        es_incluido = bool(item.get("es_incluido"))
        precio_respaldo = float(item.get("precio_respaldo") or 0)
        if precio_respaldo < 0 or (precio_respaldo == 0 and not es_incluido):
            raise ValueError(
                f"El producto '{item.get('id', idx)}' tiene un precio_respaldo inválido (<= 0)."
            )

        margen_porcentaje = float(item.get("margen_porcentaje") or 0)
        url_tienda = str(item.get("url_tienda") or "").strip()
        url_afiliado = str(item.get("url_afiliado") or url_tienda).strip()
        manual_imagen_url = str(item.get("imagen_url") or "").strip()
        marca = str(item.get("marca") or "").strip()
        gama = str(item.get("gama") or "").strip().lower()

        if es_incluido and precio_respaldo == 0:
            live_price, scraped_image = None, None
            precio_base = 0.0
            precio_final = 0
            fuente_precio = "incluido"
            fallback_count += 1
        else:
            live_price, scraped_image = fetch_store_metadata(
                session, url_tienda, need_image=(not bool(manual_imagen_url))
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

        if manual_imagen_url:
            imagen_url_final = manual_imagen_url
        elif scraped_image:
            imagen_url_final = scraped_image
            images_extracted_count += 1
        else:
            imagen_url_final = ""

        raw_dias = item.get("dias_envio_proveedor")
        try:
            dias_envio = int(raw_dias) if raw_dias is not None and int(raw_dias) > 0 else 3
        except (TypeError, ValueError):
            dias_envio = 3

        product_entry: dict[str, Any] = {
            "id": str(item.get("id") or f"item-{idx + 1}"),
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

        if url_tienda and (live_price is not None or scraped_image is not None):
            time.sleep(DELAY_BETWEEN_REQUESTS_SEC)

    now_utc = datetime.now(timezone.utc)
    now_cdmx = now_utc.astimezone(ZoneInfo("America/Mexico_City"))
    fecha_legible = now_cdmx.strftime("%d/%m/%Y %H:%M hrs (CDMX)")

    return {
        "actualizado_iso": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "fecha_actualizacion": fecha_legible,
        "moneda": "MXN",
        "resumen": {
            "total_productos": len(processed_products),
            "actualizados_desde_tienda": scraped_count,
            "con_precio_respaldo": fallback_count,
            "imagenes_extraidas": images_extracted_count,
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
        f"imágenes og:image: {resumen['imagenes_extraidas']}) — {catalog['fecha_actualizacion']}"
    )


if __name__ == "__main__":
    main()
