"""
Merged DoodStream + Bysejikuar Extractor & Same-IP Ad-Free Streaming Server.

Ready for free single-IP hosting on:
  - Hugging Face Spaces (Docker SDK, port 7860, no credit card)
  - Koyeb / Render / Railway / Oracle Cloud VPS (uses $PORT)

Zero proxies, zero third-party ad iframes:
  1. Extracts DoodStream (MP4) via cloudscraper and Bysejikuar (AES-GCM HLS) directly.
  2. Proxies master playlists, sub-playlists, TS segments, and MP4 Range requests
     from the exact same server IP so IP-locked tokens play cleanly and ad-free.
"""

from __future__ import annotations

import base64
import html as html_lib
import json
import logging
import os
import random
import re
import string
import sys
import threading
import time
from typing import Any, Iterable, List, Optional, Tuple
from urllib.parse import quote, unquote, urljoin, urlparse, urlunparse

import requests
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from flask import Flask, Response, jsonify, request, stream_with_context

try:
    import cloudscraper  # type: ignore
except Exception:
    cloudscraper = None

# ---------------------------------------------------------------------------
# Logging & App
# ---------------------------------------------------------------------------

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    handlers=[logging.StreamHandler(sys.stdout)],
)
logger = logging.getLogger("merged_server")

app = Flask(__name__)

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/147.0.0.0 Safari/537.36"
)

BROWSER_HEADERS = {
    "User-Agent": UA,
    "Accept": (
        "text/html,application/xhtml+xml,application/xml;q=0.9,"
        "image/avif,image/webp,image/apng,*/*;q=0.8"
    ),
    "Accept-Language": "en-US,en;q=0.9",
    "Accept-Encoding": "gzip, deflate",
    "Upgrade-Insecure-Requests": "1",
    "DNT": "1",
}

DOOD_MIRRORS: List[str] = [
    "dood.watch",
    "playmogo.com",
    "dood.so",
    "dood.li",
    "doods.pro",
    "vidply.com",
    "ds2play.com",
    "ds2video.com",
    "d000d.com",
    "d0000d.com",
    "dood.ws",
    "dood.pm",
    "dood.re",
    "dood.to",
]

DOOD_HOST_HINTS = (
    "dood",
    "playmogo",
    "playmongo",
    "ds2play",
    "ds2video",
    "d000d",
    "d0000d",
    "d-s.io",
    "vidply",
)

BYSE_ALIASES = {
    "bysejikuar.com",
    "bikebyse.com",
    "byse.com",
    "bysejikuar",
}
BYSE_CANONICAL = "bysejikuar.com"

VIDARA_ORIGIN = "https://vidara.so"
LULU_ORIGIN = "https://lulustream.com"
VIDARA_RE = re.compile(r"vidara\.so/(?:v|e)/([A-Za-z0-9_-]{6,32})", re.IGNORECASE)
LULU_RE = re.compile(
    r"(?:lulustream\.com|lplaygo\.com|luluvdo\.com|lulu\.st)/(?:e|d|v)/([A-Za-z0-9_-]{6,32})",
    re.IGNORECASE,
)
DIRECT_MEDIA_RE = re.compile(r"^https?://.+\.(?:m3u8|mp4|webm)(?:$|[?#])", re.IGNORECASE)

LOCAL_DB_FILE = os.getenv("DATABASE_FILE", "custom_merged_data.json")
DB_URL = os.getenv(
    "DB_URL",
    "https://raw.githubusercontent.com/ytbro8326-sudo/primesrc_single_flaresolver/refs/heads/main/custom_merged_data.json",
)
GITHUB_TOKEN = os.getenv("GITHUB_TOKEN", "")
DB_REFRESH_SECS = int(os.getenv("DB_REFRESH_SECS", "3600"))

# Dedicated Proxy Pool (host:port:user:pass)
PROXY_RAW_LIST: List[str] = [
    "45.38.107.97:6014:viqhajod:aisg6z1gsn25",
    "198.23.243.226:6361:viqhajod:aisg6z1gsn25",
    "38.154.185.97:6370:viqhajod:aisg6z1gsn25",
    "198.46.161.42:5092:viqhajod:aisg6z1gsn25",
    "64.137.10.153:5803:viqhajod:aisg6z1gsn25",
    "104.164.49.38:7693:viqhajod:aisg6z1gsn25",
    "23.26.71.145:5628:viqhajod:aisg6z1gsn25",
    "104.239.107.47:5699:viqhajod:aisg6z1gsn25",
    "23.27.208.120:5830:viqhajod:aisg6z1gsn25",
    "23.229.19.94:8689:viqhajod:aisg6z1gsn25",
]


# Optional alternative proxies via env vars:
#   WARP_PROXY=socks5h://127.0.0.1:40000   (Cloudflare WARP / wireproxy local SOCKS5)
#   EXTRA_PROXIES=socks5h://host:port,http://user:pass@host:port
WARP_PROXY = os.getenv("WARP_PROXY", "").strip()
EXTRA_PROXIES = os.getenv("EXTRA_PROXIES", "").strip()


def _parse_proxy(raw: str) -> Optional[Tuple[str, str]]:
    s = raw.strip()
    if not s:
        return None
    # Full URL format: http://, https://, socks5://, socks5h://
    if "://" in s:
        parsed = urlparse(s)
        label = f"{parsed.scheme}://{parsed.hostname}:{parsed.port}" if parsed.port else f"{parsed.scheme}://{parsed.hostname}"
        return s, label
    parts = s.split(":")
    if len(parts) < 2:
        return None
    host, port = parts[0], parts[1]
    if len(parts) >= 4:
        user = parts[2]
        pw = ":".join(parts[3:])
        return f"http://{user}:{pw}@{host}:{port}", f"{host}:{port}"
    return f"http://{host}:{port}", f"{host}:{port}"


_all_raw_proxies: List[str] = list(PROXY_RAW_LIST)
if WARP_PROXY:
    _all_raw_proxies.append(WARP_PROXY)
if EXTRA_PROXIES:
    _all_raw_proxies.extend(p.strip() for p in EXTRA_PROXIES.split(",") if p.strip())

PARSED_PROXIES: List[Tuple[str, str]] = [
    p for p in (_parse_proxy(r) for r in _all_raw_proxies) if p is not None
]


def _candidate_proxy_indices(primary_limit: int = 4) -> List[int]:
    """Shuffles primary proxies first, then appends WARP / EXTRA_PROXIES as alternatives."""
    primary_count = min(len(PROXY_RAW_LIST), len(PARSED_PROXIES))
    primary = list(range(primary_count))
    random.shuffle(primary)
    alternatives = list(range(primary_count, len(PARSED_PROXIES)))
    return primary[:primary_limit] + alternatives

_db: list = []
_db_lock = threading.Lock()
_db_fetched_at: float = 0.0

CORS_HEADERS = {
    "Access-Control-Allow-Origin": "*",
    "Access-Control-Allow-Methods": "GET, HEAD, OPTIONS",
    "Access-Control-Allow-Headers": "*",
    "Access-Control-Expose-Headers": "Content-Length, Content-Range, Accept-Ranges, Content-Type",
}


@app.after_request
def add_cors(resp: Response) -> Response:
    for k, v in CORS_HEADERS.items():
        resp.headers.setdefault(k, v)
    return resp


# ---------------------------------------------------------------------------
# Session & Detection Helpers
# ---------------------------------------------------------------------------

def _build_session(engine: str = "cloudscraper", proxy_index: Optional[int] = None):
    if engine == "cloudscraper" and cloudscraper is not None:
        s = cloudscraper.create_scraper(
            browser={"browser": "chrome", "platform": "windows", "mobile": False}
        )
    else:
        s = requests.Session()
    s.trust_env = False
    s.headers.update(BROWSER_HEADERS)
    if proxy_index is not None and 0 <= proxy_index < len(PARSED_PROXIES):
        purl = PARSED_PROXIES[proxy_index][0]
        s.proxies = {"http": purl, "https": purl}
    return s


def detect_provider(url_or_id: str, explicit: str = "") -> str:
    hint = (explicit or "").strip().lower()
    if hint in ("dood", "doodstream", "playmogo"):
        return "dood"
    if hint in ("byse", "bysejikuar"):
        return "byse"
    if hint == "vidara":
        return "vidara"
    if hint in ("lulu", "lulustream", "lplaygo"):
        return "lulustream"
    if hint == "streamruby":
        return "streamruby"
    if hint == "voe":
        return "voe"
    if hint == "mixdrop":
        return "mixdrop"
    if hint in ("streamtape", "advtpe"):
        return "streamtape"
    if hint == "vidmoly":
        return "vidmoly"
    if hint == "savefiles":
        return "savefiles"
    if hint in ("vids_st", "vidsst", "vids.st"):
        return "vids_st"
    if hint == "streamplay":
        return "streamplay"
    if hint in ("streamwish", "wish", "vibuxer", "hglink"):
        return "streamwish"
    if hint == "direct":
        return "direct"

    raw = (url_or_id or "").strip()
    lower = raw.lower()
    if VIDARA_RE.search(raw) or "vidara.so" in lower:
        return "vidara"
    if LULU_RE.search(raw) or any(h in lower for h in ("lulustream.com", "lplaygo.com", "luluvdo.com", "lulu.st")):
        return "lulustream"
    if any(h in lower for h in ("streamruby.com", "rubystm.com", "rubyvidhub.com", "stmruby.com")):
        return "streamruby"
    if any(h in lower for h in ("voe.sx", "voe-unblock", "loritrainingstate.com")):
        return "voe"
    if any(h in lower for h in ("mixdrop.", "mxdrop.", "mdy48tn97.com")):
        return "mixdrop"
    if any(h in lower for h in ("advtpe.com", "streamtape.", "shavetape.", "tapepops.", "adblocktape.")):
        return "streamtape"
    if any(h in lower for h in ("vidmoly.biz", "vidmoly.to", "vidmoly.net", "vidmoly.me")):
        return "vidmoly"
    if "savefiles.com" in lower:
        return "savefiles"
    if "vids.st" in lower:
        return "vids_st"
    if any(h in lower for h in ("streamplay.to", "straemplay.org")):
        return "streamplay"
    if any(h in lower for h in ("streamwish.", "vibuxer.com", "hglink.to", "dhcplay.com", "strwish.com", "awish.pro", "dwish.pro", "hlswish.com", "embedwish.com", "sfastwish.com", "flaswish.com", "cdnwish.com", "wishembed.pro")):
        return "streamwish"
    if any(alias in lower for alias in BYSE_ALIASES):
        return "byse"
    if any(h in lower for h in DOOD_HOST_HINTS):
        return "dood"
    if DIRECT_MEDIA_RE.match(raw):
        return "direct"
    return "auto"


def extract_video_id(s: str) -> str:
    s = s.strip()
    m = re.search(r"/(?:e|v|d|embed|videos)/([A-Za-z0-9_-]+)", s)
    if m:
        return m.group(1)
    if re.match(r"^[A-Za-z0-9_-]+$", s):
        return s
    return s.rstrip("/").split("/")[-1].split("?")[0]


def _external_base_url() -> str:
    proto = (request.headers.get("X-Forwarded-Proto") or "").split(",")[0].strip()
    base = request.host_url.rstrip("/")
    if proto == "https" and base.startswith("http://"):
        base = "https://" + base[7:]
    return base


def build_proxy_url(target_url: str, referer: str = "", proxy_index: Optional[int] = None) -> str:
    base = _external_base_url()
    qs = f"url={quote(target_url, safe='')}"
    if referer:
        qs += f"&ref={quote(referer, safe='')}"
    if proxy_index is not None and 0 <= proxy_index < len(PARSED_PROXIES):
        qs += f"&px={proxy_index}"
    return f"{base}/proxy?{qs}"


def wants_html() -> bool:
    fmt = (request.args.get("format") or "").lower()
    if fmt == "json":
        return False
    if fmt == "html":
        return True
    return "text/html" in (request.headers.get("Accept") or "")


# ---------------------------------------------------------------------------
# Bysejikuar Extractor (AES-GCM)
# ---------------------------------------------------------------------------

def _b64url_decode(s: str) -> bytes:
    s = s.replace("-", "+").replace("_", "/")
    pad = len(s) % 4
    if pad != 0:
        s += "=" * (4 - pad)
    return base64.b64decode(s)


def _get_key_indices(version: str, length: int) -> list[int]:
    try:
        n = int(str(version).strip())
        if 1 <= n <= 20:
            a = n
            b = 31 - n
            if 1 <= a <= length and 1 <= b <= length:
                return [a, b]
    except Exception:
        pass
    return []


def _decrypt_byse_playback(playback: dict) -> dict:
    version = playback.get("version", "")
    key_parts = playback.get("key_parts", [])
    iv_b64 = playback.get("iv", "")
    payload_b64 = playback.get("payload", "")

    indices = _get_key_indices(version, len(key_parts))
    selected = [key_parts[i - 1] for i in indices] if indices else key_parts

    key_bytes = b"".join(_b64url_decode(p) for p in selected)
    iv_bytes = _b64url_decode(iv_b64)
    payload_bytes = _b64url_decode(payload_b64)

    decrypted = AESGCM(key_bytes).decrypt(iv_bytes, payload_bytes, None)
    return json.loads(decrypted.decode("utf-8"))


def normalize_byse_url(url: str) -> str:
    try:
        parsed = urlparse(url)
        host = parsed.netloc.lower().lstrip("www.")
        if host in BYSE_ALIASES and host != BYSE_CANONICAL:
            return urlunparse(parsed._replace(netloc=BYSE_CANONICAL))
    except Exception:
        pass
    return url


def extract_byse(url_or_id: str, retries: int = 2) -> dict:
    url_or_id = normalize_byse_url(url_or_id)
    vid = extract_video_id(url_or_id)
    api_url = f"https://{BYSE_CANONICAL}/api/videos/{vid}"
    player_url = f"https://{BYSE_CANONICAL}/e/{vid}"
    last_err = None

    # Try primary proxies, then WARP / EXTRA_PROXIES alternatives, then direct fallback
    candidates: List[Optional[int]] = _candidate_proxy_indices(primary_limit=3) + [None]

    for px_idx in candidates:
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                resp = session.get(
                    api_url,
                    headers={
                        "User-Agent": UA,
                        "Referer": player_url,
                        "Origin": f"https://{BYSE_CANONICAL}",
                        "Accept": "application/json, text/plain, */*",
                    },
                    timeout=(8, 15),
                )
                resp.raise_for_status()
                data = resp.json()
                sources_data = _decrypt_byse_playback(data.get("playback", {}))
                sources = sources_data.get("sources", [])
                master_m3u8 = sources[0]["url"] if sources else None
                if not master_m3u8:
                    raise RuntimeError("No stream sources found in decrypted Byse payload")

                return {
                    "status": "success",
                    "provider": "byse",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": vid,
                    "title": data.get("title") or vid,
                    "duration_seconds": data.get("duration_seconds"),
                    "poster_url": data.get("poster_url") or sources_data.get("poster_url"),
                    "player_page": player_url,
                    "raw_stream_url": master_m3u8,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "sources": sources,
                    "tracks": sources_data.get("tracks", []),
                    "required_headers": {
                        "User-Agent": UA,
                        "Referer": player_url,
                    },
                }
            except Exception as err:
                last_err = err
                tag = PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct"
                logger.warning(f"Byse ({engine} via {tag}) failed for {vid}: {err}")
    raise RuntimeError(f"Byse extraction failed for {vid}: {last_err}")


# ---------------------------------------------------------------------------
# DoodStream / Playmogo Extractor
# ---------------------------------------------------------------------------

def _make_dood_play(token: str) -> str:
    rnd = "".join(random.choices(string.ascii_letters + string.digits, k=10))
    return f"{rnd}?token={token}&expiry={int(time.time() * 1000)}"


def _ordered_dood_mirrors(url_or_id: str) -> List[str]:
    ordered: List[str] = []
    parsed = urlparse(url_or_id.strip())
    if parsed.netloc:
        ordered.append(parsed.netloc.lower())
    for m in DOOD_MIRRORS:
        if m.lower() not in ordered:
            ordered.append(m)
    return ordered


def _try_dood_mirror(session, mirror: str, vid: str) -> Optional[Tuple[str, str]]:
    url = f"https://{mirror}/e/{vid}"
    try:
        r = session.get(url, timeout=(6, 12), allow_redirects=True)
        html_text = r.text
        if r.status_code == 200 and "/pass_md5/" in html_text:
            return str(r.url), html_text
    except Exception:
        return None
    return None


def extract_dood(url_or_id: str) -> dict:
    vid = extract_video_id(url_or_id)
    mirrors = _ordered_dood_mirrors(url_or_id)

    session = None
    player_url = None
    html_text = None
    used_px: Optional[int] = None

    # 1. Try primary proxy pool, then WARP / EXTRA_PROXIES alternatives
    for px_idx in _candidate_proxy_indices(primary_limit=4):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            s = _build_session(engine, proxy_index=px_idx)
            for m in mirrors[:5]:
                hit = _try_dood_mirror(s, m, vid)
                if hit:
                    session = s
                    player_url, html_text = hit
                    used_px = px_idx
                    break
            if session:
                break
        if session:
            break

    # 2. Direct fallback (no proxy)
    if not session:
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            s = _build_session(engine, proxy_index=None)
            for m in mirrors:
                hit = _try_dood_mirror(s, m, vid)
                if hit:
                    session = s
                    player_url, html_text = hit
                    used_px = None
                    break
            if session:
                break

    if not session or not player_url or not html_text:
        raise RuntimeError(f"All Dood mirrors and proxies failed for video_id={vid!r}")

    parsed = urlparse(player_url)
    base = f"{parsed.scheme}://{parsed.netloc}"

    m = re.search(r"\$\.get\(['\"](/pass_md5/[^'\"]+)['\"]", html_text)
    if not m:
        raise RuntimeError("pass_md5 endpoint not present in Dood player HTML")
    pass_md5_path = m.group(1)
    token = pass_md5_path.rstrip("/").rsplit("/", 1)[-1]

    r2 = session.get(
        base + pass_md5_path,
        headers={
            "Referer": player_url,
            "X-Requested-With": "XMLHttpRequest",
            "Accept": "*/*",
        },
        timeout=(6, 12),
    )
    r2.raise_for_status()
    body = r2.text.strip()
    if body == "RELOAD" or not body.startswith("http"):
        raise RuntimeError(f"pass_md5 returned non-URL body: {body!r}")

    title_m = re.search(r"<title[^>]*>([^<]+)</title>", html_text, re.IGNORECASE)
    title = title_m.group(1).strip() if title_m else vid
    direct_url = body + _make_dood_play(token)

    return {
        "status": "success",
        "provider": "dood",
        "type": "mp4",
        "container": "video/mp4",
        "video_id": vid,
        "title": title,
        "mirror": base,
        "player_page": player_url,
        "pass_md5": base + pass_md5_path,
        "token": token,
        "raw_stream_url": direct_url,
        "proxy_index": used_px,
        "proxy_used": PARSED_PROXIES[used_px][1] if used_px is not None else "direct",
        "required_headers": {
            "User-Agent": UA,
            "Referer": player_url,
        },
    }


# ---------------------------------------------------------------------------
# Vidara, LuluStream / LPlayGo & Direct Media Extractors (Direct-First -> Proxy Fallback)
# ---------------------------------------------------------------------------

def _unpack_packer(html_text: str) -> str:
    """Dean Edwards p,a,c,k,e,d unpacker for LuluStream / LPlayGo JWPlayer config."""
    m = re.search(
        r"return\s+p\}\('([\s\S]*?)',\s*(\d+),\s*(\d+),\s*'([\s\S]*?)'\.split\('\|'\)",
        html_text,
    )
    if not m:
        return ""
    p = m.group(1)
    a = int(m.group(2))
    c = int(m.group(3))
    k = m.group(4).split("|")
    chars = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

    def encode_base(num: int) -> str:
        if num == 0:
            return "0"
        res = ""
        while num > 0:
            res = chars[num % a] + res
            num //= a
        return res

    while c > 0:
        c -= 1
        if c < len(k) and k[c]:
            token = encode_base(c)
            p = re.sub(rf"\b{re.escape(token)}\b", lambda _, rep=k[c]: rep, p)
    return p


def extract_vidara(url_or_code: str) -> dict:
    """Extract Vidara stream (POST /api/stream). Tries direct first, then proxy fallback."""
    vm = VIDARA_RE.search(url_or_code)
    code = vm.group(1) if vm else extract_video_id(url_or_code)
    api_url = f"{VIDARA_ORIGIN}/api/stream"
    player_url = f"{VIDARA_ORIGIN}/e/{code}"
    last_err = None

    # Direct first (no proxy), then fallback to proxy pool
    candidates: List[Optional[int]] = [None] + _candidate_proxy_indices(primary_limit=3)

    for px_idx in candidates:
        for engine in ("requests", "cloudscraper"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                resp = session.post(
                    api_url,
                    headers={
                        "User-Agent": UA,
                        "Content-Type": "application/json",
                        "Origin": VIDARA_ORIGIN,
                        "Referer": player_url,
                    },
                    json={"filecode": code, "device": "desktop", "codecs": []},
                    timeout=(8, 15),
                )
                resp.raise_for_status()
                info = resp.json()
                streaming_url = info.get("streaming_url")
                if not streaming_url:
                    raise RuntimeError("vidara /api/stream returned no streaming_url")

                return {
                    "status": "success",
                    "provider": "vidara",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": code,
                    "title": info.get("title") or code,
                    "poster_url": info.get("thumbnail"),
                    "subtitles": info.get("subtitles") or [],
                    "player_page": f"{VIDARA_ORIGIN}/v/{code}",
                    "raw_stream_url": streaming_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {
                        "User-Agent": UA,
                        "Referer": f"{VIDARA_ORIGIN}/",
                    },
                }
            except Exception as err:
                last_err = err
                tag = PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct"
                logger.warning(f"Vidara ({engine} via {tag}) failed for {code}: {err}")

    raise RuntimeError(f"Vidara extraction failed for {code}: {last_err}")


def extract_lulu(url_or_code: str) -> dict:
    """Extract LuluStream / LPlayGo HLS stream. Tries direct first, then proxy fallback."""
    lm = LULU_RE.search(url_or_code)
    code = lm.group(1) if lm else extract_video_id(url_or_code)
    fetch_url = (
        url_or_code.strip()
        if LULU_RE.search(url_or_code) and url_or_code.strip().startswith("http")
        else f"{LULU_ORIGIN}/e/{code}"
    )
    last_err = None

    # Direct first (no proxy), then fallback to proxy pool
    candidates: List[Optional[int]] = [None] + _candidate_proxy_indices(primary_limit=3)

    for px_idx in candidates:
        for engine in ("requests", "cloudscraper"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                resp = session.get(
                    fetch_url,
                    headers={"User-Agent": UA, "Referer": f"{LULU_ORIGIN}/"},
                    timeout=(8, 15),
                    allow_redirects=True,
                )
                resp.raise_for_status()
                final_url = str(resp.url or fetch_url)
                html_text = resp.text

                unpacked = _unpack_packer(html_text)
                search_area = unpacked or html_text
                m3u8_m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", search_area, re.IGNORECASE)
                if not m3u8_m:
                    raise RuntimeError("No master.m3u8 found in lulustream/lplaygo embed")

                img_m = re.search(r"image\s*:\s*['\"](https?://[^'\"]+)['\"]", search_area, re.IGNORECASE)
                title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", html_text, re.IGNORECASE)
                title = None
                if title_m:
                    title = re.sub(r"\s*[-|].*$", "", title_m.group(1)).strip()
                    title = re.sub(r"^Watch\s+", "", title, flags=re.IGNORECASE).strip() or None

                parsed_final = urlparse(final_url)
                origin_ref = f"{parsed_final.scheme}://{parsed_final.netloc}/"

                return {
                    "status": "success",
                    "provider": "lulustream",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": code,
                    "title": title or code,
                    "poster_url": img_m.group(1) if img_m else None,
                    "subtitles": [],
                    "player_page": final_url,
                    "raw_stream_url": m3u8_m.group(0),
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {
                        "User-Agent": UA,
                        "Referer": origin_ref,
                    },
                }
            except Exception as err:
                last_err = err
                tag = PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct"
                logger.warning(f"LuluStream ({engine} via {tag}) failed for {code}: {err}")

    raise RuntimeError(f"LuluStream extraction failed for {code}: {last_err}")


def extract_direct_media(url: str) -> dict:
    clean_url = url.strip()
    is_hls = ".m3u8" in clean_url.lower()
    return {
        "status": "success",
        "provider": "direct",
        "type": "hls" if is_hls else "mp4",
        "container": "application/vnd.apple.mpegurl" if is_hls else "video/mp4",
        "video_id": "",
        "title": "Direct Stream",
        "poster_url": None,
        "subtitles": [],
        "player_page": clean_url,
        "raw_stream_url": clean_url,
        "proxy_index": None,
        "proxy_used": "direct",
        "required_headers": {"User-Agent": UA},
    }


# ---------------------------------------------------------------------------
# Additional Host Extractors (Direct-First -> Proxy Fallback)
#   StreamRuby, VOE, MixDrop, Streamtape/Advtpe, Vidmoly, SaveFiles, Vids.st, StreamPlay
# ---------------------------------------------------------------------------

def _direct_then_proxy_candidates(primary_limit: int = 3) -> List[Optional[int]]:
    return [None] + _candidate_proxy_indices(primary_limit=primary_limit)


def _decode_voe_payload(encoded: str) -> dict:
    rot = []
    for ch in encoded:
        o = ord(ch)
        if 65 <= o <= 90:
            rot.append(chr((o - 65 + 13) % 26 + 65))
        elif 97 <= o <= 122:
            rot.append(chr((o - 97 + 13) % 26 + 97))
        else:
            rot.append(ch)
    s1 = "".join(rot)
    for tok in ("@$", "^^", "~@", "%?", "*~", "!!", "#&"):
        s1 = s1.replace(tok, "")
    s3 = base64.b64decode(s1 + "=" * (-len(s1) % 4)).decode("utf-8", errors="replace")
    s4 = "".join(chr(ord(c) - 3) for c in s3)
    s5 = s4[::-1]
    s6 = base64.b64decode(s5 + "=" * (-len(s5) % 4)).decode("utf-8")
    return json.loads(s6)


def extract_voe(url_or_id: str) -> dict:
    target = url_or_id.strip()
    if not target.startswith("http"):
        target = f"https://voe.sx/e/{extract_video_id(target)}"
    vid = extract_video_id(target)
    last_err = None

    for px_idx in _direct_then_proxy_candidates(3):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r1 = session.get(target, timeout=(8, 15), allow_redirects=True)
                r1.raise_for_status()
                html_text = r1.text
                final_url = str(r1.url)

                loc = re.search(r"window\.location\.href\s*=\s*['\"](https?://[^'\"]+)['\"]", html_text)
                if loc:
                    r2 = session.get(loc.group(1), headers={"Referer": final_url}, timeout=(8, 15), allow_redirects=True)
                    r2.raise_for_status()
                    html_text = r2.text
                    final_url = str(r2.url)

                m = re.search(
                    r'<script[^>]*type=["\']application/json["\'][^>]*>\s*\[\s*"([^"]+)"\s*\]\s*</script>',
                    html_text,
                    re.IGNORECASE,
                )
                if not m:
                    raise RuntimeError("VOE encoded JSON script not found")

                voe_data = _decode_voe_payload(m.group(1))
                stream_url = voe_data.get("source") or voe_data.get("direct_access_url")
                if not stream_url:
                    raise RuntimeError("VOE payload missing source URL")

                parsed = urlparse(final_url)
                origin_ref = f"{parsed.scheme}://{parsed.netloc}/"
                is_hls = ".m3u8" in stream_url.lower()

                return {
                    "status": "success",
                    "provider": "voe",
                    "type": "hls" if is_hls else "mp4",
                    "container": "application/vnd.apple.mpegurl" if is_hls else "video/mp4",
                    "video_id": vid,
                    "title": voe_data.get("title") or vid,
                    "poster_url": voe_data.get("thumbnail"),
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"VOE extraction failed for {vid}: {last_err}")


def extract_mixdrop(url_or_id: str) -> dict:
    target = url_or_id.strip()
    if not target.startswith("http"):
        target = f"https://mixdrop.ag/e/{extract_video_id(target)}"
    vid = extract_video_id(target)
    last_err = None

    for px_idx in _direct_then_proxy_candidates(3):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(target, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                final_url = str(r.url)
                unpacked = _unpack_packer(r.text) or r.text

                m = re.search(r'MDCore\.wurl\s*=\s*["\']([^"\']+)["\']', unpacked)
                if not m:
                    m = re.search(r'(?:https?:)?//[^"\'\s<>\\]+\.mp4[^"\'\s<>\\]*', unpacked, re.IGNORECASE)
                if not m:
                    raise RuntimeError("MixDrop MP4 URL not found")

                stream_url = m.group(1) if m.lastindex else m.group(0)
                if stream_url.startswith("//"):
                    stream_url = "https:" + stream_url

                parsed = urlparse(final_url)
                origin_ref = f"{parsed.scheme}://{parsed.netloc}/"

                return {
                    "status": "success",
                    "provider": "mixdrop",
                    "type": "mp4",
                    "container": "video/mp4",
                    "video_id": vid,
                    "title": vid,
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"MixDrop extraction failed for {vid}: {last_err}")


def _eval_streamtape_robotlink(html_text: str) -> Optional[str]:
    m = re.search(
        r"document\.getElementById\(['\"]robotlink['\"]\)\.innerHTML\s*=\s*['\"]([^'\"]+)['\"]\s*\+\s*(?:''\s*\+\s*)?\(['\"]([^'\"]+)['\"]\)((?:\.substring\(\d+\))+)",
        html_text,
    )
    if not m:
        return None
    prefix, part, subs = m.group(1), m.group(2), m.group(3)
    for n in re.findall(r"\.substring\((\d+)\)", subs):
        part = part[int(n):]
    url = prefix + part
    if url.startswith("//"):
        url = "https:" + url
    elif url.startswith("/"):
        url = "https:/" + url
    if "stream=1" not in url:
        url += "&stream=1"
    return url


def extract_streamtape(url_or_id: str) -> dict:
    target = url_or_id.strip()
    if not target.startswith("http"):
        target = f"https://advtpe.com/e/{extract_video_id(target)}/"
    vid = extract_video_id(target)
    last_err = None

    for px_idx in _direct_then_proxy_candidates(3):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(target, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                final_url = str(r.url)
                stream_url = _eval_streamtape_robotlink(r.text)
                if not stream_url:
                    raise RuntimeError("Streamtape/Advtpe robotlink not found")

                title_m = re.search(r"<meta[^>]*name=['\"]og:title['\"][^>]*content=['\"]([^'\"]+)['\"]", r.text, re.IGNORECASE)
                title = title_m.group(1).strip() if title_m else vid

                return {
                    "status": "success",
                    "provider": "streamtape",
                    "type": "mp4",
                    "container": "video/mp4",
                    "video_id": vid,
                    "title": title,
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": final_url},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"Streamtape/Advtpe extraction failed for {vid}: {last_err}")


def _extract_jwplayer_m3u8(provider: str, url: str) -> dict:
    """Shared direct-first extractor for StreamRuby, Vidmoly, and StreamPlay."""
    vid = extract_video_id(url)
    last_err = None

    for px_idx in _direct_then_proxy_candidates(3):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(url, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                final_url = str(r.url)
                html_text = r.text
                if len(html_text.strip()) < 64 and "not found" in html_text.lower():
                    raise RuntimeError(f"{provider}: file not found")

                unpacked = _unpack_packer(html_text)
                m3u8 = None
                for area in (html_text, unpacked):
                    if not area:
                        continue
                    m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", area, re.IGNORECASE)
                    if m:
                        m3u8 = m.group(0)
                        break
                if not m3u8:
                    raise RuntimeError(f"No master.m3u8 found in {provider} page")

                title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", html_text, re.IGNORECASE)
                title = title_m.group(1).strip() if title_m and title_m.group(1).strip() else vid
                parsed = urlparse(final_url)
                origin_ref = f"{parsed.scheme}://{parsed.netloc}/"

                return {
                    "status": "success",
                    "provider": provider,
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": vid,
                    "title": title,
                    "player_page": final_url,
                    "raw_stream_url": m3u8,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"{provider} extraction failed for {vid}: {last_err}")


def extract_savefiles(url_or_id: str) -> dict:
    target = url_or_id.strip()
    vid = extract_video_id(target)
    player_url = target if target.startswith("http") else f"https://savefiles.com/e/{vid}"
    last_err = None

    for px_idx in _direct_then_proxy_candidates(3):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.post(
                    "https://savefiles.com/dl",
                    data={"op": "embed", "file_code": vid, "auto": "1", "referer": ""},
                    headers={"Referer": player_url, "Origin": "https://savefiles.com"},
                    timeout=(8, 15),
                )
                r.raise_for_status()
                unpacked = _unpack_packer(r.text)
                m3u8 = None
                for area in (r.text, unpacked):
                    if not area:
                        continue
                    m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", area, re.IGNORECASE)
                    if m:
                        m3u8 = m.group(0)
                        break
                if not m3u8:
                    raise RuntimeError("No master.m3u8 found in SaveFiles /dl response")

                return {
                    "status": "success",
                    "provider": "savefiles",
                    "type": "hls",
                    "container": "application/vnd.apple.mpegurl",
                    "video_id": vid,
                    "title": vid,
                    "player_page": player_url,
                    "raw_stream_url": m3u8,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": "https://savefiles.com/"},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"SaveFiles extraction failed for {vid}: {last_err}")


def extract_vids_st(url_or_id: str) -> dict:
    target = url_or_id.strip()
    vid = extract_video_id(target)
    player_url = target if target.startswith("http") else f"https://vids.st/e/{vid}"
    last_err = None

    for px_idx in _direct_then_proxy_candidates(3):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            try:
                r = session.get(player_url, timeout=(8, 15), allow_redirects=True)
                r.raise_for_status()
                html_text = r.text
                final_url = str(r.url)

                url_m = re.search(r'const\s+url\s*=\s*"([^"]+)"', html_text)
                if not url_m:
                    raise RuntimeError("vids.st const url not found")
                stream_url = url_m.group(1).replace("\\/", "/")

                poster_m = re.search(r'const\s+poster\s*=\s*"([^"]+)"', html_text)
                poster = poster_m.group(1).replace("\\/", "/") if poster_m else None
                title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", html_text, re.IGNORECASE)
                title = title_m.group(1).strip() if title_m else vid
                is_hls = ".m3u8" in stream_url.lower()

                return {
                    "status": "success",
                    "provider": "vids_st",
                    "type": "hls" if is_hls else "mp4",
                    "container": "application/vnd.apple.mpegurl" if is_hls else "video/mp4",
                    "video_id": vid,
                    "title": title,
                    "poster_url": poster,
                    "player_page": final_url,
                    "raw_stream_url": stream_url,
                    "proxy_index": px_idx,
                    "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                    "required_headers": {"User-Agent": UA, "Referer": "https://vids.st/"},
                }
            except Exception as err:
                last_err = err
    raise RuntimeError(f"vids.st extraction failed for {vid}: {last_err}")


STREAMWISH_MIRRORS: List[str] = [
    "vibuxer.com",
    "dhcplay.com",
    "strwish.com",
    "awish.pro",
    "dwish.pro",
    "hlswish.com",
    "embedwish.com",
    "sfastwish.com",
    "flaswish.com",
    "cdnwish.com",
    "streamwish.to",
    "streamwish.com",
]


def extract_streamwish(url_or_id: str) -> dict:
    """Extract StreamWish HLS stream across active mirrors (direct-first -> proxy fallback)."""
    vid = extract_video_id(url_or_id)
    last_err = None

    for px_idx in _direct_then_proxy_candidates(3):
        for engine in ("cloudscraper", "requests"):
            if engine == "cloudscraper" and cloudscraper is None:
                continue
            session = _build_session(engine, proxy_index=px_idx)
            for mirror in STREAMWISH_MIRRORS:
                target = f"https://{mirror}/e/{vid}"
                try:
                    r = session.get(target, timeout=(6, 12), allow_redirects=True)
                    if r.status_code != 200 or len(r.text) < 1500:
                        continue
                    final_url = str(r.url)
                    unpacked = _unpack_packer(r.text)
                    m3u8 = None
                    for area in (unpacked, r.text):
                        if not area:
                            continue
                        # Match full URL or relative HLS path (e.g. "/stream/.../master.m3u8")
                        m = re.search(r"https?://[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*", area, re.IGNORECASE)
                        if m:
                            m3u8 = m.group(0)
                            break
                        m_rel = re.search(r"['\"](/[^\"'\s<>\\]+\.m3u8[^\"'\s<>\\]*)['\"]", area, re.IGNORECASE)
                        if m_rel:
                            m3u8 = urljoin(final_url, m_rel.group(1))
                            break
                    if not m3u8:
                        continue

                    parsed = urlparse(final_url)
                    origin_ref = f"{parsed.scheme}://{parsed.netloc}/"
                    title_m = re.search(r"<title[^>]*>([\s\S]*?)</title>", r.text, re.IGNORECASE)
                    title = title_m.group(1).strip() if title_m and title_m.group(1).strip() else vid

                    return {
                        "status": "success",
                        "provider": "streamwish",
                        "type": "hls",
                        "container": "application/vnd.apple.mpegurl",
                        "video_id": vid,
                        "title": title,
                        "mirror": origin_ref.rstrip("/"),
                        "player_page": final_url,
                        "raw_stream_url": m3u8,
                        "proxy_index": px_idx,
                        "proxy_used": PARSED_PROXIES[px_idx][1] if px_idx is not None else "direct",
                        "required_headers": {"User-Agent": UA, "Referer": origin_ref},
                    }
                except Exception as err:
                    last_err = err
    raise RuntimeError(f"StreamWish extraction failed for {vid}: {last_err}")


def extract_unified(url_or_id: str, explicit_provider: str = "") -> dict:
    provider = detect_provider(url_or_id, explicit_provider)
    if provider == "vidara":
        return extract_vidara(url_or_id)
    if provider == "lulustream":
        return extract_lulu(url_or_id)
    if provider == "streamwish":
        return extract_streamwish(url_or_id)
    if provider == "streamruby":
        return _extract_jwplayer_m3u8("streamruby", url_or_id)
    if provider == "vidmoly":
        return _extract_jwplayer_m3u8("vidmoly", url_or_id)
    if provider == "streamplay":
        return _extract_jwplayer_m3u8("streamplay", url_or_id)
    if provider == "voe":
        return extract_voe(url_or_id)
    if provider == "mixdrop":
        return extract_mixdrop(url_or_id)
    if provider == "streamtape":
        return extract_streamtape(url_or_id)
    if provider == "savefiles":
        return extract_savefiles(url_or_id)
    if provider == "vids_st":
        return extract_vids_st(url_or_id)
    if provider == "direct":
        return extract_direct_media(url_or_id)
    if provider == "byse":
        return extract_byse(url_or_id)
    if provider == "dood":
        return extract_dood(url_or_id)

    byse_err = None
    try:
        return extract_byse(url_or_id, retries=1)
    except Exception as e:
        byse_err = e

    try:
        return extract_dood(url_or_id)
    except Exception as dood_err:
        raise RuntimeError(f"Auto-extraction failed | Byse: {byse_err} | Dood: {dood_err}")


# ---------------------------------------------------------------------------
# Database Lookup (Local JSON or Remote DB_URL)
# ---------------------------------------------------------------------------

def _load_db() -> list:
    if os.path.exists(LOCAL_DB_FILE):
        try:
            with open(LOCAL_DB_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, list):
                    logger.info(f"Loaded local DB ({len(data)} entries) from {LOCAL_DB_FILE}")
                    return data
        except Exception as e:
            logger.warning(f"Local DB load failed: {e}")

    try:
        headers = {"User-Agent": UA}
        if GITHUB_TOKEN:
            headers["Authorization"] = f"Bearer {GITHUB_TOKEN}"
        r = _build_session("requests").get(DB_URL, headers=headers, timeout=20)
        r.raise_for_status()
        data = r.json()
        if isinstance(data, list):
            logger.info(f"Loaded remote DB ({len(data)} entries)")
            return data
    except Exception as e:
        logger.warning(f"Remote DB fetch failed: {e}")
    return []


def get_db() -> list:
    global _db, _db_fetched_at
    now = time.time()
    with _db_lock:
        if not _db or (now - _db_fetched_at) > DB_REFRESH_SECS:
            _db = _load_db()
            _db_fetched_at = now
        return _db


def find_in_db(query_id: str) -> Optional[dict]:
    q = query_id.strip().lower()
    for entry in get_db():
        if not isinstance(entry, dict):
            continue
        combo = str(entry.get("tmdb/imdb") or "").strip().lower()
        if not combo:
            continue
        if combo == q:
            return entry
        parts = [p.strip() for p in combo.split("/")]
        if q in parts:
            return entry
    return None


def supported_hosts_from_entry(entry: dict) -> List[Tuple[str, str]]:
    priority = {
        "vidara": 0,
        "lulustream": 1,
        "streamruby": 2,
        "streamwish": 3,
        "vidmoly": 4,
        "voe": 5,
        "savefiles": 6,
        "mixdrop": 7,
        "streamtape": 8,
        "vids_st": 9,
        "streamplay": 10,
        "byse": 11,
        "dood": 12,
    }
    hosts: List[Tuple[str, str]] = []
    for v in entry.values():
        if isinstance(v, str) and v.startswith("http"):
            prov = detect_provider(v)
            if prov in priority:
                hosts.append((prov, v))
    hosts.sort(key=lambda item: priority.get(item[0], 99))
    return hosts


# ---------------------------------------------------------------------------
# M3U8 Rewriter & Ad-Free HTML Player
# ---------------------------------------------------------------------------

def rewrite_m3u8(
    content: str, base_url: str, referer: str = "", proxy_index: Optional[int] = None
) -> str:
    lines: List[str] = []
    for raw_line in content.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("#"):
            def repl(m):
                full_uri = urljoin(base_url, m.group(1))
                return f'URI="{build_proxy_url(full_uri, referer, proxy_index)}"'
            lines.append(re.sub(r'URI="([^"]+)"', repl, line))
        else:
            full_url = urljoin(base_url, line)
            lines.append(build_proxy_url(full_url, referer, proxy_index))
    return "\n".join(lines)


def render_player_html(result: dict, proxied_stream_url: str) -> str:
    title = html_lib.escape(str(result.get("title") or result.get("video_id") or "Stream"))
    provider = html_lib.escape(str(result.get("provider") or "stream").upper())
    is_hls = result.get("type") == "hls"
    poster = html_lib.escape(str(result.get("poster_url") or ""))
    hls_script = '<script src="https://cdn.jsdelivr.net/npm/hls.js@latest"></script>' if is_hls else ""
    poster_attr = f'poster="{poster}"' if poster else ""

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no">
<title>{title}</title>
{hls_script}
<style>
  * {{ margin: 0; padding: 0; box-sizing: border-box; }}
  html, body {{ width: 100%; height: 100%; background: #000; overflow: hidden; font-family: system-ui, -apple-system, sans-serif; }}
  .wrap {{ position: relative; width: 100%; height: 100%; display: flex; align-items: center; justify-content: center; background: #000; }}
  video {{ width: 100%; height: 100%; object-fit: contain; background: #000; }}
  .badge {{
    position: absolute; top: 14px; left: 14px; z-index: 20;
    background: rgba(15, 23, 42, 0.8); color: #86efac;
    border: 1px solid rgba(134, 239, 172, 0.3); border-radius: 999px;
    padding: 5px 12px; font-size: 12px; font-weight: 600;
    pointer-events: none; transition: opacity 0.4s;
  }}
  #unmuteBtn {{
    display: none; position: absolute; top: 16px; right: 16px; z-index: 30;
    background: rgba(17, 24, 39, 0.9); color: #fff;
    border: 1px solid rgba(255,255,255,0.22); border-radius: 999px;
    padding: 9px 16px; font-size: 13px; font-weight: 600; cursor: pointer;
  }}
  #err {{
    display: none; position: fixed; inset: 0; z-index: 50;
    background: rgba(0,0,0,0.92); color: #f87171;
    align-items: center; justify-content: center; flex-direction: column;
    gap: 10px; padding: 24px; text-align: center; font-family: monospace;
  }}
  #err small {{ color: #a1a1aa; }}
</style>
</head>
<body>
<div class="wrap">
  <div class="badge" id="badge">{provider} • Ad-Free Same-IP Stream</div>
  <video id="v" autoplay controls playsinline {poster_attr}></video>
  <button id="unmuteBtn" onclick="unmute()">Click to Unmute</button>
</div>
<div id="err">
  <div>Stream playback error — token may have expired or source is unavailable.</div>
  <small>Reload the page to extract a fresh stream.</small>
</div>
<script>
  const streamUrl = {json.dumps(proxied_stream_url)};
  const isHls = {json.dumps(is_hls)};
  const video = document.getElementById("v");
  const errBox = document.getElementById("err");
  const unmuteBtn = document.getElementById("unmuteBtn");
  const badge = document.getElementById("badge");

  setTimeout(() => {{ badge.style.opacity = "0"; }}, 3500);
  function showError() {{ errBox.style.display = "flex"; }}
  function unmute() {{ video.muted = false; unmuteBtn.style.display = "none"; }}

  function tryAutoPlay() {{
    const p = video.play();
    if (p !== undefined) {{
      p.then(() => {{
        if (video.muted) unmuteBtn.style.display = "block";
      }}).catch(() => {{
        video.muted = true;
        video.play().then(() => {{ unmuteBtn.style.display = "block"; }}).catch(() => {{}});
      }});
    }}
  }}

  if (isHls && window.Hls && Hls.isSupported()) {{
    const hls = new Hls({{ enableWorker: true, lowLatencyMode: false, backBufferLength: 90 }});
    hls.loadSource(streamUrl);
    hls.attachMedia(video);
    hls.on(Hls.Events.MANIFEST_PARSED, tryAutoPlay);
    hls.on(Hls.Events.ERROR, (_, data) => {{
      if (data.fatal) {{
        if (data.type === Hls.ErrorTypes.NETWORK_ERROR) hls.startLoad();
        else if (data.type === Hls.ErrorTypes.MEDIA_ERROR) hls.recoverMediaError();
        else {{ hls.destroy(); showError(); }}
      }}
    }});
  }} else {{
    video.src = streamUrl;
    video.addEventListener("loadedmetadata", tryAutoPlay);
    video.onerror = showError;
  }}
</script>
</body>
</html>"""


def attach_proxy_urls(result: dict) -> dict:
    referer = result.get("required_headers", {}).get("Referer") or result.get("player_page") or ""
    px_idx = result.get("proxy_index")
    proxied = build_proxy_url(result["raw_stream_url"], referer, px_idx)
    base = _external_base_url()
    play_url = (
        f"{base}/play?url={quote(result.get('player_page') or result['video_id'], safe='')}"
        f"&provider={result['provider']}"
    )
    return {
        **result,
        "stream_url": proxied,
        "play_url": play_url,
    }


# ---------------------------------------------------------------------------
# Routes
# ---------------------------------------------------------------------------

@app.route("/")
def index():
    quick_url = request.args.get("url")
    if quick_url:
        try:
            res = attach_proxy_urls(extract_unified(quick_url, request.args.get("provider", "")))
            return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
        except Exception as e:
            return jsonify({"status": "error", "error": str(e)}), 502

    base = _external_base_url()
    return jsonify({
        "service": "merged-universal-stream-server",
        "status": "online",
        "proxies_configured": len(PARSED_PROXIES),
        "providers": [
            "dood", "byse", "vidara", "lulustream",
            "streamruby", "streamwish", "voe", "mixdrop", "streamtape",
            "vidmoly", "savefiles", "vids_st", "streamplay", "direct",
        ],
        "examples": [
            f"{base}/play?url=https://bysejikuar.com/e/8qdz2dlnzzv7/",
            f"{base}/play?url=https://dood.watch/e/yf1wzl7rq2yv",
            f"{base}/play?url=https://voe.sx/e/rmibbiuz1bmp",
            f"{base}/play?url=https://streamruby.com/embed-sj5uzlc0r8kl.html",
            f"{base}/play?url=https://mixdrop.ag/e/gn6mr3wnin4rz7",
        ],
    })


@app.route("/health")
@app.route("/healthz")
def health():
    return jsonify({"status": "healthy", "timestamp": time.time()})


@app.route("/extract")
@app.route("/api/extract")
def route_extract():
    target = request.args.get("url") or request.args.get("id")
    if not target:
        return jsonify({"status": "error", "error": "Missing 'url' or 'id' query parameter"}), 400
    try:
        res = attach_proxy_urls(extract_unified(target, request.args.get("provider", "")))
        return jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/play")
def route_play():
    target = request.args.get("url") or request.args.get("id")
    if not target:
        return jsonify({"status": "error", "error": "Missing 'url' or 'id' query parameter"}), 400
    try:
        res = attach_proxy_urls(extract_unified(target, request.args.get("provider", "")))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html")
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/dood/<path:target>")
def route_dood(target: str):
    if target.startswith("https:/") and not target.startswith("https://"):
        target = "https://" + target[7:]
    elif target.startswith("http:/") and not target.startswith("http://"):
        target = "http://" + target[6:]
    try:
        res = attach_proxy_urls(extract_dood(target))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/byse/<path:target>")
def route_byse(target: str):
    if target.startswith("https:/") and not target.startswith("https://"):
        target = "https://" + target[7:]
    elif target.startswith("http:/") and not target.startswith("http://"):
        target = "http://" + target[6:]
    try:
        res = attach_proxy_urls(extract_byse(target))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/v/<path:code>")
@app.route("/vidara/<path:code>")
def route_vidara(code: str):
    try:
        res = attach_proxy_urls(extract_vidara(code))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/e/<path:code>")
@app.route("/lulu/<path:code>")
def route_lulu(code: str):
    try:
        res = attach_proxy_urls(extract_lulu(code))
        return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
    except Exception as e:
        return jsonify({"status": "error", "error": str(e)}), 502


@app.route("/api/<path:query_id>")
def route_api(query_id: str):
    q = query_id.strip()
    if q.startswith("https:/") and not q.startswith("https://"):
        q = "https://" + q[7:]
    elif q.startswith("http:/") and not q.startswith("http://"):
        q = "http://" + q[6:]

    prov = detect_provider(q)
    if prov != "auto" or q.startswith("http"):
        try:
            res = attach_proxy_urls(extract_unified(q, "" if prov == "auto" else prov))
            return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
        except Exception as e:
            return jsonify({"status": "error", "error": str(e)}), 502

    entry = find_in_db(q)
    if not entry:
        if re.match(r"^[A-Za-z0-9]{8,20}$", q):
            try:
                res = attach_proxy_urls(extract_unified(q))
                return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
            except Exception:
                pass
        return jsonify({"status": "error", "error": f"ID '{q}' not found in database"}), 404

    hosts = supported_hosts_from_entry(entry)
    if not hosts:
        return jsonify({"status": "error", "error": "No Dood or Byse hosts found for this entry", "movie": entry}), 404

    last_err = None
    for host_prov, host_url in hosts:
        try:
            extracted = extract_unified(host_url, host_prov)
            extracted["title"] = entry.get("title") or extracted.get("title")
            extracted["tmdb_imdb"] = entry.get("tmdb/imdb")
            extracted["host_used"] = host_url
            res = attach_proxy_urls(extracted)
            return Response(render_player_html(res, res["stream_url"]), content_type="text/html") if wants_html() else jsonify(res)
        except Exception as e:
            last_err = e

    return jsonify({"status": "error", "error": f"All hosts failed: {last_err}"}), 502


@app.route("/proxy")
def route_proxy():
    target_url = request.args.get("url")
    if not target_url:
        return Response("Missing 'url' query parameter.", status=400)

    target_url = unquote(target_url)
    parsed = urlparse(target_url)
    if parsed.scheme not in ("http", "https"):
        return Response("Invalid URL scheme.", status=400)

    referer = unquote(request.args.get("ref", ""))
    px_param = request.args.get("px")
    px_idx: Optional[int] = None
    if px_param is not None and px_param.isdigit():
        val = int(px_param)
        if 0 <= val < len(PARSED_PROXIES):
            px_idx = val

    req_headers = {"User-Agent": UA, "Accept": "*/*"}
    if referer:
        req_headers["Referer"] = referer
        if any(h in referer.lower() for h in ("vidara.so", "lulustream.com", "lplaygo.com", "luluvdo.com", "lulu.st")):
            req_headers["Origin"] = referer.rstrip("/")
    range_header = request.headers.get("Range")
    if range_header:
        req_headers["Range"] = range_header

    try:
        sess = _build_session("requests", proxy_index=px_idx)
        upstream = sess.get(
            target_url,
            headers=req_headers,
            stream=True,
            timeout=(10, 30),
            allow_redirects=True,
        )

        content_type = upstream.headers.get("Content-Type", "")
        final_url = upstream.url or target_url
        is_m3u8 = (
            "mpegurl" in content_type.lower()
            or final_url.split("?")[0].lower().endswith(".m3u8")
        )

        if is_m3u8:
            text = upstream.text
            upstream.close()
            if text.lstrip().startswith("#EXTM3U"):
                rewritten = rewrite_m3u8(text, final_url, referer, px_idx)
                return Response(
                    rewritten,
                    status=200,
                    headers={
                        "Content-Type": "application/vnd.apple.mpegurl",
                        "Cache-Control": "no-cache",
                    },
                )
            return Response(text, status=upstream.status_code, content_type=content_type or "text/plain")

        resp_headers = {
            "Content-Type": content_type or "application/octet-stream",
            "Accept-Ranges": upstream.headers.get("Accept-Ranges", "bytes"),
            "Cache-Control": "no-cache",
        }
        for h in ("Content-Length", "Content-Range", "ETag", "Last-Modified"):
            if h in upstream.headers:
                resp_headers[h] = upstream.headers[h]

        def generate():
            try:
                for chunk in upstream.iter_content(chunk_size=65536):
                    if chunk:
                        yield chunk
            finally:
                upstream.close()

        return Response(
            stream_with_context(generate()),
            status=upstream.status_code,
            headers=resp_headers,
            direct_passthrough=True,
        )
    except Exception as e:
        logger.error(f"Proxy error for {target_url}: {e}")
        return Response(f"Proxy error: {e}", status=502)


if __name__ == "__main__":
    port = int(os.getenv("PORT", "7860"))
    logger.info(f"Starting merged Dood + Byse server on :{port} (direct single-IP mode)")
    app.run(host="0.0.0.0", port=port, debug=False, threaded=True)
