#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import os
import re
import uuid
import html
import shutil
import zipfile
import asyncio
import aiohttp
import aiofiles
import sqlite3
import logging
import json
import threading
import ipaddress
import base64
import mimetypes
from datetime import datetime, timezone
from urllib.parse import urlparse, urljoin, urldefrag
from bs4 import BeautifulSoup
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup, InputMediaDocument
from telegram.error import RetryAfter
from telegram.ext import (
    Application, CommandHandler, MessageHandler, filters,
    CallbackQueryHandler, ContextTypes
)
from telegram.constants import ParseMode, ChatAction
from flask import Flask

# ==================== CONFIG ====================
OWNER_NAME = "Devansh"
BOT_TOKEN = os.environ.get("BOT_TOKEN", "").strip()

MAX_ZIP_SIZE_BYTES = 45 * 1024 * 1024
MAX_FILE_SIZE_BYTES = 10 * 1024 * 1024
DOWNLOAD_TIMEOUT = 60
MAX_CONCURRENT_EXTRACTIONS = 3
MAX_EXTRA_PAGES = 5
MAX_ASSETS = 200
DB_FILE = "bot_database.db"
FLASK_PORT = int(os.environ.get("PORT", 10000))

extraction_semaphore = asyncio.Semaphore(MAX_CONCURRENT_EXTRACTIONS)
logging.basicConfig(level=logging.INFO, format="%(asctime)s - %(levelname)s - %(message)s")
logging.getLogger("httpx").setLevel(logging.WARNING)  # token logs mein na aaye
logger = logging.getLogger("devansh_extractor")

def get_db():
    conn = sqlite3.connect(DB_FILE, timeout=30)
    conn.execute("PRAGMA journal_mode=WAL;")
    return conn

def init_db():
    conn = get_db()
    conn.execute("""CREATE TABLE IF NOT EXISTS owner_logs (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        user_id INTEGER,
        url TEXT,
        size_bytes INTEGER,
        created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
    )""")
    conn.commit()
    conn.close()

init_db()

def safe_filename(s: str) -> str:
    return re.sub(r'[^A-Za-z0-9._-]', '_', s)[:140] or "file"

def is_data_url(u: str) -> bool:
    return u.strip().lower().startswith("data:")

def normalize_url(href: str, base_url: str):
    if not href:
        return None
    href = href.strip()
    if is_data_url(href):
        return href
    if href.startswith("//"):
        href = "https:" + href
    try:
        abs_u, _ = urldefrag(urljoin(base_url, href))
        return abs_u
    except Exception:
        return None

def is_same_domain(u: str, domain: str) -> bool:
    try:
        netloc = urlparse(u).netloc.lower()
        return bool(netloc) and (netloc == domain.lower() or netloc.endswith("." + domain.lower()))
    except Exception:
        return False

def classify_asset_folder(u: str, ctype: str = "") -> str:
    ext = os.path.splitext(urlparse(u).path)[1].lower()
    ct = (ctype or "").lower()
    if ext in {".woff", ".woff2", ".ttf", ".otf", ".eot"} or "font" in ct:
        return "assets/fonts"
    if ext == ".svg" or "image/svg" in ct:
        return "assets/svg"
    if ext == ".ico" or "icon" in u.lower():
        return "assets/icons"
    if ext in {".mp4", ".webm", ".ogg", ".mp3", ".wav", ".m3u8"} or "video/" in ct or "audio/" in ct:
        return "assets/media"
    if ext in {".png", ".jpg", ".jpeg", ".gif", ".webp", ".avif", ".bmp"} or "image/" in ct:
        return "assets/images"
    return "assets/other"

def progress_bar(frac: float, length: int = 10) -> str:
    frac = max(0.0, min(1.0, frac))
    return "█" * int(frac * length) + "░" * (length - int(frac * length))

class SafeConnector(aiohttp.TCPConnector):
    """Private/internal addresses ko block karta hai."""
    async def _resolve_host(self, *args, **kwargs):
        infos = await super()._resolve_host(*args, **kwargs)
        for i in infos:
            if not ipaddress.ip_address(i["host"]).is_global:
                raise OSError("Private address blocked")
        return infos

async def fetch_capped(session, url, headers, max_bytes=MAX_FILE_SIZE_BYTES):
    async with session.get(url, headers=headers, timeout=aiohttp.ClientTimeout(total=DOWNLOAD_TIMEOUT)) as resp:
        resp.raise_for_status()
        chunks, total = [], 0
        async for chunk in resp.content.iter_chunked(65536):
            total += len(chunk)
            if total > max_bytes:
                raise ValueError(f"File exceeds {max_bytes // 1024} KB limit")
            chunks.append(chunk)
        return b"".join(chunks), resp.headers.get("Content-Type", ""), resp.charset or "utf-8"

def rewrite_css(css_text: str, css_url: str, base_url: str):
    assets, imports = set(), set()
    for m in re.finditer(r"@import\s+(?:url\()?['\"]?([^'\")\s;]+)['\"]?\)?", css_text, flags=re.IGNORECASE):
        u = normalize_url(m.group(1), css_url or base_url)
        if u and not is_data_url(u):
            imports.add(u)

    def repl(m):
        orig = m.group(1).strip(" '\"")
        if is_data_url(orig):
            return f"url('{orig}')"
        abs_u = normalize_url(orig, css_url or base_url)
        if not abs_u:
            return f"url('{orig}')"
        assets.add(abs_u)
        return f"url('{abs_u}')"

    return re.sub(r"url\(([^)]+)\)", repl, css_text, flags=re.IGNORECASE), assets, imports

def make_offline_page(soup, workdir, downloaded, js_sources):
    """Ek akeli HTML file jisme CSS aur images andar hi hoti hain."""
    def data_uri(rel):
        mime = mimetypes.guess_type(rel)[0] or "application/octet-stream"
        with open(os.path.join(workdir, rel), "rb") as f:
            return f"data:{mime};base64,{base64.b64encode(f.read()).decode()}"

    def inline_css(text):
        for a_url, rel in downloaded.items():
            text = text.replace(f"url('{a_url}')", f"url('{data_uri(rel)}')")
        return text

    page = BeautifulSoup(str(soup), "html.parser")
    for link in page.find_all("link", href=True):
        if link["href"].startswith("../css/"):
            with open(os.path.join(workdir, link["href"][3:]), encoding="utf-8") as f:
                style = page.new_tag("style")
                style.string = inline_css(f.read())
            if link.get("media"):
                style["media"] = link["media"]
            link.replace_with(style)
    for tag in page.find_all(src=True):
        if tag["src"].startswith("../js/"):
            tag["src"] = js_sources.get(tag["src"][3:], tag["src"])
        elif tag["src"].startswith("../assets/"):
            tag["src"] = data_uri(tag["src"][3:])
            tag.attrs.pop("srcset", None)
    if not page.find("meta", charset=True) and page.head:
        page.head.insert(0, page.new_tag("meta", charset="utf-8"))
    else:
        for meta in page.find_all("meta", charset=True):
            meta["charset"] = "utf-8"
    with open(os.path.join(workdir, "page.html"), "w", encoding="utf-8") as f:
        f.write(str(page))

async def process_url(url: str, workdir: str, progress_cb=None):
    headers = {"User-Agent": "Mozilla/5.0 (compatible; DevanshExtractor/1.0)"}
    folders = [
        "html", "css", "js",
        "assets/images", "assets/media", "assets/fonts", "assets/icons", "assets/svg", "assets/other",
        "metadata", "extra"
    ]
    for sub in folders:
        os.makedirs(os.path.join(workdir, sub), exist_ok=True)

    if not url.startswith(("http://", "https://")):
        url = "https://" + url
    # share/short links: redirect ke baad wala asli URL use karo
    async with aiohttp.ClientSession(connector=SafeConnector()) as s:
        async with s.get(url, headers=headers, timeout=aiohttp.ClientTimeout(total=DOWNLOAD_TIMEOUT)) as r:
            url = str(r.url)
    parsed = urlparse(url)
    base_url = f"{parsed.scheme}://{parsed.netloc}"
    base_domain = parsed.netloc
    downloaded = {}
    js_sources = {}
    manifest = {
        "owner": OWNER_NAME,
        "source_url": url,
        "extracted_at_utc": datetime.now(timezone.utc).isoformat(),
        "pages": [], "css": [], "js": [], "assets": [], "metadata": [], "extra": []
    }

    async with aiohttp.ClientSession(connector=SafeConnector()) as session:
        if progress_cb:
            await progress_cb("Fetching HTML...", 0.05)

        raw_html, _, enc = await fetch_capped(session, url, headers)
        html_text = raw_html.decode(enc or "utf-8", errors="ignore")
        async with aiofiles.open(os.path.join(workdir, "html", "index_original.html"), "w", encoding="utf-8") as f:
            await f.write(html_text)

        soup = BeautifulSoup(html_text, "html.parser")
        css_queue, js_urls, page_urls = [], [], []
        asset_urls = set()

        for link in soup.find_all("link", href=True):
            rel = " ".join(link.get("rel", [])).lower()
            abs_u = normalize_url(link["href"], url)
            if not abs_u or is_data_url(abs_u):
                continue
            if "stylesheet" in rel:
                css_queue.append((link, abs_u))
            elif "icon" in rel or "manifest" in rel:
                asset_urls.add(abs_u)

        for sc in soup.find_all("script", src=True):
            abs_u = normalize_url(sc["src"], url)
            if abs_u and not is_data_url(abs_u):
                js_urls.append((sc, abs_u))

        for tag_name, attr in [
            ("img", "src"), ("img", "data-src"), ("img", "data-bg"),
            ("source", "src"), ("video", "src"), ("video", "poster"),
            ("audio", "src"), ("iframe", "src"), ("embed", "src"), ("object", "data")
        ]:
            for t in soup.find_all(tag_name):
                abs_u = normalize_url(t.get(attr), url)
                if abs_u and not is_data_url(abs_u):
                    asset_urls.add(abs_u)

        for t in soup.find_all(attrs={"srcset": True}):
            for part in t["srcset"].split(","):
                abs_u = normalize_url(part.strip().split(" ")[0], url)
                if abs_u and not is_data_url(abs_u):
                    asset_urls.add(abs_u)

        for t in soup.find_all(style=True):
            _, u_set, _ = rewrite_css(t["style"], url, base_url)
            asset_urls.update(u_set)

        for a in soup.find_all("a", href=True):
            abs_u = normalize_url(a["href"], url)
            if abs_u and is_same_domain(abs_u, base_domain) and abs_u not in page_urls and abs_u != url:
                page_urls.append(abs_u)
                if len(page_urls) >= MAX_EXTRA_PAGES:
                    break

        for name, m_url in [("robots.txt", urljoin(base_url, "/robots.txt")), ("sitemap.xml", urljoin(base_url, "/sitemap.xml"))]:
            try:
                b, _, _ = await fetch_capped(session, m_url, headers, max_bytes=2 * 1024 * 1024)
                rel = f"metadata/{name}"
                async with aiofiles.open(os.path.join(workdir, rel), "wb") as f:
                    await f.write(b)
                manifest["metadata"].append(rel)
            except Exception:
                pass

        json_ld = [s.string.strip() for s in soup.find_all("script", type="application/ld+json") if s.string and s.string.strip()]
        if json_ld:
            rel = "metadata/json_ld.json"
            async with aiofiles.open(os.path.join(workdir, rel), "w", encoding="utf-8") as f:
                await f.write(json.dumps(json_ld, indent=2, ensure_ascii=False))
            manifest["metadata"].append(rel)

        seen_css, css_idx = set(), 0
        while css_queue and css_idx < 50:
            link_tag, css_url = css_queue.pop(0)
            if css_url in seen_css:
                continue
            seen_css.add(css_url)
            css_idx += 1
            if progress_cb:
                await progress_cb(f"CSS #{css_idx}...", 0.25)
            try:
                b, _, e = await fetch_capped(session, css_url, headers)
                rewritten, found_assets, imports = rewrite_css(b.decode(e or "utf-8", errors="ignore"), css_url, base_url)
                asset_urls.update(found_assets)
                for imp in imports:
                    if imp not in seen_css:
                        css_queue.append((None, imp))
                fname = f"style_{css_idx}_{safe_filename(os.path.basename(urlparse(css_url).path) or 'sheet.css')}"
                if not fname.endswith(".css"):
                    fname += ".css"
                rel = f"css/{fname}"
                async with aiofiles.open(os.path.join(workdir, rel), "w", encoding="utf-8") as f:
                    await f.write(rewritten)
                manifest["css"].append(rel)
                if link_tag is not None:
                    link_tag["href"] = f"../{rel}"
                try:
                    mb, _, _ = await fetch_capped(session, css_url + ".map", headers, max_bytes=3 * 1024 * 1024)
                    map_rel = f"extra/{safe_filename(fname)}.map"
                    async with aiofiles.open(os.path.join(workdir, map_rel), "wb") as f:
                        await f.write(mb)
                    manifest["extra"].append(map_rel)
                except Exception:
                    pass
            except Exception:
                pass

        for idx, (sc, js_url) in enumerate(js_urls[:100], start=1):
            if progress_cb:
                await progress_cb(f"JS {idx}/{len(js_urls)}...", 0.45)
            try:
                b, _, _ = await fetch_capped(session, js_url, headers)
                fname = f"script_{idx}_{safe_filename(os.path.basename(urlparse(js_url).path) or 'bundle.js')}"
                if not fname.endswith(".js"):
                    fname += ".js"
                rel = f"js/{fname}"
                async with aiofiles.open(os.path.join(workdir, rel), "wb") as f:
                    await f.write(b)
                manifest["js"].append(rel)
                sc["src"] = f"../{rel}"
                js_sources[rel] = js_url
                try:
                    mb, _, _ = await fetch_capped(session, js_url + ".map", headers, max_bytes=3 * 1024 * 1024)
                    map_rel = f"extra/{safe_filename(fname)}.map"
                    async with aiofiles.open(os.path.join(workdir, map_rel), "wb") as f:
                        await f.write(mb)
                    manifest["extra"].append(map_rel)
                except Exception:
                    pass
            except Exception:
                pass

        asset_list = list(asset_urls)[:MAX_ASSETS]
        total_bytes = 0
        for i, a_url in enumerate(asset_list, start=1):
            if progress_cb and i % 5 == 0:
                await progress_cb(f"Assets {i}/{len(asset_list)}...", 0.5 + 0.35 * (i / max(1, len(asset_list))))
            try:
                b, ctype, _ = await fetch_capped(session, a_url, headers)
                total_bytes += len(b)
                if total_bytes > 100 * 1024 * 1024:
                    break
                folder = classify_asset_folder(a_url, ctype)
                base_n = safe_filename(os.path.basename(urlparse(a_url).path) or "asset.bin")
                if not os.path.splitext(base_n)[1]:
                    base_n += mimetypes.guess_extension(ctype.split(";")[0].strip()) or ".txt"
                rel = f"{folder}/{i}_{base_n}"
                async with aiofiles.open(os.path.join(workdir, rel), "wb") as f:
                    await f.write(b)
                downloaded[a_url] = rel
                manifest["assets"].append(rel)
            except Exception:
                pass

        for tag in soup.find_all(src=True):
            abs_u = normalize_url(tag["src"], url)
            if abs_u in downloaded:
                tag["src"] = "../" + downloaded[abs_u]

        # relative links ko poora URL banao
        for a in soup.find_all("a", href=True):
            if not a["href"].startswith("#"):
                a["href"] = normalize_url(a["href"], url) or a["href"]
        make_offline_page(soup, workdir, downloaded, js_sources)

        async with aiofiles.open(os.path.join(workdir, "html", "index.html"), "w", encoding="utf-8") as f:
            await f.write(soup.prettify())
        manifest["pages"].append("html/index.html")

        for p_idx, p_url in enumerate(page_urls, start=1):
            try:
                pb, _, _ = await fetch_capped(session, p_url, headers, max_bytes=3 * 1024 * 1024)
                rel = f"html/page_{p_idx}_{safe_filename(urlparse(p_url).path or 'page')}.html"
                async with aiofiles.open(os.path.join(workdir, rel), "wb") as f:
                    await f.write(pb)
                manifest["pages"].append(rel)
            except Exception:
                pass

        async with aiofiles.open(os.path.join(workdir, "metadata", "manifest.json"), "w", encoding="utf-8") as f:
            await f.write(json.dumps(manifest, indent=2, ensure_ascii=False))

        async with aiofiles.open(os.path.join(workdir, "README.txt"), "w", encoding="utf-8") as f:
            await f.write(
                f"Owner: {OWNER_NAME}\nURL: {url}\nPages: {len(manifest['pages'])}\n"
                f"CSS: {len(manifest['css'])}\nJS: {len(manifest['js'])}\n"
                f"Assets: {len(manifest['assets'])}\nMetadata: {len(manifest['metadata'])}\n"
                f"Extra: {len(manifest['extra'])}\n"
            )

        if progress_cb:
            await progress_cb("Creating ZIP...", 0.95)

        zip_name = f"{workdir}.zip"
        with zipfile.ZipFile(zip_name, "w", zipfile.ZIP_DEFLATED) as zf:
            for root, _, files in os.walk(workdir):
                for file in files:
                    full = os.path.join(root, file)
                    zf.write(full, os.path.relpath(full, workdir))
        return zip_name, os.path.getsize(zip_name)

flask_app = Flask(__name__)

@flask_app.route("/")
@flask_app.route("/health")
def health():
    return "OK", 200

def run_flask():
    flask_app.run(host="0.0.0.0", port=FLASK_PORT)

async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(
        f"<b>{html.escape(OWNER_NAME)} Extractor Ready.</b> Koi bhi URL bhejo.",
        parse_mode=ParseMode.HTML
    )

async def handle_url(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.message
    if not msg or not msg.text or msg.text.startswith("/"):
        return
    m = re.search(r'https?://[^\s]+|www\.[^\s]+', msg.text.strip())
    if not m:
        return
    url = m.group(0)
    if not url.startswith("http"):
        url = "https://" + url

    pending = context.bot_data.setdefault("pending_urls", {})
    token = uuid.uuid4().hex[:12]
    pending[token] = url
    kb = InlineKeyboardMarkup([[
        InlineKeyboardButton("Extract Now", callback_data=f"ext_{token}"),
        InlineKeyboardButton("Cancel", callback_data="cancel")
    ]])
    await msg.reply_text(f"URL: <code>{html.escape(url)}</code>", parse_mode=ParseMode.HTML, reply_markup=kb)

# ==================== CHAT MEIN FILES ====================
ZIP_KEEP_SECONDS = 30 * 60
FILES_PER_CLICK = 100
cleanup_tasks = set()

def chat_files(zip_path):
    with zipfile.ZipFile(zip_path) as zf:
        # Telegram khali file accept nahi karta; .map files kisi kaam ki nahi
        names = [i.filename for i in zf.infolist() if i.file_size > 0 and not i.filename.endswith(".map")]
    return sorted(names, key=lambda n: (n != "page.html", n))

def chat_name(path):
    # Telegram mein folder nahi hote, isliye folder ka naam file ke naam mein
    name = path.replace("/", "_")
    return name if os.path.splitext(name)[1] else name + ".txt"

async def delete_later(zips, token):
    await asyncio.sleep(ZIP_KEEP_SECONDS)
    path = zips.pop(token, None)
    if path and os.path.exists(path):
        os.remove(path)

async def send_batch(message, batch):
    for attempt in range(5):
        try:
            if len(batch) == 1:
                name, data = batch[0]
                await message.reply_document(document=data, filename=name, write_timeout=120)
            else:
                await message.reply_media_group(
                    media=[InputMediaDocument(media=data, filename=name) for name, data in batch],
                    write_timeout=120
                )
            return
        except RetryAfter as e:
            if attempt == 4:
                raise
            wait = e.retry_after
            await asyncio.sleep(getattr(wait, "total_seconds", lambda: wait)() + 1)

async def send_files(message, context, token, start_at):
    zip_path = context.bot_data.get("zips", {}).get(token)
    if not zip_path or not os.path.exists(zip_path):
        await message.reply_text("Files expire ho gayi. URL dobara bhejo.")
        return
    busy = context.bot_data.setdefault("busy", set())
    if token in busy:
        return
    busy.add(token)
    try:
        names = chat_files(zip_path)
        chunk = names[start_at:start_at + FILES_PER_CLICK]
        batch, size = [], 0
        with zipfile.ZipFile(zip_path) as zf:
            for name in chunk:
                data = zf.read(name)
                if batch and (len(batch) == 10 or size + len(data) > 40 * 1024 * 1024):
                    await send_batch(message, batch)
                    await asyncio.sleep(3)
                    batch, size = [], 0
                batch.append((chat_name(name), data))
                size += len(data)
        if batch:
            await send_batch(message, batch)
        next_at = start_at + len(chunk)
        if next_at < len(names):
            await message.reply_text(
                f"{next_at}/{len(names)} files bhej di.",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("Aur bhejo", callback_data=f"more_{token}_{next_at}")
                ]])
            )
        else:
            await message.reply_text(f"Saari {len(names)} files aa gayi. Website dekhne ke liye page.html ko Chrome mein kholo.")
    except Exception as e:
        logger.error(f"Sending files failed: {e}")
        await message.reply_text(f"Files bhejne mein error: {str(e)[:150]}")
    finally:
        busy.discard(token)

async def callback_router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    if query.data == "cancel":
        await query.edit_message_text("Cancelled.")
        return
    if query.data.startswith("more_"):
        _, token, start_at = query.data.split("_")
        await send_files(query.message, context, token, int(start_at))
        return
    if not query.data.startswith("ext_"):
        return
    url = context.bot_data.get("pending_urls", {}).pop(query.data[4:], None)
    if not url:
        await query.edit_message_text("Expired.")
        return

    token = query.data[4:]
    await query.edit_message_text("Queue mein hai...")
    async with extraction_semaphore:
        workdir = f"website_{safe_filename(urlparse(url).netloc)}_{uuid.uuid4().hex[:8]}"
        zip_path = None
        keep_zip = False

        async def progress(status, frac):
            try:
                await query.edit_message_text(
                    f"<b>Extracting...</b>\n{html.escape(status)}\n<code>{progress_bar(frac)}</code> {int(frac*100)}%",
                    parse_mode=ParseMode.HTML
                )
            except Exception:
                pass

        try:
            await context.bot.send_chat_action(chat_id=query.message.chat_id, action=ChatAction.TYPING)
            zip_path, size = await process_url(url, workdir, progress)
            conn = get_db()
            conn.execute("INSERT INTO owner_logs (user_id, url, size_bytes) VALUES (?, ?, ?)", (query.from_user.id, url, size))
            conn.commit()
            conn.close()

            token = query.data[4:]
            zips = context.bot_data.setdefault("zips", {})
            zips[token] = zip_path
            keep_zip = True
            task = asyncio.create_task(delete_later(zips, token))
            cleanup_tasks.add(task)
            task.add_done_callback(cleanup_tasks.discard)
            await query.edit_message_text(f"Extract ho gaya, files bhej raha hoon...\n{url}")
        except Exception as e:
            logger.error(f"Extraction failed for {url}: {e}")
            await query.edit_message_text(f"Failed: <code>{html.escape(str(e)[:200])}</code>", parse_mode=ParseMode.HTML)
        finally:
            shutil.rmtree(workdir, ignore_errors=True)
            zip_file = f"{workdir}.zip"
            if not keep_zip and os.path.exists(zip_file):
                try:
                    os.remove(zip_file)
                except Exception:
                    pass

    if token in context.bot_data.get("zips", {}):
        await send_files(query.message, context, token, 0)

def main():
    if not BOT_TOKEN:
        raise RuntimeError("BOT_TOKEN environment variable set karo.")
    threading.Thread(target=run_flask, daemon=True).start()
    app_bot = Application.builder().token(BOT_TOKEN).concurrent_updates(True).build()
    app_bot.add_handler(CommandHandler("start", start))
    app_bot.add_handler(CallbackQueryHandler(callback_router))
    app_bot.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, handle_url))
    app_bot.run_polling()

if __name__ == "__main__":
    main()
