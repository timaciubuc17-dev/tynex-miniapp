from datetime import datetime, timedelta
from collections import OrderedDict
import hashlib
import hmac
import html
import io
import json
import os
import random
import re
import sqlite3
import threading
import time
import shutil
import signal
import ipaddress
import tempfile
from urllib.parse import parse_qsl, urlparse
from flask import Flask, jsonify, request, has_request_context
import requests

try:
    import jwt  # PyJWT[crypto], required only when Firebase auth is configured
except ImportError:
    jwt = None
import telebot
from telebot import types
from telebot.handler_backends import ContinueHandling

try:
    import qrcode
    from qrcode.constants import ERROR_CORRECT_M

    QR_AVAILABLE = True
except ImportError:
    qrcode = None
    ERROR_CORRECT_M = None
    QR_AVAILABLE = False


import logging
import secrets
import sys
from contextlib import contextmanager, closing
from types import SimpleNamespace
from datetime import timezone
from decimal import Decimal, DefaultContext, getcontext
from concurrent.futures import ThreadPoolExecutor
from zoneinfo import ZoneInfo
from flask import send_from_directory
from cryptography import x509
from werkzeug.exceptions import HTTPException
import phonenumbers

DefaultContext.prec = getcontext().prec = 80
os.umask(0o077)
telebot.logger.setLevel(logging.CRITICAL)
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
ENV_FILE = os.path.join(BASE_DIR, ".env")
ORDERS_FILE = os.path.join(BASE_DIR, "orders_history.json")
WALLETS_FILE = os.path.join(BASE_DIR, "saved_wallets.json")
BACKUP_INTERVAL_SECONDS = 6 * 3600
KEEP_BACKUPS_COUNT = 7


def load_dotenv_file(path):
    if not os.path.exists(path):
        return
    try:
        with open(path, "r", encoding="utf-8") as f:
            for raw_line in f:
                line = raw_line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                key, value = line.split("=", 1)
                key = key.strip()
                value = value.strip().strip('"').strip("'")
                if key and key not in os.environ:
                    os.environ[key] = value
    except Exception:
        pass


load_dotenv_file(ENV_FILE)
DB_FILE = os.getenv("TYNEX_DB_FILE") or os.path.join(BASE_DIR,"tynex.db")
DATA_DIR = os.path.dirname(os.path.abspath(DB_FILE))
BACKUPS_DIR = os.path.join(DATA_DIR,"backups")
PENDING_ORDER_JOURNAL_DIR = os.path.join(DATA_DIR,"pending_order_journal")

TOKEN = os.environ.get("TYNEX_BOT_TOKEN", "").strip()
CHANGENOW_API_KEY = os.environ.get("CHANGENOW_API_KEY", "").strip()
CN_BASE_URL = "https://api.changenow.io/v2"
WEBAPP_URL = os.environ.get("TYNEX_WEBAPP_URL", os.getenv("WEBAPP_URL","")).strip()
STALE_WAITING_HOURS = 3
DRAFT_TTL_MINUTES = 45
DRAFT_SWEEP_INTERVAL_SECONDS = 300

INIT_DATA_MAX_AGE_SECONDS = min(3600, max(60, int(os.getenv("TYNEX_INIT_DATA_MAX_AGE", "900"))))
TYNEX_OWNER_ID = os.getenv("TYNEX_OWNER_ID", "").strip()
if not TYNEX_OWNER_ID:
    raise RuntimeError("Set TYNEX_OWNER_ID in the environment or .env")
ADMIN_IDS = frozenset(
    {TYNEX_OWNER_ID}
    | {s.strip() for s in os.getenv("TYNEX_ADMIN_IDS", os.getenv("ADMIN_IDS", "")).split(",") if s.strip()}
)
if any(not re.fullmatch(r"[1-9][0-9]{0,15}", uid) for uid in ADMIN_IDS):
    raise RuntimeError("Invalid administrator list")


def webapp_origin(url):
    try:
        parsed = urlparse(url)
        host = parsed.hostname
        port = parsed.port
        if (parsed.scheme != "https" or not host or "#" in url or "@" in parsed.netloc
                or parsed.netloc.endswith(":") or port == 0 or "\\" in url
                or any(ch.isspace() or not ch.isprintable() for ch in url)):
            raise ValueError
        if ":" in host:
            if not re.fullmatch(r"\[[0-9a-fA-F:.]+\](?::[0-9]+)?", parsed.netloc):
                raise ValueError
            host = f"[{ipaddress.IPv6Address(host)}]"
        else:
            host = host.encode("idna").decode("ascii").lower()
            if len(host) > 253 or not all(
                re.fullmatch(r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?", label)
                for label in host.split(".")
            ):
                raise ValueError
            if re.fullmatch(r"(?:[0-9]+|0x[0-9a-f]+)", host.split(".")[-1]):
                ipaddress.IPv4Address(host)
        return "https://" + host + (f":{port}" if port and port != 443 else "")
    except ValueError as exc:
        raise RuntimeError("Check the TYNEX_WEBAPP_URL HTTPS address and port. Remove any credentials or URL fragment") from exc


ORIGIN = webapp_origin(WEBAPP_URL)
# If no support chat is configured, tickets go to the owner in a private chat.
# Set TYNEX_SUPPORT_CHAT_ID in .env to use another chat, such as a private group.
TYNEX_SUPPORT_CHAT_ID = os.environ.get("TYNEX_SUPPORT_CHAT_ID", "").strip() or TYNEX_OWNER_ID
# Public Firebase Web configuration. Values can be overridden in .env.
# The Firebase Web API key is public. Keep secret credentials (bot and ChangeNOW keys)
# on the server and never send them to the browser.
FIREBASE_API_KEY = os.environ.get("TYNEX_FIREBASE_API_KEY", "").strip()
FIREBASE_AUTH_DOMAIN = os.environ.get("TYNEX_FIREBASE_AUTH_DOMAIN", "").strip()
FIREBASE_PROJECT_ID = os.environ.get("TYNEX_FIREBASE_PROJECT_ID", "").strip()
FIREBASE_STORAGE_BUCKET = os.environ.get("TYNEX_FIREBASE_STORAGE_BUCKET", "").strip()
FIREBASE_MESSAGING_SENDER_ID = os.environ.get("TYNEX_FIREBASE_MESSAGING_SENDER_ID", "").strip()
FIREBASE_APP_ID = os.environ.get("TYNEX_FIREBASE_APP_ID", "").strip()
FIREBASE_MEASUREMENT_ID = os.environ.get("TYNEX_FIREBASE_MEASUREMENT_ID", "").strip()

if not TOKEN or not CHANGENOW_API_KEY:
    raise RuntimeError(
        "Missing TYNEX_BOT_TOKEN or CHANGENOW_API_KEY. "
        f"Set them in the environment or in {ENV_FILE}."
    )

bot = telebot.TeleBot(TOKEN, threaded=True, num_threads=8)
state_lock = threading.Lock()
ASSETS = {
    "BTC": {"ticker": "btc", "network": "btc", "net_name": "Bitcoin", "eta": "~15–40 min"},
    "ETH": {"ticker": "eth", "network": "eth", "net_name": "Ethereum (ERC20)", "eta": "~2–5 min"},
    "USDT (TRC20)": {"ticker": "usdt", "network": "trx", "net_name": "TRON (TRC20)", "eta": "~1–3 min"},
    "USDT (ERC20)": {"ticker": "usdt", "network": "eth", "net_name": "Ethereum (ERC20)", "eta": "~2–5 min"},
    "USDC (ERC20)": {"ticker": "usdc", "network": "eth", "net_name": "Ethereum (ERC20)", "eta": "~2–5 min"},
    "USDC (TRC20)": {"ticker": "usdc", "network": "trx", "net_name": "TRON (TRC20)", "eta": "~1–3 min"},
    "SOL": {"ticker": "sol", "network": "sol", "net_name": "Solana", "eta": "~1–2 min"},
    "TON": {"ticker": "ton", "network": "ton", "net_name": "TON", "eta": "~1–3 min"},
    "LTC": {"ticker": "ltc", "network": "ltc", "net_name": "Litecoin", "eta": "~5–15 min"},
    "TRX": {"ticker": "trx", "network": "trx", "net_name": "TRON", "eta": "~1–3 min"},
    "BNB": {"ticker": "bnb", "network": "bsc", "net_name": "BNB Smart Chain (BEP20)", "eta": "~2–4 min"},
    "XRP": {"ticker": "xrp", "network": "xrp", "net_name": "XRP Ledger", "eta": "~1–3 min"},
    "ADA": {"ticker": "ada", "network": "ada", "net_name": "Cardano", "eta": "~3–8 min"},
    "DOGE": {"ticker": "doge", "network": "doge", "net_name": "Dogecoin", "eta": "~5–15 min"},
    "POL (Polygon)": {"ticker": "pol", "network": "polygon", "net_name": "Polygon", "eta": "~2–5 min"},
    "DAI": {"ticker": "dai", "network": "eth", "net_name": "Ethereum (ERC20)", "eta": "~2–5 min"},
    "LINK": {"ticker": "link", "network": "eth", "net_name": "Ethereum (ERC20)", "eta": "~2–5 min"},
    "DOT": {"ticker": "dot", "network": "dot", "net_name": "Polkadot", "eta": "~3–7 min"},
    "AVAX": {"ticker": "avax", "network": "cchain", "net_name": "Avalanche C-Chain", "eta": "~2–4 min"},
    "SHIB": {"ticker": "shib", "network": "eth", "net_name": "Ethereum (ERC20)", "eta": "~2–5 min"},
    "XLM": {"ticker": "xlm", "network": "xlm", "net_name": "Stellar", "eta": "~1–5 min"},
}

ASSET_CATEGORIES = {
    "popular": (
        "Popular",
        ["BTC", "ETH", "USDT (TRC20)", "SOL", "TON", "BNB", "XRP", "DOGE"],
    ),
    "stables": (
        "Stablecoins",
        ["USDT (TRC20)", "USDT (ERC20)", "USDC (ERC20)", "USDC (TRC20)", "DAI"],
    ),
    "evm": (
        "EVM networks",
        [
            "ETH",
            "USDT (ERC20)",
            "USDC (ERC20)",
            "BNB",
            "POL (Polygon)",
            "DAI",
            "LINK",
            "AVAX",
            "SHIB",
        ],
    ),
    "all": ("All", list(ASSETS.keys())),
}

NETWORK_NOTES = {
    "USDT (TRC20)": "TRON (TRC20) addresses start with <b>T</b>. Keep enough <b>TRX</b> in your wallet to cover the network fee.",
    "USDC (TRC20)": "TRON (TRC20) addresses start with <b>T</b>. Make sure the wallet supports USDC TRC20 and holds enough <b>TRX</b>.",
    "USDT (ERC20)": "Ethereum (ERC20) addresses start with <b>0x...</b>. Network fees are paid in <b>ETH</b>.",
    "USDC (ERC20)": "Ethereum (ERC20) addresses start with <b>0x...</b>. Network fees are paid in <b>ETH</b>.",
    "DAI": "Ethereum (ERC20) addresses start with <b>0x...</b>. Network fees are paid in <b>ETH</b>.",
    "LINK": "Ethereum (ERC20) addresses start with <b>0x...</b>. Network fees are paid in <b>ETH</b>.",
    "SHIB": "Ethereum (ERC20) addresses start with <b>0x...</b>. Network fees are paid in <b>ETH</b>.",
    "POL (Polygon)": "Polygon addresses start with <b>0x...</b>. Select Polygon in the receiving wallet.",
    "BNB": "BNB Smart Chain (BEP20) addresses start with <b>0x...</b>. Network fees are paid in <b>BNB</b>.",
    "TRX": "TRON addresses start with <b>T</b>.",
    "SOL": "Solana uses base58 addresses without a 0x prefix. Transfers are usually fast.",
    "TON": "On TON, check whether you need a <b>Memo / Comment</b> when sending to an exchange or account.",
    "XRP": "XRP Ledger addresses start with <b>r</b>. When sending to an exchange, include a <b>Destination Tag</b>, if the platform requires one.",
    "AVAX": "Avalanche C-Chain addresses start with <b>0x...</b>.",
}


MEMO_REQUIRED_ASSETS = {"TON", "XRP", "XLM"}
NETWORK_NOTES["XLM"] = "Stellar: check whether the recipient requires a memo."
FLOW_LABELS = {
    "standard": "Standard (floating rate)",
    "fixed-rate": "Fixed-rate (locked rate)",
}

STATUS_ICONS = {
    "new": "🆕",
    "waiting": "⏳",
    "confirming": "🔎",
    "chain_check": "🔎",
    "verifying": "🛡️",
    "exchanging": "🔄",
    "sending": "📤",
    "refunding": "↩️",
    "finished": "✅",
    "failed": "❌",
    "rejected": "🚫",
    "refunded": "↩️",
    "expired": "⌛",
}

STATUS_DESCRIPTIONS = {
    "new": "the provider created your order",
    "waiting": "waiting for your deposit",
    "confirming": "deposit detected, awaiting network confirmations",
    "chain_check": "checking on-chain transfers. Do not send funds again",
    "verifying": "the provider requested additional verification",
    "exchanging": "deposit confirmed, exchange in progress",
    "sending": "sending the funds to your address",
    "refunding": "the provider is processing your refund",
    "finished": "exchange completed",
    "failed": "order processing failed",
    "rejected": "the provider rejected the order",
    "refunded": "funds refunded",
    "expired": "the deposit window or rate lock expired",
}


STATUS_DESCRIPTIONS.update(
    cancelled="order cancelled", hold="support review required", confirming="waiting for network confirmations"
)
STATUS_ICONS.update(cancelled="⛔", hold="🔎")
FINAL_STATUSES = {"finished", "refunded", "failed", "expired", "rejected", "cancelled"}
ORDER_FILTERS = {
    "all": ("All", None),
    "active": ("Active", lambda st: st not in FINAL_STATUSES),
    "completed": ("Completed", lambda st: st in FINAL_STATUSES),
}

UNKNOWN_INPUT_WARNING_TEXT = (
    "⚠️ <b>Unrecognized command or message</b>\n"
    "━━━━━━━━━━━━━━\n"
    "This message does not match the current step or a known command.\n\n"
    "<b>What you can do with Tynex:</b>\n"
    "• <b>🔄 Swap</b> — guided exchange (21 assets, <i>Standard</i> and <i>Fixed-rate</i>, choose <i>“Send exactly X”</i> and <i>“Receive exactly X”</i>, QR code for your deposit)\n"
    "• <b>📊 Rates</b> — current rates and estimated transfer times for popular pairs\n"
    "• <b>🧾 My orders</b> — history, status filters, automatic updates and repeat exchanges\n"
    "• <b>👛 Wallets</b> — address book with format checks and labels\n"
    "• <b>💬 Support</b> and <b>ℹ️ About Tynex</b> — contact an agent and learn about the service\n"
    "• <b>Account</b> — history, wallets, favorites and statistics in the Mini App\n\n"
    "<b>Commands:</b>\n"
    "• <code>/start</code> — restart the bot and reset the current step\n"
    "• <code>/order &lt;ID&gt;</code> — check an order by ID\n"
    "• <code>/app</code> — open the Tynex Mini App\n"
    "• <code>/help</code> — a guide to features and networks"
)

user_state = {}


def _is_draft_expired(entry, now_ts=None, ttl_minutes=DRAFT_TTL_MINUTES):
    if not isinstance(entry, dict):
        return True
    updated_at = entry.get("_updated_at")
    if updated_at is None:
        return True
    now_val = time.monotonic() if now_ts is None else now_ts
    return (now_val - updated_at) >= (ttl_minutes * 60)


def _strip_internal_state_fields(st):
    return {k: v for k, v in st.items() if not str(k).startswith("_")}


def get_user_state(user_id):
    now_ts = time.monotonic()
    with state_lock:
        raw = user_state.get(user_id)
        if not isinstance(raw, dict):
            user_state.pop(user_id, None)
            return None
        if _is_draft_expired(raw, now_ts=now_ts):
            user_state.pop(user_id, None)
            return None
        return _strip_internal_state_fields(raw)


def set_user_state(user_id, state, expected=None):
    now_ts = time.monotonic()
    with state_lock:
        if expected is not None and user_state.get(user_id) is not expected:
            return False
        clean = _strip_internal_state_fields(state or {})
        step = clean.get("step")
        fields = {"step", "category", "calc_mode"}
        if step == "search_asset_query":
            fields.add("search_target")
            if clean.get("search_target") == "get":
                fields.add("give")
        elif step == "choose_get":
            fields.add("give")
        elif step in ("enter_amount", "choose_flow", "enter_wallet", "confirm_saved_wallet_network",
                      "enter_memo_tag", "confirm"):
            fields.update(("give", "get"))
            if step != "enter_amount":
                fields.update(("quotes", "target_amount", "amount_give", "amount_get", "fixed_error"))
            if step not in ("enter_amount", "choose_flow"):
                fields.update(("flow", "quote_id", "rate_expires_at", "service_fee"))
            if step == "confirm_saved_wallet_network":
                fields.add("pending_saved_wallet")
            if step in ("enter_memo_tag", "confirm"):
                fields.add("wallet")
            if step == "confirm":
                fields.update(("memo_tag", "nonce"))
        elif step != "choose_give":
            fields = set(clean)  # Independent wallet book, support and lookup drafts.
        clean = {k: v for k, v in clean.items() if k in fields}
        clean["_updated_at"] = now_ts
        user_state[user_id] = clean
        return True


def pop_user_state(user_id):
    now_ts = time.monotonic()
    with state_lock:
        raw = user_state.pop(user_id, None)
        if not isinstance(raw, dict) or _is_draft_expired(raw, now_ts=now_ts):
            return None
        return _strip_internal_state_fields(raw)


def cleanup_expired_user_states(ttl_minutes=DRAFT_TTL_MINUTES):
    now_ts = time.monotonic()
    removed = 0
    with state_lock:
        expired_uids = [
            uid
            for uid, raw in user_state.items()
            if _is_draft_expired(raw, now_ts=now_ts, ttl_minutes=ttl_minutes)
        ]
        for uid in expired_uids:
            user_state.pop(uid, None)
            removed += 1
    return removed


LEGACY_TZ = ZoneInfo(os.getenv("TYNEX_LEGACY_TZ", "UTC"))
SUPPORT_URL = "https://support.changenow.io/hc/en-us/requests/new"
HELP = (
    "If you sent funds without a required Memo/Tag (TON, XRP, XLM), sent less than the minimum or more than requested, or used the wrong network, do not send more funds. "
    "Contact the exchange provider’s support team with the exchange ID, transaction hash, network, amount, time in UTC, deposit address and any missing tag. "
    "Ask whether the transfer can be credited or refunded. Refunds and processing times are not guaranteed. Fees may apply. Never share your seed phrase, private key or SMS code."
)
REGISTER = "Registration is required to swap. Open Account and verify your Google account or phone number. Either method is sufficient."
EXPIRED = "Quote expired. Refresh the rate and check the amounts."
UNKNOWN = "We could not confirm whether your order was created. Do not retry or send funds. Contact Tynex."
UNAVAILABLE = "The exchange provider could not confirm the details. Try getting a new quote later."


class Problem(Exception):
    def __init__(self, message, status=400, code="invalid"):
        self.status, self.code = status, code
        super().__init__(message)


def utcnow():
    return datetime.now(timezone.utc)


def now_iso_str():
    return utcnow().isoformat(timespec="seconds")


now_str = now_iso_str


def parse_created_at(value):
    if not value:
        return None
    try:
        dt = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
    except ValueError:
        for pattern in ("%d.%m.%Y %H:%M", "%d.%m.%Y %H:%M:%S"):
            try:
                dt = datetime.strptime(str(value), pattern)
                break
            except ValueError:
                continue
        else:
            return None
    return (dt if dt.tzinfo else dt.replace(tzinfo=LEGACY_TZ)).astimezone(timezone.utc)


def provider_date(value):
    try:
        dt = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
        if dt.tzinfo:
            return dt.astimezone(timezone.utc)
    except ValueError:
        pass
    raise Problem(UNAVAILABLE, 502)


def fmt_amount(value):
    if value is None:
        return "—"
    n = Decimal(str(value))
    if not n.is_finite() or abs(n.adjusted()) > 100:
        raise ValueError("Invalid number")
    s = format(n, "f")
    return s.rstrip("0").rstrip(".") if "." in s else s


def amount_input(value):
    if (
        not isinstance(value, str)
        or not re.fullmatch(r"[0-9]{1,24}(?:[.,][0-9]{1,18})?", value)
        or Decimal(value.replace(",", ".")) <= 0
    ):
        raise ValueError("Invalid amount")
    return Decimal(value.replace(",", "."))


def money(value, allow_zero=False):
    if isinstance(value, bool) or not isinstance(value, (Decimal, int, str)):
        raise Problem(UNAVAILABLE, 502)
    try:
        n = Decimal(value)
        if (
            not n.is_finite()
            or n < 0
            or (not allow_zero and n == 0)
            or n >= Decimal("1e24")
            or n.as_tuple().exponent < -24
        ):
            raise ValueError
        return n
    except (ValueError, ArithmeticError):
        raise Problem(UNAVAILABLE, 502) from None


def is_valid_xlm(address):
    import base64

    if not re.fullmatch(r"G[A-Z2-7]{55}", address):
        return False
    data = base64.b32decode(address)
    return data[0] == 48 and data[-2:] == _crc16_xmodem(data[:-2]).to_bytes(2, "little")


def mask(value):
    s = str(value or "")
    return s[:4] + "…" + s[-4:] if len(s) > 10 else "—"


EXTRA_COLUMNS = (
    "payin_extra_id",
    "rate_expires_at",
    "deposit_until",
    "min_deposit",
    "actual_in",
    "actual_out",
    "refund_hash",
    "issue",
    "provider_at",
    "network_fee",
    "bonus_multiplier",
    "quote_id",
    "verified_deposit",
)


def status_icon(status):
    return STATUS_ICONS.get(str(status or "unknown").lower(), "ℹ️")


def describe_status(status):
    st = str(status or "unknown").lower()
    icon = status_icon(st)
    hint = STATUS_DESCRIPTIONS.get(st)
    return f"{icon} {st} — {hint}" if hint else f"{icon} {st}"


def _sqlite_file_is_valid(path):
    """Read-only integrity check used before restoring or advertising a backup."""
    if not path or not os.path.isfile(path) or os.path.getsize(path) < 100:
        return False, "Database file missing or too small."
    conn = None
    try:
        conn = sqlite3.connect(f"file:{os.path.abspath(path)}?mode=ro", uri=True, timeout=5)
        result = conn.execute("PRAGMA integrity_check").fetchone()
        if not result or str(result[0]).lower() != "ok":
            return False, str(result[0] if result else "integrity_check returned no result")
        tables = {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        if "orders" not in tables:
            return False, "Missing database table orders."
        return True, "ok"
    except Exception as exc:
        return False, str(exc)
    finally:
        if conn is not None:
            conn.close()


def get_asset_eta(asset_label):
    return ASSETS.get(asset_label, {}).get("eta") or "~2–10 min"


def format_pair_eta(give_label, get_label):
    src_eta = get_asset_eta(give_label)
    dst_eta = get_asset_eta(get_label)
    if src_eta == dst_eta:
        return src_eta
    return f"deposit {src_eta} / payout {dst_eta}"


def sibling_networks_for_asset(asset_label):
    meta = ASSETS.get(asset_label)
    if not meta:
        return []
    ticker = meta.get("ticker")
    net = meta.get("network")
    return [
        lbl
        for lbl, info in ASSETS.items()
        if lbl != asset_label and info.get("ticker") == ticker and info.get("network") != net
    ]


def is_stale_waiting_order(item, max_hours=STALE_WAITING_HOURS):
    if str(item.get("status") or "").lower() != "waiting":
        return False
    dt = parse_created_at(item.get("created_at"))
    if not dt:
        return False
    return (utcnow() - dt) >= timedelta(hours=max_hours)


class TynexDatabase:
    """Thread-safe storage for Tynex orders and wallets using SQLite."""

    def __init__(self, db_path="tynex.db"):
        self.db_path = os.path.abspath(db_path)
        self._lock = threading.RLock()

        if os.path.exists(self.db_path) and not _sqlite_file_is_valid(self.db_path)[0]:
            raise RuntimeError("Database corruption detected. Check the backup and open orders before restoring.")
        self._conn = sqlite3.connect(self.db_path, check_same_thread=False, timeout=30)
        self._conn.row_factory = sqlite3.Row
        with self._lock, self._conn:
            self._conn.execute("PRAGMA journal_mode=WAL;")
            # FULL prioritises durable commits: accepted orders survive process/OS restarts.
            self._conn.execute("PRAGMA synchronous=FULL;")
            self._conn.execute("PRAGMA foreign_keys=ON;")
            self._conn.execute("PRAGMA busy_timeout=30000;")
            self._create_tables()

    def _create_tables(self):
        self._conn.execute(
            """
            CREATE TABLE IF NOT EXISTS saved_wallets (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id TEXT NOT NULL,
                asset_label TEXT NOT NULL,
                address TEXT NOT NULL,
                label_name TEXT NOT NULL DEFAULT '',
                updated_at TEXT NOT NULL,
                UNIQUE(user_id, asset_label)
            )
            """
        )
        self._conn.execute(
            """
            CREATE TABLE IF NOT EXISTS orders (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                order_id TEXT NOT NULL UNIQUE,
                user_id TEXT NOT NULL,
                chat_id INTEGER,
                flow TEXT NOT NULL DEFAULT 'standard',
                calc_mode TEXT NOT NULL DEFAULT 'direct',
                give_asset TEXT NOT NULL,
                get_asset TEXT NOT NULL,
                amount_give TEXT NOT NULL DEFAULT '0',
                amount_get TEXT NOT NULL DEFAULT '0',
                service_fee TEXT NOT NULL DEFAULT '0',
                wallet TEXT NOT NULL DEFAULT '',
                memo_tag TEXT NOT NULL DEFAULT '',
                payin TEXT NOT NULL DEFAULT '—',
                status TEXT NOT NULL DEFAULT 'waiting',
                created_at TEXT NOT NULL,
                stale_notified INTEGER NOT NULL DEFAULT 0
            )
            """
        )
        self._ensure_columns("saved_wallets", {"label_name": "TEXT NOT NULL DEFAULT ''"})
        self._ensure_columns(
            "orders",
            {
                "stale_notified": "INTEGER NOT NULL DEFAULT 0",
                "memo_tag": "TEXT NOT NULL DEFAULT ''",
                "service_fee_asset": "TEXT NOT NULL DEFAULT ''",
                "finished_at": "TEXT",
                "last_updated_at": "TEXT NOT NULL DEFAULT ''",
                "payin_hash": "TEXT NOT NULL DEFAULT ''",
                "payout_hash": "TEXT NOT NULL DEFAULT ''",
                "last_checked_at": "TEXT NOT NULL DEFAULT ''",
                "poll_failures": "INTEGER NOT NULL DEFAULT 0",
                "last_poll_error": "TEXT NOT NULL DEFAULT ''",
            },
        )
        self._conn.execute("UPDATE orders SET last_updated_at=created_at WHERE last_updated_at=''")
        self._conn.execute("""
            CREATE TABLE IF NOT EXISTS notification_outbox (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                event_key TEXT NOT NULL UNIQUE,
                user_id TEXT NOT NULL DEFAULT '',
                chat_id INTEGER,
                order_id TEXT NOT NULL DEFAULT '',
                event_type TEXT NOT NULL,
                payload_json TEXT NOT NULL DEFAULT '{}',
                status TEXT NOT NULL DEFAULT 'pending',
                attempts INTEGER NOT NULL DEFAULT 0,
                next_attempt_at TEXT NOT NULL,
                created_at TEXT NOT NULL,
                sent_at TEXT,
                locked_at TEXT,
                last_error TEXT NOT NULL DEFAULT ''
            )
        """)
        self._conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_notification_outbox_pending ON notification_outbox(status,next_attempt_at)"
        )
        self._conn.execute("CREATE INDEX IF NOT EXISTS idx_saved_wallets_user ON saved_wallets(user_id)")
        self._conn.execute("CREATE INDEX IF NOT EXISTS idx_orders_user_seq ON orders(user_id, seq)")
        self._conn.execute("CREATE INDEX IF NOT EXISTS idx_orders_status ON orders(status)")
        self._conn.commit()

    def _insert_admin_audit_locked(
        self, actor_id, actor_name, action, entity_type, entity_id, before=None, after=None, details=""
    ):
        self._conn.execute(
            """INSERT INTO admin_audit_log
               (actor_id,actor_name,action,entity_type,entity_id,before_json,after_json,details,created_at)
               VALUES(?,?,?,?,?,?,?,?,?)""",
            (
                str(actor_id or "system")[:128],
                str(actor_name or "System")[:120],
                str(action or "unknown")[:80],
                str(entity_type or "")[:40],
                str(entity_id or "")[:160],
                json.dumps(before, ensure_ascii=False, default=str) if before is not None else "",
                json.dumps(after, ensure_ascii=False, default=str) if after is not None else "",
                (("Mini App · " if has_request_context() else "Telegram · " if str(actor_id).isdigit() else "System · ") + str(details or ""))[:500],
                now_iso_str(),
            ),
        )

    def get_system_setting(self, key, default=None):
        with self._lock, self._conn:
            row = self._conn.execute(
                "SELECT value_json FROM system_settings WHERE setting_key=?", (str(key),)
            ).fetchone()
        if not row:
            return default
        try:
            return json.loads(row["value_json"])
        except (TypeError, ValueError):
            return default

    def _ensure_columns(self, table, required):
        existing = {row["name"] for row in self._conn.execute(f"PRAGMA table_info({table})").fetchall()}
        for col, definition in required.items():
            if col not in existing:
                self._conn.execute(f"ALTER TABLE {table} ADD COLUMN {col} {definition}")

    def upsert_wallet(self, user_id, asset_label, address, label_name="", updated_at=None, overwrite_label=False):
        if looks_private(label_name) or looks_private(address):
            raise ValueError("Remove private keys and recovery phrases.")
        uid = str(user_id).strip()
        asset = str(asset_label).strip()
        addr = str(address).strip()
        tag_label = str(label_name or "").strip()
        ts = updated_at or now_str()
        if not uid or not asset or not addr:
            return
        # Enforce network validation before writing an address to SQLite,
        # even if a caller skipped its own checks.
        valid, validation_error = validate_wallet_format(asset, addr)
        if not valid:
            raise ValueError(re.sub(r"<[^>]+>", "", validation_error))
        with self._lock, self._conn:
            self._conn.execute("DELETE FROM wallet_extras WHERE user_id=? AND asset_label=? AND address=?",
                               (uid,asset,addr))
            if overwrite_label:
                self._conn.execute(
                    """
                    INSERT INTO saved_wallets (user_id, asset_label, address, label_name, updated_at)
                    VALUES (?, ?, ?, ?, ?)
                    ON CONFLICT(user_id, asset_label) DO UPDATE SET
                        address = excluded.address,
                        label_name = excluded.label_name,
                        updated_at = excluded.updated_at
                    """,
                    (uid, asset, addr, tag_label, ts),
                )
            else:
                self._conn.execute(
                    """
                    INSERT INTO saved_wallets (user_id, asset_label, address, label_name, updated_at)
                    VALUES (?, ?, ?, ?, ?)
                    ON CONFLICT(user_id, asset_label) DO UPDATE SET
                        address = excluded.address,
                        label_name = CASE
                            WHEN excluded.label_name != '' THEN excluded.label_name
                            ELSE saved_wallets.label_name
                        END,
                        updated_at = excluded.updated_at
                    """,
                    (uid, asset, addr, tag_label, ts),
                )
            self._conn.commit()

    def get_wallet(self, user_id, asset_label):
        entry = self.get_wallet_entry(user_id, asset_label)
        return entry["address"] if entry else None

    def get_wallet_entry(self, user_id, asset_label):
        uid = str(user_id).strip()
        asset = str(asset_label).strip()
        with self._lock, self._conn:
            row = self._conn.execute(
                """
                SELECT asset_label, address, label_name, updated_at
                FROM saved_wallets
                WHERE user_id = ? AND asset_label = ?
                """,
                (uid, asset),
            ).fetchone()
        if not row:
            return None
        return {
            "asset_label": row["asset_label"],
            "address": row["address"],
            "label_name": row["label_name"] or "",
            "updated_at": row["updated_at"] or "",
        }

    def get_all_wallets(self, user_id):
        uid = str(user_id).strip()
        with self._lock, self._conn:
            rows = self._conn.execute(
                """
                SELECT asset_label, address, label_name, updated_at
                FROM saved_wallets
                WHERE user_id = ?
                ORDER BY id ASC
                """,
                (uid,),
            ).fetchall()
        return {
            r["asset_label"]: {
                "address": r["address"],
                "label_name": r["label_name"] or "",
                "updated_at": r["updated_at"] or "",
            }
            for r in rows
        }

    def delete_wallet(self, user_id, asset_label=None, expected=None):
        uid = str(user_id).strip()
        with tx() as c:
            if expected is not None and wallet_revision(c, uid, asset_label) != expected:
                raise Problem("Addresses have changed. Refresh the list.", 409)
            if asset_label is None:
                c.execute("DELETE FROM wallet_extras WHERE user_id=?", (uid,))
                self._conn.execute("DELETE FROM saved_wallets WHERE user_id = ?", (uid,))
            else:
                self._conn.execute(
                    "DELETE FROM saved_wallets WHERE user_id = ? AND asset_label = ?",
                    (uid, str(asset_label).strip()),
                )
                next_row = c.execute("SELECT * FROM wallet_extras WHERE user_id=? AND asset_label=? ORDER BY id LIMIT 1",
                                     (uid, asset_label)).fetchone()
                if next_row:
                    c.execute("INSERT INTO saved_wallets(user_id,asset_label,address,label_name,updated_at) VALUES(?,?,?,?,?)",
                              (uid, asset_label, next_row["address"], next_row["label_name"], now_str()))
                    c.execute("DELETE FROM wallet_extras WHERE id=?", (next_row["id"],))

    @staticmethod
    def _row_to_order_dict(row):
        keys = row.keys()
        return {
            **{k: row[k] for k in EXTRA_COLUMNS if k in keys},
            "id": row["order_id"],
            "user_id": row["user_id"],
            "chat_id": row["chat_id"],
            "flow": row["flow"],
            "calc_mode": row["calc_mode"],
            "give": row["give_asset"],
            "get": row["get_asset"],
            "amount_give": Decimal(row["amount_give"]),
            "amount_get": Decimal(row["amount_get"]),
            "service_fee": Decimal(row["service_fee"]),
            "service_fee_asset": (
                row["service_fee_asset"]
                if "service_fee_asset" in keys and row["service_fee_asset"]
                else (row["give_asset"] if row["calc_mode"] == "reverse" else row["get_asset"])
            ),
            "wallet": row["wallet"],
            "memo_tag": row["memo_tag"] if "memo_tag" in keys and row["memo_tag"] else "",
            "payin": row["payin"],
            "status": row["status"],
            "created_at": row["created_at"],
            "finished_at": row["finished_at"] if "finished_at" in keys else None,
            "last_updated_at": row["last_updated_at"]
            if "last_updated_at" in keys and row["last_updated_at"]
            else row["created_at"],
            "payin_hash": row["payin_hash"] if "payin_hash" in keys else "",
            "payout_hash": row["payout_hash"] if "payout_hash" in keys else "",
            "last_checked_at": row["last_checked_at"] if "last_checked_at" in keys else "",
            "poll_failures": int(row["poll_failures"] or 0) if "poll_failures" in keys else 0,
            "last_poll_error": row["last_poll_error"] if "last_poll_error" in keys else "",
            "stale_notified": int(row["stale_notified"]) if "stale_notified" in keys else 0,
        }

    def _enqueue_notification_locked(self, event_key, user_id, chat_id, order_id, event_type, payload):
        if not chat_id or not event_type:
            return
        self._conn.execute(
            """INSERT OR IGNORE INTO notification_outbox
               (event_key,user_id,chat_id,order_id,event_type,payload_json,status,attempts,next_attempt_at,created_at)
               VALUES(?,?,?,?,?,?,'pending',0,?,?)""",
            (
                str(event_key),
                str(user_id or ""),
                int(chat_id),
                str(order_id or ""),
                str(event_type),
                json.dumps(payload or {}, ensure_ascii=False, default=str),
                now_iso_str(),
                now_iso_str(),
            ),
        )

    def add_order(self, user_id, order_record, notify_created=True):
        uid = str(user_id).strip()
        oid = str(order_record.get("id") or "").strip()
        if not uid or not oid:
            return
        order_asset = str(order_record.get("get") or "").strip()
        order_wallet = str(order_record.get("wallet") or "").strip()
        wallet_ok, wallet_error = validate_wallet_format(order_asset, order_wallet)
        if not wallet_ok:
            raise ValueError(re.sub(r"<[^>]+>", "", wallet_error))
        created_at = (parse_created_at(order_record.get("created_at")) or utcnow()).isoformat(timespec="seconds")
        updated_at = (parse_created_at(order_record.get("last_updated_at")) or utcnow()).isoformat(
            timespec="seconds"
        )
        with self._lock, self._conn:
            existed = self._conn.execute("SELECT user_id FROM orders WHERE order_id=?", (oid,)).fetchone()
            if existed and existed["user_id"] != uid:
                raise ValueError("Owner mismatch")
            self._conn.execute(
                """INSERT INTO orders (
                    order_id,user_id,chat_id,flow,calc_mode,give_asset,get_asset,amount_give,amount_get,
                    service_fee,service_fee_asset,wallet,memo_tag,payin,status,created_at,stale_notified,
                    last_updated_at,payin_hash,payout_hash,last_checked_at,poll_failures,last_poll_error
                ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                ON CONFLICT(order_id) DO NOTHING
                """,
                (
                    oid,
                    uid,
                    order_record.get("chat_id"),
                    str(order_record.get("flow") or "standard"),
                    str(order_record.get("calc_mode") or "direct"),
                    str(order_record.get("give") or ""),
                    str(order_record.get("get") or ""),
                    fmt_amount(order_record.get("amount_give") or 0),
                    fmt_amount(order_record.get("amount_get") or 0),
                    fmt_amount(order_record.get("service_fee") or 0),
                    str(
                        order_record.get("service_fee_asset")
                        or (
                            order_record.get("give")
                            if order_record.get("calc_mode") == "reverse"
                            else order_record.get("get")
                        )
                        or ""
                    ),
                    str(order_record.get("wallet") or ""),
                    str(order_record.get("memo_tag") or ""),
                    str(order_record.get("payin") or "—"),
                    str(order_record.get("status") or "waiting"),
                    created_at,
                    int(order_record.get("stale_notified") or 0),
                    updated_at,
                    str(order_record.get("payin_hash") or ""),
                    str(order_record.get("payout_hash") or ""),
                    str(order_record.get("last_checked_at") or ""),
                    int(order_record.get("poll_failures") or 0),
                    "",
                ),
            )

            if notify_created and not existed:
                payload = {
                    "id": oid,
                    "give": order_record.get("give"),
                    "get": order_record.get("get"),
                    "amount_give": order_record.get("amount_give"),
                    "amount_get": order_record.get("amount_get"),
                    "payin": order_record.get("payin"),
                    "wallet": order_record.get("wallet"),
                    "status": order_record.get("status") or "waiting",
                    "last_updated_at": updated_at,
                }
                self._enqueue_notification_locked(
                    f"{oid}:created", uid, order_record.get("chat_id"), oid, "created", payload
                )
            self._conn.commit()

    def get_order(self, user_id, order_id):
        uid = str(user_id).strip()
        oid = str(order_id).strip()
        with self._lock, self._conn:
            row = self._conn.execute(
                "SELECT * FROM orders WHERE user_id = ? AND order_id = ?",
                (uid, oid),
            ).fetchone()
        return self._row_to_order_dict(row) if row else None

    def get_user_orders(self, user_id, limit=None):
        uid = str(user_id).strip()
        with self._lock, self._conn:
            if limit is not None and limit > 0:
                rows = self._conn.execute(
                    "SELECT * FROM orders WHERE user_id = ? ORDER BY seq DESC LIMIT ?",
                    (uid, int(limit)),
                ).fetchall()
                rows = list(reversed(rows))
            else:
                rows = self._conn.execute(
                    "SELECT * FROM orders WHERE user_id = ? ORDER BY seq ASC",
                    (uid,),
                ).fetchall()
        return [self._row_to_order_dict(r) for r in rows]

    def mark_order_poll_error(self, order_id, error_text):
        with self._lock, self._conn:
            self._conn.execute(
                "UPDATE orders SET last_checked_at=?, poll_failures=COALESCE(poll_failures,0)+1, last_poll_error=? WHERE order_id=?",
                (now_iso_str(), error_summary(error_text, "provider_check_failed"), str(order_id)),
            )
            self._conn.commit()

    def claim_pending_notifications(self, limit=20):
        now = now_iso_str()
        stale_lock = (utcnow() - timedelta(minutes=5)).isoformat(timespec="seconds")
        with self._lock, self._conn:
            self._conn.execute(
                "UPDATE notification_outbox SET status='pending', locked_at=NULL WHERE status='sending' AND locked_at < ?",
                (stale_lock,),
            )
            rows = self._conn.execute(
                "SELECT * FROM notification_outbox WHERE status='pending' AND next_attempt_at<=? ORDER BY (event_type='promo') ASC,id ASC LIMIT ?",
                (now, int(limit)),
            ).fetchall()
            ids = [int(r["id"]) for r in rows]
            if ids:
                marks = ",".join("?" for _ in ids)
                self._conn.execute(
                    f"UPDATE notification_outbox SET status='sending',locked_at=? WHERE id IN ({marks})",
                    [now, *ids],
                )
            self._conn.commit()
            return [dict(r) for r in rows]

    def mark_notification_sent(self, notification_id):
        with self._lock, self._conn:
            self._conn.execute(
                "UPDATE notification_outbox SET status='sent',sent_at=?,locked_at=NULL,last_error='' WHERE id=?",
                (now_iso_str(), int(notification_id)),
            )
            self._conn.commit()

    def retry_notification(self, notification_id, error_text):
        with self._lock, self._conn:
            row = self._conn.execute(
                "SELECT attempts FROM notification_outbox WHERE id=? AND status='sending'", (int(notification_id),)
            ).fetchone()
            attempts = int(row["attempts"] or 0) + 1 if row else 1
            delay = min(30 * (2 ** min(attempts - 1, 10)), 21600)
            next_at = (utcnow() + timedelta(seconds=delay)).isoformat(timespec="seconds")
            self._conn.execute(
                "UPDATE notification_outbox SET status='pending',attempts=?,next_attempt_at=?,locked_at=NULL,last_error=? WHERE id=? AND status='sending'",
                (attempts, next_at, error_summary(error_text, "delivery_error"), int(notification_id)),
            )
            self._conn.commit()

    def get_user_order_stats(self, user_id):
        """Return lifetime order counters, per-asset commission and completion durations."""
        uid = str(user_id).strip()
        finals = tuple(sorted(FINAL_STATUSES))
        placeholders = ",".join("?" for _ in finals)
        with self._lock, self._conn:
            counts = self._conn.execute(
                f"""SELECT COUNT(*) AS total,
                    SUM(CASE WHEN LOWER(status)='finished' THEN 1 ELSE 0 END) AS finished,
                    SUM(CASE WHEN LOWER(status) NOT IN ({placeholders}) THEN 1 ELSE 0 END) AS active
                    FROM orders WHERE user_id=?""",
                [*finals, uid],
            ).fetchone()
            duration_rows = self._conn.execute(
                "SELECT created_at, finished_at, service_fee, service_fee_asset FROM orders WHERE user_id=? AND LOWER(status)='finished' AND finished_at IS NOT NULL",
                (uid,),
            ).fetchall()
        fee_by_asset = {}
        durations = []
        for row in duration_rows:
            if row["service_fee"] and Decimal(row["service_fee"]):
                asset = row["service_fee_asset"]
                fee_by_asset[asset] = fee_by_asset.get(asset, Decimal(0)) + Decimal(row["service_fee"])
            created = parse_created_at(row["created_at"])
            finished = parse_created_at(row["finished_at"])
            if created and finished:
                seconds = (finished - created).total_seconds()
                if 0 <= seconds <= 365 * 86400:
                    durations.append(seconds)
        return {
            "total_orders": int(counts["total"] or 0),
            "finished_orders": int(counts["finished"] or 0),
            "active_orders": int(counts["active"] or 0),
            "fee_income_by_asset": fee_by_asset,
            "avg_completion_seconds": round(sum(durations) / len(durations), 1) if durations else None,
        }

    def search_orders(self, query, limit=50):
        q = str(query or "").strip()[:160]
        if not q:
            return []
        like = f"%{q}%"
        with self._lock, self._conn:
            rows = self._conn.execute(
                """SELECT * FROM orders WHERE
                    order_id LIKE ? COLLATE NOCASE
                    OR user_id = ? OR CAST(chat_id AS TEXT) = ?
                    OR COALESCE(payin_hash,'') LIKE ? COLLATE NOCASE
                    OR COALESCE(payout_hash,'') LIKE ? COLLATE NOCASE
                    OR COALESCE(payin,'') LIKE ? COLLATE NOCASE
                    OR COALESCE(wallet,'') LIKE ? COLLATE NOCASE
                    ORDER BY seq DESC LIMIT ?""",
                (like, q, q, like, like, like, like, int(limit)),
            ).fetchall()
        return [self._row_to_order_dict(r) for r in rows]

    def backup_to(self, backup_dir, keep_last=7):
        """Create and verify a consistent SQLite online backup before pruning old files."""
        os.makedirs(backup_dir, exist_ok=True)
        stamp = utcnow().strftime("%Y%m%d_%H%M%S_%f")
        backup_path = os.path.join(backup_dir, f"tynex_backup_{stamp}.db")
        with self._lock, self._conn:
            dst_conn = sqlite3.connect(backup_path)
            try:
                self._conn.backup(dst_conn)
                dst_conn.execute("PRAGMA journal_mode=DELETE")
                dst_conn.commit()
            finally:
                dst_conn.close()
        valid, reason = _sqlite_file_is_valid(backup_path)
        if not valid:
            try:
                os.remove(backup_path)
            except Exception:
                pass
            raise RuntimeError(f"Backup failed integrity_check: {reason}")
        if keep_last and keep_last > 0:
            files = sorted(
                (f for f in os.listdir(backup_dir) if f.startswith("tynex_backup_") and f.endswith(".db")),
                key=lambda f: os.path.getmtime(os.path.join(backup_dir, f)),
            )
            for old_name in files[:-keep_last]:
                try:
                    os.remove(os.path.join(backup_dir, old_name))
                except Exception:
                    pass
        return backup_path

    def verify_latest_backup(self, backup_dir):
        """Test a restore into a temporary DB and compare integrity/order count."""
        candidates = (
            sorted(
                (
                    os.path.join(backup_dir, f)
                    for f in os.listdir(backup_dir)
                    if f.startswith("tynex_backup_") and f.endswith(".db")
                ),
                key=lambda p: os.path.getmtime(p),
                reverse=True,
            )
            if os.path.isdir(backup_dir)
            else []
        )
        if not candidates:
            return {"ok": False, "message": "No backups yet.", "orders": 0}
        backup_path = candidates[0]
        valid, reason = _sqlite_file_is_valid(backup_path)
        if not valid:
            return {
                "ok": False,
                "message": f"The latest backup is corrupted: {reason}",
                "file": os.path.basename(backup_path),
            }
        temp_dir = tempfile.mkdtemp(prefix="tynex_restore_test_")
        test_path = os.path.join(temp_dir, "restore_test.db")
        src = dst = None
        try:
            src = sqlite3.connect(f"file:{os.path.abspath(backup_path)}?mode=ro", uri=True)
            dst = sqlite3.connect(test_path)
            src.backup(dst)
            dst.commit()
            integrity = dst.execute("PRAGMA integrity_check").fetchone()
            if not integrity or str(integrity[0]).lower() != "ok":
                raise RuntimeError(str(integrity[0] if integrity else "integrity_check failed"))
            order_count = int(dst.execute("SELECT COUNT(*) FROM orders").fetchone()[0])
            tables = {r[0] for r in dst.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            if "orders" not in tables:
                raise RuntimeError("Table missing from the test restore orders.")
            return {
                "ok": True,
                "message": "Test restore successful.",
                "file": os.path.basename(backup_path),
                "orders": order_count,
                "verified_at": now_iso_str(),
                "integrity": "ok",
            }
        except Exception as exc:
            return {
                "ok": False,
                "message": f"Test restore failed: {exc}",
                "file": os.path.basename(backup_path),
            }
        finally:
            if dst is not None:
                dst.close()
            if src is not None:
                src.close()
            shutil.rmtree(temp_dir, ignore_errors=True)

    def _migrate_single_json(self, json_path, backup_suffix, handler):
        if not json_path or not os.path.exists(json_path):
            return 0
        count = 0
        try:
            with open(json_path, "r", encoding="utf-8") as f:
                data = json.load(f, parse_float=Decimal)
            if isinstance(data, dict):
                count = handler(data)
            bak_path = json_path + backup_suffix
            if not os.path.exists(bak_path):
                os.replace(json_path, bak_path)
        except Exception:
            raise RuntimeError("Check the old JSON file before importing.") from None
        return count

    def migrate_from_json(self, orders_file, wallets_file, backup_suffix=".bak"):
        def _import_wallets(w_data):
            imported = 0
            for uid, mapping in w_data.items():
                if isinstance(mapping, dict):
                    for asset_label, addr in mapping.items():
                        if addr:
                            self.upsert_wallet(uid, asset_label, addr)
                            imported += 1
            return imported

        def _import_orders(o_data):
            imported = 0
            for uid, items in o_data.items():
                if isinstance(items, list):
                    for item in items:
                        if isinstance(item, dict) and item.get("id"):
                            self.add_order(uid, item, notify_created=False)
                            imported += 1
            return imported

        return {
            "imported_wallets": self._migrate_single_json(wallets_file, backup_suffix, _import_wallets),
            "imported_orders": self._migrate_single_json(orders_file, backup_suffix, _import_orders),
        }

    def close(self):
        with self._lock:
            try:
                self._conn.close()
            except Exception:
                pass


def acquire_instance_lock():
    # Held for the entire process lifetime. The kernel releases it on crash.
    fd = open(DB_FILE + ".lock", "a+b")
    try:
        if os.name == "nt":
            import msvcrt

            fd.seek(0)
            msvcrt.locking(fd.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl

            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        fd.close()
        raise RuntimeError("A Tynex process is already running for this database.") from None
    return fd


def restore_database_from_latest_backup(db_path, backups_dir):
    """Explicit offline recovery. Preserve damaged files and never replace a healthy DB."""
    if _sqlite_file_is_valid(db_path)[0]:
        raise RuntimeError("The current database is healthy. Restore cancelled.")
    from pathlib import Path
    files = sorted(Path(backups_dir).glob("tynex_backup_*.db"), key=lambda f: f.stat().st_mtime, reverse=True)
    for source in files:
        if not _sqlite_file_is_valid(source)[0]:
            continue
        with tempfile.TemporaryDirectory(dir=os.path.dirname(db_path)) as folder:
            copy = os.path.join(folder, "restore.db")
            with closing(sqlite3.connect(source.resolve().as_uri() + "?mode=ro", uri=True)) as src:
                with closing(sqlite3.connect(copy)) as dst:
                    src.backup(dst)
            if not _sqlite_file_is_valid(copy)[0]:
                continue
            quarantine = db_path + ".bak-" + secrets.token_hex(8)
            for suffix in ("-wal", "-shm", "-journal", ""):
                if os.path.exists(db_path + suffix):
                    os.replace(db_path + suffix, quarantine + suffix)
            os.replace(copy, db_path)
            return source.name
    raise RuntimeError("No valid backups available.")


_instance_lock = acquire_instance_lock()
if __name__ == "__main__" and sys.argv[1:] == ["--restore-backup"]:
    print("Restored", restore_database_from_latest_backup(DB_FILE, BACKUPS_DIR))
    raise SystemExit(0)
db = TynexDatabase(DB_FILE)


def _write_pending_order_journal(record):
    """Durably journal a provider-created order before touching secondary DB records."""
    os.makedirs(PENDING_ORDER_JOURNAL_DIR, exist_ok=True)
    order_record = (
        record.get("order") if isinstance(record, dict) and isinstance(record.get("order"), dict) else record
    )
    order_id = str((order_record or {}).get("id") or "").strip()
    if not order_id:
        raise ValueError("Cannot save an order log without a provider ID.")
    safe_id = re.sub(r"[^A-Za-z0-9_.-]", "_", order_id)[:120]
    target = os.path.join(PENDING_ORDER_JOURNAL_DIR, safe_id + ".json")
    fd, temp_path = tempfile.mkstemp(prefix=".pending_", suffix=".tmp", dir=PENDING_ORDER_JOURNAL_DIR)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            json.dump(record, handle, default=str, ensure_ascii=False, separators=(",", ":"))
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp_path, target)
        return target
    except Exception:
        try:
            os.remove(temp_path)
        except OSError:
            pass
        raise


def _ensure_feature_tables():
    with db._lock, db._conn:
        db._conn.executescript("""
            CREATE TABLE IF NOT EXISTS user_favorites (
                user_id TEXT NOT NULL, give_asset TEXT NOT NULL, get_asset TEXT NOT NULL,
                created_at TEXT NOT NULL, PRIMARY KEY(user_id, give_asset, get_asset)
            );
            CREATE TABLE IF NOT EXISTS support_tickets (
                ticket_id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id TEXT NOT NULL, chat_id INTEGER, order_id TEXT NOT NULL DEFAULT '',
                message TEXT NOT NULL, status TEXT NOT NULL DEFAULT 'open',
                created_at TEXT NOT NULL, updated_at TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_support_tickets_user ON support_tickets(user_id, ticket_id);
            CREATE TABLE IF NOT EXISTS blocked_users (
                user_id TEXT PRIMARY KEY, reason TEXT NOT NULL DEFAULT '',
                blocked_at TEXT NOT NULL, blocked_by TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS analytics_events (
                id INTEGER PRIMARY KEY AUTOINCREMENT, event TEXT NOT NULL,
                user_id TEXT NOT NULL DEFAULT '', give_asset TEXT NOT NULL DEFAULT '',
                get_asset TEXT NOT NULL DEFAULT '', amount TEXT NOT NULL DEFAULT '0',
                details TEXT NOT NULL DEFAULT '', created_at TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_analytics_event_time ON analytics_events(event, created_at);
            CREATE TABLE IF NOT EXISTS firebase_links (
                firebase_uid TEXT PRIMARY KEY, telegram_user_id TEXT NOT NULL UNIQUE,
                provider TEXT NOT NULL DEFAULT '', email TEXT NOT NULL DEFAULT '',
                display_name TEXT NOT NULL DEFAULT '', linked_at TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS system_settings (
                setting_key TEXT PRIMARY KEY, value_json TEXT NOT NULL,
                updated_at TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS admin_audit_log (
                id INTEGER PRIMARY KEY AUTOINCREMENT, actor_id TEXT NOT NULL DEFAULT '',
                actor_name TEXT NOT NULL DEFAULT '', action TEXT NOT NULL,
                entity_type TEXT NOT NULL DEFAULT '', entity_id TEXT NOT NULL DEFAULT '',
                before_json TEXT NOT NULL DEFAULT '', after_json TEXT NOT NULL DEFAULT '',
                details TEXT NOT NULL DEFAULT '', created_at TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_admin_audit_created ON admin_audit_log(created_at DESC);
            CREATE TABLE IF NOT EXISTS aml_cases (
                case_id INTEGER PRIMARY KEY AUTOINCREMENT,
                request_key TEXT NOT NULL, user_id TEXT NOT NULL, chat_id INTEGER,
                payload_json TEXT NOT NULL, status TEXT NOT NULL DEFAULT 'pending',
                review_note TEXT NOT NULL DEFAULT '', reviewed_by TEXT NOT NULL DEFAULT '',
                reviewed_at TEXT, order_id TEXT NOT NULL DEFAULT '',
                created_at TEXT NOT NULL, updated_at TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_aml_cases_status ON aml_cases(status,created_at DESC);
            CREATE INDEX IF NOT EXISTS idx_aml_cases_request ON aml_cases(request_key,created_at DESC);
        """)
        order_cols = {row["name"] for row in db._conn.execute("PRAGMA table_info(orders)").fetchall()}
        if "finished_at" not in order_cols:
            db._conn.execute("ALTER TABLE orders ADD COLUMN finished_at TEXT")
        if "service_fee_asset" not in order_cols:
            db._conn.execute("ALTER TABLE orders ADD COLUMN service_fee_asset TEXT NOT NULL DEFAULT ''")
        # Idempotent schema upgrades for existing Tynex installations.
        for col, definition in {
            "last_updated_at": "TEXT NOT NULL DEFAULT ''",
            "payin_hash": "TEXT NOT NULL DEFAULT ''",
            "payout_hash": "TEXT NOT NULL DEFAULT ''",
            "last_checked_at": "TEXT NOT NULL DEFAULT ''",
            "poll_failures": "INTEGER NOT NULL DEFAULT 0",
            "last_poll_error": "TEXT NOT NULL DEFAULT ''",
        }.items():
            if col not in order_cols:
                db._conn.execute(f"ALTER TABLE orders ADD COLUMN {col} {definition}")
        db._conn.execute(
            "UPDATE orders SET service_fee_asset = CASE WHEN calc_mode='reverse' THEN give_asset ELSE get_asset END WHERE service_fee_asset=''"
        )
        db._conn.execute("UPDATE orders SET last_updated_at=created_at WHERE last_updated_at=''")
        db._conn.execute(
            "INSERT OR IGNORE INTO system_settings(setting_key,value_json,updated_at) VALUES(?,?,?)",
            ("aml_manual_review_enabled", "false", now_iso_str()),
        )
        db._conn.commit()


_ensure_feature_tables()


def db_is_blocked(user_id):
    uid = str(user_id or "").strip()
    if not uid:
        return False
    with db._lock, db._conn:
        return db_blocked_in(db._conn,uid)


def db_set_block(user_id, reason="", blocked_by="", actor_name="Administrator"):
    uid = str(user_id).strip()
    if not uid:
        raise ValueError("Missing Telegram user ID.")
    with db._lock, db._conn:
        old = db._conn.execute("SELECT reason,blocked_by FROM blocked_users WHERE user_id=?", (uid,)).fetchone()
        db._conn.execute(
            "INSERT INTO blocked_users(user_id, reason, blocked_at, blocked_by) VALUES(?,?,?,?) "
            "ON CONFLICT(user_id) DO UPDATE SET reason=excluded.reason, blocked_at=excluded.blocked_at, blocked_by=excluded.blocked_by, expires=''",
            (uid, str(reason or "")[:300], now_str(), str(blocked_by or "")),
        )
        db._insert_admin_audit_locked(
            str(blocked_by or "unknown"),
            str(actor_name or "Administrator"),
            "user.blocked",
            "user",
            uid,
            dict(old) if old else {"blocked": False},
            {"blocked": True, "reason": str(reason or "")[:300]},
        )
        db._conn.commit()


def db_unblock(user_id, unblocked_by="", actor_name="Administrator"):
    uid = str(user_id).strip()
    with db._lock, db._conn:
        old = db._conn.execute("SELECT reason,blocked_by FROM blocked_users WHERE user_id=?", (uid,)).fetchone()
        cur = db._conn.execute("DELETE FROM blocked_users WHERE user_id=?", (uid,))
        if cur.rowcount > 0:
            db._insert_admin_audit_locked(
                str(unblocked_by or "unknown"),
                str(actor_name or "Administrator"),
                "user.unblocked",
                "user",
                uid,
                {"blocked": True, "reason": old["reason"] if old else ""},
                {"blocked": False},
            )
        db._conn.commit()
        return cur.rowcount > 0


def clean_text(value, limit, fallback=""):
    if value is None:
        return fallback
    raw = str(value)[:limit * 4]
    line = "".join(ch if ch.isprintable() else " " for ch in raw)
    return " ".join(line.split())[:limit] or fallback


def error_summary(error, fallback):
    return fallback + (":" + type(error).__name__ if isinstance(error, Exception) else "")


def looks_private(value):
    if not isinstance(value, str):
        return False
    # A standalone 32-byte value can be either a key or a transaction hash.
    return bool(re.search(r"(?i)-----BEGIN [\w ]*PRIVATE KEY|(?:xprv|tprv)[a-zA-Z0-9]{80,}|"
                          r"\b(?:sk|rk)_(?:live|test)_\w+|\bwhsec_\w+|"
                          r"(?<!\w)[5KL][1-9A-HJ-NP-Za-km-z]{50,51}(?!\w)|"
                          r"(?i:private key|seed phrase|mnemonic|приватный ключ|сид-фраза)\s*[:=]\s*\S+", value)
                or re.fullmatch(r"(?:0x)?[0-9a-fA-F]{64}",value.strip())
                or any(len(words := line.split()) in (12,15,18,21,24)
                       and all(w.isalpha() and len(w)<=8 for w in words)
                       for line in [value,*value.splitlines()]))


def db_add_event(event, user_id="", give_asset="", get_asset="", amount=0, details=""):
    try:
        raw = str(amount).strip().replace(",", ".")
        value = money(raw, True) if len(raw) <= 64 else Decimal(0)
        amount = fmt_amount(value) if value else "0"
    except (Problem, ValueError):
        amount = "0"
    if isinstance(details, (dict, list)):
        details = json.dumps(details, ensure_ascii=False, default=str)
    with db._lock, db._conn:
        db._conn.execute(
            """INSERT INTO analytics_events(event,user_id,give_asset,get_asset,amount,details,created_at)
               VALUES(?,?,?,?,?,?,?)""",
            (clean_text(event, 80), clean_text(user_id, 64), clean_text(give_asset, 64),
             clean_text(get_asset, 64), amount, clean_text(details, 1000), now_str()),
        )


def record_event(c, event, uid, give, get, amount="0", details=""):
    # Share the order transaction. Never commit it from an analytics helper.
    try:
        c.execute("""INSERT INTO analytics_events(event,user_id,give_asset,get_asset,amount,details,created_at)
                     VALUES(?,?,?,?,?,?,?)""",
                  (event, str(uid), give, get, fmt_amount(amount), clean_text(details, 300), now_str()))
    except (sqlite3.Error, ValueError, ArithmeticError):
        logging.warning("analytics_write_failed %s", event)


def provider_failure(uid, give, get, error):
    with db._lock, db._conn:
        record_event(db._conn, "changenow_error", uid, give, get, details=error_summary(error, "provider_error"))


def db_toggle_favorite(user_id, give_asset, get_asset):
    uid, give, get = str(user_id), str(give_asset), str(get_asset)
    if give not in ASSETS or get not in ASSETS or give == get:
        raise ValueError("Invalid favorite pair.")
    with db._lock, db._conn:
        exists = db._conn.execute(
            "SELECT 1 FROM user_favorites WHERE user_id=? AND give_asset=? AND get_asset=?", (uid, give, get)
        ).fetchone()
        if exists:
            db._conn.execute(
                "DELETE FROM user_favorites WHERE user_id=? AND give_asset=? AND get_asset=?", (uid, give, get)
            )
            added = False
        else:
            db._conn.execute(
                "INSERT OR IGNORE INTO user_favorites(user_id,give_asset,get_asset,created_at) VALUES(?,?,?,?)",
                (uid, give, get, now_str()),
            )
            added = True
        db._conn.commit()
    return added


def db_get_favorites(user_id):
    with db._lock, db._conn:
        rows = db._conn.execute(
            "SELECT give_asset,get_asset,created_at FROM user_favorites WHERE user_id=? ORDER BY created_at DESC",
            (str(user_id),),
        ).fetchall()
    return [{"give": r["give_asset"], "get": r["get_asset"], "created_at": r["created_at"]} for r in rows]


def db_create_ticket(user_id, chat_id, order_id, message_text, photo_id=""):
    if looks_private(message_text):
        raise Problem("Remove private keys and recovery phrases.",400,"private_input")
    with db._lock, db._conn:
        cur = db._conn.execute(
            "INSERT INTO support_tickets(user_id,chat_id,order_id,message,status,created_at,updated_at) VALUES(?,?,?,?,?,?,?)",
            (
                str(user_id),
                int(chat_id) if chat_id is not None else None,
                str(order_id or "")[:128],
                str(message_text)[:2000],
                "open",
                now_str(),
                now_str(),
            ),
        )
        ticket_id = int(cur.lastrowid)
        if premium(db._conn,user_id):
            db._conn.execute("UPDATE support_tickets SET priority=1 WHERE ticket_id=?",(ticket_id,))
        if photo_id:
            db._conn.execute("UPDATE support_tickets SET photo_id=? WHERE ticket_id=?",(photo_id,ticket_id))
        db._conn.commit()
    return ticket_id


def db_get_ticket(ticket_id):
    with db._lock, db._conn:
        row = db._conn.execute("SELECT * FROM support_tickets WHERE ticket_id=?", (int(ticket_id),)).fetchone()
    return dict(row) if row else None


def db_update_ticket_status(ticket_id, status):
    allowed = {"open", "answered", "delivery_failed"}
    target = str(status)
    if target not in allowed:
        raise ValueError("Invalid ticket status.")
    with db._lock, db._conn:
        db._conn.execute(
            "UPDATE support_tickets SET status=?, updated_at=? WHERE ticket_id=?",
            (target, now_str(), int(ticket_id)),
        )
        db._conn.commit()


def db_close_ticket(ticket_id):
    db_update_ticket_status(ticket_id, "answered")


@contextmanager
def tx():
    # SQLite serializes writers even across processes. Never hold this lock over HTTP.
    with db._lock, db._conn:
        try:
            db._conn.execute("BEGIN IMMEDIATE")
            yield db._conn
            db._conn.commit()
        except BaseException:
            db._conn.rollback()
            raise


def one(sql, args=()):
    with db._lock, db._conn:
        return db._conn.execute(sql, args).fetchone()


def many(sql, args=()):
    with db._lock, db._conn:
        return db._conn.execute(sql, args).fetchall()


def migrate():
    with tx() as c:
        c.execute("""CREATE TABLE IF NOT EXISTS telegram_phone_checks(
            user_id TEXT PRIMARY KEY, verified_at TEXT NOT NULL)""")
        for table, cols in (
            ("orders", ["amount_give", "amount_get", "service_fee"]),
            ("analytics_events", ["amount"]),
        ):
            schema = {r["name"]: r["type"].upper() for r in c.execute("PRAGMA table_info(" + table + ")")}
            for col in cols:
                if schema[col] != "TEXT":
                    c.execute(f"ALTER TABLE {table} RENAME COLUMN {col} TO legacy_{col}")
                    c.execute(f"ALTER TABLE {table} ADD COLUMN {col} TEXT NOT NULL DEFAULT '0'")
                    c.execute(f"UPDATE {table} SET {col}=CAST(legacy_{col} AS TEXT)")
        db._ensure_columns("orders", {k: "TEXT NOT NULL DEFAULT ''" for k in EXTRA_COLUMNS})
        db._ensure_columns(
            "firebase_links", {k: "INTEGER NOT NULL DEFAULT 0" for k in ("google_verified", "phone_verified")}
        )
        c.execute("""CREATE TABLE IF NOT EXISTS accounts(user_id TEXT PRIMARY KEY, created_at TEXT NOT NULL,
            vip_until TEXT, hide_bot_ads INTEGER NOT NULL DEFAULT 0, bonus_multiplier TEXT NOT NULL DEFAULT '1',
            promo_opt_in INTEGER NOT NULL DEFAULT 0, revision INTEGER NOT NULL DEFAULT 0)""")
        db._ensure_columns("accounts", {"deleted_at": "TEXT"})
        c.execute("""CREATE TABLE IF NOT EXISTS wallet_extras(
            id INTEGER PRIMARY KEY, user_id TEXT NOT NULL, asset_label TEXT NOT NULL,
            address TEXT NOT NULL, label_name TEXT NOT NULL, updated_at TEXT NOT NULL,
            UNIQUE(user_id,asset_label,address))""")
        c.execute("CREATE TABLE IF NOT EXISTS invite_codes(uid TEXT PRIMARY KEY, code TEXT UNIQUE NOT NULL)")
        c.execute("CREATE TABLE IF NOT EXISTS referrals(uid TEXT PRIMARY KEY, inviter TEXT NOT NULL, created TEXT NOT NULL)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_referrals_inviter ON referrals(inviter)")
        c.execute("CREATE TABLE IF NOT EXISTS logout_limits(uid TEXT PRIMARY KEY, cutoff INTEGER)")
        c.execute("CREATE TABLE IF NOT EXISTS device_access(uid TEXT, token TEXT PRIMARY KEY, expiry INTEGER)")
        c.execute("CREATE TABLE IF NOT EXISTS login_log(uid TEXT, session TEXT, stamp INTEGER, method TEXT, device TEXT, PRIMARY KEY(uid,session))")
        c.execute("""CREATE TABLE IF NOT EXISTS signed_out_sessions(
            session_id TEXT PRIMARY KEY, user_id TEXT NOT NULL, expires INTEGER NOT NULL)""")
        c.execute("""CREATE TABLE IF NOT EXISTS quotes(quote_id TEXT PRIMARY KEY,user_id TEXT NOT NULL,
            payload TEXT NOT NULL, rate_expires_at TEXT NOT NULL, created_at TEXT NOT NULL)""")
        c.execute("""CREATE TABLE IF NOT EXISTS intents(quote_id TEXT PRIMARY KEY REFERENCES quotes(quote_id),
            user_id TEXT NOT NULL, fingerprint TEXT NOT NULL, state TEXT NOT NULL,
            wallet TEXT NOT NULL,memo TEXT NOT NULL,created_at TEXT NOT NULL,
            order_id TEXT UNIQUE,case_id INTEGER UNIQUE,bonus_multiplier TEXT NOT NULL)""")
        c.execute("CREATE INDEX IF NOT EXISTS ix_intent_dup ON intents(user_id,fingerprint,created_at)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_ticket_order ON support_tickets(order_id,status)")
        c.execute("CREATE INDEX IF NOT EXISTS ix_quote_expiry ON quotes(rate_expires_at)")
        c.execute("CREATE UNIQUE INDEX IF NOT EXISTS ux_order_quote ON orders(quote_id) WHERE quote_id<>''")
        c.execute(
            "CREATE TABLE IF NOT EXISTS bonus_ledger(order_id TEXT PRIMARY KEY,user_id TEXT NOT NULL,points TEXT NOT NULL,created_at TEXT NOT NULL)"
        )
        c.execute(
            "CREATE TABLE IF NOT EXISTS vip_actions(action_id TEXT PRIMARY KEY,actor TEXT NOT NULL,signature TEXT NOT NULL)"
        )
        c.execute(
            "CREATE TABLE IF NOT EXISTS proofs(digest TEXT PRIMARY KEY,uid TEXT UNIQUE,expires INTEGER NOT NULL)"
        )
        c.execute("CREATE TABLE IF NOT EXISTS used_tokens(digest TEXT PRIMARY KEY,expires INTEGER NOT NULL)")
        c.execute("CREATE TABLE IF NOT EXISTS migrations(name TEXT PRIMARY KEY)")
        if not c.execute("SELECT 1 FROM migrations WHERE name='utc_v1'").fetchone():
            for table, cols in [
                ("orders", "created_at finished_at last_updated_at last_checked_at"),
                ("notification_outbox", "next_attempt_at created_at sent_at locked_at"),
                ("analytics_events", "created_at"),
                ("saved_wallets", "updated_at"),
                ("user_favorites", "created_at"),
                ("support_tickets", "created_at updated_at"),
                ("admin_audit_log", "created_at"),
                ("firebase_links", "linked_at"),
                ("aml_cases", "created_at updated_at reviewed_at"),
                ("blocked_users", "blocked_at"),
                ("system_settings", "updated_at"),
            ]:
                for col in cols.split():
                    for rowid, value in c.execute(
                        f"SELECT rowid,{col} FROM {table} WHERE {col} IS NOT NULL AND {col}<>''"
                    ).fetchall():
                        dt = parse_created_at(value)
                        if dt:
                            c.execute(
                                f"UPDATE {table} SET {col}=? WHERE rowid=?",
                                (dt.isoformat(timespec="seconds"), rowid),
                            )
            c.execute("UPDATE orders SET status=lower(status),last_poll_error=''")
            c.execute("UPDATE notification_outbox SET last_error=''")
            c.execute("INSERT INTO migrations VALUES('utc_v1')")
        for table, col in [("firebase_links", "telegram_user_id")] + [
            (t, "user_id")
            for t in (
                "orders",
                "analytics_events",
                "saved_wallets",
                "user_favorites",
                "support_tickets",
                "blocked_users",
                "aml_cases",
                "notification_outbox",
            )
        ]:
            c.execute(
                f"INSERT OR IGNORE INTO accounts(user_id,created_at) SELECT DISTINCT {col},? FROM {table} WHERE {col}<>''",
                (now_str(),),
            )
        # Unlinked browser profiles are historical records, never Telegram principals.
        c.execute("UPDATE orders SET chat_id=NULL WHERE user_id GLOB '*[^0-9]*' OR CAST(chat_id AS TEXT)<>user_id")


def touch(uid, username=None, invite=None):
    with tx() as c:
        fresh = c.execute("INSERT OR IGNORE INTO accounts(user_id,created_at) VALUES(?,?)", (str(uid), now_str())).rowcount
        if fresh and invite:
            sender = c.execute("SELECT uid FROM invite_codes WHERE code=?", (invite,)).fetchone()
            if sender and sender[0] != str(uid) and flags(c,sender[0])["is_registered"] and not db_blocked_in(c,sender[0]):
                c.execute("INSERT OR IGNORE INTO referrals VALUES(?,?,?)", (str(uid),sender[0],now_str()))


        c.execute("""INSERT INTO directory(uid,username,last_seen) VALUES(?,?,?)
            ON CONFLICT(uid) DO UPDATE SET last_seen=excluded.last_seen,username=CASE WHEN ? IS NULL THEN username ELSE excluded.username END""",
            (str(uid),str(username or "")[:64],now_str(),username))


def account_deleted(c, uid):
    return c.execute("SELECT 1 FROM accounts WHERE user_id=? AND deleted_at IS NOT NULL",
                     (str(uid),)).fetchone() is not None


def flags(c, uid):
    if account_deleted(c, uid):
        return dict(google_verified=False, phone_verified=False, is_registered=False)
    r = c.execute(
        "SELECT google_verified,phone_verified FROM firebase_links WHERE telegram_user_id=?", (str(uid),)
    ).fetchone()
    google, phone = bool(r and r[0] == 1), bool(r and r[1] == 1)
    phone = phone or c.execute(
        "SELECT 1 FROM telegram_phone_checks WHERE user_id=?", (str(uid),)
    ).fetchone() is not None
    return dict(google_verified=google, phone_verified=phone, is_registered=google or phone)


def require_exchange(uid, c=None):
    if c is None:
        with db._lock, db._conn:
            return require_exchange(uid, db._conn)
    if db_blocked_in(c,uid):
        raise Problem("Access restricted.", 403, "blocked")
    if not flags(c, uid)["is_registered"]:
        raise Problem(REGISTER, 403, "registration_required")


def vip(row):
    until = parse_created_at(row["vip_until"]) if row else None
    active = bool(until and until > utcnow())
    return dict(
        is_vip=active,
        vip_until=until.isoformat() if active else None,
        hide_bot_ads=bool(active and row["hide_bot_ads"]),
        bonus_multiplier=row["bonus_multiplier"] if active else "1",
        revision=row["revision"] if row else 0,
    )


def account(c, uid):
    return c.execute("SELECT * FROM accounts WHERE user_id=?", (str(uid),)).fetchone()


def db_link_firebase_account(c, fid, uid, provider):
    conflict = c.execute(
        "SELECT 1 FROM firebase_links WHERE (firebase_uid=? AND telegram_user_id<>?) OR (firebase_uid<>? AND telegram_user_id=?)",
        (fid, uid, fid, uid),
    ).fetchone()
    if conflict:
        raise Problem("An account is already linked to another profile. Contact support.", 409)
    legacy = "firebase:" + fid
    if c.execute("SELECT 1 FROM blocked_users WHERE user_id=?", (legacy,)).fetchone():
        raise Problem("Access restricted.", 403)
    c.execute(
        """INSERT INTO firebase_links(firebase_uid,telegram_user_id,provider,linked_at,google_verified,phone_verified)
        VALUES(?,?,?,?,?,?) ON CONFLICT(firebase_uid) DO UPDATE SET provider=excluded.provider,linked_at=excluded.linked_at,
        google_verified=max(google_verified,excluded.google_verified),phone_verified=max(phone_verified,excluded.phone_verified),
        email='',display_name=''""",
        (fid, uid, provider, now_str(), int(provider == "google.com"), int(provider == "phone")),
    )
    for t in ("orders", "support_tickets"):
        c.execute(f"UPDATE {t} SET user_id=?,chat_id=? WHERE user_id=?", (uid, int(uid), legacy))
    c.execute("UPDATE analytics_events SET user_id=? WHERE user_id=?", (uid, legacy))
    for t in ("saved_wallets", "user_favorites"):
        c.execute(f"UPDATE OR IGNORE {t} SET user_id=? WHERE user_id=?", (uid, legacy))
    c.execute(
        "DELETE FROM accounts WHERE user_id=? AND NOT EXISTS(SELECT 1 FROM saved_wallets WHERE user_id=?)",
        (legacy, legacy),
    )
    info=c.execute("SELECT phone,email FROM contact_index WHERE fid=?",(fid,)).fetchone()
    track_registration(c,uid,*(info or ("","")))
    return flags(c, uid)


migrate()


def verify_telegram_init_data(
    init_data_raw: str, bot_token: str, max_age_seconds: int = INIT_DATA_MAX_AGE_SECONDS
):
    """Verifies the Telegram Mini App initData signature using HMAC-SHA256."""
    raw = (init_data_raw or "").strip()
    if not raw:
        return False, None, "Missing Telegram initData."

    try:
        parsed_pairs = parse_qsl(raw, keep_blank_values=True, strict_parsing=True)
        if len({key for key, _ in parsed_pairs}) != len(parsed_pairs):
            return False, None, "Duplicate fields in initData."
        pairs = dict(parsed_pairs)
    except Exception:
        return False, None, "Invalid format for initData."

    received_hash = (pairs.pop("hash", "") or "").strip().lower()
    if not re.fullmatch("[0-9a-f]{64}", received_hash):
        return False, None, "Missing hash in initData."

    auth_date_raw = pairs.get("auth_date")
    try:
        auth_date = int(auth_date_raw)
    except (TypeError, ValueError):
        return False, None, "Invalid auth_date in initData."

    now_epoch = int(time.time())
    if auth_date > now_epoch + 60:
        return False, None, "auth_date is in the future."
    if max_age_seconds > 0 and (now_epoch - auth_date) > max_age_seconds:
        return False, None, "The initData session has expired."

    data_check_string = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
    secret_key = hmac.new(b"WebAppData", bot_token.encode("utf-8"), hashlib.sha256).digest()
    computed_hash = hmac.new(secret_key, data_check_string.encode("utf-8"), hashlib.sha256).hexdigest().lower()

    if not hmac.compare_digest(computed_hash, received_hash):
        return False, None, "Invalid HMAC-SHA256 signature for initData."

    user_info = None
    if pairs.get("user"):
        try:
            parsed_user = json.loads(pairs["user"])
            if isinstance(parsed_user, dict):
                user_info = parsed_user
        except Exception:
            pass

    return True, user_info, ""


# A session is issued only on fresh Telegram authentication and stays in the WebView's memory.
_entry_lock = threading.Lock()
_entry = {}


def owner_session(raw, token, redeem=False):
    with _entry_lock:
        if not token or time.monotonic() >= _entry.get("until", 0):
            return ""
        if redeem and hmac.compare_digest(token.encode(), _entry.get("ticket", "").encode()):
            _entry.clear()
            _entry.update(raw=raw, session=secrets.token_urlsafe(32), until=time.monotonic()+14400)
            return _entry["session"]
        if raw == _entry.get("raw") and hmac.compare_digest(token.encode(), _entry["session"].encode()):
            return token
        return ""


def _extract_verified_tg_user(req):
    raw = req.headers.get("X-Telegram-Init-Data", "")
    if len(raw) > 16384:
        raise Problem("Oversized initData.", 401)
    session = req.headers.get("X-Owner-Session", "")
    resumed = bool(owner_session(raw, session))
    ok, user, _ = verify_telegram_init_data(raw, TOKEN, 4 * 3600 if resumed else INIT_DATA_MAX_AGE_SECONDS)
    if resumed and (not user or str(user.get("id")) != TYNEX_OWNER_ID):
        raise Problem("Reopen the app.",401,"telegram_required")
    if not ok or not isinstance(user, dict) or type(user.get("id")) is not int or not 0 < user["id"] < 2**53:
        raise Problem("Reopen the Mini App using /app in a private chat with the bot.", 401, "telegram_required")
    revoked=one("SELECT revoked FROM directory WHERE uid=?",(str(user["id"]),))
    if revoked and revoked[0] and int(dict(parse_qsl(raw))["auth_date"]) <= revoked[0]:
        raise Problem("Session reset. Reopen the Mini App.",401,"telegram_required")
    grant = owner_session(raw, session, req.endpoint == "api_me") if str(user["id"]) == TYNEX_OWNER_ID else ""
    return {"id": str(user["id"]), "username":user.get("username",""), "telegram_verified": True, "name": clean_text(user.get("first_name"), 100, "User"), "owner_session": grant}


def _is_tynex_admin(user):
    return bool(user and user.get("owner_session") and user.get("telegram_verified") is True and str(user.get("id")) == TYNEX_OWNER_ID)


_certs = {}
_cert_lock = threading.Lock()


def verify_firebase_id_token(token):
    if not FIREBASE_PROJECT_ID or not FIREBASE_API_KEY or not jwt:
        raise Problem("Firebase is not configured on the server.", 503)
    try:
        if not token or len(token) > 10000:
            raise ValueError
        head = jwt.get_unverified_header(token)
        if head.get("alg") != "RS256" or not head.get("kid"):
            raise ValueError
        with _cert_lock:
            if _certs.get("expires", 0) <= time.time():
                r = requests.get(
                    "https://www.googleapis.com/robot/v1/metadata/x509/securetoken@system.gserviceaccount.com",
                    timeout=6,
                    allow_redirects=False,
                )
                r.raise_for_status()
                ttl = re.search(r"max-age=(\d+)", r.headers.get("Cache-Control", ""))
                _certs.update(keys=r.json(), expires=time.time() + min(21600, int(ttl[1]) if ttl else 300))
            key = x509.load_pem_x509_certificate(_certs["keys"][head["kid"]].encode()).public_key()
        claims = jwt.decode(
            token,
            key,
            algorithms=["RS256"],
            audience=FIREBASE_PROJECT_ID,
            issuer="https://securetoken.google.com/" + FIREBASE_PROJECT_ID,
            options={"require": ["exp", "iat", "aud", "iss", "sub", "auth_time"], "strict_aud": True},
        )
        if not 1 <= len(claims["sub"]) <= 128 or not 0 <= time.time() - int(claims["auth_time"]) <= 300:
            raise ValueError
        provider = claims["firebase"]["sign_in_provider"]
        if provider == "google.com":
            if (
                claims.get("email_verified") is not True
                or not claims.get("email")
                or not claims["firebase"]["identities"].get("google.com")
            ):
                raise ValueError
        elif provider == "phone":
            phone = claims["phone_number"]
            if not re.fullmatch(r"\+[1-9][0-9]{7,14}", phone) or not phonenumbers.is_valid_number(
                phonenumbers.parse(phone, None)
            ):
                raise ValueError
        else:
            raise ValueError
        # Check disabled/revoked accounts and current provider association.
        r = requests.post(
            "https://identitytoolkit.googleapis.com/v1/accounts:lookup",
            params={"key": FIREBASE_API_KEY},
            json={"idToken": token},
            timeout=7,
            allow_redirects=False,
        )
        if r.status_code != 200:
            raise ValueError
        record = r.json()["users"][0]
        if (
            record["localId"] != claims["sub"]
            or record.get("disabled")
            or int(record.get("validSince", 0)) > int(claims["auth_time"])
        ):
            raise ValueError
        if provider == "google.com" and not any(
            p.get("providerId") == provider and p.get("rawId") in claims["firebase"]["identities"]["google.com"]
            for p in record["providerUserInfo"]
        ):
            raise ValueError
        if provider == "phone" and record.get("phoneNumber") != claims["phone_number"]:
            raise ValueError
        with tx() as c:
            field="email" if provider=="google.com" else "phone"
            identifier=claims["email"] if field=="email" else claims["phone_number"]
            c.execute(f"INSERT INTO contact_index(fid,{field}) VALUES(?,?) ON CONFLICT(fid) DO UPDATE SET {field}=excluded.{field}",
                      (claims["sub"],contact_key(identifier)))
        return claims["sub"], provider, int(claims["exp"]), int(claims["auth_time"])
    except requests.RequestException:
        raise Problem("Firebase is temporarily unavailable.", 503) from None
    except Exception:
        raise Problem(
            "Could not verify your Google account or phone number. Sign in again.", 401, "firebase_invalid"
        ) from None


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


def verified_proof():
    header = request.headers.get("Authorization", "")
    if not header.startswith("Bearer "):
        raise Problem("Firebase confirmation missing.", 401)
    token = header[7:]
    return (*verify_firebase_id_token(token), digest(token))


def consume_token(c, key, exp):
    if exp <= time.time() or not c.execute("INSERT OR IGNORE INTO used_tokens VALUES(?,?)", (key, exp)).rowcount:
        raise Problem("Confirmation already used or expired.", 409)


def get_last_valid_pair(user_id):
    for item in reversed(db.get_user_orders(user_id, limit=20)):
        give_lbl = item.get("give")
        get_lbl = item.get("get")
        if give_lbl in ASSETS and get_lbl in ASSETS and give_lbl != get_lbl:
            return give_lbl, get_lbl
    return None


def assets_in_category(category_key, exclude_label=None):
    _, labels = ASSET_CATEGORIES.get(category_key, ASSET_CATEGORIES["popular"])
    return [lbl for lbl in labels if lbl in ASSETS and lbl != exclude_label]


def fmt_unit_rate(amount_give, amount_get):
    try:
        g = Decimal(amount_give)
        r = Decimal(amount_get)
        if g > 0 and r > 0:
            return fmt_amount(round(r / g, 24))
    except (TypeError, ValueError, ZeroDivisionError):
        pass
    return "—"


def quick_presets_for_asset(asset_label):
    ticker = ASSETS.get(asset_label, {}).get("ticker", "").lower()
    if ticker in {"usdt", "usdc", "dai"}:
        return [50, 100, 250, 500, 1000]
    if ticker in {"btc", "eth"}:
        return ["0.01", "0.05", "0.1", "0.25", "0.5"]
    return [1, 5, 25, 100, 500]


def example_amount_hint(asset_label):
    presets = quick_presets_for_asset(asset_label)
    sample = presets[1] if len(presets) > 1 else presets[0]
    return f"{sample} {asset_label}"


def build_qr_photo(address):
    if not QR_AVAILABLE or not address or address == "—":
        return None
    try:
        qr = qrcode.QRCode(
            version=None,
            error_correction=ERROR_CORRECT_M,
            box_size=10,
            border=4,
        )
        qr.add_data(address.strip())
        qr.make(fit=True)
        img = qr.make_image(fill_color="black", back_color="white")
        buf = io.BytesIO()
        img.save(buf, format="PNG")
        buf.seek(0)
        buf.name = "deposit_qr.png"
        return buf
    except Exception:
        return None


# ==============================================================================
# WALLET ADDRESS FORMAT AND CHECKSUM VALIDATION (re + hashlib)
# ==============================================================================
BASE58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
RIPPLE_BASE58_ALPHABET = "rpshnaf39wBUDNEGHJKLM4PQRST7VWXYZ2bcdeCg65jkm8oFqi1tuvAxyz"


def _base58_decode(address: str, alphabet=BASE58_ALPHABET):
    """Strict Base58 decoding that preserves leading zero bytes."""
    if not isinstance(address, str) or not address:
        return None
    indexes = {char: idx for idx, char in enumerate(alphabet)}
    if any(ch not in indexes for ch in address):
        return None
    number = 0
    for char in address:
        number = number * 58 + indexes[char]
    body = number.to_bytes((number.bit_length() + 7) // 8, "big") if number else b""
    zeros = len(address) - len(address.lstrip(alphabet[0]))
    return (b"\x00" * zeros) + body


def _b58decode_check(address: str, alphabet=BASE58_ALPHABET):
    """Base58Check: decoding with mandatory verification of SHA256d checksum."""
    raw = _base58_decode(address, alphabet)
    if raw is None or len(raw) < 5:
        return None
    payload, checksum = raw[:-4], raw[-4:]
    expected = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    return payload if hmac.compare_digest(checksum, expected) else None


def _bech32_polymod(values):
    generators = (0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)
    chk = 1
    for value in values:
        top = chk >> 25
        chk = ((chk & 0x1FFFFFF) << 5) ^ value
        for i, generator in enumerate(generators):
            if (top >> i) & 1:
                chk ^= generator
    return chk


def _bech32_decode(address, *, max_length=90):
    """Returns (hrp, data, encoding) only for a valid checksum Bech32/Bech32m."""
    if not isinstance(address, str) or not (8 <= len(address) <= max_length):
        return None
    if address.lower() != address and address.upper() != address:
        return None
    addr = address.lower()
    if any(ord(ch) < 33 or ord(ch) > 126 for ch in addr):
        return None
    pos = addr.rfind("1")
    if pos < 1 or pos + 7 > len(addr):
        return None
    hrp = addr[:pos]
    charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
    try:
        data = [charset.index(ch) for ch in addr[pos + 1 :]]
    except ValueError:
        return None
    expanded = [ord(ch) >> 5 for ch in hrp] + [0] + [ord(ch) & 31 for ch in hrp]
    check = _bech32_polymod(expanded + data)
    if check == 1:
        encoding = "bech32"
    elif check == 0x2BC830A3:
        encoding = "bech32m"
    else:
        return None
    return hrp, data[:-6], encoding


def _convertbits(data, frombits, tobits, pad=False):
    acc = 0
    bits = 0
    result = []
    maxv = (1 << tobits) - 1
    max_acc = (1 << (frombits + tobits - 1)) - 1
    for value in data:
        if value < 0 or (value >> frombits):
            return None
        acc = ((acc << frombits) | value) & max_acc
        bits += frombits
        while bits >= tobits:
            bits -= tobits
            result.append((acc >> bits) & maxv)
    if pad:
        if bits:
            result.append((acc << (tobits - bits)) & maxv)
    elif bits >= frombits or ((acc << (tobits - bits)) & maxv):
        return None
    return bytes(result)


def _valid_segwit_address(address, expected_hrp):
    decoded = _bech32_decode(address)
    if not decoded:
        return False
    hrp, data, encoding = decoded
    if hrp != expected_hrp or not data:
        return False
    witness_version = data[0]
    if witness_version > 16:
        return False
    program = _convertbits(data[1:], 5, 8, pad=False)
    if program is None or not (2 <= len(program) <= 40):
        return False
    if witness_version == 0:
        return encoding == "bech32" and len(program) in (20, 32)
    return encoding == "bech32m"


def is_valid_trc20(address: str) -> bool:
    addr = address.strip()
    if not re.fullmatch(r"T[1-9A-HJ-NP-Za-km-z]{33}", addr):
        return False
    payload = _b58decode_check(addr)
    return payload is not None and len(payload) == 21 and payload[0] == 0x41


def _keccak256(data: bytes) -> bytes:
    """Minimal Keccak-256 implementation for EIP-55 validation without external packages."""
    mask = (1 << 64) - 1
    rotations = (
        (0, 36, 3, 41, 18),
        (1, 44, 10, 45, 2),
        (62, 6, 43, 15, 61),
        (28, 55, 25, 21, 56),
        (27, 20, 39, 8, 14),
    )
    round_constants = (
        0x0000000000000001,
        0x0000000000008082,
        0x800000000000808A,
        0x8000000080008000,
        0x000000000000808B,
        0x0000000080000001,
        0x8000000080008081,
        0x8000000000008009,
        0x000000000000008A,
        0x0000000000000088,
        0x0000000080008009,
        0x000000008000000A,
        0x000000008000808B,
        0x800000000000008B,
        0x8000000000008089,
        0x8000000000008003,
        0x8000000000008002,
        0x8000000000000080,
        0x000000000000800A,
        0x800000008000000A,
        0x8000000080008081,
        0x8000000000008080,
        0x0000000080000001,
        0x8000000080008008,
    )

    def rotate(value, shift):
        if shift == 0:
            return value & mask
        return ((value << shift) | (value >> (64 - shift))) & mask

    def permute(state):
        for rc in round_constants:
            c = [state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20] for x in range(5)]
            d = [c[(x - 1) % 5] ^ rotate(c[(x + 1) % 5], 1) for x in range(5)]
            for y in range(5):
                for x in range(5):
                    state[x + 5 * y] ^= d[x]
            b = [0] * 25
            for y in range(5):
                for x in range(5):
                    b[y % 5 + 5 * ((2 * x + 3 * y) % 5)] = rotate(state[x + 5 * y], rotations[x][y])
            for y in range(5):
                for x in range(5):
                    state[x + 5 * y] = b[x + 5 * y] ^ ((~b[(x + 1) % 5 + 5 * y]) & b[(x + 2) % 5 + 5 * y])
            state[0] ^= rc

    rate = 136
    padded = bytearray(data)
    padded.append(0x01)  # Keccak padding, not SHA3 padding.
    padded.extend(b"\x00" * ((rate - (len(padded) % rate)) % rate))
    padded[-1] |= 0x80
    state = [0] * 25
    for offset in range(0, len(padded), rate):
        block = padded[offset : offset + rate]
        for i in range(rate // 8):
            state[i] ^= int.from_bytes(block[i * 8 : (i + 1) * 8], "little")
        permute(state)
    output = b"".join(lane.to_bytes(8, "little") for lane in state)
    return output[:32]


def is_valid_erc20(address: str) -> bool:
    # EVM addresses use the 0x prefix followed by exactly 40 hexadecimal digits.
    addr = address.strip()
    if not re.fullmatch(r"0x[a-fA-F0-9]{40}", addr):
        return False
    body = addr[2:]
    # All-lowercase and all-uppercase addresses are accepted. Mixed-case addresses
    # must pass the EIP-55 checksum (Keccak-256).
    if body == body.lower() or body == body.upper():
        return True
    try:
        from Crypto.Hash import keccak

        digest = keccak.new(digest_bits=256, data=body.lower().encode("ascii")).hexdigest()
    except Exception:
        digest = _keccak256(body.lower().encode("ascii")).hex()
    for char, nibble in zip(body, digest):
        if char.isalpha():
            expected_upper = int(nibble, 16) >= 8
            if char.isupper() != expected_upper:
                return False
    return True


def is_valid_btc(address: str) -> bool:
    addr = address.strip()
    payload = _b58decode_check(addr)
    if payload is not None and len(payload) == 21 and payload[0] in (0x00, 0x05):
        return True
    return _valid_segwit_address(addr, "bc")


def is_valid_ltc(address: str) -> bool:
    addr = address.strip()
    payload = _b58decode_check(addr)
    if payload is not None and len(payload) == 21 and payload[0] in (0x30, 0x32):
        return True
    return _valid_segwit_address(addr, "ltc")


def is_valid_doge(address: str) -> bool:
    payload = _b58decode_check(address.strip())
    return payload is not None and len(payload) == 21 and payload[0] in (0x1E, 0x16)


def is_valid_xrp(address: str) -> bool:
    payload = _b58decode_check(address.strip(), RIPPLE_BASE58_ALPHABET)
    return payload is not None and len(payload) == 21 and payload[0] == 0x00


def is_valid_sol(address: str) -> bool:
    decoded = _base58_decode(address.strip())
    return decoded is not None and len(decoded) == 32


def _crc16_xmodem(data: bytes) -> int:
    crc = 0
    for byte in data:
        crc ^= byte << 8
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1021) & 0xFFFF if crc & 0x8000 else (crc << 1) & 0xFFFF
    return crc


def is_valid_ton(address: str) -> bool:
    addr = address.strip()
    # Raw TON form: workchain:64 hex chars.
    if re.fullmatch(r"(?:0|-1):[0-9a-fA-F]{64}", addr):
        return True
    # Friendly form: base64url of 34-byte payload + 2-byte CRC16-XMODEM.
    if not re.fullmatch(r"[A-Za-z0-9_-]{48}", addr):
        return False
    import base64

    try:
        raw = base64.urlsafe_b64decode(addr + "==")
    except Exception:
        return False
    if len(raw) != 36:
        return False
    tag = raw[0]
    if tag not in (0x11, 0x51) or raw[1] not in (0, 255):
        return False
    expected = _crc16_xmodem(raw[:34]).to_bytes(2, "big")
    return hmac.compare_digest(raw[34:], expected)


def is_valid_ada(address: str) -> bool:
    # CIP-19 base addresses are 103 characters. Keep the SegWit limit separate.
    decoded = _bech32_decode(address, max_length=103)
    if not decoded:
        return False
    hrp, data, encoding = decoded
    if hrp != "addr" or encoding != "bech32":
        return False
    payload = _convertbits(data, 5, 8, pad=False)
    if not payload or (payload[0] & 0x0F) != 1:
        return False
    kind = payload[0] >> 4
    if kind <= 3:  # Base: payment and stake credentials
        return len(payload) == 57
    if kind in (6, 7):  # Enterprise: payment credential only
        return len(payload) == 29
    if kind not in (4, 5):
        return False
    # Pointer: three canonical big-endian base-128 integers after the payment hash.
    pos = 29
    for limit in (0xFFFFFFFF, 0xFFFF, 0xFFFF):  # slot, transaction, certificate
        if pos >= len(payload) or payload[pos] == 0x80:
            return False
        value = 0
        while pos < len(payload):
            byte = payload[pos]
            pos += 1
            value = (value << 7) | (byte & 0x7F)
            if value > limit:
                return False
            if not (byte & 0x80):
                break
        else:
            return False
    return pos == len(payload)


def is_valid_dot(address: str) -> bool:
    raw = _base58_decode(address.strip())
    if raw is None or len(raw) not in (35, 36):
        return False
    # The SS58 prefix takes 1 or 2 bytes. The checksum occupies the last 2 bytes.
    first = raw[0]
    prefix_len = 1 if first < 64 else 2
    if len(raw) != prefix_len + 32 + 2:
        return False
    if first != 0:
        return False
    if prefix_len == 2 and (first & 0x40) == 0:
        return False
    expected = hashlib.blake2b(b"SS58PRE" + raw[:-2], digest_size=64).digest()[:2]
    return hmac.compare_digest(raw[-2:], expected)


def validate_wallet_format(asset_label, wallet):
    if not isinstance(asset_label, str) or asset_label not in ASSETS:
        return False, "Unknown asset or network. Address not saved."
    if not isinstance(wallet, str):
        return False, "Enter the address as text."
    addr = wallet.strip()
    if not addr or addr != wallet or any(ch.isspace() for ch in addr):
        return False, "The address is empty or contains spaces or line breaks."
    if len(addr) > 128:
        return False, "Address too long. Check the copied address."

    network = ASSETS[asset_label].get("network")
    validators = {
        "eth": is_valid_erc20,
        "bsc": is_valid_erc20,
        "polygon": is_valid_erc20,
        "cchain": is_valid_erc20,
        "trx": is_valid_trc20,
        "btc": is_valid_btc,
        "ltc": is_valid_ltc,
        "doge": is_valid_doge,
        "xrp": is_valid_xrp,
        "xlm": is_valid_xlm,
        "sol": is_valid_sol,
        "ton": is_valid_ton,
        "ada": is_valid_ada,
        "dot": is_valid_dot,
    }
    validator = validators.get(network)
    if validator is None:
        return (
            False,
            f"Strict validation is unavailable for {html.escape(str(network))}. Address not saved.",
        )
    if not validator(addr) or addr.lower() == "0x" + "0" * 40:
        messages = {
            "eth": "EVM address must start with 0x followed by exactly 40 hexadecimal digits (42 characters in total).",
            "bsc": "BEP20 address must start with 0x followed by exactly 40 hexadecimal digits.",
            "polygon": "Polygon address must start with 0x followed by exactly 40 hexadecimal digits.",
            "cchain": "Avalanche C-Chain address must start with 0x followed by exactly 40 hexadecimal digits.",
            "trx": "Invalid TRON address. Base58Check failed.",
            "btc": "Invalid Bitcoin address format or Bech32/Base58Check checksum.",
            "ltc": "Invalid Litecoin address or checksum.",
            "doge": "Invalid Dogecoin address or checksum.",
            "xrp": "Invalid XRP address. Ripple Base58Check failed.",
            "sol": "A Solana address must decode to exactly 32 bytes.",
            "ton": "Invalid TON address format or CRC16 checksum.",
            "ada": "Invalid Cardano address format or Bech32 checksum.",
            "dot": "Invalid Polkadot address length or SS58 checksum.",
        }
        return False, messages.get(network, "Address failed strict validation.")
    return True, ""


def validate_memo_tag(asset_label, memo_text):
    tag = (memo_text or "").strip()
    if not tag:
        return True, ""
    if any(ch.isspace() for ch in tag) or len(tag) > 64:
        return False, "The tag or memo must be 64 characters or fewer and contain no spaces."
    if ASSETS.get(asset_label, {}).get("network") == "xrp" and not re.fullmatch(r"[0-9]{1,10}", tag):
        return False, "The <b>XRP</b> Destination Tag must be numeric (up to 10 digits)."
    if asset_label not in MEMO_REQUIRED_ASSETS or not tag.isprintable() or tag.lower() in {"нет", "skip", "-"}:
        return False, "Unexpected tag. Use the separate confirmation to leave it blank."
    if asset_label == "XRP" and int(tag) > 4294967295:
        return False, "XRP tag outside the uint32 range."
    if asset_label == "XLM" and len(tag.encode()) > 28:
        return False, "Stellar memo exceeds 28 bytes."
    return True, tag


def cn_headers(active=False):
    return {"x-changenow-api-key": VIP_KEY if active else CHANGENOW_API_KEY, "Content-Type": "application/json"}


def invalid_constant(_):
    raise ValueError("Invalid numeric constant")


def provider_response(response):
    if response.status_code not in (200, 201):
        raise Problem(UNAVAILABLE, 502, "provider") from ValueError(f"ChangeNOW HTTP {response.status_code}")
    try:
        data = json.loads(response.content, parse_float=Decimal, parse_constant=invalid_constant)
        if not isinstance(data, dict) or data.get("error"):
            raise ValueError
        return data
    except ValueError:
        raise Problem(UNAVAILABLE, 502, "provider") from None


def cn_get(path, params, active=False):
    try:
        response = requests.get(
            CN_BASE_URL + path, params=params, headers=cn_headers(active), timeout=(3, 8), allow_redirects=False
        )
        if path in ("/exchange/range", "/exchange/estimated-amount") and response.status_code in (400, 422):
            try:
                payload = response.json()
            except ValueError:
                payload = {}
            if isinstance(payload, dict):
                reason = " ".join(str(payload.get(k, "")) for k in ("error", "message", "description")).lower()
                if "inactive" in reason:
                    raise Problem("This route is temporarily unavailable. Try another network or pair.", 422, "pair")
                if "amount" in reason and any(k in reason for k in ("minimum", "small", "low")):
                    raise Problem("Below the provider minimum. Increase the amount.", 422, "limits")
                if "amount" in reason and any(k in reason for k in ("maximum", "large", "high")):
                    raise Problem("Above the provider maximum. Reduce the amount.", 422, "limits")
                if "fixed" in reason:
                    raise Problem("Fixed rate unavailable. Try Standard.", 422, "flow")
        return provider_response(response)
    except requests.RequestException as exc:
        raise Problem(UNAVAILABLE, 503, "provider") from exc


def pair_params(give, get, flow):
    if (
        not isinstance(give, str)
        or not isinstance(get, str)
        or give not in ASSETS
        or get not in ASSETS
        or give == get
        or flow not in ("standard", "fixed-rate")
    ):
        raise Problem("Choose valid assets, networks and a rate type.")
    a, b = ASSETS[give], ASSETS[get]
    return dict(
        fromCurrency=a["ticker"],
        fromNetwork=a["network"],
        toCurrency=b["ticker"],
        toNetwork=b["network"],
        flow=flow,
    )


# Optional independent transfer index. The endpoint must return observed transfers,
# never a verdict based on client-supplied amounts or destination addresses.
CHAIN_URL = os.getenv("TYNEX_CHAIN_URL", "").strip()
CHAIN_RULES = json.loads(os.getenv("TYNEX_CHAIN_RULES", "{}"))
if CHAIN_URL or CHAIN_RULES:
    webapp_origin(CHAIN_URL)
    if not CHAIN_URL.startswith("https://") or not isinstance(CHAIN_RULES, dict) or not CHAIN_RULES:
        raise RuntimeError("Specify the HTTPS API and transfer verification rules.")
    for asset, rule in CHAIN_RULES.items():
        if (asset not in ASSETS or not isinstance(rule, dict)
                or type(rule.get("confirmations")) is not int or rule["confirmations"] < 1
                or not isinstance(rule.get("contract"), str)
                or (ASSETS[asset]["ticker"] in {"usdt","usdc","link","dai","shib"}
                    and not validate_wallet_format(asset, rule["contract"])[0])):
            raise RuntimeError("Check the contract and confirmation count in TYNEX_CHAIN_RULES.")


def verify_transfers(item, data):
    if not CHAIN_URL or normalize_status(data.get("status")) != "finished":
        return
    for asset, address, memo, txid, amount in (
        (item["give"], item["payin"], item["payin_extra_id"],
         data.get("payinHash") or item.get("payin_hash"),
         provider_amount(data, "amountFrom","actualAmountFrom","amountSend") or item.get("actual_in")),
        (item["get"], item["wallet"], item["memo_tag"],
         data.get("payoutHash") or item.get("payout_hash"),
         provider_amount(data, "amountTo","actualAmountTo","amountReceive") or item.get("actual_out")),
    ):
        rule = CHAIN_RULES.get(asset)
        if not rule or not checked_hash(txid) or not amount:
            raise Problem("Not enough information to verify the transfer.", 502)
        meta = ASSETS[asset]
        try:
            response = requests.get(CHAIN_URL, params={"network":meta["network"],"hash":txid},
                headers={"Authorization":"Bearer " + os.getenv("TYNEX_CHAIN_TOKEN","")},
                timeout=(3,8), allow_redirects=False)
            result = provider_response(response)
        except requests.RequestException:
            raise Problem("Transfer verification is temporarily unavailable.", 503) from None
        transfers = result.get("transfers")
        if (result.get("network") != meta["network"] or result.get("hash") != txid
                or result.get("success") is not True or type(result.get("confirmations")) is not int
                or result["confirmations"] < rule["confirmations"] or not isinstance(transfers,list)):
            raise Problem("Waiting for transfer confirmation.", 502)
        matches = [t for t in transfers if isinstance(t,dict) and t.get("to") == address
                   and t.get("contract") == rule["contract"] and t.get("ticker") == meta["ticker"]
                   and extra(t,"memo") == (memo or "")]
        if sum((money(t.get("amount")) for t in matches), Decimal(0)) != money(amount):
            raise Problem("Transfer requires verification.", 502)


def check_pair(data, params, required=False):
    for k in ("fromCurrency", "toCurrency", "fromNetwork", "toNetwork", "flow"):
        if k in data or (required and k != "flow"):
            if str(data.get(k)).lower() != params[k]:
                raise Problem("Pair or network mismatch in the exchange provider’s response.", 502)


def cn_range_limits(give_label, get_label, flow="standard", active=False):
    p = pair_params(give_label, get_label, flow)
    data = cn_get("/exchange/range", p, active)
    check_pair(data, p)
    low = money(data.get("minAmount"), True)
    high = money(data["maxAmount"]) if data.get("maxAmount") is not None else None
    if high is not None and low > high:
        raise Problem(UNAVAILABLE, 502)
    return local_limits(give_label,get_label,low,high)


def check_limits(value, limits, asset):
    low, high = limits["minAmount"], limits["maxAmount"]
    if value < low or high is not None and value > high:
        raise Problem(
            f"Check the amount in {asset}. Minimum {fmt_amount(low)}, maximum {fmt_amount(high)}.", 422, "limits"
        )


def cn_estimate_quote(give_label, get_label, amount, flow="standard", calc_mode="direct", active=False):
    p = pair_params(give_label, get_label, flow)
    if calc_mode not in ("direct", "reverse"):
        raise Problem("Invalid calculation direction.")
    p["type"] = calc_mode
    field = "fromAmount" if calc_mode == "direct" else "toAmount"
    p[field] = fmt_amount(amount)
    if flow == "fixed-rate":
        p["useRateId"] = "true"
    data = cn_get("/exchange/estimated-amount", p, active)
    check_pair(data, p)
    a, b = money(data.get("fromAmount")), money(data.get("toAmount"))
    if data.get("type", calc_mode) != calc_mode:
        raise Problem("Calculation direction mismatch.", 502)
    if money(data[field]) != money(amount):
        raise Problem("The provider changed the requested amount. Check the precision and get a new quote.", 409)
    expires = utcnow() + timedelta(seconds=rules().get("ttl",90))
    rid = None
    if flow == "fixed-rate":
        rid = data.get("rateId")
        if not isinstance(rid, str) or not rid.strip():
            raise Problem("Rate lock unavailable.", 409)
        expires = provider_date(data.get("validUntil"))
    if expires <= utcnow() + timedelta(seconds=3):
        raise Problem(EXPIRED, 409)
    fee = data.get("networkFee")
    return dict(
        fromAmount=a,
        toAmount=b,
        rateId=rid,
        validUntil=expires.isoformat(),
        rate_expires_at=expires.isoformat(),
        networkFee=fmt_amount(money(fee, True)) if fee is not None else None,
        feeAmount=Decimal(0),
        unit_rate=fmt_amount(round(b / a, 24)),
        warning=str(data.get("warningMessage") or "")[:300],
    )


def cn_estimate(give, get, amt, flow="standard", active=False):
    return cn_estimate_quote(give, get, amt, flow, active=active)["toAmount"]


def make_quote(uid, give, get, amount, flow, mode):
    require_exchange(uid)
    check_module("pause_fixed" if flow=="fixed-rate" else "pause_exchange")
    if CHAIN_URL and any(not isinstance(a,str) or a not in CHAIN_RULES for a in (give,get)):
        raise Problem("Verification is not configured for this network.", 422)
    try:
        n = amount_input(amount)
    except ValueError:
        raise Problem("Enter a positive number with up to 18 decimal places, without exponents.") from None
    try:
        with db._lock:
            tier=check_tier(db._conn,uid)
        active=tier["active"]
        lim = tier_limits(cn_range_limits(give, get, flow,active),active)
        if mode == "direct":
            check_limits(n, lim, give)
        q = cn_estimate_quote(give, get, n, flow, mode,active)
        q.update(partnerVIP=active,feePercent=tier["fee"],feeAmount=q["fromAmount"]*Decimal(tier["fee"])/100)
    except Problem as exc:
        if exc.status >= 500:
            provider_failure(uid, give, get, exc)
        raise
    check_limits(q["fromAmount"], lim, give)
    q.update(quote_id=secrets.token_urlsafe(20), give=give, get=get, flow=flow, calc_mode=mode, **lim)
    with tx() as c:
        require_exchange(uid, c)
        # Keep the original key selection for polling if VIP pricing is enabled later.
        stored = dict(q, usesVipKey=active and VIP_DISCOUNT_ENABLED)
        c.execute(
            "INSERT INTO quotes VALUES(?,?,?,?,?)",
            (q["quote_id"], str(uid), json.dumps(stored, default=fmt_amount), q["rate_expires_at"], now_str()),
        )
        record_event(c, "quote_success", uid, give, get, n, flow)
    q.pop("rateId")
    return q


def _format_limits_line(give_label, get_label, flow="standard", uid=None):
    try:
        with db._lock:
            active=check_tier(db._conn,uid)["active"]
        lim = tier_limits(cn_range_limits(give_label,get_label,flow,active),active)
    except Exception:
        return ""
    min_a = lim.get("minAmount")
    max_a = lim.get("maxAmount")
    parts = []
    if min_a is not None:
        parts.append(f"min. <b>{fmt_amount(min_a)} {give_label}</b>")
    if max_a is not None:
        parts.append(f"max. <b>{fmt_amount(max_a)} {give_label}</b>")
    if not parts:
        return ""
    return f"\n• Allowed range: {' — '.join(parts)}"


def cn_create_exchange(
    give_label,
    get_label,
    amount_give,
    amount_get,
    payout_address,
    flow="standard",
    rate_id=None,
    calc_mode="direct",
    memo_tag="",
    active=False,
):
    if give_label not in ASSETS or get_label not in ASSETS or give_label == get_label:
        raise ValueError("Invalid asset pair.")
    wallet_ok, wallet_error = validate_wallet_format(get_label, payout_address)
    if not wallet_ok:
        raise ValueError(wallet_error)
    memo_ok, memo_result = validate_memo_tag(get_label, memo_tag)
    if not memo_ok:
        raise ValueError(memo_result)
    src, dst = ASSETS[give_label], ASSETS[get_label]
    payload = {
        "fromCurrency": src["ticker"],
        "toCurrency": dst["ticker"],
        "fromNetwork": src["network"],
        "toNetwork": dst["network"],
        "address": payout_address,
        "flow": flow,
    }
    if memo_tag:
        payload["extraId"] = memo_tag
    if calc_mode == "reverse":
        payload["toAmount"] = str(amount_get)
        payload["type"] = "reverse"
    else:
        payload["fromAmount"] = str(amount_give)
        payload["type"] = "direct"
    if flow == "fixed-rate":
        if not isinstance(rate_id, str) or not rate_id.strip():
            raise ValueError("A current rateId is required for Fixed-rate. Refresh the quote.")
        payload["rateId"] = rate_id.strip()

    try:
        # A POST with an ambiguous result MUST NOT be retried automatically.
        response = requests.post(
            CN_BASE_URL + "/exchange", headers=cn_headers(active), json=payload, timeout=(4, 15), allow_redirects=False
        )
        if response.status_code in (400, 422):
            try:
                error = response.json()
            except ValueError:
                error = None
            if isinstance(error, dict) and error.get("error") and not error.get("id"):
                raise Problem(
                    "The exchange provider rejected the request. Check the amount, network, address and quote expiry.", 422, "declined"
                )
        return provider_response(response)
    except requests.RequestException:
        raise Problem(UNKNOWN, 503, "uncertain") from None


def validate_destination(get, wallet, memo, confirmed):
    if looks_private(wallet) or looks_private(memo):
        raise Problem("Remove private keys and recovery phrases.",400,"private_input")
    if not isinstance(wallet, str) or not isinstance(memo, str) or memo != memo.strip():
        raise Problem("Check the transfer details.")
    ok, error = validate_wallet_format(get, wallet)
    if not ok:
        raise Problem(re.sub("<[^>]+>", "", error))
    ok, tag = validate_memo_tag(get, memo)
    if not ok:
        raise Problem(re.sub("<[^>]+>", "", tag))
    if get in MEMO_REQUIRED_ASSETS and confirmed is not True:
        raise Problem("Confirm the Memo/Tag or confirm the recipient does not require one.")


def stale(q):
    return provider_date(q["rate_expires_at"]) <= utcnow() + timedelta(seconds=3)


def fetch_quote(c, uid, qid):
    row = c.execute(
        "SELECT payload,rate_expires_at FROM quotes WHERE quote_id=? AND user_id=?", (qid, str(uid))
    ).fetchone()
    if not row:
        raise Problem("Quote not found.", 404)
    try:
        q = json.loads(row["payload"], parse_float=Decimal)
        if (not isinstance(q, dict) or q.get("quote_id") != qid
                or q.get("calc_mode") not in ("direct", "reverse")):
            raise ValueError
        pair_params(q.get("give"), q.get("get"), q.get("flow"))
        for key in ("fromAmount", "toAmount"):
            q[key] = fmt_amount(money(q[key]))
        if q["flow"] == "fixed-rate" and not (isinstance(q.get("rateId"), str) and q["rateId"].strip()):
            raise ValueError
        # No copy of the expiry may extend the validity granted by the others.
        q["rate_expires_at"] = min(
            provider_date(row["rate_expires_at"]), provider_date(q["rate_expires_at"]), provider_date(q["validUntil"])
        ).isoformat()
    except (ValueError, KeyError, TypeError, Problem) as exc:
        raise Problem("Invalid quote data. Refresh the rate.", 409) from exc
    return q


def check_selection(q, selection):
    for key in ("give", "get", "flow", "calc_mode"):
        if key in selection and selection[key] != q[key]:
            raise Problem("Pair or rate type does not match the quote.", 409)
    for key in ("amount", "fromAmount", "toAmount"):
        if key not in selection:
            continue
        field = ("fromAmount" if q["calc_mode"] == "direct" else "toAmount") if key == "amount" else key
        try:
            if money(selection[key]) != money(q[field]):
                raise ValueError
        except (Problem, ValueError) as exc:
            raise Problem("Amount does not match the quote.", 409) from exc


def queue(c, uid, key, kind, oid="", data=None):
    if str(uid).isascii() and str(uid).isdigit():
        db._enqueue_notification_locked(key, uid, int(uid), oid, kind, data or {})


def intent_result(c, r):
    if not r or r["state"] not in ("creating", "pending", "created", "uncertain", "rejected",
                                   "expired", "cancelled", "declined"):
        raise Problem("Could not verify the order status.", 409)
    state = r["state"]
    if state == "created" and not c.execute(
        "SELECT 1 FROM orders WHERE order_id=? AND user_id=? AND quote_id=?",
        (r["order_id"], r["user_id"], r["quote_id"]),
    ).fetchone():
        raise Problem(UNKNOWN, 409, "uncertain")
    if state == "uncertain":
        raise Problem(UNKNOWN, 409, "uncertain")
    if state in ("rejected", "expired", "cancelled", "declined"):
        raise Problem(EXPIRED if state == "expired" else "Order closed. Request a new quote.", 409, state)
    return dict(
        ok=True,
        state=state,
        order_id=r["order_id"],
        exchange_id=r["order_id"],
        case_id=r["case_id"],
        quote_id=r["quote_id"],
    )


def submit(uid, qid, wallet, memo, confirmed, selection=None):
    uid = str(uid)
    if not isinstance(qid, str) or not re.fullmatch(r"[a-zA-Z0-9_-]{20,48}", qid):
        raise Problem("A server quote is required.")
    with tx() as c:
        require_exchange(uid, c)
        q = fetch_quote(c, uid, qid)
        check_selection(q, selection or {})
        validate_destination(q["get"], wallet, memo, confirmed)
        fp = digest(
            json.dumps(
                [
                    q["give"],
                    q["get"],
                    q["fromAmount"] if q["calc_mode"] == "direct" else q["toAmount"],
                    q["calc_mode"],
                    wallet,
                    memo,
                ]
            )
        )
        old = c.execute("SELECT * FROM intents WHERE quote_id=?", (qid,)).fetchone()
        if old:
            if old["user_id"] != uid or old["fingerprint"] != fp:
                raise Problem("This quote was already used with different details.", 409)
            return intent_result(c, old)
        if stale(q):
            raise Problem(EXPIRED, 409, "expired")
        cutoff = (utcnow() - timedelta(seconds=120)).isoformat(timespec="seconds")
        other = c.execute(
            """SELECT * FROM intents WHERE user_id=? AND (state IN ('creating','uncertain') OR
            (fingerprint=? AND (state='pending' OR (state='created' AND created_at>=?)))) ORDER BY created_at DESC LIMIT 1""",
            (uid, fp, cutoff),
        ).fetchone()
        if other:
            if other["state"] == "uncertain":
                raise Problem(UNKNOWN, 409, "uncertain")
            raise Problem("A similar order exists or is being created. Open “Account”.", 409, "duplicate")
        check_tier(c,uid,q)
        limit,used=usage(c,uid)
        if limit and used>=limit:
            raise Problem("Daily order limit reached. Resets at 00:00 UTC.",429,"daily_limit")
        setting = c.execute(
            "SELECT value_json FROM system_settings WHERE setting_key='aml_manual_review_enabled'"
        ).fetchone()
        if not setting or setting[0] not in ("true", "false"):
            raise Problem("Could not verify AML settings.", 503)
        manual = setting[0] == "true"
        case = None
        if manual:
            if c.execute("SELECT 1 FROM aml_cases WHERE request_key=?", (qid,)).fetchone():
                raise Problem("This quote is already under review.", 409)
            payload = dict(
                give=q["give"],
                get=q["get"],
                flow=q["flow"],
                calc_mode=q["calc_mode"],
                amount_give=q["fromAmount"],
                amount_get=q["toAmount"],
                wallet=wallet,
                quote_id=qid,
            )
            case = c.execute(
                """INSERT INTO aml_cases(request_key,user_id,chat_id,payload_json,created_at,updated_at)
                VALUES(?,?,?,?,?,?)""",
                (qid, uid, int(uid), json.dumps(payload), now_str(), now_str()),
            ).lastrowid
        c.execute(
            """INSERT INTO intents(quote_id,user_id,fingerprint,state,wallet,memo,created_at,case_id,bonus_multiplier)
                     VALUES(?,?,?,?,?,?,?,?,?)""",
            (
                qid,
                uid,
                fp,
                "pending" if manual else "creating",
                wallet,
                memo,
                now_str(),
                case,
                vip(account(c, uid))["bonus_multiplier"],
            ),
        )
        if manual:
            queue(c, uid, qid + ":pending", "pending", data={"case": case})
            return intent_result(c, c.execute("SELECT * FROM intents WHERE quote_id=?", (qid,)).fetchone())
    return perform_reserved(uid, qid)


def finish_intent(c, qid, state, oid=None):
    r = c.execute("SELECT * FROM intents WHERE quote_id=?", (qid,)).fetchone()
    if not r:
        raise Problem("Order record not found.", 409)
    c.execute("UPDATE intents SET state=?,order_id=? WHERE quote_id=?", (state, oid, qid))
    if r["case_id"]:
        c.execute(
            "UPDATE aml_cases SET status=?,order_id=?,updated_at=? WHERE case_id=?",
            ("approved" if state == "created" else state, oid or "", now_str(), r["case_id"]),
        )
    queue(c, r["user_id"], qid + ":" + state, state, oid or "", {"case": r["case_id"]})


def verify_created(q, row, data):
    if not re.fullmatch("[a-zA-Z0-9_-]{1,48}", str(data.get("id") or "")):
        raise Problem(UNKNOWN)
    check_pair(data, pair_params(q["give"], q["get"], q["flow"]), True)
    if data.get("type", q["calc_mode"]) != q["calc_mode"]:
        raise Problem(UNKNOWN)
    address = data.get("payinAddress")
    if not validate_wallet_format(q["give"], address)[0] or data.get("payoutAddress") != row["wallet"]:
        raise Problem(UNKNOWN)
    if extra(data, "payoutExtraId") != row["memo"]:
        raise Problem(UNKNOWN)
    tag = extra(data, "payinExtraId")
    if len(tag) > 128 or (tag and (not tag.isprintable() or tag.strip() != tag)):
        raise Problem(UNKNOWN)
    if q["give"] in MEMO_REQUIRED_ASSETS and (not tag or not validate_memo_tag(q["give"], tag)[0]):
        raise Problem(UNKNOWN)
    if money(data.get("fromAmount", data.get("expectedAmountFrom"))) != money(q["fromAmount"]):
        raise Problem(UNKNOWN)
    out = money(data.get("toAmount", data.get("expectedAmountTo")))
    if (q["flow"] == "fixed-rate" or q["calc_mode"] == "reverse") and out != money(q["toAmount"]):
        raise Problem(UNKNOWN)
    deadline = provider_date(data["validUntil"]).isoformat() if data.get("validUntil") else ""
    if q["flow"] == "fixed-rate" and not deadline:
        raise Problem(UNKNOWN)
    snapshot = {}
    for key in ("payinHash", "payoutHash", "refundHash"):
        if data.get(key):
            snapshot[key] = checked_hash(data[key])
    if data.get("updatedAt"):
        snapshot["updatedAt"] = provider_date(data["updatedAt"]).isoformat()
    for key, aliases in (("amountFrom", ("actualAmountFrom", "amountSend")),
                         ("amountTo", ("actualAmountTo", "amountReceive"))):
        value = provider_amount(data, key, *aliases)
        if value:
            snapshot[key] = value
    if CHAIN_URL and normalize_status(data.get("status") or "waiting") == "finished":
        # Save the exchange ID immediately. Only the polling path can finalize it.
        data = dict(data, status="chain_check")
    return dict(
        id=str(data["id"]),
        payin=address,
        payin_extra_id=tag,
        deposit_until=deadline,
        amount_get=fmt_amount(out),
        status=normalize_status(data.get("status") or "waiting"),
        # Keep the initial transaction data available during journal recovery too.
        snapshot=snapshot,
    )


def extra(data, key):
    return "" if data.get(key) is None else str(data[key])


def store_created(uid, qid, item):
    with tx() as c:
        q = fetch_quote(c, uid, qid)
        row = c.execute("SELECT * FROM intents WHERE quote_id=? AND user_id=?", (qid, uid)).fetchone()
        if not row:
            raise Problem("Order record not found.", 409)
        if row["state"] == "created" and row["order_id"] == item["id"]:
            return intent_result(c, row)
        if row["state"] not in ("creating", "uncertain"):
            raise Problem(UNKNOWN)
        oid = item["id"]
        c.execute(
            """INSERT INTO orders(order_id,user_id,chat_id,flow,calc_mode,give_asset,get_asset,amount_give,amount_get,
            wallet,memo_tag,payin,status,created_at,last_updated_at,payin_extra_id,rate_expires_at,deposit_until,
            min_deposit,network_fee,bonus_multiplier,quote_id,verified_deposit,service_fee_asset,service_fee)
            VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
            (
                oid,
                uid,
                int(uid),
                q["flow"],
                q["calc_mode"],
                q["give"],
                q["get"],
                q["fromAmount"],
                item["amount_get"],
                row["wallet"],
                row["memo"],
                item["payin"],
                "waiting",
                now_str(),
                now_str(),
                item["payin_extra_id"],
                q["rate_expires_at"],
                item["deposit_until"],
                q["minAmount"],
                q.get("networkFee") or "",
                row["bonus_multiplier"],
                qid,
                "1",
                q["give"],str(q.get("feeAmount",0)),
            ),
        )
        c.execute(
            """INSERT OR IGNORE INTO saved_wallets(user_id,asset_label,address,updated_at) VALUES(?,?,?,?)""",
            (uid, q["get"], row["wallet"], now_str()),
        )
        finish_intent(c, qid, "created", oid)
        record_event(c, "order_created", uid, q["give"], q["get"], q["fromAmount"], oid)
        if item["status"] != "waiting" or item.get("snapshot"):
            apply_status(c, uid, oid, {**item.get("snapshot", {}), "id": oid, "status": item["status"]})
        return intent_result(c, c.execute("SELECT * FROM intents WHERE quote_id=?", (qid,)).fetchone())


def record_creation_failure(uid, qid, state, data=None):
    # A late error must not undo a concurrent decision or hide the original exception.
    try:
        with tx() as c:
            row = c.execute("SELECT state FROM intents WHERE quote_id=? AND user_id=?", (qid, uid)).fetchone()
            if not row or row["state"] != "creating":
                return
            finish_intent(c, qid, state)
            if state == "uncertain":
                record_event(c, "changenow_error", uid, "", "", details="creation_uncertain")
            candidate = str(data.get("id", "")) if isinstance(data, dict) else ""
            if state == "uncertain" and re.fullmatch(r"[A-Za-z0-9_-]{1,48}", candidate):
                db._insert_admin_audit_locked(
                    "system", "Tynex", "provider.reconcile", "quote", qid, after={"candidate": candidate}
                )
    except Exception as exc:
        logging.error("intent_update_failed %s %s", qid, type(exc).__name__)


def reserved_row(c, uid, qid):
    row = c.execute("SELECT * FROM intents WHERE user_id=? AND quote_id=?", (uid, qid)).fetchone()
    if not row or row["state"] != "creating":
        raise Problem("Order not found or already processed.", 409)
    return row


def perform_reserved(uid, qid):
    # Only the transaction that won INSERT or pending -> creating enters this function.
    try:
        with db._lock:
            row = reserved_row(db._conn, uid, qid)
            q = fetch_quote(db._conn, uid, qid)
        if stale(q):
            raise Problem(EXPIRED, 409, "expired")
        if CHAIN_URL and any(a not in CHAIN_RULES for a in (q["give"], q["get"])):
            raise Problem("Verification is not configured for this network.", 422)
        limits = tier_limits(cn_range_limits(q["give"], q["get"], q["flow"],q.get("partnerVIP",False)),q.get("partnerVIP",False))
        check_limits(money(q["fromAmount"]), limits, q["give"])
        with tx() as c:
            require_exchange(uid, c)
            if reserved_row(c, uid, qid) != row or fetch_quote(c, uid, qid) != q:
                raise Problem("Order changed during review.", 409)
            if stale(q):
                raise Problem(EXPIRED, 409, "expired")
            check_module("pause_fixed" if q["flow"]=="fixed-rate" else "pause_exchange")
            check_tier(c,uid,q)
            current_limits=local_limits(q["give"],q["get"],limits["minAmount"],limits["maxAmount"],c)
            check_limits(money(q["fromAmount"]),current_limits,q["give"])
            q["minAmount"] = fmt_amount(current_limits["minAmount"])
            c.execute("UPDATE quotes SET payload=? WHERE quote_id=?", (json.dumps(q, default=fmt_amount), qid))
    except Exception as exc:
        expired = isinstance(exc, Problem) and exc.code == "expired"
        record_creation_failure(uid, qid, "expired" if expired else "declined")
        raise
    data = None
    try:
        data = cn_create_exchange(
            q["give"],
            q["get"],
            q["fromAmount"],
            q["toAmount"],
            row["wallet"],
            q["flow"],
            q["rateId"],
            q["calc_mode"],
            row["memo"], active=q["partnerVIP"],
        )
        item = verify_created(q, row, data)
        path = _write_pending_order_journal({"user_id": uid, "quote_id": qid, "order": item})
        result = store_created(uid, qid, item)
    except Exception as err:
        if isinstance(err, Problem) and err.code == "declined":
            record_creation_failure(uid, qid, "declined")
            raise
        record_creation_failure(uid, qid, "uncertain", data)
        raise Problem(UNKNOWN, 503, "uncertain") from err
    try:
        os.remove(path)
    except OSError:
        pass
    return result


def recover_orders():
    if os.path.isdir(PENDING_ORDER_JOURNAL_DIR):
        for name in sorted(os.listdir(PENDING_ORDER_JOURNAL_DIR)):
            if name.endswith(".json"):
                path = os.path.join(PENDING_ORDER_JOURNAL_DIR, name)
                try:
                    with open(path, encoding="utf-8") as f:
                        record = json.load(f, parse_float=Decimal)
                    if record.get("quote_id"):
                        store_created(record["user_id"], record["quote_id"], record["order"])
                    else:
                        db.add_order(record["user_id"], record["order"], notify_created=False)
                    os.remove(path)
                except Exception:
                    raise RuntimeError("Check the recovery log. File saved.") from None
    with tx() as c:
        for r in c.execute("SELECT quote_id FROM intents WHERE state='creating'").fetchall():
            finish_intent(c, r[0], "uncertain")


def expire_pending():
    with tx() as c:
        for r in c.execute(
            """SELECT quote_id FROM intents JOIN quotes USING(quote_id)
             WHERE state='pending' AND rate_expires_at<=?""",
            (now_str(),),
        ).fetchall():
            finish_intent(c, r[0], "expired")
        for r in c.execute(
            "SELECT quote_id FROM intents WHERE state='creating' AND created_at<?",
            ((utcnow() - timedelta(minutes=5)).isoformat(),),
        ).fetchall():
            finish_intent(c, r["quote_id"], "uncertain")
        c.execute("DELETE FROM proofs WHERE expires<=?", (int(time.time()),))
        c.execute("DELETE FROM used_tokens WHERE expires<=?", (int(time.time()),))
        c.execute(
            "DELETE FROM quotes WHERE rate_expires_at<? AND NOT EXISTS(SELECT 1 FROM intents i WHERE i.quote_id=quotes.quote_id)",
            ((utcnow() - timedelta(hours=1)).isoformat(),),
        )


def is_manual_aml_review_enabled():
    return bool(db.get_system_setting("aml_manual_review_enabled", False))


def list_aml_cases(limit=50):
    safe_limit = max(1, min(int(limit or 50), 100))
    with db._lock, db._conn:
        rows = db._conn.execute(
            "SELECT * FROM aml_cases ORDER BY CASE status WHEN 'pending' THEN 0 WHEN 'reviewing' THEN 1 ELSE 2 END, case_id DESC LIMIT ?",
            (safe_limit,),
        ).fetchall()
    out = []
    for row in rows:
        item = dict(row)
        try:
            payload = json.loads(item.pop("payload_json"))
        except (TypeError, ValueError):
            payload = {}
        item["payload"] = payload
        out.append(item)
    return out


def normalize_status(raw):
    s = str(raw).strip().lower()
    s = {
        "canceled": "cancelled",
        "error": "failed",
        "pending": "waiting",
        "on_hold": "hold",
        "processing": "exchanging",
    }.get(s, s)
    if s not in STATUS_DESCRIPTIONS:
        raise Problem("Unknown exchange status.", 502)
    return s


def provider_amount(data, *names):
    for k in names:
        if data.get(k) not in (None, ""):
            amt = money(data[k], True)
            if amt > 0:
                return fmt_amount(amt)
    return ""


def checked_hash(value):
    val = str(value or "")
    if val and not re.fullmatch(r"[a-zA-Z0-9_+:/=-]{1,256}", val):
        raise Problem(UNAVAILABLE, 502)
    return val


def apply_status(c, uid, oid, data):
    r = c.execute("SELECT * FROM orders WHERE user_id=? AND order_id=?", (str(uid), oid)).fetchone()
    if not r:
        raise Problem("Order not found.", 404)
    if str(data.get("id", "")) != oid:
        raise Problem("Could not verify exchange ID.", 502)
    check_pair(data, pair_params(r["give_asset"], r["get_asset"], r["flow"]))
    for key, col in (
        ("payinAddress", "payin"),
        ("payoutAddress", "wallet"),
        ("payoutExtraId", "memo_tag"),
        ("payinExtraId", "payin_extra_id"),
    ):
        if key in data and (r[col] or (key == "payoutExtraId" and r["verified_deposit"] == "1")) and extra(data, key) != r[col]:
            raise Problem("Could not verify the transfer details.", 502)
    if r["verified_deposit"] == "1":
        if data.get("payinExtraId") is not None and extra(data, "payinExtraId") != r["payin_extra_id"]:
            raise Problem("The deposit tag changed.", 502)
        if data.get("expectedAmountFrom") is not None and money(data["expectedAmountFrom"]) != money(
            r["amount_give"]
        ):
            raise Problem("The deposit amount changed.", 502)
    old = r["status"]
    new = normalize_status(data.get("status"))
    ts = provider_date(data["updatedAt"]) if data.get("updatedAt") else None
    if ts and r["provider_at"] and ts < provider_date(r["provider_at"]):
        raise Problem("The exchange provider’s response is out of date.", 502)
    rank = {"new": 0, "waiting": 1, "confirming": 2, "exchanging": 3, "sending": 4, "finished": 5}
    if old == "chain_check" and new in ("new","waiting","confirming","exchanging","sending"):
        return
    if old in ("finished","refunded") and old == new:
        for field,column in (("payinHash","payin_hash"),("payoutHash","payout_hash"),("refundHash","refund_hash")):
            if r[column] and data.get(field) and data[field] != r[column]:
                raise Problem("The completed transaction hash changed.", 502)
    if old != new and (
        old in ("finished", "refunded")
        or old == "refunding"
        and new not in ("refunded", "failed", "hold", "verifying")
        or old in FINAL_STATUSES
        and new in ("new", "waiting")
        or old in rank
        and new in rank
        and rank[new] < rank[old]
    ):
        raise Problem("The exchange provider returned an inconsistent status.", 502)
    # A provider update may shorten a deposit window, never silently reopen it.
    deadline = r["deposit_until"]
    if data.get("validUntil") and new in ("new", "waiting"):
        updated = provider_date(data["validUntil"])
        if not deadline or updated < provider_date(deadline):
            deadline = updated.isoformat()
    if old == new and new in ("finished", "refunded"):
        for column, names in (
            ("actual_in", ("amountFrom", "actualAmountFrom", "amountSend")),
            ("actual_out", ("amountTo", "actualAmountTo", "amountReceive")),
        ):
            value = provider_amount(data, *names)
            if value and r[column] and money(value) != money(r[column]):
                raise Problem("The completed transfer amount changed.", 502)
    incoming = provider_amount(data, "amountFrom", "actualAmountFrom", "amountSend") or r["actual_in"]
    outgoing = provider_amount(data, "amountTo", "actualAmountTo", "amountReceive") or r["actual_out"]
    issue = r["issue"]
    if incoming:
        actual = money(incoming)
        issue = (
            "below_min"
            if r["min_deposit"] and actual < money(r["min_deposit"], True)
            else "underpaid"
            if actual < money(r["amount_give"])
            else "overpaid"
            if actual > money(r["amount_give"])
            else ""
        )
    if r["flow"] == "fixed-rate" and outgoing and new == "finished" and money(outgoing) != money(r["amount_get"]):
        issue = "payout_mismatch"

    deposit = checked_hash(data.get("payinHash") or r["payin_hash"])
    payout = checked_hash(data.get("payoutHash") or r["payout_hash"])
    refund = checked_hash(data.get("refundHash") or r["refund_hash"])
    changed = old != new or (deposit, payout, refund, issue, incoming, outgoing) != (
        r["payin_hash"],
        r["payout_hash"],
        r["refund_hash"],
        r["issue"],
        r["actual_in"],
        r["actual_out"],
    )
    stamp = now_str()
    c.execute(
        """UPDATE orders SET status=?,payin_hash=?,payout_hash=?,refund_hash=?,actual_in=?,actual_out=?,issue=?,
        deposit_until=?,provider_at=?,last_checked_at=?,poll_failures=0,last_poll_error='',last_updated_at=?,finished_at=COALESCE(finished_at,?)
        WHERE order_id=? AND user_id=?""",
        (
            new,
            deposit,
            payout,
            refund,
            incoming,
            outgoing,
            issue,
            deadline,
            ts.isoformat() if ts else r["provider_at"],
            stamp,
            stamp if changed else r["last_updated_at"],
            stamp if new == "finished" else None,
            oid,
            str(uid),
        ),
    )
    if changed:
        c.execute("UPDATE work_items SET stage='open' WHERE oid=? AND stage='closed'",(oid,))
    if old != new:
        record_event(c, "order_status_check", uid, r["give_asset"], r["get_asset"], details=old + " → " + new)
        if new == "finished":
            record_event(c, "order_finished", uid, r["give_asset"], r["get_asset"], r["service_fee"], oid)
        db._insert_admin_audit_locked(
            "changenow", "ChangeNOW", "order.status_changed", "order", oid, {"status": old}, {"status": new}
        )
        queue(c, uid, oid + ":status:" + new, "status", oid, {"status": new})
    if old == new and deadline != r["deposit_until"]:
        queue(c, uid, oid + ":deadline:" + deadline, "status", oid, {"status": new})
    if old == new and refund and not r["refund_hash"]:
        queue(c, uid, oid + ":refund_hash", "status", oid, {"status": new})
    if old == new and issue and r["issue"] != issue:
        queue(c, uid, oid + ":issue:" + issue, "issue", oid, {"issue": issue})
    if new == "finished" and r["quote_id"] and not issue and incoming and outgoing and payout:
        c.execute(
            "INSERT OR IGNORE INTO bonus_ledger VALUES(?,?,?,?)",
            (oid, str(uid), r["bonus_multiplier"] or "1", stamp),
        )


_poll_locks = [threading.Lock() for _ in range(64)]


def sync_order(uid, oid):
    with _poll_locks[hash(oid) % len(_poll_locks)]:
        item = db.get_order(uid, oid)
        if not item:
            raise Problem("Order not found.", 404)
        last = parse_created_at(item["last_checked_at"])
        if last and (utcnow() - last).total_seconds() < 10:
            return item
        try:
            record=one("SELECT q.payload FROM orders o JOIN quotes q ON q.quote_id=o.quote_id WHERE o.order_id=?",(oid,))
            quote = json.loads(record[0]) if record else {}
            data = cn_get("/exchange/by-id", {"id": oid}, quote.get("usesVipKey", quote.get("partnerVIP", False)))
            if str(data.get("id")) != oid:
                raise Problem("Could not verify exchange ID.", 502)
            try:
                verify_transfers(item, data)
            except Problem:
                if item["status"] not in FINAL_STATUSES and item["status"] != "chain_check":
                    with tx() as c:
                        apply_status(c, uid, oid, dict(data, status="chain_check"))
                raise
            with tx() as c:
                apply_status(c, uid, oid, data)
        except Exception as exc:
            reason = exc.__cause__ if isinstance(exc, Problem) and exc.__cause__ else exc
            db.mark_order_poll_error(oid, reason)
            provider_failure(uid, item["give"], item["get"], reason)
        return db.get_order(uid, oid)


ISSUES = {
    "below_min": "Received less than the minimum",
    "underpaid": "Received less than expected",
    "overpaid": "Received more than expected",
    "payout_mismatch": "Payout amount requires verification",
}


def public_order(item, can_pay):
    s = item["status"]
    result = {
        k: item.get(k)
        for k in (
            "id",
            "give",
            "get",
            "amount_give",
            "amount_get",
            "flow",
            "calc_mode",
            "status",
            "created_at",
            "last_updated_at",
            "last_checked_at",
            "actual_in",
            "actual_out",
            "deposit_until",
            "min_deposit",
            "network_fee",
            "rate_expires_at",
            "issue",
        )
    }
    deadline = parse_created_at(item.get("deposit_until"))
    late = bool((deadline and utcnow() >= deadline) or
                (not deadline and (item.get("deposit_until") or item["flow"] == "fixed-rate")))
    last = parse_created_at(item["last_checked_at"]) or parse_created_at(item["created_at"])
    outdated = not last or (utcnow() - last) > timedelta(seconds=100) or bool(item["poll_failures"])
    ok = bool(
        can_pay
        and item["verified_deposit"] == "1"
        and not late
        and not outdated
        and s in ("waiting", "new")
        and not any(item.get(k) for k in ("payin_hash", "payout_hash", "refund_hash", "actual_in", "actual_out"))
        and not item["issue"]
        and not is_stale_waiting_order(item)
    )
    result.update(
        exchange_id=item["id"],
        service_fee=fmt_amount(item.get("service_fee", 0)),
        wallet=item.get("wallet", "") if can_pay else "",
        memo_tag=item.get("memo_tag", "") if can_pay else "",
        can_pay=ok,
        stale=outdated,
        deposit_expired=late,
        label=describe_status(s),
        issue_label=ISSUES.get(item["issue"], ""),
        payin=item["payin"] if ok else "",
        payin_extra_id=item["payin_extra_id"] if ok else "",
        payin_hash=item["payin_hash"],
        payout_hash=item["payout_hash"],
        refund_hash=item["refund_hash"],
    )
    for field in ("amount_give", "amount_get"):
        result[field] = fmt_amount(result[field])
    return result


def can_exchange(uid):
    try:
        require_exchange(uid)
        return True
    except Problem:
        return False


def user_orders(uid, allowed):
    with db._lock:
        limit=terms(db._conn,uid)["history"]
    return [public_order(item, allowed) for item in reversed(db.get_user_orders(uid, limit=limit))]


def user_cases(uid):
    return [
        dict(r)
        for r in many(
            """SELECT case_id,status,order_id,updated_at FROM aml_cases WHERE user_id=?
        ORDER BY case_id DESC LIMIT 20""",
            (uid,),
        )
    ]


def account_orders(uid, allowed):
    return dict(
        orders=user_orders(uid, allowed),
        cases=user_cases(uid),
        intents=[
            dict(r)
            for r in many(
                "SELECT quote_id,state,created_at FROM intents WHERE user_id=? AND state IN ('uncertain','creating')",
                (uid,),
            )
        ],
    )


api_app = Flask(__name__, static_folder=None)
api_app.config.update(MAX_CONTENT_LENGTH=16384)
_rates = OrderedDict()
_rate_lock = threading.Lock()


def throttle(key, limit):
    with _rate_lock:
        bucket = int(time.monotonic() // 60)
        k = (key, bucket)
        _rates[k] = _rates.get(k, 0) + 1
        if _rates[k] > limit:
            raise Problem("Too many requests. Try again in a minute.", 429)
        if len(_rates) > 25000:
            _rates.popitem(last=False)


def body():
    b = request.get_json(silent=True)
    if not isinstance(b, dict):
        raise Problem("A JSON object is required.")
    return b


@api_app.errorhandler(Problem)
def api_problem(e):
    if e.status >= 500:
        logging.error("request_failed endpoint=%s status=%d",request.endpoint, e.status)
    if e.status in (403,429,500,502,503) or e.code=="firebase_invalid":
        monitor({403:"access_denied",429:"api_limit"}.get(e.status,"integration_error"),
                getattr(request,"tg_user",{}).get("id",""),request.endpoint or "")
    message = str(e)
    if looks_private(message) or any(v and len(v)>=12 and v in message for v in (TOKEN,CHANGENOW_API_KEY,VIP_KEY,STRIPE,HOOK)):
        message = "Service error. Check your account before retrying."
    return jsonify(ok=False, valid=False, error=message, code=e.code), e.status


def error_page(status):
    title,detail = ("Page not found","Check the link or return to Tynex.") if status==404 else (
        "Tynex is temporarily unavailable","Check your orders before submitting again.")
    lang=request.accept_languages.best_match(["en","ru","de","es","fr"],default="en")
    translations={
        "ru":("Страница не найдена","Проверьте ссылку или вернитесь в Tynex.","Сервис временно недоступен","Перед повторной отправкой проверьте свои заявки."),
        "de":("Seite nicht gefunden","Prüfe den Link oder kehre zu Tynex zurück.","Dienst vorübergehend nicht verfügbar","Prüfe zuerst deine Aufträge."),
        "es":("Página no encontrada","Revisa el enlace o vuelve a Tynex.","Servicio no disponible","Revisa tus órdenes antes de volver a intentarlo."),
        "fr":("Page introuvable","Vérifiez le lien ou revenez sur Tynex.","Service indisponible","Vérifiez vos ordres avant de réessayer.")}
    if lang in translations:
        title,detail=translations[lang][:2] if status==404 else translations[lang][2:]
    return f"""<!doctype html><html lang="{lang}"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
    <title>Tynex · {status}</title><style>body{{margin:0;display:grid;place-items:center;min-height:100vh;background:radial-gradient(ellipse at 10% 12%,#7d370c,transparent 55%),radial-gradient(ellipse at 90% 80%,#134f70,transparent 55%),#0b0d12;color:white;font:16px/1.5 system-ui}}
    main{{max-width:22em;margin:16px;padding:26px;border-radius:28px;background:#1a2134ba;backdrop-filter:blur(24px);border:1px solid #ffffff40;box-shadow:0 20px 60px #0006}}b{{color:#ff9940}}h1{{line-height:1.15}}a{{display:block;background:#ff8b22;color:#170b00;padding:12px;border-radius:16px;text-decoration:none;text-align:center;font-weight:bold}}</style>
    <main><b>TYNEX · {status}</b><h1>{title}</h1><p>{detail}</p><a href="/">Tynex ↗</a></main></html>""", status


@api_app.errorhandler(Exception)
def api_error(e):
    page = request.method=="GET" and not request.path.startswith("/api/")
    if isinstance(e, HTTPException):
        if page and e.code in (404,500,503):
            return error_page(e.code)
        return jsonify(ok=False, error="Request rejected."), e.code
    logging.error("api_error %s %s", request.endpoint, type(e).__name__)
    monitor("api_error",details=str(request.endpoint)+" "+type(e).__name__)
    if page:
        return error_page(500)
    return jsonify(ok=False, error="Service error. Check your account before retrying."), 500


@api_app.before_request
def guard_api():
    if not request.path.startswith("/api/"):
        return
    # Same-origin GET and some WebViews omit Origin. Telegram auth remains mandatory.
    if request.headers.get("Origin") not in (None, ORIGIN):
        raise Problem("Invalid origin.", 403)
    if request.method == "OPTIONS":
        return "", 204
    name = request.endpoint
    if name is None:
        raise Problem("Page not found.",404,"not_found")
    if request.method=="POST" and request.content_length and request.content_length>65536:
        raise Problem("Request too large.",413)
    throttle(("ip", request.remote_addr, name), 600)
    if name in {"api_auth_config", "health"}:
        return
    if name == "google_proof":
        throttle(("proof", request.remote_addr), 20)
        return
    request.tg_user = u = _extract_verified_tg_user(request)
    uid = u["id"]
    # Key revocation by the verified Telegram signature, independent of URL encoding.
    signature = dict(parse_qsl(request.headers["X-Telegram-Init-Data"].strip()))["hash"]
    request.login_key = digest(signature.strip().lower())
    with db._lock:
        check_login(db._conn, uid, allow_link=name == "api_auth_link")
    admin = _is_tynex_admin(u)
    if (
        request.path.startswith("/api/admin/")
        or (request.url_rule and request.url_rule.rule.startswith("/api/admin/"))
    ) and not admin:
        raise Problem("Insufficient permissions.", 403)
    if request.url_rule and request.url_rule.rule.startswith("/api/admin/"):
        staff_guard(uid,name)
    if db_is_blocked(uid) and uid not in ADMIN_IDS:
        raise Problem("Access restricted.", 403, "blocked")
    throttle(
        (uid, name),
        {
            "api_auth_link": 8,
            "api_support": 5,
            "api_quote": 36,
            "create_order": 10,
            "api_me": 25,
            "vip_action": 20, "vip_invoice": 8,
        }.get(name, 45),
    )
    if name in {"send_order_draft", "api_quote", "api_min_amount", "api_validate", "api_wallets", "api_favorites", "create_order"}:
        require_exchange(uid)
    if request.method == "POST":
        data = body()
        if not request.path.startswith("/api/admin/"):
            throttle(("writes",uid),100)
            if any(looks_private(data.get(key)) for key in ("label","wallet","address","memo_tag","memo","message")):
                raise Problem("Remove private keys and recovery phrases.",400,"private_input")
    if name in ("api_me", "api_auth_link", "api_analytics_event","api_quote","create_order","api_support","console_read"):
        touch(uid,u["username"])
    if name in ("api_favorites","api_wallets"):
        check_module("pause_wallets" if name=="api_wallets" else "pause_favorites")


@api_app.after_request
def secure_response(resp):
    resp.headers.update(
        {
            "Cache-Control": "no-store",
            "X-Content-Type-Options": "nosniff",
            "Referrer-Policy": "strict-origin",
            "Access-Control-Allow-Origin": ORIGIN,
            "Access-Control-Allow-Headers": "Content-Type, X-Telegram-Init-Data, X-Admin-Session, X-Owner-Session, Authorization, X-Tynex-Device",
            "Access-Control-Allow-Methods": "GET,POST,OPTIONS",
            "Vary": "Origin",
        }
    )
    return resp


@api_app.get("/")
@api_app.get("/index.html")
def mini_app():
    return send_from_directory(BASE_DIR, "index.html")


@api_app.get("/api/health")
def health():
    return jsonify(ok=True)


def google_mac(value):
    return hmac.new(TOKEN.encode(), ("tynex-google-v1:"+value).encode(), hashlib.sha256).hexdigest()


def google_ticket(ticket, session=None):
    if not isinstance(ticket, str) or not re.fullmatch(
        r"[1-9][0-9]{0,15}\.[0-9]{10}\.[0-9a-f]{32}\.[0-9a-f]{64}\.[0-9a-f]{64}", ticket
    ):
        raise Problem("Restart sign-in from Telegram.", 400)
    uid, expires, nonce, binding, signature = ticket.split(".")
    if (not hmac.compare_digest(signature, google_mac(ticket.rsplit(".",1)[0]))
            or int(expires) <= time.time()
            or (session is not None and (uid != request.tg_user["id"] or
                not hmac.compare_digest(binding, google_mac(nonce+":"+session))))):
        raise Problem("Link expired. Restart sign-in in Telegram.", 409)
    return int(expires)


@api_app.post("/api/auth/proof")
def google_proof():
    # External browser does not receive Telegram initData or any account permissions.
    fid, p, exp, authenticated, key = verified_proof()
    if p != "google.com":
        raise Problem("Verify your Google account.", 403)
    ticket = body().get("browser_ticket")
    if ticket is not None:
        until = min(exp, google_ticket(ticket))
        with tx() as c:
            owner = account(c, ticket.split(".", 1)[0])
            if authenticated <= logout_limit(c, ticket.split(".", 1)[0]):
                raise Problem("Signed out. Sign in again with Google or your phone.",401,"signed_out")
            if owner and owner["deleted_at"] and authenticated <= parse_created_at(owner["deleted_at"]).timestamp():
                raise Problem("Link expired. Restart sign-in in Telegram.", 409)
            consume_token(c, key, exp)
            consume_token(c, digest("used:"+ticket), until)
            c.execute("DELETE FROM proofs WHERE expires<=?", (int(time.time()),))
            if not c.execute("INSERT OR IGNORE INTO proofs VALUES(?,?,?)",
                             (digest("browser:"+ticket), fid, until)).rowcount:
                raise Problem("Sign-in already started. Return to Telegram or wait for the link to expire.", 409)
        return jsonify(ok=True, ready=True)
    code = secrets.token_urlsafe(18)
    with tx() as c:
        consume_token(c, key, exp)
        c.execute(
            "INSERT OR REPLACE INTO proofs VALUES(?,?,?)", (digest(code), fid, min(exp, int(time.time()) + 180))
        )
    return jsonify(ok=True, code=code)


def logout_limit(c, uid):
    row = c.execute("SELECT cutoff FROM logout_limits WHERE uid=?", (uid,)).fetchone()
    return row[0] if row else 0


def record_login(c, uid, method):
    if method == "Telegram" and c.execute("SELECT 1 FROM login_log WHERE uid=? AND session=?", (uid,request.login_key)).fetchone():
        return
    ua = request.headers.get("User-Agent","")
    device = next((x for x in ("Android","iPhone","iPad","Windows","Macintosh","Linux") if x in ua), "")
    c.execute("INSERT OR REPLACE INTO login_log VALUES(?,?,?,?,?)",
              (uid, request.login_key, int(time.time()), method, device))
    c.execute("DELETE FROM login_log WHERE rowid IN (SELECT rowid FROM login_log WHERE uid=? ORDER BY stamp DESC,rowid DESC LIMIT -1 OFFSET 20)", (uid,))


def check_login(c, uid, allow_link=False):
    if not allow_link and account_deleted(c, uid):
        raise Problem("Account deactivated.", 403, "account_deleted")
    if not allow_link and logout_limit(c,uid) and not c.execute(
        "SELECT 1 FROM device_access WHERE uid=? AND token=? AND expiry>?",
        (uid,digest(request.headers.get("X-Tynex-Device","")),int(time.time()))).fetchone():
        raise Problem("Signed out. Sign in again with Google or your phone.",401,"signed_out")
    if not allow_link and c.execute(
        "SELECT 1 FROM signed_out_sessions WHERE session_id=? AND user_id=?",
        (request.login_key, uid)
    ).fetchone():
        raise Problem("Signed out. Sign in again with Google or your phone.", 401, "signed_out")


@api_app.post("/api/auth/logout")
@api_app.post("/api/auth/delete")
def end_account_session():
    uid = request.tg_user["id"]
    deleting = request.path == "/api/auth/delete"
    everywhere = not deleting and body().get("all") is True
    if everywhere and body().get("confirm") is not True:
        raise Problem("Confirm sign-out.",400)
    if deleting and body().get("confirm") is not True:
        raise Problem("Confirm account deletion.", 400)
    with tx() as c:
        check_login(c, uid)
        if not flags(c, uid)["is_registered"]:
            raise Problem(REGISTER, 403, "registration_required")
        if everywhere or deleting:
            c.execute("INSERT OR REPLACE INTO logout_limits VALUES(?,?)",(uid,int(time.time())))
            c.execute("DELETE FROM device_access WHERE uid=?", (uid,))
        else:
            c.execute("DELETE FROM device_access WHERE uid=? AND token=?", (uid,digest(request.headers.get("X-Tynex-Device",""))))
        if deleting:
            changed = c.execute("""UPDATE accounts SET deleted_at=?, revision=revision+1
                WHERE user_id=? AND deleted_at IS NULL""", (now_str(), uid))
            if not changed.rowcount:
                raise Problem("Account not found.", 404)
        else:
            now = int(time.time())
            c.execute("DELETE FROM signed_out_sessions WHERE expires<=?", (now,))
            c.execute("INSERT INTO signed_out_sessions VALUES(?,?,?)",
                      (request.login_key, uid, now + 4*3600 + 120))
    if deleting:
        pop_user_state(int(uid))
    if uid == TYNEX_OWNER_ID:
        with _entry_lock:
            if deleting or everywhere or _entry.get("raw") == request.headers["X-Telegram-Init-Data"]:
                _entry.clear()
    return jsonify(ok=True, deleted=deleting)


@api_app.post("/api/auth/link")
def api_auth_link():
    uid = request.tg_user["id"]
    data = body()
    if data.get("begin_google") is True:
        nonce = secrets.token_hex(16)
        expires = int(time.time()) + 300
        binding = google_mac(nonce+":"+request.login_key)
        payload = f"{uid}.{expires}.{nonce}.{binding}"
        return jsonify(ok=True, browser_ticket=payload+"."+google_mac(payload))
    ticket = data.get("browser_ticket")
    code = data.get("code")
    if ticket is not None:
        authenticated = google_ticket(ticket, request.login_key) - 300
    elif code is None:
        fid, p, exp, authenticated, key = verified_proof()
    elif not isinstance(code, str) or not re.fullmatch(r"[a-zA-Z0-9_-]{24}", code):
        raise Problem("Check the Google linking code.")
    with tx() as c:
        check_login(c, uid, allow_link=True)
        if ticket is not None:
            proof_key = digest("browser:"+ticket)
            row = c.execute("SELECT uid FROM proofs WHERE digest=? AND expires>?",
                            (proof_key, int(time.time()))).fetchone()
            if not row:
                if c.execute("SELECT 1 FROM used_tokens WHERE digest=?", (digest("used:"+ticket),)).fetchone():
                    raise Problem("Already signed in. Refresh your account.", 409)
                return jsonify(ok=True, pending=True)
            c.execute("DELETE FROM proofs WHERE digest=?", (proof_key,))
            fid, p = row[0], "google.com"
        elif code is not None:
            row = c.execute(
                "SELECT uid FROM proofs WHERE digest=? AND expires>?", (digest(code), int(time.time()))
            ).fetchone()
            if not row:
                raise Problem("Invalid or used code.", 409)
            c.execute("DELETE FROM proofs WHERE digest=?", (digest(code),))
            fid, p = row[0], "google.com"
        else:
            consume_token(c, key, exp)
        if account_deleted(c, uid):
            if db_blocked_in(c, uid):
                raise Problem("Access restricted.", 403, "blocked")
            deleted = parse_created_at(account(c, uid)["deleted_at"])
            if (data.get("restore") is not True or code is not None or not deleted
                    or authenticated <= deleted.timestamp()):
                raise Problem("Sign in again to restore your account.", 409)
            # Keep the original identity binding, including Telegram-only phone registrations.
            linked = c.execute("SELECT firebase_uid FROM firebase_links WHERE telegram_user_id=?", (uid,)).fetchone()
            if linked:
                matches = linked[0] == fid
            else:
                matches = p == "phone" and c.execute("""SELECT 1 FROM telegram_phone_checks t
                    JOIN directory d ON d.uid=t.user_id JOIN contact_index x ON x.phone=d.phone
                    WHERE t.user_id=? AND x.fid=? AND d.phone<>''""", (uid, fid)).fetchone()
            if not matches:
                raise Problem("Use your original Google account or phone number to restore access.", 409)
            c.execute("UPDATE accounts SET deleted_at=NULL, revision=revision+1 WHERE user_id=?", (uid,))
        limit = logout_limit(c,uid)
        device = ""
        if limit:
            if code is not None or authenticated <= limit:
                raise Problem("Signed out. Sign in again with Google or your phone.",401,"signed_out")
            device = secrets.token_urlsafe(32)
            c.execute("DELETE FROM device_access WHERE expiry<=? OR (uid=? AND token=?)",
                      (int(time.time()),uid,digest(request.headers.get("X-Tynex-Device",""))))
            c.execute("INSERT INTO device_access VALUES(?,?,?)",(uid,digest(device),int(time.time())+90*86400))
        f = db_link_firebase_account(c, fid, uid, p)
        record_login(c,uid,"Google" if p=="google.com" else "SMS")
        c.execute("DELETE FROM signed_out_sessions WHERE session_id=? AND user_id=?",
                  (request.login_key, uid))
        queue(c, uid, "linked:" + uid + ":" + p, "linked")
    return jsonify(ok=True, linked=True, device_token=device, **f)


def wallet_revision(c, uid, asset):
    rows = []
    for table in ("saved_wallets", "wallet_extras"):
        rows.append([tuple(r) for r in c.execute(
            f"SELECT id,asset_label,address,label_name,updated_at FROM {table} WHERE user_id=? AND (? IS NULL OR asset_label=?) ORDER BY id",
            (str(uid),asset,asset))])
    return hashlib.sha256(json.dumps(rows).encode()).hexdigest()[:16]


def paused_sections():
    cfg = rules()
    if cfg.get("maintenance"):
        return ["Swap", "Addresses", "Favorites"]
    return [label for key,label in (("pause_exchange","Swap"),("pause_wallets","Addresses"),
            ("pause_fixed","Fixed rate"),("pause_favorites","Favorites")) if cfg.get(key)]


@api_app.get("/api/me")
def api_me():
    uid = request.tg_user["id"]
    with db._lock, db._conn:
        check_login(db._conn,uid)
        f = flags(db._conn, uid)
        if f["is_registered"]:
            record_login(db._conn,uid,"Telegram")
        log = [list(r) for r in db._conn.execute("SELECT stamp,method,device FROM login_log WHERE uid=? ORDER BY stamp DESC,rowid DESC LIMIT 20",(uid,))]
        account_row = account(db._conn, uid)
        v = vip(account_row)
        v["vip_alerts"] = bool(account_row and account_row["vip_alerts"])
    pts = sum((Decimal(r[0]) for r in many("SELECT points FROM bonus_ledger WHERE user_id=?", (uid,))), Decimal(0))
    allowed = can_exchange(uid)
    with db._lock:
        wallets = db.get_all_wallets(uid) if allowed else {}
        if wallets:
            for entry in many("SELECT * FROM wallet_extras WHERE user_id=? ORDER BY id",(str(uid),)):
                if entry["asset_label"] in wallets:
                    wallets[entry["asset_label"]].setdefault("extra", []).append(dict(
                        address=entry["address"],label_name=entry["label_name"]))
            for asset, entry in wallets.items():
                entry["revision"] = wallet_revision(db._conn,uid,asset)
    return jsonify(
        ok=True,
        login_history=log,
        owner_session=request.tg_user.get("owner_session", ""),
        profile=dict(
            user_id=uid,
            is_admin=_is_tynex_admin(request.tg_user), admin_role=role_of(uid) if _is_tynex_admin(request.tg_user) else "", admin_otp=bool(_is_tynex_admin(request.tg_user) and otp_secret(uid)),
            name=request.tg_user.get("name", "User"), auth_provider="Telegram",
            can_exchange=allowed,
            external_account_linked=f["is_registered"],
            points=fmt_amount(pts),
            **f,
            **v,
        ),
        stats=db.get_user_order_stats(uid),
        wallets=wallets,
        maintenance=paused_sections(),
        favorites=db_get_favorites(uid) if allowed else [],
        assets={k:dict(v,presets=list(map(str,quick_presets_for_asset(k)))) for k,v in ASSETS.items()},
        registration_message=REGISTER,
        **account_orders(uid, allowed),
    )


def cancel_pending(uid, case_id):
    with tx() as c:
        r = c.execute(
            "SELECT quote_id,state FROM intents WHERE user_id=? AND case_id=?", (str(uid), case_id)
        ).fetchone()
        if not r:
            raise Problem("Review request not found.", 404)
        if r["state"] == "cancelled":
            return
        if r["state"] != "pending":
            raise Problem("Processing has started. Check the exchange status.", 409)
        finish_intent(c, r["quote_id"], "cancelled")
        db._insert_admin_audit_locked(str(uid), "Client", "aml.cancelled", "case", case_id)


@api_app.post("/api/cases/<int:case_id>/cancel")
def api_cancel_pending(case_id):
    cancel_pending(request.tg_user["id"], case_id)
    return jsonify(ok=True, status="cancelled")


@api_app.get("/api/orders")
def order_list():
    uid = request.tg_user["id"]
    allowed = can_exchange(uid)
    states = {}
    for qid in request.args.getlist("quote_id")[:2]:
        if not re.fullmatch(r"[a-zA-Z0-9_-]{20,48}", qid):
            continue
        row = one("""SELECT q.rate_expires_at,i.state FROM quotes q LEFT JOIN intents i
                     ON i.quote_id=q.quote_id AND i.user_id=q.user_id
                     WHERE q.user_id=? AND q.quote_id=?""", (uid,qid))
        states[qid] = (row["state"] or ("expired" if stale(row) else "live")) if row and allowed else "unavailable"
    return jsonify(ok=True, can_exchange=allowed, maintenance=paused_sections(), quote_states=states, **account_orders(uid, allowed))


@api_app.get("/api/orders/<oid>")
def get_order(oid):
    uid = request.tg_user["id"]
    return jsonify(ok=True, order=public_order(sync_order(uid, oid), can_exchange(uid)))


@api_app.post("/api/orders")
def create_order():
    b = body()
    if (
        set(b) - {"quote_id", "wallet", "memo_tag", "memo_confirmed", "network_confirmed",
                  "give", "get", "flow", "calc_mode", "amount", "fromAmount", "toAmount"}
        or b.get("network_confirmed") is not True
    ):
        raise Problem("Confirm the network. Send only the quote ID and transfer details.")
    uid = request.tg_user["id"]
    result = submit(uid, b.get("quote_id"), b.get("wallet"), b.get("memo_tag", ""), b.get("memo_confirmed"), b)
    if result["order_id"]:
        order = db.get_order(uid, result["order_id"])
        if not order:
            raise Problem(UNKNOWN, 409, "uncertain")
        result["order"] = public_order(order, can_exchange(uid))
    return jsonify(result), 200 if result["state"] == "created" else 202


@api_app.route("/api/quote", methods=["POST", "GET"])
def api_quote():
    b = body() if request.method == "POST" else request.args
    q = make_quote(
        request.tg_user["id"],
        b.get("give"),
        b.get("get"),
        b.get("amount"),
        b.get("flow", "standard"),
        b.get("calc_mode", b.get("mode", "direct")),
    )
    return jsonify(ok=True, check_selection=True, draft_supported=True, serviceFee=fmt_amount(q["feeAmount"]), **{k: fmt_amount(v) if isinstance(v, Decimal) else v for k, v in q.items()})


_range_cache = OrderedDict()
_range_lock = threading.Lock()


def display_limits(give, get, flow):
    # Only for UI hints. Order submission always rechecks live limits.
    pair_params(give, get, flow)
    with db._lock:
        active=check_tier(db._conn,request.tg_user["id"])["active"] if has_request_context() else False
    key = give, get, flow, active
    with _range_lock:
        entry = _range_cache.get(key)
        if entry and time.monotonic() - entry[0] < 12:
            return entry[1]
    result = tier_limits(cn_range_limits(give, get, flow,active),active)
    with _range_lock:
        _range_cache[key] = time.monotonic(), result
        if len(_range_cache) > 256:
            _range_cache.popitem(last=False)
    return result


@api_app.get("/api/min-amount")
def api_min_amount():
    check_module("pause_fixed" if request.args.get("flow")=="fixed-rate" else "pause_exchange")
    b = request.args
    give, get, flow = b.get("give"), b.get("get"), b.get("flow", "standard")
    limits = display_limits(give, get, flow)
    return jsonify(ok=True, give=give, get=get, flow=flow, **{k: fmt_amount(v) if v is not None else None for k, v in limits.items()})


@api_app.post("/api/validate")
def api_validate():
    b = body()
    asset = b.get("asset")
    if not asset:
        asset = next((name for name, a in ASSETS.items() if
                      (a["ticker"], a["network"]) == (b.get("ticker"), b.get("network"))), None)
    if not isinstance(asset, str) or asset not in ASSETS:
        raise Problem("Unknown asset or network.")
    meta = ASSETS[asset]
    if any(key in b and b[key] != meta[key] for key in ("ticker", "network")):
        raise Problem("Asset and selected network do not match.")
    if b.get("preview") is True:
        # A format check is never consent to a transfer.
        ok, reason = validate_wallet_format(asset, b.get("address"))
        tag = b.get("memo", "")
        if not isinstance(tag, str) or tag != tag.strip() or (tag and not tag.isprintable()):
            raise Problem("Check spaces and characters in the Memo / Tag.")
        tag_ok, tag_error = validate_memo_tag(asset, tag)
        networks = []
        if not ok:
            for name, info in ASSETS.items():
                if info["ticker"] == meta["ticker"] and validate_wallet_format(name, b.get("address"))[0]:
                    networks.append(name)
        return jsonify(ok=True, valid=ok and tag_ok, address_valid=ok, memo_valid=tag_ok,
                       error=re.sub("<[^>]+>", "", reason or tag_error) if not (ok and tag_ok) else "",
                       alternatives=networks, network=meta["network"], memo_supported=asset in MEMO_REQUIRED_ASSETS)
    memo = b.get("memo", "")
    validate_destination(asset, b.get("address"), memo, b.get("memo_confirmed"))
    warnings, limits = [], None
    if asset in MEMO_REQUIRED_ASSETS and not memo:
        warnings.append("Ask the recipient whether you need a Memo / Tag.")
    if b.get("give") and b.get("amount") is not None:
        try:
            amount = amount_input(b["amount"])
        except ValueError:
            raise Problem("Invalid amount.") from None
        limits = display_limits(b["give"], asset, b.get("flow", "standard"))
        try:
            check_limits(amount, limits, b["give"])
        except Problem as exc:
            warnings.append(str(exc))
    return jsonify(ok=True, valid=True, asset=asset, network=ASSETS[asset]["network"],
                   memo=memo, warnings=warnings, limits=limits)


@api_app.route("/api/auth/config", methods=["GET"])
def api_auth_config():
    enabled = bool(FIREBASE_PROJECT_ID and FIREBASE_API_KEY and FIREBASE_AUTH_DOMAIN and FIREBASE_APP_ID)
    firebase_config = None
    if enabled:
        firebase_config = {
            "apiKey": FIREBASE_API_KEY,
            "authDomain": FIREBASE_AUTH_DOMAIN,
            "projectId": FIREBASE_PROJECT_ID,
            "storageBucket": FIREBASE_STORAGE_BUCKET,
            "messagingSenderId": FIREBASE_MESSAGING_SENDER_ID,
            "appId": FIREBASE_APP_ID,
            "measurementId": FIREBASE_MEASUREMENT_ID,
        }
        # Firebase Web settings must never contain a server credential, even by misconfiguration.
        if any(looks_private(value) or value in {TOKEN,CHANGENOW_API_KEY,VIP_KEY,STRIPE,HOOK} for value in firebase_config.values() if value):
            logging.error("firebase_invalid_public_configuration")
            return jsonify(ok=True,enabled=False,firebase=None)
    return jsonify({"ok": True, "enabled": enabled, "firebase": firebase_config})


@api_app.route("/api/wallets", methods=["POST"])
def api_wallets():
    user = getattr(request, "tg_user", None) or {}
    uid = str(user.get("id") or "")
    body = request.get_json(silent=True) or {}
    asset = str(body.get("asset") or "").strip()
    action = str(body.get("action") or "save")
    if not uid or asset not in ASSETS:
        return jsonify({"ok": False, "error": "Invalid user or asset."}), 400
    if action not in ("save", "add", "delete", "delete_extra"):
        raise Problem("Unknown operation.")
    if action == "delete":
        db.delete_wallet(uid, asset, body.get("revision"))
        return jsonify({"ok": True, "deleted": True})
    address = str(body.get("address") or "").strip()
    if action == "delete_extra":
        with tx() as c:
            if body.get("revision") != wallet_revision(c,uid,asset):
                raise Problem("Addresses have changed. Refresh the list.",409)
            if not c.execute("DELETE FROM wallet_extras WHERE user_id=? AND asset_label=? AND address=?",
                             (uid,asset,address)).rowcount:
                raise Problem("Address already deleted.",409)
        return jsonify(ok=True,deleted=True)
    valid, err = validate_wallet_format(asset, address)
    if not valid:
        return jsonify({"ok": False, "error": re.sub(r"<[^>]+>", "", err)}), 400
    label = str(body.get("label") or "").strip()[:40]
    if action == "add":
        with tx() as c:
            first = c.execute("SELECT address FROM saved_wallets WHERE user_id=? AND asset_label=?", (uid,asset)).fetchone()
            if not first:
                c.execute("INSERT INTO saved_wallets(user_id,asset_label,address,label_name,updated_at) VALUES(?,?,?,?,?)",
                          (uid,asset,address,label,now_str()))
            elif first[0] != address and not c.execute(
                "SELECT 1 FROM wallet_extras WHERE user_id=? AND asset_label=? AND address=?",
                (uid,asset,address)
            ).fetchone():
                if c.execute("SELECT count(*) FROM wallet_extras WHERE user_id=? AND asset_label=?", (uid,asset)).fetchone()[0] >= 19:
                    raise Problem("You can save up to 20 addresses per asset.")
                c.execute("INSERT INTO wallet_extras(user_id,asset_label,address,label_name,updated_at) VALUES(?,?,?,?,?)",
                          (uid,asset,address,label,now_str()))
        return jsonify(ok=True)
    db.upsert_wallet(uid, asset, address, label_name=label)
    return jsonify({"ok": True, "wallet": db.get_wallet_entry(uid, asset)})


@api_app.route("/api/favorites", methods=["POST"])
def api_favorites():
    user = getattr(request, "tg_user", None) or {}
    uid = str(user.get("id") or "")
    body = request.get_json(silent=True) or {}
    try:
        added = db_toggle_favorite(uid, body.get("give"), body.get("get"))
        return jsonify({"ok": True, "added": added, "favorites": db_get_favorites(uid)})
    except Exception:
        return jsonify({"ok": False, "error": "Check the pair."}), 400


@api_app.route("/api/support", methods=["POST"])
def api_support():
    if not TYNEX_SUPPORT_CHAT_ID:
        return jsonify({"ok": False, "error": "Support has not been configured by the service owner."}), 503
    user = getattr(request, "tg_user", None) or {}
    uid = str(user.get("id") or "")
    if not uid.isdigit():
        return jsonify(
            {
                "ok": False,
                "error": "Open Tynex in Telegram to create a ticket and receive a reply in chat.",
            }
        ), 400
    body = request.get_json(silent=True) or {}
    message_text = str(body.get("message") or "").strip()
    order_id = str(body.get("order_id") or "").strip()
    if len(message_text) < 5 or len(message_text) > 2000:
        return jsonify({"ok": False, "error": "Describe your issue in 5 to 2,000 characters."}), 400
    if order_id and not db.get_order(uid, order_id):
        return jsonify({"ok": False, "error": "Order not found in your account."}), 403
    ticket_id = db_create_ticket(uid, int(uid), order_id, message_text)
    user_name = str(user.get("first_name") or user.get("username") or uid)[:80]
    admin_text = ("[VIP] " if one("SELECT priority FROM support_tickets WHERE ticket_id=?",(ticket_id,))[0] else "") + (
        "<b>New Tynex support ticket</b>\n━━━━━━━━━━━━━━\n"
        f"• Ticket: <code>#{ticket_id}</code>\n• User: <code>{html.escape(uid)}</code> ({html.escape(user_name)})\n"
        f"• Order: <code>{html.escape(order_id or 'not specified')}</code>\n\n"
        f"{html.escape(message_text)}\n\n"
        f"Reply: <code>/reply {ticket_id} reply text</code>"
    )
    try:
        bot.send_message(int(TYNEX_SUPPORT_CHAT_ID), admin_text, parse_mode="HTML")
    except Exception:
        # Mark delivery failure so the support queue does not show a ticket nobody received.
        db_update_ticket_status(ticket_id, "delivery_failed")
        return jsonify(
            {
                "ok": False,
                "error": "Could not send your ticket to support. Try later or contact an administrator.",
            }
        ), 502
    return jsonify({"ok": True, "ticket_id": ticket_id, "message": "Request sent to support."})


@api_app.route("/api/analytics/event", methods=["POST"])
def api_analytics_event():
    user = getattr(request, "tg_user", None) or {}
    body = json.loads(request.get_data(), parse_float=Decimal)
    event = str(body.get("event") or "")
    if event in ("sms_error","firebase_error"):
        throttle(("client_error",user["id"]),4)
        monitor(event,user["id"],"Mini App")
        return jsonify(ok=True)
    if event != "app_open":
        return jsonify({"ok": False, "error": "Invalid event."}), 400
    db_add_event("app_open", user.get("id", ""), amount=body.get("amount", 0), details=body.get("details", ""))
    return jsonify({"ok": True})


def _admin_request_user():
    user = getattr(request, "tg_user", None) or {}
    return user if _is_tynex_admin(user) else None


@api_app.route("/api/admin/aml/cases", methods=["GET"])
def api_admin_aml_cases():
    user = _admin_request_user()
    if not user:
        return jsonify({"ok": False, "error": "Insufficient permissions for the AML queue."}), 403
    cases = list_aml_cases(60)
    safe_cases = []
    for case in cases:
        p = case.get("payload") or {}
        safe_cases.append(
            {
                "case_id": case.get("case_id"),
                "user_id": case.get("user_id"),
                "status": case.get("status"),
                "created_at": case.get("created_at"),
                "updated_at": case.get("updated_at"),
                "has_review_note": bool(case.get("review_note")),
                "order_id": case.get("order_id"),
                "give": p.get("give"),
                "get": p.get("get"),
                "amount_give": p.get("amount_give"),
                "amount_get": p.get("amount_get"),
                "wallet": mask(p.get("wallet")),
                "flow": p.get("flow"),
                "calc_mode": p.get("calc_mode"),
            }
        )
    return jsonify({"ok": True, "cases": safe_cases, "updated_at": now_iso_str()})


@api_app.post("/api/admin/aml/cases/<int:case_id>/review")
def api_admin_aml_review(case_id):
    actor = request.tg_user["id"]
    decision, note = body().get("decision"), str(body().get("note") or "")[:300].strip()
    if decision not in ("approve", "reject") or (decision == "reject" and not note):
        raise Problem("Select a decision and specify a reason for rejection.")
    with tx() as c:
        r = c.execute("SELECT * FROM intents WHERE case_id=? AND state='pending'", (case_id,)).fetchone()
        if not r:
            raise Problem("Case already processed or created before the update. Check it manually.", 409)
        uid, qid = r["user_id"], r["quote_id"]
        state = "rejected" if decision == "reject" else "creating"
        if state == "creating":
            require_exchange(uid, c)
            if stale(fetch_quote(c, uid, qid)):
                state = "expired"
        if not c.execute(
            """UPDATE aml_cases SET status=?,reviewed_at=?,reviewed_by=?,review_note=?,updated_at=?
                    WHERE case_id=? AND status='pending'""",
            (state, now_str(), actor, note, now_str(), case_id),
        ).rowcount:
            raise Problem("Case in use.", 409)
        db._insert_admin_audit_locked(actor, "Admin", "aml." + decision, "case", case_id,
             before={"state":"pending"},after={"state":state,"reason":note})
        if state == "creating":
            c.execute("UPDATE intents SET state='creating' WHERE quote_id=?", (qid,))
        else:
            finish_intent(c, qid, state)
    if state == "expired":
        raise Problem(EXPIRED, 409)
    if state == "rejected":
        return jsonify(ok=True, status=state)
    return jsonify(perform_reserved(uid, qid))


@api_app.get("/api/admin/settings")
def settings():
    manual = is_manual_aml_review_enabled()
    return jsonify(ok=True, manual_review_enabled=manual, aml_manual_review_enabled=manual,
                   aml_automatic_provider_configured=False, updated_at=now_str(),
                   commission_source="ChangeNOW", commission=commission_view(get_commission_config()))


@api_app.post("/api/admin/aml/settings")
def aml_settings():
    value = body().get("manual_review_enabled")
    if type(value) is not bool:
        raise Problem("Select a review mode.")
    with tx() as c:
        c.execute(
            "UPDATE system_settings SET value_json=?,updated_at=? WHERE setting_key='aml_manual_review_enabled'",
            (json.dumps(value), now_str()),
        )
        db._insert_admin_audit_locked(
            request.tg_user["id"], "Admin", "aml.settings", "setting", "manual", after={"enabled": value}
        )
    return jsonify(ok=True, manual_review_enabled=value)


def get_commission_config(c=None):
    if c is None:
        with db._lock:
            return get_commission_config(db._conn)
    row = c.execute("SELECT value_json FROM system_settings WHERE setting_key='commission_config'").fetchone()
    raw = json.loads(row[0], parse_float=Decimal) if row else {}
    def rate(value):
        n = money(value, True)
        if n > Decimal("0.1"):
            raise Problem("Check saved rates.", 409)
        return n
    return dict(default_rate=rate(raw.get("default_rate", 0)),
                pair_rates={k:rate(v) for k,v in raw.get("pair_rates", {}).items()})


def commission_view(config):
    return dict(default_rate_percent=fmt_amount(config["default_rate"] * 100),
                pair_rates_percent={k:fmt_amount(v * 100) for k,v in config["pair_rates"].items()},
                preview_only=True)


@api_app.post("/api/admin/commissions")
def commission():
    b = body()
    action = b.get("action")
    if action in ("set_default", "set_pair", "delete_pair", "preview"):
        key = "default"
        if action != "set_default":
            pair_params(b.get("give"), b.get("get"), "standard")
            key = b["give"] + "|" + b["get"]
        with tx() as c:
            config = get_commission_config(c)
            before = commission_view(config)
            if action == "preview":
                try:
                    value = amount_input(b.get("amount"))
                except ValueError:
                    raise Problem("Check the amount.") from None
                rate = config["pair_rates"].get(key, config["default_rate"])
                fee = value * rate
                return jsonify(ok=True, fee=fmt_amount(fee), rate_percent=fmt_amount(100 * rate),
                               net=fmt_amount(value - fee), gross=fmt_amount(value + fee), preview_only=True)
            if action == "delete_pair":
                if config["pair_rates"].pop(key, None) is None:
                    raise Problem("Rate not found.", 404)
            else:
                value = str(b.get("rate_percent", "")).strip().replace(",", ".")
                if not re.fullmatch(r"[0-9]{1,2}(?:[.][0-9]{1,4})?", value) or Decimal(value) > 10:
                    raise Problem("Enter a rate from 0 to 10% with up to four decimal places.")
                rate = Decimal(value) / 100
                if action == "set_default":
                    config["default_rate"] = rate
                else:
                    config["pair_rates"][key] = rate
            c.execute("""INSERT INTO system_settings(setting_key,value_json,updated_at)
                         VALUES('commission_config',?,?) ON CONFLICT(setting_key) DO UPDATE SET
                         value_json=excluded.value_json,updated_at=excluded.updated_at""",
                      (json.dumps(config, default=fmt_amount), now_str()))
            after = commission_view(config)
            db._insert_admin_audit_locked(request.tg_user["id"], "Admin", "commission.updated",
                                          "commission", key, before, after, "preview_only")
        return jsonify(ok=True, commission=after, message="Estimation rates saved. Order amounts are unchanged.")
    raise Problem("ChangeNOW sets the fee under the partner agreement.", 409)


@api_app.get("/api/admin/audit")
def audit():
    limit = min(200, max(1, request.args.get("limit", 100, type=int)))
    return jsonify(
        ok=True, updated_at=now_str(),
        entries=[
            dict(r)
            for r in many(
                "SELECT actor_id,action,entity_type,entity_id,created_at,before_json,after_json,details FROM admin_audit_log ORDER BY id DESC LIMIT ?", (limit,)
            )
        ],
    )


@api_app.get("/api/admin/backups/verify")
def verify_backup():
    result = db.verify_latest_backup(BACKUPS_DIR)
    if not result.get("ok"):
        raise Problem("Backup missing or failed verification.", 409)
    return jsonify({**result, "message":"Latest backup integrity verified.", "backup":result, "updated_at":now_str()})


def payment_phases(r):
    s = r["status"]
    if s == "refunded":
        return "refunded", "refund completed"
    if s == "refunding":
        return "refund", "refund in progress"
    paid = (
        "confirmed"
        if s in ("exchanging", "sending", "finished")
        else "confirming"
        if s == "confirming"
        else "detected"
        if r["actual_in"] or r["payin_hash"]
        else "unconfirmed"
    )
    out = "completed" if s == "finished" else "sending" if s == "sending" else "unconfirmed"
    return paid, out


@api_app.get("/api/admin/orders/search")
@api_app.post("/api/admin/orders/search")
def search_admin():
    q = (request.args if request.method == "GET" else body()).get("q")
    if not isinstance(q, str) or len(q.strip()) < 1:
        raise Problem("Enter an ID.")
    rows = db.search_orders(q)
    return jsonify(
        ok=True, count=len(rows), updated_at=now_str(),
        orders=[
            dict(
                id=r["id"],
                user_id=r["user_id"],
                give=r["give"],
                get=r["get"],
                amount_give=fmt_amount(r["amount_give"]),
                amount_get=fmt_amount(r["amount_get"]),
                status=r["status"],
                payment=payment_phases(r)[0],
                payout=payment_phases(r)[1],
                issue=ISSUES.get(r["issue"], ""),
                poll_errors=r["poll_failures"],
                **{k:r[k] for k in ("chat_id", "created_at", "last_updated_at", "payin", "wallet",
                                      "payin_hash", "payout_hash", "refund_hash")},
            )
            for r in rows
        ],
    )


def aggregate(rows):
    from collections import Counter

    counts, paid, out, pairs = Counter(), Counter(), Counter(), Counter()
    amounts, turnover, payouts = {}, {}, {}
    disputed, missing, errors = 0, 0, 0

    def add(d, k, v):
        d[k] = d.get(k, Decimal(0)) + Decimal(v)

    for r in rows:
        a, b = r["give_asset"], r["get_asset"]
        counts[r["status"]] += 1
        pairs[a + " → " + b] += 1
        p, w = payment_phases(r)
        paid[p] += 1
        out[w] += 1
        add(amounts, a, r["amount_give"])
        if r["status"] == "finished":
            if r["actual_in"]:
                add(turnover, a, r["actual_in"])
            else:
                missing += 1
            if r["actual_out"]:
                add(payouts, b, r["actual_out"])
        if r["issue"] or r["status"] in ("hold", "verifying", "refunding", "failed", "rejected") or r["ticket"]:
            disputed += 1
        errors += int(bool(r["poll_failures"]))

    def strings(d):
        return {k: fmt_amount(v) for k, v in d.items()}

    return dict(
        count=sum(counts.values()),
        statuses=counts,
        payments=paid,
        payouts=out,
        requested=strings(amounts),
        finished_in=strings(turnover),
        finished_out=strings(payouts),
        unconfirmed_volume=missing,
        disputed=disputed,
        poll_errors=errors,
        popular_pairs=dict(pairs.most_common(5)),
    )


REPORT_SQL = """SELECT o.*,EXISTS(SELECT 1 FROM support_tickets t WHERE t.order_id=o.order_id AND t.status NOT IN ('closed','answered')) AS ticket FROM orders o"""


@api_app.get("/api/admin/users")
def admin_users():
    after = request.args.get("after", "")[:128]
    users = []
    with db._lock, db._conn:
        c = db._conn
        rows = c.execute("SELECT * FROM accounts WHERE user_id>? ORDER BY user_id LIMIT 21", (after,)).fetchall()
        for r in rows[:20]:
            uid = r["user_id"]
            users.append(
                dict(
                    user_id=uid,
                    **flags(c, uid),
                    **vip(r),
                    **aggregate(c.execute(REPORT_SQL + " WHERE o.user_id=?", (uid,))),
                )
            )
    return jsonify(ok=True, users=users, next=rows[19]["user_id"] if len(rows) > 20 else None)


CUSTOMER_REPORT_SQL = REPORT_SQL.replace("FROM orders o", "FROM customer_orders o")


def extended_metrics(c, since):
    events = dict(c.execute("SELECT event,COUNT(*) FROM customer_analytics_events WHERE created_at>=? GROUP BY event", (since,)))
    opens = events.get("app_open", 0)
    completed = c.execute("SELECT COUNT(*) FROM customer_orders WHERE created_at>=? AND status='finished'",(since,)).fetchone()[0]
    created = c.execute("SELECT COUNT(*) FROM customer_orders WHERE created_at>=?", (since,)).fetchone()[0]
    all_fees, day_fees = {}, {}
    total = seconds = timed = 0
    for row in c.execute("""SELECT created_at,finished_at,service_fee_asset,service_fee FROM customer_orders
                             WHERE status='finished'"""):
        total += 1
        start, end = parse_created_at(row[0]), parse_created_at(row[1])
        if start and end and end >= start:
            timed += 1
            seconds += (end-start).total_seconds()
        if row[3] and Decimal(row[3]):
            for mapping in (all_fees, day_fees) if end and end.isoformat() >= since else (all_fees,):
                mapping[row[2]] = mapping.get(row[2], Decimal(0)) + Decimal(row[3])
    return dict(app_open_24h=opens, quotes_24h=events.get("quote_success", 0), orders_created_24h=created,
                conversion_24h=fmt_amount(round(Decimal(completed)*100/created, 1)) if created else "0",
                changenow_errors_24h=events.get("changenow_error", 0), finished_all_time=total,
                avg_completion_seconds=round(seconds/timed, 1) if timed else None,
                commission_all_time_by_asset={k:fmt_amount(v) for k,v in all_fees.items()},
                commission_24h_by_asset={k:fmt_amount(v) for k,v in day_fees.items()})


def popular_pairs(c):
    return [dict(row) for row in c.execute("""SELECT give_asset AS give,get_asset AS get,COUNT(*) AS count
        FROM customer_orders GROUP BY give_asset,get_asset ORDER BY count DESC LIMIT 5""")]


@api_app.get("/api/admin/analytics")
def admin_analytics():
    with db._lock, db._conn:
        c = db._conn
        totals = aggregate(c.execute(CUSTOMER_REPORT_SQL))
        since = (utcnow() - timedelta(days=1)).isoformat(timespec="seconds")
        metrics = {
            "opens_24h": c.execute(
                "SELECT COUNT(*) FROM customer_analytics_events WHERE event='app_open' AND created_at>=?", (since,)
            ).fetchone()[0],
            "created_24h": c.execute("SELECT COUNT(*) FROM customer_orders WHERE created_at>=?", (since,)).fetchone()[0],
            "finished_24h": c.execute(
                "SELECT COUNT(*) FROM customer_orders WHERE status='finished' AND finished_at>=?", (since,)
            ).fetchone()[0],
            "outbox_retry": c.execute(
                "SELECT COUNT(*) FROM notification_outbox WHERE status<>'sent' AND attempts>0"
            ).fetchone()[0],
        }
        metrics.update(extended_metrics(c, since))
        metrics["pending_aml"] = c.execute("SELECT COUNT(*) FROM customer_intents WHERE state='pending'").fetchone()[0]
        metrics["poll_errors"] = c.execute("SELECT COUNT(*) FROM customer_orders WHERE poll_failures>0").fetchone()[0]
        metrics["awaiting_delivery"] = c.execute(
            "SELECT COUNT(*) FROM notification_outbox WHERE status IN ('pending','sending')"
        ).fetchone()[0]
        pairs = popular_pairs(c)
        n = c.execute("SELECT count(*) FROM customers").fetchone()[0]
        verified = c.execute(
            """SELECT count(*) FROM (
                SELECT telegram_user_id FROM firebase_links WHERE google_verified=1 OR phone_verified=1
                UNION SELECT user_id FROM telegram_phone_checks
            ) WHERE telegram_user_id IN (SELECT user_id FROM customers)"""
        ).fetchone()[0]
        attention = [
            dict(r)
            for r in c.execute("""SELECT i.user_id,i.quote_id,i.state,i.created_at FROM intents i
            WHERE state IN ('uncertain','creating') ORDER BY i.created_at LIMIT 100""")
        ]
        for entry in attention:
            a = c.execute(
                "SELECT after_json FROM admin_audit_log WHERE action='provider.reconcile' AND entity_id=? ORDER BY id DESC LIMIT 1",
                (entry["quote_id"],),
            ).fetchone()
            entry["candidate"] = json.loads(a[0]).get("candidate") if a else None
        issues = [
            dict(r)
            for r in c.execute(
                REPORT_SQL.replace("o.*", "o.order_id,o.user_id,o.status,o.issue,o.poll_failures")
                + " WHERE status IN ('failed','verifying','hold','rejected','refunding') OR issue<>'' OR poll_failures>0 OR ticket ORDER BY o.seq DESC LIMIT 100"
            )
        ]
        tickets = c.execute(
            "SELECT count(*) FROM support_tickets WHERE status NOT IN ('closed','answered')"
        ).fetchone()[0]
    return jsonify(
        ok=True,
        report=totals, top_pairs=pairs, window_hours=24,
        metrics=metrics,
        owner=request.tg_user["id"] == TYNEX_OWNER_ID,
        users=n,
        registered=verified,
        chain_verification=bool(CHAIN_URL),
        attention=attention,
        issues=issues,
        tickets=tickets,
        updated_at=now_str(),
    )


@api_app.post("/api/admin/vip")
def vip_action():
    actor = request.tg_user["id"]
    b = body()
    if actor not in ADMIN_IDS:
        raise Problem("Access denied.",403)
    uid, op, key = b.get("target"), b.get("action"), b.get("action_id")
    days = b.get("days", 0)
    if (
        not isinstance(uid, str)
        or not re.fullmatch(r"[1-9][0-9]{0,15}", uid)
        or op not in ("grant", "extend", "revoke")
    ):
        raise Problem("Check the Telegram ID and action.")
    if (
        not isinstance(key, str)
        or not re.fullmatch("[a-zA-Z0-9_-]{16,64}", key)
        or type(b.get("revision")) is not int
    ):
        raise Problem("Refresh the report.")
    if op != "revoke" and (type(days) is not int or not 1 <= days <= 3650):
        raise Problem("Duration must be between 1 and 3,650 days.")
    sig = digest(json.dumps(b, sort_keys=True))
    with tx() as c:
        row = account(c, uid)
        if not row:
            raise Problem("Profile not found.", 404)
        old = vip(row)
        done = c.execute("SELECT actor,signature FROM vip_actions WHERE action_id=?", (key,)).fetchone()
        if done:
            if tuple(done) != (actor, sig):
                raise Problem("Operation key conflict.", 409)
            return jsonify(ok=True, vip=old, replay=True)
        if row["revision"] != b["revision"] or (op == "grant") == old["is_vip"]:
            raise Problem("Status changed. Refresh the user list.", 409)
        if op!="revoke":
            require_exchange(uid,c)
        start = provider_date(old["vip_until"]) if op == "extend" else utcnow()
        end = (start + timedelta(days=days)).isoformat() if op != "revoke" else None
        c.execute("INSERT INTO vip_actions VALUES(?,?,?)", (key, actor, sig))
        c.execute(
            """UPDATE accounts SET vip_until=?,hide_bot_ads=?,bonus_multiplier=?,revision=revision+1
                     WHERE user_id=?""",
            (end, int(bool(end)), "2" if end else "1", uid),
        )
        queue(c,uid,"vip:web:"+key,"system",data={"text":"VIP until "+end if end else "VIP disabled."})
        new = vip(account(c, uid))
        db._insert_admin_audit_locked(actor, "Admin", "vip." + op, "user", uid, old, new)
    return jsonify(ok=True, vip=new)


@api_app.post("/api/admin/reconcile",endpoint="reconcile")
def admin_reconcile():
    """Record a provider-confirmed non-creation. Never cancel a provider order or repeat a POST."""
    actor = request.tg_user["id"]
    if actor != TYNEX_OWNER_ID:
        raise Problem("Only the owner can close unresolved operations.", 403)
    b = body()
    ticket = b.get("support_ref")
    qid = b.get("quote_id")
    if (
        b.get("no_order_confirmed") is not True
        or not isinstance(ticket, str)
        or not re.fullmatch(r"[a-zA-Z0-9_-]{3,48}", ticket)
        or not isinstance(qid, str)
    ):
        raise Problem("A ticket number and confirmation that no order exists are required.")
    with tx() as c:
        row = c.execute(
            "SELECT * FROM intents WHERE quote_id=? AND state='uncertain' AND order_id IS NULL", (qid,)
        ).fetchone()
        if not row:
            raise Problem("Status already changed.", 409)
        if c.execute(
            "SELECT 1 FROM admin_audit_log WHERE entity_id=? AND action='provider.reconcile'", (qid,)
        ).fetchone():
            raise Problem(
                "Provider ID received. Restore the record from the log or contact support first.", 409
            )
        finish_intent(c, qid, "declined")
        db._insert_admin_audit_locked(actor, "Owner", "provider.no_order", "quote", qid, after={"ticket": ticket})
    return jsonify(ok=True)


def create_api_server():
    from waitress import create_server

    return create_server(
        api_app,
        host=os.getenv("TYNEX_BIND", "127.0.0.1"),
        port=int(os.getenv("PORT") or os.getenv("TYNEX_API_PORT", "5000")),
        threads=8,
        max_request_body_size=16384,
    )


def safe_edit_message(chat_id, message_id, text, reply_markup=None, parse_mode="HTML", is_caption=False):
    try:
        if is_caption:
            return bot.edit_message_caption(
                caption=text,
                chat_id=chat_id,
                message_id=message_id,
                parse_mode=parse_mode,
                reply_markup=reply_markup,
            )
        return bot.edit_message_text(
            text,
            chat_id=chat_id,
            message_id=message_id,
            parse_mode=parse_mode,
            reply_markup=reply_markup,
        )
    except Exception as exc:
        if "message is not modified" in str(exc).lower():
            return None
        raise


def main_menu_keyboard():
    kb = types.ReplyKeyboardMarkup(resize_keyboard=True)
    kb.row("📱 Open Tynex app")
    kb.row("🔄 Swap", "📊 Rates")
    kb.row("🧾 My orders", "👛 Wallets")
    kb.row("💬 Support", "ℹ️ About Tynex")
    return kb


def start_quick_keyboard(user_id):
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.add(
        types.InlineKeyboardButton("🔄 Start swap", callback_data="quick_start_swap"),
        types.InlineKeyboardButton("📊 Latest rates", callback_data="quick_rates"),
    )
    kb.add(
        types.InlineKeyboardButton("🧾 My orders", callback_data="quick_orders"),
        types.InlineKeyboardButton("👛 Wallets", callback_data="quick_wallets"),
    )
    last_pair = get_last_valid_pair(user_id)
    if last_pair:
        kb.add(
            types.InlineKeyboardButton(
                f"⚡ Repeat pair {last_pair[0]} → {last_pair[1]}",
                callback_data="quick_last_pair",
            )
        )
    return kb


def category_tabs_row(active_cat, target_step):
    return [
        types.InlineKeyboardButton(
            f"{'• ' if cat_key == active_cat else ''}{cat_title}",
            callback_data=f"cat:{target_step}:{cat_key}",
        )
        for cat_key, (cat_title, _) in ASSET_CATEGORIES.items()
    ]


def _currency_picker_keyboard(
    items, category, target_step, callback_prefix, back_callback=None, user_id=None, filter_query=None
):
    kb = types.InlineKeyboardMarkup(row_width=2)
    if user_id is not None:
        last_pair = get_last_valid_pair(user_id)
        if last_pair:
            l_give, l_get = last_pair
            kb.add(
                types.InlineKeyboardButton(
                    f"⚡ Last pair: {l_give} → {l_get}",
                    callback_data="quick_last_pair",
                )
            )
    tabs = category_tabs_row(category, target_step)
    kb.row(*tabs[:2])
    kb.row(*tabs[2:])
    search_label = f"🔍 Filter: {filter_query}" if filter_query else "🔍 Search ticker / network"
    kb.add(types.InlineKeyboardButton(search_label, callback_data=f"search_asset:{target_step}"))
    kb.add(*[types.InlineKeyboardButton(label, callback_data=f"{callback_prefix}:{label}") for label in items])
    if back_callback:
        kb.row(
            types.InlineKeyboardButton("◀️ Back", callback_data=back_callback),
            types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_swap"),
        )
    else:
        kb.add(types.InlineKeyboardButton("❌ Cancel swap", callback_data="cancel_swap"))
    return kb


def give_currencies_keyboard(user_id=None, category="popular"):
    return _currency_picker_keyboard(
        items=assets_in_category(category),
        category=category,
        target_step="give",
        callback_prefix="give",
        user_id=user_id,
    )


def get_currencies_keyboard(give_label, user_id=None, category="popular"):
    return _currency_picker_keyboard(
        items=assets_in_category(category, exclude_label=give_label),
        category=category,
        target_step="get",
        callback_prefix="get",
        back_callback="back_to_give",
        user_id=user_id,
    )


def amount_step_keyboard(give_label, get_label, calc_mode="direct"):
    kb = types.InlineKeyboardMarkup(row_width=3)
    target_asset = get_label if calc_mode == "reverse" else give_label
    kb.add(
        *[
            types.InlineKeyboardButton(
                f"{val} {target_asset.split()[0]}",
                callback_data=f"preset_amt:{val}",
            )
            for val in quick_presets_for_asset(target_asset)
        ]
    )
    switch_label = (
        f"📤 Mode: Send exactly ({give_label.split()[0]})"
        if calc_mode == "reverse"
        else f"🎯 Mode: Receive exactly ({get_label.split()[0]})"
    )
    kb.add(types.InlineKeyboardButton(switch_label, callback_data="toggle_calc_mode"))
    kb.add(
        types.InlineKeyboardButton(
            f"🔁 Reverse: {get_label.split()[0]} → {give_label.split()[0]}",
            callback_data="reverse_pair",
        )
    )
    kb.row(
        types.InlineKeyboardButton("◀️ Back to asset", callback_data="back_to_get"),
        types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_swap"),
    )
    return kb


def flow_choice_keyboard(quotes):
    kb = types.InlineKeyboardMarkup(row_width=1)
    if quotes.get("standard") is not None:
        kb.add(
            types.InlineKeyboardButton(
                f"⚡ Choose Standard (~{fmt_amount(quotes['standard']['toAmount'])})",
                callback_data="choose_flow:standard",
            )
        )
    if quotes.get("fixed-rate") is not None:
        kb.add(
            types.InlineKeyboardButton(
                f"🔒 Choose Fixed-rate ({fmt_amount(quotes['fixed-rate']['toAmount'])})",
                callback_data="choose_flow:fixed-rate",
            )
        )
    kb.row(
        types.InlineKeyboardButton("◀️ Change amount", callback_data="back_to_amount"),
        types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_swap"),
    )
    return kb


def wallet_step_keyboard(user_id, asset_label):
    kb = types.InlineKeyboardMarkup(row_width=1)
    entry = db.get_wallet_entry(user_id, asset_label)
    if entry and entry.get("address"):
        saved = entry["address"]
        tag_label = f"[{entry['label_name']}] " if entry.get("label_name") else ""
        short = f"{saved[:7]}...{saved[-5:]}" if len(saved) > 14 else saved
        kb.add(
            types.InlineKeyboardButton(
                f"📌 {tag_label}Use ({short})",
                callback_data="use_saved_wallet",
            )
        )
    kb.row(
        types.InlineKeyboardButton("◀️ Back to rate types", callback_data="back_to_flow"),
        types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_swap"),
    )
    return kb


def saved_wallet_network_warning_keyboard():
    kb = types.InlineKeyboardMarkup(row_width=1)
    kb.add(
        types.InlineKeyboardButton("✅ Yes, use this address", callback_data="confirm_saved_wallet:yes"),
        types.InlineKeyboardButton("✏️ Enter another address", callback_data="confirm_saved_wallet:manual"),
    )
    kb.row(
        types.InlineKeyboardButton("◀️ Back to address", callback_data="back_to_wallet"),
        types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_swap"),
    )
    return kb


def memo_step_keyboard():
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.add(
        types.InlineKeyboardButton("⏭ No Memo / Tag", callback_data="skip_memo_tag"),
        types.InlineKeyboardButton("◀️ Back to address", callback_data="back_to_wallet"),
    )
    kb.add(types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_swap"))
    return kb


def confirm_keyboard(state):
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.add(
        types.InlineKeyboardButton("✅ Confirm", callback_data="confirm:yes:" + state["nonce"]),
        types.InlineKeyboardButton("◀️ Back to address", callback_data="back_to_wallet"),
    )
    kb.add(types.InlineKeyboardButton("❌ Cancel order", callback_data="confirm:no:" + state["nonce"]))
    return kb


def order_action_keyboard(order_id):
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.add(
        types.InlineKeyboardButton("🔄 Refresh status", callback_data=f"refresh_order:{order_id}"),
        types.InlineKeyboardButton("⚡ Repeat swap", callback_data=f"repeat_order:{order_id}"),
    )
    return kb


def orders_filter_row(active_filter):
    return [
        types.InlineKeyboardButton(
            f"{'• ' if key == active_filter else ''}{title}",
            callback_data=f"orders_filter:{key}",
        )
        for key, (title, _) in ORDER_FILTERS.items()
    ]


def orders_menu_keyboard(last_order_id=None, active_filter="all"):
    kb = types.InlineKeyboardMarkup(row_width=1)
    kb.row(*orders_filter_row(active_filter))
    if last_order_id:
        kb.add(
            types.InlineKeyboardButton(
                "⚡ Repeat last order",
                callback_data=f"repeat_order:{last_order_id}",
            )
        )
    kb.add(types.InlineKeyboardButton("🔎 Find order by ID", callback_data="find_order_by_id"))
    kb.add(types.InlineKeyboardButton("📄 Export history (JSON)", callback_data="export_orders_json"))
    return kb


def wallets_menu_keyboard(wallets_map):
    kb = types.InlineKeyboardMarkup(row_width=1)
    if WEBAPP_URL:
        kb.add(types.InlineKeyboardButton("All addresses · Mini App", web_app=types.WebAppInfo(url=section_link("addresses"))))
    kb.add(types.InlineKeyboardButton("➕ Add / edit address", callback_data="add_wallet_start"))
    for asset_label in list(wallets_map.keys())[:8]:
        kb.row(
            types.InlineKeyboardButton(
                f"✏️ Address {asset_label}",
                callback_data=f"edit_wallet_addr:{asset_label}",
            ),
            types.InlineKeyboardButton(
                f"🏷 Label {asset_label}",
                callback_data=f"edit_wallet_label:{asset_label}",
            ),
            types.InlineKeyboardButton(
                f"🗑 {asset_label}",
                callback_data=f"del_wallet:{asset_label}",
            ),
        )
    if wallets_map:
        kb.add(
            types.InlineKeyboardButton(
                "🧹 Clear all wallets",
                callback_data="del_wallet:__ALL__",
            )
        )
    return kb


def render_wallets_message(user_id):
    wallets_map = db.get_all_wallets(user_id)
    if not wallets_map:
        return (
            "<b>Wallet address book</b>\n"
            "━━━━━━━━━━━━━━\n"
            "No saved addresses yet. Add them manually below "
            "or save them automatically when you create an order.",
            wallets_menu_keyboard(wallets_map),
        )
    lines = [f"<b>Primary addresses</b> ({len(wallets_map)})\n━━━━━━━━━━━━━━"]
    count_extra = one("SELECT count(*) FROM wallet_extras WHERE user_id=?", (str(user_id),))[0]
    if count_extra:
        lines.append(f"Additional addresses in the Mini App: {count_extra}")
    for asset_label, info in wallets_map.items():
        addr = html.escape(info.get("address", ""))
        tag_name = info.get("label_name", "")
        updated = html.escape(info.get("updated_at") or "not specified")
        net_name = html.escape(ASSETS.get(asset_label, {}).get("net_name", asset_label))
        badge = f" — <i>{html.escape(tag_name)}</i>" if tag_name else ""
        if sum(map(len,lines)) + len(addr) + len(badge) + len(net_name) > 3100:
            lines.append("See the full list under “Addresses” in the Mini App.")
            break
        lines.append(
            f"• <b>{html.escape(asset_label)}</b> ({net_name}){badge}:\n"
            f"<code>{addr}</code>\n"
            f"<i>Saved: <code>{updated}</code></i>"
        )
    lines.append("\n<i>You can use saved addresses in step 4 for the selected receiving asset.</i>")
    return "\n\n".join(lines), wallets_menu_keyboard(wallets_map)


def render_give_step_text(category="popular"):
    cat_title = ASSET_CATEGORIES.get(category, ASSET_CATEGORIES["popular"])[0]
    return (
        "<b>Step 1 of 4 — Asset to send</b>\n"
        "━━━━━━━━━━━━━━\n"
        f"• Category: <b>{cat_title}</b>\n"
        "• 💡 Tip: select the asset to send (e.g., <code>100 USDT (TRC20)</code> or <code>0.05 BTC</code>)\n\n"
        "Choose the asset to <b>send</b> and its network:"
    )


def render_get_selection_text(give_label, category="popular"):
    src_net = ASSETS[give_label]["net_name"]
    src_eta = get_asset_eta(give_label)
    cat_title = ASSET_CATEGORIES.get(category, ASSET_CATEGORIES["popular"])[0]
    note = NETWORK_NOTES.get(give_label)
    note_line = f"\n• ⚠️ Sending network: {note}" if note else ""
    return (
        "<b>Step 2 of 4 — Asset to receive</b>\n"
        "━━━━━━━━━━━━━━\n"
        f"• You send: <b>{give_label}</b> ({src_net} • ⏱ {src_eta})\n"
        f"• Category: <b>{cat_title}</b>{note_line}\n\n"
        "Choose the asset to <b>receive</b> and its network:"
    )


def _network_checklist_line(give_label, get_label):
    notes = []
    if give_label in NETWORK_NOTES:
        notes.append(f"Sending ({give_label}): {NETWORK_NOTES[give_label]}")
    if get_label in NETWORK_NOTES and get_label != give_label:
        notes.append(f"Receiving ({get_label}): {NETWORK_NOTES[get_label]}")
    memo_hint = (
        f"\n• When sending <b>{get_label}</b> to an exchange or shared account, a <b>Memo / Tag</b> is often required. "
        "If sending to a personal self-custody wallet, make sure the network matches."
        if get_label in MEMO_REQUIRED_ASSETS
        else ""
    )
    if not notes and not memo_hint:
        return ""
    joined = "\n".join(f"• {n}" for n in notes)
    return f"\n\n⚠️ <b>Network and tag check:</b>\n{joined}{memo_hint}"


def render_get_step_text(give_label, get_label, calc_mode="direct",uid=None):
    src_net = ASSETS[give_label]["net_name"]
    dst_net = ASSETS[get_label]["net_name"]
    pair_eta = format_pair_eta(give_label, get_label)
    min_hint = _format_limits_line(give_label, get_label, uid=uid)
    note_block = _network_checklist_line(give_label, get_label)

    if calc_mode == "reverse":
        mode_line = f"🎯 Mode: <b>Receive exactly X</b> (set the exact amount of <b>{get_label}</b>)"
        example_txt = example_amount_hint(get_label)
        prompt_line = (
            f"Choose a preset or enter how much <b>{get_label}</b> you want to receive "
            f"(e.g., <code>{html.escape(example_txt)}</code>):"
        )
    else:
        mode_line = f"📤 Mode: <b>Send exactly X</b> (set the exact amount of <b>{give_label}</b>)"
        example_txt = example_amount_hint(give_label)
        prompt_line = (
            f"Choose a preset or enter how much <b>{give_label}</b> you want to send "
            f"(e.g., <code>{html.escape(example_txt)}</code>):"
        )

    return (
        "<b>Step 3 of 4 — Exchange amount</b>\n"
        "━━━━━━━━━━━━━━\n"
        f"• You send: <b>{give_label}</b> ({src_net})\n"
        f"• You receive: <b>{get_label}</b> ({dst_net})\n"
        f"• ⏱ Estimated time: <b>{pair_eta}</b>\n"
        f"• {mode_line}{min_hint}\n\n"
        f"{prompt_line}{note_block}"
    )


def _format_fee_line(fee_amount, calc_mode, give_label, get_label):
    return f"• Service fee included in the rate ≈ {fee_amount} {give_label}. Your sending wallet charges its network fee separately."


def _approx_flags(flow, calc_mode):
    approx_give = "" if (flow == "fixed-rate" or calc_mode == "direct") else "~"
    approx_get = "" if flow == "fixed-rate" else "~"
    return approx_give, approx_get


def _build_network_comparison_block(state):
    give_label = state["give"]
    get_label = state["get"]
    calc_mode = state.get("calc_mode", "direct")
    std_q = (state.get("quotes") or {}).get("standard")
    if not std_q:
        return ""

    get_siblings = sibling_networks_for_asset(get_label)
    if get_siblings:
        alt_label = get_siblings[0]
        base_input = std_q["fromAmount"] if calc_mode == "direct" else state["target_amount"]
        try:
            raw_alt = cn_estimate_quote(
                give_label,
                alt_label,
                base_input,
                flow="standard",
                calc_mode=calc_mode,
                active=std_q.get("partnerVIP", False),
            )
            alt_q = raw_alt
            diff_get = std_q["toAmount"] - alt_q["toAmount"]
            sign = "+" if diff_get >= 0 else ""
            alt_eta = get_asset_eta(alt_label)
            cur_eta = get_asset_eta(get_label)
            return (
                f"\n\n🌐 <b>Compare receiving networks ({ASSETS[get_label]['ticker'].upper()}):</b>\n"
                f"• Current <b>{get_label}</b>: ~<b>{fmt_amount(std_q['toAmount'])}</b> (⏱ {cur_eta})\n"
                f"• Alternative <b>{alt_label}</b>: ~<b>{fmt_amount(alt_q['toAmount'])}</b> (⏱ {alt_eta})\n"
                f"• Difference: <code>{sign}{fmt_amount(diff_get)} {ASSETS[get_label]['ticker'].upper()}</code>"
            )
        except Exception:
            return ""

    give_siblings = sibling_networks_for_asset(give_label)
    if give_siblings and calc_mode == "reverse":
        alt_give = give_siblings[0]
        try:
            raw_alt = cn_estimate_quote(
                alt_give,
                get_label,
                state["target_amount"],
                flow="standard",
                calc_mode="reverse",
                active=std_q.get("partnerVIP", False),
            )
            alt_q = raw_alt
            diff_give = alt_q["fromAmount"] - std_q["fromAmount"]
            sign = "+" if diff_give >= 0 else ""
            return (
                f"\n\n🌐 <b>Compare sending networks ({ASSETS[give_label]['ticker'].upper()}):</b>\n"
                f"• Current <b>{give_label}</b>: ~<b>{fmt_amount(std_q['fromAmount'])}</b> (⏱ {get_asset_eta(give_label)})\n"
                f"• Alternative <b>{alt_give}</b>: ~<b>{fmt_amount(alt_q['fromAmount'])}</b> (⏱ {get_asset_eta(alt_give)})\n"
                f"• Difference in amount to send: <code>{sign}{fmt_amount(diff_give)} {ASSETS[give_label]['ticker'].upper()}</code>"
            )
        except Exception:
            return ""

    return ""


def render_flow_comparison_text(state):
    give_label = state["give"]
    get_label = state["get"]
    calc_mode = state.get("calc_mode", "direct")
    quotes = state.get("quotes", {})
    std_q = quotes.get("standard")
    fix_q = quotes.get("fixed-rate")
    pair_eta = format_pair_eta(give_label, get_label)

    header_sub = (
        f"• Target amount: <b>{fmt_amount(state['target_amount'])} {get_label}</b> → calculated in <b>{give_label}</b>"
        if calc_mode == "reverse"
        else f"• You send: <b>{fmt_amount(state['amount_give'])} {give_label}</b> → <b>{get_label}</b>"
    )
    lines = [
        "<b>Compare rate types</b>",
        "━━━━━━━━━━━━━━",
        header_sub,
        f"• ⏱ Estimated time: <b>{pair_eta}</b>",
    ]

    if std_q is not None:
        std_give, std_get = std_q["fromAmount"], std_q["toAmount"]
        std_fee_line = _format_fee_line(std_q.get("feeAmount", 0), calc_mode, give_label, get_label)
        lines.append(
            f"\n⚡ <b>Standard (floating):</b> send ~<b>{fmt_amount(std_give)} {give_label}</b> → "
            f"receive ~<b>{fmt_amount(std_get)} {get_label}</b> (rate ≈ {fmt_unit_rate(std_give, std_get)} {get_label})\n"
            f"{std_fee_line}\n"
            "<i>The rate may change before network confirmation. In “Receive exactly X” mode, the amount to send is based on the current rate.</i>"
        )
    else:
        lines.append("\n⚡ <b>Standard:</b> unavailable for this calculation.")

    if fix_q is not None:
        fix_give, fix_get = fix_q["fromAmount"], fix_q["toAmount"]
        fix_fee_line = _format_fee_line(fix_q.get("feeAmount", 0), calc_mode, give_label, get_label)
        valid_note = (
            f" Rate locked until <code>{html.escape(str(fix_q['validUntil']))}</code>."
            if fix_q.get("validUntil")
            else ""
        )
        lines.append(
            f"\n🔒 <b>Fixed-rate:</b> send <b>{fmt_amount(fix_give)} {give_label}</b> → "
            f"receive <b>{fmt_amount(fix_get)} {get_label}</b> (rate {fmt_unit_rate(fix_give, fix_get)} {get_label})\n"
            f"{fix_fee_line}\n"
            f"<i>The rate is locked for a limited deposit window. If you miss it, the order may be marked expired.{valid_note}</i>"
        )
    else:
        fix_err = html.escape(state.get("fixed_error") or "not supported for this pair or amount")
        lines.append(f"\n🔒 <b>Fixed-rate:</b> unavailable ({fix_err}).")

    if std_q is not None and fix_q is not None:
        diff_give = fix_q["fromAmount"] - std_q["fromAmount"]
        pct = (diff_give / std_q["fromAmount"] * 100) if std_q["fromAmount"] else 0
        sign = "+" if diff_give >= 0 else ""
        lines.append(
            f"\n📊 <b>Difference in amount to send (Fixed vs Standard):</b> "
            f"<code>{sign}{fmt_amount(diff_give)} {give_label}</code> ({sign}{pct:.2f}%)"
        )

    net_block = _build_network_comparison_block(state)
    if net_block:
        lines.append(net_block)

    lines.append("\nChoose a rate type below:")
    return "\n".join(lines)


def render_wallet_step_text(state, user_id):
    give_label, get_label = state["give"], state["get"]
    dst_net = ASSETS[get_label]["net_name"]
    flow = state.get("flow", "standard")
    calc_mode = state.get("calc_mode", "direct")
    flow_title = FLOW_LABELS.get(flow, flow)
    unit_rate = fmt_unit_rate(state["amount_give"], state["amount_get"])
    fee_line = _format_fee_line(state.get("service_fee", 0), calc_mode, give_label, get_label)
    pair_eta = format_pair_eta(give_label, get_label)
    note = NETWORK_NOTES.get(get_label)
    note_line = f"\n⚠️ <i>{note}</i>" if note else ""
    memo_warn = (
        "\n🏷 <i>Important: for <b>TON</b> and <b>XRP</b> an exchange or shared account often requires a Memo / Destination Tag. Enter it or skip it in the next step.</i>"
        if get_label in MEMO_REQUIRED_ASSETS
        else ""
    )
    entry = db.get_wallet_entry(user_id, get_label)
    saved_hint = ""
    if entry and entry.get("address"):
        tag_txt = (
            f" — label: <b>{html.escape(entry['label_name'])}</b>" if entry.get("label_name") else " — no label"
        )
        saved_dt = (
            f", saved <code>{html.escape(entry['updated_at'])}</code>" if entry.get("updated_at") else ""
        )
        saved_hint = f"\n📌 Saved address found{tag_txt}{saved_dt}. Use the button below to select it."
    approx_give, approx_get = _approx_flags(flow, calc_mode)
    return (
        "<b>Step 4 of 4 — Receiving address</b>\n"
        "━━━━━━━━━━━━━━\n"
        f"• Rate type: <b>{flow_title}</b>\n"
        f"• To send: {approx_give}<b>{fmt_amount(state['amount_give'])} {give_label}</b>\n"
        f"• To receive: {approx_get}<b>{fmt_amount(state['amount_get'])} {get_label}</b>\n"
        f"{fee_line}\n"
        f"• ⏱ Estimated time: <b>{pair_eta}</b>\n"
        f"• Estimated rate: 1 {give_label} ≈ <b>{unit_rate} {get_label}</b>\n"
        f"• Receiving network: <b>{dst_net}</b>{note_line}{memo_warn}{saved_hint}\n\n"
        f"Send your <b>{get_label}</b> wallet address for the payout:"
    )


def render_saved_wallet_network_warning_text(get_label, entry):
    dst_net = ASSETS.get(get_label, {}).get("net_name", get_label)
    label_txt = f"<b>{html.escape(entry['label_name'])}</b>" if entry.get("label_name") else "<i>not set</i>"
    saved_at = (
        f"<code>{html.escape(entry['updated_at'])}</code>" if entry.get("updated_at") else "<i>not specified</i>"
    )
    siblings = sibling_networks_for_asset(get_label)
    alt_note = ""
    if siblings:
        alt_joined = ", ".join(f"<b>{html.escape(s)}</b>" for s in siblings)
        alt_note = f"\n• Other networks for this asset: {alt_joined}"
    net_note = NETWORK_NOTES.get(get_label)
    net_line = f"\n• Network requirement: {net_note}" if net_note else ""
    return (
        "⚠️ <b>Check saved address network (new session)</b>\n"
        "━━━━━━━━━━━━━━\n"
        f"• Selected asset and network: <b>{html.escape(get_label)}</b> (<b>{html.escape(dst_net)}</b>)\n"
        f"• Address: <code>{html.escape(entry['address'])}</code>\n"
        f"• Wallet label: {label_txt}\n"
        f"• Date saved: {saved_at}{alt_note}{net_line}\n\n"
        "Make sure the address belongs to the selected receiving network and has not been used on another network."
    )


def render_memo_step_text(state):
    get_label = state["get"]
    dst_net = ASSETS[get_label]["net_name"]
    tag_name = "Destination Tag" if ASSETS.get(get_label, {}).get("network") == "xrp" else "Memo / Comment"
    return (
        f"<b>Verify {tag_name} for {get_label}</b>\n"
        "━━━━━━━━━━━━━━\n"
        f"• Receiving network: <b>{dst_net}</b>\n"
        f"• Receiving address: <code>{html.escape(state['wallet'])}</code>\n\n"
        f"⚠️ If sending to an exchange or shared account, provide the <b>{tag_name}</b> in a message. "
        "If sending to your own self-custody wallet without a tag, tap <b>“No Memo / Tag”</b>."
    )


def render_confirm_text(state):
    give_label, get_label = state["give"], state["get"]
    src_net, dst_net = ASSETS[give_label]["net_name"], ASSETS[get_label]["net_name"]
    flow = state.get("flow", "standard")
    calc_mode = state.get("calc_mode", "direct")
    flow_title = FLOW_LABELS.get(flow, flow)
    unit_rate = fmt_unit_rate(state["amount_give"], state["amount_get"])
    fee_line = _format_fee_line(state.get("service_fee", 0), calc_mode, give_label, get_label)
    pair_eta = format_pair_eta(give_label, get_label)
    approx_give, approx_get = _approx_flags(flow, calc_mode)
    memo_tag = (state.get("memo_tag") or "").strip()
    memo_line = f"\n• Memo / Tag: <code>{html.escape(memo_tag)}</code>" if memo_tag else ""
    flow_risk_line = (
        "\n<i>With Standard, the final amount may vary slightly due to rate changes and network fees.</i>"
        if flow == "standard"
        else "\n<i>With Fixed-rate, send the transfer within the deposit window or the rate lock may expire.</i>"
    )
    return (
        "<b>Confirm order</b>\n"
        "━━━━━━━━━━━━━━\n"
        f"• Mode: <b>{flow_title}</b>\n"
        f"• You send: {approx_give}<b>{fmt_amount(state['amount_give'])} {give_label}</b> ({src_net})\n"
        f"• You receive: {approx_get}<b>{fmt_amount(state['amount_get'])} {get_label}</b> ({dst_net})\n"
        f"{fee_line}\n"
        f"• ⏱ Estimated time: <b>{pair_eta}</b>\n"
        f"• Estimated rate: 1 {give_label} ≈ <b>{unit_rate} {get_label}</b>\n"
        f"• Receiving wallet:\n<code>{html.escape(state['wallet'])}</code>{memo_line}{flow_risk_line}\n\n"
        f"Quote valid until {state.get('rate_expires_at', '—')} UTC. Check the network, address and tag. Create order?"
    )


def render_order_card_text(item, title="Tynex order"):
    o = public_order(item, can_exchange(item["user_id"]))
    esc = html.escape
    lines = [
        f"<b>{esc(title)}</b> · <code>{esc(o['id'])}</code>",
        esc(o["label"]),
        f"Order: {fmt_amount(o['amount_give'])} {esc(o['give'])} → {fmt_amount(o['amount_get'])} {esc(o['get'])}",
    ]
    if o["actual_in"] or o["actual_out"]:
        lines.append(f"Reported amounts: {o['actual_in'] or '—'} → {o['actual_out'] or '—'}")
    if o["can_pay"]:
        lines.append(
            f"Deposit network: <b>{esc(ASSETS[o['give']]['net_name'])}</b>\nSend exactly {fmt_amount(o['amount_give'])} {esc(o['give'])} once.\n<code>{esc(o['payin'])}</code>"
        )
        if o["payin_extra_id"]:
            lines.append(f"⚠️ Required deposit Memo/Tag: <code>{esc(o['payin_extra_id'])}</code>")
        if o["deposit_until"]:
            lines.append("Deposit deadline: " + esc(o["deposit_until"]))
        lines.append("Allow for the sending fee. If you have already sent funds, do not pay again.")
    elif o["status"] in ("new", "waiting"):
        lines.append("Do not send funds. Check the deadline, registration and status in your account.")
    if o["stale"]:
        lines.append("The latest information may be out of date.")
    for key in ("payin_hash", "payout_hash", "refund_hash"):
        if o[key]:
            lines.append(key + " <code>" + esc(o[key]) + "</code>")
    if o["issue_label"] or o["payin_extra_id"] or (o["give"] in MEMO_REQUIRED_ASSETS and o["status"] != "finished") or o["status"] in ("refunded", "failed", "expired", "hold", "refunding", "rejected", "cancelled"):
        lines.append(o["issue_label"] + "\n" + HELP)
    lines.append(f'<a href="{SUPPORT_URL}">Exchange provider support</a>')
    return "\n".join(lines)


def send_card(item):
    uid = item["user_id"]
    text = render_order_card_text(item)
    kb = order_action_keyboard(item["id"])
    if public_order(item, can_exchange(uid))["can_pay"] and not item["payin_extra_id"] and len(text) < 850:
        photo = build_qr_photo(item["payin"])
        if photo:
            return bot.send_photo(int(uid), photo, caption=text, parse_mode="HTML", reply_markup=kb)
    return bot.send_message(int(uid), text, parse_mode="HTML", reply_markup=kb, disable_web_page_preview=True)


def _lookup_and_render_order(chat_id, user_id, raw_order_id):
    try:
        send_card(sync_order(str(user_id), str(raw_order_id).strip()))
    except Problem as e:
        bot.send_message(chat_id, str(e))


def _advance_after_wallet(user_id, chat_id, state, message_id=None):
    state["wallet"] = state["wallet"].strip()
    if state["get"] in MEMO_REQUIRED_ASSETS:
        state["step"] = "enter_memo_tag"
        set_user_state(user_id, state)
        text, kb = render_memo_step_text(state), memo_step_keyboard()
    else:
        state["memo_tag"] = ""
        state["nonce"] = secrets.token_hex(12)
        state["step"] = "confirm"
        set_user_state(user_id, state)
        text, kb = render_confirm_text(state), confirm_keyboard(state)

    if message_id is not None:
        safe_edit_message(chat_id=chat_id, message_id=message_id, text=text, parse_mode="HTML", reply_markup=kb)
    else:
        bot.send_message(chat_id, text, parse_mode="HTML", reply_markup=kb)


def process_amount_value(chat_id, user_id, amount, reply_to_msg=None):
    if not can_exchange(user_id):
        pop_user_state(user_id)
        registration_prompt(user_id)
        return False
    with state_lock:
        draft = user_state.get(user_id)
        if _is_draft_expired(draft) or draft.get("step") != "enter_amount":
            return False
        state = _strip_internal_state_fields(draft)
    if not state.get("give") or not state.get("get"):
        return False
    quotes = {}
    errors = {}
    for flow in FLOW_LABELS:
        try:
            quotes[flow] = make_quote(
                user_id, state["give"], state["get"], fmt_amount(amount), flow, state.get("calc_mode", "direct")
            )
        except Problem as e:
            errors[flow] = str(e)
    if not quotes:
        with state_lock:
            if user_state.get(user_id) is not draft:
                return False
        bot.send_message(chat_id, "\n".join(k + ": " + v for k, v in errors.items()))
        return False
    q = next(iter(quotes.values()))
    state.update(
        step="choose_flow",
        target_amount=amount,
        amount_give=q["fromAmount"],
        amount_get=q["toAmount"],
        quotes=quotes,
        fixed_error=errors.get("fixed-rate"),
    )
    comparison = render_flow_comparison_text(state)
    if not set_user_state(user_id, state, expected=draft):
        return False
    bot.send_message(chat_id, comparison, parse_mode="HTML", reply_markup=flow_choice_keyboard(quotes))
    return True


def registration_prompt(uid,section="register"):
    kb = types.InlineKeyboardMarkup()
    kb.add(types.InlineKeyboardButton("Register in the Mini App", web_app=types.WebAppInfo(url=section_link(section))))
    bot.send_message(int(uid), REGISTER + "\nVerify your number in chat — /phone", reply_markup=kb)


def start_phone_check(uid):
    if can_exchange(uid):
        return bot.send_message(uid, "Registration already confirmed.", reply_markup=main_menu_keyboard())
    kb = types.ReplyKeyboardMarkup(resize_keyboard=True, one_time_keyboard=True)
    kb.add(types.KeyboardButton("Share my number", request_contact=True))
    kb.row("Cancel")
    set_user_state(uid, {"step": "verify_phone", "until": time.monotonic() + 300})
    return bot.send_message(uid, "Use the button below to send your contact within 5 minutes. "
                            "We store the verification result, time and a protected identifier for matching your number.", reply_markup=kb)


def finish_phone_check(message):
    uid = message.from_user.id
    contact = message.contact
    raw = getattr(contact, "phone_number", "") or ""
    valid = (getattr(contact, "user_id", None) == uid
             and not getattr(message, "forward_origin", None)
             and not getattr(message, "forward_date", None)
             and re.fullmatch(r"\+?[1-9][0-9]{7,14}", raw))
    try:
        valid = valid and phonenumbers.is_valid_number(phonenumbers.parse("+" + raw.lstrip("+"), None))
    except phonenumbers.NumberParseException:
        valid = False
    if not valid:
        return bot.send_message(uid, "Share your own contact using the Telegram button. To cancel, send /cancel.")
    with state_lock:
        state = user_state.get(uid) or {}
        active = state.get("step") == "verify_phone" and state["until"] > time.monotonic()
        if active:
            user_state.pop(uid, None)
    if not active:
        return bot.send_message(uid, "Request inactive. To try again, send /phone.")
    with tx() as c:
        if db_blocked_in(c,uid):
            return
        c.execute("INSERT OR IGNORE INTO telegram_phone_checks VALUES(?,?)", (str(uid), now_str()))
        track_registration(c,uid,phone=contact_key("+"+raw.lstrip("+")))
    return bot.send_message(uid, "Phone verified. You can now swap.", reply_markup=main_menu_keyboard())


def private(actor, chat):
    return actor and chat and chat.type == "private" and actor.id == chat.id and not actor.is_bot


SAFE_CALLBACKS = {"quick_orders", "find_order_by_id", "cancel_swap", "cancel_wallet_edit", "export_orders_json"}
SAFE_PREFIXES = ("refresh_order:", "orders_filter:", "support_order:")
SWAP_MESSAGES = {"🔄 Swap", "📊 Rates", "👛 Wallets"}

# Accept reply keyboards sent before the English localization.
_LEGACY_BUTTONS = {
    "📱 Открыть приложение Tynex": "📱 Open Tynex app",
    "🔄 Обменять": "🔄 Swap",
    "📊 Курсы": "📊 Rates",
    "🧾 Мои заявки": "🧾 My orders",
    "👛 Кошельки": "👛 Wallets",
    "💬 Поддержка": "💬 Support",
    "ℹ️ О Tynex": "ℹ️ About Tynex",
    "Отмена": "Cancel",
}


@bot.message_handler(
    func=lambda m: True,
    content_types=[
        "text",
        "contact",
        "web_app_data",
        "invoice",
        "successful_payment",
        "photo",
        "document",
        "video",
        "audio",
        "voice",
        "sticker", "animation", "video_note", "location", "venue", "poll", "dice", "game", "story",
        "passport_data","connected_website","giveaway","gift","unique_gift","widget",
    ],
)
def private_gate(message):
    if not private(message.from_user, message.chat):
        return
    uid = message.from_user.id
    if not accept_chat(uid):
        return
    with db._lock:
        deleted = account_deleted(db._conn, uid)
    if db_is_blocked(uid) and str(uid) not in ADMIN_IDS:
        pop_user_state(uid)
        return bot.send_message(uid, "Access restricted.")
    entry = (message.text or "").strip()
    if looks_private(entry):
        return bot.send_message(uid,"Remove private keys and recovery phrases.")
    opens_app = (re.fullmatch(r"/(?:app|register)(?:@\w+)?", entry, re.I)
                 or _LEGACY_BUTTONS.get(entry, entry) in ("📱 Open Tynex app", "Open Tynex app"))
    if deleted:
        if opens_app or re.fullmatch(r"/start(?:@\w+)?(?:\s+.*)?", entry, re.I):
            pop_user_state(uid)
            return cmd_app(message)
        return bot.send_message(uid, "Account deactivated. Open /app to restore access.")
    invite = re.fullmatch(r"/start(?:@\w+)?\s+ref_([A-Za-z0-9_-]{16})", (message.text or "").strip())
    touch(uid,getattr(message.from_user,"username",""),invite[1] if invite else None)
    if message.content_type in ("photo","video","animation","sticker"):
        return on_unsupported_media(message)
    command = entry.split(maxsplit=1)[0].split("@")[0] if entry else ""
    recognized = (opens_app or _LEGACY_BUTTONS.get(entry,entry) in SWAP_MESSAGES
                  or _LEGACY_BUTTONS.get(entry,entry) in ("🧾 My orders","💬 Support","ℹ️ About Tynex","Cancel")
                  or command in {"/start","/help","/invite","/order","/cancel","/cancel_aml","/phone",
                                 "/subscribe","/unsubscribe","/vip","/admin","/reply","/analytics",
                                 "/broadcast","/block","/unblock","/vip_grant","/vip_info","/vip_approve","/vip_revoke"})
    if recognized and os.getenv("TYNEX_MESSAGE_REACTIONS","1") == "1":
        try:
            bot.set_message_reaction(uid, message.message_id, [types.ReactionTypeEmoji(emoji="🫡")])
        except Exception:
            monitor("reaction_error",uid)
    if message.text in _LEGACY_BUTTONS:
        message.text = _LEGACY_BUTTONS[message.text]
    if opens_app:
        pop_user_state(uid)
        return cmd_app(message)
    text = message.text or ""
    if text in ("/cancel", "Cancel"):
        pop_user_state(uid)
        return bot.send_message(
            uid, "Input cancelled. Existing orders are unchanged.", reply_markup=main_menu_keyboard()
        )
    if text == "/phone":
        pop_user_state(uid)
        return start_phone_check(uid)
    if message.content_type == "contact":
        return finish_phone_check(message)
    if text.strip() and text.split()[0].split("@")[0] in ("/vip","/vip_grant","/vip_info","/vip_approve","/vip_revoke"):
        return vip_command(message)
    if text == "/admin":
        set_user_state(uid, dict(step="admin_id", until=time.monotonic()+120))
        return bot.send_message(uid, "Enter your Telegram ID within 2 minutes. To cancel, send /cancel.")
    if text and not text.startswith("/") and (get_user_state(uid) or {}).get("step") == "admin_id":
        state = pop_user_state(uid) or {}
        if time.monotonic() >= state.get("until", 0):
            return bot.send_message(uid, "Time expired. Retry /admin.")
        if str(uid) != TYNEX_OWNER_ID or text.strip() != str(uid):
            return bot.send_message(uid, "⚠️ Access denied. Incorrect ID or account. Retry /admin.")
        ticket = secrets.token_urlsafe(32)
        with _entry_lock:
            _entry.clear()
            _entry.update(ticket=ticket, until=time.monotonic()+120)
        link = WEBAPP_URL.split("#", 1)[0]
        link += ("&" if "?" in link else "?") + "control_ticket=" + ticket
        kb = types.InlineKeyboardMarkup()
        kb.add(types.InlineKeyboardButton("Control center", web_app=types.WebAppInfo(url=link)))
        return bot.send_message(uid, "This single-use button expires in 2 minutes.", reply_markup=kb)
    if text in ("🧾 My orders", "💬 Support", "ℹ️ About Tynex"):
        pop_user_state(uid)
    step = (get_user_state(uid) or {}).get("step")
    if (
        text in SWAP_MESSAGES
        or message.content_type in ("web_app_data", "invoice", "successful_payment")
        or (step and step not in ("support_message", "lookup_order_id") and not text.startswith("/"))
    ):
        if not can_exchange(uid):
            pop_user_state(uid)
            return registration_prompt(uid)
    if (text=="👛 Wallets" or step in ("enter_book_wallet_addr","set_wallet_label")) and (rules().get("pause_wallets") or rules().get("maintenance")):
        return bot.send_message(uid,"This section is under maintenance.")
    if text in SWAP_MESSAGES or text.startswith("/"):
        pop_user_state(uid)
    try:
        throttle(("chat", uid), 40)
    except Problem:
        return bot.send_message(uid, "Too many messages. Try again in a minute.")

    return ContinueHandling()


@bot.callback_query_handler(func=lambda call: True)
def private_callback(call):
    if not private(call.from_user, getattr(call.message, "chat", None)) or not isinstance(call.data, str):
        return
    uid = call.from_user.id
    with db._lock:
        deleted = account_deleted(db._conn, uid)
    if deleted:
        return bot.answer_callback_query(call.id, "Account deactivated.")
    if db_is_blocked(uid) and str(uid) not in ADMIN_IDS:
        pop_user_state(uid)
        return bot.answer_callback_query(call.id, "Access restricted.")
    touch(uid)
    try:
        throttle(("callback", uid), 60)
    except Problem as e:
        return bot.answer_callback_query(call.id, str(e))
    action, _, value = call.data.partition(":")
    if (
        action in ("give", "get", "pick_wallet_asset", "edit_wallet_addr", "edit_wallet_label", "del_wallet")
        and value not in ASSETS
        and not (action == "del_wallet" and value == "__ALL__")
    ):
        return bot.answer_callback_query(call.id, "Check the asset.")
    cfg=rules()
    if (cfg.get("pause_wallets") or cfg.get("maintenance")) and "wallet" in action and action not in ("back_to_wallet","cancel_wallet_edit"):
        return bot.answer_callback_query(call.id,"Section under maintenance.")
    if (cfg.get("pause_favorites") or cfg.get("maintenance")) and "fav" in action:
        return bot.answer_callback_query(call.id,"Section under maintenance.")
    st = get_user_state(uid) or {}
    if action == "get" and value == st.get("give"):
        return bot.answer_callback_query(call.id, "Choose another asset.")
    if call.data not in SAFE_CALLBACKS and not call.data.startswith(SAFE_PREFIXES) and not can_exchange(uid):
        pop_user_state(uid)
        bot.answer_callback_query(call.id, "Registration is required to swap.")
        return registration_prompt(uid)
    if action.startswith("quick_") or action in ("orders_filter", "add_wallet_start", "del_wallet", "export_orders_json"):
        pop_user_state(uid)
    required = {
        "back_to_give": "choose_get",
        "back_to_get": "enter_amount",
        "back_to_amount": "choose_flow",
        "back_to_flow": "enter_wallet",
        "give": "choose_give",
        "get": "choose_get",
        "toggle_calc_mode": "enter_amount",
        "reverse_pair": "enter_amount",
        "use_saved_wallet": "enter_wallet",
        "confirm_saved_wallet": "confirm_saved_wallet_network",
        "skip_memo_tag": "enter_memo_tag",
        "choose_flow": "choose_flow",
        "preset_amt": "enter_amount",
    }
    if action in ("cat", "search_asset"):
        required[action] = "choose_" + value.partition(":")[0]
    if action in required and st.get("step") != required[action]:
        return bot.answer_callback_query(call.id, "Button expired.")
    if action == "back_to_wallet" and (
        st.get("step") not in ("enter_memo_tag", "confirm_saved_wallet_network", "confirm") or not st.get("quote_id")
    ):
        return bot.answer_callback_query(call.id, "Refresh the rate first.")
    return ContinueHandling()


@bot.message_handler(commands=["cancel_aml"])
def cancel_aml_chat(message):
    case = message.text.partition(" ")[2].strip()
    if not re.fullmatch(r"[1-9][0-9]{0,16}", case):
        return bot.reply_to(message, "Usage /cancel_aml 123")
    try:
        cancel_pending(message.from_user.id, int(case))
        bot.reply_to(message, "Review request cancelled. Do not send funds.")
    except Problem as e:
        bot.reply_to(message, str(e))


@bot.message_handler(commands=["subscribe", "unsubscribe"])
def marketing_choice(message):
    yes = message.text.split()[0].split("@")[0] == "/subscribe"
    with tx() as c:
        c.execute("UPDATE accounts SET promo_opt_in=? WHERE user_id=?", (int(yes), str(message.from_user.id)))
    bot.reply_to(message, "Subscribed. VIP disables ads." if yes else "Unsubscribed from broadcasts.")


@bot.message_handler(commands=["broadcast"])
def broadcast(message):
    if str(message.from_user.id) not in ADMIN_IDS:
        return
    _, _, text = message.text.partition(" ")
    if not 1 <= len(text) <= 1000:
        return bot.reply_to(message, "/broadcast text up to 1,000 characters")
    with tx() as c:
        for r in c.execute("SELECT * FROM accounts WHERE promo_opt_in=1").fetchall():
            if not vip(r)["hide_bot_ads"]:
                queue(
                    c,
                    r["user_id"],
                    f"promo:{message.chat.id}:{message.message_id}:{r['user_id']}",
                    "promo",
                    data={"text": text},
                )
    bot.reply_to(message, "Broadcast queued for subscribers.")


@bot.message_handler(commands=["help"])
def cmd_help(message):
    bot.send_message(
        message.chat.id,
        "<b>Tynex help and features</b>\n"
        "• /invite — invite friends and see how many registered\n"
        "━━━━━━━━━━━━━━\n"
        "<b>1. How to swap (4 steps):</b>\n"
        "• Select the sending asset and network (categories: <i>Popular</i>, <i>Stablecoins</i>, <i>EVM networks</i>, <i>All</i>)\n"
        "• Select the receiving asset and network or repeat your last pair\n"
        "• Enter an amount or choose a preset. Choose <b>“Send exactly X”</b> or <b>“Receive exactly X”</b>. You can also reverse the pair.\n"
        "• Compare <b>Standard</b> (floating rate) and <b>Fixed-rate</b> (locked rate) and check alternative networks\n"
        "• Enter a wallet address (format validation and saved addresses available) and, if required, a <b>Memo / Destination Tag</b> for TON, XLM and XRP\n\n"
        "<b>2. After you create an order:</b>\n"
        "• You get a deposit address and a <b>QR code</b> (only for addresses without a tag)\n"
        "• The bot monitors active orders in the background (<code>waiting</code> → <code>confirming</code> → <code>exchanging</code> → <code>sending</code> → <code>finished</code>) and tracks refunds\n\n"
        "<b>3. Commands and sections:</b>\n"
        "• <code>/start</code> — main menu and reset draft\n"
        "• <code>/order &lt;ID&gt;</code> — check order status instantly\n"
        "• <code>/app</code> — open the Mini App (requires <code>TYNEX_WEBAPP_URL</code>)\n"
        "• <b>👛 Wallets</b> — store addresses and custom labels in SQLite",
        parse_mode="HTML",
        reply_markup=main_menu_keyboard(),
    )


@bot.message_handler(commands=["invite"])
def invite_link(message):
    uid = str(message.from_user.id)
    if not can_exchange(uid):
        return registration_prompt(int(uid))
    with tx() as c:
        c.execute("INSERT OR IGNORE INTO invite_codes VALUES(?,?)",(uid,secrets.token_urlsafe(12)))
        code = c.execute("SELECT code FROM invite_codes WHERE uid=?",(uid,)).fetchone()[0]
        total, registered = c.execute("""SELECT count(*), count(nullif(d.registered,''))
            FROM referrals r LEFT JOIN directory d ON d.uid=r.uid WHERE r.inviter=?""",(uid,)).fetchone()
    try:
        username = bot.get_me().username
    except Exception:
        return bot.reply_to(message,"Could not get your link. Try /invite again later.")
    bot.send_message(int(uid), f"Your referral link for new users\nhttps://t.me/{username}?start=ref_{code}\n\n"
                     f"First-time bot users: {total} · Registered: {registered}",
                     disable_web_page_preview=True)


@bot.message_handler(commands=["start"])
def cmd_start(message):
    uid = message.from_user.id
    pop_user_state(uid)
    cfg = rules()
    if cfg.get("maintenance") or cfg.get("pause_exchange"):
        bot.send_message(uid,"Swaps paused. Existing orders are still being tracked.")
    welcome=cfg.get("welcome")
    if welcome:
        bot.send_message(uid,welcome,disable_web_page_preview=True)
    orders_cnt = one("SELECT count(*) FROM orders WHERE user_id=?", (str(uid),))[0]
    wallets_cnt = one("""SELECT (SELECT count(*) FROM saved_wallets WHERE user_id=?)
                        + (SELECT count(*) FROM wallet_extras WHERE user_id=?)""",(str(uid),str(uid)))[0]
    last_pair = get_last_valid_pair(uid)
    pair_line = (
        f"• Last pair: <b>{html.escape(last_pair[0])} → {html.escape(last_pair[1])}</b>\n"
        if last_pair
        else ""
    )
    bot.send_message(
        message.chat.id,
        "<b>Tynex — digital asset exchange</b>\n"
        "━━━━━━━━━━━━━━\n"
        "Swap crypto without holding a balance in Tynex. Calculate in either direction and compare <b>Standard</b> and <b>Fixed-rate</b>. "
        "Get QR codes for addresses without tags, save wallets and track orders automatically.\n\n"
        "<b>Your bot profile:</b>\n"
        f"• Available assets and networks: <b>{len(ASSETS)}</b>\n"
        f"• Orders in history: <b>{orders_cnt}</b>\n"
        f"• Saved wallets: <b>{wallets_cnt}</b>\n"
        f"{pair_line}\n"
        "Choose an action below or use the menu:",
        parse_mode="HTML",
        reply_markup=main_menu_keyboard(),
    )
    bot.send_message(
        message.chat.id,
        "<b>Quick start</b>",
        parse_mode="HTML",
        reply_markup=start_quick_keyboard(uid),
    )


@bot.callback_query_handler(func=lambda call: call.data == "quick_start_swap")
def on_quick_start_swap(call):
    bot.answer_callback_query(call.id)
    start_swap(SimpleNamespace(chat=call.message.chat, from_user=call.from_user))


@bot.callback_query_handler(func=lambda call: call.data == "quick_rates")
def on_quick_rates(call):
    bot.answer_callback_query(call.id)
    cmd_rates(SimpleNamespace(chat=call.message.chat, from_user=call.from_user))


@bot.callback_query_handler(func=lambda call: call.data == "quick_orders")
def on_quick_orders(call):
    bot.answer_callback_query(call.id)
    msg = SimpleNamespace(chat=call.message.chat, from_user=call.from_user)
    cmd_orders(msg)


@bot.callback_query_handler(func=lambda call: call.data == "quick_wallets")
def on_quick_wallets(call):
    bot.answer_callback_query(call.id)
    msg = SimpleNamespace(chat=call.message.chat, from_user=call.from_user)
    cmd_wallets(msg)


@bot.message_handler(commands=["order"])
def cmd_order(message):
    parts = (message.text or "").split(maxsplit=1)
    if len(parts) < 2 or not parts[1].strip():
        set_user_state(message.from_user.id, {"step": "lookup_order_id"})
        bot.send_message(
            message.chat.id,
            "<b>Check order by ID</b>\n━━━━━━━━━━━━━━\nSend the order ID in a message:",
            parse_mode="HTML",
        )
        return
    _lookup_and_render_order(message.chat.id, message.from_user.id, parts[1].strip())


@bot.callback_query_handler(func=lambda call: call.data == "find_order_by_id")
def on_find_order_by_id(call):
    set_user_state(call.from_user.id, {"step": "lookup_order_id"})
    bot.send_message(
        call.message.chat.id,
        "<b>Check order by ID</b>\n━━━━━━━━━━━━━━\nSend the order ID in a message:",
        parse_mode="HTML",
    )
    bot.answer_callback_query(call.id)


@bot.message_handler(func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "lookup_order_id")
def on_order_id_entered(message):
    pop_user_state(message.from_user.id)
    _lookup_and_render_order(message.chat.id, message.from_user.id, message.text)


@bot.message_handler(commands=["app"])
def cmd_app(message):
    link = WEBAPP_URL
    kb = types.InlineKeyboardMarkup()
    kb.add(
        types.InlineKeyboardButton(
            "📱 Open Tynex Mini App",
            web_app=types.WebAppInfo(url=link),
        )
    )
    bot.send_message(
        message.chat.id,
        "Tap below to open <b>Tynex Mini App</b>:",
        parse_mode="HTML",
        reply_markup=kb,
    )


def send_exchange_draft(uid, q, wallet, memo, confirmed):
    uid = int(uid)
    validate_destination(q["get"], wallet, memo, confirmed)
    if stale(q):
        raise Problem(EXPIRED, 409)
    draft = dict(step="confirm", give=q["give"], get=q["get"], flow=q["flow"],
                 calc_mode=q["calc_mode"], amount_give=q["fromAmount"], amount_get=q["toAmount"],
                 rate_expires_at=q["rate_expires_at"], quote_id=q["quote_id"], wallet=wallet,
                 memo_tag=memo, nonce=secrets.token_hex(12), quotes={q["flow"]:q},
                 target_amount=q["fromAmount" if q["calc_mode"] == "direct" else "toAmount"])
    with state_lock:
        current = user_state.get(uid)
        if current and not _is_draft_expired(current):
            raise Problem("Finish the current step in the bot or send /cancel.", 409)
        user_state[uid] = dict(draft, _updated_at=time.monotonic())
    try:
        bot.send_message(uid, render_confirm_text(draft), reply_markup=confirm_keyboard(draft), parse_mode="HTML")
    except Exception as exc:
        with state_lock:
            if (user_state.get(uid) or {}).get("nonce") == draft["nonce"]:
                user_state.pop(uid, None)
        raise Problem("Could not transfer the draft. Open a private chat with the bot.", 502) from exc


@api_app.post("/api/orders/draft/send")
def send_order_draft():
    uid = request.tg_user["id"]
    require_exchange(uid)
    throttle(("draft", uid), 5)
    b = body()
    if not isinstance(b.get("quote_id"), str) or b.get("network_confirmed") is not True:
        raise Problem("Check the quote and network.")
    with db._lock:
        q = fetch_quote(db._conn, uid, b["quote_id"])
        check_selection(q, b)
        if db._conn.execute("SELECT 1 FROM intents WHERE quote_id=?", (q["quote_id"],)).fetchone():
            raise Problem("Quote already used. Check your account.", 409)
    send_exchange_draft(uid, q, b.get("wallet"), b.get("memo_tag", ""), b.get("memo_confirmed"))
    return jsonify(ok=True, state="draft")


@bot.message_handler(content_types=["web_app_data"])
def on_web_app_data(message):
    # Legacy clients may request a new quote, never directly create an order.
    uid = message.from_user.id
    try:
        b = json.loads(message.web_app_data.data, parse_float=Decimal, parse_constant=invalid_constant)
        if isinstance(b, dict) and b.get("protocol_version") == 1 and b.get("provider") == "changenow_v2":
            require_exchange(uid)
            throttle(("draft", str(uid)), 5)
            give, get, flow = b.get("give"), b.get("get"), b.get("flow")
            pair_params(give, get, flow)
            memo, confirmed = b.get("memo_tag", b.get("memo", "")), b.get("memo_confirmed")
            validate_destination(get, b.get("wallet"), memo, confirmed)
            q = make_quote(uid, give, get, fmt_amount(money(b.get("requested_amount"))), flow, b.get("calc_mode"))
            return send_exchange_draft(uid, q, b["wallet"], memo, confirmed)
    except Problem as exc:
        return bot.send_message(uid, str(exc))
    except (ValueError, TypeError, ArithmeticError, AttributeError):
        pass
    # Old clients used sendData without a server-issued quote. Never execute it.
    cmd_app(message)


@bot.message_handler(func=lambda m: m.text == "📊 Rates")
def cmd_rates(message):
    samples = [
        ("BTC", "USDT (TRC20)", "0.01"),
        ("ETH", "USDT (TRC20)", "0.1"),
        ("SOL", "USDT (TRC20)", 2),
        ("TON", "USDT (TRC20)", 50),
        ("BNB", "USDT (TRC20)", 1),
        ("XRP", "USDT (TRC20)", 200),
        ("USDT (TRC20)", "BTC", 500),
    ]
    headers = [
        "<b>Current quotes · Tynex</b>\n━━━━━━━━━━━━━━\n",
        "<b>Latest rates for popular pairs</b>\n━━━━━━━━━━━━━━\n",
    ]
    lines = [random.choice(headers)]
    with db._lock:
        active = premium(db._conn, str(message.from_user.id))
    for src, dst, amt in samples:
        try:
            est = cn_estimate(src, dst, amt, flow="standard", active=active)
            eta_txt = format_pair_eta(src, dst)
            lines.append(f"• <b>{amt} {src}</b> → <b>{fmt_amount(est)} {dst}</b> <i>(⏱ {eta_txt})</i>")
        except Exception:
            lines.append(f"• {src} → {dst}: error (check service availability)")
    lines.append(
        "\n<i>Standard quotes include the current service fee. "
        "Open “🔄 Swap” to use “Receive exactly X” and compare Standard and Fixed-rate.</i>"
    )
    bot.send_message(message.chat.id, "\n".join(lines), parse_mode="HTML")


@bot.message_handler(func=lambda m: m.text == "👛 Wallets")
def cmd_wallets(message):
    text, kb = render_wallets_message(message.from_user.id)
    bot.send_message(message.chat.id, text, parse_mode="HTML", reply_markup=kb)


@bot.callback_query_handler(func=lambda call: call.data == "add_wallet_start")
def on_add_wallet_start(call):
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.add(*[types.InlineKeyboardButton(lbl, callback_data=f"pick_wallet_asset:{lbl}") for lbl in ASSETS.keys()])
    kb.add(types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_wallet_edit"))
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text="<b>Add / edit address</b>\n━━━━━━━━━━━━━━\nChoose an asset and network:",
        parse_mode="HTML",
        reply_markup=kb,
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data == "cancel_wallet_edit")
def on_cancel_wallet_edit(call):
    pop_user_state(call.from_user.id)
    text, kb = render_wallets_message(call.from_user.id)
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=text,
        parse_mode="HTML",
        reply_markup=kb,
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data.startswith("pick_wallet_asset:"))
def on_pick_wallet_asset(call):
    asset_label = call.data.split(":", 1)[1]
    if asset_label not in ASSETS:
        bot.answer_callback_query(call.id, "Asset not found.")
        return
    set_user_state(
        call.from_user.id,
        {
            "step": "enter_book_wallet_addr",
            "wallet_asset": asset_label,
        },
    )
    net_name = ASSETS[asset_label]["net_name"]
    note = NETWORK_NOTES.get(asset_label)
    note_line = f"\n⚠️ <i>{note}</i>" if note else ""
    bot.send_message(
        call.message.chat.id,
        f"<b>Address for {html.escape(asset_label)}</b> ({html.escape(net_name)})\n━━━━━━━━━━━━━━{note_line}\n\n"
        "Send the wallet address in a message:",
        parse_mode="HTML",
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data.startswith("edit_wallet_addr:"))
def on_edit_wallet_addr(call):
    asset_label = call.data.split(":", 1)[1]
    entry = db.get_wallet_entry(call.from_user.id, asset_label)
    if not entry:
        bot.answer_callback_query(call.id, "Address not found.")
        return
    set_user_state(
        call.from_user.id,
        {
            "step": "enter_book_wallet_addr",
            "wallet_asset": asset_label,
        },
    )
    bot.send_message(
        call.message.chat.id,
        f"<b>New address for {html.escape(asset_label)}</b>\n━━━━━━━━━━━━━━\n"
        f"Current: <code>{html.escape(entry['address'])}</code>\n\n"
        "Send the new address in a message:",
        parse_mode="HTML",
    )
    bot.answer_callback_query(call.id)


@bot.message_handler(func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "enter_book_wallet_addr")
def on_book_wallet_addr_entered(message):
    state = get_user_state(message.from_user.id) or {}
    asset_label = state.get("wallet_asset")
    if asset_label not in ASSETS:
        pop_user_state(message.from_user.id)
        return
    addr = (message.text or "").strip()
    ok, err_msg = validate_wallet_format(asset_label, addr)
    if not ok:
        bot.reply_to(
            message,
            f"<b>Check the address</b>\n━━━━━━━━━━━━━━\n⚠️ {err_msg}",
            parse_mode="HTML",
        )
        return
    db.upsert_wallet(message.from_user.id, asset_label, addr)
    pop_user_state(message.from_user.id)
    text, kb = render_wallets_message(message.from_user.id)
    bot.send_message(
        message.chat.id,
        f"✅ Address for <b>{html.escape(asset_label)}</b> saved.\n\n" + text,
        parse_mode="HTML",
        reply_markup=kb,
    )


@bot.callback_query_handler(func=lambda call: call.data.startswith("edit_wallet_label:"))
def on_edit_wallet_label(call):
    asset_label = call.data.split(":", 1)[1]
    entry = db.get_wallet_entry(call.from_user.id, asset_label)
    if not entry:
        bot.answer_callback_query(call.id, "Address not found.")
        return
    set_user_state(
        call.from_user.id,
        {
            "step": "set_wallet_label",
            "wallet_asset": asset_label,
        },
    )
    bot.send_message(
        call.message.chat.id,
        f"<b>Label for {html.escape(asset_label)}</b>\n━━━━━━━━━━━━━━\n"
        f"Address: <code>{html.escape(entry['address'])}</code>\n\n"
        "Enter a label (e.g., <code>Primary</code> or <code>Exchange</code>):",
        parse_mode="HTML",
    )
    bot.answer_callback_query(call.id)


@bot.message_handler(func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "set_wallet_label")
def on_wallet_label_entered(message):
    state = pop_user_state(message.from_user.id) or {}
    asset_label = state.get("wallet_asset")
    label_name = (message.text or "").strip()[:40]
    entry = db.get_wallet_entry(message.from_user.id, asset_label) if asset_label else None
    if not entry or not label_name:
        bot.send_message(message.chat.id, "Label not saved. Enter a name.", parse_mode="HTML")
        return
    db.upsert_wallet(
        message.from_user.id,
        asset_label,
        entry["address"],
        label_name=label_name,
        overwrite_label=True,
    )
    text, kb = render_wallets_message(message.from_user.id)
    bot.send_message(
        message.chat.id,
        f"Label <b>{html.escape(label_name)}</b> saved.\n\n" + text,
        parse_mode="HTML",
        reply_markup=kb,
    )


@bot.callback_query_handler(func=lambda call: call.data.startswith("del_wallet:"))
def on_delete_wallet(call):
    target = call.data.split(":", 1)[1]
    asset = None if target == "__ALL__" else target
    uid = call.from_user.id
    with db._lock:
        revision = wallet_revision(db._conn,uid,asset)
        entry = db.get_wallet_entry(uid,asset) if asset else None
    if asset and not entry:
        return bot.answer_callback_query(call.id,"Address already deleted.")
    prompt = ("Delete primary address " + html.escape(asset) + "?\n<code>" + html.escape(entry["address"]) + "</code>"
              if asset else "Delete all saved addresses, including additional ones?")
    kb = types.InlineKeyboardMarkup()
    kb.row(types.InlineKeyboardButton("Back",callback_data="cancel_wallet_edit"),
           types.InlineKeyboardButton("Delete",callback_data=f"wallet_rm:{revision}:{target}"))
    bot.answer_callback_query(call.id)
    safe_edit_message(uid,call.message.message_id,prompt,reply_markup=kb)


@bot.callback_query_handler(func=lambda call: call.data.startswith("wallet_rm:"))
def confirm_delete_wallet(call):
    revision, _, target = call.data[len("wallet_rm:"):].partition(":")
    if target not in ASSETS and target != "__ALL__":
        return bot.answer_callback_query(call.id,"Button expired.")
    try:
        db.delete_wallet(call.from_user.id,None if target=="__ALL__" else target,revision)
    except Problem as exc:
        bot.answer_callback_query(call.id,str(exc))
    else:
        bot.answer_callback_query(call.id,"Deleted")

    text, kb = render_wallets_message(call.from_user.id)
    try:
        safe_edit_message(
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            text=text,
            parse_mode="HTML",
            reply_markup=kb,
        )
    except Exception:
        pass


def _render_orders_list_payload(uid, filter_key="all", refresh_live=False):
    fkey = filter_key if filter_key in ORDER_FILTERS else "all"
    filter_title, predicate = ORDER_FILTERS[fkey]
    with db._lock:
        depth=terms(db._conn,uid)["history"]
    all_orders = db.get_user_orders(uid,limit=depth)
    filtered = (
        [o for o in all_orders if predicate(str(o.get("status") or "").lower())] if predicate else all_orders
    )

    if not all_orders:
        return (
            "<b>Your order history is empty</b>\n"
            "━━━━━━━━━━━━━━\n"
            "You have no exchanges yet. Tap <b>“🔄 Swap”</b> to create your first order.",
            None,
        )

    recent = filtered[-5:]
    if refresh_live:
        for item in recent:
            oid = item.get("id")
            if oid and oid != "—" and item.get("status") not in FINAL_STATUSES:
                try:
                    item.update(sync_order(uid, oid))
                except Exception:
                    pass
        if predicate:
            filtered = [o for o in db.get_user_orders(uid,limit=depth) if predicate(str(o.get("status") or "").lower())]
            recent = filtered[-5:]

    if not recent:
        text = (
            f"<b>My orders — filter: {html.escape(filter_title)}</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"No orders yet under “<b>{html.escape(filter_title)}</b>” (total in history: {len(all_orders)})."
        )
        return text, orders_menu_keyboard(all_orders[-1].get("id"), active_filter=fkey)

    cards = [
        f"<b>My orders • {html.escape(filter_title)}</b> (showing {len(recent)} of {len(filtered)}, total {len(all_orders)})\n━━━━━━━━━━━━━━"
    ]
    for idx, item in enumerate(reversed(recent), start=1):
        created = html.escape(str(item.get("created_at", "not specified")))
        wallet = html.escape(str(item.get("wallet", "—")))
        oid = html.escape(str(item.get("id", "—")))
        st_code = str(item.get("status", "unknown"))
        status_text = html.escape(describe_status(st_code))
        flow_title = FLOW_LABELS.get(item.get("flow", "standard"), item.get("flow", "standard"))
        fee_line = _format_fee_line(
            item.get("service_fee", 0),
            item.get("calc_mode", "direct"),
            item.get("give", ""),
            item.get("get", ""),
        )
        memo_tag = str(item.get("memo_tag") or "").strip()
        memo_line = f"\n• Memo / Tag: <code>{html.escape(memo_tag)}</code>" if memo_tag else ""
        stale_line = (
            f"\n• Note: <i>awaiting deposit for over {STALE_WAITING_HOURS} h.</i>"
            if is_stale_waiting_order(item)
            else ""
        )
        cards.append(
            f"{status_icon(st_code)} <b>Order #{idx} • ID:</b> <code>{oid}</code>\n"
            f"• Mode: <b>{flow_title}</b>\n"
            f"• You send: <b>{fmt_amount(item.get('amount_give'))} {item.get('give')}</b>\n"
            f"• You receive: <b>{fmt_amount(item.get('amount_get'))} {item.get('get')}</b>\n"
            f"{fee_line}{memo_line}\n"
            f"• Status: <b>{status_text}</b>{stale_line}\n"
            f"• Receiving wallet: <code>{wallet}</code>\n"
            f"• Created: <code>{created}</code>"
        )

    last_id = filtered[-1].get("id") if filtered else all_orders[-1].get("id")
    return "\n\n".join(cards), orders_menu_keyboard(last_id, active_filter=fkey)


@bot.message_handler(func=lambda m: m.text == "🧾 My orders")
def cmd_orders(message):
    uid = str(message.from_user.id)
    text, kb = _render_orders_list_payload(uid, filter_key="all", refresh_live=True)
    bot.send_message(message.chat.id, text, parse_mode="HTML", reply_markup=kb)


@bot.callback_query_handler(func=lambda call: call.data.startswith("orders_filter:"))
def on_orders_filter(call):
    fkey = call.data.split(":", 1)[1]
    if fkey not in ORDER_FILTERS:
        bot.answer_callback_query(call.id, "Unknown filter.")
        return
    uid = str(call.from_user.id)
    text, kb = _render_orders_list_payload(uid, filter_key=fkey, refresh_live=False)
    if kb is None:
        bot.answer_callback_query(call.id, "Your order history is empty.")
        return
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=text,
        parse_mode="HTML",
        reply_markup=kb,
    )
    bot.answer_callback_query(call.id, f"Filter: {ORDER_FILTERS[fkey][0]}")


@bot.message_handler(func=lambda m: m.text == "💬 Support")
def cmd_support(message):
    if not TYNEX_SUPPORT_CHAT_ID:
        bot.send_message(message.chat.id, "Support is not connected yet. Try again later.")
        return
    orders = db.get_user_orders(str(message.from_user.id), limit=5)
    kb = types.InlineKeyboardMarkup(row_width=1)
    kb.add(types.InlineKeyboardButton("No linked order", callback_data="support_order:none"))
    for item in reversed(orders):
        oid = str(item.get("id") or "")
        if oid:
            label = f"{item.get('give')} → {item.get('get')} • {oid[:12]}"
            kb.add(types.InlineKeyboardButton(label[:60], callback_data=f"support_order:{oid}"))
    bot.send_message(
        message.chat.id,
        "<b>Tynex Support</b>\n━━━━━━━━━━━━━━\nChoose an order or continue without one. Then describe your issue. An agent will reply in this chat.",
        parse_mode="HTML",
        reply_markup=kb,
    )


@bot.callback_query_handler(func=lambda call: call.data.startswith("support_order:"))
def on_support_order_selected(call):
    order_id = call.data.split(":", 1)[1]
    if order_id != "none" and not db.get_order(call.from_user.id, order_id):
        bot.answer_callback_query(call.id, "Order not found in your account.", show_alert=True)
        return
    set_user_state(
        call.from_user.id, {"step": "support_message", "support_order_id": "" if order_id == "none" else order_id}
    )
    bot.answer_callback_query(call.id, "Selection saved")
    bot.send_message(
        call.message.chat.id, "Describe your issue in one text message (5 to 2,000 characters). Do not send photos, personal data or keys. To cancel, send /cancel."
    )


@bot.message_handler(content_types=["text"],func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "support_message")
def on_support_message_entered(message):
    text = (message.text or "").strip()
    if looks_private(text):
        return bot.send_message(message.chat.id,"Remove private keys and recovery phrases.")
    if text == "/cancel":
        pop_user_state(message.from_user.id)
        bot.send_message(message.chat.id, "Request cancelled.", reply_markup=main_menu_keyboard())
        return
    if len(text) < 5 or len(text) > 2000:
        bot.send_message(message.chat.id, "Describe the issue in 5 to 2,000 characters.")
        return
    state = pop_user_state(message.from_user.id) or {}
    if not TYNEX_SUPPORT_CHAT_ID:
        bot.send_message(message.chat.id, "Support is temporarily unavailable. The administrator has not set up the chat yet.")
        return
    order_id = str(state.get("support_order_id") or "")
    if order_id and not db.get_order(message.from_user.id,order_id):
        return bot.send_message(message.chat.id,"Check the order number.")
    ticket_id = db_create_ticket(str(message.from_user.id), message.chat.id, order_id, text)
    admin_text = ("[VIP] " if one("SELECT priority FROM support_tickets WHERE ticket_id=?",(ticket_id,))[0] else "") + (
        "<b>New Tynex support ticket</b>\n━━━━━━━━━━━━━━\n"
        f"• Ticket: <code>#{ticket_id}</code>\n• User: <code>{message.from_user.id}</code>\n"
        f"• Order: <code>{html.escape(order_id or 'not specified')}</code>\n\n{html.escape(text)}\n\n"
        f"Reply: <code>/reply {ticket_id} reply text</code>"
    )
    try:
        bot.send_message(int(TYNEX_SUPPORT_CHAT_ID), admin_text, parse_mode="HTML")
        bot.send_message(
            message.chat.id,
            f"✅ Request #{ticket_id} sent to support. You will receive a reply here.",
            reply_markup=main_menu_keyboard(),
        )
    except Exception:
        db_update_ticket_status(ticket_id, "delivery_failed")
        bot.send_message(message.chat.id, "Could not send your request to support. Try again later.")


@bot.message_handler(func=lambda m: m.text == "ℹ️ About Tynex")
def cmd_about(message):
    bot.send_message(
        message.chat.id,
        "<b>About Tynex</b>\n"
        "━━━━━━━━━━━━━━\n"
        "<b>Tynex</b> — a Telegram interface for non-custodial crypto swaps through an external provider.\n\n"
        "<b>How it works:</b>\n"
        "• <b>Non-custodial:</b> the bot does not hold your funds. After confirmation, you receive a "
        "QR code and a deposit address. Your payout goes directly to your wallet.\n"
        "• <b>Flexible amounts and rates:</b> choose “Send exactly X” or “Receive exactly X”, "
        "and compare <b>Standard</b> and <b>Fixed-rate</b>.\n"
        "• <b>Tools:</b> network and Memo/Tag guidance, address validation, saved wallets and automatic tracking.",
        parse_mode="HTML",
    )


@bot.message_handler(func=lambda m: m.text == "🔄 Swap")
def start_swap(message):
    if not can_exchange(message.from_user.id):
        return registration_prompt(message.from_user.id)
    category = "popular"
    set_user_state(
        message.from_user.id,
        {
            "step": "choose_give",
            "calc_mode": "direct",
            "category": category,
        },
    )
    bot.send_message(
        message.chat.id,
        render_give_step_text(category),
        parse_mode="HTML",
        reply_markup=give_currencies_keyboard(user_id=message.from_user.id, category=category),
    )


@bot.callback_query_handler(func=lambda call: call.data == "quick_last_pair")
def on_quick_last_pair(call):
    pair = get_last_valid_pair(call.from_user.id)
    if not pair:
        bot.answer_callback_query(call.id, "No pairs in your history yet.")
        return
    give_label, get_label = pair
    prev = get_user_state(call.from_user.id) or {}
    calc_mode = prev.get("calc_mode", "direct")
    category = prev.get("category", "popular")
    set_user_state(
        call.from_user.id,
        {
            "step": "enter_amount",
            "give": give_label,
            "get": get_label,
            "calc_mode": calc_mode,
            "category": category,
        },
    )
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_get_step_text(give_label, get_label, calc_mode,uid=call.from_user.id),
        parse_mode="HTML",
        reply_markup=amount_step_keyboard(give_label, get_label, calc_mode),
    )
    bot.answer_callback_query(call.id, f"Pair: {give_label} → {get_label}")


@bot.callback_query_handler(func=lambda call: call.data.startswith("cat:"))
def on_category_tab(call):
    parts = call.data.split(":", 2)
    if len(parts) != 3:
        bot.answer_callback_query(call.id)
        return
    _, target_step, cat_key = parts
    if cat_key not in ASSET_CATEGORIES:
        bot.answer_callback_query(call.id)
        return

    state = get_user_state(call.from_user.id) or {"calc_mode": "direct"}
    state["category"] = cat_key
    cat_title = ASSET_CATEGORIES[cat_key][0]

    if target_step == "give":
        state["step"] = "choose_give"
        set_user_state(call.from_user.id, state)
        safe_edit_message(
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            text=render_give_step_text(cat_key),
            parse_mode="HTML",
            reply_markup=give_currencies_keyboard(user_id=call.from_user.id, category=cat_key),
        )
    elif target_step == "get" and "give" in state:
        state["step"] = "choose_get"
        set_user_state(call.from_user.id, state)
        safe_edit_message(
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            text=render_get_selection_text(state["give"], cat_key),
            parse_mode="HTML",
            reply_markup=get_currencies_keyboard(state["give"], user_id=call.from_user.id, category=cat_key),
        )
    bot.answer_callback_query(call.id, f"Category: {cat_title}")


@bot.callback_query_handler(func=lambda call: call.data == "cancel_swap")
def on_cancel_swap(call):
    pop_user_state(call.from_user.id)
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=(
            "<b>Swap cancelled</b>\n"
            "━━━━━━━━━━━━━━\n"
            "Draft cleared. Tap <b>“🔄 Swap”</b> to start again."
        ),
        parse_mode="HTML",
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data == "back_to_give")
def on_back_to_give(call):
    prev = get_user_state(call.from_user.id) or {}
    category = prev.get("category", "popular")
    set_user_state(
        call.from_user.id,
        {
            "step": "choose_give",
            "calc_mode": prev.get("calc_mode", "direct"),
            "category": category,
        },
    )
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_give_step_text(category),
        parse_mode="HTML",
        reply_markup=give_currencies_keyboard(user_id=call.from_user.id, category=category),
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data == "back_to_get")
def on_back_to_get(call):
    state = get_user_state(call.from_user.id)
    if not state or "give" not in state:
        bot.answer_callback_query(call.id, "Restart the swap using “🔄 Swap”.")
        return
    state["step"] = "choose_get"
    set_user_state(call.from_user.id, state)
    category = state.get("category", "popular")
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_get_selection_text(state["give"], category),
        parse_mode="HTML",
        reply_markup=get_currencies_keyboard(state["give"], user_id=call.from_user.id, category=category),
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data == "back_to_amount")
def on_back_to_amount(call):
    state = get_user_state(call.from_user.id)
    if not state or "give" not in state or "get" not in state:
        bot.answer_callback_query(call.id, "Restart the swap using “🔄 Swap”.")
        return
    state["step"] = "enter_amount"
    set_user_state(call.from_user.id, state)
    calc_mode = state.get("calc_mode", "direct")
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_get_step_text(state["give"], state["get"], calc_mode,uid=call.from_user.id),
        parse_mode="HTML",
        reply_markup=amount_step_keyboard(state["give"], state["get"], calc_mode),
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data == "toggle_calc_mode")
def on_toggle_calc_mode(call):
    state = get_user_state(call.from_user.id)
    if not state or "give" not in state or "get" not in state:
        bot.answer_callback_query(call.id, "Restart the swap using “🔄 Swap”.")
        return
    new_mode = "reverse" if state.get("calc_mode", "direct") == "direct" else "direct"
    state["calc_mode"] = new_mode
    state["step"] = "enter_amount"
    set_user_state(call.from_user.id, state)
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_get_step_text(state["give"], state["get"], new_mode,uid=call.from_user.id),
        parse_mode="HTML",
        reply_markup=amount_step_keyboard(state["give"], state["get"], new_mode),
    )
    bot.answer_callback_query(
        call.id,
        "Mode: Receive exactly X" if new_mode == "reverse" else "Mode: Send exactly X",
    )


@bot.callback_query_handler(func=lambda call: call.data == "reverse_pair")
def on_reverse_pair(call):
    state = get_user_state(call.from_user.id)
    if not state or "give" not in state or "get" not in state:
        bot.answer_callback_query(call.id, "Restart the swap using “🔄 Swap”.")
        return
    new_give = state["get"]
    new_get = state["give"]
    calc_mode = state.get("calc_mode", "direct")
    category = state.get("category", "popular")
    set_user_state(
        call.from_user.id,
        {
            "step": "enter_amount",
            "give": new_give,
            "get": new_get,
            "calc_mode": calc_mode,
            "category": category,
        },
    )
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_get_step_text(new_give, new_get, calc_mode,uid=call.from_user.id),
        parse_mode="HTML",
        reply_markup=amount_step_keyboard(new_give, new_get, calc_mode),
    )
    bot.answer_callback_query(call.id, f"Pair: {new_give} → {new_get}")


@bot.callback_query_handler(func=lambda call: call.data == "back_to_flow")
def on_back_to_flow(call):
    state = get_user_state(call.from_user.id)
    if not state or not state.get("quotes"):
        bot.answer_callback_query(call.id, "Restart the swap using “🔄 Swap”.")
        return
    state["step"] = "choose_flow"
    set_user_state(call.from_user.id, state)
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_flow_comparison_text(state),
        parse_mode="HTML",
        reply_markup=flow_choice_keyboard(state["quotes"]),
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data.startswith("choose_flow:"))
def on_choose_flow(call):
    chosen_flow = call.data.split(":", 1)[1]
    state = get_user_state(call.from_user.id)
    quote = (state or {}).get("quotes", {}).get(chosen_flow)
    if (
        not state
        or not quote
        or state.get("step") != "choose_flow"
        or quote.get("give") != state["give"]
        or quote.get("get") != state["get"]
        or quote.get("calc_mode") != state.get("calc_mode", "direct")
        or quote.get("flow") != chosen_flow
    ):
        bot.answer_callback_query(call.id, "This rate type is unavailable for the selected pair.")
        return

    if stale(quote):
        set_user_state(call.from_user.id, dict(state, step="enter_amount"))
        bot.answer_callback_query(call.id, EXPIRED)
        return safe_edit_message(call.from_user.id, call.message.message_id,
                                 render_get_step_text(state["give"], state["get"], state.get("calc_mode", "direct"),uid=call.from_user.id),
                                 reply_markup=amount_step_keyboard(state["give"], state["get"], state.get("calc_mode", "direct")))
    state["flow"] = chosen_flow
    state["amount_give"] = quote["fromAmount"]
    state["amount_get"] = quote["toAmount"]
    state["service_fee"] = quote.get("feeAmount", 0)
    state["quote_id"] = quote["quote_id"]
    state["rate_expires_at"] = quote["rate_expires_at"]
    state["step"] = "enter_wallet"
    set_user_state(call.from_user.id, state)

    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_wallet_step_text(state, call.from_user.id),
        parse_mode="HTML",
        reply_markup=wallet_step_keyboard(call.from_user.id, state["get"]),
    )
    bot.answer_callback_query(call.id, f"Selected {chosen_flow}")


@bot.callback_query_handler(func=lambda call: call.data == "back_to_wallet")
def on_back_to_wallet(call):
    state = get_user_state(call.from_user.id)
    if not state or "amount_get" not in state:
        bot.answer_callback_query(call.id, "Restart the swap using “🔄 Swap”.")
        return
    state["step"] = "enter_wallet"
    state.pop("pending_saved_wallet", None)
    set_user_state(call.from_user.id, state)
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_wallet_step_text(state, call.from_user.id),
        parse_mode="HTML",
        reply_markup=wallet_step_keyboard(call.from_user.id, state["get"]),
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data == "use_saved_wallet")
def on_use_saved_wallet(call):
    state = get_user_state(call.from_user.id)
    if not state or not state.get("quote_id") or "get" not in state:
        bot.answer_callback_query(call.id, "Swap session expired.")
        return
    entry = db.get_wallet_entry(call.from_user.id, state["get"])
    if not entry or not entry.get("address"):
        bot.answer_callback_query(call.id, "Saved address not found.")
        return

    state["pending_saved_wallet"] = entry["address"]
    state["step"] = "confirm_saved_wallet_network"
    set_user_state(call.from_user.id, state)
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_saved_wallet_network_warning_text(state["get"], entry),
        parse_mode="HTML",
        reply_markup=saved_wallet_network_warning_keyboard(),
    )
    bot.answer_callback_query(call.id, "Check the address network")


@bot.callback_query_handler(func=lambda call: call.data.startswith("confirm_saved_wallet:"))
def on_confirm_saved_wallet_network(call):
    action = call.data.split(":", 1)[1]
    state = get_user_state(call.from_user.id)
    if not state or not state.get("quote_id") or "get" not in state:
        bot.answer_callback_query(call.id, "Swap session expired.")
        return

    if state.get("step") != "confirm_saved_wallet_network":
        return bot.answer_callback_query(call.id, "Button expired.")
    if action == "yes":
        pending_addr = state.pop("pending_saved_wallet", None)
        if not pending_addr or pending_addr != db.get_wallet(call.from_user.id, state["get"]):
            set_user_state(call.from_user.id, dict(state, step="enter_wallet"))
            bot.answer_callback_query(call.id, "Address changed. Enter it again.")
            safe_edit_message(call.from_user.id, call.message.message_id,
                              render_wallet_step_text(state, call.from_user.id),
                              reply_markup=wallet_step_keyboard(call.from_user.id, state["get"]))
            return
        state["wallet"] = pending_addr
        _advance_after_wallet(call.from_user.id, call.message.chat.id, state, message_id=call.message.message_id)
        bot.answer_callback_query(call.id, "Address confirmed")
    elif action == "manual":
        state.pop("pending_saved_wallet", None)
        state["step"] = "enter_wallet"
        set_user_state(call.from_user.id, state)
        safe_edit_message(
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            text=render_wallet_step_text(state, call.from_user.id),
            parse_mode="HTML",
            reply_markup=wallet_step_keyboard(call.from_user.id, state["get"]),
        )
        bot.answer_callback_query(call.id, "Enter address manually")
    else:
        bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data == "skip_memo_tag")
def on_skip_memo_tag(call):
    state = get_user_state(call.from_user.id)
    if not state or state.get("step") != "enter_memo_tag" or "wallet" not in state:
        bot.answer_callback_query(call.id, "Swap session expired.")
        return
    state["memo_tag"] = ""
    state["nonce"] = secrets.token_hex(12)
    state["step"] = "confirm"
    set_user_state(call.from_user.id, state)
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_confirm_text(state),
        parse_mode="HTML",
        reply_markup=confirm_keyboard(state),
    )
    bot.answer_callback_query(call.id, "No tag")


@bot.message_handler(func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "enter_memo_tag")
def on_memo_tag_entered(message):
    state = get_user_state(message.from_user.id)
    if not state or state.get("step") != "enter_memo_tag" or not state.get("wallet"):
        return
    ok, result = validate_memo_tag(state["get"], message.text)
    if not ok:
        bot.reply_to(
            message,
            f"<b>Check Memo / Tag</b>\n━━━━━━━━━━━━━━\n⚠️ {result}",
            parse_mode="HTML",
            reply_markup=memo_step_keyboard(),
        )
        return
    state["memo_tag"] = result
    state["nonce"] = secrets.token_hex(12)
    state["step"] = "confirm"
    set_user_state(message.from_user.id, state)
    bot.send_message(
        message.chat.id,
        render_confirm_text(state),
        parse_mode="HTML",
        reply_markup=confirm_keyboard(state),
    )


@bot.callback_query_handler(func=lambda call: call.data.startswith("give:"))
def on_give_selected(call):
    give_label = call.data.split(":", 1)[1]
    prev = get_user_state(call.from_user.id) or {}
    category = prev.get("category", "popular")
    set_user_state(
        call.from_user.id,
        {
            "give": give_label,
            "step": "choose_get",
            "calc_mode": prev.get("calc_mode", "direct"),
            "category": category,
        },
    )
    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_get_selection_text(give_label, category),
        parse_mode="HTML",
        reply_markup=get_currencies_keyboard(give_label, user_id=call.from_user.id, category=category),
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data.startswith("get:"))
def on_get_selected(call):
    get_label = call.data.split(":", 1)[1]
    state = get_user_state(call.from_user.id)
    if not state or "give" not in state:
        bot.answer_callback_query(call.id, "Restart the swap using “🔄 Swap”.")
        return

    give_label = state["give"]
    state["get"] = get_label
    state["step"] = "enter_amount"
    set_user_state(call.from_user.id, state)
    calc_mode = state.get("calc_mode", "direct")

    safe_edit_message(
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        text=render_get_step_text(give_label, get_label, calc_mode,uid=call.from_user.id),
        parse_mode="HTML",
        reply_markup=amount_step_keyboard(give_label, get_label, calc_mode),
    )
    bot.answer_callback_query(call.id)


@bot.callback_query_handler(func=lambda call: call.data.startswith("preset_amt:"))
def on_preset_amount(call):
    try:
        amount = amount_input(call.data.split(":", 1)[1])
    except ValueError:
        bot.answer_callback_query(call.id, "Invalid amount.")
        return
    bot.answer_callback_query(call.id, f"Amount: {amount}")
    process_amount_value(call.message.chat.id, call.from_user.id, amount)


@bot.message_handler(func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "enter_amount")
def on_amount_entered(message):
    state = get_user_state(message.from_user.id) or {}
    give_label = state.get("give", "BTC")
    get_label = state.get("get", "USDT (TRC20)")
    calc_mode = state.get("calc_mode", "direct")
    raw = (message.text or "").strip().replace(",", ".")
    try:
        amount = amount_input(raw)
        if amount <= 0:
            raise ValueError
    except ValueError:
        bot.reply_to(
            message,
            "<b>Invalid amount format</b>\n"
            "Choose a preset above or enter a positive number, e.g. <code>0.02</code> or <code>250</code>.",
            parse_mode="HTML",
            reply_markup=amount_step_keyboard(give_label, get_label, calc_mode),
        )
        return

    process_amount_value(message.chat.id, message.from_user.id, amount, reply_to_msg=message)


@bot.message_handler(func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "enter_wallet")
def on_wallet_entered(message):
    wallet = (message.text or "").strip()
    state = get_user_state(message.from_user.id)
    if not state or state.get("step") != "enter_wallet" or not state.get("quote_id"):
        return
    ok, err_msg = validate_wallet_format(state["get"], wallet)
    if not ok:
        bot.reply_to(
            message,
            f"<b>Check the wallet address</b>\n━━━━━━━━━━━━━━\n⚠️ {err_msg}",
            parse_mode="HTML",
            reply_markup=wallet_step_keyboard(message.from_user.id, state["get"]),
        )
        return

    state["wallet"] = wallet
    _advance_after_wallet(message.from_user.id, message.chat.id, state)


@bot.callback_query_handler(func=lambda call: call.data.startswith("confirm:"))
def on_confirm(call):
    uid = call.from_user.id
    pieces = call.data.split(":")
    state = None
    with state_lock:
        raw = user_state.get(uid)
        if (
            len(pieces) == 3
            and pieces[1] in ("yes", "no")
            and raw
            and raw.get("step") == "confirm"
            and not _is_draft_expired(raw)
            and pieces[2] == raw.get("nonce")
        ):
            state = user_state.pop(uid)
    if not state:
        return bot.answer_callback_query(call.id, "This button has expired. Check “My orders”.")
    bot.answer_callback_query(call.id)
    if pieces[1] == "no":
        return bot.send_message(uid, "Draft cancelled.")
    try:
        selection = dict(give=state["give"], get=state["get"], flow=state["flow"],
                         calc_mode=state.get("calc_mode", "direct"),
                         fromAmount=state["amount_give"], toAmount=state["amount_get"])
        result = submit(uid, state["quote_id"], state["wallet"], state.get("memo_tag", ""), True, selection)
        msg = {
            "created": "Order created. Details will arrive in a separate message.",
            "pending": "Order under manual review. Do not send funds yet.",
        }.get(result["state"], "Creating order.")
        safe_edit_message(uid, call.message.message_id, msg)
    except Problem as e:
        if e.code == "registration_required":
            return registration_prompt(uid)
        bot.send_message(uid, str(e))


@bot.callback_query_handler(func=lambda call: call.data.startswith("refresh_order:"))
def on_refresh_order(call):
    oid = call.data.partition(":")[2]
    uid = call.from_user.id
    if not db.get_order(uid, oid):
        return bot.answer_callback_query(call.id, "Order not found.")
    bot.answer_callback_query(call.id, "Checking status")
    item = sync_order(uid, oid)
    safe_edit_message(
        uid,
        call.message.message_id,
        render_order_card_text(item),
        reply_markup=order_action_keyboard(oid),
        is_caption=call.message.content_type == "photo",
    )


@bot.callback_query_handler(func=lambda call: call.data.startswith("repeat_order:"))
def on_repeat_order(call):
    uid = call.from_user.id
    r = db.get_order(uid, call.data.partition(":")[2])
    if not r or r["give"] not in ASSETS or r["get"] not in ASSETS:
        return bot.answer_callback_query(call.id, "Order not found.")
    bot.answer_callback_query(call.id, "Requesting a new quote")
    set_user_state(uid, dict(step="enter_amount", give=r["give"], get=r["get"], calc_mode=r["calc_mode"]))
    process_amount_value(uid, uid, r["amount_give"] if r["calc_mode"] == "direct" else r["amount_get"])


@bot.callback_query_handler(func=lambda call: call.data.startswith("search_asset:"))
def on_search_asset(call):
    target_step = call.data.split(":", 1)[1]
    if target_step not in {"give", "get"}:
        bot.answer_callback_query(call.id)
        return
    state = get_user_state(call.from_user.id) or {"calc_mode": "direct", "category": "popular"}
    state["search_target"] = target_step
    state["step"] = "search_asset_query"
    set_user_state(call.from_user.id, state)
    bot.send_message(
        call.message.chat.id,
        "<b>Find an asset or network</b>\n━━━━━━━━━━━━━━\n"
        "Enter part of the name, ticker or network (e.g., <code>TRC20</code>, <code>SOL</code>, <code>Polygon</code> or <code>USDC</code>):",
        parse_mode="HTML",
    )
    bot.answer_callback_query(call.id)


@bot.message_handler(func=lambda m: (get_user_state(m.from_user.id) or {}).get("step") == "search_asset_query")
def on_search_asset_query(message):
    state = get_user_state(message.from_user.id) or {}
    query = (message.text or "").strip().lower()
    target_step = state.get("search_target", "give")
    exclude_lbl = state.get("give") if target_step == "get" else None

    matched = [
        lbl
        for lbl, meta in ASSETS.items()
        if lbl != exclude_lbl
        and (
            query in lbl.lower()
            or query in meta.get("ticker", "").lower()
            or query in meta.get("network", "").lower()
            or query in meta.get("net_name", "").lower()
        )
    ]

    if not matched:
        bot.reply_to(
            message,
            f"Search for <code>{html.escape(message.text or '')}</code> returned no results. Try another ticker or network.",
            parse_mode="HTML",
        )
        return

    if target_step == "get" and "give" in state:
        state["step"] = "choose_get"
        set_user_state(message.from_user.id, state)
        bot.send_message(
            message.chat.id,
            f"<b>Search results for “{html.escape(query)}” (receiving)</b>\n━━━━━━━━━━━━━━\nChoose an asset:",
            parse_mode="HTML",
            reply_markup=_currency_picker_keyboard(
                items=matched,
                category=state.get("category", "popular"),
                target_step="get",
                callback_prefix="get",
                back_callback="back_to_give",
                user_id=message.from_user.id,
                filter_query=query,
            ),
        )
    else:
        state["step"] = "choose_give"
        set_user_state(message.from_user.id, state)
        bot.send_message(
            message.chat.id,
            f"<b>Search results for “{html.escape(query)}” (sending)</b>\n━━━━━━━━━━━━━━\nChoose an asset:",
            parse_mode="HTML",
            reply_markup=_currency_picker_keyboard(
                items=matched,
                category=state.get("category", "popular"),
                target_step="give",
                callback_prefix="give",
                user_id=message.from_user.id,
                filter_query=query,
            ),
        )


@bot.callback_query_handler(func=lambda call: call.data == "export_orders_json")
def on_export_orders_json(call):
    uid = str(call.from_user.id)
    with db._lock:
        orders = db.get_user_orders(uid,limit=terms(db._conn,uid)["history"])
    if not orders:
        bot.answer_callback_query(call.id, "Your order history is empty.")
        return
    payload = json.dumps([public_order(it, False) for it in orders], ensure_ascii=False, indent=2).encode("utf-8")
    bio_file = io.BytesIO(payload)
    bio_file.name = f"tynex_orders_{uid}.json"
    bot.send_document(
        call.message.chat.id,
        bio_file,
        caption=f"📄 Tynex order history ({len(orders)} orders)",
    )
    bot.answer_callback_query(call.id, "JSON file sent")


@bot.message_handler(commands=["block"])
def cmd_admin_block(message):
    if str(message.from_user.id) not in ADMIN_IDS:
        return
    parts = (message.text or "").split(maxsplit=2)
    if len(parts) < 2 or not parts[1].isdigit():
        bot.reply_to(message, "Usage: /block TELEGRAM_ID reason")
        return
    actor_name = (
        f"@{message.from_user.username}"
        if message.from_user.username
        else (message.from_user.first_name or "Administrator")
    )
    if role_of(parts[1]):
        return bot.reply_to(message, "Administrators cannot be blocked.")
    db_set_block(
        parts[1],
        parts[2] if len(parts) > 2 else "Suspicious activity",
        message.from_user.id,
        actor_name=actor_name,
    )
    bot.reply_to(message, f"User {parts[1]} blocked.")


@bot.message_handler(commands=["unblock"])
def cmd_admin_unblock(message):
    if str(message.from_user.id) not in ADMIN_IDS:
        return
    parts = (message.text or "").split(maxsplit=1)
    if len(parts) < 2 or not parts[1].isdigit():
        bot.reply_to(message, "Usage: /unblock TELEGRAM_ID")
        return
    actor_name = (
        f"@{message.from_user.username}"
        if message.from_user.username
        else (message.from_user.first_name or "Administrator")
    )
    removed = db_unblock(parts[1], unblocked_by=message.from_user.id, actor_name=actor_name)
    bot.reply_to(message, "User unblocked." if removed else "User not found on the blocklist.")


@bot.message_handler(commands=["reply"])
def cmd_admin_ticket_reply(message):
    if str(message.from_user.id) not in ADMIN_IDS:
        return
    parts = (message.text or "").split(maxsplit=2)
    if len(parts) < 3 or not parts[1].isdigit():
        bot.reply_to(message, "Usage: /reply TICKET_ID reply text")
        return
    ticket = db_get_ticket(parts[1])
    if not ticket or not ticket.get("chat_id") or ticket["status"]=="queued":
        bot.reply_to(message, "Ticket not found or no chat available for replies.")
        return
    try:
        bot.send_message(
            ticket["chat_id"],
            f"<b>Support reply · ticket #{parts[1]}</b>\n━━━━━━━━━━━━━━\n{html.escape(parts[2])}",
            parse_mode="HTML",
        )
        db_close_ticket(parts[1])
        bot.reply_to(message, "Reply sent to user.")
    except Exception:
        bot.reply_to(message, "Could not send reply. Check service availability")


@bot.message_handler(commands=["analytics"])
def cmd_admin_analytics(message):
    if str(message.from_user.id) in ADMIN_IDS:
        with db._lock:
            m = extended_metrics(db._conn, (utcnow()-timedelta(days=1)).isoformat(timespec="seconds"))
            pairs = popular_pairs(db._conn)
        bot.reply_to(message, f"Last 24 h · opens {m['app_open_24h']} · quotes {m['quotes_24h']} · "
                     f"orders {m['orders_created_24h']} · conversion {m['conversion_24h']}%\n"
                     f"ChangeNOW errors {m['changenow_errors_24h']} · completed overall {m['finished_all_time']}\n"
                     f"Average time (s) {m['avg_completion_seconds'] or '—'} · fees {m['commission_all_time_by_asset'] or '—'}\n"
                     + "\n".join(f"{r['give']} → {r['get']} · {r['count']}" for r in pairs))
        cmd_app(message)


@bot.message_handler(func=lambda m: True, content_types=["text"])
def on_unknown_message(message):
    bot.send_message(
        message.chat.id,
        UNKNOWN_INPUT_WARNING_TEXT,
        parse_mode="HTML",
        reply_markup=main_menu_keyboard(),
    )


@bot.message_handler(content_types=["photo", "video", "animation", "sticker"])
def on_unsupported_media(message):
    bot.send_message(
        message.chat.id,
        UNKNOWN_INPUT_WARNING_TEXT,
        parse_mode="HTML",
        reply_markup=main_menu_keyboard(),
    )


stopping = threading.Event()


def poll_one(row, interval=None):
    if stopping.is_set():
        return
    uid, oid = row["user_id"], row["order_id"]
    last = parse_created_at(row["last_checked_at"])
    # Recent failures can still transition to refunding/refunded.
    updated = parse_created_at(row["last_updated_at"]) if "last_updated_at" in row.keys() else None
    recent = updated and utcnow() - updated < timedelta(hours=1)
    wait = 300 if row["status"] in FINAL_STATUSES and not recent else (interval or rules().get("poll",18))
    wait = max(wait, min(600, 15 * (2 ** min(6, row["poll_failures"]))))
    if not last or (utcnow() - last).total_seconds() >= wait:
        current = sync_order(uid, oid)
        if is_stale_waiting_order(current) and not current["stale_notified"]:
            with tx() as c:
                c.execute("UPDATE orders SET stale_notified=1 WHERE order_id=?", (oid,))
                queue(c, uid, oid + ":stale", "stale", oid)


def status_watcher_loop():
    with ThreadPoolExecutor(max_workers=4) as pool:
        while not stopping.is_set():
            try:
                expire_pending()
                rows = many(
                    """SELECT user_id,order_id,last_checked_at,poll_failures,status,last_updated_at FROM orders
                    WHERE status NOT IN ('finished','refunded') OR
                    (status='refunded' AND COALESCE(refund_hash,'')='' AND last_updated_at>?) OR
                    (status='finished' AND (actual_in='' OR actual_out='' OR payout_hash='') AND quote_id<>'' AND last_updated_at>?)
                    ORDER BY last_checked_at ASC""",
                    ((utcnow() - timedelta(days=7)).isoformat(), (utcnow() - timedelta(days=1)).isoformat()),
                )
                interval = rules().get("poll",18)
                def check_row(row):
                    try:
                        poll_one(row,interval=interval)
                    except Exception as exc:
                        monitor("sync_error",row["user_id"],type(exc).__name__)
                for _ in pool.map(check_row, rows):
                    pass
            except Exception:
                monitor("sync_error")
                logging.error("sync_error")
            stopping.wait(5)


def premium_alerts_off(uid):
    with db._lock:
        return premium(db._conn,uid) and not account(db._conn,uid)["vip_alerts"]


def deliver(item):
    uid = str(item["user_id"]).strip()
    kind = item["event_type"]
    # The initial order card is the reply to a confirmed order, not an optional update.
    if kind in ("status","issue","stale") and premium_alerts_off(uid):
        return "skipped"
    # Only private chats are authorized. SQLite may return either integer or text IDs.
    chat = str(item["chat_id"]).strip()
    if not re.fullmatch(r"[1-9][0-9]{0,15}", uid) or chat != uid:
        return
    if "id" in item.keys() and one(
        "SELECT 1 FROM notification_outbox WHERE id=? AND status='sent'", (item["id"],)
    ):
        return
    data = json.loads(item["payload_json"])
    if kind == "vip_reminder":
        if data.get("week") and parse_created_at(data["until"]) <= utcnow()+timedelta(days=1):
            return "skipped"
        with db._lock:
            row = account(db._conn,uid)
            if (not row or row["vip_until"] != data["until"] or not row["vip_alerts"]
                    or not premium(db._conn,uid) or db_blocked_in(db._conn,uid)):
                return "skipped"
        end = parse_created_at(data["until"]).strftime("%d.%m.%Y %H:%M UTC")
        return bot.send_message(int(uid),f"VIP expires on {end}. Renew manually with /vip. No automatic charges.")
    if kind in ("pending", "uncertain", "cancelled", "rejected", "expired", "declined"):
        qid = item["event_key"].rsplit(":", 1)[0]
        if not one("SELECT 1 FROM intents WHERE quote_id=? AND user_id=? AND state=? AND case_id IS ?",
                   (qid, uid, kind, data.get("case"))):
            return
    if kind == "system":
        return bot.send_message(int(uid),data["text"],disable_web_page_preview=True)
    if kind == "promo":
        r = one("SELECT * FROM accounts WHERE user_id=?", (uid,))
        if not r or r["deleted_at"] or not r["promo_opt_in"] or vip(r)["hide_bot_ads"] or db_is_blocked(uid):
            return "skipped"
        return bot.send_message(int(uid), data["text"] + "\n\nUnsubscribe /unsubscribe")
    if item["order_id"]:
        order = db.get_order(uid, item["order_id"])
        if not order:
            return
        if kind == "created":
            # A queued status card already contains the current order details.
            if not premium_alerts_off(uid) and one("SELECT 1 FROM notification_outbox WHERE user_id=? AND order_id=? AND event_key=?",
                   (uid, order["id"], order["id"] + ":status:" + order["status"])):
                return
            return send_card(order)
        if kind == "issue" and order["issue"] != data.get("issue"):
            return
        if kind == "stale" and order["status"] != "waiting":
            return
        if kind == "status" and order["status"] != data["status"]:
            return
        template=rules().get("reminder" if kind=="stale" else "status")
        txt = render_order_card_text(order, template or "Order update")
        return bot.send_message(
            int(uid),
            txt,
            parse_mode="HTML",
            reply_markup=order_action_keyboard(order["id"]),
            disable_web_page_preview=True,
        )
    msg = {
        "linked": "Registration confirmed. Tap “🔄 Swap”.",
        "uncertain": UNKNOWN,
        "pending": "Manual review in progress. Do not send funds until your order is created. To cancel before approval, send /cancel_aml "
        + str(data.get("case", "")),
        "cancelled": "Review cancelled. No exchange order was created.",
        "rejected": rules().get("rejected") or "Order rejected. Contact Tynex support for details.",
        "expired": EXPIRED,
        "declined": "Order not created. Check transfer details and limits, then refresh your quote.",
    }.get(kind)
    if msg:
        bot.send_message(int(uid), (f"AML-{data['case']} · " if data.get("case") else "") + msg)


def notification_dispatcher_loop():
    while not stopping.is_set():
        try:
            for item in db.claim_pending_notifications(limit=5):
                try:
                    outcome=deliver(item)
                except Exception as exc:
                    monitor("delivery_error",item["user_id"],type(exc).__name__)
                    db.retry_notification(item["id"], exc)
                else:
                    # An acknowledgement failure is not a failed Telegram send.
                    if outcome=="skipped":
                        with tx() as c:
                            c.execute("UPDATE notification_outbox SET status='skipped',locked_at=NULL WHERE id=?",(item["id"],))
                    else:
                        db.mark_notification_sent(item["id"])
                        payload=json.loads(item["payload_json"])
                        if item["event_type"]=="system" and payload.get("ticket"):
                            db_update_ticket_status(payload["ticket"],"answered")
        except Exception:
            monitor("outbox_error")
            logging.error("outbox_error")
        stopping.wait(1)


db.migrate_from_json(ORDERS_FILE, WALLETS_FILE)
# Management console. Keep provider execution separate from internal case resolution.


with tx() as c:
    for ddl in (
        "CREATE TABLE IF NOT EXISTS staff(uid TEXT PRIMARY KEY,role TEXT NOT NULL)",
        "CREATE TABLE IF NOT EXISTS directory(uid TEXT PRIMARY KEY,username TEXT DEFAULT '',last_seen TEXT DEFAULT '',registered TEXT DEFAULT '',phone TEXT DEFAULT '',email TEXT DEFAULT '',revoked INTEGER DEFAULT 0)",
        "CREATE TABLE IF NOT EXISTS contact_index(fid TEXT PRIMARY KEY,phone TEXT DEFAULT '',email TEXT DEFAULT '')",
        "CREATE TABLE IF NOT EXISTS work_items(oid TEXT PRIMARY KEY,operator TEXT DEFAULT '',stage TEXT DEFAULT 'open')",
        "CREATE TABLE IF NOT EXISTS team_notes(oid TEXT,actor TEXT,stamp TEXT,note TEXT)",
        "CREATE TABLE IF NOT EXISTS management_actions(actor TEXT,key TEXT,stamp TEXT,PRIMARY KEY(actor,key))",
        "CREATE INDEX IF NOT EXISTS ix_team_order ON team_notes(oid)",
        "CREATE INDEX IF NOT EXISTS ix_directory_email ON directory(email) WHERE email<>''",
        "CREATE INDEX IF NOT EXISTS ix_directory_phone ON directory(phone) WHERE phone<>''",
        "CREATE INDEX IF NOT EXISTS ix_directory_username ON directory(lower(username))",
        "CREATE INDEX IF NOT EXISTS ix_intent_daily ON intents(user_id,created_at)",
        "CREATE INDEX IF NOT EXISTS ix_quote_user_live ON quotes(user_id,rate_expires_at)",
        "CREATE INDEX IF NOT EXISTS ix_orders_recent ON orders(created_at)",
        "CREATE INDEX IF NOT EXISTS ix_directory_seen ON directory(last_seen)",
        "CREATE INDEX IF NOT EXISTS ix_log_user ON analytics_events(user_id,created_at)",
        "CREATE INDEX IF NOT EXISTS ix_audit_entity ON admin_audit_log(entity_type,entity_id,action)",
    ):
        c.execute(ddl)
    db._ensure_columns("directory", {"daily_limit": "INTEGER NOT NULL DEFAULT 0"})
    db._ensure_columns("support_tickets", {"photo_id": "TEXT NOT NULL DEFAULT ''"})
    db._ensure_columns("blocked_users", {"expires": "TEXT NOT NULL DEFAULT ''"})
    # Staff changes take effect immediately. Environment exclusions are loaded at startup.
    test_ids = {x.strip() for x in os.getenv("TYNEX_TEST_IDS", "").split(",") if x.strip()}
    if any(not re.fullmatch(r"[1-9][0-9]{0,15}", x) for x in test_ids):
        raise RuntimeError("Check TYNEX_TEST_IDS")
    c.execute("CREATE TEMP TABLE excluded_ids(uid TEXT PRIMARY KEY)")
    c.executemany("INSERT INTO excluded_ids VALUES(?)", [(uid,) for uid in ADMIN_IDS | test_ids])
    c.execute("""CREATE TEMP VIEW customers AS SELECT user_id FROM accounts a
        WHERE user_id<>'' AND user_id NOT GLOB '*[^0-9]*' AND user_id NOT LIKE '0%'
        AND NOT EXISTS(SELECT 1 FROM excluded_ids WHERE uid=a.user_id)
        AND NOT EXISTS(SELECT 1 FROM staff WHERE uid=a.user_id)""")
    for table in ("orders", "analytics_events", "intents"):
        c.execute(f"CREATE TEMP VIEW customer_{table} AS SELECT * FROM {table} WHERE user_id IN (SELECT user_id FROM customers)")
    c.execute("INSERT OR IGNORE INTO directory(uid) SELECT user_id FROM accounts")
    c.execute("""UPDATE directory SET registered=(SELECT min(stamp) FROM
        (SELECT telegram_user_id uid,linked_at stamp FROM firebase_links WHERE google_verified OR phone_verified
         UNION ALL SELECT user_id,verified_at FROM telegram_phone_checks) t WHERE t.uid=directory.uid)
        WHERE coalesce(registered,'')=''""")

recover_orders()
# Include accounts imported from legacy JSON before serving the first report.
migrate()


def draft_cleanup_loop():
    while not stopping.wait(DRAFT_SWEEP_INTERVAL_SECONDS):
        try:
            cleanup_expired_user_states()
        except Exception:
            pass


def backup_watcher_loop():
    # Create a verified recovery point at startup, then follow the regular schedule.
    while not stopping.is_set():
        try:
            db.backup_to(BACKUPS_DIR, keep_last=KEEP_BACKUPS_COUNT)
            verification = db.verify_latest_backup(BACKUPS_DIR)
            if not verification.get("ok"):
                raise RuntimeError(verification.get("message") or "Test restore failed")
            print("[Tynex] backup_ok")
        except Exception:
            monitor("backup_error")
            print("[Tynex] backup_error")
        stopping.wait(BACKUP_INTERVAL_SECONDS)


def run_polling_forever():
    retry_delay = 5
    while not stopping.is_set():
        try:
            print("Tynex started...")
            bot.infinity_polling(skip_pending=False, timeout=30, long_polling_timeout=25)
            retry_delay = 5
        except Exception:
            print(f"[Tynex] telegram_error, retry {retry_delay}s")
            stopping.wait(retry_delay)
            retry_delay = min(retry_delay * 2, 60)


_chat_slots = OrderedDict()
_chat_lock = threading.Lock()


def accept_chat(uid):
    with _chat_lock:
        now = time.monotonic()
        while _chat_slots and next(iter(_chat_slots.values()))[0] <= now:
            _chat_slots.popitem(last=False)
        if uid not in _chat_slots:
            _chat_slots[uid] = [now + 3, False]
            return True
        slot = _chat_slots[uid]
        warn = not slot[1]
        slot[1] = True
    if warn:
        monitor("chat_rate_limit", uid)
        bot.send_message(
            uid, "Please wait. You can send one message every 3 seconds. Try again shortly."
        )
    return False


def monitor(event, uid="", details=""):
    try:
        db_add_event(event, str(uid), details=details)
    except Exception:
        logging.warning("monitor_unavailable")


def contact_key(value):
    if not value:
        return ""
    return hmac.new(
        (os.getenv("TYNEX_LOOKUP_SECRET") or TOKEN).encode(),
        ("lookup:" + value.strip().casefold()).encode(),
        hashlib.sha256,
    ).hexdigest()


def role_of(uid, c=None):
    uid = str(uid)
    if uid == TYNEX_OWNER_ID:
        return "SuperAdmin"
    if uid in ADMIN_IDS:
        return "Admin"
    with db._lock:
        row = (c or db._conn).execute("SELECT role FROM staff WHERE uid=?", (uid,)).fetchone()
        return row[0] if row else ""


def otp_secret(uid):
    return os.getenv("TYNEX_ADMIN_TOTP_" + str(uid), "").replace(" ", "").upper()


def staff_session(uid):
    raw = request.headers.get("X-Telegram-Init-Data", "")
    return hmac.new(otp_secret(uid).encode(), ("admin-session:" + raw).encode(), hashlib.sha256).hexdigest()


@api_app.post("/api/admin/console/unlock")
def unlock_staff():
    import base64

    uid = request.tg_user["id"]
    throttle(("admin_otp", uid), 5)
    code = str(body().get("code", ""))
    secret = otp_secret(uid).rstrip("=")
    if not secret or not re.fullmatch("[0-9]{6}", code):
        raise Problem("Enter the six digits from your app.", 403, "otp_required")
    try:
        seed = base64.b32decode(secret + "=" * (-len(secret) % 8))
        if len(seed) < 16:
            raise ValueError
    except (ValueError, TypeError):
        raise Problem("Check the two-factor authentication settings.", 503)
    counter = int(time.time()) // 30
    for step in (counter, counter - 1, counter + 1):
        block = hmac.digest(seed, step.to_bytes(8, "big"), "sha1")
        start = block[-1] & 15
        value = (int.from_bytes(block[start : start + 4], "big") & 0x7FFFFFFF) % 1000000
        if hmac.compare_digest(code, f"{value:06d}"):
            with tx() as c:
                if not c.execute(
                    "INSERT OR IGNORE INTO management_actions VALUES(?,?,?)",
                    (uid, "otp:" + str(step), now_str()),
                ).rowcount:
                    raise Problem("Code already used. Wait for the next one.", 403, "otp_required")
                db._insert_admin_audit_locked(uid, "Admin", "console.login", "user", uid)
            return jsonify(ok=True, session=staff_session(uid))
    raise Problem("Incorrect code. Check your device clock.", 403, "otp_required")


class ChatErrors(telebot.ExceptionHandler):
    def handle(self, exception):
        monitor("telegram_error", details=type(exception).__name__)
        return False


bot.exception_handler = ChatErrors()


def staff_guard(uid, endpoint):
    if str(uid) != TYNEX_OWNER_ID:
        raise Problem("Only the owner can access the control center.",403,"role_denied")
    role = role_of(uid)
    if endpoint == "unlock_staff" and role:
        return
    if otp_secret(uid) and not hmac.compare_digest(
        request.headers.get("X-Admin-Session", "").encode(), staff_session(uid).encode()
    ):
        raise Problem("Two-factor authentication required.", 403, "otp_required")
    if role in ("SuperAdmin", "Admin"):
        return
    if role in ("Viewer", "Operator") and endpoint == "console_read":
        return
    if role == "Operator" and endpoint == "console_write":
        return
    raise Problem("Insufficient permissions for this action.", 403, "role_denied")


def check_module(module):
    cfg = rules()
    if cfg.get("maintenance") or cfg.get(module) or (module == "pause_fixed" and cfg.get("pause_exchange")):
        raise Problem("This section is under maintenance.", 503, "maintenance")


def rules(c=None):
    with db._lock:
        row = (
            (c or db._conn)
            .execute("SELECT value_json FROM system_settings WHERE setting_key='console'")
            .fetchone()
        )
        return json.loads(row[0]) if row else {}


def local_limits(a, b, low, high, c=None):
    cfg = rules(c)
    if cfg.get("maintenance") or cfg.get("pause_exchange"):
        raise Problem(
            "Swaps paused. Existing orders are still being tracked.", 503, "maintenance"
        )
    custom = cfg.get("pairs", {}).get(a + " → " + b, {})
    if custom.get("disabled"):
        raise Problem("Route temporarily disabled.", 422)
    if custom.get("min"):
        low = max(low, Decimal(custom["min"]))
    if custom.get("max"):
        high = min(high, Decimal(custom["max"])) if high is not None else Decimal(custom["max"])
    if high is not None and low > high:
        raise Problem("No amount available for this route.", 422)
    return dict(minAmount=low, maxAmount=high)


def track_registration(c, uid, phone="", email=""):
    c.execute(
        """INSERT INTO directory(uid,registered,phone,email) VALUES(?,?,?,?)
        ON CONFLICT(uid) DO UPDATE SET registered=coalesce(nullif(registered,''),excluded.registered),
        phone=coalesce(nullif(excluded.phone,''),phone),email=coalesce(nullif(excluded.email,''),email)""",
        (str(uid), now_str(), phone, email),
    )


def summary(c, since):
    stats = aggregate(c.execute(CUSTOMER_REPORT_SQL + " WHERE o.created_at>=?", (since,)))
    active, registered = c.execute(
        """SELECT count(*) FILTER(WHERE last_seen<>'' AND last_seen>=?),
        count(*) FILTER(WHERE registered<>'' AND registered>=?) FROM directory WHERE uid IN (SELECT user_id FROM customers)""",
        (since, since),
    ).fetchone()
    done = stats["statuses"].get("finished", 0)
    conversion = fmt_amount(round(Decimal(done) * 100 / stats["count"], 2)) if stats["count"] else "0"
    alerts = [
        dict(r)
        for r in c.execute(
            """SELECT o.order_id,user_id,status,issue,poll_failures FROM orders o
        LEFT JOIN work_items w ON w.oid=o.order_id WHERE coalesce(w.stage,'open')<>'closed' AND
        (poll_failures>=? OR issue<>'' OR status IN ('failed','hold','verifying','chain_check','refunding'))
        ORDER BY last_updated_at DESC LIMIT 40""",
            (rules(c).get("alert", 1),),
        )
    ]
    pending = [
        dict(r)
        for r in c.execute("""SELECT case_id,user_id,state,created_at FROM intents
        WHERE state IN ('pending','uncertain','creating') ORDER BY created_at LIMIT 50""")
    ]
    logs = [
        dict(r)
        for r in c.execute(
            """SELECT event,user_id,created_at,details FROM analytics_events
        WHERE (event LIKE '%error' OR event LIKE '%limit' OR event='access_denied') AND created_at>=?
        ORDER BY id DESC LIMIT 60""",
            (since,),
        )
    ]
    deliveries = [
        dict(r)
        for r in c.execute("""SELECT substr(event_key,1,39) batch,status,count(*) total,
        sum(attempts>0) retries,min(next_attempt_at) scheduled FROM notification_outbox
        WHERE event_key LIKE 'notice:%' GROUP BY batch,status ORDER BY max(id) DESC LIMIT 40""")
    ]
    tickets = [
        dict(t)
        for t in c.execute("""SELECT ticket_id,order_id,user_id,status,created_at FROM support_tickets
        WHERE status IN ('open','delivery_failed') ORDER BY priority DESC,ticket_id LIMIT 40""")
    ]
    return dict(
        updated_at=now_str(),
        stats=stats,
        active=active,
        registered=registered,
        conversion=conversion,
        alerts=alerts,
        tickets=tickets,
        pending=pending,
        logs=logs,
        deliveries=deliveries,
        queue=dict(
            c.execute(
                "SELECT state,count(*) FROM customer_intents WHERE state IN ('pending','uncertain','creating') GROUP BY state"
            )
        ),
        environment={
            "SQLite": "OK",
            "Firebase": "configured" if FIREBASE_PROJECT_ID and FIREBASE_API_KEY and jwt else "not configured",
            "ChangeNOW": "key configured" if CHANGENOW_API_KEY else "missing key",
            "Telegram": "polling",
            "Indexer": "configured" if CHAIN_URL else "disabled",
            "Delivery retries": c.execute(
                "SELECT count(*) FROM notification_outbox WHERE status='pending' AND attempts>0"
            ).fetchone()[0],
        },
    )


def usage(c, uid):
    row = c.execute("SELECT daily_limit FROM directory WHERE uid=?", (str(uid),)).fetchone()
    used = c.execute(
        "SELECT count(*) FROM intents WHERE user_id=? AND created_at>=? AND state NOT IN ('declined','expired','cancelled','rejected')",
        (str(uid), utcnow().date().isoformat()),
    ).fetchone()[0]
    return (row[0] if row and row[0] else (100 if premium(c,uid) else 20)), used


def console_users(c, b, role, offset):
    term = str(b.get("q", "")).strip().lstrip("@")[:160]
    where, args = ["a.user_id NOT GLOB '*[^0-9]*'"], []
    if term:
        where.append("(a.user_id=? OR lower(d.username)=lower(?))")
        args.extend([term, term])
        if role in ("SuperAdmin", "Admin"):
            where[-1] = where[-1][:-1] + " OR d.phone=? OR d.email=?)"
            args.extend([contact_key(re.sub(r"[ ().-]", "", term)), contact_key(term)])
    status = b.get("status", "")
    where.append(
        {
            "registered": "coalesce(d.registered,'')<>''",
            "guest": "coalesce(d.registered,'')=''",
            "blocked": "x.user_id IS NOT NULL",
            "staff": "(s.role IS NOT NULL OR a.user_id IN (" + ",".join("?" for _ in ADMIN_IDS) + "))",
            "customer": "a.user_id IN (SELECT user_id FROM customers)",
            "test": "a.user_id IN (SELECT uid FROM excluded_ids) AND s.role IS NULL AND a.user_id NOT IN (" + ",".join("?" for _ in ADMIN_IDS) + ")",
        }.get(status, "1")
    )
    if status in ("staff", "test"):
        args.extend(ADMIN_IDS)
    rows = c.execute(
        """SELECT a.user_id,a.created_at,d.last_seen,d.registered,d.username,x.reason,x.expires
        FROM accounts a LEFT JOIN directory d ON d.uid=a.user_id LEFT JOIN blocked_users x ON x.user_id=a.user_id AND (x.expires='' OR julianday(x.expires)>julianday('now'))
        LEFT JOIN staff s ON s.uid=a.user_id WHERE """
        + " AND ".join(where)
        + " ORDER BY d.last_seen DESC,a.user_id LIMIT 21 OFFSET ?",
        (*args, offset),
    ).fetchall()
    result = []
    for r in rows[:20]:
        uid = r["user_id"]
        card = dict(r, role=role_of(uid, c), **flags(c, uid))
        if role == "Viewer":
            card.pop("username", None)
            card["reason"] = "Block" if r["reason"] else None
        if uid == term:
            card["daily_limit"], card["used"] = usage(c, uid)
            card.update(
                history=[
                    dict(x)
                    for x in c.execute(
                        "SELECT event,created_at FROM analytics_events WHERE user_id=? ORDER BY id DESC LIMIT 30",
                        (uid,),
                    )
                ],
                points=fmt_amount(
                    sum(
                        (
                            Decimal(x[0])
                            for x in c.execute("SELECT points FROM bonus_ledger WHERE user_id=?", (uid,))
                        ),
                        Decimal(0),
                    )
                ),
                drafts=c.execute(
                    """SELECT count(*) FROM quotes q WHERE user_id=? AND rate_expires_at>?
                    AND NOT EXISTS(SELECT 1 FROM intents i WHERE i.quote_id=q.quote_id)""",
                    (uid, now_str()),
                ).fetchone()[0],
                **vip(account(c, uid)),
                **aggregate(c.execute(REPORT_SQL + " WHERE o.user_id=?", (uid,))),
            )
        result.append(card)
    return dict(items=result, more=len(rows) > 20)


def console_orders(c, b, role, offset):
    where, args = ["1"], []
    for key, col in (
        ("id", "o.order_id"),
        ("uid", "o.user_id"),
        ("status", "o.status"),
        ("asset", "o.give_asset"),
        ("operator", "w.operator"),
    ):
        if b.get(key):
            where.append(col + "=?")
            args.append(str(b[key])[:80])
    for key, op in (("start", ">="), ("end", "<")):
        if b.get(key):
            try:
                dt = datetime.strptime(b[key], "%Y-%m-%d") + timedelta(days=int(key == "end"))
            except (TypeError, ValueError, OverflowError):
                raise Problem("Check the dates.")
            where.append("o.created_at" + op + "?")
            args.append(dt.date().isoformat())
    for key, op in (("min", ">="), ("max", "<=")):
        if b.get(key):
            v = str(b[key]).replace(",", ".")
            if not re.fullmatch(r"[0-9]{1,24}(?:\.[0-9]{1,24})?", v):
                raise Problem("Check the amount.")
            c.create_function(
                "amount_cmp", 2, lambda x, y: int(Decimal(x) > Decimal(y)) - int(Decimal(x) < Decimal(y))
            )
            where.append("amount_cmp(o.amount_give,?)" + op + "0")
            args.append(v)
    rows = c.execute(
        """SELECT o.*,w.operator,w.stage FROM orders o LEFT JOIN work_items w ON w.oid=o.order_id WHERE """
        + " AND ".join(where)
        + " ORDER BY o.created_at DESC,o.order_id LIMIT 21 OFFSET ?",
        (*args, offset),
    ).fetchall()
    result = []
    for r in rows[:20]:
        card = {
            k: r[k]
            for k in (
                "order_id",
                "user_id",
                "created_at",
                "status",
                "give_asset",
                "get_asset",
                "amount_give",
                "amount_get",
                "actual_in",
                "actual_out",
                "flow",
                "calc_mode",
                "issue",
                "operator",
                "stage",
                "network_fee",
                "service_fee",
                "rate_expires_at",
                "last_checked_at",
                "poll_failures",
            )
        }
        if b.get("id"):
            card["history"] = [
                dict(x)
                for x in c.execute(
                    """SELECT created_at,before_json,after_json FROM admin_audit_log
                WHERE entity_type='order' AND entity_id=? AND action='order.status_changed' ORDER BY id""",
                    (r["order_id"],),
                )
            ]
            if role != "Viewer":
                card["notes"] = [
                    dict(x)
                    for x in c.execute(
                        "SELECT actor,stamp,note FROM team_notes WHERE oid=? ORDER BY rowid DESC LIMIT 100",
                        (r["order_id"],),
                    )
                ]
            if role in ("SuperAdmin", "Admin"):
                card.update(
                    {
                        k: r[k]
                        for k in (
                            "payin",
                            "wallet",
                            "memo_tag",
                            "payin_extra_id",
                            "payin_hash",
                            "payout_hash",
                            "refund_hash",
                            "min_deposit",
                            "deposit_until",
                        )
                    }
                )
                card["tickets"] = [
                    dict(t)
                    for t in c.execute(
                        """SELECT ticket_id,message,status,photo_id<>'' photo
                    FROM support_tickets WHERE order_id=? AND user_id=? ORDER BY ticket_id DESC LIMIT 25""",
                        (r["order_id"], r["user_id"]),
                    )
                ]
                quote = c.execute("SELECT payload FROM quotes WHERE quote_id=?", (r["quote_id"],)).fetchone()
                if quote:
                    card["quote"] = {
                        k: v for k, v in json.loads(quote[0]).items() if k not in ("rateId", "quote_id")
                    }
        result.append(card)
    return dict(items=result, more=len(rows) > 20)


@api_app.post("/api/admin/console/read")
def console_read():
    b = body()
    page = b.get("page")
    offset = b.get("offset", 0)
    if type(offset) != int or not 0 <= offset <= 10000000:
        raise Problem("Check the page.")
    with db._lock:
        c = db._conn
        role = role_of(request.tg_user["id"], c)
        if not role:
            raise Problem("Access revoked.", 403)
        if page == "ticket" and role == "Viewer":
            raise Problem("Insufficient permissions.", 403)
        if page == "rules" and role not in ("SuperAdmin", "Admin"):
            raise Problem("Insufficient permissions.", 403)
        if page == "overview":
            days = b.get("days", 1)
            if type(days) != int or days not in (0, 1, 7, 30):
                raise Problem("Check the period.")
            since = (utcnow().date() - timedelta(days=days - 1)).isoformat() if days else ""
            data = summary(c, since)
        elif page == "users":
            data = console_users(c, b, role, offset)
        elif page == "orders":
            data = console_orders(c, b, role, offset)
        elif page == "ticket" and role in ("SuperAdmin", "Admin", "Operator"):
            ticket = c.execute(
                """SELECT ticket_id,user_id,order_id,message,status,created_at,photo_id<>'' photo
                FROM support_tickets WHERE ticket_id=?""",
                (str(b.get("ticket", "")),),
            ).fetchone()
            if not ticket:
                raise Problem("Request not found.", 404)
            data = dict(ticket=dict(ticket))
        elif page == "rules":
            data = dict(config=rules(c), assets=list(ASSETS))
        else:
            raise Problem("Section not found.")
    return jsonify(ok=True, role=role, **data)


@api_app.post("/api/admin/console/photo")
def console_photo():
    import base64

    tid = body().get("ticket")
    if type(tid) != int or not 0 < tid < 2**63:
        raise Problem("Specify the request.")
    ticket = db_get_ticket(tid)
    if not ticket or not ticket["photo_id"]:
        raise Problem("Attachment not found.", 404)
    try:
        f = bot.get_file(ticket["photo_id"])
        if not f.file_size or f.file_size > 2000000:
            raise ValueError
        data = bot.download_file(f.file_path)
        if not data.startswith(bytes.fromhex("ffd8ff")) or len(data) > 2000000:
            raise ValueError
    except Exception:
        raise Problem("Could not get the photo from Telegram.", 502) from None
    with tx():
        db._insert_admin_audit_locked(request.tg_user["id"], "Admin", "ticket.preview", "ticket", tid)
    return jsonify(ok=True, image=base64.b64encode(data).decode("ascii"))


def setting_update(c, b):
    cfg = rules(c)
    if b["action"] == "pair":
        a, z = b.get("give"), b.get("get")
        pair_params(a, z, "standard")
        low, high = [str(b.get(k, "")).strip().replace(",", ".") for k in ("min", "max")]
        if any(v and not re.fullmatch(r"[0-9]{1,23}(?:\.[0-9]{1,18})?", v) for v in (low, high)):
            raise Problem("Enter positive limits.")
        if high and Decimal(high) <= Decimal(0) or low and high and Decimal(low) > Decimal(high):
            raise Problem("Check the range.")
        cfg.setdefault("pairs", {})[a + " → " + z] = dict(
            min=low, max=high, disabled=b.get("disabled") is True
        )
    else:
        for key in ("maintenance", "pause_exchange", "pause_wallets", "pause_favorites", "pause_fixed"):
            cfg[key] = b.get(key) is True
        for key in ("welcome", "rejected", "status", "reminder"):
            cfg[key] = str(b.get(key, "")).strip()
            if len(cfg[key]) > 400:
                raise Problem("Maximum 400 characters per template.")
        for key, lo, hi in (("ttl", 15, 90), ("poll", 15, 90), ("alert", 1, 100)):
            if type(b.get(key)) != int or not lo <= b[key] <= hi:
                raise Problem("Check the timers and threshold.")
            cfg[key] = b[key]
    c.execute(
        "INSERT OR REPLACE INTO system_settings VALUES('console',?,?)",
        (json.dumps(cfg, ensure_ascii=False), now_str()),
    )
    with _range_lock:
        _range_cache.clear()
    return cfg


@api_app.post("/api/admin/console/write")
def console_write():
    b = body()
    actor = request.tg_user["id"]
    key, action = str(b.get("key", "")), str(b.get("action", ""))
    if not re.fullmatch("[a-f0-9]{32}", key) or b.get("confirmed") is not True:
        raise Problem("Confirm the action.")
    target = str(b.get("target", "")).strip()[:64]
    note = str(b.get("note", "")).strip()
    if len(note) > 1000:
        raise Problem("Maximum 1,000 characters.")
    before, after = None, None
    with tx() as c:
        role = role_of(actor, c)
        if role not in ("SuperAdmin", "Admin") and not (
            role == "Operator" and action in ("note", "assign", "sync", "close", "notify", "reply")
        ):
            raise Problem("Insufficient permissions.", 403)
        if not c.execute(
            "INSERT OR IGNORE INTO management_actions VALUES(?,?,?)", (actor, key, now_str())
        ).rowcount:
            raise Problem("Action already accepted. Refresh the data.", 409)
        if action in ("role", "ban", "unban", "reset", "notify", "limit"):
            if not re.fullmatch("[1-9][0-9]{0,15}", target) or not account(c, target):
                raise Problem("User not found.")
            previous = role_of(target, c)
            if action != "notify" and (target in ADMIN_IDS or previous and role != "SuperAdmin"):
                raise Problem("Protected account.", 403)
        if action == "role":
            new = b.get("role")
            if role != "SuperAdmin" or new not in ("", "Admin", "Operator", "Viewer"):
                raise Problem("Only the owner can grant permissions.", 403)
            if db_blocked_in(c, target):
                raise Problem("Unblock the user first.")
            before, after = previous, new
            c.execute("DELETE FROM staff WHERE uid=?", (target,))
            if new:
                c.execute("INSERT INTO staff VALUES(?,?)", (target, new))
        elif action == "limit":
            limit = b.get("limit")
            if type(limit) != int or not 0 <= limit <= 100000:
                raise Problem("Allowed limit from 0 to 100000.")
            before, after = usage(c, target)[0], limit
            c.execute(
                "INSERT INTO directory(uid,daily_limit) VALUES(?,?) ON CONFLICT(uid) DO UPDATE SET daily_limit=excluded.daily_limit",
                (target, limit),
            )
        elif action in ("ban", "unban", "reset"):
            old = c.execute("SELECT reason,expires FROM blocked_users WHERE user_id=?", (target,)).fetchone()
            before = dict(old) if old else {}
            if action == "ban":
                hours = b.get("hours", 0)
                if not note or type(hours) != int or not 0 <= hours <= 87600:
                    raise Problem("Specify the reason and block duration in hours.")
                until = (utcnow() + timedelta(hours=hours)).isoformat(timespec="seconds") if hours else ""
                c.execute(
                    "INSERT OR REPLACE INTO blocked_users(user_id,reason,blocked_at,blocked_by,expires) VALUES(?,?,?,?,?)",
                    (target, note, now_str(), actor, until),
                )
                after = dict(reason=note, expires=until)
            elif action == "unban":
                c.execute("DELETE FROM blocked_users WHERE user_id=?", (target,))
                after = {"blocked": False}
            else:
                after = {"reset": now_str()}
        elif action in ("note", "assign", "close", "sync"):
            order = c.execute("SELECT user_id,status FROM orders WHERE order_id=?", (target,)).fetchone()
            if not order:
                raise Problem("No such order.", 404)
            c.execute("INSERT OR IGNORE INTO work_items(oid) VALUES(?)", (target,))
            before = dict(c.execute("SELECT * FROM work_items WHERE oid=?", (target,)).fetchone())
            if action == "assign":
                operator = str(b.get("operator", ""))
                if (role == "Operator" and operator != actor) or (
                    operator and role_of(operator, c) not in ("Operator", "Admin", "SuperAdmin")
                ):
                    raise Problem("Enter the staff ID.")
                c.execute("UPDATE work_items SET operator=?,stage='open' WHERE oid=?", (operator, target))
            if action in ("note", "close"):
                if not note:
                    raise Problem("Add a note.")
                c.execute("INSERT INTO team_notes VALUES(?,?,?,?)", (target, actor, now_str(), note))
                if action == "close":
                    c.execute("UPDATE work_items SET stage='closed' WHERE oid=?", (target,))
            after = dict(c.execute("SELECT * FROM work_items WHERE oid=?", (target,)).fetchone())
            if note:
                after["note"] = note
        elif action in ("cancel", "revision"):
            r = c.execute("SELECT * FROM intents WHERE case_id=? AND state='pending'", (target,)).fetchone()
            if not r or not note:
                raise Problem("An active review and a reason are required.", 409)
            before, after = "pending", dict(state="cancelled", reason=note)
            finish_intent(c, r["quote_id"], "cancelled")
            c.execute(
                "UPDATE aml_cases SET reviewed_at=?,reviewed_by=?,review_note=? WHERE case_id=?",
                (now_str(), actor, note, target),
            )
            message = (
                "Request a new quote with the corrections" if action == "revision" else "Review cancelled"
            )
            queue(
                c, r["user_id"], "case:" + key, "system", data={"text": f"AML-{target} · {message}. {note}"}
            )
        elif action in ("pair", "rules"):
            before = rules(c)
            after = setting_update(c, b)
        elif action == "reply":
            ticket = c.execute("SELECT * FROM support_tickets WHERE ticket_id=?", (target,)).fetchone()
            if (
                not ticket
                or ticket["status"] not in ("open", "delivery_failed")
                or not note
                or not ticket["user_id"].isdigit()
            ):
                raise Problem("An open ticket and reply text are required.", 409)
            c.execute(
                "UPDATE support_tickets SET status='queued',updated_at=? WHERE ticket_id=?",
                (now_str(), target),
            )
            queue(
                c,
                ticket["user_id"],
                "notice:" + key + ":" + ticket["user_id"],
                "system",
                data={"text": f"Support reply · #{target}\n{note}", "ticket": target},
            )
            before, after = ticket["status"], "queued"
        elif action in ("notify", "broadcast"):
            if not note:
                raise Problem("Enter text.")
            stamp = now_str()
            if b.get("at"):
                dt = provider_date(b["at"])
                if not utcnow() < dt < utcnow() + timedelta(days=366):
                    raise Problem("Choose a time within one year.")
                stamp = dt.isoformat(timespec="seconds")
            segment = b.get("segment", "all")
            if segment not in ("all", "registered", "guest", "vip"):
                raise Problem("Check the audience.")
            if action == "notify":
                recipients = [target]
            else:
                recipients = [
                    r[0]
                    for r in c.execute(
                        """SELECT a.user_id FROM accounts a LEFT JOIN directory d ON a.user_id=d.uid
                    WHERE a.promo_opt_in=1 AND a.user_id NOT GLOB '*[^0-9]*' AND NOT EXISTS
                    (SELECT 1 FROM blocked_users x WHERE x.user_id=a.user_id AND (expires='' OR expires>?))
                    AND (coalesce(a.vip_until,'')<=? OR a.hide_bot_ads=0)
                    AND (?='all' OR (?='registered' AND coalesce(d.registered,'')<>'') OR
                    (?='guest' AND coalesce(d.registered,'')='') OR (?='vip' AND a.vip_until>?))""",
                        (stamp, stamp, segment, segment, segment, segment, stamp),
                    )
                ]
            if not recipients:
                raise Problem("No subscribers in this segment.")
            for uid in recipients:
                event = "notice:" + key + ":" + uid
                queue(c, uid, event, "promo" if action == "broadcast" else "system", data={"text": note})
                c.execute(
                    "UPDATE notification_outbox SET next_attempt_at=? WHERE event_key=?", (stamp, event)
                )
            after = dict(
                total=len(recipients), scheduled=stamp, segment=segment, batch=key, digest=digest(note)
            )
        else:
            raise Problem("Action unavailable.")
        if action in ("ban", "reset", "role"):
            c.execute(
                "INSERT INTO directory(uid,revoked) VALUES(?,?) ON CONFLICT(uid) DO UPDATE SET revoked=excluded.revoked",
                (target, int(time.time())),
            )
            c.execute(
                """UPDATE quotes SET rate_expires_at=? WHERE user_id=? AND NOT EXISTS
                (SELECT 1 FROM intents i WHERE i.quote_id=quotes.quote_id)""",
                (now_str(), target),
            )
        db._insert_admin_audit_locked(actor, role, "console." + action, "console", target, before, after)
    if action in ("ban", "reset", "role"):
        pop_user_state(int(target))
    if action == "sync":
        current = sync_order(order["user_id"], target)
        after = dict(status=current["status"], stale=bool(current["poll_failures"]))
    return jsonify(ok=True, result=after)


def db_blocked_in(c, uid):
    return bool(
        c.execute(
            "SELECT 1 FROM blocked_users WHERE user_id=? AND (expires='' OR expires>?)", (str(uid), now_str())
        ).fetchone()
    )


@api_app.get("/api/admin/console/health")
def console_health():
    throttle(("health", request.tg_user["id"]), 4)

    def probe(name):
        try:
            if name == "Telegram":
                return bool(bot.get_me())
            if name == "Stripe Checkout":
                if not STRIPE:
                    return False
                response = requests.get("https://api.stripe.com/v1/checkout/sessions",
                    params={"limit":1},headers={"Authorization":"Bearer "+STRIPE},
                    timeout=(3,5),allow_redirects=False)
                return response.status_code == 200 and response.json().get("object") == "list"
            if name == "ChangeNOW":
                cn_get("/exchange/range", pair_params("BTC", "ETH", "standard"))
                return True
            return bool(
                FIREBASE_PROJECT_ID
                and requests.get(
                    "https://www.googleapis.com/robot/v1/metadata/x509/securetoken@system.gserviceaccount.com",
                    timeout=5,
                    allow_redirects=False,
                ).status_code
                == 200
            )
        except Exception:
            return False

    names = ["Telegram", "ChangeNOW", "Firebase · certificates", "Stripe Checkout"]
    with ThreadPoolExecutor(len(names)) as pool:
        return jsonify(ok=True, checks=dict(zip(names, pool.map(probe, names))))


# VIP: one-time Stripe Checkout, UTC, persistent reconciliation and notification outbox.
STANDARD = Decimal(os.getenv("STANDARD_FEE_PERCENT","0.4"))
HALF = STANDARD / 2
if not 0 < STANDARD < 100 or Decimal(os.getenv("VIP_FEE_PERCENT",str(HALF))) != HALF:
    raise RuntimeError("VIP_FEE_PERCENT must be half of STANDARD_FEE_PERCENT")
# ChangeNOW includes the partner fee in its quote. Never deduct it a second time.
VIP_KEY = os.getenv("CHANGENOW_VIP_API_KEY","").strip() or CHANGENOW_API_KEY
VIP_DISCOUNT_ENABLED = VIP_KEY != CHANGENOW_API_KEY
VIP_FEE = HALF if VIP_DISCOUNT_ENABLED else STANDARD
STRIPE = os.getenv("STRIPE_SECRET_KEY","").strip()
HOOK = os.getenv("STRIPE_WEBHOOK_SECRET","").strip()
PLANS = {}
for code, days, price in (("1m",30,9),("6m",180,45),("1y",365,79)):
    cents = Decimal(os.getenv("VIP_PRICE_"+code.upper()+"_EUR",str(price))) * 100
    if cents <= 0 or cents != int(cents):
        raise RuntimeError("Check prices for VIP")
    PLANS[code] = (days,int(cents),os.getenv("STRIPE_PRICE_"+code.upper(),"").strip())

with tx() as c:
    db._ensure_columns("accounts", {"vip_alerts":"INTEGER NOT NULL DEFAULT 1"})
    db._ensure_columns("support_tickets", {"priority":"INTEGER NOT NULL DEFAULT 0"})
    c.execute("""CREATE TABLE IF NOT EXISTS vip_invoices(
        id TEXT PRIMARY KEY, uid TEXT NOT NULL, plan TEXT NOT NULL, days INTEGER NOT NULL,
        cents INTEGER NOT NULL, price TEXT NOT NULL, status TEXT NOT NULL,
        created INTEGER NOT NULL, expires INTEGER NOT NULL, sid TEXT UNIQUE, url TEXT,
        checked INTEGER DEFAULT 0, paid_at INTEGER)""")
    c.execute("CREATE UNIQUE INDEX IF NOT EXISTS vip_pending ON vip_invoices(uid,plan) WHERE status='pending'")
    c.execute("CREATE INDEX IF NOT EXISTS vip_recent ON vip_invoices(uid,created)")
    c.execute("CREATE TABLE IF NOT EXISTS vip_commands(k TEXT PRIMARY KEY)")
    c.execute("CREATE INDEX IF NOT EXISTS ix_vip_expiry ON accounts(vip_until) WHERE vip_until IS NOT NULL")

def premium(c,uid):
    return flags(c,uid)["is_registered"] and vip(account(c,uid))["is_vip"]

def terms(c,uid):
    active = premium(c,uid)
    return dict(active=active, fee=str(VIP_FEE if active else STANDARD),
                daily=usage(c,uid)[0], history=500 if active else 100)

def check_tier(c,uid,q=None):
    t = terms(c,uid)
    if q is not None and (q.get("partnerVIP") != t["active"] or q.get("feePercent") != t["fee"]
                          or q.get("usesVipKey", q.get("partnerVIP")) != (t["active"] and VIP_DISCOUNT_ENABLED)):
        raise Problem("Conditions changed. Refresh the quote.",409)
    return t

def subscription_change(c,uid,actor,action,days,ref):
    if actor != "stripe" and actor not in ADMIN_IDS:
        raise Problem("Access denied.",403)
    # A confirmed payment can arrive after deactivation. Credit its days without
    # restoring the account or bypassing the required registration.
    if days and actor != "stripe":
        require_exchange(uid,c)
    row = account(c,uid)
    if not row:
        raise Problem("Profile not found.")
    old = row["vip_until"]
    try:
        until = (max(utcnow(),parse_created_at(old) or utcnow())+timedelta(days=days)) if days else None
    except OverflowError:
        raise Problem("Duration too long.") from None
    end = until.isoformat() if until else None
    c.execute("UPDATE accounts SET vip_until=?,revision=revision+1 WHERE user_id=?",(end,uid))
    db._insert_admin_audit_locked(actor,"Provider" if actor=="stripe" else "Admin","vip."+action,
        "user",uid,dict(vip_until=old),dict(vip_until=end,reference=ref))
    msg = "VIP active until "+until.strftime("%d.%m.%Y %H:%M UTC") if until else "VIP disabled. Standard terms apply."
    if not row["deleted_at"] and not db_blocked_in(c,uid):
        queue(c,uid,"vip:"+ref,"system",data={"text":msg})
    return msg

def expire_invoices(c):
    c.execute("UPDATE vip_invoices SET status='expired' WHERE status='pending' AND expires<=?",(int(time.time()),))

def invoices(c,uid):
    expire_invoices(c)
    return [dict(r) for r in c.execute("""SELECT id,plan,cents,status,created,expires,
        CASE WHEN status='pending' THEN url END payment_url FROM vip_invoices
        WHERE uid=? ORDER BY (status IN ('pending','processing')) DESC,created DESC,rowid DESC""",(uid,))]

def vip_config_errors(plan=None):
    # Return setting names only. A missing price must not block other plans.
    missing = []
    if not STRIPE:
        missing.append("STRIPE_SECRET_KEY")
    if not HOOK:
        missing.append("STRIPE_WEBHOOK_SECRET")
    for code, (_, _, price_id) in PLANS.items():
        if (plan is None or plan == code) and not price_id:
            missing.append("STRIPE_PRICE_" + code.upper())
    return "Missing " + ", ".join(missing) if missing else ""


def stripe_call(path,data=None,key=None):
    headers={"Authorization":"Bearer "+STRIPE}
    if key:
        headers["Idempotency-Key"]=key
    try:
        r=requests.request("GET" if data is None else "POST",
            "https://api.stripe.com/v1/checkout/sessions"+path,headers=headers,data=data,
            timeout=(3,9),allow_redirects=False)
        if r.status_code != 200:
            # Never log the body, Authorization, or the Checkout URL.
            request_id = r.headers.get("Request-Id", "")
            logging.error("vip_stripe HTTP=%s request_id=%s", r.status_code,
                          request_id if re.fullmatch(r"req_[A-Za-z0-9]{1,80}", request_id) else "-")
            if key and r.status_code in (400,401,403,404):
                with tx() as c:
                    c.execute("UPDATE vip_invoices SET status='failed' WHERE id=? AND sid IS NULL AND status='pending'",(key,))
            raise Problem("Stripe rejected the request. Check the invoice later.",503,"stripe_http_error")
        return r.json()
    except (ValueError,requests.RequestException) as exc:
        logging.error("vip_stripe %s", type(exc).__name__)
        raise Problem("Stripe is unavailable. Check the invoice later.",503,"stripe_unavailable") from None

def reconcile(i,s,event_type=""):
    if (not isinstance(s,dict) or s.get("client_reference_id")!=i["id"] or s.get("currency")!="eur" or
        s.get("amount_total")!=i["cents"] or s.get("mode")!="payment" or
        not isinstance(s.get("metadata"),dict) or s["metadata"].get("uid")!=i["uid"] or
        not isinstance(s.get("id"),str) or not re.fullmatch("cs_[a-zA-Z0-9_]+",s["id"])):
        raise Problem("Stripe invoice details do not match. Payment stopped.",409)
    url=s.get("url") or ""
    if not isinstance(url,str) or (url and not url.startswith("https://checkout.stripe.com/")):
        raise Problem("Invalid Stripe link.",502)
    if s.get("status") not in ("open","complete","expired"):
        raise Problem("Unable to confirm the payment status.",502)
    with tx() as c:
        row=c.execute("SELECT * FROM vip_invoices WHERE id=?",(i["id"],)).fetchone()
        if row["sid"] and row["sid"]!=s["id"]:
            raise Problem("Session mismatch.",409)
        if row["status"]=="paid":
            return
        if s.get("payment_status")=="paid" and s.get("status")=="complete":
            state="paid"
        elif row["status"]=="failed":
            return
        elif event_type=="checkout.session.async_payment_failed":
            state="failed"
        elif s["status"]=="complete":
            # Delayed methods can settle after the Checkout session has closed.
            state="processing"
        elif row["status"]=="processing":
            return
        else:
            state="expired" if s["status"]=="expired" else row["status"]
        c.execute("UPDATE vip_invoices SET sid=?,url=?,checked=? WHERE id=?",
                  (s["id"],url if state=="pending" else "",int(time.time()),i["id"]))
        if state=="paid":
            approve(c,row,"stripe")
        elif state!=row["status"]:
            c.execute("UPDATE vip_invoices SET status=? WHERE id=?",(state,i["id"]))

def approve(c,i,actor):
    if not i or i["status"]=="paid":
        raise Problem("Invoice missing or already confirmed.")
    if actor!="stripe" and (actor not in ADMIN_IDS or i["status"]!="pending" or not i["sid"] or i["expires"]<=time.time()):
        raise Problem("Only a valid invoice can be approved.")
    msg=subscription_change(c,i["uid"],actor,"approve",i["days"],i["id"])
    c.execute("UPDATE vip_invoices SET status='paid',paid_at=? WHERE id=?",(int(time.time()),i["id"]))
    return msg

@api_app.post("/api/vip/invoice")
def vip_invoice():
    uid=request.tg_user["id"]
    plan=body().get("plan")
    if not isinstance(plan,str) or plan not in PLANS:
        raise Problem("Choose a plan.")
    days,cents,price=PLANS[plan]
    with tx() as c:
        require_exchange(uid,c)
        issue = vip_config_errors(plan)
        if issue:
            logging.error("vip_config plan=%s %s", plan, issue)
            message = "VIP payment is temporarily unavailable. Contact support."
            if uid == TYNEX_OWNER_ID:
                message = "Check variables in Render. " + issue + "."
            raise Problem(message,503,"vip_config")
        expire_invoices(c)
        now=int(time.time())
        waiting=c.execute("""SELECT id,plan,cents,status,expires AS expires_at,NULL AS payment_url
            FROM vip_invoices WHERE uid=? AND plan=? AND status='processing' LIMIT 1""",(uid,plan)).fetchone()
        if waiting:
            return jsonify(ok=True,**dict(waiting))
        c.execute("""INSERT OR IGNORE INTO vip_invoices(id,uid,plan,days,cents,price,status,created,expires)
            VALUES(?,?,?,?,?,?,'pending',?,?)""",(secrets.token_hex(16),uid,plan,days,cents,price,now,now+2100))
        i=c.execute("SELECT * FROM vip_invoices WHERE uid=? AND plan=? AND status='pending'",(uid,plan)).fetchone()
    if not i["sid"]:
        redirect=WEBAPP_URL+("&" if "?" in WEBAPP_URL else "?")+"open=vip"
        data={"mode":"payment","line_items[0][price]":i["price"],
              "line_items[0][quantity]":1,"client_reference_id":i["id"],"metadata[uid]":uid,
              "expires_at":i["expires"],"success_url":redirect,"cancel_url":redirect}
        reconcile(i,stripe_call("",data,i["id"]))
    with tx() as c:
        require_exchange(uid,c)
        expire_invoices(c)
        result=c.execute("""SELECT id,plan,cents,status,expires AS expires_at,
            CASE WHEN status='pending' THEN url END AS payment_url FROM vip_invoices
            WHERE uid=? AND id=?""",(uid,i["id"])).fetchone()
    return jsonify(ok=True,**dict(result))

_payment_locks = [threading.Lock() for _ in range(64)]

def check_payment(uid,iid):
    # Only successful reads advance checked. A timeout on the final check must be retried.
    lock=_payment_locks[hash(iid)%len(_payment_locks)]
    if not lock.acquire(blocking=False):
        return
    try:
        i=one("SELECT * FROM vip_invoices WHERE uid=? AND id=?",(uid,iid))
        if not i:
            raise Problem("Invoice not found.",404)
        if not i["sid"] or i["status"] in ("paid","failed") or time.time()-i["checked"]<10:
            return
        reconcile(i,stripe_call("/"+i["sid"]))
    finally:
        lock.release()

@api_app.get("/api/vip")
def vip_status():
    uid=request.tg_user["id"]
    require_exchange(uid)
    if request.args.get("check"):
        check_payment(uid,request.args["check"])
    with tx() as c:
        a=account(c,uid)
        return jsonify(ok=True,**terms(c,uid),until=vip(a)["vip_until"],alerts=bool(a["vip_alerts"]),
            standard=str(STANDARD),discounted=str(VIP_FEE),now=int(time.time()),invoices=invoices(c,uid),
            plans=[dict(code=k,days=v[0],cents=v[1]) for k,v in PLANS.items()])

@api_app.post("/api/vip/confirmation")
def vip_confirmation():
    uid = request.tg_user["id"]
    throttle(("vip_confirmation", uid), 5)
    with tx() as c:
        require_exchange(uid, c)
        row = c.execute("""SELECT id, days, cents, paid_at FROM vip_invoices
            WHERE uid=? AND id=? AND status='paid' AND paid_at IS NOT NULL""",
            (uid, str(body().get("id", "")))).fetchone()
    if not row:
        raise Problem("Confirmed payment not found.", 404)
    stamp = time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime(row["paid_at"]))
    content = (f"Tynex VIP | Payment confirmation\nInvoice: {row['id']}\n"
               f"Confirmed: {stamp}\nVIP duration: {row['days']} days\n"
               f"Plan price: EUR {row['cents']/100:.2f}\nStatus: Paid\n")
    doc = io.BytesIO(content.encode("utf-8"))
    doc.name = f"tynex-vip-{row['id']}.txt"
    bot.send_document(int(uid), doc, caption="Tynex VIP payment confirmation")
    return jsonify(ok=True)

@api_app.post("/api/vip/alerts")
def vip_alerts():
    uid=request.tg_user["id"]
    with tx() as c:
        require_exchange(uid,c)
        enabled=body().get("enabled")
        if not premium(c,uid) or type(enabled)!=bool:
            raise Problem("An active subscription is required.",403)
        c.execute("UPDATE accounts SET vip_alerts=? WHERE user_id=?",(enabled,uid))
    return jsonify(ok=True)

@api_app.post("/stripe/webhook")
def stripe_webhook():
    raw=request.get_data()
    pairs=[p.split("=",1) for p in request.headers.get("Stripe-Signature","").split(",") if "=" in p]
    stamp=dict(pairs).get("t","")
    expected=hmac.new(HOOK.encode(),stamp.encode()+b"."+raw,hashlib.sha256).hexdigest()
    if not HOOK or not re.fullmatch("[0-9]{10}",stamp) or abs(time.time()-int(stamp))>300 or not any(
            k=="v1" and hmac.compare_digest(v.encode(),expected.encode()) for k,v in pairs):
        return "",400
    try:
        e=json.loads(raw)
        if not isinstance(e,dict) or not isinstance(e.get("type"),str):
            return "",400
    except ValueError:
        return "",400
    if "livemode" in e and e["livemode"] != ("_live_" in STRIPE):
        return "",400
    if e["type"] in ("checkout.session.completed","checkout.session.expired",
                     "checkout.session.async_payment_succeeded","checkout.session.async_payment_failed"):
        s=e["data"].get("object") if isinstance(e.get("data"),dict) else None
        if not isinstance(s,dict):
            return "",400
        if not isinstance(s.get("client_reference_id"),str):
            return "",200
        i=one("SELECT * FROM vip_invoices WHERE id=?",(s.get("client_reference_id"),))
        if i:
            reconcile(i,s,e["type"])
    return "",200

def queue_vip_reminders(c):
    now = utcnow()
    tomorrow = (now + timedelta(days=1)).isoformat()
    for uid, end in c.execute("""SELECT user_id,vip_until FROM accounts WHERE
            vip_alerts=1 AND deleted_at IS NULL AND vip_until>? AND vip_until<=?
            AND NOT EXISTS (SELECT 1 FROM notification_outbox
                WHERE event_key='vip:week:'||accounts.user_id||':'||accounts.vip_until)
            ORDER BY vip_until LIMIT 100""",
            (tomorrow, (now+timedelta(days=7)).isoformat())).fetchall():
        queue(c,uid,f"vip:week:{uid}:{end}","vip_reminder",data={"until":end,"week":True})
    for uid, end in c.execute("""SELECT user_id,vip_until FROM accounts WHERE
            vip_alerts=1 AND deleted_at IS NULL AND vip_until>? AND vip_until<=?
            AND NOT EXISTS (SELECT 1 FROM notification_outbox
                WHERE event_key='vip:end:'||accounts.user_id||':'||accounts.vip_until)
            ORDER BY vip_until LIMIT 100""",(now.isoformat(),(now+timedelta(days=1)).isoformat())).fetchall():
        queue(c,uid,f"vip:end:{uid}:{end}","vip_reminder",data={"until":end})


def vip_watch():
    next_reminder = 0
    after_row = last_row = 0
    while not stopping.wait(25):
        try:
            with tx() as c:
                expire_invoices(c)
                if time.monotonic() >= next_reminder:
                    queue_vip_reminders(c)
                    next_reminder = time.monotonic()+300
                # Finish one bounded pass before retrying failed checks. A batch of
                # unreachable sessions must not block every invoice behind them.
                if not after_row:
                    last_row=c.execute("SELECT COALESCE(MAX(rowid),0) FROM vip_invoices").fetchone()[0]
                now=int(time.time())
                batch=c.execute("""SELECT rowid,uid,id FROM vip_invoices WHERE rowid>? AND rowid<=?
                  AND sid IS NOT NULL AND
                  (status='pending' OR (status='expired' AND checked<=expires)
                   OR (status='processing' AND checked<?))
                  AND checked<? ORDER BY rowid LIMIT 9""",(after_row,last_row,now-300,now-55)).fetchall()
                after_row=batch[7][0] if len(batch)>8 else 0
            for _,uid,iid in batch[:8]:
                try:
                    check_payment(uid,iid)
                except Exception as exc:
                    monitor("vip_check_error",uid,type(exc).__name__)
        except Exception as exc:
            monitor("vip_check_error","",type(exc).__name__)


def vip_command(message):
    actor=str(message.from_user.id)
    parts=message.text.split()
    cmd=parts[0].split("@")[0]
    try:
        if cmd=="/vip":
            if not can_exchange(actor):
                return registration_prompt(actor,"vip")
            with db._lock:
                v=vip(account(db._conn,actor))
            status=("Active until "+parse_created_at(v["vip_until"]).strftime("%d.%m.%Y %H:%M UTC")) if v["is_vip"] else "Inactive"
            kb=types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton("VIP · Plans",web_app=types.WebAppInfo(url=section_link("vip"))))
            fee_text = (f"VIP halves the fee from {STANDARD}% to {VIP_FEE}%."
                        if VIP_DISCOUNT_ENABLED else "The fee is currently the same with or without VIP.")
            return bot.send_message(int(actor),f"VIP · {status}\nYour fee is {VIP_FEE if v['is_vip'] else STANDARD}%. Swaps are available without VIP. {fee_text}",reply_markup=kb)
        if actor not in ADMIN_IDS:
            raise Problem("Access denied.")
        if len(parts)!=(3 if cmd=="/vip_grant" else 2):
            raise Problem("Usage: /vip_grant ID days, /vip_revoke ID, /vip_info ID, /vip_approve invoice")
        target=parts[1]
        ref=f"chat:{actor}:{message.message_id}"
        with tx() as c:
            if cmd=="/vip_info":
                a=account(c,target)
                if not a:
                    raise Problem("Profile not found.")
                history=invoices(c,target)[:6]
                msg=f"Registered: {flags(c,target)['is_registered']} · VIP until {a['vip_until'] or '—'}\n"+("\n".join(
                    f"{r['id']} · €{r['cents']/100:.2f} · {r['status']}" for r in history) or "No invoices")
                db._insert_admin_audit_locked(actor,"Admin","vip.info","user",target)
            elif cmd=="/vip_approve":
                msg=approve(c,c.execute("SELECT * FROM vip_invoices WHERE id=?",(target,)).fetchone(),actor)
            else:
                if not re.fullmatch("[1-9][0-9]{0,15}",target):
                    raise Problem("Invalid ID.")
                if cmd=="/vip_grant" and not re.fullmatch("[1-9][0-9]{0,6}",parts[2]):
                    raise Problem("Enter a positive number of days.")
                if not c.execute("INSERT OR IGNORE INTO vip_commands VALUES(?)",(ref,)).rowcount:
                    raise Problem("Already completed.")
                msg=subscription_change(c,target,actor,cmd[5:],int(parts[2]) if cmd=="/vip_grant" else 0,ref)
    except Problem as exc:
        msg=str(exc)
    return bot.send_message(int(actor),msg)

def section_link(section):
    return WEBAPP_URL+("&" if "?" in WEBAPP_URL else "?")+"open="+section

def tier_limits(limits,active):
    result=dict(limits)
    if not active and result["maxAmount"] is not None:
        result["maxAmount"]=max(result["minAmount"],result["maxAmount"]/2)
    return result

def main():
    issue = vip_config_errors()
    if issue:
        logging.warning("vip_config %s", issue)

    def request_shutdown(signum, frame):
        stopping.set()

    signal.signal(signal.SIGTERM, request_shutdown)
    signal.signal(signal.SIGINT, request_shutdown)
    workers = []
    server = None
    try:
        server = create_api_server()
        for target in (
            vip_watch,
            status_watcher_loop,
            notification_dispatcher_loop,
            draft_cleanup_loop,
            backup_watcher_loop,
        ):
            worker = threading.Thread(target=target, daemon=True, name="tynex-" + target.__name__)
            worker.start()
            workers.append(worker)
        threading.Thread(target=server.run, daemon=True, name="tynex-api").start()
        threading.Thread(target=run_polling_forever, daemon=True, name="tynex-polling").start()
        stopping.wait()
    finally:
        stopping.set()
        try:
            bot.stop_polling()
            if server is not None:
                server.task_dispatcher.shutdown(timeout=35)
                server.close()
            bot.stop_bot()
            for worker in workers:
                worker.join()
        finally:
            db.close()


if __name__ == "__main__":
    main()
