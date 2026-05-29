"""
LINE Messaging API platform adapter for Hermes Agent.

A bundled platform plugin that runs an aiohttp webhook server, accepts LINE
webhook events (signature-verified), and relays messages to/from the agent
via the standard ``BasePlatformAdapter`` interface.

Design highlights
-----------------

**Reply token preferred, Push fallback.** LINE's reply token is single-use
and expires roughly 60 seconds after the inbound event. We try Reply first
(it's free) and fall back to the metered Push API when the token is absent,
expired, or rejected by the API.

**Slow-LLM postback button (optional).** When the LLM is still running past
``slow_response_threshold`` seconds (default 45, leaving 15s margin on the
60s reply-token TTL), we burn the original reply token to send a Template
Buttons bubble — the user taps it later to receive the cached answer via a
*fresh* reply token (also free). State machine: PENDING → READY → DELIVERED,
with ERROR for cancelled runs. Set the threshold to 0 to disable the
button and always Push-fallback instead.

**Three-allowlist gating.** Separate allowlists for users (U-prefixed),
groups (C-prefixed), and rooms (R-prefixed). ``LINE_ALLOW_ALL_USERS=true``
is a dev-only escape hatch.

**Media via public HTTPS.** LINE's Messaging API does *not* accept
binary uploads — images, audio, and video must be reachable HTTPS URLs.
We register registered tempfiles under ``/line/media/<token>/<filename>``
served by the same aiohttp app, with an allowed-roots traversal guard.
``LINE_PUBLIC_URL`` (e.g. ``https://my-tunnel.example.com``) overrides
the host:port construction so URLs are reachable when bind is 0.0.0.0
or behind a reverse proxy.

**5-message batching.** LINE accepts at most 5 message objects per
Reply/Push call; longer responses are smart-chunked at 4500 chars
(LINE per-bubble limit is 5000) and batched.

Synthesis credits
-----------------

This file is a synthesis of seven open community PRs adding LINE support
to Hermes Agent. It deliberately ports the *strongest* idea from each into
a single plugin-form module that requires zero core edits:

* PR #18153 (leepoweii)   — Template Buttons postback cache state machine,
  Markdown URL preservation, system-message bypass.
* PR #8398  (yuga-hashimoto) — media URL serving with traversal guard,
  send_voice / send_video, ``LINE_PUBLIC_URL`` env, macOS ``/tmp`` root.
* PR #16832 (jethac)      — config wiring style, voice/image tests.
* PR #21023 (perng)       — plugin-form skeleton (the only one already
  modeled on ``ADDING_A_PLATFORM.md``), reply→push fallback at 50s TTL,
  loading-animation indicator, source dispatcher.
* PR #14942 (soichiyo)    — Cloudflare-tunnel operating model (docs only).
* PR #14988 (David-0x221Eight) — text-first scope discipline.
* PR #6676  (liyoungc)    — Push-only mode (used as the ``threshold=0``
  fallback path here).
"""

from __future__ import annotations

import asyncio
import base64
import enum
import hashlib
import hmac
import json
import logging
import mimetypes
import os
import re
import shutil
import secrets
import subprocess
import sys
import tempfile
import time
import uuid
import yaml
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Awaitable, Callable, Dict, List, Optional, Set, Tuple
from urllib.parse import quote as _urlquote
from zoneinfo import ZoneInfo

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Lazy / function-level imports for gateway internals are NOT used here —
# the plugin discovery flow imports adapter.py late enough that gateway is
# already loaded.
# ---------------------------------------------------------------------------

from gateway.platforms.base import (
    BasePlatformAdapter,
    MessageEvent,
    MessageType,
    SendResult,
    cache_image_from_bytes,
)
from gateway.config import Platform
from gateway.session import SessionSource


# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

LINE_REPLY_URL = "https://api.line.me/v2/bot/message/reply"
LINE_PUSH_URL = "https://api.line.me/v2/bot/message/push"
LINE_LOADING_URL = "https://api.line.me/v2/bot/chat/loading/start"
LINE_CONTENT_URL_FMT = "https://api-data.line.me/v2/bot/message/{message_id}/content"
LINE_BOT_INFO_URL = "https://api.line.me/v2/bot/info"

# LINE Messaging API hard limits
LINE_PER_BUBBLE_CHARS = 5000  # Hard limit per text message object
LINE_SAFE_BUBBLE_CHARS = 4500  # Conservative limit for chunking
LINE_MAX_MESSAGES_PER_CALL = 5  # API rejects >5 messages per Reply/Push
LINE_REPLY_TOKEN_TTL_SECONDS = 50  # Conservative cap below LINE's ~60s

# Webhook hardening
WEBHOOK_BODY_MAX_BYTES = 1_048_576  # 1 MiB — webhooks are tiny JSON
DEFAULT_WEBHOOK_PORT = 8646
DEFAULT_WEBHOOK_PATH = "/line/webhook"
DEFAULT_MEDIA_PATH_PREFIX = "/line/media"

# Slow-LLM postback button defaults
DEFAULT_SLOW_RESPONSE_THRESHOLD = 45.0  # seconds; 0 disables
DEFAULT_PENDING_REPLY_TEXT = (
    "🤔 Still thinking. Tap below to fetch the answer when it's ready."
)
DEFAULT_BUTTON_LABEL = "Get answer"
DEFAULT_DELIVERED_TEXT = "Already replied ✅"
DEFAULT_INTERRUPTED_TEXT = "Run was interrupted before completion."

# Media defaults
MEDIA_TOKEN_TTL_SECONDS = 1800  # 30 minutes; LINE caches the URL aggressively
LINE_IMAGE_MAX_BYTES = 10 * 1024 * 1024  # 10 MB per LINE docs
LINE_AV_MAX_BYTES = 200 * 1024 * 1024  # 200 MB for voice/video

_EMPTY_PNG = (
    b"\x89PNG\r\n\x1a\n"
    b"\x00\x00\x00\rIHDR"
    b"\x00\x00\x00\x01"
    b"\x00\x00\x00\x01"
    b"\x08\x06\x00\x00\x00"
    b"\x1f\x15\xc4\x89"
    b"\x00\x00\x00\x0cIDATx\x9cc`\x00\x00\x00\x02\x00\x01"
    b"\xe2!\xbc3"
    b"\x00\x00\x00\x00IEND\xaeB`\x82"
)


def _expand_path(value: str | Path | None, *, base: Path | None = None) -> Optional[Path]:
    if value is None:
        return None
    text = str(value).strip()
    if not text:
        return None
    p = Path(text).expanduser()
    if not p.is_absolute() and base is not None:
        p = base / p
    return p.resolve()


@dataclass(frozen=True)
class _GroupRoute:
    chat_id: str
    project_root: Path
    upload_dir: Path
    label: str = ""


_FALLBACK_PNG_PREVIEW = bytes.fromhex(
    "89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c4"
    "890000000d49444154789c63000100000005000100377a7ff20000000049454e"
    "44ae426082"
)


# ---------------------------------------------------------------------------
# Markdown stripping (URL-preserving)
# ---------------------------------------------------------------------------

_MD_LINK_RE = re.compile(r"\[([^\]]+)\]\((https?://[^\s)]+)\)")
_MD_BOLD_RE = re.compile(r"\*\*(.+?)\*\*")
_MD_ITAL_RE = re.compile(r"(?<!\*)\*(?!\s)(.+?)(?<!\s)\*(?!\*)")
_MD_CODE_INLINE_RE = re.compile(r"`([^`]+)`")
_MD_CODE_BLOCK_RE = re.compile(r"```[a-zA-Z0-9_+-]*\n?(.*?)```", re.DOTALL)
_MD_HEADING_RE = re.compile(r"^#{1,6}\s+", re.MULTILINE)
_MD_BULLET_RE = re.compile(r"^[\s]*[-*+]\s+", re.MULTILINE)


def strip_markdown_preserving_urls(text: str) -> str:
    """Strip Markdown that LINE can't render, but keep URLs usable.

    LINE's text bubble has zero Markdown support — bold, italics, code
    fences, headings, and bullet markers all render as literal characters.
    URLs *are* auto-linked by the client, but only when they appear bare
    (not inside ``[label](url)`` syntax). This converts ``[label](url)``
    to ``label (url)`` so the URL remains tappable, then strips the rest.

    Source: PR #18153 (leepoweii) — adapted to keep code-block content
    visible (LINE users frequently want command snippets to land as
    plain text, not be eaten by the fence).
    """
    if not text:
        return text

    # Code blocks first — keep the inner content, drop the fences.
    def _unfence(m: re.Match) -> str:
        return m.group(1).rstrip("\n")
    text = _MD_CODE_BLOCK_RE.sub(_unfence, text)

    # Inline code: keep content, drop backticks.
    text = _MD_CODE_INLINE_RE.sub(r"\1", text)

    # Markdown links → "label (url)"
    text = _MD_LINK_RE.sub(lambda m: f"{m.group(1)} ({m.group(2)})", text)

    # Bold/italic markers — strip.
    text = _MD_BOLD_RE.sub(r"\1", text)
    text = _MD_ITAL_RE.sub(r"\1", text)

    # Headings (#, ##) and bullet markers — strip the prefix only.
    text = _MD_HEADING_RE.sub("", text)
    text = _MD_BULLET_RE.sub("• ", text)

    return text


def split_for_line(text: str, max_chars: int = LINE_SAFE_BUBBLE_CHARS) -> List[str]:
    """Split ``text`` into LINE-sized bubbles, preferring paragraph/line breaks.

    Returns at most ``LINE_MAX_MESSAGES_PER_CALL`` chunks; longer text is
    truncated with an ellipsis on the final chunk to keep the response
    deliverable in a single Reply/Push call.
    """
    if not text:
        return []
    if len(text) <= max_chars:
        return [text]

    chunks: List[str] = []
    remaining = text
    while remaining and len(chunks) < LINE_MAX_MESSAGES_PER_CALL:
        if len(remaining) <= max_chars:
            chunks.append(remaining)
            remaining = ""
            break
        # Try to break on the latest paragraph or newline within budget.
        cut = remaining.rfind("\n\n", 0, max_chars)
        if cut < int(max_chars * 0.5):
            cut = remaining.rfind("\n", 0, max_chars)
        if cut < int(max_chars * 0.5):
            cut = remaining.rfind(" ", 0, max_chars)
        if cut <= 0:
            cut = max_chars
        chunks.append(remaining[:cut].rstrip())
        remaining = remaining[cut:].lstrip()

    if remaining:
        # Truncate gracefully — caller already burned its 5-bubble budget.
        if chunks:
            tail = chunks[-1]
            if len(tail) > max_chars - 1:
                tail = tail[: max_chars - 1]
            chunks[-1] = tail.rstrip() + "…"
        else:
            chunks.append(remaining[: max_chars - 1] + "…")
    return chunks


# ---------------------------------------------------------------------------
# Webhook signature verification
# ---------------------------------------------------------------------------

def verify_line_signature(body: bytes, signature: str, channel_secret: str) -> bool:
    """Verify a LINE webhook's ``X-Line-Signature`` header.

    LINE signs the *raw* request body with HMAC-SHA256 keyed by the
    channel secret, then base64-encodes the digest. Constant-time
    comparison defends against timing oracles.
    """
    if not signature or not channel_secret or body is None:
        return False
    try:
        digest = hmac.new(
            channel_secret.encode("utf-8"),
            body,
            hashlib.sha256,
        ).digest()
        expected = base64.b64encode(digest).decode("utf-8")
    except Exception:
        return False
    return hmac.compare_digest(expected, signature)


# ---------------------------------------------------------------------------
# Cache state machine — slow-LLM postback flow
# ---------------------------------------------------------------------------

class State(enum.Enum):
    PENDING = "pending"  # button sent, LLM still running
    READY = "ready"      # LLM done, response cached, waiting for postback tap
    DELIVERED = "delivered"
    ERROR = "error"      # LLM raised / interrupted; cached error text waiting


@dataclass
class _CacheEntry:
    state: State
    payload: Any = None
    chat_id: str = ""
    created_at: float = field(default_factory=time.time)
    updated_at: float = field(default_factory=time.time)


class RequestCache:
    """In-memory cache for slow-LLM postback retrieval.

    PRs #18153 originally combined two TTLs — one for PENDING (24h) and
    a shorter one for READY/DELIVERED/ERROR (1h). We keep the same model
    here.
    """

    def __init__(
        self,
        ttl_seconds: int = 3600,
        pending_ttl_seconds: int = 86400,
    ) -> None:
        self._entries: Dict[str, _CacheEntry] = {}
        self._ttl = ttl_seconds
        self._pending_ttl = pending_ttl_seconds

    def register_pending(self, chat_id: str) -> str:
        rid = str(uuid.uuid4())
        self._entries[rid] = _CacheEntry(state=State.PENDING, chat_id=chat_id)
        return rid

    def get(self, request_id: str) -> Optional[_CacheEntry]:
        return self._entries.get(request_id)

    def set_ready(self, request_id: str, payload: Any) -> None:
        entry = self._entries.get(request_id)
        if entry is None or entry.state is not State.PENDING:
            return
        entry.state = State.READY
        entry.payload = payload
        entry.updated_at = time.time()

    def set_error(self, request_id: str, message: str) -> None:
        entry = self._entries.get(request_id)
        if entry is None or entry.state is not State.PENDING:
            return
        entry.state = State.ERROR
        entry.payload = message
        entry.updated_at = time.time()

    def mark_delivered(self, request_id: str) -> None:
        entry = self._entries.get(request_id)
        if entry is None or entry.state not in {State.READY, State.ERROR}:
            return
        entry.state = State.DELIVERED
        entry.updated_at = time.time()

    def find_pending_for_chat(self, chat_id: str) -> Optional[str]:
        for rid, entry in self._entries.items():
            if entry.state is State.PENDING and entry.chat_id == chat_id:
                return rid
        return None

    def prune(self) -> int:
        now = time.time()
        removed = 0
        for rid in list(self._entries.keys()):
            entry = self._entries[rid]
            if entry.state is State.PENDING:
                if now - entry.created_at > self._pending_ttl:
                    del self._entries[rid]
                    removed += 1
            else:
                if now - entry.updated_at > self._ttl:
                    del self._entries[rid]
                    removed += 1
        return removed


# ---------------------------------------------------------------------------
# Inbound dedup
# ---------------------------------------------------------------------------

class _MessageDeduplicator:
    """Bounded LRU of LINE webhook event IDs to ignore at-least-once retries."""

    def __init__(self, max_size: int = 1000) -> None:
        self._seen: Dict[str, float] = {}
        self._max = max_size

    def is_duplicate(self, event_id: str) -> bool:
        if not event_id:
            return False
        if event_id in self._seen:
            return True
        if len(self._seen) >= self._max:
            # Drop the oldest 10% so we don't trim on every insert.
            cutoff = sorted(self._seen.values())[len(self._seen) // 10 or 1]
            self._seen = {k: v for k, v in self._seen.items() if v > cutoff}
        self._seen[event_id] = time.time()
        return False


# ---------------------------------------------------------------------------
# Source / chat-id resolution
# ---------------------------------------------------------------------------

def _resolve_chat(source: Dict[str, Any]) -> Tuple[str, str]:
    """Return ``(chat_id, chat_type)`` from a LINE event ``source`` block.

    LINE sources are one of:
      * ``{"type": "user",  "userId":  "U..."}``  → 1:1 DM
      * ``{"type": "group", "groupId": "C...", "userId": "U..."}``  → group chat
      * ``{"type": "room",  "roomId":  "R...", "userId": "U..."}``  → multi-user room

    Source: PR #21023 (perng), unchanged.
    """
    src_type = (source or {}).get("type", "")
    if src_type == "group":
        return source.get("groupId", ""), "group"
    if src_type == "room":
        return source.get("roomId", ""), "room"
    if src_type == "user":
        return source.get("userId", ""), "dm"
    return "", "dm"


def _allowed_for_source(
    source: Dict[str, Any],
    *,
    allow_all: bool,
    user_ids: Set[str],
    group_ids: Set[str],
    room_ids: Set[str],
) -> bool:
    """Three-list gate — credit PR #18153."""
    if allow_all:
        return True
    src_type = (source or {}).get("type", "")
    if src_type == "user":
        uid = source.get("userId", "")
        return bool(uid) and uid in user_ids
    if src_type == "group":
        gid = source.get("groupId", "")
        return bool(gid) and gid in group_ids
    if src_type == "room":
        rid = source.get("roomId", "")
        return bool(rid) and rid in room_ids
    return False


def _group_text_is_allowed(
    text: str,
    *,
    mention_only: bool,
    keywords: Set[str],
) -> bool:
    """Return whether a LINE group/room text should reach the LLM.

    When mention_only is enabled, we *only* allow explicitly configured wake
    phrases that appear at the start of the message. A bare '@' is not enough.
    This prevents arbitrary mentions (e.g. @all / @123) from waking the bot.
    """
    if not mention_only:
        return True
    normalized = re.sub(r"\s+", "", (text or "")).casefold()
    if not normalized:
        return False
    normalized_keywords = {
        re.sub(r"\s+", "", keyword).casefold()
        for keyword in keywords
        if keyword and re.sub(r"\s+", "", keyword)
    }
    if not normalized_keywords:
        return False
    return any(normalized.startswith(keyword) for keyword in normalized_keywords)


# ---------------------------------------------------------------------------
# LINE Reply / Push HTTP client
# ---------------------------------------------------------------------------

class _LineClient:
    """Thin async wrapper around the LINE Messaging API.

    We use ``aiohttp`` directly to avoid a ``line-bot-sdk`` dependency
    (the SDK pulls in its own httpx pin and the ergonomic gain is small
    for the four endpoints we actually call).
    """

    def __init__(self, channel_access_token: str, *, timeout: float = 15.0) -> None:
        self._token = channel_access_token
        self._timeout = timeout
        self._headers = {
            "Authorization": f"Bearer {channel_access_token}",
            "Content-Type": "application/json",
        }

    async def reply(self, reply_token: str, messages: List[Dict[str, Any]]) -> None:
        import aiohttp
        timeout = aiohttp.ClientTimeout(total=self._timeout)
        async with aiohttp.ClientSession(timeout=timeout, trust_env=True) as session:
            async with session.post(
                LINE_REPLY_URL,
                headers=self._headers,
                json={"replyToken": reply_token, "messages": messages},
            ) as resp:
                if resp.status >= 400:
                    body = await resp.text()
                    raise RuntimeError(f"LINE reply {resp.status}: {body[:200]}")

    async def push(self, chat_id: str, messages: List[Dict[str, Any]]) -> None:
        import aiohttp
        timeout = aiohttp.ClientTimeout(total=self._timeout)
        async with aiohttp.ClientSession(timeout=timeout, trust_env=True) as session:
            async with session.post(
                LINE_PUSH_URL,
                headers=self._headers,
                json={"to": chat_id, "messages": messages},
            ) as resp:
                if resp.status >= 400:
                    body = await resp.text()
                    raise RuntimeError(f"LINE push {resp.status}: {body[:200]}")

    async def loading(self, chat_id: str, seconds: int = 60) -> None:
        """Loading indicator (DM only). LINE rejects this for groups/rooms."""
        if not chat_id or not chat_id.startswith("U"):
            return
        import aiohttp
        # LINE caps loadingSeconds in 5-step increments, max 60.
        clamped = max(5, min(60, (seconds // 5) * 5 or 5))
        try:
            timeout = aiohttp.ClientTimeout(total=5.0)
            async with aiohttp.ClientSession(timeout=timeout, trust_env=True) as session:
                await session.post(
                    LINE_LOADING_URL,
                    headers=self._headers,
                    json={"chatId": chat_id, "loadingSeconds": clamped},
                )
        except Exception as exc:  # best-effort; never raise
            logger.debug("LINE loading indicator failed: %s", exc)

    async def fetch_content(self, message_id: str) -> bytes:
        """Download an inbound media message's binary content."""
        import aiohttp
        url = LINE_CONTENT_URL_FMT.format(message_id=message_id)
        timeout = aiohttp.ClientTimeout(total=30.0)
        async with aiohttp.ClientSession(timeout=timeout, trust_env=True) as session:
            async with session.get(url, headers={"Authorization": f"Bearer {self._token}"}) as resp:
                if resp.status >= 400:
                    raise RuntimeError(f"LINE content {resp.status}")
                return await resp.read()

    async def get_bot_user_id(self) -> Optional[str]:
        """Fetch this channel's own userId so we can filter self-messages."""
        import aiohttp
        timeout = aiohttp.ClientTimeout(total=10.0)
        try:
            async with aiohttp.ClientSession(timeout=timeout, trust_env=True) as session:
                async with session.get(LINE_BOT_INFO_URL, headers=self._headers) as resp:
                    if resp.status >= 400:
                        return None
                    data = await resp.json()
                    return data.get("userId")
        except Exception:
            return None


# ---------------------------------------------------------------------------
# Message builders
# ---------------------------------------------------------------------------

def _text_message(text: str) -> Dict[str, Any]:
    """Build a LINE text message object, capped to per-bubble max."""
    if len(text) > LINE_PER_BUBBLE_CHARS:
        text = text[: LINE_PER_BUBBLE_CHARS - 1] + "…"
    return {"type": "text", "text": text}


def _image_message(original_url: str, preview_url: Optional[str] = None) -> Dict[str, Any]:
    return {
        "type": "image",
        "originalContentUrl": original_url,
        "previewImageUrl": preview_url or original_url,
    }


def _audio_message(url: str, duration_ms: int = 1000) -> Dict[str, Any]:
    return {
        "type": "audio",
        "originalContentUrl": url,
        "duration": int(duration_ms),
    }


def _video_message(url: str, preview_url: str) -> Dict[str, Any]:
    return {
        "type": "video",
        "originalContentUrl": url,
        "previewImageUrl": preview_url,
    }


def build_postback_button_message(
    text: str, button_label: str, request_id: str
) -> Dict[str, Any]:
    """Template Buttons message — the slow-LLM postback bubble.

    From PR #18153 (leepoweii). Template Buttons stay tappable from chat
    history, unlike Quick Reply chips which are dismissed the moment any
    new message arrives in the chat.

    LINE limits: ``text`` ≤ 160 chars, ``altText`` ≤ 400 chars.
    """
    truncated = text if len(text) <= 160 else text[:157] + "..."
    alt = text if len(text) <= 400 else text[:397] + "..."
    return {
        "type": "template",
        "altText": alt,
        "template": {
            "type": "buttons",
            "text": truncated,
            "actions": [
                {
                    "type": "postback",
                    "label": button_label[:20] or "Get answer",
                    "data": json.dumps(
                        {"action": "show_response", "request_id": request_id}
                    ),
                    "displayText": button_label[:300] or "Get answer",
                }
            ],
        },
    }


# Prefixes the gateway uses for system busy-acks (interrupting / queued /
# steered). When the postback cache has a PENDING entry we *bypass* the
# cache for these so they reach the user as visible bubbles instead of
# being silently swallowed. From PR #18153.
_SYSTEM_BYPASS_PREFIXES: Tuple[str, ...] = (
    "⚡ Interrupting",
    "⏳ Queued",
    "⏩ Steered",
    "💾",  # background-review summary
)


def _is_system_bypass(content: str) -> bool:
    if not content:
        return False
    return any(content.startswith(p) for p in _SYSTEM_BYPASS_PREFIXES)


# ---------------------------------------------------------------------------
# Configuration helpers
# ---------------------------------------------------------------------------

def _csv_set(value: str) -> Set[str]:
    if not value:
        return set()
    return {
        x.strip().strip("\"'")
        for x in value.split(",")
        if x.strip().strip("\"'")
    }


def _truthy_env(name: str, default: bool = False) -> bool:
    v = os.getenv(name)
    if v is None:
        return default
    return v.strip().strip("\"'").lower() in {"1", "true", "yes", "on"}


# ---------------------------------------------------------------------------
# Adapter
# ---------------------------------------------------------------------------

class LineAdapter(BasePlatformAdapter):
    """LINE Messaging API gateway adapter."""

    # LINE has its own message-edit story (none) — we always send fresh
    # bubbles, never edit, so REQUIRES_EDIT_FINALIZE stays False.

    def __init__(self, config, **kwargs):
        platform = Platform("line")
        super().__init__(config=config, platform=platform)

        extra = getattr(config, "extra", {}) or {}

        # Credentials
        self.channel_access_token = (
            os.getenv("LINE_CHANNEL_ACCESS_TOKEN")
            or extra.get("channel_access_token", "")
        )
        self.channel_secret = (
            os.getenv("LINE_CHANNEL_SECRET")
            or extra.get("channel_secret", "")
        )

        # Webhook server
        self.webhook_host = os.getenv("LINE_HOST") or extra.get("host", "0.0.0.0")
        try:
            self.webhook_port = int(
                os.getenv("LINE_PORT") or extra.get("port", DEFAULT_WEBHOOK_PORT)
            )
        except (TypeError, ValueError):
            self.webhook_port = DEFAULT_WEBHOOK_PORT
        self.webhook_path = extra.get("webhook_path", DEFAULT_WEBHOOK_PATH)

        # Public base URL — required for media sending when bind isn't
        # publicly reachable.
        self.public_base_url = (
            os.getenv("LINE_PUBLIC_URL")
            or extra.get("public_url", "")
            or ""
        ).rstrip("/")

        self._default_project_root = _expand_path(
            os.getenv("TERMINAL_CWD")
            or extra.get("project_root")
            or os.getcwd(),
        ) or Path(os.getcwd()).resolve()
        self.group_routing_file = _expand_path(
            os.getenv("LINE_GROUP_ROUTING_FILE")
            or extra.get("group_routing_file")
            or extra.get("group_profiles_file")
            or (self._default_project_root / "groups.yaml"),
        )
        self._group_routes = self._load_group_routes(self.group_routing_file)
        self._default_group_route = self._build_group_route("__default__", self._default_project_root, label="")
        self._group_upload_dirs = {
            route.upload_dir
            for route in [*self._group_routes.values(), self._default_group_route]
            if getattr(route, "upload_dir", None)
        }
        self.allow_all = _truthy_env(
            "LINE_ALLOW_ALL_USERS", bool(extra.get("allow_all_users", False))
        )
        self.allowed_users = _csv_set(
            os.getenv("LINE_ALLOWED_USERS", "")
        ) | set(extra.get("allowed_users", []))
        self.allowed_groups = _csv_set(
            os.getenv("LINE_ALLOWED_GROUPS", "")
        ) | set(extra.get("allowed_groups", []))
        self.allowed_rooms = _csv_set(
            os.getenv("LINE_ALLOWED_ROOMS", "")
        ) | set(extra.get("allowed_rooms", []))

        self.group_mention_only = _truthy_env(
            "LINE_GROUP_MENTION_ONLY", bool(extra.get("group_mention_only", False))
        )
        self.group_mention_keywords = _csv_set(
            os.getenv("LINE_GROUP_MENTION_KEYWORDS", "")
        ) | set(extra.get("group_mention_keywords", []))
        self.group_order_capture_trigger = _truthy_env(
            "LINE_GROUP_ORDER_CAPTURE_TRIGGER", bool(extra.get("group_order_capture_trigger", False))
        )

        # Slow-LLM postback button threshold
        try:
            self.slow_response_threshold = float(
                os.getenv("LINE_SLOW_RESPONSE_THRESHOLD")
                or extra.get("slow_response_threshold", DEFAULT_SLOW_RESPONSE_THRESHOLD)
            )
        except (TypeError, ValueError):
            self.slow_response_threshold = DEFAULT_SLOW_RESPONSE_THRESHOLD

        # User-overridable copy
        self.pending_text = (
            os.getenv("LINE_PENDING_TEXT")
            or extra.get("pending_text", DEFAULT_PENDING_REPLY_TEXT)
        )
        self.button_label = (
            os.getenv("LINE_BUTTON_LABEL")
            or extra.get("button_label", DEFAULT_BUTTON_LABEL)
        )
        self.delivered_text = (
            os.getenv("LINE_DELIVERED_TEXT")
            or extra.get("delivered_text", DEFAULT_DELIVERED_TEXT)
        )
        self.interrupted_text = (
            os.getenv("LINE_INTERRUPTED_TEXT")
            or extra.get("interrupted_text", DEFAULT_INTERRUPTED_TEXT)
        )

        # Runtime state
        self._client: Optional[_LineClient] = None
        self._app = None  # aiohttp.web.Application
        self._runner = None  # aiohttp.web.AppRunner
        self._site = None  # aiohttp.web.TCPSite
        self._reply_tokens: Dict[str, Tuple[str, float]] = {}  # chat_id → (token, expiry)
        self._cache = RequestCache()
        self._dedup = _MessageDeduplicator()
        self._bot_user_id: Optional[str] = None
        self._pending_menu_images: Dict[str, List[str]] = {}
        self._pending_shop_choices: Dict[str, List[Dict[str, str]]] = {}
        self._active_order_menu_paths: Dict[str, Path] = {}
        self._group_order_capture_active: Set[str] = set()
        self._group_order_capture_lines: Dict[str, List[str]] = {}
        self._lock_key: Optional[str] = None

        # Media state
        self._media_tokens: Dict[str, Tuple[str, float]] = {}  # token → (path, expiry)
        self._media_temp_paths: Set[str] = set()
        self._media_ttl = MEDIA_TOKEN_TTL_SECONDS

        # Pending-button slot per chat — ensures one outstanding postback
        # button per chat at a time. Postback cache request_id keyed by chat_id.
        self._pending_buttons: Dict[str, str] = {}

    def _build_group_route(
        self,
        chat_id: str,
        project_root: Path,
        *,
        label: str = "",
        upload_dir: Optional[Path] = None,
    ) -> _GroupRoute:
        project_root = project_root.resolve()
        resolved_upload_dir = (upload_dir or (project_root / "0.上傳檔案")).resolve()
        return _GroupRoute(
            chat_id=chat_id,
            project_root=project_root,
            upload_dir=resolved_upload_dir,
            label=label or "",
        )

    def _load_group_routes(self, routing_file: Optional[Path]) -> Dict[str, _GroupRoute]:
        routes: Dict[str, _GroupRoute] = {}
        if not routing_file or not routing_file.exists():
            return routes
        try:
            raw = yaml.safe_load(routing_file.read_text(encoding="utf-8")) or {}
        except Exception as exc:
            logger.warning("LINE: failed to load group routing file %s: %s", routing_file, exc)
            return routes

        if not isinstance(raw, dict):
            raw = {}

        modules: Dict[str, Dict[str, Any]] = {}
        modules_block = raw.get("modules")
        if isinstance(modules_block, dict):
            for module_name, spec in modules_block.items():
                if not isinstance(spec, dict):
                    continue
                module_project_root = _expand_path(spec.get("project_root"))
                if not module_project_root:
                    continue
                modules[str(module_name)] = {
                    "project_root": module_project_root,
                    "label": str(spec.get("label") or ""),
                    "upload_dir": _expand_path(spec.get("upload_dir")),
                }

        def _resolve_module_defaults(module_name: str) -> Dict[str, Any]:
            return modules.get(module_name, {})

        default_block = raw.get("default")
        default_project_root = None
        default_label = ""
        default_upload_dir = None
        default_module = ""
        if isinstance(default_block, dict):
            default_module = str(default_block.get("module") or default_block.get("template") or "")
            module_defaults = _resolve_module_defaults(default_module)
            default_project_root = (
                _expand_path(default_block.get("project_root"))
                or module_defaults.get("project_root")
                or self._default_project_root
            )
            default_label = str(default_block.get("label") or module_defaults.get("label") or "")
            default_upload_dir = _expand_path(default_block.get("upload_dir")) or module_defaults.get("upload_dir")
        else:
            default_project_root = self._default_project_root
        if default_project_root:
            routes["__default__"] = self._build_group_route(
                "__default__",
                default_project_root,
                label=default_label,
                upload_dir=default_upload_dir,
            )

        groups_block = raw.get("groups") if isinstance(raw, dict) else raw
        if isinstance(groups_block, dict):
            for chat_id, spec in groups_block.items():
                if not isinstance(spec, dict):
                    continue
                module_name = str(spec.get("module") or spec.get("template") or default_module or "")
                module_defaults = _resolve_module_defaults(module_name)
                project_root = _expand_path(spec.get("project_root")) or module_defaults.get("project_root")
                if not project_root:
                    continue
                upload_dir = _expand_path(spec.get("upload_dir")) or module_defaults.get("upload_dir")
                label = str(spec.get("label") or module_defaults.get("label") or "")
                routes[str(chat_id)] = self._build_group_route(
                    str(chat_id),
                    project_root,
                    label=label,
                    upload_dir=upload_dir,
                )
        return routes

    def _resolve_group_route(self, chat_id: str, chat_type: str) -> Optional[_GroupRoute]:
        if chat_type not in {"group", "room"}:
            return None
        return self._group_routes.get(chat_id) or self._group_routes.get("__default__") or self._default_group_route

    def _load_group_channel_prompt(
        self,
        route: Optional[_GroupRoute],
        *,
        members_hint: str = "",
    ) -> Optional[str]:
        if not route:
            return None

        prompt_paths = [
            route.project_root / "4.後台設定" / "channel_prompt.md",
            route.project_root / "4.後台設定" / "channel_prompt.txt",
            route.project_root / "4.後台設定" / "finalize_prompt.md",
            route.project_root / "4.後台設定" / "finalize_prompt.txt",
        ]

        for prompt_path in prompt_paths:
            if not prompt_path.exists():
                continue
            try:
                prompt_text = prompt_path.read_text(encoding="utf-8-sig").strip()
            except Exception as exc:
                logger.warning("LINE: failed to read channel prompt %s: %s", prompt_path, exc)
                continue
            if not prompt_text:
                continue
            if "{{members_hint}}" in prompt_text:
                prompt_text = prompt_text.replace("{{members_hint}}", members_hint or "")
            return prompt_text

        return None

    def _build_default_group_channel_prompt(self, members_hint: str = "") -> str:
        members_block = f"{members_hint}\n" if members_hint else ""
        return (
            "你現在在處理便當群組結單，請同時參考收單視窗原文與目前選定菜單。\n"
            "每筆訊息前綴 [userId] 是發言者的 LINE user ID。\n"
            + members_block
            + "姓名判讀規則：\n"
            + "1. 訊息本身有寫名字，以名字為主。\n"
            + "2. 只有品項沒有名字，查上方成員對照表，用 userId 找到對應姓名。\n"
            + "3. 對照表查無此人，用 userId 暫代，並在總計後面提示「⚠️ [userId] 尚未建檔，請輸入『新進人員:你的名字』完成建檔」。\n"
            + "若菜單內容可對應品項，必須先依菜單補齊單價、小計與總金額。\n"
            + "禁止創作、禁止接龍、禁止改寫成故事。\n"
            + "固定輸出三段：點餐明細 / 品項明細 / 總計。\n"
            + "只有菜單真的找不到該品項時，才標註未提供單價。\n"
            + "輸出結尾固定加上：\n"
            + "以上是本次點餐明細，請確認是否正確。\n"
            + "輸入「確認結單」、「確認」或「正確」→ 系統自動寫入每日紀錄及 Excel\n"
            + "輸入「重新結單」→ 重新整理\n"
            + "輸入「重來」→ 清除本次點餐，重新選店"
        )

    # ------------------------------------------------------------------

    async def connect(self) -> bool:
        if not self.channel_access_token or not self.channel_secret:
            self._set_fatal_error(
                "config_missing",
                "LINE_CHANNEL_ACCESS_TOKEN and LINE_CHANNEL_SECRET must be set",
                retryable=False,
            )
            return False

        # Prevent two profiles from running on the same channel access token.
        try:
            from gateway.status import acquire_scoped_lock
            # Use a hash of the token so we don't write the secret to disk.
            tok_hash = hashlib.sha256(self.channel_access_token.encode()).hexdigest()[:16]
            if not acquire_scoped_lock("line", tok_hash):
                self._set_fatal_error(
                    "lock_conflict",
                    "LINE channel already in use by another profile",
                    retryable=False,
                )
                return False
            self._lock_key = tok_hash
        except ImportError:
            self._lock_key = None

        self._client = _LineClient(self.channel_access_token)

        # Best-effort: fetch our own bot userId for self-message filtering.
        # If the call fails (offline tests, transient 5xx) we fall back to
        # not filtering self-events; the cost is minor (LINE doesn't
        # actually echo our own messages back).
        try:
            self._bot_user_id = await self._client.get_bot_user_id()
        except Exception as exc:
            logger.debug("LINE: get_bot_user_id failed: %s", exc)
            self._bot_user_id = None

        # Spin up the aiohttp webhook server.
        try:
            from aiohttp import web
        except ImportError:
            self._set_fatal_error(
                "missing_dep",
                "aiohttp is required for the LINE adapter — install with `pip install aiohttp`",
                retryable=False,
            )
            return False

        self._app = web.Application(client_max_size=WEBHOOK_BODY_MAX_BYTES)
        self._app.router.add_post(self.webhook_path, self._handle_webhook)
        # Public health probe — useful for tunnel/proxy verification.
        self._app.router.add_get(f"{self.webhook_path}/health", self._handle_health)
        # Media serving endpoint.
        self._app.router.add_get(
            f"{DEFAULT_MEDIA_PATH_PREFIX}/{{token}}/{{filename}}",
            self._handle_media,
        )

        self._runner = web.AppRunner(self._app)
        try:
            await self._runner.setup()
            self._site = web.TCPSite(self._runner, self.webhook_host, self.webhook_port)
            await self._site.start()
        except OSError as exc:
            self._set_fatal_error(
                "bind_failed",
                f"Could not bind LINE webhook on {self.webhook_host}:{self.webhook_port}: {exc}",
                retryable=True,
            )
            return False

        self._mark_connected()
        logger.info(
            "LINE: webhook listening on %s:%s%s%s",
            self.webhook_host,
            self.webhook_port,
            self.webhook_path,
            f" (public: {self.public_base_url})" if self.public_base_url else "",
        )
        return True

    async def disconnect(self) -> None:
        self._mark_disconnected()

        if self._site is not None:
            try:
                await self._site.stop()
            except Exception:
                pass
            self._site = None
        if self._runner is not None:
            try:
                await self._runner.cleanup()
            except Exception:
                pass
            self._runner = None
        self._app = None

        # Cleanup any tracked tempfiles.
        for path in list(self._media_temp_paths):
            try:
                os.unlink(path)
            except OSError:
                pass
        self._media_temp_paths.clear()
        self._media_tokens.clear()

        if self._lock_key:
            try:
                from gateway.status import release_scoped_lock
                release_scoped_lock("line", self._lock_key)
            except Exception:
                pass
            self._lock_key = None

    # ------------------------------------------------------------------
    # Webhook handlers
    # ------------------------------------------------------------------

    async def _handle_health(self, request) -> Any:
        from aiohttp import web
        return web.json_response({"status": "ok", "platform": "line"})

    async def _handle_webhook(self, request) -> Any:
        from aiohttp import web

        # Body cap defends against memory-exhaustion via crafted Content-Length
        # (aiohttp's client_max_size only applies to certain body modes).
        try:
            body = await request.read()
        except Exception as exc:
            logger.debug("LINE: read failed: %s", exc)
            return web.Response(status=400, text="bad request")
        if len(body) > WEBHOOK_BODY_MAX_BYTES:
            return web.Response(status=413, text="payload too large")

        signature = request.headers.get("X-Line-Signature", "")
        if not verify_line_signature(body, signature, self.channel_secret):
            return web.Response(status=401, text="invalid signature")

        try:
            payload = json.loads(body.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            return web.Response(status=400, text="bad json")

        events = payload.get("events", []) or []
        for event in events:
            try:
                await self._dispatch_event(event)
            except Exception:
                logger.exception("LINE: dispatch_event failed")

        return web.Response(status=200, text="ok")

    async def _dispatch_event(self, event: Dict[str, Any]) -> None:
        event_type = event.get("type")
        source = event.get("source") or {}
        webhook_event_id = event.get("webhookEventId", "") or ""

        # Dedup retries (LINE webhooks may be re-delivered).
        if webhook_event_id and self._dedup.is_duplicate(webhook_event_id):
            logger.debug("LINE: ignoring duplicate webhook event %s", webhook_event_id)
            return

        # Filter our own messages (self-echo).
        sender_user_id = source.get("userId", "")
        if self._bot_user_id and sender_user_id == self._bot_user_id:
            return

        # Allowlist gate.
        if not _allowed_for_source(
            source,
            allow_all=self.allow_all,
            user_ids=self.allowed_users,
            group_ids=self.allowed_groups,
            room_ids=self.allowed_rooms,
        ):
            logger.info("LINE: rejecting unauthorized source %s", source)
            return

        if event_type == "message":
            await self._handle_message_event(event)
        elif event_type == "postback":
            await self._handle_postback_event(event)
        elif event_type in {"follow", "unfollow", "join", "leave"}:
            logger.info("LINE: lifecycle event %s from %s", event_type, source)
        else:
            logger.debug("LINE: ignoring event type %r", event_type)

    async def _handle_message_event(self, event: Dict[str, Any]) -> None:
        msg = event.get("message") or {}
        msg_type = msg.get("type", "")
        message_id = msg.get("id", "")
        reply_token = event.get("replyToken", "")
        source = event.get("source") or {}
        chat_id, chat_type = _resolve_chat(source)
        user_id = source.get("userId", "") or chat_id
        route = self._resolve_group_route(chat_id, chat_type)

        # Stash the reply token for outbound use.
        if chat_id and reply_token:
            self._reply_tokens[chat_id] = (
                reply_token,
                time.time() + LINE_REPLY_TOKEN_TTL_SECONDS,
            )

        # Handle media inbound — fetch the binary, cache it, and surface a
        # vision-tool-friendly local path on the MessageEvent.
        media_urls: List[str] = []
        media_types: List[str] = []
        text = ""

        if msg_type == "text":
            text = msg.get("text", "") or ""
        elif msg_type in {"image", "audio", "video", "file"}:
            local_path = await self._download_media(message_id, msg_type, save_dir=route.upload_dir if route else None)
            if local_path:
                media_urls.append(local_path)
                media_types.append(msg_type)
                if msg_type == "image" and chat_type in {"group", "room"}:
                    self._pending_menu_images[chat_id] = [local_path]
            text = f"[{msg_type}]"

            # Group uploads: save quietly and acknowledge without routing the
            # media into the LLM. This keeps uploads deterministic and matches
            # the project rule that group media first lands in 0.上傳檔案.
            if chat_type in {"group", "room"} and route and self._client and reply_token:
                ack = "有收到檔案。\n\n要我直接幫你：\n整理成可點菜單嗎？"
                try:
                    await self._client.reply(reply_token, [_text_message(ack)])
                    self._reply_tokens.pop(chat_id, None)
                except Exception as exc:
                    logger.warning("LINE: upload acknowledgement reply failed: %s", exc)
                return
        elif msg_type == "sticker":
            keywords = msg.get("keywords") or []
            text = f"[sticker: {', '.join(keywords)}]" if keywords else "[sticker]"
        elif msg_type == "location":
            title = msg.get("title", "")
            address = msg.get("address", "")
            text = f"[location: {title} {address}]".strip()
        else:
            text = f"[unsupported message type: {msg_type}]"

        if chat_type in {"group", "room"} and msg_type == "text" and self._is_menu_conversion_request(text):
            pending_images = [p for p in self._pending_menu_images.get(chat_id, []) if Path(p).exists()]
            if not pending_images:
                search_dirs = []
                if route:
                    search_dirs.append(route.upload_dir)
                for upload_dir in [p for p in search_dirs if p and p.exists()]:
                    candidates = [
                        p for p in upload_dir.iterdir()
                        if p.is_file() and p.suffix.lower() in {".jpg", ".jpeg", ".png", ".webp"}
                    ]
                    if candidates:
                        pending_images = [str(max(candidates, key=lambda p: p.stat().st_mtime))]
                        break
            if not pending_images:
                if self._client and reply_token:
                    try:
                        await self._client.reply(
                            reply_token,
                            [_text_message("請先上傳菜單圖片，我才能幫你轉成菜單。")],
                        )
                        self._reply_tokens.pop(chat_id, None)
                    except Exception as exc:
                        logger.warning("LINE: menu conversion missing-image reply failed: %s", exc)
                return

            target_image = pending_images[-1]
            self._pending_menu_images.pop(chat_id, None)
            text = (
                "請根據附上的菜單圖片，完成本群組專案的菜單建檔：\n"
                "1. 辨識店名。\n"
                "2. 在 1.菜單/店名/ 建立資料夾。\n"
                "3. 將原圖複製為 1.菜單/店名/店名.jpg（圖片直接放店家資料夾，不另建原圖資料夾）。\n"
                "4. 建立 1.菜單/店名/店名菜單.md，格式包含：店名、電話、地址、菜單，並標註原圖：店名.jpg。\n"
                "5. 更新 1.菜單/菜單總覽.md。\n"
                "請直接做檔案產出，不要只做分析；完成後再簡短回覆結果。"
            )
            media_urls = [target_image]
            media_types = ["image"]

        is_order_start = False
        is_order_end = False
        capture_active = False

        if chat_type in {"group", "room"} and msg_type == "text":
            normalized_text = re.sub(r"\s+", "", text)
            is_order_start = self._is_group_order_start_text(normalized_text)
            is_order_end = normalized_text.startswith("結單")
            is_order_finalize = normalized_text in {"確認結單", "確認", "正確"}
            capture_active = chat_id in self._group_order_capture_active

            if route:
                menu_overview = route.project_root / "1.菜單" / "菜單總覽.md"
                menu_entries = self._load_menu_overview_entries(menu_overview) if menu_overview.exists() else []
                has_order_hint = is_order_start
                selection = self._resolve_menu_selection(
                    text,
                    menu_entries,
                    allow_numeric=has_order_hint or chat_id in self._pending_shop_choices,
                )
                if selection and (has_order_hint or chat_id in self._pending_shop_choices):
                    menu_rel_path = selection.get("menu_rel_path", "")
                    menu_path = (menu_overview.parent / menu_rel_path).resolve() if menu_rel_path else None
                    response_text = None
                    if menu_path:
                        self._active_order_menu_paths[chat_id] = menu_path
                        response_text = self._render_shop_menu_reply(menu_path, selection.get("shop_name", ""))
                    if response_text:
                        self._pending_shop_choices.pop(chat_id, None)
                        if self.group_order_capture_trigger:
                            self._group_order_capture_active.add(chat_id)
                            self._group_order_capture_lines.setdefault(chat_id, [])
                        if self._client and reply_token:
                            try:
                                chunks = split_for_line(strip_markdown_preserving_urls(response_text))
                                messages = [_text_message(chunk) for chunk in chunks][:LINE_MAX_MESSAGES_PER_CALL]
                                await self._client.reply(reply_token, messages)
                                self._reply_tokens.pop(chat_id, None)
                            except Exception as exc:
                                logger.warning("LINE: shop-selection reply failed: %s", exc)
                        return
            if is_order_start:
                self._reset_group_order_state(chat_id)
                response_text, menu_entries = self._build_group_order_shop_list_reply(route)
                if response_text and not response_text.startswith("我找不到 `1.菜單/菜單總覽.md`"):
                    self._pending_shop_choices[chat_id] = menu_entries
                    if self.group_order_capture_trigger:
                        self._group_order_capture_active.add(chat_id)
                        self._group_order_capture_lines.setdefault(chat_id, [])
                if self._client and reply_token:
                    try:
                        await self._client.reply(reply_token, [_text_message(response_text)])
                        self._reply_tokens.pop(chat_id, None)
                    except Exception as exc:
                        logger.warning("LINE: start-order reply failed: %s", exc)
                return

            if is_order_finalize and capture_active:
                success, final_message = await self._finalize_group_order_record(route, chat_id, text)
                if self._client:
                    outgoing = final_message if success else f"結單寫入失敗：{final_message}"
                    try:
                        if reply_token:
                            await self._client.reply(reply_token, [_text_message(outgoing)])
                            self._reply_tokens.pop(chat_id, None)
                        else:
                            await self._client.push(chat_id, [_text_message(outgoing)])
                    except Exception as exc:
                        logger.warning("LINE: finalize order reply failed: %s", exc)
                return

            if normalized_text == "重來":
                if route:
                    now = datetime.now(ZoneInfo("Asia/Taipei"))
                    month_dir = Path(route.project_root) / "2.每日點餐" / now.strftime("%Y-%m")
                    month_dir.mkdir(parents=True, exist_ok=True)
                    daily_md_path = month_dir / f"{now.strftime('%Y-%m-%d')}.md"
                    daily_md_path.write_text("", encoding="utf-8")
                self._reset_group_order_state(chat_id)
                response_text, menu_entries = self._build_group_order_shop_list_reply(route)
                if response_text and not response_text.startswith("我找不到 `1.菜單/菜單總覽.md`"):
                    self._pending_shop_choices[chat_id] = menu_entries
                    if self.group_order_capture_trigger:
                        self._group_order_capture_active.add(chat_id)
                        self._group_order_capture_lines.setdefault(chat_id, [])
                if self._client and reply_token:
                    try:
                        await self._client.reply(reply_token, [_text_message(response_text)])
                        self._reply_tokens.pop(chat_id, None)
                    except Exception as exc:
                        logger.warning("LINE: restart-order reply failed: %s", exc)
                return

            if capture_active and not is_order_end:
                if text:
                    self._append_group_order_capture_line(chat_id, user_id, text)
                    logger.debug("LINE: buffered order transcript line (chat=%s text=%r)", chat_id, text[:80])
                return

        # Best-effort typing indicator (DM only).
        if chat_type == "dm" and self._client:
            asyncio.create_task(self._client.loading(chat_id))

        if chat_type in {"group", "room"} and msg_type == "text":
            if is_order_end and not capture_active:
                logger.debug(
                    "LINE: ignoring 結單 without active capture (chat=%s text=%r)",
                    chat_id,
                    text[:80],
                )
                if self._client and reply_token:
                    try:
                        await self._client.reply(
                            reply_token,
                            [_text_message("目前還沒有開始收單，請先輸入「點餐，重新開始」或「開始點餐」。")],
                        )
                        self._reply_tokens.pop(chat_id, None)
                    except Exception as exc:
                        logger.warning("LINE: order-end guard reply failed: %s", exc)
                return
            if not (
                capture_active
                or is_order_start
                or is_order_end
                or _group_text_is_allowed(
                    text,
                    mention_only=self.group_mention_only,
                    keywords=self.group_mention_keywords,
                )
            ):
                logger.debug(
                    "LINE: skipping group text without wake keyword/mention (chat=%s text=%r)",
                    chat_id,
                    text[:80],
                )
                return

        source_obj = self.build_source(
            chat_id=chat_id,
            chat_type=chat_type,
            user_id=user_id,
            user_name=user_id,
            chat_name=chat_id,
            project_root=str(route.project_root) if route else None,
        )

        channel_context = None
        channel_prompt = None
        if chat_type in {"group", "room"} and msg_type == "text" and is_order_end and capture_active:
            channel_context = self._build_group_order_capture_context(chat_id)
            menu_path = self._active_order_menu_paths.get(chat_id)
            if not (menu_path and menu_path.exists()) and route:
                menu_path = self._infer_order_menu_path(route, chat_id, text)
                if menu_path:
                    self._active_order_menu_paths[chat_id] = menu_path
            if menu_path and menu_path.exists():
                try:
                    menu_content = menu_path.read_text(encoding="utf-8").strip()
                except Exception as exc:
                    logger.warning("LINE: failed to read active menu %s: %s", menu_path, exc)
                    menu_content = ""
                if menu_content:
                    channel_context += f"\n\n【目前選定菜單】\n{menu_content}"
            # 讀取 members.yaml 做 userId → 姓名對應
            members_map: dict[str, str] = {}
            try:
                import yaml as _yaml
                from pathlib import Path as _Path
                _members_path = _Path(str(route.project_root)) / "4.後台設定" / "members.yaml" if route else None
                if _members_path and _members_path.exists():
                    _members_data = _yaml.safe_load(_members_path.read_text(encoding="utf-8")) or {}
                    for _m in _members_data.get("members", []):
                        if _m.get("line_id") and _m.get("name"):
                            members_map[_m["line_id"]] = _m["name"]
            except Exception:
                pass
            members_hint = (
                "【成員對照表】\n" + "\n".join(f"{k} → {v}" for k, v in members_map.items())
                if members_map else ""
            )
            channel_prompt = self._load_group_channel_prompt(route, members_hint=members_hint)
            if not channel_prompt:
                channel_prompt = self._build_default_group_channel_prompt(members_hint=members_hint)

        event_obj = MessageEvent(
            text=text,
            message_type=MessageType.TEXT if msg_type == "text" else MessageType.PHOTO,
            source=source_obj,
            raw_message=event,
            message_id=message_id,
            media_urls=media_urls,
            media_types=media_types,
            channel_context=channel_context,
            channel_prompt=channel_prompt,
        )

        try:
            await self.handle_message(event_obj)
        finally:
            if chat_type in {"group", "room"} and msg_type == "text" and is_order_end:
                self._group_order_capture_active.discard(chat_id)
                self._group_order_capture_lines.pop(chat_id, None)
                self._active_order_menu_paths.pop(chat_id, None)

    async def _handle_postback_event(self, event: Dict[str, Any]) -> None:
        """User tapped the slow-LLM postback button — deliver cached payload."""
        postback = event.get("postback") or {}
        data = postback.get("data", "") or ""
        reply_token = event.get("replyToken", "")
        source = event.get("source") or {}
        chat_id, _ = _resolve_chat(source)

        try:
            parsed = json.loads(data)
        except (TypeError, json.JSONDecodeError):
            return

        if parsed.get("action") != "show_response":
            return
        request_id = parsed.get("request_id", "")
        if not request_id:
            return

        entry = self._cache.get(request_id)
        if not self._client or not reply_token or not entry:
            return

        if entry.state is State.READY:
            payload = entry.payload or ""
            chunks = split_for_line(strip_markdown_preserving_urls(str(payload)))
            messages = [_text_message(c) for c in chunks][:LINE_MAX_MESSAGES_PER_CALL]
            try:
                await self._client.reply(reply_token, messages)
                self._cache.mark_delivered(request_id)
                self._pending_buttons.pop(chat_id, None)
            except Exception as exc:
                logger.warning("LINE: postback reply failed (%s); falling back to push", exc)
                try:
                    await self._client.push(chat_id, messages)
                    self._cache.mark_delivered(request_id)
                    self._pending_buttons.pop(chat_id, None)
                except Exception as exc2:
                    logger.error("LINE: postback push fallback failed: %s", exc2)
        elif entry.state is State.ERROR:
            text = str(entry.payload or self.interrupted_text)
            try:
                await self._client.reply(reply_token, [_text_message(text)])
                self._cache.mark_delivered(request_id)
                self._pending_buttons.pop(chat_id, None)
            except Exception as exc:
                logger.warning("LINE: postback ERROR reply failed: %s", exc)
        elif entry.state is State.DELIVERED:
            try:
                await self._client.reply(reply_token, [_text_message(self.delivered_text)])
            except Exception:
                pass
        elif entry.state is State.PENDING:
            # Still working — re-issue the wait notice.
            try:
                await self._client.reply(reply_token, [_text_message(self.pending_text)])
            except Exception:
                pass

    async def _download_media(self, message_id: str, msg_type: str, save_dir: Optional[Path] = None) -> Optional[str]:
        if not self._client or not message_id:
            return None
        try:
            data = await self._client.fetch_content(message_id)
        except Exception as exc:
            logger.warning("LINE: failed to fetch %s content for %s: %s", msg_type, message_id, exc)
            return None
        ext = {
            "image": ".jpg",
            "audio": ".m4a",
            "video": ".mp4",
            "file": ".bin",
        }.get(msg_type, ".bin")
        try:
            cached_path = cache_image_from_bytes(data, ext=ext)
        except Exception as exc:
            logger.warning("LINE: failed to cache %s payload: %s", msg_type, exc)
            return None

        save_dir = save_dir or None
        if not save_dir:
            return cached_path

        try:
            save_dir.mkdir(parents=True, exist_ok=True)
            saved_path = save_dir / Path(cached_path).name
            shutil.copy2(cached_path, saved_path)
            logger.info("LINE: cached inbound %s to %s", msg_type, saved_path)
            return str(saved_path)
        except Exception as exc:
            logger.warning("LINE: failed to copy %s payload to %s: %s", msg_type, save_dir, exc)
            return cached_path

    def _load_menu_overview_entries(self, menu_overview: Path) -> List[Dict[str, str]]:
        entries: List[Dict[str, str]] = []
        current: Optional[Dict[str, str]] = None
        try:
            for raw_line in menu_overview.read_text(encoding="utf-8").splitlines():
                line = raw_line.strip()
                if not line:
                    continue
                if line.startswith("- 店名："):
                    if current:
                        entries.append(current)
                    current = {"shop_name": line.split("：", 1)[1].strip()}
                    continue
                if not current:
                    continue
                if line.startswith("- 菜單檔案："):
                    current["menu_rel_path"] = line.split("：", 1)[1].strip()
                elif line.startswith("- 備註："):
                    current["remark"] = line.split("：", 1)[1].strip()
            if current:
                entries.append(current)
        except Exception as exc:
            logger.warning("LINE: failed to parse menu overview %s: %s", menu_overview, exc)
        return entries

    def _resolve_menu_selection(
        self,
        text: str,
        menu_entries: List[Dict[str, str]],
        *,
        allow_numeric: bool = False,
    ) -> Optional[Dict[str, str]]:
        if not menu_entries:
            return None

        normalized = re.sub(r"[\s,，。．.!！?？@#]+", "", text or "")
        if not normalized:
            return None

        for prefix in ("點餐AI", "開始點餐", "點餐開始", "點餐"):
            if normalized.startswith(prefix):
                normalized = normalized[len(prefix):]
        if normalized.startswith("回"):
            normalized = normalized[1:]

        if not normalized:
            return None

        if allow_numeric and normalized.isdigit():
            idx = int(normalized) - 1
            if 0 <= idx < len(menu_entries):
                return menu_entries[idx]

        exact_matches: List[Dict[str, str]] = []
        partial_matches: List[Dict[str, str]] = []
        for entry in menu_entries:
            shop_name = entry.get("shop_name", "")
            menu_rel_path = entry.get("menu_rel_path", "")
            folder_name = Path(menu_rel_path).parts[0] if menu_rel_path else ""
            aliases = [shop_name, folder_name]
            if normalized in aliases:
                exact_matches.append(entry)
                continue
            if any(alias and (normalized in alias or alias in normalized) for alias in aliases):
                partial_matches.append(entry)

        if len(exact_matches) == 1:
            return exact_matches[0]
        if len(exact_matches) > 1:
            return exact_matches[0]
        if len(partial_matches) == 1:
            return partial_matches[0]
        if len(partial_matches) > 1:
            # 若多個候選都命中，優先選最短名稱的那個，避免亂猜太遠的店。
            return sorted(partial_matches, key=lambda entry: len(entry.get("shop_name", "")) or 9999)[0]
        return None

    def _render_shop_menu_reply(self, menu_path: Path, shop_name: str) -> Optional[str]:
        if not menu_path.exists():
            return None
        try:
            content = menu_path.read_text(encoding="utf-8").strip()
        except Exception as exc:
            logger.warning("LINE: failed to read menu file %s: %s", menu_path, exc)
            return None
        if not content:
            return None
        if not content.startswith(f"# {shop_name}"):
            return f"{shop_name}\n\n{content}"
        return content

    def _build_group_order_shop_list_reply(
        self,
        route: Any,
    ) -> tuple[str, List[Dict[str, str]]]:
        shop_names: List[str] = []
        menu_entries: List[Dict[str, str]] = []
        if route:
            menu_overview = route.project_root / "1.菜單" / "菜單總覽.md"
            if menu_overview.exists():
                menu_entries = self._load_menu_overview_entries(menu_overview)
                shop_names = [entry.get("shop_name", "") for entry in menu_entries if entry.get("shop_name")]
        if not shop_names:
            return ("我找不到 `1.菜單/菜單總覽.md` 的店名清單，請先確認檔案存在且格式正確。", [])

        numbered = "\n".join(f"{idx}. {name}" for idx, name in enumerate(shop_names, start=1))
        footer = (
            "請大家接龍點餐 🍱\n"
            "・只打品項，數量默認 1，例：排骨飯\n"
            "・多品項用 + 連接，例：雞腿飯+牛肉湯\n"
            "・都打完後，輸入「結單」自動統計"
        )
        response_text = f"今天要吃哪一間？\n\n{numbered}\n\n{footer}"
        return response_text, menu_entries

    def _reset_group_order_state(self, chat_id: str) -> None:
        self._group_order_capture_active.discard(chat_id)
        self._group_order_capture_lines.pop(chat_id, None)
        self._pending_shop_choices.pop(chat_id, None)
        self._active_order_menu_paths.pop(chat_id, None)

    def _is_group_order_start_text(self, normalized_text: str) -> bool:
        if not normalized_text:
            return False
        if normalized_text.startswith(("開始點餐", "點餐開始")):
            return True
        return bool(re.match(r"^點餐[，,。．.!！?？].+", normalized_text))

    def _append_group_order_capture_line(self, chat_id: str, user_id: str, text: str) -> None:
        if not chat_id or not text:
            return
        line = f"[{user_id or 'unknown'}] {text}".strip()
        self._group_order_capture_lines.setdefault(chat_id, []).append(line)

    def _build_group_order_capture_context(self, chat_id: str) -> str:
        lines = self._group_order_capture_lines.get(chat_id, [])
        if not lines:
            return "【收單視窗原文】\n（無）"
        return "【收單視窗原文】\n" + "\n".join(lines)

    def _infer_order_menu_path(self, route: Any, chat_id: str, text: str) -> Optional[Path]:
        menu_overview = route.project_root / "1.菜單" / "菜單總覽.md"
        if not menu_overview.exists():
            return None
        entries = self._load_menu_overview_entries(menu_overview)
        if not entries:
            return None

        capture_lines = self._group_order_capture_lines.get(chat_id, [])
        haystack = re.sub(r"\s+", "", "\n".join(capture_lines + [text or ""]))
        if not haystack:
            return None

        best_score = 0
        best_path: Optional[Path] = None
        best_shop_name = ""

        for entry in entries:
            menu_rel_path = entry.get("menu_rel_path", "")
            if not menu_rel_path:
                continue
            menu_path = (menu_overview.parent / menu_rel_path).resolve()
            if not menu_path.exists():
                continue
            try:
                menu_content = menu_path.read_text(encoding="utf-8")
            except Exception:
                continue
            score = 0
            for raw_line in menu_content.splitlines():
                line = re.sub(r"^[-•*\s]+", "", raw_line).strip()
                if not line:
                    continue
                line = re.split(r"[—-]", line, 1)[0].strip()
                if not line or len(line) > 24:
                    continue
                if line in haystack:
                    score += 3
                elif line and any(token and token in haystack for token in re.split(r"[／/、,，\s]+", line)):
                    score += 1
            shop_name = entry.get("shop_name", "")
            if shop_name and shop_name in haystack:
                score += 2
            if score > best_score:
                best_score = score
                best_path = menu_path
                best_shop_name = shop_name

        if best_score >= 3 and best_path:
            logger.info(
                "LINE: inferred active menu for chat %s -> %s (shop=%s score=%s)",
                chat_id,
                best_path,
                best_shop_name,
                best_score,
            )
            return best_path
        return None

    def _load_members_map(self, route: Any) -> dict[str, str]:
        members_map: dict[str, str] = {}
        if not route:
            return members_map
        members_path = Path(route.project_root) / "4.後台設定" / "members.yaml"
        if not members_path.exists():
            return members_map
        try:
            members_data = yaml.safe_load(members_path.read_text(encoding="utf-8")) or {}
        except Exception as exc:
            logger.warning("LINE: failed to read members.yaml %s: %s", members_path, exc)
            return members_map
        for member in members_data.get("members", []):
            if not isinstance(member, dict):
                continue
            line_id = str(member.get("line_id") or "").strip()
            name = str(member.get("name") or "").strip()
            if line_id and name:
                members_map[line_id] = name
        return members_map

    def _load_menu_price_map(self, menu_path: Optional[Path]) -> dict[str, int]:
        price_map: dict[str, int] = {}
        if not menu_path or not menu_path.exists():
            return price_map
        try:
            menu_text = menu_path.read_text(encoding="utf-8")
        except Exception as exc:
            logger.warning("LINE: failed to read menu %s: %s", menu_path, exc)
            return price_map
        for raw_line in menu_text.splitlines():
            line = raw_line.strip()
            match = re.match(r"^[-*•]\s*(?P<item>.+?)\s*[—-]\s*(?P<price>\d+)\s*$", line)
            if not match:
                continue
            price_map[match.group("item").strip()] = int(match.group("price"))
        return price_map

    def _parse_group_order_line(
        self,
        user_id: str,
        text: str,
        price_lookup: dict[str, int],
        members_map: dict[str, str],
    ) -> tuple[str, str, list[tuple[str, int]]]:
        normalized = re.sub(r"\s+", " ", (text or "").strip())
        if not normalized:
            return (members_map.get(user_id, user_id or "未提供姓名"), "", [])

        tokens = [token for token in re.split(r"[+＋/／、,，\s]+", normalized) if token]
        explicit_name: Optional[str] = None
        body_tokens = tokens[:]
        if len(tokens) >= 2 and tokens[0] not in price_lookup:
            explicit_name = tokens[0]
            body_tokens = tokens[1:]
        resolved_name = explicit_name or members_map.get(user_id, user_id or "未提供姓名")

        items: list[tuple[str, int]] = []
        source_tokens = body_tokens if explicit_name else tokens
        for token in source_tokens:
            price = price_lookup.get(token)
            if price is None:
                continue
            items.append((token, price))

        if not items and normalized in price_lookup:
            items = [(normalized, price_lookup[normalized])]

        return resolved_name, normalized, items

    async def _finalize_group_order_record(self, route: Any, chat_id: str, text: str) -> tuple[bool, str]:
        if not route:
            return False, "找不到 project_root，無法寫入結單紀錄。"

        now = datetime.now(ZoneInfo("Asia/Taipei"))
        date_str = now.strftime("%Y-%m-%d")
        month_str = now.strftime("%Y-%m")
        weekday_map = ["週一", "週二", "週三", "週四", "週五", "週六", "週日"]
        weekday_str = weekday_map[now.weekday()]

        menu_path = self._active_order_menu_paths.get(chat_id)
        if not (menu_path and menu_path.exists()):
            menu_path = self._infer_order_menu_path(route, chat_id, text)
            if menu_path:
                self._active_order_menu_paths[chat_id] = menu_path

        members_map = self._load_members_map(route)
        price_lookup = self._load_menu_price_map(menu_path)
        shop_name = menu_path.parent.name if menu_path else "未指定店家"
        capture_lines = list(self._group_order_capture_lines.get(chat_id, []))

        parsed_rows: list[dict[str, Any]] = []
        item_totals: dict[str, dict[str, int]] = {}
        unpriced_rows: list[str] = []
        total_qty = 0
        total_amount = 0

        for index, raw_line in enumerate(capture_lines, start=1):
            raw_text = re.sub(r"^\[[^\]]+\]\s*", "", raw_line).strip()
            if not raw_text:
                continue
            user_id = ""
            match = re.match(r"^\[(?P<user_id>[^\]]+)\]\s*(?P<body>.+)$", raw_line)
            if match:
                user_id = match.group("user_id").strip()
                raw_text = match.group("body").strip()

            resolved_name, body_text, items = self._parse_group_order_line(user_id, raw_text, price_lookup, members_map)
            if items:
                body_display = " ".join(f"{item} 1 {price}" for item, price in items)
                total_line_amount = sum(price for _, price in items)
                total_qty += len(items)
                total_amount += total_line_amount
                for item_name, price in items:
                    bucket = item_totals.setdefault(item_name, {"qty": 0, "amount": 0, "price": price})
                    bucket["qty"] += 1
                    bucket["amount"] += price
                    bucket["price"] = price
                parsed_rows.append(
                    {
                        "index": index,
                        "name": resolved_name,
                        "body": body_display,
                        "amount": total_line_amount,
                        "priced": True,
                    }
                )
            else:
                fallback_body = body_text or "（空白）"
                parsed_rows.append(
                    {
                        "index": index,
                        "name": resolved_name,
                        "body": fallback_body,
                        "amount": None,
                        "priced": False,
                    }
                )
                unpriced_rows.append(fallback_body)

        month_dir = Path(route.project_root) / "2.每日點餐" / month_str
        month_dir.mkdir(parents=True, exist_ok=True)
        daily_md_path = month_dir / f"{date_str}.md"

        lines: list[str] = []
        lines.append(f"# {date_str} 每日點餐紀錄")
        lines.append("")
        lines.append(f"- 日期：{date_str}（{weekday_str}）")
        lines.append(f"- 群組：{chat_id}")
        lines.append(f"- 店家：{shop_name}")
        lines.append("- 區間：點餐開始 → 結單")
        lines.append("")
        lines.append(f"## 收單紀錄 目前視窗（{shop_name}）")
        lines.append("")
        lines.append("```text")
        lines.extend(capture_lines or ["[無收單紀錄]"])
        lines.append("```")
        lines.append("")
        lines.append(f"## 點餐明細（{shop_name}）")
        lines.append("")
        for row in parsed_rows:
            if row["priced"]:
                lines.append(f"{row['index']}. {row['name']} {row['body']} 小計 {row['amount']}")
            else:
                lines.append(f"{row['index']}. {row['name']} {row['body']} （未提供單價，金額待補）")
        if unpriced_rows:
            lines.append(f"（未納入統計：{len(unpriced_rows)} 筆未能對應單價或姓名）")
        lines.append("")
        lines.append("---")
        lines.append("")
        lines.append(f"## 品項明細（{shop_name}）")
        lines.append("")
        lines.append("品名 數量 單價 小計")
        for item_name, info in item_totals.items():
            lines.append(f"{item_name} {info['qty']} {info['price']} {info['amount']}")
        lines.append("")
        lines.append("---")
        lines.append("")
        lines.append("## 總計")
        lines.append("")
        lines.append(f"- {shop_name}：")
        lines.append(f"  - 總數量：{total_qty}")
        lines.append(f"  - 已定價品項總金額：{total_amount}")
        if unpriced_rows:
            lines.append(f"  - 含未定價品項總金額：金額待補（{len(unpriced_rows)} 筆未能對應單價）")
        else:
            lines.append(f"  - 含未定價品項總金額：{total_amount}")
        lines.append("")
        lines.append("## 備註")
        lines.append("")
        lines.append("- 本日記錄由 LINE 點餐系統自動整理產生。")

        daily_md_path.write_text("\n".join(lines).rstrip() + "\n", encoding="utf-8")
        logger.info("LINE: wrote daily order record to %s", daily_md_path)

        script_path = Path(route.project_root) / "4.後台設定" / "generate_stats_xlsx.py"
        if not script_path.exists():
            fallback_script = Path(route.project_root).parent / "便當備份" / "generate_stats_xlsx.py"
            if fallback_script.exists():
                script_path = fallback_script
            else:
                return False, f"找不到統計腳本：{script_path}"

        try:
            result = await asyncio.to_thread(
                subprocess.run,
                [sys.executable, str(script_path), month_str],
                capture_output=True,
                text=True,
                timeout=180,
                cwd=str(route.project_root),
            )
        except Exception as exc:
            return False, f"執行統計腳本失敗：{exc}"

        if result.returncode != 0:
            err_text = (result.stderr or result.stdout or "").strip()
            return False, f"統計腳本執行失敗：{err_text or 'unknown error'}"

        xlsx_path = Path(route.project_root) / "3.統計資料" / f"{month_str}.xlsx"
        if not xlsx_path.exists():
            return False, f"統計腳本已執行，但找不到輸出檔：{xlsx_path}"

        self._group_order_capture_active.discard(chat_id)
        self._group_order_capture_lines.pop(chat_id, None)
        self._active_order_menu_paths.pop(chat_id, None)
        return True, f"已寫入每日紀錄：{daily_md_path}\n已更新統計 Excel：{xlsx_path}"

    def _is_menu_conversion_request(self, text: str) -> bool:
        normalized = re.sub(r"\s+", "", text or "")
        if not normalized:
            return False
        return any(
            keyword in normalized
            for keyword in (
                "轉成菜單",
                "整理成可點菜單",
                "做成菜單",
                "變成菜單",
                "幫我轉成菜單",
                "點餐,要",
                "點餐，要",
                "點餐要",
                "點餐,好",
                "點餐，好",
                "點餐好",
                "點餐幫我整理",
                "點餐幫我建檔",
                "點餐幫我轉",
            )
        )

    # ------------------------------------------------------------------
    # Outbound send (text)
    # ------------------------------------------------------------------

    async def send(
        self,
        chat_id: str,
        content: str,
        reply_to: Optional[str] = None,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> SendResult:
        if not self._client:
            return SendResult(success=False, error="LINE adapter not connected")

        # System busy-acks (interrupting / queued / steered) bypass the
        # postback cache and route directly to LINE so they reach the user
        # as visible bubbles. Source: PR #18153.
        if _is_system_bypass(content):
            return await self._send_text_chunks(chat_id, content, force_push=False)

        # If the chat has a PENDING postback button outstanding, route the
        # response into the cache for the user to fetch via tap.
        pending_rid = self._pending_buttons.get(chat_id)
        if pending_rid:
            self._cache.set_ready(pending_rid, content)
            return SendResult(success=True, message_id=pending_rid)

        return await self._send_text_chunks(chat_id, content, force_push=False)

    async def _send_text_chunks(
        self,
        chat_id: str,
        content: str,
        *,
        force_push: bool,
    ) -> SendResult:
        if not self._client:
            return SendResult(success=False, error="LINE adapter not connected")

        chunks = split_for_line(strip_markdown_preserving_urls(content))
        if not chunks:
            return SendResult(success=True, message_id=None)
        messages = [_text_message(c) for c in chunks][:LINE_MAX_MESSAGES_PER_CALL]

        token, used_reply = self._consume_reply_token(chat_id)
        if used_reply and not force_push:
            try:
                await self._client.reply(token, messages)
                return SendResult(success=True, message_id=token)
            except Exception as exc:
                logger.info("LINE: reply token rejected (%s); falling back to push", exc)
                # fall through to push

        try:
            await self._client.push(chat_id, messages)
            return SendResult(success=True, message_id=None)
        except Exception as exc:
            logger.error("LINE: push send failed: %s", exc)
            return SendResult(success=False, error=str(exc))

    def _consume_reply_token(self, chat_id: str) -> Tuple[str, bool]:
        """Consume a stashed reply token if present and unexpired.

        Returns ``(token, used_reply)``.
        """
        entry = self._reply_tokens.pop(chat_id, None)
        if not entry:
            return "", False
        token, expires_at = entry
        if not token or time.time() >= expires_at:
            return "", False
        return token, True

    async def send_typing(self, chat_id: str, metadata=None) -> None:
        """Trigger LINE's loading-animation indicator (DM only)."""
        if self._client and chat_id:
            await self._client.loading(chat_id)

    async def get_chat_info(self, chat_id: str) -> Dict[str, Any]:
        """Best-effort chat info derived from the chat_id prefix.

        LINE's chat-info APIs are limited and per-source-type — instead of
        chasing them we infer from the well-known ID prefixes:
        ``U`` = user (1:1), ``C`` = group, ``R`` = room. The agent only
        needs ``name`` + ``type`` from this method.
        """
        prefix = (chat_id or "")[:1]
        chat_type = {"U": "dm", "C": "group", "R": "channel"}.get(prefix, "dm")
        return {"name": chat_id or "", "type": chat_type}

    def format_message(self, content: str) -> str:
        """Strip Markdown that LINE can't render. URLs are preserved."""
        return strip_markdown_preserving_urls(content)

    # ------------------------------------------------------------------
    # Slow-LLM postback button — driven by _keep_typing
    # ------------------------------------------------------------------

    async def _keep_typing(self, chat_id: str, *args, **kwargs) -> None:
        """Override the base loop to fire the postback button at threshold.

        We intentionally keep the base implementation behind us: it's
        responsible for the typing-indicator heartbeat, while *this*
        wrapper layers in the slow-LLM postback bubble at threshold.
        """
        if (
            self.slow_response_threshold <= 0
            or not self._client
            or not chat_id
        ):
            await super()._keep_typing(chat_id, *args, **kwargs)
            return

        async def _fire_postback() -> None:
            try:
                await asyncio.sleep(self.slow_response_threshold)
            except asyncio.CancelledError:
                raise
            # Only fire if we still have a usable reply token. If the agent
            # already responded, _consume_reply_token has cleared it.
            if chat_id not in self._reply_tokens:
                return
            if chat_id in self._pending_buttons:
                return
            rid = self._cache.register_pending(chat_id)
            self._pending_buttons[chat_id] = rid
            token, used = self._consume_reply_token(chat_id)
            if not used:
                self._pending_buttons.pop(chat_id, None)
                return
            msg = build_postback_button_message(
                self.pending_text, self.button_label, rid
            )
            try:
                await self._client.reply(token, [msg])
                logger.info("LINE: sent slow-LLM postback button for chat %s (rid=%s)", chat_id, rid)
            except Exception as exc:
                logger.warning("LINE: postback button send failed: %s", exc)
                self._pending_buttons.pop(chat_id, None)

        post_task = asyncio.create_task(_fire_postback())
        try:
            await super()._keep_typing(chat_id, *args, **kwargs)
        finally:
            if not post_task.done():
                post_task.cancel()
                try:
                    await post_task
                except (asyncio.CancelledError, Exception):
                    pass

    async def interrupt_session_activity(self, session_key: str, chat_id: str) -> None:
        """Resolve any orphan PENDING postback so the button doesn't loop."""
        await super().interrupt_session_activity(session_key, chat_id)
        rid = self._pending_buttons.pop(chat_id, None)
        if rid:
            self._cache.set_error(rid, self.interrupted_text)

    # ------------------------------------------------------------------
    # Outbound media (image / voice / video)
    # ------------------------------------------------------------------

    def _register_media(self, file_path: str, *, cleanup: bool = False) -> str:
        """Register a local file for HTTPS serving; return the URL token."""
        # Evict expired tokens first.
        now = time.time()
        for token in list(self._media_tokens.keys()):
            path, exp = self._media_tokens[token]
            if now > exp:
                self._media_tokens.pop(token, None)
                if path in self._media_temp_paths:
                    self._media_temp_paths.discard(path)
                    try:
                        os.unlink(path)
                    except OSError:
                        pass

        resolved = str(Path(file_path).resolve())
        token = secrets.token_urlsafe(32)
        self._media_tokens[token] = (resolved, now + self._media_ttl)
        if cleanup:
            self._media_temp_paths.add(resolved)
        return token

    def _media_url(self, token: str, filename: str) -> str:
        """Build the public HTTPS URL for a media token. PR #8398 style."""
        if self.public_base_url:
            base = self.public_base_url
        else:
            host = self.webhook_host
            port = self.webhook_port
            if port == 443:
                base = f"https://{host}"
            else:
                base = f"https://{host}:{port}"
        safe_name = _urlquote(filename, safe="")
        return f"{base}{DEFAULT_MEDIA_PATH_PREFIX}/{token}/{safe_name}"

    async def _handle_media(self, request) -> Any:
        """Serve a registered local file over HTTPS for LINE's media URLs.

        Defence-in-depth: even though ``_register_media`` is only called
        from trusted internal code, we recheck the resolved path against
        an allowed-roots set before serving. Sources allowed:
        ``tempfile.gettempdir()``, ``/tmp`` (which resolves to
        ``/private/tmp`` on macOS), and ``HERMES_HOME``. PR #8398.
        """
        from aiohttp import web

        token = request.match_info["token"]
        entry = self._media_tokens.get(token)
        if not entry:
            return web.Response(status=404, text="not found")

        file_path, expires_at = entry
        if time.time() > expires_at:
            self._media_tokens.pop(token, None)
            return web.Response(status=410, text="gone")

        path = Path(file_path)
        if not path.exists() or not path.is_file():
            return web.Response(status=404, text="not found")

        try:
            from hermes_constants import get_hermes_home
            hermes_home = Path(get_hermes_home()).resolve()
        except Exception:
            hermes_home = Path.home().joinpath(".hermes").resolve()

        allowed_roots = {
            Path(tempfile.gettempdir()).resolve(),
            Path("/tmp").resolve(),  # → /private/tmp on macOS
            hermes_home,
        }
        allowed_roots.update(self._group_upload_dirs)
        for root_value in (
            os.getenv("LINE_UPLOAD_DIR", ""),
            os.getenv("HERMES_READONLY_ROOT", ""),
        ):
            if root_value:
                try:
                    allowed_roots.add(Path(root_value).expanduser().resolve())
                except Exception:
                    pass
        resolved = path.resolve()
        if not any(_is_relative_to(resolved, r) for r in allowed_roots):
            logger.warning("LINE: refusing to serve outside allowed roots: %s", resolved)
            return web.Response(status=403, text="forbidden")

        content_type, _ = mimetypes.guess_type(str(path))
        return web.FileResponse(
            path,
            headers={"Content-Type": content_type or "application/octet-stream"},
        )

    async def send_image_file(
        self,
        chat_id: str,
        image_path: str,
        caption: Optional[str] = None,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> SendResult:
        path = Path(image_path)
        if not path.exists() or not path.is_file():
            return SendResult(success=False, error=f"image file not found: {image_path}")
        if path.stat().st_size > LINE_IMAGE_MAX_BYTES:
            return SendResult(success=False, error="image exceeds 10 MB LINE limit")
        if not self._client:
            return SendResult(success=False, error="LINE adapter not connected")
        if not self.public_base_url and self.webhook_host == "0.0.0.0":
            return SendResult(
                success=False,
                error="LINE_PUBLIC_URL must be set to send images "
                "(LINE only accepts publicly reachable HTTPS URLs)",
            )

        token = self._register_media(str(path.resolve()))
        url = self._media_url(token, path.name)
        if not url.lower().startswith("https://"):
            return SendResult(success=False, error=f"LINE image URL must be HTTPS: {url}")
        msgs: List[Dict[str, Any]] = [_image_message(url)]
        if caption:
            msgs.append(_text_message(caption))
        return await self._send_messages(chat_id, msgs)

    async def send_voice(
        self,
        chat_id: str,
        audio_path: str,
        duration_ms: int = 1000,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> SendResult:
        path = Path(audio_path)
        if not path.exists() or not path.is_file():
            return SendResult(success=False, error=f"audio file not found: {audio_path}")
        if path.stat().st_size > LINE_AV_MAX_BYTES:
            return SendResult(success=False, error="audio exceeds 200 MB LINE limit")
        if not self._client:
            return SendResult(success=False, error="LINE adapter not connected")
        if not self.public_base_url and self.webhook_host == "0.0.0.0":
            return SendResult(
                success=False,
                error="LINE_PUBLIC_URL must be set to send audio",
            )

        token = self._register_media(str(path.resolve()))
        url = self._media_url(token, path.name)
        return await self._send_messages(chat_id, [_audio_message(url, duration_ms)])

    async def send_video(
        self,
        chat_id: str,
        video_path: str,
        preview_path: Optional[str] = None,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> SendResult:
        path = Path(video_path)
        if not path.exists() or not path.is_file():
            return SendResult(success=False, error=f"video file not found: {video_path}")
        if path.stat().st_size > LINE_AV_MAX_BYTES:
            return SendResult(success=False, error="video exceeds 200 MB LINE limit")
        if not self._client:
            return SendResult(success=False, error="LINE adapter not connected")
        if not self.public_base_url and self.webhook_host == "0.0.0.0":
            return SendResult(
                success=False,
                error="LINE_PUBLIC_URL must be set to send video",
            )

        # LINE requires a previewImageUrl. Use one if supplied, otherwise
        # write a stdlib 1×1 PNG to /tmp and serve it. PR #8398.
        if preview_path and Path(preview_path).is_file():
            preview_token = self._register_media(str(Path(preview_path).resolve()))
            preview_filename = Path(preview_path).name
        else:
            tmp = tempfile.NamedTemporaryFile(suffix=".png", delete=False)
            try:
                tmp.write(_FALLBACK_PNG_PREVIEW)
                tmp.flush()
                tmp.close()
                preview_token = self._register_media(tmp.name, cleanup=True)
                preview_filename = "preview.png"
            except Exception:
                try:
                    os.unlink(tmp.name)
                except OSError:
                    pass
                raise

        video_token = self._register_media(str(path.resolve()))
        video_url = self._media_url(video_token, path.name)
        preview_url = self._media_url(preview_token, preview_filename)
        return await self._send_messages(chat_id, [_video_message(video_url, preview_url)])

    async def _send_messages(
        self,
        chat_id: str,
        messages: List[Dict[str, Any]],
    ) -> SendResult:
        """Send already-built message objects, batched at 5/call."""
        if not self._client:
            return SendResult(success=False, error="LINE adapter not connected")
        if not messages:
            return SendResult(success=True, message_id=None)

        first_batch = messages[:LINE_MAX_MESSAGES_PER_CALL]
        rest = messages[LINE_MAX_MESSAGES_PER_CALL:]

        # First batch: try reply token, fall back to push.
        token, used_reply = self._consume_reply_token(chat_id)
        if used_reply:
            try:
                await self._client.reply(token, first_batch)
            except Exception as exc:
                logger.info("LINE: reply token rejected (%s); falling back to push", exc)
                try:
                    await self._client.push(chat_id, first_batch)
                except Exception as exc2:
                    return SendResult(success=False, error=str(exc2))
        else:
            try:
                await self._client.push(chat_id, first_batch)
            except Exception as exc:
                return SendResult(success=False, error=str(exc))

        # Subsequent batches: always push (reply token is single-use).
        while rest:
            batch = rest[:LINE_MAX_MESSAGES_PER_CALL]
            rest = rest[LINE_MAX_MESSAGES_PER_CALL:]
            try:
                await self._client.push(chat_id, batch)
            except Exception as exc:
                logger.warning("LINE: push for follow-up batch failed: %s", exc)
                return SendResult(success=False, error=str(exc))

        return SendResult(success=True, message_id=None)


def _is_relative_to(child: Path, parent: Path) -> bool:
    """Backport for Path.is_relative_to (Python 3.9+) — defensive against
    cwd-resolution differences across CI runners."""
    try:
        return child.resolve().is_relative_to(parent.resolve())
    except (AttributeError, ValueError):
        try:
            child.resolve().relative_to(parent.resolve())
            return True
        except ValueError:
            return False


# ---------------------------------------------------------------------------
# Plugin entry-point hooks
# ---------------------------------------------------------------------------

def check_requirements() -> bool:
    """Plugin gate: require credentials AND aiohttp at runtime."""
    if not os.getenv("LINE_CHANNEL_ACCESS_TOKEN"):
        return False
    if not os.getenv("LINE_CHANNEL_SECRET"):
        return False
    try:
        import aiohttp  # noqa: F401
    except ImportError:
        return False
    return True


def validate_config(config) -> bool:
    extra = getattr(config, "extra", {}) or {}
    has_token = bool(
        os.getenv("LINE_CHANNEL_ACCESS_TOKEN") or extra.get("channel_access_token")
    )
    has_secret = bool(
        os.getenv("LINE_CHANNEL_SECRET") or extra.get("channel_secret")
    )
    return has_token and has_secret


def is_connected(config) -> bool:
    """Surface in ``hermes status`` even before the adapter is instantiated."""
    return validate_config(config)


def _env_enablement() -> Optional[Dict[str, Any]]:
    """Auto-seed PlatformConfig.extra from env-only setups.

    Lets ``hermes status`` reflect a LINE configuration that lives entirely
    in ``.env`` without a ``platforms.line`` block in ``config.yaml``.
    Mirrors the IRC plugin's pattern.
    """
    if not (os.getenv("LINE_CHANNEL_ACCESS_TOKEN") and os.getenv("LINE_CHANNEL_SECRET")):
        return None
    seeded: Dict[str, Any] = {}
    if os.getenv("LINE_PORT"):
        try:
            seeded["port"] = int(os.environ["LINE_PORT"])
        except ValueError:
            pass
    if os.getenv("LINE_HOST"):
        seeded["host"] = os.environ["LINE_HOST"]
    if os.getenv("LINE_PUBLIC_URL"):
        seeded["public_url"] = os.environ["LINE_PUBLIC_URL"]
    if os.getenv("LINE_HOME_CHANNEL"):
        seeded["home_channel"] = os.environ["LINE_HOME_CHANNEL"]
    return seeded or {}


async def _standalone_send(
    pconfig,
    chat_id: str,
    message: str,
    *,
    thread_id: Optional[str] = None,
    media_files: Optional[List[str]] = None,
    force_document: bool = False,
) -> Dict[str, Any]:
    """Out-of-process push delivery for cron jobs running detached from the gateway.

    Without this hook ``deliver=line`` cron jobs fail with ``no live adapter``
    when cron runs as its own process. We always Push (reply tokens require
    an inbound webhook event we don't have in this path).

    ``thread_id`` is accepted for signature parity but ignored — LINE has
    no native thread primitive on the channel-side API. ``media_files``
    likewise: cron-side media delivery requires a publicly-reachable URL,
    which the standalone path can't construct without binding the webhook
    server, so we send a text reference instead.
    """
    extra = getattr(pconfig, "extra", {}) or {}
    token = (
        os.getenv("LINE_CHANNEL_ACCESS_TOKEN")
        or extra.get("channel_access_token", "")
    )
    if not token or not chat_id:
        return {"error": "LINE standalone send: missing token or chat_id"}

    plain = strip_markdown_preserving_urls(message or "")
    chunks = split_for_line(plain) or [""]
    messages = [_text_message(c) for c in chunks][:LINE_MAX_MESSAGES_PER_CALL]
    if media_files:
        # Tack on a hint so the recipient knows media was generated but not delivered.
        messages.append(_text_message(f"[{len(media_files)} attachment(s) generated; not deliverable from cron]"))
        messages = messages[:LINE_MAX_MESSAGES_PER_CALL]

    client = _LineClient(token)
    try:
        await client.push(chat_id, messages)
        return {"success": True, "message_id": None}
    except Exception as exc:
        return {"error": str(exc)}


def interactive_setup() -> None:
    """Minimal stdin wizard for ``hermes setup line``.

    Mirrors the irc/teams style: prompts for the two required vars, plus
    one optional public URL. Writes to ``~/.hermes/.env`` via ``hermes_cli.config``.
    """
    print()
    print("LINE Messaging API setup")
    print("------------------------")
    print("Create a Messaging API channel at https://developers.line.biz/console/")
    print("then copy the values below.")
    print()

    try:
        from hermes_cli.config import get_env_var, set_env_var
    except ImportError:
        print("hermes_cli.config not available; set LINE_* vars manually in ~/.hermes/.env")
        return

    def _prompt(var: str, prompt: str, *, secret: bool = False) -> None:
        existing = get_env_var(var) if callable(get_env_var) else None
        suffix = " [keep current]" if existing else ""
        try:
            if secret:
                from hermes_cli.secret_prompt import masked_secret_prompt
                value = masked_secret_prompt(f"{prompt}{suffix}: ")
            else:
                value = input(f"{prompt}{suffix}: ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            return
        if value:
            set_env_var(var, value)

    _prompt("LINE_CHANNEL_ACCESS_TOKEN", "Channel access token", secret=True)
    _prompt("LINE_CHANNEL_SECRET", "Channel secret", secret=True)
    _prompt("LINE_PUBLIC_URL", "Public HTTPS base URL (optional, e.g. https://my-tunnel.example.com)")
    _prompt("LINE_ALLOWED_USERS", "Allowed user IDs (comma-separated; blank=skip)")
    print("Done. Set the webhook URL in the LINE console to "
          "<your-public-url>/line/webhook and enable 'Use webhook'.")


def register(ctx) -> None:
    """Plugin entry point — called by the Hermes plugin system at startup."""
    ctx.register_platform(
        name="line",
        label="LINE",
        adapter_factory=lambda cfg: LineAdapter(cfg),
        check_fn=check_requirements,
        validate_config=validate_config,
        is_connected=is_connected,
        required_env=["LINE_CHANNEL_ACCESS_TOKEN", "LINE_CHANNEL_SECRET"],
        install_hint="pip install aiohttp",
        setup_fn=interactive_setup,
        env_enablement_fn=_env_enablement,
        cron_deliver_env_var="LINE_HOME_CHANNEL",
        standalone_sender_fn=_standalone_send,
        allowed_users_env="LINE_ALLOWED_USERS",
        allow_all_env="LINE_ALLOW_ALL_USERS",
        # LINE per-bubble cap is 5000; smart-chunker uses 4500.
        max_message_length=LINE_SAFE_BUBBLE_CHARS,
        emoji="💚",
        pii_safe=False,
        allow_update_command=True,
        platform_hint=(
            "You are chatting via LINE Messaging API. LINE does NOT render "
            "Markdown — text bubbles show ** and # literally. Bare URLs are "
            "auto-linked, but \\[label\\](url) syntax is not. Each text bubble "
            "is capped at 5000 characters and at most 5 bubbles are sent per "
            "reply, so keep responses concise. Image/audio/video sending "
            "requires LINE_PUBLIC_URL configured to a publicly reachable HTTPS "
            "host. Slow responses surface a 'Get answer' button the user taps "
            "to fetch the reply via a fresh free token."
        ),
    )
