"""Unified image header & dimension parser/oracle adapters for lean-image-meta.

Supported engines:
  - `pillow` (gold-standard oracle: `Pillow 13.0.0` + `pillow-heif 1.9.0` for PNG, JPEG
    + EXIF Orientation Tag 274, GIF, WebP, BMP, ICO, AVIF/HEIF + W3C CSS 96-DPI `lxml` SVG)
  - `imagesize` (secondary cross-check: pure-Python `imagesize 2.0.1` header reader)
  - `lean` / `lean-batch`:
      Our Lean 4 `image-meta-cli` binary supporting:
        Single: `image-meta-cli inspect [file]`
        Batch:  `image-meta-cli batch-inspect <manifest.tsv>` (`<id>\\t<path>`)
      Exact framing: `===CASE <id> OK|ERR <utf8_byte_len>\\n<json>\\n`
      Expected JSON schema:
        {
          "format": "png"|"jpeg"|"gif"|"webp"|"bmp"|"ico"|"avif"|"svg",
          "width": int,
          "height": int,
          "orientation": int | null,
          "displayWidth": int,
          "displayHeight": int,
          "hasAlpha": bool | null,
          "animated": bool | null
        }
  - `broken-dummy`: deliberately flawed engine (fooling control).
"""

from __future__ import annotations

import concurrent.futures
import io
import json
import math
import re
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Protocol

import imagesize
import pillow_heif
from lxml import etree
from PIL import Image

pillow_heif.register_heif_opener()

# W3C CSS Values 96 DPI absolute length conversion factors to CSS pixels
_CSS_UNIT_TO_PX: dict[str, float] = {
    "": 1.0,
    "px": 1.0,
    "pt": 96.0 / 72.0,
    "pc": 16.0,
    "in": 96.0,
    "cm": 96.0 / 2.54,
    "mm": 96.0 / 25.4,
    "q": 96.0 / 101.6,
}
_CSS_LEN_RE = re.compile(r"^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*([a-zA-Z%]*)\s*$")
_VIEWBOX_SEP_RE = re.compile(r"[\s,]+")

_PIL_FORMAT_MAP: dict[str, str] = {
    "PNG": "png",
    "JPEG": "jpeg",
    "MPO": "jpeg",
    "GIF": "gif",
    "WEBP": "webp",
    "BMP": "bmp",
    "ICO": "ico",
    "CUR": "ico",
    "AVIF": "avif",
    "HEIF": "avif",
}


@dataclass(frozen=True)
class ImageMeta:
    format: str
    width: int
    height: int
    orientation: int | None
    display_width: int
    display_height: int
    has_alpha: bool | None
    animated: bool | None


@dataclass(frozen=True)
class InspectResult:
    ok: bool
    info: ImageMeta | None = None
    error: str = ""
    timed_out: bool = False
    crashed: bool = False


class ImageMetaEngine(Protocol):
    name: str
    supports_metadata: bool  # orientation/alpha/animated in addition to format/width/height

    def inspect_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, InspectResult]: ...


def _parse_css_length_px(raw: str | None) -> float | None:
    if not raw:
        return None
    m = _CSS_LEN_RE.match(raw)
    if not m:
        return None
    val = float(m.group(1))
    unit = m.group(2).lower()
    if unit == "%" or unit not in _CSS_UNIT_TO_PX:
        return None
    px = val * _CSS_UNIT_TO_PX[unit]
    if not math.isfinite(px) or px <= 0.0:
        return None
    return px


def _parse_viewbox(raw: str | None) -> tuple[float, float] | None:
    if not raw:
        return None
    parts = [p for p in _VIEWBOX_SEP_RE.split(raw.strip()) if p]
    if len(parts) != 4:
        return None
    try:
        _, _, w, h = (float(p) for p in parts)
    except ValueError:
        return None
    if not (math.isfinite(w) and math.isfinite(h) and w > 0.0 and h > 0.0):
        return None
    return (w, h)


def parse_svg_oracle(raw: bytes) -> InspectResult | None:
    """Parse SVG root `<svg>` dimensions per W3C CSS Values 96 DPI + viewBox fallback.

    Returns `None` if bytes do not look like XML/SVG; returns `InspectResult(ok=False)`
    if it is an SVG lacking valid positive dimensions.
    """
    head = raw[:4096].lstrip(b"\xef\xbb\xbf \t\r\n")
    if not head.startswith(b"<"):
        return None
    if b"<svg" not in raw[:65536].lower() and b":svg" not in raw[:65536].lower():
        return None
    try:
        parser = etree.XMLParser(load_dtd=False, resolve_entities=False, no_network=True, recover=False)
        root = etree.fromstring(raw, parser=parser)
    except Exception as exc:
        return InspectResult(ok=False, error=f"Malformed SVG XML: {exc}")

    tag = str(root.tag)
    local = tag.split("}", 1)[1] if tag.startswith("{") else tag
    if local.lower() != "svg":
        return None

    w = _parse_css_length_px(root.get("width"))
    h = _parse_css_length_px(root.get("height"))
    vb = _parse_viewbox(root.get("viewBox") or root.get("viewbox"))

    if w is None and h is None:
        if vb is None:
            return InspectResult(ok=False, error="SVG missing valid width/height and viewBox")
        w, h = vb
    elif w is not None and h is None:
        if vb is not None:
            h = w * (vb[1] / vb[0])
        else:
            return InspectResult(ok=False, error="SVG missing height and viewBox")
    elif h is not None and w is None:
        if vb is not None:
            w = h * (vb[0] / vb[1])
        else:
            return InspectResult(ok=False, error="SVG missing width and viewBox")

    assert w is not None and h is not None
    wi = max(1, int(round(w)))
    hi = max(1, int(round(h)))
    return InspectResult(
        ok=True,
        info=ImageMeta(
            format="svg",
            width=wi,
            height=hi,
            orientation=None,
            display_width=wi,
            display_height=hi,
            has_alpha=None,
            animated=False,
        ),
    )


class PillowSvgEngine:
    """Gold-standard oracle combining Pillow 13 + pillow-heif 1.9 + lxml W3C CSS SVG."""

    name = "pillow"
    supports_metadata = True

    def _inspect_one(self, raw: bytes) -> InspectResult:
        if not raw:
            return InspectResult(ok=False, error="Empty input")
        svg_res = parse_svg_oracle(raw)
        if svg_res is not None:
            return svg_res

        try:
            with Image.open(io.BytesIO(raw)) as img:
                pil_fmt = (img.format or "").upper()
                fmt = _PIL_FORMAT_MAP.get(pil_fmt)
                if fmt is None:
                    return InspectResult(ok=False, error=f"Unsupported Pillow format: {pil_fmt}")
                w, h = img.size
                if w <= 0 or h <= 0:
                    return InspectResult(ok=False, error=f"Non-positive dimensions: {w}x{h}")

                # For ICO, select the largest entry if multiple sizes exist
                if fmt == "ico":
                    sizes = img.info.get("sizes")
                    if isinstance(sizes, (set, list, tuple)) and sizes:
                        best = max(sizes, key=lambda s: (s[0] * s[1], s[0], s[1]))
                        w, h = int(best[0]), int(best[1])

                orientation: int | None = None
                try:
                    exif = img.getexif()
                    ori_val = exif.get(274)
                    if isinstance(ori_val, int) and 1 <= ori_val <= 8:
                        orientation = ori_val
                except Exception:
                    pass

                disp_w, disp_h = (h, w) if (orientation in (5, 6, 7, 8)) else (w, h)

                has_alpha: bool | None = None
                if fmt in ("png", "webp", "bmp", "avif"):
                    has_alpha = (
                        img.mode in ("RGBA", "LA", "PA", "RGBa", "La")
                        or ("transparency" in img.info)
                    )
                elif fmt == "jpeg":
                    has_alpha = False

                animated: bool | None = None
                n_frames = getattr(img, "n_frames", 1)
                is_anim = getattr(img, "is_animated", False)
                if fmt in ("png", "gif", "webp", "avif"):
                    animated = bool(is_anim or (isinstance(n_frames, int) and n_frames > 1))
                elif fmt in ("jpeg", "bmp", "ico"):
                    animated = False

                return InspectResult(
                    ok=True,
                    info=ImageMeta(
                        format=fmt,
                        width=w,
                        height=h,
                        orientation=orientation,
                        display_width=disp_w,
                        display_height=disp_h,
                        has_alpha=has_alpha,
                        animated=animated,
                    ),
                )
        except Exception as exc:
            return InspectResult(ok=False, error=str(exc).strip())

    def inspect_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, InspectResult]:
        return {cid: self._inspect_one(raw) for cid, raw in items}


class ImagesizeEngine:
    """Independent pure-Python secondary cross-check oracle (`imagesize 2.0.1`)."""

    name = "imagesize"
    supports_metadata = False

    def _inspect_one(self, raw: bytes) -> InspectResult:
        if not raw:
            return InspectResult(ok=False, error="Empty input")
        with tempfile.NamedTemporaryFile(delete=True) as tf:
            tf.write(raw)
            tf.flush()
            try:
                w, h = imagesize.get(tf.name)
            except Exception as exc:
                return InspectResult(ok=False, error=str(exc))
        if not isinstance(w, (int, float)) or not isinstance(h, (int, float)) or w <= 0 or h <= 0:
            return InspectResult(ok=False, error="imagesize could not detect dimensions")
        wi, hi = int(round(w)), int(round(h))
        return InspectResult(
            ok=True,
            info=ImageMeta(
                format="unknown",
                width=wi,
                height=hi,
                orientation=None,
                display_width=wi,
                display_height=hi,
                has_alpha=None,
                animated=None,
            ),
        )

    def inspect_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, InspectResult]:
        return {cid: self._inspect_one(raw) for cid, raw in items}


def _parse_batch_framed_stdout(data: bytes) -> dict[str, tuple[bool, bytes]]:
    results: dict[str, tuple[bool, bytes]] = {}
    pos = 0
    n = len(data)
    prefix = b"===CASE "
    while pos < n:
        while pos < n and data[pos : pos + 1] in (b"\n", b"\r"):
            pos += 1
        if pos >= n:
            break
        nl = data.find(b"\n", pos)
        if nl == -1:
            raise ValueError(f"Truncated batch header at byte {pos}")
        header = data[pos:nl].decode("utf-8", errors="replace").rstrip("\r")
        if not header.startswith("===CASE "):
            raise ValueError(f"Expected '===CASE ' header, got {header!r}")
        parts = header[len(prefix) :].rsplit(" ", 2)
        if len(parts) != 3:
            raise ValueError(f"Malformed batch header: {header!r}")
        cid, status, blen_str = parts
        blen = int(blen_str)
        body_start = nl + 1
        body_end = body_start + blen
        if body_end > n:
            raise ValueError(
                f"Truncated batch payload for {cid}: need {blen}, have {n - body_start}"
            )
        results[cid] = (status == "OK", data[body_start:body_end])
        pos = body_end
    return results


def _decode_lean_json(text: str) -> InspectResult:
    try:
        obj = json.loads(text)
        if not isinstance(obj, dict):
            return InspectResult(ok=False, error="Output is not a JSON object")
        w = int(obj["width"])
        h = int(obj["height"])
        ori_raw = obj.get("orientation")
        ori = int(ori_raw) if ori_raw is not None else None
        dw = int(obj.get("displayWidth", h if ori in (5, 6, 7, 8) else w))
        dh = int(obj.get("displayHeight", w if ori in (5, 6, 7, 8) else h))
        ha = obj.get("hasAlpha")
        an = obj.get("animated")
        return InspectResult(
            ok=True,
            info=ImageMeta(
                format=str(obj["format"]).lower(),
                width=w,
                height=h,
                orientation=ori,
                display_width=dw,
                display_height=dh,
                has_alpha=bool(ha) if ha is not None else None,
                animated=bool(an) if an is not None else None,
            ),
        )
    except Exception as exc:
        return InspectResult(ok=False, error=f"JSON decode error: {exc}")


class LeanImageMetaCliEngine:
    """Adapter for our Lean 4 `image-meta-cli` binary (single `inspect` and `batch-inspect`)."""

    supports_metadata = True

    def __init__(
        self, binary: str | Path, *, batch: bool = False, workers: int = 8
    ) -> None:
        self.binary = str(binary)
        self.batch = batch
        self._workers = workers
        self.name = "lean-batch" if batch else "lean"

    def inspect_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, InspectResult]:
        if self.batch and len(items) > 1:
            with tempfile.TemporaryDirectory(prefix="lean_img_batch_") as tmpdir:
                tmp = Path(tmpdir)
                mlines: list[str] = []
                for idx, (cid, raw) in enumerate(items):
                    fp = tmp / f"img_{idx:06d}.bin"
                    fp.write_bytes(raw)
                    sid = cid.replace("\t", "_").replace("\n", "_")
                    mlines.append(f"{sid}\t{fp}")
                mpath = tmp / "manifest.tsv"
                mpath.write_text("\n".join(mlines) + "\n", encoding="utf-8")
                try:
                    proc = subprocess.run(
                        [self.binary, "batch-inspect", str(mpath)],
                        capture_output=True,
                        timeout=max(timeout_s, 10.0 + 0.02 * len(items)),
                    )
                except subprocess.TimeoutExpired:
                    return {
                        cid: InspectResult(ok=False, error="batch timeout", timed_out=True)
                        for cid, _ in items
                    }
                if proc.returncode < 0:
                    return {
                        cid: InspectResult(
                            ok=False, error=f"signal {-proc.returncode}", crashed=True
                        )
                        for cid, _ in items
                    }
                try:
                    framed = _parse_batch_framed_stdout(proc.stdout)
                except ValueError as exc:
                    return {
                        cid: InspectResult(ok=False, error=f"batch framing error: {exc}")
                        for cid, _ in items
                    }
                out: dict[str, InspectResult] = {}
                for cid, _ in items:
                    sid = cid.replace("\t", "_").replace("\n", "_")
                    if sid not in framed:
                        out[cid] = InspectResult(ok=False, error="missing from batch output")
                    else:
                        ok, pay = framed[sid]
                        txt = pay.decode("utf-8", errors="replace")
                        out[cid] = (
                            _decode_lean_json(txt)
                            if ok
                            else InspectResult(ok=False, error=txt.strip())
                        )
                return out

        def run_one(it: tuple[str, bytes]) -> tuple[str, InspectResult]:
            cid, raw = it
            try:
                proc = subprocess.run(
                    [self.binary, "inspect"], input=raw, capture_output=True, timeout=timeout_s
                )
            except subprocess.TimeoutExpired:
                return cid, InspectResult(ok=False, error="timeout", timed_out=True)
            if proc.returncode < 0:
                return cid, InspectResult(ok=False, error=f"signal {-proc.returncode}", crashed=True)
            if proc.returncode != 0:
                return cid, InspectResult(
                    ok=False, error=proc.stderr.decode("utf-8", errors="replace").strip()
                )
            return cid, _decode_lean_json(proc.stdout.decode("utf-8", errors="replace"))

        if len(items) <= 1:
            return dict(run_one(it) for it in items)
        with concurrent.futures.ThreadPoolExecutor(max_workers=self._workers) as ex:
            return dict(ex.map(run_one, items))


class BrokenDummyEngine:
    """Deliberately flawed engine (fooling control)."""

    name = "broken-dummy"
    supports_metadata = True

    def inspect_batch(
        self, items: list[tuple[str, bytes]], *, timeout_s: float = 10.0
    ) -> dict[str, InspectResult]:
        return {
            cid: InspectResult(
                ok=True,
                info=ImageMeta("png", 1, 1, None, 1, 1, False, False),
            )
            for cid, _ in items
        }


def make_engine(
    engine_name: str, *, binary: str | None = None, workers: int = 8
) -> ImageMetaEngine:
    if engine_name == "pillow":
        return PillowSvgEngine()
    if engine_name == "imagesize":
        return ImagesizeEngine()
    if engine_name == "lean":
        if not binary:
            raise ValueError("--bin is required for --engine lean")
        return LeanImageMetaCliEngine(binary, batch=False, workers=workers)
    if engine_name == "lean-batch":
        if not binary:
            raise ValueError("--bin is required for --engine lean-batch")
        return LeanImageMetaCliEngine(binary, batch=True, workers=workers)
    if engine_name == "broken-dummy":
        return BrokenDummyEngine()
    raise ValueError(f"Unknown engine: {engine_name!r}")
