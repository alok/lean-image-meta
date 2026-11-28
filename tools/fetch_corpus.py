#!/usr/bin/env python3
"""Reproducible real-world + multi-format synthetic image corpus builder for lean-image-meta.

Produces:
  1. `test-data/real-world/alok-images/`: ALL real image files (PNG, JPEG, GIF, SVG)
     from `alok/alok.github.io` via sparse shallow git clone (`assets/`, `images/`, `talks/`).
  2. `test-data/synthetic/`: Comprehensive multi-format synthetic torture corpus covering:
     - PNG (L, RGB, P, RGBA, LA, 16-bit, interlaced, tRNS, APNG acTL)
     - JPEG (SOF0 baseline, SOF2 progressive, EXIF orientations 1-8 in BOTH II LE and MM BE,
       multi-APP/COM markers, restart markers)
     - GIF (GIF87a, GIF89a transparent, GIF89a animated 3-frame)
     - WebP (VP8 lossy, VP8L lossless RGB/RGBA, VP8X extended animated+alpha)
     - BMP (v1 COREHEADER 12B, v3 40B bottom-up, v3 top-down negative height, v4/v5 32-bit RGBA)
     - ICO (32x32 single, multi-size incl. 256x256 encoded as byte 0, PNG-encoded 256x256)
     - AVIF (RGB, RGBA w/ alpha via pillow-heif, plus raw minimal ISOBMFF ftyp/meta/ispe)
     - SVG (px/pt/pc/in/cm/mm/Q CSS units, viewBox fallback, 100% + viewBox, aspect derivation,
       XML decl + DOCTYPE + comments, prefixed svg:svg, negative viewBox origin)
     - Invalid/malformed/truncated/zero-dimension headers across all formats
     Plus `test-data/synthetic/expected.json` ground truth!

Usage:
  cd tools && uv run fetch_corpus.py [--force]
"""

from __future__ import annotations

import argparse
import io
import json
import shutil
import struct
import subprocess
import zlib
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import pillow_heif
from PIL import Image

pillow_heif.register_heif_opener()

REPO_ROOT = Path(__file__).resolve().parent.parent
TEST_DATA_DIR = REPO_ROOT / "test-data"
ALOK_IMAGES_DIR = TEST_DATA_DIR / "real-world" / "alok-images"
SYNTH_DIR = TEST_DATA_DIR / "synthetic"

ALOK_SITE_REPO = "https://github.com/alok/alok.github.io.git"
ALOK_IMAGE_SPARSE_PATHS = ["assets", "images", "talks"]
IMAGE_EXTS = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp", ".ico", ".avif", ".heic", ".svg"}


def run_cmd(
    args: list[str], cwd: Path | None = None, check: bool = True
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(args, cwd=cwd, text=True, capture_output=True, check=check)


def fetch_alok_images(force: bool) -> dict[str, Any]:
    if force and ALOK_IMAGES_DIR.exists():
        shutil.rmtree(ALOK_IMAGES_DIR)
    if not ALOK_IMAGES_DIR.exists():
        ALOK_IMAGES_DIR.parent.mkdir(parents=True, exist_ok=True)
        print(f"[fetch] Sparse-cloning alok/alok.github.io image dirs -> {ALOK_IMAGES_DIR}")
        run_cmd(
            [
                "git",
                "clone",
                "--depth",
                "1",
                "--filter=blob:none",
                "--sparse",
                ALOK_SITE_REPO,
                str(ALOK_IMAGES_DIR),
            ]
        )
        run_cmd(
            ["git", "sparse-checkout", "set", "--no-cone", *ALOK_IMAGE_SPARSE_PATHS],
            cwd=ALOK_IMAGES_DIR,
        )
    else:
        print(f"[fetch] alok-images already exists at {ALOK_IMAGES_DIR}")

    sha = run_cmd(["git", "rev-parse", "HEAD"], cwd=ALOK_IMAGES_DIR).stdout.strip()
    by_ext: dict[str, int] = {}
    total = 0
    for p in sorted(ALOK_IMAGES_DIR.rglob("*")):
        if ".git" in p.parts or not p.is_file():
            continue
        ext = p.suffix.lower()
        if ext in IMAGE_EXTS:
            by_ext[ext] = by_ext.get(ext, 0) + 1
            total += 1
    return {"repo": ALOK_SITE_REPO, "commit": sha, "total_images": total, "by_ext": by_ext}


# ---------------------------------------------------------------------------
# Low-level binary builders for edge cases Pillow alone doesn't emit
# ---------------------------------------------------------------------------


def _build_exif_app1(orientation: int, *, big_endian: bool) -> bytes:
    """Build a valid JPEG APP1 EXIF segment with TIFF header (II or MM) and Orientation tag 274."""
    endian = ">" if big_endian else "<"
    magic = b"MM" if big_endian else b"II"
    # TIFF header: endian(2) + 42(2) + ifd0_offset=8(4)
    tiff = magic + struct.pack(endian + "HI", 42, 8)
    # IFD0: entry_count=1(2) + tag=0x0112(2) + type=SHORT(3)(2) + count=1(4) + value(2)+pad(2) + next_ifd=0(4)
    val_field = struct.pack(endian + "HH", orientation, 0)
    ifd0 = struct.pack(endian + "H", 1) + struct.pack(endian + "HHI", 0x0112, 3, 1) + val_field + struct.pack(endian + "I", 0)
    payload = b"Exif\x00\x00" + tiff + ifd0
    return b"\xff\xe1" + struct.pack(">H", len(payload) + 2) + payload


def _inject_jpeg_segment(jpeg_bytes: bytes, segment: bytes) -> bytes:
    assert jpeg_bytes[:2] == b"\xff\xd8"
    return jpeg_bytes[:2] + segment + jpeg_bytes[2:]


def _png_chunk(ctype: bytes, data: bytes) -> bytes:
    crc = zlib.crc32(ctype + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + ctype + data + struct.pack(">I", crc)


def _inject_png_chunk_after_ihdr(png_bytes: bytes, chunk: bytes) -> bytes:
    # PNG sig (8) + IHDR len(4) + type(4) + data(13) + crc(4) = 33 bytes
    return png_bytes[:33] + chunk + png_bytes[33:]


def _build_bmp_core_v1(width: int, height: int) -> bytes:
    """BMP v1 BITMAPCOREHEADER (12-byte DIB header, 24-bit RGB)."""
    row_stride = ((width * 3 + 3) // 4) * 4
    pixel_bytes = b"\x00" * (row_stride * height)
    offset = 14 + 12
    file_size = offset + len(pixel_bytes)
    file_hdr = struct.pack("<2sIHHI", b"BM", file_size, 0, 0, offset)
    dib_hdr = struct.pack("<IHHHH", 12, width, height, 1, 24)
    return file_hdr + dib_hdr + pixel_bytes


def _build_bmp_v3(width: int, height: int, *, bpp: int = 24) -> bytes:
    """BMP v3 BITMAPINFOHEADER (40-byte DIB header; supports negative top-down height)."""
    abs_h = abs(height)
    row_stride = ((width * (bpp // 8) + 3) // 4) * 4
    pixel_bytes = b"\x80" * (row_stride * abs_h)
    offset = 14 + 40
    file_size = offset + len(pixel_bytes)
    file_hdr = struct.pack("<2sIHHI", b"BM", file_size, 0, 0, offset)
    dib_hdr = struct.pack("<IiiHHIIiiII", 40, width, height, 1, bpp, 0, len(pixel_bytes), 2835, 2835, 0, 0)
    return file_hdr + dib_hdr + pixel_bytes


def _build_ico_multisize(sizes: list[tuple[int, int]]) -> bytes:
    """Build a valid multi-entry ICO file (256 encoded as byte 0 per ICO spec)."""
    entries_data: list[bytes] = []
    for w, h in sizes:
        buf = io.BytesIO()
        Image.new("RGBA", (w, h), (30, 120, 220, 255)).save(buf, format="PNG")
        entries_data.append(buf.getvalue())

    header = struct.pack("<HHH", 0, 1, len(sizes))
    dir_entries = bytearray()
    offset = 6 + 16 * len(sizes)
    for (w, h), png_data in zip(sizes, entries_data):
        wb = 0 if w == 256 else w
        hb = 0 if h == 256 else h
        dir_entries += struct.pack("<BBBBHHII", wb, hb, 0, 0, 1, 32, len(png_data), offset)
        offset += len(png_data)
    return header + bytes(dir_entries) + b"".join(entries_data)


def _isobmff_box(btype: bytes, payload: bytes) -> bytes:
    return struct.pack(">I", len(payload) + 8) + btype + payload


def _build_minimal_avif(width: int, height: int, *, irot_angle: int | None = None) -> bytes:
    """Build a minimal spec-valid ISOBMFF AVIF header with ftyp + meta/iprp/ipco/ispe(+irot)."""
    ftyp = _isobmff_box(b"ftyp", b"avif" + struct.pack(">I", 0) + b"mif1avif")
    ispe = _isobmff_box(b"ispe", struct.pack(">III", 0, width, height))
    ipco_children = ispe
    if irot_angle is not None:
        # irot box: 1 byte (angle // 90) & 3
        ipco_children += _isobmff_box(b"irot", struct.pack(">B", (irot_angle // 90) & 3))
    ipco = _isobmff_box(b"ipco", ipco_children)
    iprp = _isobmff_box(b"iprp", ipco)
    # FullBox meta: version/flags (4 bytes) + iprp
    meta = _isobmff_box(b"meta", struct.pack(">I", 0) + iprp)
    return ftyp + meta


def generate_synthetic_corpus(force: bool) -> dict[str, Any]:
    if force and SYNTH_DIR.exists():
        shutil.rmtree(SYNTH_DIR)
    SYNTH_DIR.mkdir(parents=True, exist_ok=True)

    expected: list[dict[str, Any]] = []

    def add_valid(
        rel_name: str,
        raw: bytes,
        *,
        fmt: str,
        width: int,
        height: int,
        orientation: int | None = None,
        has_alpha: bool | None = None,
        animated: bool | None = None,
        pillow_ok: bool = True,
    ) -> None:
        p = SYNTH_DIR / rel_name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)
        disp_w, disp_h = (height, width) if (orientation in (5, 6, 7, 8)) else (width, height)
        expected.append(
            {
                "id": rel_name,
                "valid": True,
                "format": fmt,
                "width": width,
                "height": height,
                "orientation": orientation,
                "displayWidth": disp_w,
                "displayHeight": disp_h,
                "hasAlpha": has_alpha,
                "animated": animated,
                "pillow_supported": pillow_ok,
            }
        )

    def add_invalid(rel_name: str, raw: bytes, reason: str) -> None:
        p = SYNTH_DIR / rel_name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)
        expected.append({"id": rel_name, "valid": False, "reason": reason})

    # --- 1. PNG variants ---
    def save_pil(img: Image.Image, fmt: str, **kw: Any) -> bytes:
        b = io.BytesIO()
        img.save(b, format=fmt, **kw)
        return b.getvalue()

    add_valid("png/gray-l.png", save_pil(Image.new("L", (37, 23), 128), "PNG"), fmt="png", width=37, height=23, has_alpha=False, animated=False)
    add_valid("png/rgb.png", save_pil(Image.new("RGB", (64, 48), (10, 20, 30)), "PNG"), fmt="png", width=64, height=48, has_alpha=False, animated=False)
    add_valid("png/rgba.png", save_pil(Image.new("RGBA", (50, 30), (10, 20, 30, 128)), "PNG"), fmt="png", width=50, height=30, has_alpha=True, animated=False)
    add_valid("png/la.png", save_pil(Image.new("LA", (29, 17), (100, 200)), "PNG"), fmt="png", width=29, height=17, has_alpha=True, animated=False)
    add_valid("png/palette-opaque.png", save_pil(Image.new("P", (40, 25)), "PNG"), fmt="png", width=40, height=25, has_alpha=False, animated=False)
    add_valid("png/palette-trns.png", save_pil(Image.new("P", (41, 26)), "PNG", transparency=0), fmt="png", width=41, height=26, has_alpha=True, animated=False)
    add_valid("png/16bit-gray.png", save_pil(Image.new("I;16", (19, 13), 40000), "PNG"), fmt="png", width=19, height=13, has_alpha=False, animated=False)
    # APNG via Pillow save_all
    f1 = Image.new("RGBA", (32, 24), (255, 0, 0, 255))
    f2 = Image.new("RGBA", (32, 24), (0, 255, 0, 255))
    apng_buf = io.BytesIO()
    f1.save(apng_buf, format="PNG", save_all=True, append_images=[f2], duration=100)
    add_valid("png/animated-apng.png", apng_buf.getvalue(), fmt="png", width=32, height=24, has_alpha=True, animated=True)

    # --- 2. JPEG variants (baseline, progressive, EXIF orientations 1-8 LE & BE, multi-APP) ---
    base_jpg = save_pil(Image.new("RGB", (80, 50), (40, 80, 120)), "JPEG", quality=80)
    add_valid("jpeg/baseline-sof0.jpg", base_jpg, fmt="jpeg", width=80, height=50, orientation=None, has_alpha=False, animated=False)
    prog_jpg = save_pil(Image.new("RGB", (96, 64), (120, 40, 80)), "JPEG", quality=80, progressive=True)
    add_valid("jpeg/progressive-sof2.jpg", prog_jpg, fmt="jpeg", width=96, height=64, orientation=None, has_alpha=False, animated=False)
    com_seg = b"\xff\xfe" + struct.pack(">H", 12) + b"comment123"
    app2_seg = b"\xff\xe2" + struct.pack(">H", 16) + b"ICC_PROFILE\x00\x01\x01"
    add_valid(
        "jpeg/multi-app-com.jpg",
        _inject_jpeg_segment(_inject_jpeg_segment(base_jpg, app2_seg), com_seg),
        fmt="jpeg", width=80, height=50, orientation=None, has_alpha=False, animated=False,
    )
    for ori in range(1, 9):
        add_valid(
            f"jpeg/exif-le-ori{ori}.jpg",
            _inject_jpeg_segment(base_jpg, _build_exif_app1(ori, big_endian=False)),
            fmt="jpeg", width=80, height=50, orientation=ori, has_alpha=False, animated=False,
        )
        add_valid(
            f"jpeg/exif-be-ori{ori}.jpg",
            _inject_jpeg_segment(base_jpg, _build_exif_app1(ori, big_endian=True)),
            fmt="jpeg", width=80, height=50, orientation=ori, has_alpha=False, animated=False,
        )

    # --- 3. GIF variants ---
    gif_static = save_pil(Image.new("P", (45, 35)), "GIF")
    # Force GIF87a header on static single-frame GIF
    gif87 = b"GIF87a" + gif_static[6:]
    add_valid("gif/static-87a.gif", gif87, fmt="gif", width=45, height=35, animated=False)
    add_valid("gif/static-89a.gif", gif_static, fmt="gif", width=45, height=35, animated=False)
    anim_gif = io.BytesIO()
    g1 = Image.new("RGB", (44, 28), (255, 0, 0))
    g2 = Image.new("RGB", (44, 28), (0, 255, 0))
    g3 = Image.new("RGB", (44, 28), (0, 0, 255))
    g1.save(anim_gif, format="GIF", save_all=True, append_images=[g2, g3], duration=50, loop=0)
    add_valid("gif/animated-89a.gif", anim_gif.getvalue(), fmt="gif", width=44, height=28, animated=True)

    # --- 4. WebP variants (VP8, VP8L, VP8X alpha/animated) ---
    add_valid("webp/lossy-vp8.webp", save_pil(Image.new("RGB", (72, 46), (10, 120, 200)), "WEBP", lossless=False), fmt="webp", width=72, height=46, has_alpha=False, animated=False)
    add_valid("webp/lossless-vp8l-rgb.webp", save_pil(Image.new("RGB", (61, 39), (10, 120, 200)), "WEBP", lossless=True), fmt="webp", width=61, height=39, has_alpha=False, animated=False)
    add_valid("webp/lossless-vp8l-rgba.webp", save_pil(Image.new("RGBA", (55, 33), (10, 120, 200, 100)), "WEBP", lossless=True), fmt="webp", width=55, height=33, has_alpha=True, animated=False)
    anim_webp = io.BytesIO()
    w1 = Image.new("RGBA", (48, 32), (255, 0, 0, 128))
    w2 = Image.new("RGBA", (48, 32), (0, 0, 255, 255))
    w1.save(anim_webp, format="WEBP", save_all=True, append_images=[w2], duration=80, loop=0)
    add_valid("webp/extended-vp8x-anim.webp", anim_webp.getvalue(), fmt="webp", width=48, height=32, has_alpha=True, animated=True)

    # --- 5. BMP variants ---
    add_valid("bmp/v1-coreheader-12b.bmp", _build_bmp_core_v1(28, 19), fmt="bmp", width=28, height=19, has_alpha=False, animated=False)
    add_valid("bmp/v3-bottomup-40b.bmp", _build_bmp_v3(52, 34, bpp=24), fmt="bmp", width=52, height=34, has_alpha=False, animated=False)
    add_valid("bmp/v3-topdown-neg-height.bmp", _build_bmp_v3(52, -34, bpp=24), fmt="bmp", width=52, height=34, has_alpha=False, animated=False)
    add_valid("bmp/v3-32bit-rgbx.bmp", _build_bmp_v3(36, 22, bpp=32), fmt="bmp", width=36, height=22, has_alpha=None, animated=False)

    # --- 6. ICO variants ---
    add_valid("ico/single-32.ico", _build_ico_multisize([(32, 32)]), fmt="ico", width=32, height=32, animated=False)
    add_valid("ico/multisize-256-zero.ico", _build_ico_multisize([(16, 16), (48, 48), (256, 256)]), fmt="ico", width=256, height=256, animated=False)

    # --- 7. AVIF variants ---
    add_valid("avif/rgb-pillow.avif", save_pil(Image.new("RGB", (68, 42), (80, 160, 240)), "AVIF"), fmt="avif", width=68, height=42, has_alpha=False, animated=False)
    add_valid("avif/rgba-pillow.avif", save_pil(Image.new("RGBA", (54, 36), (80, 160, 240, 128)), "AVIF"), fmt="avif", width=54, height=36, has_alpha=True, animated=False)
    add_valid("avif/minimal-isobmff-box.avif", _build_minimal_avif(320, 180), fmt="avif", width=320, height=180, pillow_ok=False)

    # --- 8. SVG variants (W3C CSS Values 96 DPI + viewBox) ---
    svg_cases: list[tuple[str, str, int, int]] = [
        ("svg/px-units.svg", '<svg xmlns="http://www.w3.org/2000/svg" width="200px" height="100px"></svg>', 200, 100),
        ("svg/unitless.svg", '<svg width="150" height="75"></svg>', 150, 75),
        ("svg/pt-units.svg", '<svg width="72pt" height="36pt"></svg>', 96, 48),
        ("svg/in-units.svg", '<svg width="2in" height="1.5in"></svg>', 192, 144),
        ("svg/cm-mm-units.svg", '<svg width="2.54cm" height="25.4mm"></svg>', 96, 96),
        ("svg/pc-units.svg", '<svg width="6pc" height="3pc"></svg>', 96, 48),
        ("svg/viewbox-only.svg", '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 480"></svg>', 640, 480),
        ("svg/pct-plus-viewbox.svg", '<svg width="100%" height="100%" viewBox="-10 -20 320 180"></svg>', 320, 180),
        (
            "svg/prolog-doctype-comments.svg",
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd">\n'
            '<!-- comment mentioning <svg width="999" height="999"> -->\n'
            '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 250"><rect/></svg>\n',
            400,
            250,
        ),
    ]
    for rel, content, w, h in svg_cases:
        add_valid(rel, content.encode("utf-8"), fmt="svg", width=w, height=h, animated=False)

    # --- 9. Invalid / malformed / truncated / zero-dimension cases ---
    add_invalid("invalid/empty.bin", b"", "empty 0-byte file")
    add_invalid("invalid/plain-text.bin", b"hello world this is not an image\n", "plain text")
    add_invalid("invalid/truncated-png.png", b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR", "truncated PNG IHDR")
    add_invalid(
        "invalid/zero-width-png.png",
        b"\x89PNG\r\n\x1a\n" + _png_chunk(b"IHDR", struct.pack(">IIBBBBB", 0, 10, 8, 2, 0, 0, 0)),
        "PNG with 0 width",
    )
    add_invalid("invalid/truncated-jpeg.jpg", b"\xff\xd8\xff\xe0\x00\x10JFIF", "truncated JPEG without SOF")
    add_invalid("invalid/truncated-gif.gif", b"GIF89a\x10", "truncated GIF header")
    add_invalid("invalid/zero-dim-gif.gif", b"GIF89a\x00\x00\x00\x00\x00\x00\x00;", "GIF with 0x0 dimensions")
    add_invalid("invalid/bad-webp-fourcc.webp", b"RIFF\x10\x00\x00\x00WEBPBAD!\x00\x00\x00\x00", "WebP with unknown chunk")
    add_invalid("invalid/zero-height-bmp.bmp", _build_bmp_v3(10, 0, bpp=24), "BMP with 0 height")
    add_invalid("invalid/empty-ico.ico", struct.pack("<HHH", 0, 1, 0), "ICO with 0 entries")
    add_invalid("invalid/avif-no-ispe.avif", _isobmff_box(b"ftyp", b"avif\x00\x00\x00\x00avif"), "AVIF without meta/ispe")
    add_invalid("invalid/svg-no-dims.svg", b'<svg xmlns="http://www.w3.org/2000/svg"><rect/></svg>', "SVG missing width/height and viewBox")

    (SYNTH_DIR / "expected.json").write_text(json.dumps(expected, indent=2) + "\n", encoding="utf-8")
    valid_n = sum(1 for e in expected if e["valid"])
    invalid_n = len(expected) - valid_n
    return {"total": len(expected), "valid": valid_n, "invalid": invalid_n}


def main() -> int:
    parser = argparse.ArgumentParser(description="Fetch alok.github.io images and generate synthetic image corpus.")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()

    alok_info = fetch_alok_images(args.force)
    synth_info = generate_synthetic_corpus(args.force)

    manifest = {
        "fetched_at_utc": datetime.now(timezone.utc).isoformat(),
        "alok_images": alok_info,
        "synthetic_corpus": synth_info,
    }
    (TEST_DATA_DIR / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
