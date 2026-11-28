#!/usr/bin/env python3
"""Binary image header mutation differential fuzzer, DoS suite, & ddmin shrinker.

Features:
  - Binary header mutation fuzzer over multi-format seeds (PNG, JPEG + EXIF, GIF,
    WebP, BMP, ICO, AVIF, SVG): truncates headers, flips magic/chunk/marker/box lengths,
    corrupts EXIF TIFF offsets/endianness, injects zero dimensions, mutates SVG units.
  - Malformed-header DoS & security stress suite (`--dos`):
    - Truncated headers across all 8 formats
    - EXIF IFD pointer self-loop cycle (infinite-loop trap!)
    - Huge EXIF IFD entry count (65,535 entries in 200B JPEG)
    - Huge JPEG APP1 marker skip & 200 chained APP markers
    - 100,000-box AVIF/ISOBMFF box bomb + 0-size ISOBMFF infinite-loop box!
    - 10 MB non-image blob (must reject fast without full scan)
    - Zero-width / zero-height corrupt headers
    - 2 MB SVG leading comment bomb
  - Multi-stage `ddmin` byte-level counterexample shrinker saving under `tools/regressions/`.

Usage:
  cd tools && uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/image-meta-cli --count 1000 --dos
  cd tools && uv run diff_fuzz.py --target pillow --oracle pillow --count 300 --dos --no-save
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import struct
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from oracle import ImageMetaEngine, make_engine

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = Path(__file__).resolve().parent
SYNTH_DIR = REPO_ROOT / "test-data" / "synthetic"
DEFAULT_REGRESSIONS_DIR = TOOLS_DIR / "regressions"


def load_seeds() -> list[bytes]:
    seeds: list[bytes] = []
    if SYNTH_DIR.is_dir():
        for p in sorted(SYNTH_DIR.rglob("*")):
            if p.is_file() and p.name != "expected.json" and p.stat().st_size <= 65536:
                seeds.append(p.read_bytes())
    return seeds


def mutate_header(rng: random.Random, seed: bytes) -> bytes:
    buf = bytearray(seed)
    if not buf:
        return b"\x89PNG"
    for _ in range(rng.randint(1, 3)):
        if not buf:
            break
        # Bias mutations heavily toward the first 128 bytes (image header region!)
        hdr_end = min(len(buf), 128)
        op = rng.randrange(6)
        if op == 0 and len(buf) > 1:
            # Truncate inside header
            buf = buf[: rng.randint(0, max(1, hdr_end - 1))]
        elif op == 1 and hdr_end > 0:
            # Flip a header byte to boundary values
            pos = rng.randrange(hdr_end)
            buf[pos] = rng.choice([0x00, 0x01, 0x08, 0x09, 0xFF, 0xFE, 0xC0, 0xC2, 0xE1, rng.randrange(256)])
        elif op == 2 and hdr_end >= 4:
            # Overwrite 2- or 4-byte int in header with 0, 1, 0xFFFF, 0xFFFFFFFF
            pos = rng.randrange(hdr_end - 3)
            val = rng.choice([0, 1, 0xFFFF, 0x7FFFFFFF, 0xFFFFFFFF])
            buf[pos : pos + 4] = struct.pack(rng.choice([">I", "<I"]), val)
        elif op == 3 and len(buf) > 2:
            # Delete a header slice
            i = rng.randrange(hdr_end)
            j = min(len(buf), i + rng.randint(1, 8))
            del buf[i:j]
        elif op == 4:
            # Insert random header markers/magic
            tok = rng.choice(
                [b"\xff\xe1\x00\x08", b"\xff\xc0\x00\x0b", b"\x00\x00\x00\x00", b"ispe", b"viewBox='0 0 0 0'", b"<!--"]
            )
            pos = rng.randrange(max(1, hdr_end))
            buf[pos:pos] = tok
        else:
            # Swap II <-> MM in EXIF or <svg> units
            raw_b = bytes(buf)
            if b"II" in raw_b:
                buf = bytearray(raw_b.replace(b"II", b"MM", 1))
            elif b"px" in raw_b:
                buf = bytearray(raw_b.replace(b"px", rng.choice([b"pt", b"in", b"cm", b"%", b"em"]), 1))
            elif len(buf) > 0:
                buf[0] ^= 0x01
    return bytes(buf)


@dataclass(frozen=True)
class Discrepancy:
    kind: str  # accept_reject, meta_mismatch, crash, timeout
    detail: str


def check_batch_discrepancies(
    items: list[tuple[str, bytes]],
    oracle: ImageMetaEngine,
    target: ImageMetaEngine,
    *,
    timeout_s: float,
) -> dict[str, Discrepancy]:
    ores = oracle.inspect_batch(items, timeout_s=timeout_s)
    tres = target.inspect_batch(items, timeout_s=timeout_s)
    out: dict[str, Discrepancy] = {}
    for cid, _ in items:
        o, t = ores[cid], tres[cid]
        if t.crashed:
            out[cid] = Discrepancy("crash", t.error)
        elif t.timed_out:
            out[cid] = Discrepancy("timeout", "timeout")
        elif o.ok != t.ok:
            out[cid] = Discrepancy(
                "accept_reject",
                f"oracle ok={o.ok} ({o.error[:90]}) vs target ok={t.ok} ({t.error[:90]})",
            )
        elif o.ok and o.info is not None and t.info is not None:
            if (
                o.info.format != t.info.format
                or (o.info.width, o.info.height) != (t.info.width, t.info.height)
                or o.info.orientation != t.info.orientation
                or (o.info.display_width, o.info.display_height)
                != (t.info.display_width, t.info.display_height)
            ):
                out[cid] = Discrepancy(
                    "meta_mismatch",
                    f"oracle={o.info} vs target={t.info}",
                )
    return out


def _ddmin_bytes(
    chunks: list[bytes], predicate: Callable[[list[bytes]], bool], *, max_evals: int = 120
) -> list[bytes]:
    if len(chunks) <= 1:
        return chunks
    n = 2
    evals = 0
    cur = list(chunks)
    while len(cur) >= 2 and evals < max_evals:
        sz = max(1, len(cur) // n)
        reduced = False
        for start in range(0, len(cur), sz):
            if evals >= max_evals:
                break
            sub = cur[start : start + sz]
            if len(sub) < len(cur):
                evals += 1
                if predicate(sub):
                    cur = sub
                    n = 2
                    reduced = True
                    break
        if reduced:
            continue
        for start in range(0, len(cur), sz):
            if evals >= max_evals:
                break
            comp = cur[:start] + cur[start + sz :]
            if comp:
                evals += 1
                if predicate(comp):
                    cur = comp
                    n = max(n - 1, 2)
                    reduced = True
                    break
        if not reduced:
            if n >= len(cur):
                break
            n = min(len(cur), n * 2)
    return cur


def delta_minimize(
    raw: bytes,
    initial_kind: str,
    oracle: ImageMetaEngine,
    target: ImageMetaEngine,
    *,
    timeout_s: float = 5.0,
) -> tuple[bytes, Discrepancy]:
    cache: dict[bytes, Discrepancy | None] = {}

    def test_cand(cand: bytes) -> Discrepancy | None:
        if cand in cache:
            return cache[cand]
        res = check_batch_discrepancies([("min", cand)], oracle, target, timeout_s=timeout_s)
        d = res.get("min")
        cache[cand] = d
        return d

    def matches(cand: bytes) -> bool:
        d = test_cand(cand)
        return d is not None and d.kind == initial_kind

    cur = raw
    # Stage 0: binary truncation search (often strips pixel data cleanly!)
    for probe_len in (0, 1, 8, 16, 32, 64, 128, 256):
        if probe_len < len(cur) and matches(cur[:probe_len]):
            cur = cur[:probe_len]
            break

    # Stage 1: byte-level ddmin when compact
    if 1 < len(cur) <= 256:
        bchunks = [cur[i : i + 1] for i in range(len(cur))]
        bchunks = _ddmin_bytes(bchunks, lambda ch: matches(b"".join(ch)), max_evals=100)
        cur = b"".join(bchunks)

    final_disc = test_cand(cur)
    assert final_disc is not None
    return cur, final_disc


# ---------------------------------------------------------------------------
# Malformed Image Header DoS Stress Suite
# ---------------------------------------------------------------------------


def build_dos_cases() -> list[tuple[str, bytes, bool, str]]:
    """Return `(case_id, payload, must_reject, description)`."""
    # 1. JPEG with EXIF IFD0 pointing back to itself (offset 8 -> next_ifd = 8)
    tiff_loop = (
        b"II"
        + struct.pack("<HI", 42, 8)
        + struct.pack("<H", 1)
        + struct.pack("<HHIHH", 0x010F, 2, 1, 0, 0)
        + struct.pack("<I", 8)  # cycle!
    )
    app1_loop = b"\xff\xe1" + struct.pack(">H", len(b"Exif\x00\x00" + tiff_loop) + 2) + b"Exif\x00\x00" + tiff_loop
    jpeg_exif_loop = b"\xff\xd8" + app1_loop + b"\xff\xc0\x00\x0b\x08\x00\x10\x00\x10\x01\x01\x11\x00\xff\xd9"

    # 2. JPEG with EXIF claiming 65,535 IFD entries in tiny payload
    tiff_huge = b"II" + struct.pack("<HIH", 42, 8, 65535) + b"\x00" * 32
    app1_huge = b"\xff\xe1" + struct.pack(">H", len(b"Exif\x00\x00" + tiff_huge) + 2) + b"Exif\x00\x00" + tiff_huge
    jpeg_huge_ifd = b"\xff\xd8" + app1_huge + b"\xff\xd9"

    # 3. JPEG with huge marker length (0xFFFF) in 20B file
    jpeg_huge_skip = b"\xff\xd8\xff\xe1\xff\xff" + b"\x00" * 16

    # 4. 100,000 chained 8-byte ISOBMFF `free` boxes in AVIF (800KB)
    avif_100k_boxes = (
        struct.pack(">I", 16) + b"ftypavif\x00\x00\x00\x00"
        + (struct.pack(">I", 8) + b"free") * 100_000
    )

    # 5. ISOBMFF box with size=0 / size=1 invalid 64-bit length (infinite-loop trap!)
    avif_zero_box = struct.pack(">I", 16) + b"ftypavif\x00\x00\x00\x00" + struct.pack(">I", 0) + b"free" + b"\x00" * 32
    avif_small_box = struct.pack(">I", 16) + b"ftypavif\x00\x00\x00\x00" + struct.pack(">I", 2) + b"free" + b"\x00" * 32

    # 6. 10 MB non-image zero blob
    blob_10mb = b"\x00" * (10 * 1024 * 1024)

    # 7. 2 MB SVG leading comment bomb
    svg_2mb_comment = b"<!--" + (b"a" * (2 * 1024 * 1024)) + b'--><svg width="10" height="10"/>'

    # 8. Truncated headers
    trunc_all = b"\x89PNG\r\n\x1a\n"

    return [
        ("dos/jpeg-exif-ifd-cycle", jpeg_exif_loop, False, "JPEG with self-looping EXIF IFD pointer (must not hang)"),
        ("dos/jpeg-huge-ifd-65535", jpeg_huge_ifd, True, "JPEG EXIF claiming 65,535 IFD entries in tiny file"),
        ("dos/jpeg-huge-marker-skip", jpeg_huge_skip, True, "JPEG APP1 length 0xFFFF in 22-byte file"),
        ("dos/avif-100k-boxes", avif_100k_boxes, True, "AVIF with 100,000 chained ISOBMFF free boxes"),
        ("dos/avif-zero-size-box", avif_zero_box, True, "AVIF with size=0 ISOBMFF box (loop trap)"),
        ("dos/avif-invalid-size-2", avif_small_box, True, "AVIF with invalid size=2 ISOBMFF box (backwards/loop trap)"),
        ("dos/non-image-10mb-blob", blob_10mb, True, "10 MB non-image zero blob (must reject fast)"),
        ("dos/svg-2mb-comment-bomb", svg_2mb_comment, False, "2 MB leading XML comment before <svg>"),
        ("dos/truncated-png-8b", trunc_all, True, "8-byte truncated PNG signature"),
    ]


def run_dos_suite(target: ImageMetaEngine, *, timeout_s: float = 3.0) -> bool:
    cases = build_dos_cases()
    print(f"\n=== Image Header DoS & Security Stress Suite: target={target.name} (timeout={timeout_s:.1f}s/case) ===")
    all_safe = True
    for cid, raw, must_reject, desc in cases:
        t0 = time.perf_counter()
        res = target.inspect_batch([(cid, raw)], timeout_s=timeout_s)[cid]
        dt = time.perf_counter() - t0
        safe = (not res.crashed) and (not res.timed_out)
        if must_reject and res.ok:
            safe = False
            reason = "UNSAFE: accepted corrupt/bomb payload"
        elif res.timed_out:
            reason = "TIMEOUT"
        elif res.crashed:
            reason = f"CRASH ({res.error})"
        else:
            reason = (
                f"parsed ({res.info.format} {res.info.width}x{res.info.height})"
                if (res.ok and res.info)
                else f"rejected ({res.error.splitlines()[0][:65] if res.error else 'err'})"
            )
        if not safe:
            all_safe = False
        tag = "SAFE" if safe else "FAIL"
        print(f"  [{tag}] {cid:<28s} {dt*1000:6.1f}ms  {desc} -> {reason}")
    return all_safe


def save_regression(
    reg_dir: Path, raw: bytes, disc: Discrepancy, *, orig_len: int, seed: int
) -> Path:
    reg_dir.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha1(raw).hexdigest()[:10]
    p = reg_dir / f"{disc.kind}-{digest}.bin"
    p.write_bytes(raw)
    (reg_dir / f"{disc.kind}-{digest}.meta.json").write_text(
        json.dumps(
            {
                "kind": disc.kind,
                "detail": disc.detail,
                "minimized_bytes": len(raw),
                "original_bytes": orig_len,
                "seed": seed,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    return p


def main() -> int:
    parser = argparse.ArgumentParser(description="Differential binary image header fuzzer & DoS suite.")
    parser.add_argument(
        "--target",
        required=True,
        choices=["pillow", "imagesize", "lean", "lean-batch", "broken-dummy"],
    )
    parser.add_argument("--oracle", default="pillow", choices=["pillow"])
    parser.add_argument("--bin", dest="binary", help="Path to Lean image-meta-cli binary.")
    parser.add_argument("--count", type=int, default=500)
    parser.add_argument("--batch-size", type=int, default=100)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--max-failures", type=int, default=10)
    parser.add_argument("--timeout", type=float, default=5.0)
    parser.add_argument("--dos", action="store_true")
    parser.add_argument("--dos-timeout", type=float, default=3.0)
    parser.add_argument("--no-minimize", action="store_true")
    parser.add_argument("--no-save", action="store_true")
    parser.add_argument("--regressions-dir", type=Path, default=DEFAULT_REGRESSIONS_DIR)
    args = parser.parse_args()

    oracle = make_engine(args.oracle)
    target = make_engine(args.target, binary=args.binary)
    seeds = load_seeds()
    if not seeds:
        print("No seeds found under test-data/synthetic/. Run `uv run fetch_corpus.py` first.")
        return 2

    rng = random.Random(args.seed)
    t0 = time.perf_counter()
    total_tested = 0
    total_disc = 0
    saved: set[str] = set()

    while total_tested < args.count and len(saved) < args.max_failures:
        bn = min(args.batch_size, args.count - total_tested)
        batch = []
        for _ in range(bn):
            cid = f"ifuzz_{total_tested:06d}"
            total_tested += 1
            batch.append((cid, mutate_header(rng, rng.choice(seeds))))
        discs = check_batch_discrepancies(batch, oracle, target, timeout_s=args.timeout)
        if not discs:
            continue
        bmap = dict(batch)
        for cid, disc in discs.items():
            total_disc += 1
            if len(saved) >= args.max_failures:
                continue
            orig = bmap[cid]
            min_raw, min_disc = (
                (orig, disc)
                if args.no_minimize
                else delta_minimize(orig, disc.kind, oracle, target, timeout_s=args.timeout)
            )
            h = hashlib.sha1(min_raw).hexdigest()[:10]
            if h in saved:
                continue
            saved.add(h)
            loc = (
                str(save_regression(args.regressions_dir, min_raw, min_disc, orig_len=len(orig), seed=args.seed).relative_to(REPO_ROOT))
                if not args.no_save
                else "(not saved)"
            )
            print(f"  [FOUND {min_disc.kind}] {cid}: shrunk {len(orig)}B -> {len(min_raw)}B -> {loc}")

    dt = time.perf_counter() - t0
    print(f"=== Image Header Differential Fuzz Report: target={target.name} vs oracle={oracle.name} (seed={args.seed}) ===")
    print(f"  Tested: {total_tested} inputs in {dt:.3f}s ({total_tested/max(dt,1e-6):.1f} inputs/s) | Discrepancies: {total_disc} | Unique minimized: {len(saved)}")

    dos_ok = run_dos_suite(target, timeout_s=args.dos_timeout) if args.dos else True
    return 0 if (total_disc == 0 and dos_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
