#!/usr/bin/env python3
"""Multi-format image header conformance runner & differential oracle harness.

Evaluates `pillow`, `imagesize`, or Lean `image-meta-cli` (`lean` / `lean-batch`) across:
  1. Synthetic multi-format torture corpus (`test-data/synthetic/expected.json`):
     PNG, JPEG (+ EXIF orientations 1-8 LE/BE), GIF87a/89a, WebP (VP8/VP8L/VP8X),
     BMP (v1/v3/top-down/32-bit), ICO (incl. 256=0), AVIF, SVG (CSS units + viewBox),
     and invalid/truncated/zero-dimension rejection!
  2. Real-world corpus (`test-data/real-world/alok-images/` — all 100 images from
     `alok/alok.github.io`: PNG, JPEG, GIF, SVG) differentially checked against `pillow`.

Usage:
  cd tools && uv run suite_runner.py --engine pillow --check-real-world
  cd tools && uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/image-meta-cli --check-real-world
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from oracle import ImageMeta, ImageMetaEngine, InspectResult, PillowSvgEngine, make_engine

REPO_ROOT = Path(__file__).resolve().parent.parent
SYNTH_DIR = REPO_ROOT / "test-data" / "synthetic"
ALOK_IMAGES_DIR = REPO_ROOT / "test-data" / "real-world" / "alok-images"
IMAGE_EXTS = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp", ".ico", ".avif", ".heic", ".svg"}


@dataclass
class Failure:
    case_id: str
    group: str
    kind: str
    input_len: int
    detail: str


def _compare_meta(
    exp: ImageMeta,
    got: ImageMeta,
    *,
    check_format: bool,
    check_metadata: bool,
) -> list[str]:
    diffs: list[str] = []
    if check_format and exp.format != got.format:
        diffs.append(f"format: exp={exp.format} got={got.format}")
    if (exp.width, exp.height) != (got.width, got.height):
        diffs.append(f"dims: exp={exp.width}x{exp.height} got={got.width}x{got.height}")
    if check_metadata:
        if exp.orientation != got.orientation:
            diffs.append(f"orientation: exp={exp.orientation} got={got.orientation}")
        if (exp.display_width, exp.display_height) != (got.display_width, got.display_height):
            diffs.append(
                f"displayDims: exp={exp.display_width}x{exp.display_height} "
                f"got={got.display_width}x{got.display_height}"
            )
        if exp.has_alpha is not None and got.has_alpha is not None and exp.has_alpha != got.has_alpha:
            diffs.append(f"hasAlpha: exp={exp.has_alpha} got={got.has_alpha}")
        if exp.animated is not None and got.animated is not None and exp.animated != got.animated:
            diffs.append(f"animated: exp={exp.animated} got={got.animated}")
    return diffs


def run_synthetic_suite(
    engine: ImageMetaEngine, synth_dir: Path, *, strict_metadata: bool = True
) -> tuple[int, int, float, dict[str, int], list[Failure]]:
    exp_path = synth_dir / "expected.json"
    if not exp_path.is_file():
        raise FileNotFoundError(
            f"Synthetic expected.json not found at {exp_path}. Run `uv run fetch_corpus.py`."
        )
    entries: list[dict[str, Any]] = json.loads(exp_path.read_text(encoding="utf-8"))
    # For Pillow self-check, skip minimal synthetic ISOBMFF AVIF box that lacks coded AV1 payload
    filtered = [
        e for e in entries if not (engine.name == "pillow" and e.get("pillow_supported") is False)
    ]
    items = [(str(e["id"]), (synth_dir / str(e["id"])).read_bytes()) for e in filtered]
    item_lens = {cid: len(raw) for cid, raw in items}

    t0 = time.perf_counter()
    results = engine.inspect_batch(items)
    dt = time.perf_counter() - t0

    passed = 0
    by_group: Counter[str] = Counter()
    failures: list[Failure] = []

    for e in filtered:
        cid = str(e["id"])
        grp = cid.split("/", 1)[0]
        res: InspectResult = results[cid]
        if res.crashed or res.timed_out:
            by_group[grp] += 1
            failures.append(Failure(cid, grp, "crash_or_timeout", item_lens[cid], res.error))
            continue

        if not e["valid"]:
            if not res.ok:
                passed += 1
            else:
                by_group[grp] += 1
                failures.append(
                    Failure(cid, grp, "false_accept", item_lens[cid], f"Accepted invalid ({e.get('reason')}): {res.info}")
                )
            continue

        if not res.ok or res.info is None:
            by_group[grp] += 1
            failures.append(Failure(cid, grp, "false_reject", item_lens[cid], res.error))
            continue

        exp_meta = ImageMeta(
            format=str(e["format"]),
            width=int(e["width"]),
            height=int(e["height"]),
            orientation=e.get("orientation"),
            display_width=int(e["displayWidth"]),
            display_height=int(e["displayHeight"]),
            has_alpha=e.get("hasAlpha"),
            animated=e.get("animated"),
        )
        diffs = _compare_meta(
            exp_meta,
            res.info,
            check_format=(engine.name != "imagesize"),
            check_metadata=(strict_metadata and engine.supports_metadata),
        )
        if not diffs:
            passed += 1
        else:
            by_group[grp] += 1
            failures.append(Failure(cid, grp, "meta_mismatch", item_lens[cid], "; ".join(diffs)))

    failures.sort(key=lambda f: (f.input_len, f.case_id))
    return passed, len(filtered), dt, dict(by_group.most_common()), failures


def run_real_world_suite(
    engine: ImageMetaEngine, oracle: ImageMetaEngine, images_dir: Path
) -> tuple[int, int, float, list[Failure]]:
    if not images_dir.is_dir():
        print(f"[warn] Real-world images not found at {images_dir}")
        return 0, 0, 0.0, []
    paths = sorted(
        p
        for p in images_dir.rglob("*")
        if ".git" not in p.parts and p.is_file() and p.suffix.lower() in IMAGE_EXTS
    )
    items = [(str(p.relative_to(images_dir)), p.read_bytes()) for p in paths]
    item_lens = {cid: len(raw) for cid, raw in items}

    t0 = time.perf_counter()
    ores = oracle.inspect_batch(items)
    tres = engine.inspect_batch(items)
    dt = time.perf_counter() - t0

    passed = 0
    failures: list[Failure] = []
    for cid, _ in items:
        o, t = ores[cid], tres[cid]
        if o.ok != t.ok:
            failures.append(
                Failure(cid, "real-world", "accept_reject", item_lens[cid], f"oracle={o.ok} ({o.error[:80]}) vs target={t.ok} ({t.error[:80]})")
            )
            continue
        if not o.ok:
            passed += 1
            continue
        assert o.info is not None and t.info is not None
        diffs = _compare_meta(
            o.info,
            t.info,
            check_format=(engine.name != "imagesize"),
            check_metadata=(engine.supports_metadata and oracle.supports_metadata),
        )
        if not diffs:
            passed += 1
        else:
            failures.append(Failure(cid, "real-world", "meta_mismatch", item_lens[cid], "; ".join(diffs)))
    failures.sort(key=lambda f: (f.input_len, f.case_id))
    return passed, len(items), dt, failures


def main() -> int:
    parser = argparse.ArgumentParser(description="Run lean-image-meta synthetic & real-world test suites.")
    parser.add_argument(
        "--engine",
        default="pillow",
        choices=["pillow", "imagesize", "lean", "lean-batch", "broken-dummy"],
    )
    parser.add_argument("--bin", dest="binary", help="Path to Lean image-meta-cli binary.")
    parser.add_argument("--check-real-world", action="store_true")
    parser.add_argument("--dims-only", action="store_true", help="Only compare format/width/height (skip alpha/animated).")
    parser.add_argument("--show-failures", type=int, default=15)
    args = parser.parse_args()

    engine = make_engine(args.engine, binary=args.binary)
    sp, st, sdt, by_grp, sfails = run_synthetic_suite(
        engine, SYNTH_DIR, strict_metadata=not args.dims_only
    )
    print(f"=== Synthetic Multi-Format Suite: engine={engine.name} ({sdt:.3f}s) ===")
    print(f"  Passed: {sp}/{st} ({(sp/st*100.0 if st else 0.0):.2f}%)")
    if by_grp:
        print("  Failures by format group:", by_grp)
    for f in sfails[: args.show_failures]:
        print(f"  - [{f.kind}] {f.case_id} ({f.input_len}B): {f.detail}")

    rw_ok = True
    if args.check_real_world:
        rp, rt, rdt, rfails = run_real_world_suite(engine, PillowSvgEngine(), ALOK_IMAGES_DIR)
        print(f"\n=== Real-World alok.github.io Image Corpus ({rt} files, {rdt:.3f}s) ===")
        print(f"  Matched oracle (pillow): {rp}/{rt} ({(rp/rt*100.0 if rt else 0.0):.2f}%)")
        for f in rfails[: args.show_failures]:
            print(f"  - [{f.kind}] {f.case_id} ({f.input_len}B): {f.detail}")
        rw_ok = rp == rt

    return 0 if (sp == st and rw_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
