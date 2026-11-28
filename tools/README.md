# lean-image-meta Differential Testing & Binary Header Fuzz Harness

Reproducible multi-format image header & dimension test suite (PNG, JPEG + EXIF 1–8,
GIF87a/89a, WebP VP8/VP8L/VP8X, BMP v1/v3/top-down/32-bit, ICO incl. 256=0, AVIF, SVG),
real-world `alok/alok.github.io` 100-image corpus, binary header mutation fuzzer, and DoS suite.

## Quickstart

```bash
# 1. Fetch all 100 real images from alok/alok.github.io + generate 60+ synthetic cases
cd tools && uv run fetch_corpus.py

# 2. Self-verify Pillow + CSS SVG oracle across synthetic + real-world corpora
uv run suite_runner.py --engine pillow --check-real-world

# 3. Run against Lean image-meta-cli (single or fast manifest batch mode)
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/image-meta-cli --check-real-world
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/image-meta-cli --count 1000 --dos

# 4. Self-test harness & strict mypy
uv run mypy fetch_corpus.py oracle.py suite_runner.py diff_fuzz.py test_harness.py
uv run pytest -v test_harness.py
```

## Expected Lean `image-meta-cli` Protocol

- Single: `image-meta-cli inspect [file]` (stdin bytes -> stdout JSON, exit 0 on valid, non-zero on error)
- Batch: `image-meta-cli batch-inspect <manifest.tsv>` (`<id>\t<filepath>`) emitting:
  ```text
  ===CASE <id> OK <utf8_byte_len>
  {"format":"jpeg","width":80,"height":50,"orientation":6,"displayWidth":50,"displayHeight":80,"hasAlpha":false,"animated":false}
  ===CASE <id> ERR <utf8_byte_len>
  <error message>
  ```
