# `lean-image-meta` (`@alok/image-meta`)

A **zero-dependency, 100% total binary image header and dimension metadata reader** for Lean 4 (`v4.36.0`) covering **PNG, JPEG + EXIF Orientation, GIF, WebP, BMP, ICO/CUR, AVIF/HEIF, and SVG** — extracting dimensions, visual display dimensions, alpha, animation, frame count, and color metadata without decoding pixels.

- **100% parity on synthetic & real-world corpora:** passes **64 / 64 (100.00%)** multi-format synthetic & malformed torture tests and matches `Pillow 13.0.0` + `pillow-heif 1.9.0` + `lxml` on **100 / 100 (100.00%)** real blog images (`81` PNG/JPEG/GIF + `19` SVG).
- **100% total & zero external dependencies:** built strictly on Lean 4 `Init`, `Std`, and `Lean.Data.Json` — **zero external Lake packages, zero `sorry`, zero `noncomputable`, zero `partial`, zero `unsafe`, zero custom axioms**, with kernel-verified invariants (`Orientation.fromNat_toNat`, `ImageInfo.displayWidth_pos`, `ImageInfo.displayHeight_pos`).
- **Sub-microsecond header inspection:** reads headers directly from `ByteArray` in **0.076–1.10 µs/image** (`907k–13.1M images/sec` native `leanc -O2`), parsing a 2.67 MB real JPEG in **0.337 µs** without touching scan data.
- **DoS-hardened across all 8 formats (`9 / 9 SAFE`):** enforces bounded scans (`ParseLimits`), immune to EXIF TIFF IFD pointer cycles & 65,535-entry bombs, 100,000-box / `size=0` / `size=2` ISOBMFF AVIF traps, 48 MiB non-AVIF `ftyp` scans, 2 MiB SVG comment bombs, and 45,000-attribute SVG quadratic attacks ($O(1)$ `Std.HashSet` deduplication).
- **Exact EXIF & W3C CSS SVG handling:** handles both little-endian (`II`) and big-endian (`MM`) EXIF Orientation tags `1..8` (auto-computing axis-swapped `displayWidth`/`displayHeight`), AVIF `irot` + multi-`ipma` primary-item resolution, and exact rational W3C CSS Values 4 SVG units (`px`, `pt`, `pc`, `in`, `cm`, `mm`, `q`, `viewBox` proportional scaling).

---

## Installation

Add `image-meta` to your Lake configuration (Lean `v4.36.0`):

### `lakefile.toml`

```toml
[[require]]
name = "image-meta"
scope = "alok"
rev = "v0.1.0"
```

### `lakefile.lean`

```lean
require "alok" / "image-meta" @ git "v0.1.0"
```

Then import `ImageMeta`:

```lean
import ImageMeta
```

---

## Quickstart

### 1. Auto-Detect & Inspect Raw Image Bytes (`ImageMeta.inspect`, `detectFormat`)

```lean
import ImageMeta

def exampleInspectBytes : IO Unit := do
  -- Minimal valid 32x24 RGBA PNG header (signature + 13-byte IHDR + CRC)
  let pngBytes : ByteArray := ByteArray.mk #[
    0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A,
    0x00, 0x00, 0x00, 0x0D, 0x49, 0x48, 0x44, 0x52,
    0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x18,
    0x08, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  ]
  IO.println s!"detected = {repr (ImageMeta.detectFormat pngBytes)}"
  match ImageMeta.inspect pngBytes with
  | .ok info =>
    IO.println s!"{info.format} ({info.mimeType}): {info.width}x{info.height}, alpha={info.hasAlpha?}, bpc={info.bitsPerChannel?}"
  | .error err =>
    IO.eprintln (toString err)
```

### 2. Inspect Files from Disk with Strict DoS Limits (`ImageMeta.inspectFile`, `ParseLimits.strict`)

```lean
import ImageMeta

def exampleInspectFile (path : System.FilePath) : IO Unit := do
  let opts : ImageMeta.InspectOptions := { limits := ImageMeta.ParseLimits.strict }
  match ← ImageMeta.inspectFile path opts with
  | .ok info =>
    -- `displayWidth` / `displayHeight` automatically swap axes for EXIF orientations 5..8
    IO.println s!"{info.format}: stored={info.width}x{info.height}, display={info.displayWidth}x{info.displayHeight}, ori={repr info.orientation?}"
  | .error err =>
    IO.eprintln (toString err)
```

### 3. W3C CSS Values 4 SVG Inspection (`ImageMeta.inspectSvg`, `Svg.parseSvgStrict`)

```lean
import ImageMeta

def exampleSvg : IO Unit := do
  -- Supports XML prolog, comments (ignoring decoy `<svg>` inside comments), DOCTYPE, CSS units, & `viewBox`
  let svg :=
    "<?xml version=\"1.0\" encoding=\"UTF-8\"?>" ++
    "<!-- decoy <svg width=\"9999\" height=\"9999\"/> -->" ++
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"2in\" viewBox=\"0 0 16 9\"/>"
  match ImageMeta.inspectSvg svg with
  | .ok info =>
    -- 2in = 192px at 96 DPI; height scaled proportionally via 16:9 viewBox -> 108px
    IO.println s!"svg (viewBox fallback): {info.width}x{info.height}"
  | .error err =>
    IO.eprintln (toString err)

  -- Strict mode (`allowViewBoxFallback := false`): requires two explicit CSS absolute lengths
  let explicitSvg := "<svg width=\"72pt\" height=\"2.54cm\"/>"
  match ImageMeta.Svg.parseSvgStrict explicitSvg with
  | .ok info =>
    IO.println s!"svg (strict): {info.width}x{info.height}" -- 96x96
  | .error err =>
    IO.eprintln (toString err)
```

### 4. Format-Specific Inspection: JPEG EXIF Orientation, WebP, & AVIF

```lean
import ImageMeta

def exampleJpegExif : IO Unit := do
  -- Minimal JPEG with big-endian (`MM`) EXIF Orientation = 6 (90° CW -> swaps display axes!) + SOF0 80x50
  let jpeg : ByteArray := ByteArray.mk #[
    0xFF, 0xD8,
    0xFF, 0xE1, 0x00, 0x22,
    0x45, 0x78, 0x69, 0x66, 0x00, 0x00,             -- "Exif\0\0"
    0x4D, 0x4D, 0x00, 0x2A, 0x00, 0x00, 0x00, 0x08, -- "MM", 42, IFD0 @ 8
    0x00, 0x01,                                     -- 1 entry
    0x01, 0x12, 0x00, 0x03, 0x00, 0x00, 0x00, 0x01, -- Tag 274 (Orientation), SHORT, count=1
    0x00, 0x06, 0x00, 0x00,                         -- value = 6 (clockwise), left-justified
    0x00, 0x00, 0x00, 0x00,                         -- next IFD = 0
    0xFF, 0xC0, 0x00, 0x0B, 0x08,                   -- SOF0, len=11, 8-bit
    0x00, 0x32, 0x00, 0x50,                         -- height=50, width=80
    0x01, 0x01, 0x11, 0x00,
    0xFF, 0xD9
  ]
  match ImageMeta.Raster.parseJpeg jpeg with
  | .ok info =>
    IO.println s!"stored={info.width}x{info.height}, display={info.displayWidth}x{info.displayHeight}, ori={repr info.orientation?}"
  | .error err =>
    IO.eprintln (toString err)
```

### 5. Canonical `Lean.Json` Interop & Kernel-Verified Properties

```lean
import ImageMeta

def exampleJsonAndProof : IO Unit := do
  let info : ImageMeta.ImageInfo := {
    format := .avif
    width := 1920
    height := 1080
    orientation? := some .clockwise
    bitsPerChannel? := some 10
    hasAlpha? := some true
    animated? := some false
  }
  -- Exact JSON schema emitted by `image-meta-cli`
  let jsonStr := (Lean.toJson info).compress
  IO.println jsonStr
  -- Round-trip back via `FromJson`
  match Lean.Json.parse jsonStr >>= Lean.fromJson? (α := ImageMeta.ImageInfo) with
  | .ok decoded => IO.println s!"decoded display = {decoded.displayWidth}x{decoded.displayHeight}"
  | .error msg => IO.eprintln msg

-- Kernel-verified orientation round-trip & display-dimension positivity theorems:
example (o : ImageMeta.Orientation) : ImageMeta.Orientation.fromNat? o.toNat = some o :=
  ImageMeta.Orientation.fromNat_toNat o

example (info : ImageMeta.ImageInfo) (hw : 0 < info.width) (hh : 0 < info.height) :
    0 < info.displayWidth ∧ 0 < info.displayHeight :=
  ⟨info.displayWidth_pos hw hh, info.displayHeight_pos hw hh⟩
```

---

## Architecture

`lean-image-meta` separates Layer 0 domain types, total zero-allocation binary readers, the 7-format raster header engine, and the bounded W3C CSS SVG header scanner into a strict acyclic DAG with zero `partial` definitions:

```mermaid
flowchart LR
    Input["Raw ByteArray / File"] -->|"Magic bytes (no ext sniffing)"| Facade["ImageMeta\n(detectFormat, inspect,\ninspectFile, inspectRaster, inspectSvg)"]
    Facade -->|"PNG, JPEG, GIF, WebP,\nBMP, ICO, AVIF"| Raster["ImageMeta.Raster\n(7 total binary header parsers\n+ EXIF TIFF IFD0 + ISOBMFF)"]
    Facade -->|"XML prolog / <svg>"| Svg["ImageMeta.Svg\n(W3C CSS Values 4 PosRat/PosSci,\nstrict XMLDecl, O(1) HashSet)"]
    Binary["ImageMeta.Binary\n(Total bounds-checked BE/LE\nreaders & limit validators)"] --> Raster
    Types["ImageMeta.Types & Error\n(ImageInfo, Orientation 1..8,\nParseLimits, Lean.Json)"] --> Binary
    Types --> Raster
    Types --> Svg
    Types --> Facade
    Facade --> CLI["ImageMeta.CLI\n(image-meta-cli inspect &\nbatch-inspect TSV framing)"]
```

### Module Inventory (3,429 LOC total)

| Module | LOC | Responsibility |
|---|---:|---|
| `ImageMeta/Error.lean` | 109 | `ErrorKind`, `ImageMetaError`, `ParseLimits` (`default` / `strict` / `permissive`) |
| `ImageMeta/Types.lean` | 261 | `ImageFormat`, `Orientation` (`fromNat_toNat`), `ImageInfo` (`displayWidth_pos`/`displayHeight_pos`), `Lean.Json` codecs |
| `ImageMeta/Binary.lean` | 185 | Total proof-indexed zero-alloc BE/LE readers (`u8?`..`be64?`, `leI32?`), `eqFourCC`, `containsAsciiRange`, limit guards |
| `ImageMeta/Raster.lean` | 987 | Total header parsers for PNG, JPEG+EXIF, GIF, WebP, BMP, ICO/CUR, AVIF/HEIF (`ftyp`/`meta`/`iprp`/`ipco`/`ipma`) |
| `ImageMeta/Svg.lean` | 1,038 | Total bounded-loop XML prolog + `<svg>` scanner, strict `XMLDecl`, O(1) `HashSet` attr dedup, exact `PosRat`/`PosSci` CSS math |
| `ImageMeta.lean` | 93 | Top-level public facade (`detectFormat`, `inspect`, `inspectFile`, `inspectRaster`, `inspectSvg`, `inspectSvgBytes`) |
| `ImageMeta/CLI.lean` + `Main.lean` | 134 | `image-meta-cli` (`inspect [file]`, `batch-inspect <manifest.tsv>` framed protocol) |
| `Test.lean` | 622 | 213 unit & end-to-end tests across all 8 formats, EXIF, AVIF multi-`ipma`, SVG units/prolog, and DoS bombs |

For an in-depth walkthrough of every format's binary layout, total-recursion patterns, EXIF/ISOBMFF/SVG edge cases, and differential testing methodology, see [docs/BUILD_GUIDE.md](docs/BUILD_GUIDE.md).

---

## Measured Verification, Security, & Latency

Every figure below was directly measured on Lean `v4.36.0` against `.lake/build/bin/image-meta-cli` and independently verified against `Pillow 13.0.0`, `pillow-heif 1.9.0`, and `lxml`:

| Suite / Benchmark | Result | Details |
|---|---:|---|
| **Synthetic Multi-Format Suite** (`n = 64`) | **64 / 64 (100.00%)** | All 8 formats + EXIF II/MM 1..8 + APNG + VP8/L/X + BMP top-down + ICO 256 + AVIF + SVG CSS units + 12 invalids (`0.027s`) |
| **Real-World `alok.github.io` Corpus** (`n = 100`) | **100 / 100 (100.00%)** | 81 real PNG/JPEG/GIF + 19 real SVGs — exact parity vs `Pillow 13.0.0` + `lxml` (`0.310s`) |
| **DoS & Security Stress Suite** (`diff_fuzz.py --dos`) | **9 / 9 SAFE** | EXIF IFD cycle (`20.8 ms`), 65,535-entry IFD (`21.7 ms`), `0xFFFF` skip (`21.9 ms`), 100k AVIF boxes (`24.9 ms`), AVIF `size=0`/`2` (`21.5–21.8 ms`), 10 MiB blob (`65.0 ms`), 2 MiB SVG comment (`31.2 ms`), truncated PNG (`21.1 ms`) |
| **Adversarial Red-Team Probes** | **All Passed** | 45,000-attr SVG (`30.1 ms`, $O(1)$ `HashSet`), >4 MiB AVIF under `ParseLimits.strict`, multi-`ipma` AVIF (`1920x1080` + `irot=6`), 48 MiB non-AVIF `size=0` `ftyp` (`23.7 ms`), strict XML 1.0 `XMLDecl` |
| **Differential Fuzzing** (1,000 multi-format + 3,000 raster) | **0 crashes, 0 timeouts** | `2,968.7 inputs/s` vs `Pillow` + `lxml` (zero crashes/hangs across all 4,000 mutated binary/SVG inputs) |
| **Header Inspection Latency** (native `leanc -O2`, 10k iters) | **0.076–1.10 µs/call** | WebP VP8X `0.076 µs` (`13.1M/s`), APNG `0.100 µs` (`10.0M/s`), 2.67 MB real JPEG `0.337 µs` (`2.97M/s`), RGBA AVIF `1.10 µs` (`907k/s`) |
| **Unit & Integration Tests** (`lake test`) | **213 / 213 passed** | 0 errors, 0 warnings across all 9 `.lean` files (`-DwarningAsError=true`) |
| **Static & Kernel Audit** | **Clean** | 0 external deps, 0 `sorry`, 0 `noncomputable`, 0 `partial`, 0 `unsafe`, 0 custom axioms |

---

## Building, Testing, & CLI

### Build & Run Lean Tests

```bash
lake build ImageMeta image-meta-cli imageMetaTest
lake test
```

### `image-meta-cli` Subcommands

`image-meta-cli` reads raw bytes from `[file]` or stdin (magic-byte auto-detected):

```bash
# Inspect a single image file (emits compact ImageInfo JSON on stdout)
.lake/build/bin/image-meta-cli inspect path/to/photo.jpg

# Inspect raw image bytes from stdin
cat path/to/diagram.svg | .lake/build/bin/image-meta-cli inspect

# High-throughput framed batch inspection (<id>\t<path> TSV -> ===CASE <id> OK|ERR <bytes>)
.lake/build/bin/image-meta-cli batch-inspect manifest.tsv
```

Example JSON output:

```json
{"width":80,"orientation":6,"mimeType":"image/jpeg","height":50,"hasAlpha":false,"frameCount":null,"format":"jpeg","displayWidth":50,"displayHeight":80,"bitsPerChannel":8,"animated":false}
```

### Reproducible Differential Testing & Fuzzing (`tools/`)

The `tools/` directory provides a `uv`-managed multi-format corpus generator, differential conformance runner, DoS suite, and binary mutation fuzzer comparing `image-meta-cli` against `Pillow 13.0.0`, `pillow-heif 1.9.0`, and `lxml`:

```bash
cd tools
uv run fetch_corpus.py
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/image-meta-cli --check-real-world
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/image-meta-cli --count 1000 --dos --no-save
```

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
