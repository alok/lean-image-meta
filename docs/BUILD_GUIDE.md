# `lean-image-meta` (`@alok/image-meta`) — Complete Developer & Build Guide

This guide documents the architecture, binary header anatomy across all 8 supported formats, total (`0-partial`) Lean 4 design patterns, EXIF/ISOBMFF/SVG edge cases, DoS defenses, and differential-testing methodology behind `lean-image-meta`. It is written so a Lean 4 developer can understand every module in depth — or rebuild an equivalent total image header metadata library from scratch.

---

## 1. Background & Design Philosophy

### 1.1 Header-Only Inspection vs. Full Pixel Decoding

Static-site generators (such as `GwernPort` / `alok.github.io`), asset pipelines, HTML image dimension injectors (`<img width="..." height="...">` to prevent CLS layout shift), and upload validators rarely need to decode millions of compressed pixels just to learn an image's format, dimensions, orientation, alpha channel, or animation status. Full decoders (`libpng`, `libjpeg`, `libwebp`, `libaom`) bring large C/FFI attack surfaces, memory allocation bombs (`DecompressionBomb`), and heavyweight transitive dependencies.

`lean-image-meta` takes the opposite approach:
- **Magic-byte detection only** (never trusts filename extensions like `.jpg` on a WebP or PNG).
- **Header-only zero-decode scanning**: reads only the container's structural headers (typically 24–512 bytes) directly from `ByteArray`, completing in **0.076–1.10 µs** even on multi-megabyte photographs (e.g., **0.337 µs** on a 2.67 MB JPEG).
- **100% total (`0-partial`) in pure Lean 4**: every loop and recursion carries either a structural termination proof (`termination_by`) or an explicit resource fuel bound (`limits.maxChunks`, `limits.maxBoxDepth`, `limits.maxIfdEntries`, `limits.maxScanBytes`, `limits.maxSvgBytes`). Infinite loops on malicious binary inputs (such as EXIF IFD pointer cycles or ISOBMFF `size = 0`/`size = 2` boxes) are **mathematically impossible**.

### 1.2 Lean 4 Reservoir Packaging Anatomy

To be cleanly indexed by [Reservoir](https://reservoir.lean-lang.org) (`@alok/image-meta`), the repository satisfies every inclusion and metadata requirement:
- `lean-toolchain`: pinned to `leanprover/lean4:v4.36.0`.
- `lakefile.toml`: sets `name = "image-meta"`, `version = "0.1.0"`, `license = "Apache-2.0"`, `licenseFiles = ["LICENSE"]`, `readmeFile = "README.md"`, `reservoir = true`, `defaultTargets = ["ImageMeta"]`, `testDriver = "imageMetaTest"`, and `[leanOptions] autoImplicit = false`.
- `lake-manifest.json`: committed at repo root (`"packages": []`, zero external dependencies).
- `LICENSE`: canonical SPDX Apache-2.0 text so GitHub detects `Apache-2.0`.
- `.github/workflows/ci.yml`: builds `ImageMeta`, `image-meta-cli`, `imageMetaTest`, runs `lake test`, verifies `-DwarningAsError=true`, scans for zero `sorry`/`noncomputable`/`partial`/`unsafe`/custom axioms, and smoke-tests `image-meta-cli`.

---

## 2. Module DAG & Layering

```text
ImageMeta/Error.lean        (Layer 0: ErrorKind, ImageMetaError, ParseLimits)
        │
ImageMeta/Types.lean        (Layer 0: ImageFormat, Orientation, ImageInfo, Lean.Json)
       ╱ ╲
      ▼   ▼
  Binary  Svg               (Layer 1A: Binary + Raster   |   Layer 1B: SVG + Facade + CLI)
    │       │
    ▼       │
  Raster    │
     ╲     ╱
      ▼   ▼
  ImageMeta.lean            (Clean top-level facade: detectFormat, inspect, inspectFile)
        │
        ▼
 ImageMeta/CLI.lean + Main.lean + Test.lean
```

Every production module is:
- **Zero-dependency** (`Init`, `Std`, `Lean.Data.Json` only),
- **100% total and computable** (zero `partial`, zero `noncomputable`, zero `unsafe`, zero `@[extern]`),
- **`sorry`-free and custom-axiom-free** (`#print axioms` on all 18 public entry points: standard `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]` only),
- **Warning-free** with `autoImplicit = false` and `lake lean <file> -- -DwarningAsError=true`.

---

## 3. Module-by-Module Deep Dive

### 3.1 `ImageMeta/Error.lean` & `ImageMeta/Types.lean` (Layer 0 Foundation)

#### `ParseLimits`
All resource guards are unified into one structure with `.default`, `.strict`, and `.permissive` presets:

| Field | `default` | `strict` | `permissive` | What it protects against |
|---|---:|---:|---:|---|
| `maxInputBytes` | 128 MiB | 16 MiB | 512 MiB | Unbounded memory allocation on files/stdin |
| `maxScanBytes` | 4 MiB | 512 KiB | 32 MiB | Multi-megabyte chunk/marker/box walks |
| `maxSvgBytes` | 512 KiB | 64 KiB | 4 MiB | 2 MiB+ SVG leading XML comment bombs |
| `maxIfdEntries` | 512 | 128 | 4,096 | Crafted EXIF IFD count=`65,535` bombs |
| `maxBoxDepth` | 16 | 8 | 32 | Deeply nested ISOBMFF container recursion |
| `maxChunks` | 10,000 | 1,024 | 100,000 | 100,000 chained 8-byte AVIF `free` boxes |
| `maxDimension` | `2^31 - 1` | `65,535` | `2^31 - 1` | 31-bit signed dimension overflow / bombs |

#### `Orientation` & Kernel-Verified Invariants
`Orientation` models EXIF 2.32 tag 274 (`1..8`), where orientations `5..8` (`transpose`, `clockwise`, `transverse`, `anticlockwise`) swap the visual display axes relative to stored pixel dimensions:
- `Orientation.fromNat_toNat : fromNat? o.toNat = some o` (verified by `cases o <;> rfl`).
- `ImageInfo.displayWidth` / `ImageInfo.displayHeight` swap `width` and `height` iff `info.swapsAxes` is `true`, with kernel-verified positivity proofs `displayWidth_pos` and `displayHeight_pos`.

---

### 3.2 `ImageMeta/Binary.lean` (Total Proof-Indexed Zero-Alloc Readers)

Rather than slicing `ByteArray` on every read (which allocates temporary buffers), every primitive in `ImageMeta/Binary.lean` indexes directly into `bytes : ByteArray` using `if h : offset + k <= bytes.size` and `bytes[offset + j]'(by omega)`:
- **Scalar readers:** `u8?`, `be16?`, `le16?`, `be32?`, `le32?`, `le24?`, `be64?`, `leI32?` (exact two's-complement conversion `u >= 2^31 → Int.ofNat u - 2^32`), and configurable-endian `u16Endian?` / `u32Endian?` for TIFF EXIF.
- **Zero-alloc matchers:** `eq2`, `eq3`, `eq4`, `eq6`, `eq8`, `eqFourCC`, total recursive `matchesAt` (no `bytes.extract` allocation!), and bounded `containsAsciiRange` (proving `stop - (pos + 1) < stop - pos` via `pos < stop ∧ pos + pat.size <= stop`).
- **Shared guards:** `checkInputSize` (enforces `maxInputBytes` → `.limit`) and `checkDims` (enforces `0 < w, h <= maxDimension`).

---

### 3.3 `ImageMeta/Raster.lean` (All 7 Binary Raster Header Parsers)

#### Format Detection Ordering (`detectRasterFormat?`)
Detection checks magic signatures strictly without file extensions:
1. PNG (`89 50 4E 47 0D 0A 1A 0A`)
2. JPEG (`FF D8`)
3. GIF (`GIF87a` / `GIF89a`)
4. WebP (`RIFF` at 0 + `WEBP` at 8)
5. BMP (`BM`)
6. **AVIF / HEIF (`ftyp` at 4..7 with valid brand) — checked BEFORE ICO!**
7. ICO / CUR (`00 00 01 00` or `00 00 02 00`)

**Why AVIF MUST precede ICO:** A valid 256-byte ISOBMFF `ftyp` box begins with big-endian length `0x00000100` (`00 00 01 00 66 74 79 70`), whose first 4 bytes are identical to an ICO header (`reserved = 0`, `type = 1`)! Checking `isAvifFtyp` before ICO completely eliminates this false-positive collision.

#### 1. PNG (`parsePng`)
- Verifies the 8-byte signature and mandatory leading 13-byte `IHDR` chunk (`bytes.size >= 33`), enforcing PNG §11.2.2 valid `(colorType, bitDepth)` pairs (`0`: 1/2/4/8/16, `2`: 8/16, `3`: 1/2/4/8, `4`: 8/16, `6`: 8/16), `compression == 0`, `filter == 0`, and `interlace <= 1`.
- Walks subsequent pre-`IDAT` chunks (`scanPngChunks`, bounded by `maxChunks` and `maxScanBytes`), validating every chunk length `<= 2^31 - 1` and 4-letter ASCII chunk type (`[A-Za-z]{4}`), stopping immediately at `IDAT` or `IEND`:
  - `tRNS` (non-empty) → promotes `hasAlpha := true` for grayscale/RGB/indexed PNGs.
  - `acTL` (8 bytes) → extracts APNG `numFrames` (`animated := numFrames > 1`, `frameCount? := some numFrames`).
  - `eXIf` → runs `parseTiffOrientation` directly on the raw TIFF payload (no `"Exif\0\0"` prefix in PNG `eXIf`).

#### 2. JPEG + EXIF Orientation (`parseJpeg`, `parseTiffOrientation`)
- Verifies SOI (`FF D8`), then walks markers (`scanJpegMarkers`, bounded by `maxChunks` and `maxScanBytes`):
  - Skips consecutive `0xFF` fill bytes (`skipJpegFillBytes`, structurally terminating on `scanEnd - pos`).
  - Handles standalone markers (`0x01` TEM, `0xD0..0xD7` RSTn, `0xD8` SOI) with no length field, stops at `0xD9` EOI or `0xDA` SOS (rejecting `SOS` before `SOF`).
  - Rejects segment lengths `< 2` or extending past `bytes.size` (catching `0xFFFF` skip bombs immediately).
  - Parses all SOF variants (`0xC0..0xCF` excluding `C4` DHT, `C8` JPG, `CC` DAC), verifying `precision > 0`, `numComp > 0`, `segLen == 8 + 3 * numComp`, positive dimensions, and rejecting conflicting dimensions across multiple SOF frames.
  - Parses `APP1` (`0xE1`) `"Exif\0\0"` via `parseTiffOrientation`:
    - Supports both `"II"` (little-endian) and `"MM"` (big-endian), verifying TIFF magic `42` and `ifd0Rel >= 8`.
    - **Left-justified big-endian SHORT trap:** Per TIFF 6.0 / EXIF 2.32, a `SHORT` (type 3, 2 bytes) with `count = 1` is stored in the **first 2 bytes** of the 4-byte value/offset slot (`entryOff + 8 .. entryOff + 9`), regardless of endianness. Using `u16Endian? bytes (entryOff + 8) le` handles both `II` and `MM` identically!
    - **IFD pointer cycle immunity by construction:** Because EXIF Orientation tag `0x0112` lives strictly in IFD0 (never IFD1 thumbnails), `parseTiffOrientation` **never follows `next_ifd` pointers** and bounds IFD0 iteration to `min numEntries (min limits.maxIfdEntries ((tiffEnd - (ifdOff + 2)) / 12))`. Self-looping IFD bombs (`dos/jpeg-exif-ifd-cycle`) and 65,535-entry bombs (`dos/jpeg-huge-ifd-65535`) finish in ~20 ms without hanging.

#### 3. GIF87a / GIF89a (`parseGif`)
- Validates 6-byte `GIF87a` / `GIF89a` header + 7-byte Logical Screen Descriptor (LE16 `width`, `height`), computes Global Color Table size `3 * 2^((packed & 7) + 1)` when bit 7 is set, and rejects truncated GCTs (`13 + gctSize > bytes.size`).
- Walks extension blocks (`0x21`, detecting Graphic Control Extension `0x21 0xF9` bit 0 transparency flag) and Image Descriptors (`0x2C`, skipping optional LCT + LZW sub-blocks via total `skipGifSubBlocks`) up to `maxChunks`/`maxScanBytes`, setting `animated := frames > 1`.

#### 4. WebP RIFF (`parseWebp`)
- Validates `"RIFF"`, `riffSize >= 12`, `"WEBP"`, and dispatches on the first chunk FourCC:
  - `"VP8 "` (lossy): validates keyframe bit (`bytes[20] & 1 == 0`), 3-byte sync code `9D 01 2A`, and 14-bit LE width/height (`& 0x3FFF`).
  - `"VP8L"` (lossless): validates signature byte `0x2F` and 3-bit version `== 0`, unpacks 14-bit `width - 1`, 14-bit `height - 1`, and bit 28 alpha flag from LE32.
  - `"VP8X"` (extended): enforces exact 10-byte chunk size and zero reserved bits (`(flags & 0xC1) == 0` and bytes `21..23 == 0`), reads alpha (`0x10`) and animation (`0x02`) flags, 24-bit LE canvas `width - 1` and `height - 1`, and scans subsequent RIFF chunks (`scanWebpChunks`) for `EXIF` orientation and `ANMF` frame count.

#### 5. BMP (`parseBmp`)
- Supports both 12-byte `BITMAPCOREHEADER` (OS/2 v1: LE16 `w`/`h`, `planes == 1`, `bpp ∈ {1, 4, 8, 24}`) and 40/52/56/64/108/124-byte `BITMAPINFOHEADER`..V5 headers:
  - Reads signed LE32 `rawW` (must be `> 0`) and signed LE32 `rawH` (negative denotes top-down DIB — converted via `rawH.natAbs`, explicitly rejecting `0` and `INT32_MIN = -2147483648`).
  - Validates `planes == 1`, `bpp ∈ {1, 2, 4, 8, 16, 24, 32}`, and `compression <= 6` (`BI_RGB..BI_ALPHABITFIELDS`).
  - Checks explicit V3/V4/V5 alpha bitmask at file offset 66 (`dibSize >= 56 && dibSize != 64`), falling back to `bpp == 32`.

#### 6. ICO / CUR (`parseIco`)
- Verifies `reserved == 0`, `type ∈ {1, 2}`, `0 < count <= maxChunks`, and full directory bounds (`6 + count * 16 <= bytes.size`).
- Iterates all entries (`scanIcoEntries`, terminating on `count - idx`), decoding `0` width/height bytes as `256`, validating each entry's `[imgOff .. imgOff + imgSize)` bounds, and selecting the entry maximizing `(w * h, w, h, bpp)` to match `Pillow`.

#### 7. AVIF / HEIF ISOBMFF (`parseAvif`)
ISOBMFF binary containers hide four classic parser traps — all caught and hardened during red-team auditing:
1. **Box size infinite-loop & truncation traps (`readIsoBoxHeader`):**
   - `sz32 == 0`: box extends to `endPos` (finishes in 1 step, never loops).
   - `sz32 == 1`: 64-bit extended size at `pos + 8`; MUST reject `sz64 < 16` or `pos + sz64 > endPos`.
   - `2 <= sz32 < 8`: MUST reject immediately (prevents backwards or zero-advance infinite loops like `dos/avif-invalid-size-2`).
2. **Separating true container `endPos` from `scanEnd` (red-team fix `c1ebd37`):**
   - Passing `scanEnd := min bytes.size limits.maxScanBytes` as `endPos` to `readIsoBoxHeader` breaks valid >4 MiB AVIF files (`ftyp` + `meta` + 5 MiB `mdat`/`free`) with false `.truncated` errors!
   - `walkIsoBoxes` and `parseIpcoBoxes` therefore keep `endPos` (true file/parent box end, used strictly for truncation checks) separate from `scanEnd` (byte scan budget, where walking stops cleanly once `pos >= scanEnd` or `boxEnd >= scanEnd`).
3. **Multi-`ipma` primary-item resolution (ISO/IEC 23008-12 §9.3.1, red-team fix `c1ebd37`):**
   - An `iprp` box can contain multiple `ipma` boxes whose property-index associations for `primaryItemId` (`pitm`) MUST be concatenated (`acc.ipmaAssocs.foldl`). Using `find?` alone drops later `ipma` boxes and mistakenly falls back to a thumbnail `ispe`!
4. **Capped `ftyp` compatible-brand scan (red-team fix `c1ebd37`):**
   - `isAvifFtyp` caps `brandEnd := min boxEnd (min bytes.size 65536)` (64 KiB = 16,384 brands) so a 48 MiB non-AVIF blob starting with `00 00 00 00 ftypXXXX...` (`size == 0`) fails in O(1) instead of scanning all 48 MiB.
5. **Property extraction:** Descends `meta` (skipping the 4-byte FullBox `version`/`flags` header!) → `iprp` → `ipco`, collecting `ispe` (dimensions), `irot` (`angle` 1/2/3 → EXIF `anticlockwise`(8)/`halfTurn`(3)/`clockwise`(6)), `pixi` (bits per channel), and `auxC` (checking `"auxiliary:alpha"` / `"auxid:1"` URN bounded by `min boxEnd scanEnd`), plus `"avis"` / `"msf1"` animated brands.

---

### 3.4 `ImageMeta/Svg.lean` (Total W3C CSS Values 4 SVG Header Parser)

`ImageMeta/Svg.lean` scans ONLY up to the closing `>` / `/>` of the root `<svg>` start tag (strictly capped at `limits.maxSvgBytes`, never building a full XML DOM and never expanding XML entities):

1. **Strict XML 1.0 Prolog Scanner (`findSvgTagAfterName`):**
   - Strips optional UTF-8 BOM (`EF BB BF`) and skips ASCII whitespace.
   - Enforces XML 1.0 §2.6 & §2.8 on `XMLDecl` (`validateXmlDeclBody`): only exact lowercase `<?xml` at byte 0 (after BOM) is allowed, with mandatory whitespace before `version`, strict ordered non-duplicated `version="1.[0-9]+"` → optional `encoding` (`EncName`) → optional `standalone="yes"|"no"`. Any other `<?[Xx][Mm][Ll]...?>` is rejected cleanly.
   - Skips XML comments `<!-- ... -->` (rejecting illegal interior `--`, never fooled by decoy `<svg width="999"/>` inside comments!) and `<!DOCTYPE ... [...]>` declarations (including internal subsets, without entity expansion).
   - Accepts both `<svg ...>` and namespace-prefixed `<ns:svg ...>`, validating strict UTF-8 and rejecting illegal XML 1.0 C0 controls across the entire scanned header (`validateXmlHeaderUtf8`).
2. **$O(1)$ Attribute Deduplication (`parseSvgRootAttrs`, red-team fix `aae071e`):**
   - Tracks seen attribute names in `Std.HashSet String` (`import Std.Data.HashSet.Basic`) rather than linear `Array.contains`. On a crafted 45,000-attribute `<svg>` (472 KiB), runtime dropped from **1,649.4 ms → 30.1 ms** (eliminating the $O(N^2)$ CPU DoS vector).
3. **Exact Rational W3C CSS Values 4 Arithmetic (`PosRat` & `PosSci`):**
   - Converts all 7 CSS absolute length units at 96 DPI with exact integer ratios (no floating-point drift): `px`/unitless `1/1`, `pt` `4/3`, `pc` `16/1`, `in` `96/1`, `cm` `4800/127`, `mm` `480/127`, `q` `120/127`, rounding half-up via `(2 * num + den) / (2 * den)`.
   - Rejects negative, zero, percentage (`%`), and relative (`em`, `rem`, `vw`, `vh`) units as non-absolute lengths.
   - Caps parsed mantissas to 40 significant digits (+ sticky digit) to bound arbitrary-precision `Nat` arithmetic to $O(1)$.
   - **`scaleBySciRatio?` (exact exponent cancellation):** When one dimension (`width` or `height`) is explicit and the other is derived from `viewBox`, `scaleBySciRatio?` cancels shared powers of 10 (`relExp := numSci.exp10 - denSci.exp10`) BEFORE forming `10^k`, preserving aspect ratios even for extreme scientific `viewBox` coordinates like `viewBox="0 0 1e-15 2e-15"` (`100 → 200`) or `viewBox="0 0 1e200 2e200"` (`200 → 100`).
   - Supports `SvgOptions.allowViewBoxFallback := false` (`Svg.parseSvgStrict`) for pipelines requiring two explicit CSS absolute dimensions.

---

### 3.5 `ImageMeta.lean` & `ImageMeta/CLI.lean`

- `ImageMeta.inspectFile` checks `path.metadata.byteSize` before calling `IO.FS.readBinFile`, falling back to total bounded chunk reads (`readHandleBounded`) when file size metadata is unavailable (e.g., pipes/special files).
- `ImageMeta/CLI.lean` implements both `inspect [file]` (stdin bounded via total `readStreamBounded`) and `batch-inspect <manifest.tsv>` using exact UTF-8 byte-length framing (`===CASE <id> OK|ERR <utf8_byte_len>\n<payload>\n`) so multi-byte Unicode case IDs and arbitrary error messages never break framing.

---

## 4. Differential Testing, Fuzzing, & Security Verification (`tools/`)

The `tools/` directory provides a `uv`-managed multi-oracle harness (`mypy --strict` clean):

1. **Corpus (`tools/fetch_corpus.py`):**
   - Generates **64 synthetic cases** (`test-data/synthetic/expected.json`): PNG (gray/RGB/RGBA/LA/palette/tRNS/16-bit/APNG), JPEG (SOF0/SOF2/multi-APP + all 16 LE & BE EXIF orientations `1..8`), GIF87a/89a static & animated, WebP (`VP8 `/`VP8L`/`VP8X` animated), BMP (v1 12B, v3 bottom-up, v3 top-down negative height, 32-bit), ICO (single 32px, multi-size `0→256`), AVIF (RGB/RGBA Pillow + minimal ISOBMFF box), SVG (all CSS units, `viewBox`, `% + viewBox`, XML prolog/DOCTYPE/comment decoys), plus 12 invalid/truncated/zero-dimension negatives.
   - Collects **100 real-world images** from `alok/alok.github.io` (81 rasters + 19 SVGs).
2. **Oracles (`tools/oracle.py`, `tools/suite_runner.py`):**
   - Gold-standard oracle: `Pillow 13.0.0` + `pillow-heif 1.9.0` + `lxml` W3C CSS 96-DPI SVG parser (`PillowSvgEngine`).
   - Secondary cross-check: `imagesize 2.0.1`.
   - `suite_runner.py` verifies **64 / 64 (100.00%)** synthetic cases and **100 / 100 (100.00%)** real-world images against `PillowSvgEngine`.
3. **Binary Mutation Fuzzer & DoS Suite (`tools/diff_fuzz.py`):**
   - Biases byte mutations heavily toward the first 128 header bytes (truncations, boundary bytes, 2/4-byte `0`/`0xFFFF`/`0xFFFFFFFF` overwrites, slice deletions, marker/box injections, `II`/`MM` & CSS unit swaps) with a `ddmin` byte shrinker.
   - Runs the **9-case Malformed Header DoS Stress Suite** (`--dos`) verifying **9 / 9 SAFE** with zero hangs, crashes, or false accepts.

### One-Shot Reproduction Checklist

```bash
# 1. Build all targets and verify zero warnings under -DwarningAsError=true
lake build ImageMeta image-meta-cli imageMetaTest
for f in ImageMeta.lean ImageMeta/*.lean Main.lean Test.lean; do
  lake lean "$f" -- -DwarningAsError=true
done

# 2. Run 213 Lean unit & end-to-end integration tests
lake test

# 3. Verify zero forbidden keywords
rg -n '\b(sorry|noncomputable|partial|axiom|unsafe)\b' ImageMeta.lean ImageMeta/ Main.lean Test.lean

# 4. Run full synthetic (64/64), real-world (100/100), differential fuzz, and DoS (9/9) suites
cd tools
uv run fetch_corpus.py
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/image-meta-cli --check-real-world
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/image-meta-cli --count 1000 --dos --no-save
```
