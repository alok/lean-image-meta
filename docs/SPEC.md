# `lean-image-meta` (`@alok/image-meta`) — Architecture & Frozen Interface Specification

> **Status:** Frozen contract for parallel implementation (`parser`, `schema-api`, `oracle`).
> **Target Toolchain:** `leanprover/lean4:v4.36.0`
> **Dependencies:** **Zero** external Lake packages (`Init`, `Std`, `Lean.Data.Json` only).
> **License:** `Apache-2.0` (canonical SPDX text in root `LICENSE`).
> **Rules:** All production Lean definitions MUST be **total** (`partial` forbidden!), computable (`noncomputable` forbidden), `sorry`-free, `unsafe`-free, custom-axiom-free, and DoS-safe on untrusted/malformed binary inputs (bounded byte scan, IFD entry counts, ISOBMFF box depth & count, positive 31-bit dimensions).

---

## 1. Package Configuration & Reservoir Metadata

### 1.1 `lean-toolchain`
```text
leanprover/lean4:v4.36.0
```

### 1.2 `lakefile.toml`
```toml
name = "image-meta"
version = "0.1.0"
description = "Zero-dependency total binary image header and dimension metadata reader (PNG, JPEG/EXIF, GIF, WebP, BMP, ICO, AVIF, SVG) for Lean 4"
keywords = ["image", "metadata", "png", "jpeg", "webp", "svg", "avif", "exif", "binary"]
license = "Apache-2.0"
licenseFiles = ["LICENSE"]
readmeFile = "README.md"
reservoir = true
defaultTargets = ["ImageMeta"]
testDriver = "imageMetaTest"

[leanOptions]
autoImplicit = false

[[lean_lib]]
name = "ImageMeta"

[[lean_exe]]
name = "image-meta-cli"
root = "Main"

[[lean_exe]]
name = "imageMetaTest"
root = "Test"
```

---

## 2. Module DAG & Strict Parallel Ownership

```text
                       ImageMeta/Error.lean     (Layer 0 — frozen foundation)
                               │
                       ImageMeta/Types.lean     (Layer 0 — frozen foundation)
                      ╱                ╲
     ┌───────────────┘                  └────────────────────────┐
     ▼                                                           ▼
ImageMeta/Binary.lean   [parser]                      ImageMeta/Svg.lean   [schema-api]
     │                                                           │
     ▼                                                           │
ImageMeta/Raster.lean   [parser]                                 │
     └──────────────────────────┬────────────────────────────────┘
                                ▼
                          ImageMeta.lean        [schema-api]
                                │
                                ▼
                  ImageMeta/CLI.lean + Main.lean [schema-api]
```

- **Layer 0 (`ImageMeta/Error.lean`, `ImageMeta/Types.lean`)**: frozen foundation committed on `main`.
- **`parser` worker** owns ONLY `ImageMeta/Binary.lean` and `ImageMeta/Raster.lean` (plus optional `ImageMeta/Raster/*.lean` submodules).
- **`schema-api` worker** owns ONLY `ImageMeta/Svg.lean`, `ImageMeta.lean`, `ImageMeta/CLI.lean`, `Main.lean`, `Test.lean`.
- **`oracle` worker** owns ONLY `tools/`, `test-data/`, `.gitignore`.

---

## 3. Layer 0: `ImageMeta/Error.lean` & `ImageMeta/Types.lean` (Frozen)

- `ErrorKind`: `.unsupported | .malformed | .truncated | .limit | .io`
- `ImageMetaError`: `{ kind, format?, offset?, message }` with `ToString`
- `ParseLimits`: `maxInputBytes` (128 MiB), `maxScanBytes` (4 MiB), `maxSvgBytes` (512 KiB), `maxIfdEntries` (512), `maxBoxDepth` (16), `maxChunks` (10,000), `maxDimension` (2,147,483,647); presets `default`, `strict`, `permissive`.
- `ImageFormat`: `.png | .jpeg | .gif | .webp | .bmp | .ico | .avif | .svg` with `name`, `fromName?`, `mimeType`, `Lean.ToJson`/`FromJson`.
- `Orientation`: 1..8 (`normal`, `mirrored`, `halfTurn`, `flipped`, `transpose`, `clockwise`, `transverse`, `anticlockwise`) with `toNat`, `fromNat?`, `swapsAxes` (true for 5..8), and kernel-verified `fromNat_toNat`.
- `ImageInfo`: `{ format, width, height, orientation?, bitsPerChannel?, colorType?, hasAlpha?, animated?, frameCount?, gifVersion?, webpVariant? }` with `displayWidth`, `displayHeight`, kernel-verified `displayWidth_pos`/`displayHeight_pos`, and exact `Lean.ToJson`/`FromJson`.
- `SvgOptions`: `{ allowViewBoxFallback : Bool := true }` (default `true` for general inspection & Pillow/SVG oracle parity; set `false` for strict `GwernPort/Media/Image.lean` explicit-absolute-dimensions-only mode).

---

## 4. Layer 1A: `ImageMeta/Binary.lean` & `ImageMeta/Raster.lean` (`parser`)

Frozen public entry points in `ImageMeta.Raster`:
- `detectRasterFormat? (bytes : ByteArray) : Option ImageFormat`
- `parsePng`, `parseJpeg`, `parseGif`, `parseWebp`, `parseBmp`, `parseIco`, `parseAvif`, `parseRaster`

Format specifications:
1. **PNG:** 8-byte signature `\x89PNG\r\n\x1a\n`, leading `IHDR` (length 13: BE32 width, BE32 height, bit depth, color type `0/2/3/4/6` → `colorType?`, `bitsPerChannel?`, `hasAlpha?`). Bounded chunk scan (within `limits.maxScanBytes` / `limits.maxChunks`) until `IDAT`/`IEND` to detect `tRNS` (`hasAlpha? := some true`) and APNG `acTL` (`animated? := some (numFrames > 1)`, `frameCount? := some numFrames`).
2. **JPEG:** `FF D8` SOI marker; walk length-delimited markers (skipping `FF` fill bytes, handling standalone markers `D0..D7` RSTn, `01` TEM, `D8` SOI, stopping at `DA` SOS / `D9` EOI).
   - `SOF0..SOF3`, `SOF5..SOF7`, `SOF9..SOF11`, `SOF13..SOF15` (`0xC0..0xCF` excluding `C4` DHT, `C8` JPG, `CC` DAC): read precision (`bitsPerChannel?`), BE16 height, BE16 width, component count (`1..4`, validating `length == 8 + 3 * components`; reject conflicting dimensions across SOF frames!).
   - `APP1` (`0xE1`) with `"Exif\x00\x00"` header: parse TIFF header (`II` little-endian or `MM` big-endian, magic `42`, IFD0 offset `>= 8`), scan up to `limits.maxIfdEntries` entries for tag `274` (`0x0112`, type `SHORT=3`, count `1`, orientation `1..8`; reject conflicting orientations across IFD/APP1!).
   - `hasAlpha? := some false`, `animated? := some false`.
3. **GIF:** `GIF87a` or `GIF89a` (6 bytes) + 7-byte Logical Screen Descriptor (LE16 width, LE16 height, packed flags). Bounded block scan (within `limits.maxScanBytes` / `limits.maxChunks`) counting Image Descriptors (`0x2C`) and checking GCE (`0x21 0xF9`) transparency flag → `gifVersion?`, `animated? := some (frames > 1)`, `frameCount?`, `hasAlpha?`.
4. **WebP:** `"RIFF"` + LE32 size + `"WEBP"`. Inspect first chunk FourCC:
   - `"VP8 "` (lossy): skip 3-byte frame tag, verify 3-byte sync code `9D 01 2A`, LE16 width (`& 0x3FFF`) & height (`& 0x3FFF`), `hasAlpha? := some false`, `animated? := some false`.
   - `"VP8L"` (lossless): verify signature byte `0x2F`, LE32 packed bits: `width = (bits & 0x3FFF) + 1`, `height = ((bits >> 14) & 0x3FFF) + 1`, `hasAlpha? := some (((bits >> 28) & 1) == 1)`, `animated? := some false`.
   - `"VP8X"` (extended): flags byte at offset 20 (`alpha = (flags & 0x10) != 0`, `anim = (flags & 0x02) != 0`), 24-bit canvas width-1 at offset 24, 24-bit canvas height-1 at offset 27 (`+ 1` each!).
5. **BMP:** `"BM"` (2 bytes) + 14-byte file header + DIB header size (LE32 at offset 14):
   - `12` (`BITMAPCOREHEADER`): LE16 width, LE16 height, LE16 bitCount.
   - `40`, `52`, `56`, `64`, `108`, `124` (`BITMAPINFOHEADER` / V2 / V3 / V4 / V5): LE I32 width (> 0), LE I32 height (may be negative for top-down DIB — take `|height|`, reject `0` or `INT32_MIN`!), LE16 bitCount (32bpp → `hasAlpha? := some true` or V4/V5 alpha mask != 0).
   - `animated? := some false`.
6. **ICO / CUR:** Reserved `00 00`, Type `01 00` (ICO) or `02 00` (CUR), LE16 image count (`> 0`, bounded by `limits.maxChunks`). Each 16-byte directory entry has `w := byte == 0 ? 256 : byte`, `h := byte == 0 ? 256 : byte`. Select entry with maximum `w * h` (tie-break by bit count). `hasAlpha? := some true`, `animated? := some false`, `frameCount? := some count`.
7. **AVIF / HEIF (ISOBMFF):** Top-level `ftyp` box whose major brand or compatible brands include `"avif"`, `"avis"`, `"mif1"`, `"heic"`, `"heix"`, `"hevc"`. Bounded recursive box parser (`limits.maxBoxDepth`, `limits.maxChunks`, `limits.maxScanBytes`, handling 64-bit `size == 1` extended sizes and `size == 0` to-EOF boxes) descending `meta` (4-byte FullBox version/flags!) → `iprp` → `ipco` → `ispe` (FullBox 4 bytes + BE32 width + BE32 height) and optional `irot` (rotation angle `0/1/2/3` → EXIF orientation `1/8/3/6`) / `auxC` alpha detection / `"avis"` animation flag.

---

## 5. Layer 1B: `ImageMeta/Svg.lean`, `ImageMeta.lean`, `ImageMeta/CLI.lean` (`schema-api`)

### 5.1 `ImageMeta/Svg.lean`
- Header-only scanner (bounded by `limits.maxSvgBytes`, zero XML entity expansion!): strips optional UTF-8 BOM, skips leading whitespace, `<?xml ...?>` / PIs, `<!-- ... -->` comments, and `<!DOCTYPE ...>` (including internal subset `[...]`), locates root `<svg ...>` open tag, extracts attributes (`width`, `height`, `viewBox`).
- `absolutePixels?`: exact W3C CSS Values 4 absolute units (`px`: 1/1, `pt`: 4/3, `pc`: 16/1, `in`: 96/1, `cm`: 4800/127, `mm`: 480/127, `q`: 120/127) with exact rational half-up rounding `(2*n + d) / (2*d)` (matching `GwernPort/Media/Image.lean`!). Rejects negative/zero/percentage/relative (`em`, `rem`, `%`, `vw`, `vh`) lengths.
- `parseViewBox?`: parses 4 space/comma-separated numbers (`minX`, `minY`, `vbW`, `vbH`), rounds positive `vbW`, `vbH` half-up to positive integers.
- Resolution order:
  1. Both `width` and `height` parse as CSS absolute pixels → use `(w, h)`.
  2. If `opts.allowViewBoxFallback = true` and `viewBox` yields `(vw, vh)`:
     - If only `width` is absolute → scale height proportionally `round(w * vh / vw)` (or use `(vw, vh)` if neither is absolute).
     - If only `height` is absolute → scale width proportionally `round(h * vw / vh)`.
     - If neither is absolute (missing or `%`) → use `(vw, vh)`.
  3. Otherwise → `.error (ImageMetaError.malformed "svg" ...)`.

### 5.2 `ImageMeta.lean` Facade
- `detectFormat (bytes : ByteArray) (limits : ParseLimits := {}) : Option ImageFormat`
- `inspect (bytes : ByteArray) (opts : InspectOptions := {}) : Except ImageMetaError ImageInfo`
- `inspectFile (path : System.FilePath) (opts : InspectOptions := {}) : IO (Except ImageMetaError ImageInfo)`
- `inspectRaster (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo`
- `inspectSvg (input : String) (opts : SvgOptions := {}) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo`

### 5.3 `ImageMeta/CLI.lean` & `Main.lean` (Exact Protocol Aligned with `oracle` #89)
- Single-input: `image-meta-cli inspect [file]` (reads raw bytes from `[file]` or stdin; emits compact JSON `ImageInfo` + `\n` on stdout, exit 0; formatted `ImageMetaError` on stderr, exit 1).
- Fast batch: `image-meta-cli batch-inspect <manifest.tsv>` (reads `<id>\t<path>` TSV, emits `===CASE <id> OK|ERR <utf8_byte_len>\n<bytes>\n`, always exits `0` after processing all lines).
- Exact JSON fields emitted for every `OK` case:
  ```json
  {"animated":false,"bitsPerChannel":8,"displayHeight":100,"displayWidth":200,"format":"png","frameCount":null,"hasAlpha":true,"height":100,"mimeType":"image/png","orientation":null,"width":200}
  ```
