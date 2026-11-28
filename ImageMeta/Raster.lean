/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImageMeta.Error
import ImageMeta.Types
import ImageMeta.Binary

namespace ImageMeta.Raster

-- Layer 0 frozen-signature stub: owned exclusively by the `parser` worker.

/-- Detect raster container format from magic bytes alone (no extension sniffing). -/
def detectRasterFormat? (_bytes : ByteArray) : Option ImageFormat :=
  none

/-- Parse PNG header (`IHDR`, optional `acTL` / `tRNS`). -/
def parsePng (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "PNG header parser not yet implemented")

/-- Parse JPEG header (`SOF0..SOF15`, APP1 EXIF Orientation TIFF IFD0). -/
def parseJpeg (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "JPEG header parser not yet implemented")

/-- Parse GIF87a/GIF89a header (Logical Screen Descriptor, optional animation/transparency scan). -/
def parseGif (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "GIF header parser not yet implemented")

/-- Parse WebP RIFF container (`VP8 `, `VP8L`, `VP8X`). -/
def parseWebp (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "WebP header parser not yet implemented")

/-- Parse BMP header (COREHEADER 12B, INFOHEADER 40B, V2/V3/V4/V5, incl. top-down negative height). -/
def parseBmp (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "BMP header parser not yet implemented")

/-- Parse ICO/CUR icon directory (selecting largest entry; `0` byte denotes 256px). -/
def parseIco (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "ICO header parser not yet implemented")

/-- Parse AVIF/HEIF ISOBMFF box header (`ftyp`/`meta`/`iprp`/`ipco`/`ispe`/`irot`). -/
def parseAvif (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "AVIF header parser not yet implemented")

/-- Auto-detect and parse any supported raster image header. -/
def parseRaster (_bytes : ByteArray) (_limits : ParseLimits := {}) : Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "raster header parser not yet implemented")

end ImageMeta.Raster
