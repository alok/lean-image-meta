/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImageMeta.Error
import ImageMeta.Types
import ImageMeta.Binary
import ImageMeta.Raster
import ImageMeta.Svg

namespace ImageMeta

/-- Detect image format strictly from magic bytes / SVG XML prolog (never filename extension). -/
def detectFormat (bytes : ByteArray) (limits : ParseLimits := {}) : Option ImageFormat :=
  match Raster.detectRasterFormat? bytes with
  | some fmt => some fmt
  | none => if Svg.looksLikeSvg bytes limits then some .svg else none

/-- Auto-detect and parse any supported raster image header (`PNG`, `JPEG`, `GIF`, `WebP`, `BMP`, `ICO`, `AVIF`). -/
def inspectRaster (bytes : ByteArray) (limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo :=
  Raster.parseRaster bytes limits

/-- Parse SVG header dimensions from UTF-8 text. -/
def inspectSvg (input : String) (opts : SvgOptions := {}) (limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo :=
  Svg.parseSvg input opts limits

/-- Parse SVG header dimensions from raw UTF-8 bytes. -/
def inspectSvgBytes (bytes : ByteArray) (opts : SvgOptions := {}) (limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo :=
  Svg.parseSvgBytes bytes opts limits

/-- Auto-detect format and inspect image header metadata without decoding pixels. -/
def inspect (bytes : ByteArray) (opts : InspectOptions := {}) :
    Except ImageMetaError ImageInfo :=
  if bytes.size > opts.limits.maxInputBytes then
    .error (ImageMetaError.limit s!"input size {bytes.size} exceeds maxInputBytes ({opts.limits.maxInputBytes})")
  else if bytes.isEmpty then
    .error (ImageMetaError.unsupported "empty input")
  else
    match Raster.detectRasterFormat? bytes with
    | some _ => Raster.parseRaster bytes opts.limits
    | none =>
      if Svg.startsWithAngleBracket bytes opts.limits then
        Svg.parseSvgBytes bytes opts.svg opts.limits
      else
        .error (ImageMetaError.unsupported "unrecognized image format")

/-- Read at most `maxBytes + 1` bytes from a handle in bounded chunks (total, non-recursive). -/
private def readHandleBounded (h : IO.FS.Handle) (maxBytes : Nat) :
    IO (Except ImageMetaError ByteArray) := do
  let chunkSize : Nat := 65536
  let mut acc := ByteArray.empty
  let mut exceeded := false
  for _ in [0 : maxBytes + 1] do
    let chunk ← h.read chunkSize.toUSize
    if chunk.isEmpty then
      break
    acc := acc ++ chunk
    if acc.size > maxBytes then
      exceeded := true
      break
  if exceeded then
    return .error (ImageMetaError.limit s!"input exceeds maxInputBytes ({maxBytes})")
  else
    return .ok acc

/-- Read an image file from disk (enforcing `opts.limits.maxInputBytes`) and inspect its header metadata. -/
def inspectFile (path : System.FilePath) (opts : InspectOptions := {}) :
    IO (Except ImageMetaError ImageInfo) := do
  try
    let sizeCheck ←
      try
        let md ← path.metadata
        pure (some md.byteSize.toNat)
      catch _ =>
        pure none
    match sizeCheck with
    | some sz =>
      if sz > opts.limits.maxInputBytes then
        return .error (ImageMetaError.limit s!"file size {sz} exceeds maxInputBytes ({opts.limits.maxInputBytes})")
      let bytes ← IO.FS.readBinFile path
      return inspect bytes opts
    | none =>
      let h ← IO.FS.Handle.mk path .read
      match ← readHandleBounded h opts.limits.maxInputBytes with
      | .error err => return .error err
      | .ok bytes => return inspect bytes opts
  catch e =>
    return .error (ImageMetaError.ioError s!"failed to read '{path}': {e}")

end ImageMeta
