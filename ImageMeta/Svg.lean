/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImageMeta.Error
import ImageMeta.Types

namespace ImageMeta.Svg

-- Layer 0 frozen-signature stub: owned exclusively by the `schema-api` worker.

/-- Exact W3C CSS Values 4 absolute-length conversion (`px`, `pt`, `pc`, `in`, `cm`, `mm`, `q`)
    rounded half-up to nearest positive CSS pixel. -/
def absolutePixels? (_raw : String) (_maxDim : Nat := 2_147_483_647) : Option Nat :=
  none

/-- Parse SVG `viewBox` (`minX minY width height`) into positive integer `(width, height)`. -/
def parseViewBox? (_raw : String) (_maxDim : Nat := 2_147_483_647) : Option (Nat × Nat) :=
  none

/-- Sniff whether UTF-8 bytes look like an SVG document (`<?xml`, `<!DOCTYPE svg`, comments, `<svg`). -/
def looksLikeSvg (_bytes : ByteArray) (_limits : ParseLimits := {}) : Bool :=
  false

/-- Parse SVG root `<svg>` dimensions from UTF-8 text. -/
def parseSvg (_input : String) (_opts : SvgOptions := {}) (_limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "SVG header parser not yet implemented")

/-- Parse SVG root `<svg>` dimensions from raw UTF-8 bytes (stripping optional UTF-8 BOM). -/
def parseSvgBytes (_bytes : ByteArray) (_opts : SvgOptions := {}) (_limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo :=
  .error (ImageMetaError.unsupported "SVG header parser not yet implemented")

end ImageMeta.Svg
