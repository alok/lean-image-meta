/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import ImageMeta.Error

namespace ImageMeta

/-- Supported image container/vector formats detected strictly by magic bytes (never extension). -/
inductive ImageFormat where
  | png
  | jpeg
  | gif
  | webp
  | bmp
  | ico
  | avif
  | svg
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ImageFormat

def name : ImageFormat → String
  | .png => "png"
  | .jpeg => "jpeg"
  | .gif => "gif"
  | .webp => "webp"
  | .bmp => "bmp"
  | .ico => "ico"
  | .avif => "avif"
  | .svg => "svg"

def fromName? : String → Option ImageFormat
  | "png" => some .png
  | "jpeg" => some .jpeg
  | "gif" => some .gif
  | "webp" => some .webp
  | "bmp" => some .bmp
  | "ico" => some .ico
  | "avif" => some .avif
  | "svg" => some .svg
  | _ => none

def mimeType : ImageFormat → String
  | .png => "image/png"
  | .jpeg => "image/jpeg"
  | .gif => "image/gif"
  | .webp => "image/webp"
  | .bmp => "image/bmp"
  | .ico => "image/x-icon"
  | .avif => "image/avif"
  | .svg => "image/svg+xml"

end ImageFormat

instance : ToString ImageFormat := ⟨ImageFormat.name⟩

instance : Lean.ToJson ImageFormat where
  toJson f := .str f.name

instance : Lean.FromJson ImageFormat where
  fromJson? j := do
    let s ← j.getStr?
    match ImageFormat.fromName? s with
    | some f => return f
    | none => throw s!"unknown image format: '{s}'"

/-- GIF header specification version (`GIF87a` vs `GIF89a`). -/
inductive GifVersion where
  | v87a
  | v89a
  deriving Repr, BEq, DecidableEq, Inhabited

/-- WebP RIFF bitstream chunk type (`VP8 `, `VP8L`, `VP8X`). -/
inductive WebpVariant where
  | vp8
  | vp8l
  | vp8x
  deriving Repr, BEq, DecidableEq, Inhabited

/-- High-level pixel color model inferred from the container header. -/
inductive ColorType where
  | grayscale
  | grayscaleAlpha
  | rgb
  | rgba
  | indexed
  | ycbcr
  | cmyk
  deriving Repr, BEq, DecidableEq, Inhabited

/-- EXIF / TIFF Orientation values 1..8 (Exif 2.32 tag 274).
    Orientations 5..8 swap visual width and height relative to encoded pixel dimensions. -/
inductive Orientation where
  | normal         -- 1: 0°
  | mirrored       -- 2: horizontal flip
  | halfTurn       -- 3: 180°
  | flipped        -- 4: vertical flip
  | transpose      -- 5: mirror + 270° CW (swaps axes)
  | clockwise      -- 6: 90° CW (swaps axes)
  | transverse     -- 7: mirror + 90° CW (swaps axes)
  | anticlockwise  -- 8: 270° CW (swaps axes)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Orientation

def toNat : Orientation → Nat
  | .normal => 1
  | .mirrored => 2
  | .halfTurn => 3
  | .flipped => 4
  | .transpose => 5
  | .clockwise => 6
  | .transverse => 7
  | .anticlockwise => 8

def fromNat? : Nat → Option Orientation
  | 1 => some .normal
  | 2 => some .mirrored
  | 3 => some .halfTurn
  | 4 => some .flipped
  | 5 => some .transpose
  | 6 => some .clockwise
  | 7 => some .transverse
  | 8 => some .anticlockwise
  | _ => none

def swapsAxes : Orientation → Bool
  | .transpose | .clockwise | .transverse | .anticlockwise => true
  | _ => false

theorem fromNat_toNat (o : Orientation) : fromNat? o.toNat = some o := by
  cases o <;> rfl

end Orientation

instance : Lean.ToJson Orientation where
  toJson o := .num (Lean.JsonNumber.fromInt o.toNat)

instance : Lean.FromJson Orientation where
  fromJson? j := do
    let n ← j.getNat?
    match Orientation.fromNat? n with
    | some o => return o
    | none => throw s!"invalid EXIF orientation: {n} (expected 1..8)"

/-- Header-only metadata extracted from an image without decoding pixels. -/
structure ImageInfo where
  format : ImageFormat
  /-- Encoded (stored) pixel width (`> 0`). -/
  width : Nat
  /-- Encoded (stored) pixel height (`> 0`). -/
  height : Nat
  /-- EXIF / container orientation (`1..8`), if present in the header. -/
  orientation? : Option Orientation := none
  /-- Bits per color channel (e.g. 8, 16), if specified by the header. -/
  bitsPerChannel? : Option Nat := none
  /-- Color model, if specified by the header. -/
  colorType? : Option ColorType := none
  /-- Whether the container signals an alpha/transparency channel. -/
  hasAlpha? : Option Bool := none
  /-- Whether the container signals animation (APNG `acTL`, animated GIF, animated WebP `VP8X`). -/
  animated? : Option Bool := none
  /-- Frame count when explicitly known from the header (e.g. APNG `acTL`, GIF scan, ICO entries). -/
  frameCount? : Option Nat := none
  gifVersion? : Option GifVersion := none
  webpVariant? : Option WebpVariant := none
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ImageInfo

def mimeType (info : ImageInfo) : String :=
  info.format.mimeType

def swapsAxes (info : ImageInfo) : Bool :=
  match info.orientation? with
  | some o => o.swapsAxes
  | none => false

/-- Visual display width after applying EXIF orientation (swapped for orientations 5..8). -/
def displayWidth (info : ImageInfo) : Nat :=
  if info.swapsAxes then info.height else info.width

/-- Visual display height after applying EXIF orientation (swapped for orientations 5..8). -/
def displayHeight (info : ImageInfo) : Nat :=
  if info.swapsAxes then info.width else info.height

theorem displayWidth_pos (info : ImageInfo) (hw : 0 < info.width) (hh : 0 < info.height) :
    0 < info.displayWidth := by
  unfold displayWidth
  split <;> assumption

theorem displayHeight_pos (info : ImageInfo) (hw : 0 < info.width) (hh : 0 < info.height) :
    0 < info.displayHeight := by
  unfold displayHeight
  split <;> assumption

end ImageInfo

private def optNatJson : Option Nat → Lean.Json
  | some n => .num (Lean.JsonNumber.fromInt n)
  | none => .null

private def optBoolJson : Option Bool → Lean.Json
  | some b => .bool b
  | none => .null

/-- Canonical JSON encoding aligned 100% with `tools/oracle.py` and `image-meta-cli`. -/
instance : Lean.ToJson ImageInfo where
  toJson info :=
    Lean.Json.mkObj [
      ("format", Lean.toJson info.format),
      ("width", .num (Lean.JsonNumber.fromInt info.width)),
      ("height", .num (Lean.JsonNumber.fromInt info.height)),
      ("orientation", match info.orientation? with | some o => Lean.toJson o | none => .null),
      ("displayWidth", .num (Lean.JsonNumber.fromInt info.displayWidth)),
      ("displayHeight", .num (Lean.JsonNumber.fromInt info.displayHeight)),
      ("hasAlpha", optBoolJson info.hasAlpha?),
      ("animated", optBoolJson info.animated?),
      ("bitsPerChannel", optNatJson info.bitsPerChannel?),
      ("frameCount", optNatJson info.frameCount?),
      ("mimeType", .str info.mimeType)
    ]

private def getOptField {α : Type} [Lean.FromJson α] (j : Lean.Json) (key : String) :
    Except String (Option α) :=
  match j.getObjVal? key with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => (Lean.fromJson? v).map some

instance : Lean.FromJson ImageInfo where
  fromJson? j := do
    let format ← j.getObjValAs? ImageFormat "format"
    let width ← j.getObjValAs? Nat "width"
    let height ← j.getObjValAs? Nat "height"
    let orientation? ← getOptField j "orientation"
    let hasAlpha? ← getOptField j "hasAlpha"
    let animated? ← getOptField j "animated"
    let bitsPerChannel? ← getOptField j "bitsPerChannel"
    let frameCount? ← getOptField j "frameCount"
    return {
      format, width, height, orientation?, hasAlpha?, animated?, bitsPerChannel?, frameCount?
    }

/-- Options controlling SVG dimension extraction. -/
structure SvgOptions where
  /-- When `true` (default), fall back to `viewBox` width/height if `width`/`height` attributes
      are missing or percentage/relative. Set `false` for strict `GwernPort` behavior requiring
      two explicit CSS absolute dimensions. -/
  allowViewBoxFallback : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Top-level options for `ImageMeta.inspect`. -/
structure InspectOptions where
  limits : ParseLimits := {}
  svg : SvgOptions := {}
  deriving Repr, BEq, DecidableEq, Inhabited

end ImageMeta
