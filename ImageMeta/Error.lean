/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace ImageMeta

/-- Error categories returned during image header inspection. -/
inductive ErrorKind where
  | unsupported
  | malformed
  | truncated
  | limit
  | io
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ErrorKind

def label : ErrorKind → String
  | .unsupported => "unsupported"
  | .malformed => "malformed"
  | .truncated => "truncated"
  | .limit => "limit"
  | .io => "io"

end ErrorKind

/-- Structured diagnostic for header-only image inspection failures. -/
structure ImageMetaError where
  kind : ErrorKind := .malformed
  format? : Option String := none
  offset? : Option Nat := none
  message : String
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ImageMetaError

def unsupported (message : String) : ImageMetaError :=
  { kind := .unsupported, message }

def malformed (fmt : String) (message : String) (offset? : Option Nat := none) : ImageMetaError :=
  { kind := .malformed, format? := some fmt, offset?, message }

def truncated (fmt : String) (message : String) (offset? : Option Nat := none) : ImageMetaError :=
  { kind := .truncated, format? := some fmt, offset?, message }

def limit (message : String) (offset? : Option Nat := none) : ImageMetaError :=
  { kind := .limit, offset?, message }

def ioError (message : String) : ImageMetaError :=
  { kind := .io, message }

end ImageMetaError

instance : ToString ImageMetaError where
  toString e :=
    let fmtPart := match e.format? with
      | some f => s!"({f})"
      | none => ""
    let offPart := match e.offset? with
      | some off => s!" at byte {off}"
      | none => ""
    s!"error[{e.kind.label}]{fmtPart}{offPart}: {e.message}"

/-- Resource & DoS protection limits enforced across all binary and SVG header parsers. -/
structure ParseLimits where
  /-- Maximum total input size accepted (`ByteArray.size`). -/
  maxInputBytes : Nat := 128 * 1024 * 1024
  /-- Maximum bytes scanned while walking JPEG segments, PNG chunks, GIF blocks, or ISOBMFF boxes. -/
  maxScanBytes : Nat := 4 * 1024 * 1024
  /-- Maximum header prefix bytes scanned when searching for the root `<svg>` element. -/
  maxSvgBytes : Nat := 512 * 1024
  /-- Maximum EXIF TIFF IFD entries scanned (stops crafted IFD loops/bombs). -/
  maxIfdEntries : Nat := 512
  /-- Maximum ISOBMFF box nesting depth for AVIF/HEIF containers. -/
  maxBoxDepth : Nat := 16
  /-- Maximum total ISOBMFF boxes/chunks/segments visited before aborting. -/
  maxChunks : Nat := 10_000
  /-- Maximum accepted image width or height (31-bit signed bound, matching `GwernPort`). -/
  maxDimension : Nat := 2_147_483_647
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ParseLimits

def default : ParseLimits := {}

def strict : ParseLimits := {
  maxInputBytes := 16 * 1024 * 1024
  maxScanBytes := 512 * 1024
  maxSvgBytes := 64 * 1024
  maxIfdEntries := 128
  maxBoxDepth := 8
  maxChunks := 1_024
  maxDimension := 65_535
}

def permissive : ParseLimits := {
  maxInputBytes := 512 * 1024 * 1024
  maxScanBytes := 32 * 1024 * 1024
  maxSvgBytes := 4 * 1024 * 1024
  maxIfdEntries := 4_096
  maxBoxDepth := 32
  maxChunks := 100_000
  maxDimension := 2_147_483_647
}

end ParseLimits

end ImageMeta
