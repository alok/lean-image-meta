/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImageMeta.Error

namespace ImageMeta.Binary

/-! ### Total, Bounds-Checked, Zero-Allocation Binary Primitives -/

/-- Read an unsigned byte at `offset` (returns `none` if out of bounds). -/
@[inline] def u8? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if h : offset < bytes.size then
    some bytes[offset].toNat
  else none

/-- Read a big-endian 16-bit unsigned integer at `offset`. -/
@[inline] def be16? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if h : offset + 2 <= bytes.size then
    let b0 := bytes[offset]'(by omega)
    let b1 := bytes[offset + 1]'(by omega)
    some (b0.toNat * 256 + b1.toNat)
  else none

/-- Read a little-endian 16-bit unsigned integer at `offset`. -/
@[inline] def le16? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if h : offset + 2 <= bytes.size then
    let b0 := bytes[offset]'(by omega)
    let b1 := bytes[offset + 1]'(by omega)
    some (b0.toNat + b1.toNat * 256)
  else none

/-- Read a big-endian 32-bit unsigned integer at `offset`. -/
@[inline] def be32? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if h : offset + 4 <= bytes.size then
    let b0 := bytes[offset]'(by omega)
    let b1 := bytes[offset + 1]'(by omega)
    let b2 := bytes[offset + 2]'(by omega)
    let b3 := bytes[offset + 3]'(by omega)
    some (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)
  else none

/-- Read a little-endian 32-bit unsigned integer at `offset`. -/
@[inline] def le32? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if h : offset + 4 <= bytes.size then
    let b0 := bytes[offset]'(by omega)
    let b1 := bytes[offset + 1]'(by omega)
    let b2 := bytes[offset + 2]'(by omega)
    let b3 := bytes[offset + 3]'(by omega)
    some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
  else none

/-- Read a little-endian 24-bit unsigned integer at `offset`. -/
@[inline] def le24? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if h : offset + 3 <= bytes.size then
    let b0 := bytes[offset]'(by omega)
    let b1 := bytes[offset + 1]'(by omega)
    let b2 := bytes[offset + 2]'(by omega)
    some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536)
  else none

/-- Read a big-endian 64-bit unsigned integer at `offset`. -/
@[inline] def be64? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if offset + 8 <= bytes.size then
    match be32? bytes offset, be32? bytes (offset + 4) with
    | some hi, some lo => some (hi * 4294967296 + lo)
    | _, _ => none
  else none

/-- Read a little-endian signed 32-bit integer at `offset`. -/
@[inline] def leI32? (bytes : ByteArray) (offset : Nat) : Option Int :=
  (le32? bytes offset).map fun u =>
    if u >= 2147483648 then (Int.ofNat u) - 4294967296 else Int.ofNat u

/-- Read a 16-bit unsigned integer with configurable endianness (`true` = little-endian, `false` = big-endian). -/
@[inline] def u16Endian? (bytes : ByteArray) (offset : Nat) (littleEndian : Bool) : Option Nat :=
  if littleEndian then le16? bytes offset else be16? bytes offset

/-- Read a 32-bit unsigned integer with configurable endianness (`true` = little-endian, `false` = big-endian). -/
@[inline] def u32Endian? (bytes : ByteArray) (offset : Nat) (littleEndian : Bool) : Option Nat :=
  if littleEndian then le32? bytes offset else be32? bytes offset

private def matchesAtLoop (bytes : ByteArray) (offset : Nat) (sig : ByteArray) (i : Nat) : Bool :=
  if hi : i < sig.size then
    if hb : offset + i < bytes.size then
      if bytes[offset + i] == sig[i] then
        matchesAtLoop bytes offset sig (i + 1)
      else false
    else false
  else true
termination_by sig.size - i

/-- Check whether `bytes` matches `sig` starting at `offset` (zero-allocation, total). -/
def matchesAt (bytes : ByteArray) (offset : Nat) (sig : ByteArray) : Bool :=
  offset + sig.size <= bytes.size && matchesAtLoop bytes offset sig 0

/-- Check whether `bytes` matches a 2-byte sequence at `offset`. -/
@[inline] def eq2 (bytes : ByteArray) (offset : Nat) (b0 b1 : UInt8) : Bool :=
  if h : offset + 2 <= bytes.size then
    bytes[offset]'(by omega) == b0 &&
    bytes[offset + 1]'(by omega) == b1
  else false

/-- Check whether `bytes` matches a 3-byte sequence at `offset`. -/
@[inline] def eq3 (bytes : ByteArray) (offset : Nat) (b0 b1 b2 : UInt8) : Bool :=
  if h : offset + 3 <= bytes.size then
    bytes[offset]'(by omega) == b0 &&
    bytes[offset + 1]'(by omega) == b1 &&
    bytes[offset + 2]'(by omega) == b2
  else false

/-- Check whether `bytes` matches a 4-byte sequence (FourCC) at `offset`. -/
@[inline] def eq4 (bytes : ByteArray) (offset : Nat) (b0 b1 b2 b3 : UInt8) : Bool :=
  if h : offset + 4 <= bytes.size then
    bytes[offset]'(by omega) == b0 &&
    bytes[offset + 1]'(by omega) == b1 &&
    bytes[offset + 2]'(by omega) == b2 &&
    bytes[offset + 3]'(by omega) == b3
  else false

/-- Check whether `bytes` matches a 4-character ASCII FourCC at `offset`. -/
@[inline] def eqFourCC (bytes : ByteArray) (offset : Nat) (c0 c1 c2 c3 : Char) : Bool :=
  eq4 bytes offset c0.toNat.toUInt8 c1.toNat.toUInt8 c2.toNat.toUInt8 c3.toNat.toUInt8

/-- Check whether `bytes` matches a 6-byte sequence at `offset`. -/
@[inline] def eq6 (bytes : ByteArray) (offset : Nat) (b0 b1 b2 b3 b4 b5 : UInt8) : Bool :=
  if h : offset + 6 <= bytes.size then
    bytes[offset]'(by omega) == b0 &&
    bytes[offset + 1]'(by omega) == b1 &&
    bytes[offset + 2]'(by omega) == b2 &&
    bytes[offset + 3]'(by omega) == b3 &&
    bytes[offset + 4]'(by omega) == b4 &&
    bytes[offset + 5]'(by omega) == b5
  else false

/-- Check whether `bytes` matches an 8-byte sequence at `offset`. -/
@[inline] def eq8 (bytes : ByteArray) (offset : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Bool :=
  if h : offset + 8 <= bytes.size then
    bytes[offset]'(by omega) == b0 &&
    bytes[offset + 1]'(by omega) == b1 &&
    bytes[offset + 2]'(by omega) == b2 &&
    bytes[offset + 3]'(by omega) == b3 &&
    bytes[offset + 4]'(by omega) == b4 &&
    bytes[offset + 5]'(by omega) == b5 &&
    bytes[offset + 6]'(by omega) == b6 &&
    bytes[offset + 7]'(by omega) == b7
  else false

/-- Check whether `bytes` matches the UTF-8 encoding of `s` at `offset`. -/
@[inline] def matchesAscii (bytes : ByteArray) (offset : Nat) (s : String) : Bool :=
  matchesAt bytes offset s.toUTF8

/-- Check if `bytes[start..stop)` contains the ASCII substring `needle` (bounded, total). -/
def containsAsciiRange (bytes : ByteArray) (start stop : Nat) (needle : String) : Bool :=
  let pat := needle.toUTF8
  if pat.size == 0 then true
  else if start + pat.size > stop || stop > bytes.size then false
  else
    let rec go (pos : Nat) : Bool :=
      if _h : pos < stop ∧ pos + pat.size <= stop then
        if matchesAt bytes pos pat then true
        else go (pos + 1)
      else false
    termination_by stop - pos
    go start

/-- Enforce `limits.maxInputBytes`. -/
@[inline] def checkInputSize (bytes : ByteArray) (limits : ParseLimits) : Except ImageMetaError Unit :=
  if bytes.size > limits.maxInputBytes then
    .error (ImageMetaError.limit s!"input size {bytes.size} exceeds maxInputBytes ({limits.maxInputBytes})")
  else
    .ok ()

/-- Enforce positive dimensions within `limits.maxDimension`. -/
@[inline] def checkDims (fmt : String) (w h : Nat) (limits : ParseLimits)
    (off? : Option Nat := none) : Except ImageMetaError Unit :=
  if w == 0 || h == 0 then
    .error (ImageMetaError.malformed fmt s!"non-positive dimensions {w}x{h}" off?)
  else if w > limits.maxDimension || h > limits.maxDimension then
    .error (ImageMetaError.limit s!"dimensions {w}x{h} exceed maxDimension ({limits.maxDimension})" off?)
  else
    .ok ()

end ImageMeta.Binary
