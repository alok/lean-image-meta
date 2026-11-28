/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImageMeta.Error

namespace ImageMeta.Binary

-- Layer 0 frozen-signature stub: owned exclusively by the `parser` worker.

/-- Read an unsigned byte at `offset` (returns `none` if out of bounds). -/
def u8? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  bytes[offset]?.map UInt8.toNat

/-- Read a big-endian 16-bit unsigned integer at `offset`. -/
def be16? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if offset + 2 <= bytes.size then
    some (bytes[offset]!.toNat * 256 + bytes[offset + 1]!.toNat)
  else none

/-- Read a little-endian 16-bit unsigned integer at `offset`. -/
def le16? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if offset + 2 <= bytes.size then
    some (bytes[offset]!.toNat + bytes[offset + 1]!.toNat * 256)
  else none

/-- Read a big-endian 32-bit unsigned integer at `offset`. -/
def be32? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if offset + 4 <= bytes.size then
    let b0 := bytes[offset]!.toNat
    let b1 := bytes[offset + 1]!.toNat
    let b2 := bytes[offset + 2]!.toNat
    let b3 := bytes[offset + 3]!.toNat
    some (b0 * 16777216 + b1 * 65536 + b2 * 256 + b3)
  else none

/-- Read a little-endian 32-bit unsigned integer at `offset`. -/
def le32? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if offset + 4 <= bytes.size then
    let b0 := bytes[offset]!.toNat
    let b1 := bytes[offset + 1]!.toNat
    let b2 := bytes[offset + 2]!.toNat
    let b3 := bytes[offset + 3]!.toNat
    some (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)
  else none

/-- Read a little-endian 24-bit unsigned integer at `offset`. -/
def le24? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if offset + 3 <= bytes.size then
    let b0 := bytes[offset]!.toNat
    let b1 := bytes[offset + 1]!.toNat
    let b2 := bytes[offset + 2]!.toNat
    some (b0 + b1 * 256 + b2 * 65536)
  else none

/-- Read a big-endian 64-bit unsigned integer at `offset`. -/
def be64? (bytes : ByteArray) (offset : Nat) : Option Nat :=
  if offset + 8 <= bytes.size then
    match be32? bytes offset, be32? bytes (offset + 4) with
    | some hi, some lo => some (hi * 4294967296 + lo)
    | _, _ => none
  else none

/-- Read a little-endian signed 32-bit integer at `offset`. -/
def leI32? (bytes : ByteArray) (offset : Nat) : Option Int :=
  (le32? bytes offset).map fun u =>
    if u >= 2147483648 then (Int.ofNat u) - 4294967296 else Int.ofNat u

/-- Check whether `bytes` starts with `sig` at `offset`. -/
def matchesAt (bytes : ByteArray) (offset : Nat) (sig : ByteArray) : Bool :=
  offset + sig.size <= bytes.size && bytes.extract offset (offset + sig.size) == sig

end ImageMeta.Binary
