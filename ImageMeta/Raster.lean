/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImageMeta.Error
import ImageMeta.Types
import ImageMeta.Binary

namespace ImageMeta.Raster

open ImageMeta.Binary

/-! ### Shared TIFF / EXIF Orientation Parser (EXIF 2.32 Tag `0x0112`) -/

/-- Outcome of parsing EXIF Orientation tag `0x0112` from a TIFF header `[tiffBase, tiffEnd)`.
    - `.none`: no valid orientation found (or corrupt/non-TIFF EXIF safely skipped)
    - `.ok (some o)`: valid orientation `1..8`
    - `.conflict`: conflicting valid orientations found within IFD0 -/
private inductive ExifOrientResult where
  | none
  | found (o : Orientation)
  | conflict
  deriving BEq

private def scanTiffIfd0 (bytes : ByteArray) (tiffEnd : Nat) (le : Bool)
    (entryOff : Nat) (remaining : Nat) (acc : Option Orientation) : ExifOrientResult :=
  match remaining with
  | 0 => match acc with | some o => .found o | none => .none
  | rem + 1 =>
    if entryOff + 12 > tiffEnd then
      match acc with | some o => .found o | none => .none
    else
      let tag := (u16Endian? bytes entryOff le).getD 0
      let nextAcc? : ExifOrientResult :=
        if tag == 0x0112 then
          let typ := (u16Endian? bytes (entryOff + 2) le).getD 0
          let cnt := (u32Endian? bytes (entryOff + 4) le).getD 0
          -- Per TIFF 6.0 / EXIF 2.32: SHORT (3) with count 1 is left-justified in entryOff+8..+9!
          let rawVal? : Option Nat :=
            if typ == 3 && cnt == 1 then u16Endian? bytes (entryOff + 8) le
            else if typ == 4 && cnt == 1 then u32Endian? bytes (entryOff + 8) le
            else none
          match rawVal? >>= Orientation.fromNat? with
          | some ori =>
            match acc with
            | none => .found ori
            | some prev => if prev == ori then .found prev else .conflict
          | none =>
            match acc with | some o => .found o | none => .none
        else
          match acc with | some o => .found o | none => .none
      match nextAcc? with
      | .conflict => .conflict
      | .found o => scanTiffIfd0 bytes tiffEnd le (entryOff + 12) rem (some o)
      | .none => scanTiffIfd0 bytes tiffEnd le (entryOff + 12) rem none

/-- Parse EXIF Orientation tag `0x0112` from IFD0 of a TIFF block `[tiffBase, tiffEnd)`.
    Never follows `next_ifd` pointers (making IFD pointer cycles impossible by construction)
    and caps entry iteration strictly at `min numEntries limits.maxIfdEntries`. -/
private def parseTiffOrientation (bytes : ByteArray) (tiffBase tiffEnd : Nat)
    (limits : ParseLimits) : ExifOrientResult :=
  if tiffBase + 8 > tiffEnd || tiffEnd > bytes.size then .none
  else
    let le? : Option Bool :=
      if eq2 bytes tiffBase 0x49 0x49 then some true       -- "II" little-endian
      else if eq2 bytes tiffBase 0x4D 0x4D then some false -- "MM" big-endian
      else none
    match le? with
    | none => .none
    | some le =>
      if u16Endian? bytes (tiffBase + 2) le != some 42 then .none
      else
        match u32Endian? bytes (tiffBase + 4) le with
        | none => .none
        | some ifd0Rel =>
          if ifd0Rel < 8 || tiffBase + ifd0Rel + 2 > tiffEnd then .none
          else
            let ifdOff := tiffBase + ifd0Rel
            let numEntries := (u16Endian? bytes ifdOff le).getD 0
            let maxByBytes := (tiffEnd - (ifdOff + 2)) / 12
            let toScan := min numEntries (min limits.maxIfdEntries maxByBytes)
            scanTiffIfd0 bytes tiffEnd le (ifdOff + 2) toScan none

/-! ### 1. PNG Header Parser (`IHDR`, `tRNS`, `acTL`, `eXIf`) -/

private def isPngSig (bytes : ByteArray) : Bool :=
  eq8 bytes 0 0x89 0x50 0x4E 0x47 0x0D 0x0A 0x1A 0x0A

private def decodePngColor (colorByte bitDepth : Nat) : Option (ColorType × Bool) :=
  match colorByte with
  | 0 =>
    if bitDepth == 1 || bitDepth == 2 || bitDepth == 4 || bitDepth == 8 || bitDepth == 16 then
      some (.grayscale, false)
    else none
  | 2 =>
    if bitDepth == 8 || bitDepth == 16 then some (.rgb, false) else none
  | 3 =>
    if bitDepth == 1 || bitDepth == 2 || bitDepth == 4 || bitDepth == 8 then
      some (.indexed, false)
    else none
  | 4 =>
    if bitDepth == 8 || bitDepth == 16 then some (.grayscaleAlpha, true) else none
  | 6 =>
    if bitDepth == 8 || bitDepth == 16 then some (.rgba, true) else none
  | _ => none

private structure PngScanState where
  hasAlpha : Bool
  animated : Bool := false
  frameCount? : Option Nat := none
  orientation? : Option Orientation := none

@[inline] private def isAsciiLetterByte (b : UInt8) : Bool :=
  (0x41 <= b && b <= 0x5A) || (0x61 <= b && b <= 0x7A)

private def isValidPngChunkType (bytes : ByteArray) (off : Nat) : Bool :=
  if h : off + 4 <= bytes.size then
    isAsciiLetterByte (bytes[off]'(by omega)) &&
    isAsciiLetterByte (bytes[off + 1]'(by omega)) &&
    isAsciiLetterByte (bytes[off + 2]'(by omega)) &&
    isAsciiLetterByte (bytes[off + 3]'(by omega))
  else false

private def scanPngChunks (bytes : ByteArray) (scanEnd : Nat) (limits : ParseLimits)
    (pos : Nat) (fuel : Nat) (st : PngScanState) : Except ImageMetaError PngScanState := do
  match fuel with
  | 0 => return st
  | fuel' + 1 =>
    if pos + 8 > scanEnd then return st
    let clen := (be32? bytes pos).getD 0
    -- PNG spec forbids chunk length > 2^31 - 1
    if clen > 0x7FFFFFFF then
      throw (ImageMetaError.malformed "png" s!"PNG chunk length {clen} exceeds 2^31-1" (some pos))
    let typeOff := pos + 4
    if !isValidPngChunkType bytes typeOff then
      throw (ImageMetaError.malformed "png" "invalid non-ASCII PNG chunk type" (some typeOff))
    let dataOff := pos + 8
    let nextPos := pos + 12 + clen
    if eqFourCC bytes typeOff 'I' 'D' 'A' 'T' || eqFourCC bytes typeOff 'I' 'E' 'N' 'D' then
      return st
    if nextPos > bytes.size then
      return st
    let st1 :=
      if eqFourCC bytes typeOff 't' 'R' 'N' 'S' && clen > 0 then
        { st with hasAlpha := true }
      else if eqFourCC bytes typeOff 'a' 'c' 'T' 'L' && clen == 8 then
        let numFrames := (be32? bytes dataOff).getD 0
        if numFrames > 0 then
          { st with animated := numFrames > 1, frameCount? := some numFrames }
        else st
      else if eqFourCC bytes typeOff 'e' 'X' 'I' 'f' && st.orientation?.isNone then
        match parseTiffOrientation bytes dataOff (dataOff + clen) limits with
        | .found o => { st with orientation? := some o }
        | _ => st
      else st
    if nextPos > scanEnd then return st1
    else scanPngChunks bytes scanEnd limits nextPos fuel' st1

/-- Parse PNG header (`IHDR`, optional `tRNS`, APNG `acTL`, and `eXIf`). -/
def parsePng (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  if bytes.size < 8 then
    throw (ImageMetaError.truncated "png" "input shorter than 8-byte PNG signature" (some 0))
  if !isPngSig bytes then
    throw (ImageMetaError.malformed "png" "invalid PNG signature" (some 0))
  if bytes.size < 33 then
    throw (ImageMetaError.truncated "png" "truncated PNG IHDR chunk" (some 8))
  let ihdrLen := (be32? bytes 8).getD 0
  if ihdrLen != 13 || !eqFourCC bytes 12 'I' 'H' 'D' 'R' then
    throw (ImageMetaError.malformed "png" "missing or malformed leading IHDR chunk" (some 8))
  let w := (be32? bytes 16).getD 0
  let h := (be32? bytes 20).getD 0
  checkDims "png" w h limits (some 16)
  let bitDepth := (u8? bytes 24).getD 0
  let colorByte := (u8? bytes 25).getD 255
  let compMethod := (u8? bytes 26).getD 255
  let filterMethod := (u8? bytes 27).getD 255
  let interlaceMethod := (u8? bytes 28).getD 255
  if compMethod != 0 || filterMethod != 0 || interlaceMethod > 1 then
    throw (ImageMetaError.malformed "png" "invalid IHDR compression/filter/interlace method" (some 26))
  let some (colorType, initAlpha) := decodePngColor colorByte bitDepth
    | throw (ImageMetaError.malformed "png" s!"invalid IHDR colorType={colorByte} bitDepth={bitDepth}" (some 24))
  let scanEnd := min bytes.size limits.maxScanBytes
  let st ← scanPngChunks bytes scanEnd limits 33 limits.maxChunks { hasAlpha := initAlpha }
  return {
    format := .png
    width := w
    height := h
    orientation? := st.orientation?
    bitsPerChannel? := some bitDepth
    colorType? := some colorType
    hasAlpha? := some st.hasAlpha
    animated? := some st.animated
    frameCount? := st.frameCount?
  }

/-! ### 2. JPEG + EXIF Orientation Parser (`SOF0..SOF15`, `APP1` TIFF IFD0) -/

@[inline] private def isJpegSofMarker (m : Nat) : Bool :=
  0xC0 <= m && m <= 0xCF && m != 0xC4 && m != 0xC8 && m != 0xCC

@[inline] private def isJpegStandaloneMarker (m : Nat) : Bool :=
  m == 0x01 || m == 0xD8 || (0xD0 <= m && m <= 0xD7)

private structure JpegScanState where
  width? : Option Nat := none
  height? : Option Nat := none
  bitsPerChannel? : Option Nat := none
  colorType? : Option ColorType := none
  orientation? : Option Orientation := none

/-- Skip consecutive `0xFF` fill bytes starting at `pos` up to `scanEnd` (total). -/
private def skipJpegFillBytes (bytes : ByteArray) (scanEnd : Nat) (pos : Nat) : Option (Nat × Nat) :=
  if _h : pos < scanEnd then
    if h2 : pos < bytes.size then
      let b := bytes[pos].toNat
      if b == 0xFF then skipJpegFillBytes bytes scanEnd (pos + 1)
      else some (b, pos + 1)
    else none
  else none
termination_by scanEnd - pos

private def scanJpegMarkers (bytes : ByteArray) (scanEnd : Nat) (limits : ParseLimits)
    (pos : Nat) (fuel : Nat) (st : JpegScanState) : Except ImageMetaError JpegScanState :=
  match fuel with
  | 0 =>
    if st.width?.isSome then .ok st
    else .error (ImageMetaError.limit s!"JPEG marker count exceeded maxChunks ({limits.maxChunks})" (some pos))
  | fuel' + 1 =>
    if pos >= scanEnd then .ok st
    else
      match u8? bytes pos with
      | none => .ok st
      | some b =>
        if b != 0xFF then
          if st.width?.isSome then .ok st
          else .error (ImageMetaError.malformed "jpeg" s!"expected 0xFF marker prefix, got 0x{Nat.toDigits 16 b |> String.ofList}" (some pos))
        else
          match skipJpegFillBytes bytes scanEnd (pos + 1) with
          | none => .ok st
          | some (marker, afterMarker) =>
            if marker == 0x00 then
              if st.width?.isSome then .ok st
              else .error (ImageMetaError.malformed "jpeg" "unexpected stuffed 0xFF 0x00 outside entropy scan" (some pos))
            else if marker == 0xD9 then -- EOI
              .ok st
            else if isJpegStandaloneMarker marker then
              scanJpegMarkers bytes scanEnd limits afterMarker fuel' st
            else
              -- Segment with 2-byte big-endian length (includes the 2 length bytes)
              match be16? bytes afterMarker with
              | none =>
                if st.width?.isSome then .ok st
                else .error (ImageMetaError.truncated "jpeg" "truncated JPEG marker segment length" (some afterMarker))
              | some segLen =>
                if segLen < 2 then
                  .error (ImageMetaError.malformed "jpeg" s!"invalid JPEG marker length {segLen} (< 2)" (some afterMarker))
                else
                  let payloadStart := afterMarker + 2
                  let payloadEnd := afterMarker + segLen
                  if payloadEnd > bytes.size then
                    if st.width?.isSome then .ok st
                    else .error (ImageMetaError.truncated "jpeg" "JPEG marker segment extends past EOF" (some afterMarker))
                  else if marker == 0xDA then -- SOS (Start of Scan): stop once SOF is known
                    if st.width?.isSome then .ok st
                    else .error (ImageMetaError.malformed "jpeg" "reached Start of Scan (SOS) before SOF frame header" (some pos))
                  else if isJpegSofMarker marker then
                    let payloadLen := segLen - 2
                    if payloadLen < 6 then
                      .error (ImageMetaError.malformed "jpeg" "truncated SOF segment payload" (some payloadStart))
                    else
                      let prec := (u8? bytes payloadStart).getD 0
                      let h := (be16? bytes (payloadStart + 1)).getD 0
                      let w := (be16? bytes (payloadStart + 3)).getD 0
                      let numComp := (u8? bytes (payloadStart + 5)).getD 0
                      if prec == 0 || numComp == 0 || segLen != 8 + 3 * numComp then
                        .error (ImageMetaError.malformed "jpeg" s!"invalid SOF header (precision={prec}, components={numComp}, len={segLen})" (some payloadStart))
                      else
                        match checkDims "jpeg" w h limits (some (payloadStart + 1)) with
                        | .error e => .error e
                        | .ok () =>
                          let conflict :=
                            match st.width?, st.height? with
                            | some pw, some ph => pw != w || ph != h
                            | _, _ => false
                          if conflict then
                            .error (ImageMetaError.malformed "jpeg" "conflicting dimensions across JPEG SOF frames" (some payloadStart))
                          else
                            let ct? : Option ColorType :=
                              match numComp with
                              | 1 => some .grayscale
                              | 3 => some .ycbcr
                              | 4 => some .cmyk
                              | _ => none
                            let st1 := { st with
                              width? := some w
                              height? := some h
                              bitsPerChannel? := some prec
                              colorType? := ct?
                            }
                            if payloadEnd > scanEnd then .ok st1
                            else scanJpegMarkers bytes scanEnd limits payloadEnd fuel' st1
                  else if marker == 0xE1 then -- APP1 (check for "Exif\0\0")
                    let payloadLen := segLen - 2
                    if payloadLen >= 14 && eq6 bytes payloadStart 0x45 0x78 0x69 0x66 0x00 0x00 then
                      -- Pillow reads only the first valid EXIF APP1 block; check IFD0 conflict inside it
                      match parseTiffOrientation bytes (payloadStart + 6) payloadEnd limits with
                      | .conflict =>
                        .error (ImageMetaError.malformed "jpeg" "conflicting EXIF orientation tags in IFD0" (some payloadStart))
                      | .found ori =>
                        match st.orientation? with
                        | none =>
                          let st1 := { st with orientation? := some ori }
                          if payloadEnd > scanEnd then .ok st1
                          else scanJpegMarkers bytes scanEnd limits payloadEnd fuel' st1
                        | some prev =>
                          if prev == ori then
                            if payloadEnd > scanEnd then .ok st
                            else scanJpegMarkers bytes scanEnd limits payloadEnd fuel' st
                          else
                            .error (ImageMetaError.malformed "jpeg" "conflicting EXIF orientation across APP1 segments" (some payloadStart))
                      | .none =>
                        if payloadEnd > scanEnd then .ok st
                        else scanJpegMarkers bytes scanEnd limits payloadEnd fuel' st
                    else
                      if payloadEnd > scanEnd then .ok st
                      else scanJpegMarkers bytes scanEnd limits payloadEnd fuel' st
                  else
                    if payloadEnd > scanEnd then .ok st
                    else scanJpegMarkers bytes scanEnd limits payloadEnd fuel' st

/-- Parse JPEG header (`SOF0..SOF15` + APP1 EXIF Orientation TIFF IFD0). -/
def parseJpeg (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  if bytes.size < 2 then
    throw (ImageMetaError.truncated "jpeg" "input shorter than 2-byte JPEG SOI marker" (some 0))
  if !eq2 bytes 0 0xFF 0xD8 then
    throw (ImageMetaError.malformed "jpeg" "missing JPEG SOI marker (FF D8)" (some 0))
  let scanEnd := min bytes.size limits.maxScanBytes
  let st ← scanJpegMarkers bytes scanEnd limits 2 limits.maxChunks {}
  match st.width?, st.height? with
  | some w, some h =>
    return {
      format := .jpeg
      width := w
      height := h
      orientation? := st.orientation?
      bitsPerChannel? := st.bitsPerChannel?
      colorType? := st.colorType?
      hasAlpha? := some false
      animated? := some false
    }
  | _, _ =>
    throw (ImageMetaError.truncated "jpeg" "no valid SOF frame marker found in JPEG header" (some 2))

/-! ### 3. GIF87a / GIF89a Header & Frame Scanner -/

private def skipGifSubBlocks (bytes : ByteArray) (scanEnd : Nat) (pos : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => scanEnd
  | fuel' + 1 =>
    if pos >= scanEnd then scanEnd
    else
      match u8? bytes pos with
      | none => scanEnd
      | some 0 => pos + 1
      | some subLen =>
        let next := pos + 1 + subLen
        if next > scanEnd then scanEnd
        else skipGifSubBlocks bytes scanEnd next fuel'

private def scanGifBlocks (bytes : ByteArray) (scanEnd : Nat) (pos : Nat) (fuel : Nat)
    (frames : Nat) (hasAlpha : Bool) : Nat × Bool :=
  match fuel with
  | 0 => (frames, hasAlpha)
  | fuel' + 1 =>
    if pos >= scanEnd then (frames, hasAlpha)
    else
      match u8? bytes pos with
      | none => (frames, hasAlpha)
      | some 0x3B => (frames, hasAlpha) -- Trailer
      | some 0x2C => -- Image Descriptor (10 bytes + optional LCT + LZW min code size + sub-blocks)
        if pos + 10 > bytes.size then (frames, hasAlpha)
        else
          let packed := (u8? bytes (pos + 9)).getD 0
          let lctSize :=
            if (packed &&& 0x80) != 0 then 3 * (1 <<< ((packed &&& 0x07) + 1)) else 0
          let dataStart := pos + 10 + lctSize + 1
          let frames' := frames + 1
          if dataStart >= scanEnd then (frames', hasAlpha)
          else
            let next := skipGifSubBlocks bytes scanEnd dataStart (scanEnd - dataStart + 1)
            scanGifBlocks bytes scanEnd next fuel' frames' hasAlpha
      | some 0x21 => -- Extension
        if pos + 2 > scanEnd then (frames, hasAlpha)
        else
          let label := (u8? bytes (pos + 1)).getD 0
          let hasAlpha' :=
            if label == 0xF9 && pos + 7 <= bytes.size && u8? bytes (pos + 2) == some 4 then
              let gcePacked := (u8? bytes (pos + 3)).getD 0
              hasAlpha || ((gcePacked &&& 0x01) != 0)
            else hasAlpha
          let next := skipGifSubBlocks bytes scanEnd (pos + 2) (scanEnd - (pos + 2) + 1)
          scanGifBlocks bytes scanEnd next fuel' frames hasAlpha'
      | some 0x00 =>
        scanGifBlocks bytes scanEnd (pos + 1) fuel' frames hasAlpha
      | some _ => (frames, hasAlpha)

/-- Parse GIF87a/GIF89a Logical Screen Descriptor and bounded block scan for animation/transparency. -/
def parseGif (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  if bytes.size < 13 then
    throw (ImageMetaError.truncated "gif" "input shorter than 13-byte GIF header" (some 0))
  let ver ←
    if eq6 bytes 0 0x47 0x49 0x46 0x38 0x37 0x61 then pure GifVersion.v87a      -- "GIF87a"
    else if eq6 bytes 0 0x47 0x49 0x46 0x38 0x39 0x61 then pure GifVersion.v89a -- "GIF89a"
    else throw (ImageMetaError.malformed "gif" "invalid GIF signature (expected GIF87a or GIF89a)" (some 0))
  let w := (le16? bytes 6).getD 0
  let h := (le16? bytes 8).getD 0
  checkDims "gif" w h limits (some 6)
  let packed := (u8? bytes 10).getD 0
  let gctSize :=
    if (packed &&& 0x80) != 0 then 3 * (1 <<< ((packed &&& 0x07) + 1)) else 0
  let bodyStart := 13 + gctSize
  if bodyStart > bytes.size then
    throw (ImageMetaError.truncated "gif" "truncated GIF Global Color Table" (some 13))
  let scanEnd := min bytes.size limits.maxScanBytes
  let (frames, hasAlpha) :=
    if bodyStart <= scanEnd then
      scanGifBlocks bytes scanEnd bodyStart limits.maxChunks 0 false
    else (0, false)
  return {
    format := .gif
    width := w
    height := h
    bitsPerChannel? := some 8
    colorType? := some .indexed
    hasAlpha? := some hasAlpha
    animated? := some (frames > 1)
    frameCount? := if frames > 0 then some frames else none
    gifVersion? := some ver
  }

/-! ### 4. WebP RIFF Container Parser (`VP8 `, `VP8L`, `VP8X`) -/

private def scanWebpChunks (bytes : ByteArray) (scanEnd : Nat) (limits : ParseLimits)
    (pos : Nat) (fuel : Nat) (ori? : Option Orientation) (anmfCount : Nat) :
    Option Orientation × Nat :=
  match fuel with
  | 0 => (ori?, anmfCount)
  | fuel' + 1 =>
    if pos + 8 > scanEnd then (ori?, anmfCount)
    else
      let csize := (le32? bytes (pos + 4)).getD 0
      let dataStart := pos + 8
      let padded := csize + (csize &&& 1)
      let nextPos := dataStart + padded
      if dataStart + csize > bytes.size then (ori?, anmfCount)
      else
        let anmfCount' :=
          if eqFourCC bytes pos 'A' 'N' 'M' 'F' then anmfCount + 1 else anmfCount
        let ori'? :=
          if eqFourCC bytes pos 'E' 'X' 'I' 'F' && ori?.isNone then
            -- WebP EXIF chunk may have optional leading "Exif\0\0" prefix
            let tiffOff :=
              if csize >= 14 && eq6 bytes dataStart 0x45 0x78 0x69 0x66 0x00 0x00 then
                dataStart + 6
              else dataStart
            match parseTiffOrientation bytes tiffOff (dataStart + csize) limits with
            | .found o => some o
            | _ => none
          else ori?
        if nextPos <= pos || nextPos > scanEnd then (ori'?, anmfCount')
        else scanWebpChunks bytes scanEnd limits nextPos fuel' ori'? anmfCount'

/-- Parse WebP RIFF container supporting `VP8 ` (lossy), `VP8L` (lossless), and `VP8X` (extended). -/
def parseWebp (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  if bytes.size < 20 then
    throw (ImageMetaError.truncated "webp" "input shorter than 20-byte WebP RIFF header" (some 0))
  if !eqFourCC bytes 0 'R' 'I' 'F' 'F' || !eqFourCC bytes 8 'W' 'E' 'B' 'P' then
    throw (ImageMetaError.malformed "webp" "invalid RIFF/WEBP header" (some 0))
  let riffSize := (le32? bytes 4).getD 0
  if riffSize < 12 then
    throw (ImageMetaError.malformed "webp" s!"invalid RIFF size {riffSize} (< 12)" (some 4))
  let chunkSize := (le32? bytes 16).getD 0
  if eqFourCC bytes 12 'V' 'P' '8' ' ' then
    -- Lossy VP8 bitstream
    if bytes.size < 30 || chunkSize < 10 then
      throw (ImageMetaError.truncated "webp" "truncated VP8 lossy chunk" (some 12))
    let frameTag0 := (u8? bytes 20).getD 1
    if (frameTag0 &&& 1) != 0 then
      throw (ImageMetaError.malformed "webp" "VP8 frame is not a keyframe" (some 20))
    if !eq3 bytes 23 0x9D 0x01 0x2A then
      throw (ImageMetaError.malformed "webp" "missing VP8 start code (9D 01 2A)" (some 23))
    let w := ((le16? bytes 26).getD 0) &&& 0x3FFF
    let h := ((le16? bytes 28).getD 0) &&& 0x3FFF
    checkDims "webp" w h limits (some 26)
    return {
      format := .webp
      width := w
      height := h
      bitsPerChannel? := some 8
      colorType? := some .rgb
      hasAlpha? := some false
      animated? := some false
      webpVariant? := some .vp8
    }
  else if eqFourCC bytes 12 'V' 'P' '8' 'L' then
    -- Lossless VP8L bitstream
    if bytes.size < 25 || chunkSize < 5 then
      throw (ImageMetaError.truncated "webp" "truncated VP8L lossless chunk" (some 12))
    if u8? bytes 20 != some 0x2F then
      throw (ImageMetaError.malformed "webp" "missing VP8L signature byte (0x2F)" (some 20))
    let bits := (le32? bytes 21).getD 0
    if ((bits >>> 29) &&& 7) != 0 then
      throw (ImageMetaError.malformed "webp" "invalid VP8L version bits (must be 0)" (some 21))
    let w := (bits &&& 0x3FFF) + 1
    let h := ((bits >>> 14) &&& 0x3FFF) + 1
    let hasAlpha := ((bits >>> 28) &&& 1) == 1
    checkDims "webp" w h limits (some 21)
    return {
      format := .webp
      width := w
      height := h
      bitsPerChannel? := some 8
      colorType? := some (if hasAlpha then .rgba else .rgb)
      hasAlpha? := some hasAlpha
      animated? := some false
      webpVariant? := some .vp8l
    }
  else if eqFourCC bytes 12 'V' 'P' '8' 'X' then
    -- Extended WebP container (chunk payload MUST be exactly 10 bytes per WebP Container Spec)
    if bytes.size < 30 then
      throw (ImageMetaError.truncated "webp" "truncated VP8X extended header" (some 12))
    if chunkSize != 10 then
      throw (ImageMetaError.malformed "webp" s!"invalid VP8X chunk size {chunkSize} (expected 10)" (some 16))
    let flags := (u8? bytes 20).getD 0
    if (flags &&& 0xC1) != 0 || !eq3 bytes 21 0x00 0x00 0x00 then
      throw (ImageMetaError.malformed "webp" "non-zero reserved bits in VP8X header" (some 20))
    let hasAlpha := (flags &&& 0x10) != 0
    let animated := (flags &&& 0x02) != 0
    let w := ((le24? bytes 24).getD 0) + 1
    let h := ((le24? bytes 27).getD 0) + 1
    checkDims "webp" w h limits (some 24)
    let padded := chunkSize + (chunkSize &&& 1)
    let scanStart := 20 + padded
    let scanEnd := min bytes.size limits.maxScanBytes
    let (ori?, anmfCount) :=
      if scanStart <= scanEnd then
        scanWebpChunks bytes scanEnd limits scanStart limits.maxChunks none 0
      else (none, 0)
    return {
      format := .webp
      width := w
      height := h
      orientation? := ori?
      bitsPerChannel? := some 8
      colorType? := some (if hasAlpha then .rgba else .rgb)
      hasAlpha? := some hasAlpha
      animated? := some animated
      frameCount? := if animated && anmfCount > 0 then some anmfCount else none
      webpVariant? := some .vp8x
    }
  else
    throw (ImageMetaError.malformed "webp" "unrecognized WebP first chunk FourCC (expected VP8 , VP8L, or VP8X)" (some 12))

/-! ### 5. BMP Header Parser (`BITMAPCOREHEADER` 12B, `INFOHEADER` 40B, V2/V3/V4/V5) -/

/-- Parse BMP header supporting 12-byte COREHEADER and 40/52/56/64/108/124-byte INFO/V2..V5 headers
    (including top-down negative `int32` heights). -/
def parseBmp (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  if bytes.size < 26 then
    throw (ImageMetaError.truncated "bmp" "input shorter than 26-byte minimum BMP header" (some 0))
  if !eq2 bytes 0 0x42 0x4D then -- "BM"
    throw (ImageMetaError.malformed "bmp" "invalid BMP signature (expected BM)" (some 0))
  let dibSize := (le32? bytes 14).getD 0
  if dibSize == 12 then
    -- OS/2 BITMAPCOREHEADER
    let w := (le16? bytes 18).getD 0
    let h := (le16? bytes 20).getD 0
    let planes := (le16? bytes 22).getD 0
    let bpp := (le16? bytes 24).getD 0
    if planes != 1 then
      throw (ImageMetaError.malformed "bmp" s!"invalid BMP planes={planes} (expected 1)" (some 22))
    if !(bpp == 1 || bpp == 4 || bpp == 8 || bpp == 24) then
      throw (ImageMetaError.malformed "bmp" s!"invalid BITMAPCOREHEADER bpp={bpp}" (some 24))
    checkDims "bmp" w h limits (some 18)
    return {
      format := .bmp
      width := w
      height := h
      bitsPerChannel? := some (if bpp <= 8 then bpp else 8)
      colorType? := some (if bpp <= 8 then .indexed else .rgb)
      hasAlpha? := some false
      animated? := some false
    }
  else if dibSize == 40 || dibSize == 52 || dibSize == 56 || dibSize == 64 || dibSize == 108 || dibSize == 124 then
    if bytes.size < 14 + dibSize then
      throw (ImageMetaError.truncated "bmp" s!"truncated BMP DIB header (declared {dibSize} bytes)" (some 14))
    let rawW := (leI32? bytes 18).getD 0
    let rawH := (leI32? bytes 22).getD 0
    if rawW <= 0 then
      throw (ImageMetaError.malformed "bmp" s!"non-positive BMP width {rawW}" (some 18))
    if rawH == 0 || rawH == -2147483648 then
      throw (ImageMetaError.malformed "bmp" s!"invalid BMP height {rawH}" (some 22))
    let w := rawW.toNat
    let h := rawH.natAbs
    checkDims "bmp" w h limits (some 18)
    let planes := (le16? bytes 26).getD 0
    let bpp := (le16? bytes 28).getD 0
    let compression := (le32? bytes 30).getD 0
    if planes != 1 then
      throw (ImageMetaError.malformed "bmp" s!"invalid BMP planes={planes} (expected 1)" (some 26))
    if !(bpp == 1 || bpp == 2 || bpp == 4 || bpp == 8 || bpp == 16 || bpp == 24 || bpp == 32) then
      throw (ImageMetaError.malformed "bmp" s!"invalid BMP bit count {bpp}" (some 28))
    if compression > 6 then
      throw (ImageMetaError.malformed "bmp" s!"unsupported BMP compression method {compression}" (some 30))
    let hasAlpha :=
      if dibSize >= 56 && dibSize != 64 then
        -- V3/V4/V5 explicit alpha bitmask at DIB offset 52 (file offset 66)
        ((le32? bytes 66).getD 0) != 0
      else
        bpp == 32
    return {
      format := .bmp
      width := w
      height := h
      bitsPerChannel? := some (if bpp <= 8 then bpp else 8)
      colorType? := some (if bpp <= 8 then .indexed else if hasAlpha then .rgba else .rgb)
      hasAlpha? := some hasAlpha
      animated? := some false
    }
  else
    throw (ImageMetaError.malformed "bmp" s!"unsupported BMP DIB header size {dibSize}" (some 14))

/-! ### 6. ICO / CUR Directory Parser (`0` = 256px, Largest-Area Entry Selection) -/

private def scanIcoEntries (bytes : ByteArray) (dirEnd : Nat) (idx count : Nat)
    (bestW bestH bestBpp : Nat) : Except ImageMetaError (Nat × Nat) :=
  if _h : idx < count then
    let off := 6 + idx * 16
    let wb := (u8? bytes off).getD 0
    let hb := (u8? bytes (off + 1)).getD 0
    let w := if wb == 0 then 256 else wb
    let hVal := if hb == 0 then 256 else hb
    let bpp := (le16? bytes (off + 6)).getD 0
    let imgSize := (le32? bytes (off + 8)).getD 0
    let imgOff := (le32? bytes (off + 12)).getD 0
    if imgSize == 0 || imgOff < dirEnd || imgOff + imgSize > bytes.size then
      .error (ImageMetaError.truncated "ico" s!"ICO entry {idx} payload [{imgOff}..{imgOff + imgSize}) out of bounds" (some off))
    else
      let better :=
        let area := w * hVal
        let bestArea := bestW * bestH
        area > bestArea ||
        (area == bestArea && (w > bestW || (w == bestW && (hVal > bestH || (hVal == bestH && bpp > bestBpp)))))
      let (bw, bh, bb) := if better then (w, hVal, bpp) else (bestW, bestH, bestBpp)
      scanIcoEntries bytes dirEnd (idx + 1) count bw bh bb
  else
    .ok (bestW, bestH)
termination_by count - idx

/-- Parse ICO/CUR directory header, decoding `0` byte dimensions as `256` and selecting the largest entry. -/
def parseIco (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  if bytes.size < 6 then
    throw (ImageMetaError.truncated "ico" "input shorter than 6-byte ICO/CUR header" (some 0))
  let reserved := (le16? bytes 0).getD 1
  let icoType := (le16? bytes 2).getD 0
  let count := (le16? bytes 4).getD 0
  if reserved != 0 || !(icoType == 1 || icoType == 2) then
    throw (ImageMetaError.malformed "ico" "invalid ICO/CUR header signature" (some 0))
  if count == 0 then
    throw (ImageMetaError.malformed "ico" "ICO/CUR directory has 0 entries" (some 4))
  if count > limits.maxChunks then
    throw (ImageMetaError.limit s!"ICO/CUR entry count {count} exceeds maxChunks ({limits.maxChunks})" (some 4))
  let dirEnd := 6 + count * 16
  if dirEnd > bytes.size then
    throw (ImageMetaError.truncated "ico" "truncated ICO/CUR directory table" (some 6))
  let (w, h) ← scanIcoEntries bytes dirEnd 0 count 0 0 0
  checkDims "ico" w h limits (some 6)
  return {
    format := .ico
    width := w
    height := h
    hasAlpha? := some true
    animated? := some false
    frameCount? := some count
  }

/-! ### 7. AVIF / HEIF ISOBMFF Container Parser (`ftyp`, `meta`, `iprp`, `ipco`, `ispe`, `irot`, `auxC`) -/

private def isAvifBrandAt (bytes : ByteArray) (off : Nat) : Bool :=
  eqFourCC bytes off 'a' 'v' 'i' 'f' ||
  eqFourCC bytes off 'a' 'v' 'i' 's' ||
  eqFourCC bytes off 'm' 'i' 'f' '1' ||
  eqFourCC bytes off 'm' 's' 'f' '1' ||
  eqFourCC bytes off 'h' 'e' 'i' 'c' ||
  eqFourCC bytes off 'h' 'e' 'i' 'x' ||
  eqFourCC bytes off 'h' 'e' 'v' 'c' ||
  eqFourCC bytes off 'h' 'e' 'v' 'x' ||
  eqFourCC bytes off 'h' 'e' 'i' 'm' ||
  eqFourCC bytes off 'h' 'e' 'i' 's'

private def isAvifAnimatedBrandAt (bytes : ByteArray) (off : Nat) : Bool :=
  eqFourCC bytes off 'a' 'v' 'i' 's' ||
  eqFourCC bytes off 'm' 's' 'f' '1'

/-- Read an ISOBMFF box header at `pos` inside `[pos, endPos)`.
    Returns `(typeOff, payloadStart, boxEnd)` strictly guaranteeing `boxEnd > pos` (zero infinite loops!). -/
private def readIsoBoxHeader (bytes : ByteArray) (pos endPos : Nat) :
    Except ImageMetaError (Nat × Nat × Nat) := do
  if pos + 8 > endPos then
    throw (ImageMetaError.truncated "avif" "truncated ISOBMFF box header" (some pos))
  let sz32 := (be32? bytes pos).getD 0
  let typeOff := pos + 4
  if sz32 == 0 then
    -- Box extends to end of enclosing container / file
    return (typeOff, pos + 8, endPos)
  else if sz32 == 1 then
    if pos + 16 > endPos then
      throw (ImageMetaError.truncated "avif" "truncated 64-bit ISOBMFF extended box size" (some pos))
    let sz64 := (be64? bytes (pos + 8)).getD 0
    if sz64 < 16 then
      throw (ImageMetaError.malformed "avif" s!"invalid 64-bit ISOBMFF box size {sz64} (< 16)" (some pos))
    let boxEnd := pos + sz64
    if boxEnd > endPos then
      throw (ImageMetaError.truncated "avif" "64-bit ISOBMFF box extends past parent/EOF" (some pos))
    return (typeOff, pos + 16, boxEnd)
  else if sz32 < 8 then
    throw (ImageMetaError.malformed "avif" s!"invalid ISOBMFF box size {sz32} (< 8)" (some pos))
  else
    let boxEnd := pos + sz32
    if boxEnd > endPos then
      throw (ImageMetaError.truncated "avif" "ISOBMFF box extends past parent/EOF" (some pos))
    return (typeOff, pos + 8, boxEnd)

private def checkFtypBrands (bytes : ByteArray) (pos ftypEnd : Nat)
    (hasValid : Bool) (isAnim : Bool) : Bool × Bool :=
  if _h : pos + 4 <= ftypEnd then
    let v := hasValid || isAvifBrandAt bytes pos
    let a := isAnim || isAvifAnimatedBrandAt bytes pos
    checkFtypBrands bytes (pos + 4) ftypEnd v a
  else (hasValid, isAnim)
termination_by ftypEnd - pos

private def isAvifFtyp (bytes : ByteArray) : Option (Nat × Bool) :=
  if bytes.size < 16 then none
  else
    match readIsoBoxHeader bytes 0 bytes.size with
    | .error _ => none
    | .ok (typeOff, payloadStart, boxEnd) =>
      if !eqFourCC bytes typeOff 'f' 't' 'y' 'p' then none
      else if payloadStart + 8 > boxEnd then none
      else
        let majOk := isAvifBrandAt bytes payloadStart
        let majAnim := isAvifAnimatedBrandAt bytes payloadStart
        -- Cap compatible-brand scan to 64 KiB (16,384 brands) so `size == 0` non-AVIF blobs fail in O(1)
        let brandEnd := min boxEnd (min bytes.size 65536)
        let (ok, anim) := checkFtypBrands bytes (payloadStart + 8) brandEnd majOk majAnim
        if ok then some (boxEnd, anim) else none

private structure AvifMetaAcc where
  primaryItemId? : Option Nat := none
  /-- 1-based `ipco` property index → `(width, height)` from `ispe`. -/
  ispeList : Array (Nat × Nat × Nat) := #[]
  /-- 1-based `ipco` property index → EXIF orientation from `irot`. -/
  irotList : Array (Nat × Orientation) := #[]
  /-- 1-based `ipco` property index → bits per channel from `pixi`. -/
  pixiList : Array (Nat × Nat) := #[]
  /-- `ipma` item associations: `(itemId, propertyIndices)`. -/
  ipmaAssocs : Array (Nat × Array Nat) := #[]
  hasAlphaAux : Bool := false
  chunksUsed : Nat := 0

private def parseIpmaProps (bytes : ByteArray) (pos endPos : Nat) (wideProp : Bool)
    (rem : Nat) (acc : Array Nat) : Nat × Array Nat :=
  match rem with
  | 0 => (pos, acc)
  | r + 1 =>
    if wideProp then
      if pos + 2 > endPos then (endPos, acc)
      else
        let raw := (be16? bytes pos).getD 0
        let propIdx := raw &&& 0x7FFF
        parseIpmaProps bytes (pos + 2) endPos wideProp r (acc.push propIdx)
    else
      if pos + 1 > endPos then (endPos, acc)
      else
        let raw := (u8? bytes pos).getD 0
        let propIdx := raw &&& 0x7F
        parseIpmaProps bytes (pos + 1) endPos wideProp r (acc.push propIdx)

private def parseIpmaItems (bytes : ByteArray) (pos endPos : Nat) (version : Nat) (wideProp : Bool)
    (rem : Nat) (acc : Array (Nat × Array Nat)) : Array (Nat × Array Nat) :=
  match rem with
  | 0 => acc
  | r + 1 =>
    let itemIdLen := if version < 1 then 2 else 4
    if pos + itemIdLen + 1 > endPos then acc
    else
      let itemId :=
        if version < 1 then (be16? bytes pos).getD 0
        else (be32? bytes pos).getD 0
      let assocCount := (u8? bytes (pos + itemIdLen)).getD 0
      let (nextPos, props) := parseIpmaProps bytes (pos + itemIdLen + 1) endPos wideProp assocCount #[]
      parseIpmaItems bytes nextPos endPos version wideProp r (acc.push (itemId, props))

private def parseIpcoBoxes (bytes : ByteArray) (pos endPos scanEnd : Nat) (limits : ParseLimits)
    (propIdx : Nat) (fuel : Nat) (acc : AvifMetaAcc) : Except ImageMetaError AvifMetaAcc := do
  match fuel with
  | 0 =>
    throw (ImageMetaError.limit s!"ISOBMFF box count exceeded maxChunks ({limits.maxChunks})" (some pos))
  | fuel' + 1 =>
    if pos >= endPos || pos >= scanEnd then return acc
    let (typeOff, payloadStart, boxEnd) ← readIsoBoxHeader bytes pos endPos
    let chunks' := acc.chunksUsed + 1
    if chunks' > limits.maxChunks then
      throw (ImageMetaError.limit s!"ISOBMFF box count exceeded maxChunks ({limits.maxChunks})" (some pos))
    let acc0 := { acc with chunksUsed := chunks' }
    let acc1 ←
      if eqFourCC bytes typeOff 'i' 's' 'p' 'e' then
        if payloadStart + 12 > boxEnd then
          throw (ImageMetaError.truncated "avif" "truncated ispe box" (some payloadStart))
        let w := (be32? bytes (payloadStart + 4)).getD 0
        let h := (be32? bytes (payloadStart + 8)).getD 0
        checkDims "avif" w h limits (some (payloadStart + 4))
        pure { acc0 with ispeList := acc0.ispeList.push (propIdx, w, h) }
      else if eqFourCC bytes typeOff 'i' 'r' 'o' 't' then
        if payloadStart + 1 <= boxEnd then
          let angle := ((u8? bytes payloadStart).getD 0) &&& 0x03
          -- ISO/IEC 23008-12 §6.5.10: angle * 90° CCW -> EXIF 1 (0°), 8 (90° CCW), 3 (180°), 6 (270° CCW)
          let ori? : Option Orientation :=
            match angle with
            | 1 => some .anticlockwise
            | 2 => some .halfTurn
            | 3 => some .clockwise
            | _ => none
          match ori? with
          | some ori => pure { acc0 with irotList := acc0.irotList.push (propIdx, ori) }
          | none => pure acc0
        else pure acc0
      else if eqFourCC bytes typeOff 'p' 'i' 'x' 'i' then
        -- FullBox (4B) + num_channels (1B) + bits_per_channel[0] (1B)
        if payloadStart + 6 <= boxEnd then
          let numCh := (u8? bytes (payloadStart + 4)).getD 0
          let bpc := (u8? bytes (payloadStart + 5)).getD 0
          if numCh > 0 && bpc > 0 then
            pure { acc0 with pixiList := acc0.pixiList.push (propIdx, bpc) }
          else pure acc0
        else pure acc0
      else if eqFourCC bytes typeOff 'a' 'u' 'x' 'C' then
        -- FullBox (4B) + NUL-terminated URN (alpha URN contains "auxiliary:alpha" or "auxid:1")
        let urnEnd := min boxEnd scanEnd
        let isAlpha :=
          payloadStart + 4 < urnEnd &&
          (containsAsciiRange bytes (payloadStart + 4) urnEnd "auxiliary:alpha" ||
           containsAsciiRange bytes (payloadStart + 4) urnEnd "auxid:1")
        pure (if isAlpha then { acc0 with hasAlphaAux := true } else acc0)
      else
        pure acc0
    if boxEnd >= scanEnd then return acc1
    else parseIpcoBoxes bytes boxEnd endPos scanEnd limits (propIdx + 1) fuel' acc1

private def walkIsoBoxes (bytes : ByteArray) (pos endPos scanEnd : Nat) (limits : ParseLimits)
    (depth : Nat) (fuel : Nat) (acc : AvifMetaAcc) : Except ImageMetaError AvifMetaAcc := do
  match depth, fuel with
  | 0, _ =>
    throw (ImageMetaError.limit s!"ISOBMFF box nesting depth exceeded maxBoxDepth ({limits.maxBoxDepth})" (some pos))
  | _, 0 =>
    throw (ImageMetaError.limit s!"ISOBMFF box count exceeded maxChunks ({limits.maxChunks})" (some pos))
  | depth' + 1, fuel' + 1 =>
    if pos >= endPos || pos >= scanEnd then return acc
    -- Validate box truncation strictly against the true container/file `endPos`, NOT `scanEnd`!
    let (typeOff, payloadStart, boxEnd) ← readIsoBoxHeader bytes pos endPos
    let chunks' := acc.chunksUsed + 1
    if chunks' > limits.maxChunks then
      throw (ImageMetaError.limit s!"ISOBMFF box count exceeded maxChunks ({limits.maxChunks})" (some pos))
    let acc0 := { acc with chunksUsed := chunks' }
    let childScanEnd := min boxEnd scanEnd
    let acc1 ←
      if eqFourCC bytes typeOff 'm' 'e' 't' 'a' then
        -- `meta` is a FullBox: 4-byte version/flags header precedes child boxes
        if payloadStart + 4 <= boxEnd then
          walkIsoBoxes bytes (payloadStart + 4) boxEnd childScanEnd limits depth' (limits.maxChunks + 1 - chunks') acc0
        else pure acc0
      else if eqFourCC bytes typeOff 'i' 'p' 'r' 'p' then
        walkIsoBoxes bytes payloadStart boxEnd childScanEnd limits depth' (limits.maxChunks + 1 - chunks') acc0
      else if eqFourCC bytes typeOff 'i' 'p' 'c' 'o' then
        parseIpcoBoxes bytes payloadStart boxEnd childScanEnd limits 1 (limits.maxChunks + 1 - chunks') acc0
      else if eqFourCC bytes typeOff 'p' 'i' 't' 'm' then
        if payloadStart + 6 <= boxEnd then
          let ver := (u8? bytes payloadStart).getD 0
          let pid :=
            if ver == 0 then (be16? bytes (payloadStart + 4)).getD 0
            else if payloadStart + 8 <= boxEnd then (be32? bytes (payloadStart + 4)).getD 0
            else 0
          pure (if pid > 0 then { acc0 with primaryItemId? := some pid } else acc0)
        else pure acc0
      else if eqFourCC bytes typeOff 'i' 'p' 'm' 'a' then
        if payloadStart + 8 <= boxEnd then
          let ver := (u8? bytes payloadStart).getD 0
          let flagsLo := (u8? bytes (payloadStart + 3)).getD 0
          let wideProp := (flagsLo &&& 1) != 0
          let entryCount := min ((be32? bytes (payloadStart + 4)).getD 0) limits.maxChunks
          let assocs := parseIpmaItems bytes (payloadStart + 8) childScanEnd ver wideProp entryCount acc0.ipmaAssocs
          pure { acc0 with ipmaAssocs := assocs }
        else pure acc0
      else
        pure acc0
    if boxEnd >= scanEnd then return acc1
    else walkIsoBoxes bytes boxEnd endPos scanEnd limits (depth' + 1) fuel' acc1

/-- Parse AVIF / HEIF ISOBMFF container header (`ftyp` → `meta` → `iprp` → `ipco` → `ispe`/`irot`/`auxC`). -/
def parseAvif (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  let some (afterFtyp, isAnimBrand) := isAvifFtyp bytes
    | throw (ImageMetaError.malformed "avif" "missing or unsupported AVIF/HEIF ftyp box" (some 0))
  let scanEnd := min bytes.size limits.maxScanBytes
  let acc ← walkIsoBoxes bytes afterFtyp bytes.size scanEnd limits limits.maxBoxDepth (limits.maxChunks + 1) {}
  -- Resolve primary item property associations by concatenating ALL `ipma` entries for `pid` (ISO/IEC 23008-12 §9.3.1)
  let primProps : Array Nat :=
    match acc.primaryItemId? with
    | some pid =>
      acc.ipmaAssocs.foldl (fun out p => if p.1 == pid then out ++ p.2 else out) #[]
    | none => #[]
  let chosenIspe? : Option (Nat × Nat) :=
    if !primProps.isEmpty then
      match acc.ispeList.find? (fun e => primProps.contains e.1) with
      | some (_, w, h) => some (w, h)
      | none => acc.ispeList[0]?.map fun (_, w, h) => (w, h)
    else
      acc.ispeList[0]?.map fun (_, w, h) => (w, h)
  let some (w, h) := chosenIspe?
    | throw (ImageMetaError.malformed "avif" "no ispe (ImageSpatialExtents) box found in AVIF/HEIF meta/iprp/ipco" (some afterFtyp))
  let chosenOri? : Option Orientation :=
    if !primProps.isEmpty then
      (acc.irotList.find? (fun e => primProps.contains e.1)).map (·.2)
    else
      acc.irotList[0]?.map (·.2)
  let chosenBpc? : Option Nat :=
    if !primProps.isEmpty then
      (acc.pixiList.find? (fun e => primProps.contains e.1)).map (·.2)
    else
      acc.pixiList[0]?.map (·.2)
  return {
    format := .avif
    width := w
    height := h
    orientation? := chosenOri?
    bitsPerChannel? := chosenBpc?
    hasAlpha? := some acc.hasAlphaAux
    animated? := some isAnimBrand
  }

/-! ### 8. Format Auto-Detection & Unified Raster Dispatcher -/

/-- Detect raster container format strictly from magic bytes (never file extension). -/
def detectRasterFormat? (bytes : ByteArray) : Option ImageFormat :=
  if isPngSig bytes then some .png
  else if eq2 bytes 0 0xFF 0xD8 then some .jpeg
  else if eq6 bytes 0 0x47 0x49 0x46 0x38 0x37 0x61 || eq6 bytes 0 0x47 0x49 0x46 0x38 0x39 0x61 then some .gif
  else if bytes.size >= 12 && eqFourCC bytes 0 'R' 'I' 'F' 'F' && eqFourCC bytes 8 'W' 'E' 'B' 'P' then some .webp
  else if eq2 bytes 0 0x42 0x4D then some .bmp
  else if (isAvifFtyp bytes).isSome then some .avif
  else if bytes.size >= 4 && le16? bytes 0 == some 0 && (le16? bytes 2 == some 1 || le16? bytes 2 == some 2) then some .ico
  else none

/-- Auto-detect and parse any supported binary raster image header. -/
def parseRaster (bytes : ByteArray) (limits : ParseLimits := {}) : Except ImageMetaError ImageInfo := do
  checkInputSize bytes limits
  if bytes.isEmpty then
    throw (ImageMetaError.truncated "unknown" "empty input" (some 0))
  match detectRasterFormat? bytes with
  | some .png => parsePng bytes limits
  | some .jpeg => parseJpeg bytes limits
  | some .gif => parseGif bytes limits
  | some .webp => parseWebp bytes limits
  | some .bmp => parseBmp bytes limits
  | some .ico => parseIco bytes limits
  | some .avif => parseAvif bytes limits
  | some .svg | none =>
    throw (ImageMetaError.unsupported "unrecognized binary raster image format")

end ImageMeta.Raster
