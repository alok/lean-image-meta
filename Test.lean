/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import ImageMeta

open ImageMeta

private structure TestState where
  passed : Nat := 0
  failed : Nat := 0

private abbrev TestM := StateRefT TestState IO

private def check (name : String) (cond : Bool) (detail : String := "") : TestM Unit := do
  if cond then
    modify fun s => { s with passed := s.passed + 1 }
  else
    let msg := if detail.isEmpty then s!"FAIL: {name}" else s!"FAIL: {name} ({detail})"
    IO.eprintln msg
    modify fun s => { s with failed := s.failed + 1 }

private def checkEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : TestM Unit :=
  check name (actual == expected) s!"expected {repr expected}, got {repr actual}"

private def checkOkEq {α : Type} [BEq α] [Repr α] (name : String)
    (actual : Except String α) (expected : α) : TestM Unit :=
  match actual with
  | .ok v => checkEq name v expected
  | .error e => check name false s!"expected ok {repr expected}, got error '{e}'"

private def checkSvgDims (name : String) (svg : String) (expW expH : Nat)
    (opts : SvgOptions := {}) (limits : ParseLimits := {}) : TestM Unit := do
  match Svg.parseSvg svg opts limits with
  | .ok info =>
    check name
      (info.format == .svg && info.width == expW && info.height == expH &&
       info.displayWidth == expW && info.displayHeight == expH &&
       info.orientation?.isNone && info.hasAlpha?.isNone && info.animated? == some false)
      s!"unexpected info: {repr info} (expected {expW}x{expH})"
  | .error err =>
    check name false s!"unexpected error: {err}"

private def checkSvgErr (name : String) (svg : String) (expectedKind : ErrorKind)
    (opts : SvgOptions := {}) (limits : ParseLimits := {}) : TestM Unit := do
  match Svg.parseSvg svg opts limits with
  | .ok info =>
    check name false s!"expected error[{expectedKind.label}], got {repr info}"
  | .error err =>
    check name (err.kind == expectedKind)
      s!"expected error[{expectedKind.label}], got {err}"

private def testErrorAndLimits : TestM Unit := do
  checkEq "ErrorKind.label unsupported" ErrorKind.unsupported.label "unsupported"
  checkEq "ErrorKind.label malformed" ErrorKind.malformed.label "malformed"
  checkEq "ErrorKind.label truncated" ErrorKind.truncated.label "truncated"
  checkEq "ErrorKind.label limit" ErrorKind.limit.label "limit"
  checkEq "ErrorKind.label io" ErrorKind.io.label "io"

  let e1 := ImageMetaError.malformed "svg" "missing dims" (some 12)
  checkEq "Error ToString formatted" (toString e1) "error[malformed](svg) at byte 12: missing dims"
  let e2 := ImageMetaError.unsupported "unknown magic"
  checkEq "Error ToString unsupported" (toString e2) "error[unsupported]: unknown magic"

  check "ParseLimits.strict < default" (ParseLimits.strict.maxSvgBytes < ParseLimits.default.maxSvgBytes)
  check "ParseLimits.default < permissive" (ParseLimits.default.maxSvgBytes < ParseLimits.permissive.maxSvgBytes)

private def testTypesAndJson : TestM Unit := do
  -- ImageFormat round-trips
  let formats : List ImageFormat := [.png, .jpeg, .gif, .webp, .bmp, .ico, .avif, .svg]
  for fmt in formats do
    checkEq s!"ImageFormat.fromName? {fmt.name}" (ImageFormat.fromName? fmt.name) (some fmt)
    checkOkEq s!"ImageFormat JSON {fmt.name}" (Lean.fromJson? (Lean.toJson fmt)) fmt
  checkEq "ImageFormat.fromName? invalid" (ImageFormat.fromName? "tiff") none
  checkEq "ImageFormat.svg mimeType" ImageFormat.svg.mimeType "image/svg+xml"
  checkEq "ImageFormat.ico mimeType" ImageFormat.ico.mimeType "image/x-icon"

  -- Orientation 1..8 + axis swapping
  let orientations : List Orientation :=
    [.normal, .mirrored, .halfTurn, .flipped, .transpose, .clockwise, .transverse, .anticlockwise]
  for o in orientations do
    checkEq s!"Orientation.fromNat? {o.toNat}" (Orientation.fromNat? o.toNat) (some o)
    checkOkEq s!"Orientation JSON {o.toNat}" (Lean.fromJson? (Lean.toJson o)) o
    checkEq s!"Orientation.swapsAxes {o.toNat}" o.swapsAxes (o.toNat ≥ 5)
  checkEq "Orientation.fromNat? 0" (Orientation.fromNat? 0) none
  checkEq "Orientation.fromNat? 9" (Orientation.fromNat? 9) none

  -- ImageInfo displayWidth / displayHeight with EXIF orientation 6 (clockwise 90)
  let rotated : ImageInfo := {
    format := .jpeg
    width := 800
    height := 600
    orientation? := some .clockwise
    hasAlpha? := some false
    animated? := some false
    bitsPerChannel? := some 8
  }
  checkEq "rotated.displayWidth" rotated.displayWidth 600
  checkEq "rotated.displayHeight" rotated.displayHeight 800

  let normal : ImageInfo := { rotated with orientation? := some .halfTurn }
  checkEq "halfTurn.displayWidth" normal.displayWidth 800
  checkEq "halfTurn.displayHeight" normal.displayHeight 600

  -- Canonical JSON serialization & round-trip
  let j := Lean.toJson rotated
  checkOkEq "ImageInfo JSON format" (j.getObjValAs? String "format") "jpeg"
  checkOkEq "ImageInfo JSON width" (j.getObjValAs? Nat "width") 800
  checkOkEq "ImageInfo JSON height" (j.getObjValAs? Nat "height") 600
  checkOkEq "ImageInfo JSON displayWidth" (j.getObjValAs? Nat "displayWidth") 600
  checkOkEq "ImageInfo JSON displayHeight" (j.getObjValAs? Nat "displayHeight") 800
  checkOkEq "ImageInfo JSON orientation" (j.getObjValAs? Nat "orientation") 6
  checkOkEq "ImageInfo JSON mimeType" (j.getObjValAs? String "mimeType") "image/jpeg"
  checkOkEq "ImageInfo JSON round-trip" (Lean.fromJson? j) rotated

private def testSvgUnitsAndViewBox : TestM Unit := do
  -- All 7 W3C CSS Values 4 absolute units + unitless + scientific notation
  checkEq "unitless 150" (Svg.absolutePixels? "150") (some 150)
  checkEq "unitless +42.6" (Svg.absolutePixels? "  +42.6  ") (some 43)
  checkEq "unitless .5" (Svg.absolutePixels? ".5") (some 1)
  checkEq "unitless 10." (Svg.absolutePixels? "10.") (some 10)
  checkEq "scientific 1.5e2" (Svg.absolutePixels? "1.5e2") (some 150)
  checkEq "scientific 2.5E+1px" (Svg.absolutePixels? "2.5E+1px") (some 25)
  checkEq "scientific 1500e-1px" (Svg.absolutePixels? "1500e-1px") (some 150)
  checkEq "subpixel positive 0.2px" (Svg.absolutePixels? "0.2px") (some 1)
  checkEq "px 200px" (Svg.absolutePixels? "200px") (some 200)
  checkEq "PX uppercase + space" (Svg.absolutePixels? "200 PX") (some 200)
  checkEq "pt 72pt" (Svg.absolutePixels? "72pt") (some 96)
  checkEq "pt 36pt" (Svg.absolutePixels? "36pt") (some 48)
  checkEq "pt 334pt (matplotlib)" (Svg.absolutePixels? "334pt") (some 445)
  checkEq "pt 317pt (matplotlib)" (Svg.absolutePixels? "317pt") (some 423)
  checkEq "pc 6pc" (Svg.absolutePixels? "6pc") (some 96)
  checkEq "pc 3pc" (Svg.absolutePixels? "3pc") (some 48)
  checkEq "in 2in" (Svg.absolutePixels? "2in") (some 192)
  checkEq "in 1.5in" (Svg.absolutePixels? "1.5in") (some 144)
  checkEq "cm 2.54cm" (Svg.absolutePixels? "2.54cm") (some 96)
  checkEq "cm 3.70cm (qrencode)" (Svg.absolutePixels? "3.70cm") (some 140)
  checkEq "mm 25.4mm" (Svg.absolutePixels? "25.4mm") (some 96)
  checkEq "q 101.6q" (Svg.absolutePixels? "101.6q") (some 96)
  checkEq "Q uppercase 101.6Q" (Svg.absolutePixels? "101.6Q") (some 96)

  -- Invalid/relative/negative/zero/overflow CSS lengths
  checkEq "reject empty" (Svg.absolutePixels? "") none
  checkEq "reject spaces" (Svg.absolutePixels? "   ") none
  checkEq "reject 0" (Svg.absolutePixels? "0") none
  checkEq "reject 0px" (Svg.absolutePixels? "0px") none
  checkEq "reject -10px" (Svg.absolutePixels? "-10px") none
  checkEq "reject 100%" (Svg.absolutePixels? "100%") none
  checkEq "reject 2em" (Svg.absolutePixels? "2em") none
  checkEq "reject 1.5rem" (Svg.absolutePixels? "1.5rem") none
  checkEq "reject 50vw" (Svg.absolutePixels? "50vw") none
  checkEq "reject 10vh" (Svg.absolutePixels? "10vh") none
  checkEq "reject 1ex" (Svg.absolutePixels? "1ex") none
  checkEq "reject auto" (Svg.absolutePixels? "auto") none
  checkEq "reject trailing junk" (Svg.absolutePixels? "10px 20px") none
  checkEq "reject huge exponent" (Svg.absolutePixels? "1e999999999px") none
  checkEq "reject underflow exponent" (Svg.absolutePixels? "1e-500px") none
  checkEq "reject > maxDim default" (Svg.absolutePixels? "3000000000px") none
  checkEq "reject > custom maxDim" (Svg.absolutePixels? "101px" 100) none
  checkEq "accept == custom maxDim" (Svg.absolutePixels? "100px" 100) (some 100)

  -- viewBox parsing
  checkEq "viewBox spaces" (Svg.parseViewBox? "0 0 640 480") (some (640, 480))
  checkEq "viewBox commas" (Svg.parseViewBox? "-10, -20, 320, 180") (some (320, 180))
  checkEq "viewBox scientific" (Svg.parseViewBox? "-1e1 0 1.5e2 7.5e1") (some (150, 75))
  checkEq "viewBox reject 3 vals" (Svg.parseViewBox? "0 0 640") none
  checkEq "viewBox reject 5 vals" (Svg.parseViewBox? "0 0 640 480 1") none
  checkEq "viewBox reject zero width" (Svg.parseViewBox? "0 0 0 480") none
  checkEq "viewBox reject neg height" (Svg.parseViewBox? "0 0 640 -10") none
  checkEq "viewBox reject non-numeric" (Svg.parseViewBox? "a b c d") none

private def testSvgParsing : TestM Unit := do
  -- Basic CSS units & unitless
  checkSvgDims "svg px" "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"200px\" height=\"100px\"></svg>" 200 100
  checkSvgDims "svg unitless" "<svg width=\"150\" height=\"75\"></svg>" 150 75
  checkSvgDims "svg pt" "<svg width=\"72pt\" height=\"36pt\"></svg>" 96 48
  checkSvgDims "svg in" "<svg width=\"2in\" height=\"1.5in\"></svg>" 192 144
  checkSvgDims "svg cm/mm" "<svg width=\"2.54cm\" height=\"25.4mm\"></svg>" 96 96
  checkSvgDims "svg pc" "<svg width=\"6pc\" height=\"3pc\"></svg>" 96 48
  checkSvgDims "svg viewBox only" "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 640 480\"></svg>" 640 480
  checkSvgDims "svg pct + viewBox" "<svg width=\"100%\" height=\"100%\" viewBox=\"-10 -20 320 180\"></svg>" 320 180

  -- Lowercase `viewbox`, single quotes, self-closing, namespaced root
  checkSvgDims "svg lowercase viewbox + single quotes" "<svg viewbox='0 0 120 60'/>" 120 60
  checkSvgDims "svg namespaced <svg:svg>" "<svg:svg xmlns:svg=\"http://www.w3.org/2000/svg\" width=\"80\" height=\"40\"/>" 80 40

  -- Proportional scaling from one dimension + viewBox (exact pre-rounding math!)
  checkSvgDims "svg width-only + viewBox exact scaling"
    "<svg width=\"100pt\" viewBox=\"0 0 100 300\"/>" 133 400
  checkSvgDims "svg height-only + viewBox exact scaling"
    "<svg height=\"100pt\" viewBox=\"0 0 300 100\"/>" 400 133

  -- Strict GwernPort mode (`allowViewBoxFallback := false`)
  checkSvgDims "svg strict explicit dims"
    "<svg width=\"200px\" height=\"100px\" viewBox=\"0 0 10 10\"/>" 200 100
    { allowViewBoxFallback := false }
  checkSvgErr "svg strict rejects viewBox-only"
    "<svg viewBox=\"0 0 640 480\"/>" .malformed
    { allowViewBoxFallback := false }
  checkSvgErr "svg strict rejects pct + viewBox"
    "<svg width=\"100%\" height=\"100%\" viewBox=\"0 0 320 180\"/>" .malformed
    { allowViewBoxFallback := false }
  checkSvgErr "svg strict rejects width-only + viewBox"
    "<svg width=\"100px\" viewBox=\"0 0 320 180\"/>" .malformed
    { allowViewBoxFallback := false }

  -- Prolog: XML decl, DOCTYPE with internal subset, comment containing decoy `<svg>`
  let trickyProlog :=
    "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
    "<!DOCTYPE svg PUBLIC \"-//W3C//DTD SVG 1.1//EN\" \"http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd\" [\n" ++
    "  <!-- comment inside DTD with > and <svg width='888' height='888'> -->\n" ++
    "  <!ENTITY decoy \"<svg width='777' height='777'>\">\n" ++
    "]>\n" ++
    "<!-- comment mentioning <svg width=\"999\" height=\"999\"> -->\n" ++
    "<?xml-stylesheet type=\"text/css\" href=\"style.css\"?>\n" ++
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 250\"><rect/></svg>"
  checkSvgDims "svg prolog + DTD subset + comment decoy" trickyProlog 400 250

  -- Multiline Inkscape-style attributes
  let multiline :=
    "<svg\n  xmlns:dc=\"http://purl.org/dc/elements/1.1/\"\n  width=\"256\"\n  height=\"256\"\n  id=\"svg2\">\n</svg>"
  checkSvgDims "svg multiline attributes" multiline 256 256

  -- UTF-8 BOM prefix
  let bomBytes : ByteArray := ByteArray.mk #[0xEF, 0xBB, 0xBF] ++ "<svg width=\"32\" height=\"16\"/>".toUTF8
  check "looksLikeSvg with BOM" (Svg.looksLikeSvg bomBytes)
  match Svg.parseSvgBytes bomBytes with
  | .ok info => check "parseSvgBytes with BOM" (info.width == 32 && info.height == 16)
  | .error err => check "parseSvgBytes with BOM" false (toString err)

  -- Error cases
  checkSvgErr "svg missing dims" "<svg xmlns=\"http://www.w3.org/2000/svg\"><rect/></svg>" .malformed
  checkSvgErr "svg width-only no viewBox" "<svg width=\"100\"/>" .malformed
  checkSvgErr "svg unterminated comment" "<!-- unclosed <svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgErr "svg double-hyphen in comment" "<!-- bad -- comment --><svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgErr "svg unterminated tag" "<svg width=\"10\" height=\"10\"" .malformed
  checkSvgErr "svg unquoted attr" "<svg width=10 height=10/>" .malformed
  checkSvgErr "svg duplicate attr" "<svg width=\"10\" width=\"20\" height=\"30\"/>" .malformed
  checkSvgErr "svg missing space between attrs" "<svg width=\"10\"height=\"20\"/>" .malformed
  checkSvgErr "svg bad xml decl" "<?xml bad=\"1.0\"?><svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgErr "svg uppercase <?XML?>" "<?XML version=\"1.0\"?><svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgErr "svg misordered xml decl" "<?xml encoding=\"UTF-8\" version=\"1.0\"?><svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgErr "svg duplicate version xml decl" "<?xml version=\"1.0\" version=\"1.0\"?><svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgErr "svg xml version 2.0" "<?xml version=\"2.0\"?><svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgErr "svg xml bad standalone" "<?xml version=\"1.0\" standalone=\"maybe\"?><svg width=\"10\" height=\"10\"/>" .malformed
  checkSvgDims "svg valid full xml decl"
    "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\"?><svg width=\"12\" height=\"34\"/>" 12 34
  checkSvgDims "svg tiny viewBox preserves exact aspect ratio"
    "<svg width=\"100\" viewBox=\"0 0 1e-15 2e-15\"/>" 100 200
  checkSvgDims "svg huge viewBox preserves exact aspect ratio"
    "<svg height=\"200\" viewBox=\"0 0 1e200 2e200\"/>" 100 200
  checkSvgErr "non-svg HTML root" "<html><body>hello</body></html>" .unsupported
  check "looksLikeSvg rejects HTML" (!Svg.looksLikeSvg "<html><body>hi</body></html>".toUTF8)
  check "looksLikeSvg rejects <svgfoo>" (!Svg.looksLikeSvg "<svgfoo width=\"10\" height=\"10\"/>".toUTF8)

  -- Invalid UTF-8 & C0 control byte in SVG header must be rejected
  let badUtf8Svg : ByteArray := "<!-- ".toUTF8 ++ ByteArray.mk #[0xFF, 0xFE] ++ " --><svg width=\"10\" height=\"10\"/>".toUTF8
  match Svg.parseSvgBytes badUtf8Svg with
  | .error err => checkEq "parseSvgBytes rejects invalid UTF-8 in header" err.kind .malformed
  | .ok info => check "parseSvgBytes rejects invalid UTF-8 in header" false (reprStr info)

  let badCtrlSvg : ByteArray := "<svg width=\"10\" height=\"10\" id=\"\x01\"/>".toUTF8
  match Svg.parseSvgBytes badCtrlSvg with
  | .error err => checkEq "parseSvgBytes rejects C0 control byte in header" err.kind .malformed
  | .ok info => check "parseSvgBytes rejects C0 control byte in header" false (reprStr info)

  -- DoS defense: 2 MiB SVG comment bomb must be rejected with `.limit`
  let padChunk := String.ofList (List.replicate 4096 'a')
  let mut bomb := ByteArray.empty ++ "<!-- ".toUTF8
  for _ in [0 : 200] do -- ~800 KiB > default 512 KiB maxSvgBytes
    bomb := bomb ++ padChunk.toUTF8
  bomb := bomb ++ " --><svg width=\"10\" height=\"10\"/>".toUTF8
  check "looksLikeSvg false on comment bomb" (!Svg.looksLikeSvg bomb)
  match ImageMeta.inspect bomb with
  | .error err => checkEq "inspect comment bomb returns .limit" err.kind .limit
  | .ok info => check "inspect comment bomb returns .limit" false s!"unexpected ok: {repr info}"

  -- Large valid SVG (> 512 KiB body, short header) MUST succeed!
  let mut largeValid := "<svg width=\"640\" height=\"480\">".toUTF8
  for _ in [0 : 200] do
    largeValid := largeValid ++ padChunk.toUTF8
  largeValid := largeValid ++ "</svg>".toUTF8
  match ImageMeta.inspect largeValid with
  | .ok info => check "inspect large valid SVG succeeds" (info.width == 640 && info.height == 480)
  | .error err => check "inspect large valid SVG succeeds" false (toString err)

  -- Many distinct attributes (verifies O(1) HashSet deduplication, no quadratic blowup)
  let mut manyAttrs := "<svg".toUTF8
  for k in [0 : 2000] do
    manyAttrs := manyAttrs ++ s!" a{k}=\"1\"".toUTF8
  manyAttrs := manyAttrs ++ " width=\"120\" height=\"60\"/>".toUTF8
  match ImageMeta.inspect manyAttrs with
  | .ok info => check "inspect 2000-attr SVG succeeds" (info.width == 120 && info.height == 60)
  | .error err => check "inspect 2000-attr SVG succeeds" false (toString err)

-- ============================================================================
-- Binary Helpers for Self-Contained Integrated 8-Format & DoS Tests
-- ============================================================================

private def u16BE (n : Nat) : ByteArray :=
  ByteArray.mk #[((n >>> 8) &&& 0xFF).toUInt8, (n &&& 0xFF).toUInt8]

private def u16LE (n : Nat) : ByteArray :=
  ByteArray.mk #[(n &&& 0xFF).toUInt8, ((n >>> 8) &&& 0xFF).toUInt8]

private def u24LE (n : Nat) : ByteArray :=
  ByteArray.mk #[(n &&& 0xFF).toUInt8, ((n >>> 8) &&& 0xFF).toUInt8, ((n >>> 16) &&& 0xFF).toUInt8]

private def u32BE (n : Nat) : ByteArray :=
  ByteArray.mk #[
    ((n >>> 24) &&& 0xFF).toUInt8,
    ((n >>> 16) &&& 0xFF).toUInt8,
    ((n >>> 8) &&& 0xFF).toUInt8,
    (n &&& 0xFF).toUInt8
  ]

private def u32LE (n : Nat) : ByteArray :=
  ByteArray.mk #[
    (n &&& 0xFF).toUInt8,
    ((n >>> 8) &&& 0xFF).toUInt8,
    ((n >>> 16) &&& 0xFF).toUInt8,
    ((n >>> 24) &&& 0xFF).toUInt8
  ]

private def u64BE (n : Nat) : ByteArray :=
  u32BE (n >>> 32) ++ u32BE (n &&& 0xFFFFFFFF)

private def mkPngChunk (ctype : String) (payload : ByteArray) : ByteArray :=
  u32BE payload.size ++ ctype.toUTF8 ++ payload ++ ByteArray.mk #[0, 0, 0, 0]

private def mkPng (w h : Nat) (bitDepth colorType : UInt8)
    (extraChunks : ByteArray := ByteArray.empty) : ByteArray :=
  let sig := ByteArray.mk #[0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]
  let ihdrPayload := u32BE w ++ u32BE h ++ ByteArray.mk #[bitDepth, colorType, 0, 0, 0]
  sig ++ mkPngChunk "IHDR" ihdrPayload ++ extraChunks ++
    mkPngChunk "IDAT" ByteArray.empty ++ mkPngChunk "IEND" ByteArray.empty

private def mkJpegSof (marker : UInt8) (w h : Nat) (comps : UInt8 := 3) : ByteArray := Id.run do
  let segLen := 8 + 3 * comps.toNat
  let mut compBytes := ByteArray.empty
  for k in [0 : comps.toNat] do
    compBytes := compBytes ++ ByteArray.mk #[(k + 1).toUInt8, 0x11, 0x00]
  return ByteArray.mk #[0xFF, marker] ++ u16BE segLen ++ ByteArray.mk #[8] ++
    u16BE h ++ u16BE w ++ ByteArray.mk #[comps] ++ compBytes

private def mkExifApp1 (bigEndian : Bool) (orientation : Nat) (nextIfd : Nat := 0) : ByteArray :=
  let enc16 := if bigEndian then u16BE else u16LE
  let enc32 := if bigEndian then u32BE else u32LE
  let byteOrder := if bigEndian then "MM".toUTF8 else "II".toUTF8
  let valField := if bigEndian then u16BE orientation ++ u16BE 0 else u16LE orientation ++ u16LE 0
  let tiff :=
    byteOrder ++ enc16 42 ++ enc32 8 ++
    enc16 1 ++ -- 1 IFD0 entry
    enc16 0x0112 ++ enc16 3 ++ enc32 1 ++ valField ++
    enc32 nextIfd
  let payload := "Exif".toUTF8 ++ ByteArray.mk #[0, 0] ++ tiff
  ByteArray.mk #[0xFF, 0xE1] ++ u16BE (payload.size + 2) ++ payload

private def mkIsoBox (fourcc : String) (body : ByteArray) : ByteArray :=
  u32BE (8 + body.size) ++ fourcc.toUTF8 ++ body

private def mkIsoFullBox (fourcc : String) (version : UInt8) (flags : Nat) (body : ByteArray) : ByteArray :=
  let vf := ByteArray.mk #[version, ((flags >>> 16) &&& 0xFF).toUInt8,
    ((flags >>> 8) &&& 0xFF).toUInt8, (flags &&& 0xFF).toUInt8]
  mkIsoBox fourcc (vf ++ body)

private def testRasterEndToEnd : TestM Unit := do
  -- 1. PNG: RGB, RGBA, Grayscale+tRNS, APNG acTL, truncated 8B
  let pngRgb := mkPng 320 240 8 2
  checkEq "detectFormat PNG" (ImageMeta.detectFormat pngRgb) (some .png)
  match ImageMeta.inspect pngRgb with
  | .ok info =>
    check "inspect PNG RGB"
      (info.format == .png && info.width == 320 && info.height == 240 &&
       info.hasAlpha? == some false && info.animated? == some false &&
       info.bitsPerChannel? == some 8)
  | .error err => check "inspect PNG RGB" false (toString err)

  let pngTrns := mkPng 64 48 8 0 (mkPngChunk "tRNS" (ByteArray.mk #[0, 0]))
  match ImageMeta.inspect pngTrns with
  | .ok info =>
    check "inspect PNG gray+tRNS"
      (info.format == .png && info.width == 64 && info.height == 48 && info.hasAlpha? == some true)
  | .error err => check "inspect PNG gray+tRNS" false (toString err)

  let apng := mkPng 128 96 8 6 (mkPngChunk "acTL" (u32BE 3 ++ u32BE 0))
  match ImageMeta.inspect apng with
  | .ok info =>
    check "inspect APNG acTL"
      (info.format == .png && info.width == 128 && info.height == 96 &&
       info.hasAlpha? == some true && info.animated? == some true && info.frameCount? == some 3)
  | .error err => check "inspect APNG acTL" false (toString err)

  let truncPng := ByteArray.mk #[0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]
  match ImageMeta.inspect truncPng with
  | .error err => check "inspect truncated 8B PNG rejected" (err.kind == .truncated || err.kind == .malformed)
  | .ok info => check "inspect truncated 8B PNG rejected" false (reprStr info)

  -- 2. JPEG: SOF0, SOF2, EXIF II & MM for all orientations 1..8, conflicting SOF, DoS traps
  let jpegSoi := ByteArray.mk #[0xFF, 0xD8]
  let jpegEoi := ByteArray.mk #[0xFF, 0xD9]
  let jpegPlain := jpegSoi ++ mkJpegSof 0xC0 800 600 ++ jpegEoi
  checkEq "detectFormat JPEG" (ImageMeta.detectFormat jpegPlain) (some .jpeg)
  match ImageMeta.inspect jpegPlain with
  | .ok info =>
    check "inspect JPEG SOF0"
      (info.format == .jpeg && info.width == 800 && info.height == 600 &&
       info.displayWidth == 800 && info.displayHeight == 600 &&
       info.orientation?.isNone && info.hasAlpha? == some false && info.animated? == some false)
  | .error err => check "inspect JPEG SOF0" false (toString err)

  for ori in [1, 2, 3, 4, 5, 6, 7, 8] do
    for be in [false, true] do
      let jpg := jpegSoi ++ mkExifApp1 be ori ++ mkJpegSof 0xC2 400 300 ++ jpegEoi
      match ImageMeta.inspect jpg with
      | .ok info =>
        let expectW := if ori ≥ 5 then 300 else 400
        let expectH := if ori ≥ 5 then 400 else 300
        check s!"inspect JPEG EXIF (be={be}, ori={ori})"
          (info.format == .jpeg && info.width == 400 && info.height == 300 &&
           info.orientation?.map Orientation.toNat == some ori &&
           info.displayWidth == expectW && info.displayHeight == expectH)
      | .error err => check s!"inspect JPEG EXIF (be={be}, ori={ori})" false (toString err)

  -- JPEG DoS: self-looping EXIF IFD0 (next_ifd = 8) must parse cleanly without hang
  let jpegCycle := jpegSoi ++ mkExifApp1 false 6 8 ++ mkJpegSof 0xC0 16 16 ++ jpegEoi
  match ImageMeta.inspect jpegCycle with
  | .ok info => check "JPEG EXIF IFD cycle safe" (info.width == 16 && info.height == 16 && info.orientation? == some .clockwise)
  | .error err => check "JPEG EXIF IFD cycle safe" false (toString err)

  -- JPEG DoS: 65,535 IFD entries & 0xFFFF marker skip
  let hugeTiff := "II".toUTF8 ++ u16LE 42 ++ u32LE 8 ++ u16LE 65535 ++ ByteArray.mk (Array.replicate 32 0)
  let hugeApp1Pay := "Exif".toUTF8 ++ ByteArray.mk #[0, 0] ++ hugeTiff
  let jpegHugeIfd := jpegSoi ++ ByteArray.mk #[0xFF, 0xE1] ++ u16BE (hugeApp1Pay.size + 2) ++ hugeApp1Pay ++ jpegEoi
  match ImageMeta.inspect jpegHugeIfd with
  | .error _ => check "JPEG 65535 IFD entries rejected" true
  | .ok info => check "JPEG 65535 IFD entries rejected" false (reprStr info)

  let jpegHugeSkip := ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xE1, 0xFF, 0xFF] ++ ByteArray.mk (Array.replicate 16 0)
  match ImageMeta.inspect jpegHugeSkip with
  | .error _ => check "JPEG 0xFFFF skip rejected" true
  | .ok info => check "JPEG 0xFFFF skip rejected" false (reprStr info)

  -- 3. GIF: GIF87a single-frame & GIF89a animated 2-frame with GCE transparency
  let gif87 := "GIF87a".toUTF8 ++ u16LE 50 ++ u16LE 30 ++ ByteArray.mk #[0x00, 0x00, 0x00, 0x3B]
  checkEq "detectFormat GIF" (ImageMeta.detectFormat gif87) (some .gif)
  match ImageMeta.inspect gif87 with
  | .ok info =>
    check "inspect GIF87a" (info.format == .gif && info.width == 50 && info.height == 30 && info.animated? == some false)
  | .error err => check "inspect GIF87a" false (toString err)

  let gceTrans := ByteArray.mk #[0x21, 0xF9, 0x04, 0x01, 0x0A, 0x00, 0x00, 0x00]
  let imgDesc := ByteArray.mk #[0x2C] ++ u16LE 0 ++ u16LE 0 ++ u16LE 10 ++ u16LE 10 ++ ByteArray.mk #[0x00, 0x02, 0x00]
  let gif89Anim := "GIF89a".toUTF8 ++ u16LE 10 ++ u16LE 10 ++ ByteArray.mk #[0x00, 0x00, 0x00] ++
    gceTrans ++ imgDesc ++ imgDesc ++ ByteArray.mk #[0x3B]
  match ImageMeta.inspect gif89Anim with
  | .ok info =>
    check "inspect GIF89a animated+transparent"
      (info.format == .gif && info.width == 10 && info.height == 10 &&
       info.hasAlpha? == some true && info.animated? == some true && info.frameCount? == some 2)
  | .error err => check "inspect GIF89a animated+transparent" false (toString err)

  -- 4. WebP: VP8 lossy, VP8L lossless+alpha, VP8X extended+animated+24-bit dims
  let vp8Payload := ByteArray.mk #[0x00, 0x00, 0x00, 0x9D, 0x01, 0x2A] ++ u16LE 120 ++ u16LE 80
  let webpVp8 := "RIFF".toUTF8 ++ u32LE (4 + 8 + vp8Payload.size) ++ "WEBP".toUTF8 ++
    "VP8 ".toUTF8 ++ u32LE vp8Payload.size ++ vp8Payload
  checkEq "detectFormat WebP" (ImageMeta.detectFormat webpVp8) (some .webp)
  match ImageMeta.inspect webpVp8 with
  | .ok info =>
    check "inspect WebP VP8"
      (info.format == .webp && info.width == 120 && info.height == 80 &&
       info.hasAlpha? == some false && info.animated? == some false)
  | .error err => check "inspect WebP VP8" false (toString err)

  let vp8lBits : Nat := (99) ||| (49 <<< 14) ||| (1 <<< 28) -- 100x50, alpha=true
  let vp8lPayload := ByteArray.mk #[0x2F] ++ u32LE vp8lBits
  let webpVp8l := "RIFF".toUTF8 ++ u32LE (4 + 8 + vp8lPayload.size) ++ "WEBP".toUTF8 ++
    "VP8L".toUTF8 ++ u32LE vp8lPayload.size ++ vp8lPayload
  match ImageMeta.inspect webpVp8l with
  | .ok info =>
    check "inspect WebP VP8L"
      (info.format == .webp && info.width == 100 && info.height == 50 &&
       info.hasAlpha? == some true && info.animated? == some false)
  | .error err => check "inspect WebP VP8L" false (toString err)

  let vp8xPayload := ByteArray.mk #[0x12, 0x00, 0x00, 0x00] ++ u24LE 19999 ++ u24LE 9999 -- alpha+anim, 20000x10000
  let webpVp8x := "RIFF".toUTF8 ++ u32LE (4 + 8 + vp8xPayload.size) ++ "WEBP".toUTF8 ++
    "VP8X".toUTF8 ++ u32LE vp8xPayload.size ++ vp8xPayload
  match ImageMeta.inspect webpVp8x with
  | .ok info =>
    check "inspect WebP VP8X"
      (info.format == .webp && info.width == 20000 && info.height == 10000 &&
       info.hasAlpha? == some true && info.animated? == some true)
  | .error err => check "inspect WebP VP8X" false (toString err)

  -- 5. BMP: BITMAPCOREHEADER (12B), top-down negative height, 32bpp alpha, INT32_MIN rejected
  let bmpCore := "BM".toUTF8 ++ u32LE 26 ++ u32LE 0 ++ u32LE 26 ++
    u32LE 12 ++ u16LE 32 ++ u16LE 24 ++ u16LE 1 ++ u16LE 24
  checkEq "detectFormat BMP" (ImageMeta.detectFormat bmpCore) (some .bmp)
  match ImageMeta.inspect bmpCore with
  | .ok info => check "inspect BMP COREHEADER" (info.format == .bmp && info.width == 32 && info.height == 24)
  | .error err => check "inspect BMP COREHEADER" false (toString err)

  let neg64 : Nat := 0x100000000 - 64
  let bmpTopDown := "BM".toUTF8 ++ u32LE 54 ++ u32LE 0 ++ u32LE 54 ++
    u32LE 40 ++ u32LE 128 ++ u32LE neg64 ++ u16LE 1 ++ u16LE 32 ++
    u32LE 0 ++ u32LE 0 ++ u32LE 0 ++ u32LE 0 ++ u32LE 0 ++ u32LE 0
  match ImageMeta.inspect bmpTopDown with
  | .ok info =>
    check "inspect BMP top-down 32bpp"
      (info.format == .bmp && info.width == 128 && info.height == 64 && info.hasAlpha? == some true)
  | .error err => check "inspect BMP top-down 32bpp" false (toString err)

  let bmpIntMin := "BM".toUTF8 ++ u32LE 54 ++ u32LE 0 ++ u32LE 54 ++
    u32LE 40 ++ u32LE 128 ++ u32LE 0x80000000 ++ u16LE 1 ++ u16LE 24 ++
    ByteArray.mk (Array.replicate 24 0)
  match ImageMeta.inspect bmpIntMin with
  | .error _ => check "inspect BMP INT32_MIN rejected" true
  | .ok info => check "inspect BMP INT32_MIN rejected" false (reprStr info)

  -- 6. ICO: multi-entry choosing 256x256 (0 byte!) over 32x32
  let icoEntry32 := ByteArray.mk #[32, 32, 0, 0] ++ u16LE 1 ++ u16LE 32 ++ u32LE 16 ++ u32LE 38
  let icoEntry256 := ByteArray.mk #[0, 0, 0, 0] ++ u16LE 1 ++ u16LE 32 ++ u32LE 16 ++ u32LE 54
  let icoBytes := u16LE 0 ++ u16LE 1 ++ u16LE 2 ++ icoEntry32 ++ icoEntry256 ++ ByteArray.mk (Array.replicate 32 0)
  checkEq "detectFormat ICO" (ImageMeta.detectFormat icoBytes) (some .ico)
  match ImageMeta.inspect icoBytes with
  | .ok info =>
    check "inspect ICO 256-as-0 largest entry"
      (info.format == .ico && info.width == 256 && info.height == 256 &&
       info.hasAlpha? == some true && info.frameCount? == some 2)
  | .error err => check "inspect ICO 256-as-0 largest entry" false (toString err)

  -- 7. AVIF (ISOBMFF): multi-ipma primary item + irot(3) + >4MiB trailing box + 100k-box DoS + size=0/2 traps
  let ftypAvif := mkIsoBox "ftyp" ("avif".toUTF8 ++ u32BE 0 ++ "mif1avif".toUTF8)
  let pitm := mkIsoFullBox "pitm" 0 0 (u16BE 1)
  let ispeThumb := mkIsoFullBox "ispe" 0 0 (u32BE 160 ++ u32BE 120)
  let ispeMain := mkIsoFullBox "ispe" 0 0 (u32BE 1920 ++ u32BE 1080)
  let colr := mkIsoBox "colr" ("nclx".toUTF8 ++ ByteArray.mk #[0, 1, 0, 1, 0, 1, 0])
  let irot3 := mkIsoBox "irot" (ByteArray.mk #[3]) -- 270° CCW = 90° CW -> EXIF orientation 6 (clockwise)
  let ipco := mkIsoBox "ipco" (ispeThumb ++ ispeMain ++ colr ++ irot3)
  -- Two separate ipma boxes for item_ID 1 (ISO/IEC 23008-12 §9.3.1 concatenation)
  let ipma1 := mkIsoFullBox "ipma" 0 0 (u32BE 2 ++ u16BE 1 ++ ByteArray.mk #[1, 3] ++ u16BE 2 ++ ByteArray.mk #[1, 1])
  let ipma2 := mkIsoFullBox "ipma" 0 0 (u32BE 1 ++ u16BE 1 ++ ByteArray.mk #[2, 2, 4])
  let iprp := mkIsoBox "iprp" (ipco ++ ipma1 ++ ipma2)
  let metaBox := mkIsoFullBox "meta" 0 0 (pitm ++ iprp)
  let avifMultiIpma := ftypAvif ++ metaBox
  checkEq "detectFormat AVIF" (ImageMeta.detectFormat avifMultiIpma) (some .avif)
  match ImageMeta.inspect avifMultiIpma with
  | .ok info =>
    check "inspect AVIF multi-ipma + irot(3)"
      (info.format == .avif && info.width == 1920 && info.height == 1080 &&
       info.orientation? == some .clockwise && info.displayWidth == 1080 && info.displayHeight == 1920)
  | .error err => check "inspect AVIF multi-ipma + irot(3)" false (toString err)

  -- Valid AVIF with trailing 5 MiB `free` box (larger than default 4 MiB maxScanBytes!)
  let pad1MiB := ByteArray.mk (Array.replicate (1024 * 1024) 0)
  let bigFree := u32BE (8 + 5 * 1024 * 1024) ++ "free".toUTF8 ++
    pad1MiB ++ pad1MiB ++ pad1MiB ++ pad1MiB ++ pad1MiB
  match ImageMeta.inspect (avifMultiIpma ++ bigFree) { limits := ParseLimits.strict } with
  | .ok info =>
    check "inspect AVIF > maxScanBytes trailing free box"
      (info.format == .avif && info.width == 1920 && info.height == 1080 && info.displayWidth == 1080)
  | .error err => check "inspect AVIF > maxScanBytes trailing free box" false (toString err)

  -- AVIF DoS: 100k chained free boxes & invalid size=0 / size=2 traps
  let free8 := u32BE 8 ++ "free".toUTF8
  let mut free100 := ByteArray.empty
  for _ in [0 : 100] do
    free100 := free100 ++ free8
  let mut avifBomb := ftypAvif
  for _ in [0 : 120] do -- 12,000 boxes > default maxChunks (10,000)
    avifBomb := avifBomb ++ free100
  match ImageMeta.inspect avifBomb with
  | .error err => checkEq "AVIF > maxChunks bomb -> limit" err.kind .limit
  | .ok info => check "AVIF > maxChunks bomb -> limit" false (reprStr info)

  let avifSize2 := ftypAvif ++ u32BE 2 ++ "free".toUTF8 ++ ByteArray.mk (Array.replicate 32 0)
  match ImageMeta.inspect avifSize2 with
  | .error _ => check "AVIF size=2 trap rejected" true
  | .ok info => check "AVIF size=2 trap rejected" false (reprStr info)

  -- 64-bit extended size=1 AVIF box
  let extBody := metaBox.extract 8 metaBox.size
  let metaExt := u32BE 1 ++ "meta".toUTF8 ++ u64BE (16 + extBody.size) ++ extBody
  match ImageMeta.inspect (ftypAvif ++ metaExt) with
  | .ok info => check "inspect AVIF 64-bit size=1 box" (info.width == 1920 && info.height == 1080)
  | .error err => check "inspect AVIF 64-bit size=1 box" false (toString err)

private def testTopLevelFacade : TestM Unit := do
  checkEq "detectFormat empty" (ImageMeta.detectFormat ByteArray.empty) none
  checkEq "detectFormat plain text" (ImageMeta.detectFormat "hello world".toUTF8) none
  checkEq "detectFormat SVG" (ImageMeta.detectFormat "<svg width=\"10\" height=\"20\"/>".toUTF8) (some .svg)

  match ImageMeta.inspect ByteArray.empty with
  | .error err => checkEq "inspect empty -> unsupported" err.kind .unsupported
  | .ok info => check "inspect empty -> unsupported" false (reprStr info)

  match ImageMeta.inspect "just plain text".toUTF8 with
  | .error err => checkEq "inspect plain text -> unsupported" err.kind .unsupported
  | .ok info => check "inspect plain text -> unsupported" false (reprStr info)

  let tinyLimits : ParseLimits := { ParseLimits.default with maxInputBytes := 10 }
  match ImageMeta.inspect "<svg width=\"10\" height=\"20\"/>".toUTF8 { limits := tinyLimits } with
  | .error err => checkEq "inspect maxInputBytes -> limit" err.kind .limit
  | .ok info => check "inspect maxInputBytes -> limit" false (reprStr info)

  match ImageMeta.inspectSvg "<svg width=\"50\" height=\"25\"/>" with
  | .ok info => check "inspectSvg ok" (info.width == 50 && info.height == 25)
  | .error err => check "inspectSvg ok" false (toString err)

def main : IO UInt32 := do
  let (_, st) ← (do
    testErrorAndLimits
    testTypesAndJson
    testSvgUnitsAndViewBox
    testSvgParsing
    testRasterEndToEnd
    testTopLevelFacade
  ).run {}
  IO.println s!"imageMetaTest: {st.passed} passed, {st.failed} failed"
  return if st.failed == 0 then 0 else 1
