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
    testTopLevelFacade
  ).run {}
  IO.println s!"imageMetaTest: {st.passed} passed, {st.failed} failed"
  return if st.failed == 0 then 0 else 1
