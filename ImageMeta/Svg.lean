/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Data.HashSet.Basic
import ImageMeta.Error
import ImageMeta.Types

namespace ImageMeta.Svg

/-- Exact positive rational number `num / den` (`num > 0`, `den > 0`). -/
private structure PosRat where
  num : Nat
  den : Nat
  deriving Repr, BEq

namespace PosRat

private def normalize (num den : Nat) : Option PosRat :=
  if num == 0 || den == 0 then
    none
  else
    let g := Nat.gcd num den
    some { num := num / g, den := den / g }

private def mul (a b : PosRat) : PosRat :=
  let n := a.num * b.num
  let d := a.den * b.den
  let g := Nat.gcd n d
  { num := n / g, den := d / g }

private def div (a b : PosRat) : PosRat :=
  let n := a.num * b.den
  let d := a.den * b.num
  let g := Nat.gcd n d
  { num := n / g, den := d / g }

/-- Round a positive rational half-up to a positive integer (`>= 1`), rejecting `> maxDim`. -/
private def roundPos? (r : PosRat) (maxDim : Nat) : Option Nat :=
  if r.num == 0 || r.den == 0 then
    none
  else
    let rounded := (2 * r.num + r.den) / (2 * r.den)
    let clamped := if rounded == 0 then 1 else rounded
    if clamped > maxDim then none else some clamped

end PosRat

private def isAsciiSpaceByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

private def isAsciiSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isAsciiLetterByte (b : UInt8) : Bool :=
  (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A)

private def isAsciiDigitByte (b : UInt8) : Bool :=
  0x30 ≤ b && b ≤ 0x39

private def isXmlNameStartByte (b : UInt8) : Bool :=
  isAsciiLetterByte b || b == 0x5F || b == 0x3A || b ≥ 0x80 -- A-Z a-z _ : or UTF-8 lead

private def isXmlNameCharByte (b : UInt8) : Bool :=
  isXmlNameStartByte b || isAsciiDigitByte b || b == 0x2D || b == 0x2E -- 0-9 - .

private def isIllegalXmlControlByte (b : UInt8) : Bool :=
  b < 0x20 && !isAsciiSpaceByte b

private def asciiLowerByte (b : UInt8) : UInt8 :=
  if 0x41 ≤ b && b ≤ 0x5A then b + 32 else b

private def asciiLowerString (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def natPow10 (k : Nat) : Nat :=
  Nat.pow 10 k

/-- Parsed decimal/scientific real number syntax: `(isNeg, isZero, sigDigits, exp10)`.
    `sigDigits` has no leading or trailing zeros (empty iff `isZero`). -/
private structure ParsedNumber where
  isNeg : Bool
  isZero : Bool
  sigDigits : Array Nat
  exp10 : Int
  deriving Repr

/-- Parse a decimal or scientific-notation number from a char list (no leading/trailing spaces).
    All loops are structurally bounded by `cs.length` (100% total, O(n) time/space). -/
private def parseNumberChars? (cs : List Char) : Option ParsedNumber := Id.run do
  let mut rest := cs
  let mut isNeg := false
  match rest with
  | '+' :: tl => rest := tl
  | '-' :: tl =>
    isNeg := true
    rest := tl
  | _ => pure ()

  let mut intDigits : Array Nat := #[]
  let mut fracDigits : Array Nat := #[]
  let mut sawDot := false
  let mut sawExp := false

  -- Bounded scan over integer and optional fractional digits
  for _ in [0 : cs.length + 1] do
    match rest with
    | c :: tl =>
      if isAsciiDigit c then
        let d := c.toNat - '0'.toNat
        if sawDot then
          fracDigits := fracDigits.push d
        else
          intDigits := intDigits.push d
        rest := tl
      else if c == '.' && !sawDot then
        sawDot := true
        rest := tl
      else if c == 'e' || c == 'E' then
        sawExp := true
        rest := tl
        break
      else
        return none
    | [] => break

  if intDigits.isEmpty && fracDigits.isEmpty then
    return none

  -- Optional exponent `[+-]?\d+`
  let mut expVal : Int := 0
  if sawExp then
    let mut expNeg := false
    match rest with
    | '+' :: tl => rest := tl
    | '-' :: tl =>
      expNeg := true
      rest := tl
    | _ => pure ()
    let mut expCount : Nat := 0
    let mut expMag : Nat := 0
    for c in rest do
      if !isAsciiDigit c then
        return none
      expCount := expCount + 1
      if expMag < 100000 then
        expMag := expMag * 10 + (c.toNat - '0'.toNat)
    if expCount == 0 then
      return none
    expVal := if expNeg then -Int.ofNat expMag else Int.ofNat expMag
  else
    if !rest.isEmpty then
      return none

  -- Combine integer and fractional digits, stripping leading zeros
  let mut rawDigits : Array Nat := #[]
  let mut leadingZero := true
  let mut fracShift : Int := 0
  for d in intDigits do
    if leadingZero then
      if d != 0 then
        leadingZero := false
        rawDigits := rawDigits.push d
    else
      rawDigits := rawDigits.push d
  for d in fracDigits do
    fracShift := fracShift - 1
    if leadingZero then
      if d != 0 then
        leadingZero := false
        rawDigits := rawDigits.push d
    else
      rawDigits := rawDigits.push d

  if rawDigits.isEmpty then
    return some { isNeg, isZero := true, sigDigits := #[], exp10 := 0 }

  -- Strip trailing zeros while adjusting exponent
  let mut endIdx := rawDigits.size
  let mut trimmedZeros : Nat := 0
  for _ in [0 : rawDigits.size] do
    if endIdx > 0 && rawDigits[endIdx - 1]! == 0 then
      endIdx := endIdx - 1
      trimmedZeros := trimmedZeros + 1
    else
      break

  let mut sig : Array Nat := rawDigits.extract 0 endIdx
  let mut exp10 : Int := expVal + fracShift + Int.ofNat trimmedZeros

  -- Cap significant digits to 40 (with a sticky trailing digit 1 if truncated non-zero tail)
  -- to guarantee bounded O(1) arbitrary-precision arithmetic.
  if sig.size > 40 then
    let dropped := sig.size - 40
    let mut kept := sig.extract 0 40
    kept := kept.push 1
    sig := kept
    exp10 := exp10 + Int.ofNat (dropped - 1)

  return some { isNeg, isZero := false, sigDigits := sig, exp10 }

/-- Validate that a string is a finite signed real number (for `viewBox` `minX`/`minY`). -/
private def isValidFiniteNumber (s : String) : Bool :=
  match parseNumberChars? s.toList with
  | none => false
  | some n =>
    if n.isZero then true
    else
      let order : Int := Int.ofNat (n.sigDigits.size - 1) + n.exp10
      order ≤ 308

/-- Exact positive scientific decimal `mantissa * 10^exp10` (`mantissa > 0`, IEEE 754 finite order). -/
private structure PosSci where
  mantissa : Nat
  sigLen : Nat
  exp10 : Int
  deriving Repr

private def natDecimalDigits (n : Nat) : Nat :=
  (Nat.toDigits 10 n).length

/-- Convert a parsed strictly positive number into a `PosSci` within IEEE 754 finite range. -/
private def parsedNumberToPosSci? (n : ParsedNumber) : Option PosSci := Id.run do
  if n.isNeg || n.isZero || n.sigDigits.isEmpty then
    return none
  let order : Int := Int.ofNat (n.sigDigits.size - 1) + n.exp10
  if order < -308 || order > 308 then
    return none
  let mut mantissa : Nat := 0
  for d in n.sigDigits do
    mantissa := mantissa * 10 + d
  if mantissa == 0 then
    return none
  return some { mantissa, sigLen := n.sigDigits.size, exp10 := n.exp10 }

/-- Convert a `PosSci` to a bounded `PosRat`, rejecting values guaranteed to exceed `maxDim`. -/
private def posSciToPosRat? (s : PosSci) (maxOrder : Int := 14) : Option PosRat :=
  let order : Int := Int.ofNat (s.sigLen - 1) + s.exp10
  if order > maxOrder then
    none
  else if order < -12 then
    some { num := 1, den := natPow10 15 }
  else if s.exp10 ≥ 0 then
    PosRat.normalize (s.mantissa * natPow10 s.exp10.toNat) 1
  else
    let k := (-s.exp10).toNat
    if k > 56 then
      some { num := 1, den := natPow10 15 }
    else
      PosRat.normalize s.mantissa (natPow10 k)

/-- Scale a positive rational dimension `base` by the exact ratio `numSci / denSci`,
    cancelling shared decimal exponents before forming powers of 10 (preserves tiny `viewBox` ratios
    like `1e-15 : 2e-15` without underflow or overflow). -/
private def scaleBySciRatio? (base : PosRat) (numSci denSci : PosSci) (maxOrder : Int := 14) :
    Option PosRat :=
  let rawNum := base.num * numSci.mantissa
  let rawDen := base.den * denSci.mantissa
  let g := Nat.gcd rawNum rawDen
  let num := rawNum / g
  let den := rawDen / g
  let relExp : Int := numSci.exp10 - denSci.exp10
  let approxOrder : Int := Int.ofNat (natDecimalDigits num) - Int.ofNat (natDecimalDigits den) + relExp
  if approxOrder > maxOrder + 2 then
    none
  else if approxOrder < -14 then
    some { num := 1, den := natPow10 15 }
  else if relExp ≥ 0 then
    PosRat.normalize (num * natPow10 relExp.toNat) den
  else
    PosRat.normalize num (den * natPow10 (-relExp).toNat)

/-- Convert a parsed strictly positive number into a `PosRat`, respecting IEEE 754 finiteness
    and rejecting values guaranteed to exceed `maxDim` (with headroom for CSS unit factors). -/
private def parsedNumberToPosRat? (n : ParsedNumber) (maxOrder : Int := 14) : Option PosRat := do
  let sci ← parsedNumberToPosSci? n
  posSciToPosRat? sci maxOrder

/-- Exact W3C CSS Values 4 (96 DPI) rational factor converting unit to CSS pixels. -/
private def cssUnitFactor? (unitLower : String) : Option PosRat :=
  match unitLower with
  | "" | "px" => some { num := 1, den := 1 }
  | "pt" => some { num := 4, den := 3 }       -- 96 / 72
  | "pc" => some { num := 16, den := 1 }      -- 96 / 6
  | "in" => some { num := 96, den := 1 }      -- 96 / 1
  | "cm" => some { num := 4800, den := 127 }  -- 96 / 2.54
  | "mm" => some { num := 480, den := 127 }   -- 96 / 25.4
  | "q"  => some { num := 120, den := 127 }   -- 96 / 101.6
  | _ => none

/-- Split a trimmed CSS length into `(numberChars, lowerUnit)` matching
    `^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*([a-zA-Z%]*)\s*$`. -/
private def splitCssLength? (raw : String) : Option (List Char × String) := Id.run do
  let cs := (raw.trimAscii).copy.toList
  if cs.isEmpty then
    return none

  let maxSteps := cs.length + 1
  let mut rest := cs
  let mut numAcc : Array Char := #[]

  -- Optional sign
  match rest with
  | '+' :: tl =>
    numAcc := numAcc.push '+'
    rest := tl
  | '-' :: tl =>
    numAcc := numAcc.push '-'
    rest := tl
  | _ => pure ()

  -- Digits and optional single decimal point
  let mut sawDigit := false
  let mut sawDot := false
  for _ in [0 : maxSteps] do
    match rest with
    | c :: tl =>
      if isAsciiDigit c then
        sawDigit := true
        numAcc := numAcc.push c
        rest := tl
      else if c == '.' && !sawDot then
        sawDot := true
        numAcc := numAcc.push c
        rest := tl
      else
        break
    | [] => break

  if !sawDigit then
    return none

  -- Optional scientific exponent ONLY when `e`/`E` is followed by `[+-]?\d` (distinguishes `1em` from `1e2`)
  match rest with
  | e :: tl =>
    if e == 'e' || e == 'E' then
      let hasExpDigits := match tl with
        | '+' :: d :: _ => isAsciiDigit d
        | '-' :: d :: _ => isAsciiDigit d
        | d :: _ => isAsciiDigit d
        | _ => false
      if hasExpDigits then
        numAcc := numAcc.push e
        rest := tl
        match rest with
        | '+' :: tl2 =>
          numAcc := numAcc.push '+'
          rest := tl2
        | '-' :: tl2 =>
          numAcc := numAcc.push '-'
          rest := tl2
        | _ => pure ()
        for _ in [0 : maxSteps] do
          match rest with
          | d :: tl2 =>
            if isAsciiDigit d then
              numAcc := numAcc.push d
              rest := tl2
            else
              break
          | [] => break
  | [] => pure ()

  -- Skip optional whitespace between number and unit
  for _ in [0 : maxSteps] do
    match rest with
    | c :: tl =>
      if isAsciiSpaceChar c then
        rest := tl
      else
        break
    | [] => break

  -- Remaining chars must be `[a-zA-Z%]*`
  let mut unitAcc : Array Char := #[]
  for c in rest do
    if ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '%' then
      unitAcc := unitAcc.push c
    else
      return none

  return some (numAcc.toList, asciiLowerString (String.ofList unitAcc.toList))

/-- Parse a CSS absolute length into exact positive rational CSS pixels. -/
private def absolutePixelsRat? (raw : String) : Option PosRat := do
  let (numChars, unitLower) ← splitCssLength? raw
  let factor ← cssUnitFactor? unitLower
  let parsed ← parseNumberChars? numChars
  let val ← parsedNumberToPosRat? parsed
  return PosRat.mul val factor

/-- Exact W3C CSS Values 4 absolute-length conversion (`px`, `pt`, `pc`, `in`, `cm`, `mm`, `q`)
    rounded half-up to nearest positive CSS pixel. -/
def absolutePixels? (raw : String) (maxDim : Nat := 2_147_483_647) : Option Nat := do
  let r ← absolutePixelsRat? raw
  PosRat.roundPos? r maxDim

/-- Split a `viewBox` string on runs of ASCII whitespace and commas. -/
private def splitViewBoxTokens (raw : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : Array Char := #[]
  for c in raw.toList do
    if isAsciiSpaceChar c || c == ',' then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.toList)
        cur := #[]
    else
      cur := cur.push c
  if !cur.isEmpty then
    out := out.push (String.ofList cur.toList)
  return out

/-- Parse SVG `viewBox` (`minX minY width height`) into exact positive scientific `(width, height)`. -/
private def parseViewBoxSci? (raw : String) : Option (PosSci × PosSci) := do
  let parts := splitViewBoxTokens raw
  if parts.size != 4 then
    none
  else
    let minX := parts[0]!
    let minY := parts[1]!
    let wStr := parts[2]!
    let hStr := parts[3]!
    if !isValidFiniteNumber minX || !isValidFiniteNumber minY then
      none
    else
      let wParsed ← parseNumberChars? wStr.toList
      let hParsed ← parseNumberChars? hStr.toList
      let wSci ← parsedNumberToPosSci? wParsed
      let hSci ← parsedNumberToPosSci? hParsed
      return (wSci, hSci)

/-- Parse SVG `viewBox` (`minX minY width height`) into positive integer `(width, height)`. -/
def parseViewBox? (raw : String) (maxDim : Nat := 2_147_483_647) : Option (Nat × Nat) := do
  let (wSci, hSci) ← parseViewBoxSci? raw
  let wRat ← posSciToPosRat? wSci
  let hRat ← posSciToPosRat? hSci
  let w ← PosRat.roundPos? wRat maxDim
  let h ← PosRat.roundPos? hRat maxDim
  return (w, h)

-- ============================================================================
-- Total Byte-Bounded SVG Prolog & Root `<svg>` Start-Tag Scanner
-- ============================================================================

private def hasPrefixCaseInsensitiveAt (bytes : ByteArray) (pos limit : Nat) (patLower : ByteArray) : Bool :=
  if pos + patLower.size > limit then
    false
  else
    Id.run do
      for k in [0 : patLower.size] do
        if asciiLowerByte (bytes.get! (pos + k)) != patLower.get! k then
          return false
      return true

private def skipSpaces (bytes : ByteArray) (start limit : Nat) : Nat := Id.run do
  let mut i := start
  for _ in [0 : limit - start] do
    if i < limit && isAsciiSpaceByte (bytes.get! i) then
      i := i + 1
    else
      break
  return i

/-- Skip UTF-8 BOM (`EF BB BF`) if present at index 0. -/
private def skipBom (bytes : ByteArray) (limit : Nat) : Nat :=
  if limit ≥ 3 && bytes.get! 0 == 0xEF && bytes.get! 1 == 0xBB && bytes.get! 2 == 0xBF then
    3
  else
    0

/-- Check whether trimmed bytes (after optional UTF-8 BOM + ASCII whitespace within `maxSvgBytes`)
    start with `'<'` (`0x3C`). Used by `ImageMeta.inspect` to decide whether to run SVG parsing. -/
def startsWithAngleBracket (bytes : ByteArray) (limits : ParseLimits := {}) : Bool :=
  let limit := min bytes.size limits.maxSvgBytes
  let i := skipSpaces bytes (skipBom bytes limit) limit
  i < limit && bytes.get! i == 0x3C

private def limitOrMalformed (limit totalSize : Nat) (msg : String) (off : Nat) : ImageMetaError :=
  if limit < totalSize then
    ImageMetaError.limit s!"SVG header exceeds maxSvgBytes ({limit})" (some limit)
  else
    ImageMetaError.malformed "svg" msg (some off)

/-- Validate that `bytes[lo..hi)` is valid UTF-8 and contains no illegal XML 1.0 C0 controls. -/
private def validateXmlHeaderUtf8 (bytes : ByteArray) (lo hi : Nat) : Except ImageMetaError Unit := do
  let sub := bytes.extract lo hi
  if !ByteArray.validateUTF8 sub then
    throw (ImageMetaError.malformed "svg" "invalid UTF-8 byte sequence in SVG header" (some lo))
  for idx in [0 : sub.size] do
    let b := sub.get! idx
    if isIllegalXmlControlByte b then
      throw (ImageMetaError.malformed "svg" s!"illegal XML control byte 0x{Nat.toDigits 16 b.toNat |> String.ofList} in SVG header" (some (lo + idx)))

private def sliceUtf8Strict (bytes : ByteArray) (lo hi : Nat) : Except ImageMetaError String :=
  match String.fromUTF8? (bytes.extract lo hi) with
  | some s => .ok s
  | none => .error (ImageMetaError.malformed "svg" "invalid UTF-8 byte sequence in SVG header" (some lo))

/-- Scan forward from `start` until `?>` is found, returning index right after `>`. -/
private def scanUntilPiEnd (bytes : ByteArray) (start limit : Nat) : Option Nat := Id.run do
  if start + 1 ≥ limit then
    return none
  let mut i := start
  for _ in [0 : limit - start] do
    if i + 1 < limit then
      if bytes.get! i == 0x3F && bytes.get! (i + 1) == 0x3E then
        return some (i + 2)
      i := i + 1
    else
      break
  return none

/-- Scan XML comment body starting right after `<!--`, enforcing XML 1.0 §2.5 (no `--` before `-->`).
    Returns `.ok nextIdx` (right after `-->`), `.error true` on `--` syntax error, or `.error false` on EOF/limit. -/
private def scanUntilCommentEnd (bytes : ByteArray) (start limit : Nat) : Except Bool Nat := Id.run do
  if start + 2 ≥ limit then
    return .error false
  let mut i := start
  for _ in [0 : limit - start] do
    if i + 2 < limit then
      if bytes.get! i == 0x2D && bytes.get! (i + 1) == 0x2D then
        if bytes.get! (i + 2) == 0x3E then
          return .ok (i + 3)
        else
          return .error true -- illegal `--` inside XML comment
      i := i + 1
    else
      break
  return .error false

/-- XML 1.0 §2.8 `[26] VersionNum ::= '1.' [0-9]+`. -/
private def isValidXmlVersion (s : String) : Bool :=
  match s.toList with
  | '1' :: '.' :: d :: rest => isAsciiDigit d && rest.all isAsciiDigit
  | _ => false

/-- XML 1.0 §4.3.3 `[81] EncName ::= [A-Za-z] ([A-Za-z0-9._] | '-')*`. -/
private def isValidXmlEncoding (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
    (('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')) &&
      rest.all fun ch =>
        ('A' ≤ ch && ch ≤ 'Z') || ('a' ≤ ch && ch ≤ 'z') || isAsciiDigit ch ||
        ch == '.' || ch == '_' || ch == '-'
  | [] => false

/-- Validate an `<?xml ...?>` declaration body strictly per XML 1.0 §2.8 `[23]`:
    mandatory `version="1.[0-9]+"` first, optional `encoding`, optional `standalone="yes"|"no"`,
    strictly ordered and non-duplicated. -/
private def validateXmlDeclBody (bytes : ByteArray) (lo hi : Nat) : Bool := Id.run do
  -- Whitespace is mandatory between `<?xml` and `version`
  if lo ≥ hi || !isAsciiSpaceByte (bytes.get! lo) then
    return false
  let mut i := skipSpaces bytes lo hi
  -- stage: 0 = expecting `version`, 1 = after `version`, 2 = after `encoding`, 3 = after `standalone`
  let mut stage : Nat := 0
  for _ in [0 : hi - lo + 1] do
    if i ≥ hi then
      return stage ≥ 1
    let nameStart := i
    for _ in [0 : hi - i] do
      if i < hi && (isAsciiLetterByte (bytes.get! i) || bytes.get! i == 0x5F || bytes.get! i == 0x2D) then
        i := i + 1
      else
        break
    if i == nameStart then
      return false
    let attrName := match String.fromUTF8? (bytes.extract nameStart i) with
      | some s => s
      | none => ""
    i := skipSpaces bytes i hi
    if i ≥ hi || bytes.get! i != 0x3D then -- '='
      return false
    i := skipSpaces bytes (i + 1) hi
    if i ≥ hi then
      return false
    let q := bytes.get! i
    if q != 0x22 && q != 0x27 then
      return false
    i := i + 1
    let valStart := i
    for _ in [0 : hi - i] do
      if i < hi && bytes.get! i != q then
        i := i + 1
      else
        break
    if i ≥ hi || i == valStart then
      return false
    let attrVal := match String.fromUTF8? (bytes.extract valStart i) with
      | some s => s
      | none => ""
    i := i + 1 -- consume closing quote
    if attrName == "version" then
      if stage != 0 || !isValidXmlVersion attrVal then
        return false
      stage := 1
    else if attrName == "encoding" then
      if stage != 1 || !isValidXmlEncoding attrVal then
        return false
      stage := 2
    else if attrName == "standalone" then
      if (stage != 1 && stage != 2) || (attrVal != "yes" && attrVal != "no") then
        return false
      stage := 3
    else
      return false
    -- Require whitespace if another pseudo-attribute follows
    let nextI := skipSpaces bytes i hi
    if nextI < hi && nextI == i then
      return false
    i := nextI
  return stage ≥ 1

/-- Skip a `<!DOCTYPE ...>` declaration (validating root name, optional PUBLIC/SYSTEM literals,
    and optional internal subset `[...]`) without expanding any entities.
    Returns `.ok nextIdx`, `.error true` on malformed syntax, or `.error false` on EOF/limit. -/
private def skipDoctype (bytes : ByteArray) (start limit : Nat) : Except Bool Nat := Id.run do
  let mut i := skipSpaces bytes start limit
  if i ≥ limit then
    return .error false

  -- 1. Root element name (mandatory)
  if !isXmlNameStartByte (bytes.get! i) then
    return .error true
  for _ in [0 : limit - i] do
    if i < limit && isXmlNameCharByte (bytes.get! i) then
      i := i + 1
    else
      break
  if i ≥ limit then
    return .error false

  -- Must see whitespace, '[', or '>' immediately after DOCTYPE name
  let afterName := bytes.get! i
  if !(isAsciiSpaceByte afterName || afterName == 0x5B || afterName == 0x3E) then
    return .error true
  i := skipSpaces bytes i limit
  if i ≥ limit then
    return .error false

  -- 2. Optional ExternalID: `PUBLIC "..." "..."` or `SYSTEM "..."`
  let pubPat := "public".toUTF8
  let sysPat := "system".toUTF8
  if hasPrefixCaseInsensitiveAt bytes i limit pubPat &&
      i + 6 < limit && isAsciiSpaceByte (bytes.get! (i + 6)) then
    -- PUBLIC requires 2 quoted literals
    i := skipSpaces bytes (i + 6) limit
    for _ in [0 : 2] do
      if i ≥ limit then return .error false
      let q := bytes.get! i
      if q != 0x22 && q != 0x27 then return .error true
      i := i + 1
      for _ in [0 : limit - i] do
        if i < limit && bytes.get! i != q then
          i := i + 1
        else
          break
      if i ≥ limit then return .error false
      i := i + 1 -- consume closing quote
      let nextI := skipSpaces bytes i limit
      -- Require space between the two literals
      if nextI == i && i < limit && bytes.get! i != 0x3E && bytes.get! i != 0x5B then
        return .error true
      i := nextI
  else if hasPrefixCaseInsensitiveAt bytes i limit sysPat &&
      i + 6 < limit && isAsciiSpaceByte (bytes.get! (i + 6)) then
    -- SYSTEM requires 1 quoted literal
    i := skipSpaces bytes (i + 6) limit
    if i ≥ limit then return .error false
    let q := bytes.get! i
    if q != 0x22 && q != 0x27 then return .error true
    i := i + 1
    for _ in [0 : limit - i] do
      if i < limit && bytes.get! i != q then
        i := i + 1
      else
        break
    if i ≥ limit then return .error false
    i := skipSpaces bytes (i + 1) limit

  if i ≥ limit then
    return .error false

  -- 3. Optional internal subset `[...]`
  if bytes.get! i == 0x5B then
    i := i + 1
    let mut bracketDepth : Nat := 1
    let mut inQuote : UInt8 := 0
    for _ in [0 : limit - i + 1] do
      if bracketDepth == 0 then
        break
      if i ≥ limit then
        return .error false
      let b := bytes.get! i
      if inQuote != 0 then
        if b == inQuote then
          inQuote := 0
        i := i + 1
      else
        if b == 0x22 || b == 0x27 then
          inQuote := b
          i := i + 1
        else if b == 0x3C && i + 3 < limit &&
            bytes.get! (i + 1) == 0x21 && bytes.get! (i + 2) == 0x2D && bytes.get! (i + 3) == 0x2D then
          match scanUntilCommentEnd bytes (i + 4) limit with
          | .ok next => i := next
          | .error isSyntax => return .error isSyntax
        else if b == 0x3C && i + 1 < limit && bytes.get! (i + 1) == 0x3F then
          match scanUntilPiEnd bytes (i + 2) limit with
          | some next => i := next
          | none => return .error false
        else if b == 0x5B then
          bracketDepth := bracketDepth + 1
          i := i + 1
        else if b == 0x5D then
          bracketDepth := bracketDepth - 1
          i := i + 1
        else
          i := i + 1
    if bracketDepth != 0 then
      return .error false
    i := skipSpaces bytes i limit

  if i ≥ limit then
    return .error false
  if bytes.get! i == 0x3E then
    return .ok (i + 1)
  else
    return .error true

/-- Check whether an XML element name has local name `"svg"` (case-insensitive) and valid prefix syntax. -/
private def isSvgTagName (tagName : String) : Bool :=
  if tagName.isEmpty then
    false
  else
    match tagName.splitOn ":" with
    | [localName] => asciiLowerString localName == "svg"
    | [pfx, localName] => !pfx.isEmpty && asciiLowerString localName == "svg"
    | _ => false

/-- Locate the root `<svg` open tag in `bytes[0..limit)`, returning the byte index immediately
    after the `<svg` (or `<prefix:svg`) tag name. -/
private def findSvgTagAfterName (bytes : ByteArray) (limits : ParseLimits) :
    Except ImageMetaError Nat := Id.run do
  let total := bytes.size
  let limit := min total limits.maxSvgBytes
  let bomEnd := skipBom bytes limit
  let mut i := bomEnd
  let mut sawAnyMarkup := false

  let doctypePat := "<!doctype".toUTF8
  for _ in [0 : limit + 1] do
    i := skipSpaces bytes i limit
    if i ≥ limit then
      return .error (limitOrMalformed limit total "unexpected end of input before root <svg> element" i)
    if bytes.get! i != 0x3C then -- '<'
      return .error (ImageMetaError.malformed "svg" "expected '<' in XML prolog" (some i))

    -- Check `<?` (XML declaration / processing instruction)
    if i + 1 < limit && bytes.get! (i + 1) == 0x3F then
      let targetStart := i + 2
      let mut tEnd := targetStart
      for _ in [0 : limit - targetStart] do
        if tEnd < limit && isXmlNameCharByte (bytes.get! tEnd) then
          tEnd := tEnd + 1
        else
          break
      if tEnd == targetStart then
        return .error (ImageMetaError.malformed "svg" "empty processing instruction target" (some i))
      match scanUntilPiEnd bytes tEnd limit with
      | none => return .error (limitOrMalformed limit total "unterminated processing instruction" i)
      | some next =>
        let targetName ←
          match sliceUtf8Strict bytes targetStart tEnd with
          | .ok s => pure s
          | .error err => return .error err
        if asciiLowerString targetName == "xml" then
          -- XML 1.0 §2.6 & §2.8: only exact lowercase `<?xml` at byte 0 (after BOM) is allowed
          if targetName != "xml" || sawAnyMarkup || i != bomEnd ||
              !validateXmlDeclBody bytes tEnd (next - 2) then
            return .error (ImageMetaError.malformed "svg" "malformed XML declaration" (some i))
        sawAnyMarkup := true
        i := next
    -- Check `<!--` (XML comment)
    else if i + 3 < limit && bytes.get! (i + 1) == 0x21 &&
        bytes.get! (i + 2) == 0x2D && bytes.get! (i + 3) == 0x2D then
      match scanUntilCommentEnd bytes (i + 4) limit with
      | .ok next =>
        sawAnyMarkup := true
        i := next
      | .error true =>
        return .error (ImageMetaError.malformed "svg" "illegal '--' inside XML comment" (some i))
      | .error false =>
        return .error (limitOrMalformed limit total "unterminated XML comment" i)
    -- Check `<!DOCTYPE` (must be followed by ASCII whitespace)
    else if hasPrefixCaseInsensitiveAt bytes i limit doctypePat &&
        (i + doctypePat.size < limit && isAsciiSpaceByte (bytes.get! (i + doctypePat.size))) then
      match skipDoctype bytes (i + doctypePat.size) limit with
      | .ok next =>
        sawAnyMarkup := true
        i := next
      | .error true =>
        return .error (ImageMetaError.malformed "svg" "malformed DOCTYPE declaration" (some i))
      | .error false =>
        return .error (limitOrMalformed limit total "unterminated DOCTYPE declaration" i)
    else if i + 1 ≥ limit then
      return .error (limitOrMalformed limit total "truncated tag in XML prolog" i)
    else
      let nextByte := bytes.get! (i + 1)
      if !isXmlNameStartByte nextByte then
        return .error (ImageMetaError.malformed "svg" "invalid markup before root <svg> element" (some i))
      -- Parse root element tag name
      let nameStart := i + 1
      let mut j := nameStart
      for _ in [0 : limit - nameStart] do
        if j < limit && isXmlNameCharByte (bytes.get! j) then
          j := j + 1
        else
          break
      if j ≥ limit then
        return .error (limitOrMalformed limit total "unterminated root element start tag" i)
      let term := bytes.get! j
      if !(isAsciiSpaceByte term || term == 0x3E || term == 0x2F) then
        return .error (ImageMetaError.malformed "svg" "invalid character in root element name" (some j))
      let tagName ←
        match sliceUtf8Strict bytes nameStart j with
        | .ok s => pure s
        | .error err => return .error err
      if isSvgTagName tagName then
        return .ok j
      else
        return .error (ImageMetaError.unsupported s!"XML root element is '<{tagName}>', not '<svg>'")

  return .error (limitOrMalformed limit total "SVG prolog exceeded scan bound" limit)

/-- Extracted dimension-relevant attributes from the root `<svg ...>` start tag, plus end offset. -/
private structure SvgRootAttrs where
  width? : Option String := none
  height? : Option String := none
  viewBoxExact? : Option String := none
  viewBoxLower? : Option String := none
  tagEnd : Nat := 0
  deriving Repr

/-- Parse attributes inside `<svg ...>` starting at `start` (immediately after `<svg`),
    stopping at `>` or `/>` within `min bytes.size limits.maxSvgBytes`.
    Enforces XML 1.0 whitespace separation and unique attribute names. -/
private def parseSvgRootAttrs (bytes : ByteArray) (start : Nat) (limits : ParseLimits) :
    Except ImageMetaError SvgRootAttrs := Id.run do
  let total := bytes.size
  let limit := min total limits.maxSvgBytes
  let mut i := start
  let mut attrs : SvgRootAttrs := {}
  let mut seenNames : Std.HashSet String := {}
  let mut needSpace := false

  for _ in [0 : limit - start + 1] do
    let beforeSpace := i
    i := skipSpaces bytes i limit
    if i ≥ limit then
      return .error (limitOrMalformed limit total "unterminated <svg> start tag" i)
    let b := bytes.get! i
    if b == 0x3E then -- '>'
      return .ok { attrs with tagEnd := i + 1 }
    if b == 0x2F then -- '/'
      if i + 1 < limit && bytes.get! (i + 1) == 0x3E then
        return .ok { attrs with tagEnd := i + 2 }
      else if i + 1 ≥ limit then
        return .error (limitOrMalformed limit total "unterminated self-closing <svg/> tag" i)
      else
        return .error (ImageMetaError.malformed "svg" "expected '>' after '/' in <svg> start tag" (some i))

    -- XML 1.0 §3.1: whitespace is mandatory between attributes
    if needSpace && i == beforeSpace then
      return .error (ImageMetaError.malformed "svg" "expected whitespace between attributes in <svg> start tag" (some i))

    -- Parse attribute name
    if !isXmlNameStartByte b then
      return .error (ImageMetaError.malformed "svg" "invalid attribute name start in <svg> start tag" (some i))
    let nameStart := i
    for _ in [0 : limit - nameStart] do
      if i < limit && isXmlNameCharByte (bytes.get! i) then
        i := i + 1
      else
        break
    let attrName ←
      match sliceUtf8Strict bytes nameStart i with
      | .ok s => pure s
      | .error err => return .error err
    if seenNames.contains attrName then
      return .error (ImageMetaError.malformed "svg" s!"duplicate attribute '{attrName}' in <svg> start tag" (some nameStart))
    seenNames := seenNames.insert attrName

    i := skipSpaces bytes i limit
    if i ≥ limit then
      return .error (limitOrMalformed limit total "unterminated attribute in <svg> start tag" i)
    if bytes.get! i != 0x3D then -- '='
      return .error (ImageMetaError.malformed "svg" s!"expected '=' after attribute '{attrName}'" (some i))
    i := i + 1

    i := skipSpaces bytes i limit
    if i ≥ limit then
      return .error (limitOrMalformed limit total "missing attribute value in <svg> start tag" i)
    let quote := bytes.get! i
    if quote != 0x22 && quote != 0x27 then -- '"' or '\''
      return .error (ImageMetaError.malformed "svg" s!"expected quoted value for attribute '{attrName}'" (some i))
    i := i + 1

    let valStart := i
    for _ in [0 : limit - valStart] do
      if i < limit && bytes.get! i != quote then
        let vb := bytes.get! i
        if vb == 0x3C || isIllegalXmlControlByte vb then
          return .error (ImageMetaError.malformed "svg" s!"illegal character in attribute '{attrName}' value" (some i))
        i := i + 1
      else
        break
    if i ≥ limit then
      return .error (limitOrMalformed limit total s!"unterminated value for attribute '{attrName}'" valStart)
    let attrVal ←
      match sliceUtf8Strict bytes valStart i with
      | .ok s => pure s
      | .error err => return .error err
    i := i + 1 -- consume closing quote
    needSpace := true

    -- Record only unqualified `width`, `height`, `viewBox`, `viewbox`
    if attrName == "width" then
      attrs := { attrs with width? := some attrVal }
    else if attrName == "height" then
      attrs := { attrs with height? := some attrVal }
    else if attrName == "viewBox" then
      attrs := { attrs with viewBoxExact? := some attrVal }
    else if attrName == "viewbox" then
      attrs := { attrs with viewBoxLower? := some attrVal }

  return .error (limitOrMalformed limit total "<svg> start tag exceeded scan bound" limit)

/-- Sniff whether UTF-8 bytes look like an SVG document (`<?xml`, `<!DOCTYPE svg`, comments, `<svg`). -/
def looksLikeSvg (bytes : ByteArray) (limits : ParseLimits := {}) : Bool :=
  if bytes.isEmpty || bytes.size > limits.maxInputBytes then
    false
  else
    match findSvgTagAfterName bytes limits with
    | .ok afterName =>
      let bomEnd := skipBom bytes (min bytes.size limits.maxSvgBytes)
      match validateXmlHeaderUtf8 bytes bomEnd afterName with
      | .ok () => true
      | .error _ => false
    | .error _ => false

/-- Parse SVG root `<svg>` dimensions from raw UTF-8 bytes (stripping optional UTF-8 BOM). -/
def parseSvgBytes (bytes : ByteArray) (opts : SvgOptions := {}) (limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo := do
  if bytes.size > limits.maxInputBytes then
    throw (ImageMetaError.limit s!"input size {bytes.size} exceeds maxInputBytes ({limits.maxInputBytes})")
  if bytes.isEmpty then
    throw (ImageMetaError.unsupported "empty input")
  let bomEnd := skipBom bytes (min bytes.size limits.maxSvgBytes)
  let afterName ← findSvgTagAfterName bytes limits
  let attrs ← parseSvgRootAttrs bytes afterName limits
  -- Validate strict UTF-8 and absence of illegal XML 1.0 C0 controls across the entire header
  validateXmlHeaderUtf8 bytes bomEnd attrs.tagEnd

  let wRat? := attrs.width?.bind absolutePixelsRat?
  let hRat? := attrs.height?.bind absolutePixelsRat?
  let vbRaw? := attrs.viewBoxExact?.orElse (fun _ => attrs.viewBoxLower?)
  let vbSci? := vbRaw?.bind parseViewBoxSci?

  let (finalWRat, finalHRat) ←
    match wRat?, hRat? with
    | some w, some h => pure (w, h)
    | none, none =>
      if opts.allowViewBoxFallback then
        match vbSci? with
        | some (vw, vh) =>
          match posSciToPosRat? vw, posSciToPosRat? vh with
          | some vrw, some vrh => pure (vrw, vrh)
          | _, _ => throw (ImageMetaError.limit s!"SVG viewBox dimension exceeds maxDimension ({limits.maxDimension})")
        | none => throw (ImageMetaError.malformed "svg" "SVG missing valid width/height and viewBox")
      else
        throw (ImageMetaError.malformed "svg" "SVG missing explicit CSS absolute width and height")
    | some w, none =>
      if opts.allowViewBoxFallback then
        match vbSci? with
        | some (vw, vh) =>
          match scaleBySciRatio? w vh vw with
          | some scaledH => pure (w, scaledH)
          | none => throw (ImageMetaError.limit s!"SVG scaled height exceeds maxDimension ({limits.maxDimension})")
        | none => throw (ImageMetaError.malformed "svg" "SVG missing valid height and viewBox")
      else
        throw (ImageMetaError.malformed "svg" "SVG missing explicit CSS absolute height")
    | none, some h =>
      if opts.allowViewBoxFallback then
        match vbSci? with
        | some (vw, vh) =>
          match scaleBySciRatio? h vw vh with
          | some scaledW => pure (scaledW, h)
          | none => throw (ImageMetaError.limit s!"SVG scaled width exceeds maxDimension ({limits.maxDimension})")
        | none => throw (ImageMetaError.malformed "svg" "SVG missing valid width and viewBox")
      else
        throw (ImageMetaError.malformed "svg" "SVG missing explicit CSS absolute width")

  let some wi := PosRat.roundPos? finalWRat limits.maxDimension
    | throw (ImageMetaError.limit s!"SVG width exceeds maxDimension ({limits.maxDimension})")
  let some hi := PosRat.roundPos? finalHRat limits.maxDimension
    | throw (ImageMetaError.limit s!"SVG height exceeds maxDimension ({limits.maxDimension})")

  return {
    format := .svg
    width := wi
    height := hi
    orientation? := none
    bitsPerChannel? := none
    colorType? := none
    hasAlpha? := none
    animated? := some false
    frameCount? := none
    gifVersion? := none
    webpVariant? := none
  }

/-- Parse SVG root `<svg>` dimensions from UTF-8 text. -/
def parseSvg (input : String) (opts : SvgOptions := {}) (limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo :=
  parseSvgBytes input.toUTF8 opts limits

/-- Strict SVG parsing requiring explicit CSS absolute `width` and `height` (no `viewBox` fallback),
    matching `GwernPort/Media/Image.lean`. -/
def parseSvgStrict (input : String) (limits : ParseLimits := {}) :
    Except ImageMetaError ImageInfo :=
  parseSvg input { allowViewBoxFallback := false } limits

end ImageMeta.Svg
