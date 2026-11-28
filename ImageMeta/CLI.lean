/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import ImageMeta

namespace ImageMeta.CLI

private def usageText : String :=
  "Usage:\n" ++
  "  image-meta-cli inspect [file]\n" ++
  "  image-meta-cli batch-inspect <manifest.tsv>\n" ++
  "  image-meta-cli --help\n"

/-- Read raw bytes from a stream up to `maxBytes` using a bounded total loop. -/
private def readStreamBounded (stream : IO.FS.Stream) (maxBytes : Nat) :
    IO (Except ImageMetaError ByteArray) := do
  let chunkSize : Nat := 65536
  let mut acc := ByteArray.empty
  let mut exceeded := false
  for _ in [0 : maxBytes + 1] do
    let chunk ← stream.read chunkSize.toUSize
    if chunk.isEmpty then
      break
    acc := acc ++ chunk
    if acc.size > maxBytes then
      exceeded := true
      break
  if exceeded then
    return .error (ImageMetaError.limit s!"stdin exceeds maxInputBytes ({maxBytes})")
  else
    return .ok acc

/-- Split a manifest line on its first TAB character (`<id>\t<path>`). -/
private def splitFirstTab? (line : String) : Option (String × String) :=
  match line.splitOn "\t" with
  | cid :: firstPath :: rest =>
    let path := String.intercalate "\t" (firstPath :: rest)
    some (cid, path)
  | _ => none

private def stripTrailingCR (line : String) : String :=
  if line.endsWith "\r" then (line.dropEnd 1).copy else line

private def writeFramedCase (stdout : IO.FS.Stream) (cid : String) (ok : Bool)
    (payload : String) : IO Unit := do
  let payloadBytes := payload.toUTF8
  let status := if ok then "OK" else "ERR"
  let header := s!"===CASE {cid} {status} {payloadBytes.size}\n"
  stdout.write header.toUTF8
  stdout.write payloadBytes
  stdout.write "\n".toUTF8

private def runInspect (path? : Option String) : IO UInt32 := do
  let opts : InspectOptions := {}
  let res ←
    match path? with
    | some p => ImageMeta.inspectFile p opts
    | none =>
      let stdin ← IO.getStdin
      match ← readStreamBounded stdin opts.limits.maxInputBytes with
      | .error err => pure (.error err)
      | .ok bytes => pure (ImageMeta.inspect bytes opts)
  match res with
  | .ok info =>
    let stdout ← IO.getStdout
    let line := (Lean.toJson info).compress ++ "\n"
    stdout.write line.toUTF8
    stdout.flush
    return 0
  | .error err =>
    let stderr ← IO.getStderr
    stderr.putStrLn (toString err)
    stderr.flush
    return 1

private def runBatchInspect (manifestPath : String) : IO UInt32 := do
  let content ←
    try
      IO.FS.readFile manifestPath
    catch e =>
      let stderr ← IO.getStderr
      stderr.putStrLn s!"error[io]: failed to read manifest '{manifestPath}': {e}"
      stderr.flush
      return 1

  let stdout ← IO.getStdout
  let opts : InspectOptions := {}
  for rawLine in content.splitOn "\n" do
    let line := stripTrailingCR rawLine
    if line.isEmpty then
      continue
    match splitFirstTab? line with
    | none =>
      writeFramedCase stdout line false "error[malformed]: malformed manifest line (expected '<id>\\t<path>')"
    | some (cid, filePath) =>
      match ← ImageMeta.inspectFile filePath opts with
      | .ok info =>
        writeFramedCase stdout cid true (Lean.toJson info).compress
      | .error err =>
        writeFramedCase stdout cid false (toString err)

  stdout.flush
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | ["help"] =>
    let stdout ← IO.getStdout
    stdout.putStr usageText
    stdout.flush
    return 0
  | ["inspect"] =>
    runInspect none
  | ["inspect", path] =>
    runInspect (some path)
  | ["batch-inspect", manifestPath] =>
    runBatchInspect manifestPath
  | _ =>
    let stderr ← IO.getStderr
    stderr.putStr usageText
    stderr.flush
    return 2

end ImageMeta.CLI
