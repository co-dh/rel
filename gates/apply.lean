import Lean

open Lean

structure Patch where
  thm : String
  start : Nat
  stop : Nat
  text : String
  deriving FromJson

private def trimBlankLine (buf : ByteArray) (start stop prevStart : Nat) : Nat × Nat :=
  let sp := ' '.toUInt8
  let nl := '\n'.toUInt8
  let cr := '\r'.toUInt8
  let rec back (i : Nat) : Nat :=
    match i with
    | 0 => 0
    | k + 1 => if buf[k]? == some sp then back k else i
  let s0 := back start
  let atLineStart := s0 == 0 || buf[s0 - 1]? == some nl
  if !atLineStart then (start, stop) else
    let e0 :=
      if stop + 1 < prevStart && buf[stop]? == some cr && buf[stop + 1]? == some nl then stop + 2
      else if stop < prevStart && buf[stop]? == some nl then stop + 1
      else stop
    (s0, e0)

def applyPatches (patchPath targetPath : System.FilePath) : IO UInt32 := do
  let patchTxt ← IO.FS.readFile patchPath
  let json ← match Json.parse patchTxt with
    | .ok j => pure j
    | .error e =>
      IO.eprintln s!"apply: parse {patchPath}: {e}"
      return 1
  let patches : Array Patch ← match fromJson? json with
    | .ok ps => pure ps
    | .error e =>
      IO.eprintln s!"apply: decode {patchPath}: {e}"
      return 1
  let buf ← IO.FS.readBinFile targetPath
  let sorted := patches.qsort fun a b =>
    a.start > b.start || (a.start == b.start && a.stop > b.stop)
  let mut prevStart := buf.size
  let mut chunks : Array ByteArray := #[]
  for p in sorted do
    unless p.start ≤ p.stop && p.stop ≤ prevStart do
      IO.eprintln s!"apply: invalid or overlapping byte range [{p.start}, {p.stop}) for `{p.thm}` (prevStart={prevStart}, size={buf.size})"
      return 1
    let (s, e) := if p.text.isEmpty then trimBlankLine buf p.start p.stop prevStart else (p.start, p.stop)
    chunks := chunks.push (buf.extract e prevStart)
    chunks := chunks.push p.text.toUTF8
    prevStart := s
  chunks := chunks.push (buf.extract 0 prevStart)
  let mut out := ByteArray.empty
  for c in chunks.reverse do
    out := out ++ c
  IO.FS.writeBinFile targetPath out
  IO.println s!"apply: applied {sorted.size} patch(es) to {targetPath}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [patchFile, targetFile] => applyPatches ⟨patchFile⟩ ⟨targetFile⟩
  | _ =>
    IO.eprintln "usage: lean --run gates/apply.lean <patch.json> <target.lean>"
    return 1
