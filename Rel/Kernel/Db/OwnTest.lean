module

public import Rel.Kernel.Db.Own
public import Rel.Kernel.Coc
public import Rel.Kernel.TestKit
public meta import Rel.Kernel.Coc
public meta import Rel.Kernel.TestKit
public meta import Rel.Kernel.Db.Own

@[expose] public section

/-! `ownHead`, `ownMap` and `ownWriteOne` beside their bodies, as `decide` beside `#guard` for a pure kernel: every file
is read twice, by the extern (which maps it) and by the body (`ownParse` of its bytes, then `ownHeadOf` or `ownCol`). A
column written by `ownWrite` must come back from both as the column written; a file broken in one place must be refused
by both with the same text, one file per refusal of `own::head`. The places the two differ by design are `own::check`
and the writer's layout and the per-block texts of `own::fit`, which the body does not model: their tests pin both
answers. -/

namespace Rel.Db.OwnTest
open Rel
open Rel.Kernel.TestKit (dense)

/-- An `IO` answer of `ownHead` as text: `ok`, the side and the count, or the error. -/
def say (r : Except IO.Error (Option QAtomicType × USize)) : String :=
  match r with
  | .ok (t, n) => s!"ok {repr t} count {n}"
  | .error e => toString e

/-- The file at `p` read by the extern `ownHead` and by its body. -/
def both (p : System.FilePath) : IO (Except IO.Error (Option QAtomicType × USize) ×
    Except IO.Error (Option QAtomicType × USize)) :=
  return (← (ownHead p.toString).toBaseIO,
          ← (do IO.ofExcept (ownHeadOf (← IO.FS.readBinFile p)) : IO _).toBaseIO)

/-- A typed answer as text: `ok`, the count and the `foR`'s part sizes, or the error. -/
def sayAt {t : QAtomicType} {nul : Bool} (r : Except IO.Error ((n : USize) × {e : Enc // Enc.WF t n e ∧
    (nul = false → Kernel.hasNul e = false) ∧ Kernel.foROk n e = true})) : String :=
  match r with
  | .ok ⟨n, .foR m p, _⟩ => s!"ok count {n} metadata {m.size} bytes, pack {p.size} bytes"
  | .ok ⟨n, .pos, _⟩ => s!"ok count {n} positions"
  | .error e => toString e

/-- The file at `p` read at the type `t` (a column of no null unless `nul`) by the extern `ownMap` and by its body; both
answers printed. -/
def bothAt (t : QAtomicType) (p : System.FilePath) (nul : Bool := true) : IO Unit := do
  let m ← (ownMap p.toString t nul).toBaseIO
  let s ← (IO.ofExcept (ownCol t nul (← IO.ofExcept (ownParse (← IO.FS.readBinFile p))))).toBaseIO
  IO.println s!"extern: {sayAt m}\nbody:   {sayAt s}"

/-- The column `e` of `n` elements of `t` written by `ownWrite` into a fresh file, then read back at `t` by `bothAt`;
both answers printed. A part of the extern's answer is a `ByteArray` in the mapping. -/
def column (t : QAtomicType) (n : USize) (e : Enc) (nul : Bool := true) : IO Unit := do
  let (h, p) ← IO.FS.createTempFile
  h.flush
  ownWrite p.toString t.code.toUInt8 n e
  bothAt t p nul
  IO.FS.removeFile p

-- row 1 null: a flagged block, read as nullable by both, refused by both where the column holds no null
/--
info: extern: ok count 3 metadata 65 bytes, pack 256 bytes
body:   ok count 3 metadata 65 bytes, pack 256 bytes
extern: part 0: a block flagged as holding a null, in a column of type code 7 read as holding none
body:   part 0: a block flagged as holding a null, in a column of type code 7 read as holding none
-/
#guard_msgs in
#eval do
  column .i64 3 (Kernel.Coc.encode 8 (dense [2, 0, 1]) ⟨#[2]⟩)
  column .i64 3 (Kernel.Coc.encode 8 (dense [2, 0, 1]) ⟨#[2]⟩) false

-- 64 longs 0..62 and one outlier: Frame of Reference, one block of 1024 at 40 bits (5120 residual bytes)
/--
info: extern: ok count 64 metadata 65 bytes, pack 5120 bytes
body:   ok count 64 metadata 65 bytes, pack 5120 bytes
-/
#guard_msgs in
#eval column .i64 64 (Kernel.Coc.encode 8 (dense ((List.range 63).map (·.toUInt64) ++ [1000000000000])))

/--
info: extern: ok count 0 metadata 32 bytes, pack 0 bytes
body:   ok count 0 metadata 32 bytes, pack 0 bytes
-/
#guard_msgs in
#eval column .i64 0 (Kernel.Coc.encode 8 .empty)

/--
info: extern: ok count 3 metadata 65 bytes, pack 256 bytes
body:   ok count 3 metadata 65 bytes, pack 256 bytes
-/
#guard_msgs in
#eval column .i64 3 (Kernel.Coc.encode 8 (dense [2, 0, 1]))

-- positions are never written (PLAN 6.13): `ownWrite` of `.pos` leaves no file
/-- info: false -/
#guard_msgs in
#eval show IO _ from do
  let p : System.FilePath := "own-pos-never-written"
  ownWrite p.toString 7 5 .pos
  System.FilePath.pathExists p

-- a side of `1` of 9 rows: the extern writes the body's bytes, and `ownHead` reads it back as one
/-- info: (true, "ok none count 9") -/
#guard_msgs in
#eval show IO _ from do
  let (_, p) ← IO.FS.createTempFile
  ownWriteOne p.toString 9
  let b ← IO.FS.readBinFile p
  let h ← (ownHead p.toString).toBaseIO
  IO.FS.removeFile p
  return (some b.data == (ownImage ⟨0, 5, 9, #[]⟩).toOption.map (·.data), say h)

/-- A good kind-2 file: 2 longs Frame-of-Reference encoded. -/
def good : ByteArray :=
  match Kernel.Coc.encode 8 (dense [5, 6]) with
  | .foR m p => match ownImage ⟨QAtomicType.i64.code.toUInt8, 2, 2, #[m, p]⟩ with | .ok b => b | .error _ => .empty
  | _ => .empty

-- header 24, part table 24..56, part 0 (65 bytes) at `ownOff 56 = 88`, part 1 (128 bytes) at `ownOff 153 = 192`,
-- 32 trailing zeros
#guard good.size == 352

/-- `b` with byte `i` set to `v` for each `(i, v)`. -/
def mutate (b : ByteArray) (edits : List (Nat × UInt8)) : ByteArray :=
  ⟨(edits.foldl (fun l (i, v) => l.set i v) b.data.toList).toArray⟩

/-- The bytes `b` as a file, read by the extern then by the body. -/
def readBoth (b : ByteArray) : IO Unit := do
  let (h, p) ← IO.FS.createTempFile
  h.write b
  h.flush
  let (m, s) ← both p
  IO.FS.removeFile p
  IO.println s!"extern: {say m}\nbody:   {say s}"

/--
info: extern: ok some (Rel.QAtomicType.i64) count 2
body:   ok some (Rel.QAtomicType.i64) count 2
-/
#guard_msgs in #eval readBoth good

/--
info: extern: a 24-byte own-format header, the file is 8 bytes
body:   a 24-byte own-format header, the file is 8 bytes
-/
#guard_msgs in #eval readBoth (good.extract 0 8)

/--
info: extern: byte 0: the magic `qleancol`
body:   byte 0: the magic `qleancol`
-/
#guard_msgs in #eval readBoth (mutate good [(0, 120)])

/--
info: extern: byte 8: format version 10, found 9; a file before version 10 is rewritten by `set` from the data it was made from: version 10 added the column step, 9 removed the patch list, 8 made null residual 0, 7 removed the attribute byte and the domain name, and 5 removed the dense `bytes` (kind 0) and `alp` (kind 3) forms
body:   byte 8: format version 10, found 9; a file before version 10 is rewritten by `set` from the data it was made from: version 10 added the column step, 9 removed the patch list, 8 made null residual 0, 7 removed the attribute byte and the domain name, and 5 removed the dense `bytes` (kind 0) and `alp` (kind 3) forms
-/
#guard_msgs in #eval readBoth (mutate good [(8, 9)])

-- a kind at a part count not its own
/--
info: extern: byte 10: a constructor kind and part count 2:2 or 5:0, found kind 2 with 1 parts
body:   byte 10: a constructor kind and part count 2:2 or 5:0, found kind 2 with 1 parts
-/
#guard_msgs in #eval readBoth (mutate good [(11, 1)])

-- kinds 0 (`bytes`), 1 (the bitmap) and 3 (`alp`) are gone, each refused at its old part count
/--
info: extern: byte 10: a constructor kind and part count 2:2 or 5:0, found kind 0 with 1 parts
body:   byte 10: a constructor kind and part count 2:2 or 5:0, found kind 0 with 1 parts
-/
#guard_msgs in #eval readBoth (mutate good [(10, 0), (11, 1)])

/--
info: extern: byte 10: a constructor kind and part count 2:2 or 5:0, found kind 1 with 1 parts
body:   byte 10: a constructor kind and part count 2:2 or 5:0, found kind 1 with 1 parts
-/
#guard_msgs in #eval readBoth (mutate good [(10, 1), (11, 1)])

/--
info: extern: byte 10: a constructor kind and part count 2:2 or 5:0, found kind 3 with 3 parts
body:   byte 10: a constructor kind and part count 2:2 or 5:0, found kind 3 with 3 parts
-/
#guard_msgs in #eval readBoth (mutate good [(10, 3), (11, 3)])

-- a code of no atom: 2, q's guid, which Rel does not carry
/--
info: extern: byte 9: an atom type code, found 2
body:   byte 9: an atom type code, found 2
-/
#guard_msgs in #eval readBoth (mutate good [(9, 2)])

-- the worst kind and part count a header can hold, refused whole by both
/--
info: extern: byte 10: a constructor kind and part count 2:2 or 5:0, found kind 255 with 255 parts
body:   byte 10: a constructor kind and part count 2:2 or 5:0, found kind 255 with 255 parts
-/
#guard_msgs in #eval readBoth (mutate good [(10, 255), (11, 255)])

-- a file cut inside the part table
/--
info: extern: byte 24: a part table ending at byte 56, the file is 40 bytes
body:   byte 24: a part table ending at byte 56, the file is 40 bytes
-/
#guard_msgs in #eval readBoth (good.extract 0 40)

/--
info: extern: part 0 at byte 24: a data offset that is a multiple of 8, found 81
body:   part 0 at byte 24: a data offset that is a multiple of 8, found 81
-/
#guard_msgs in #eval readBoth (mutate good [(24, 81)])

/--
info: extern: part 0 at byte 24: 32 reserved bytes after byte 56 before its data, found offset 72
body:   part 0 at byte 24: 32 reserved bytes after byte 56 before its data, found offset 72
-/
#guard_msgs in #eval readBoth (mutate good [(24, 72)])

-- part 0's length 65 + 256
/--
info: extern: part 0 at byte 24: 321 bytes from byte 88, the file is 352 bytes
body:   part 0 at byte 24: 321 bytes from byte 88, the file is 352 bytes
-/
#guard_msgs in #eval readBoth (mutate good [(33, 1)])

-- part 1 too close after part 0, which ends at byte 153
/--
info: extern: part 1 at byte 40: 32 reserved bytes after byte 153 before its data, found offset 160
body:   part 1 at byte 40: 32 reserved bytes after byte 153 before its data, found offset 160
-/
#guard_msgs in #eval readBoth (mutate good [(40, 160)])

/-- The bytes `b` as a file, read at the type `t` by `bothAt`. -/
def readAt (t : QAtomicType) (b : ByteArray) : IO Unit := do
  let (h, p) ← IO.FS.createTempFile
  h.write b
  h.flush
  bothAt t p
  IO.FS.removeFile p

-- `own::check`, which the body does not model: Frame of Reference metadata of 20 bytes is no whole block
/--
info: extern: part 0: Frame of Reference metadata of 33 bytes a block and a 32-byte trailer, found 20 bytes
body:   a Frame of Reference column that is not 0 well-formed elements of Rel.QAtomicType.i64 (`Enc.wf?`)
-/
#guard_msgs in
#eval readAt .i64 (match ownImage ⟨QAtomicType.i64.code.toUInt8, 2, 0, #[⟨.replicate 20 0⟩, .empty]⟩ with
  | .ok b => b | .error _ => .empty)

-- `own::fit`'s refusals at a type: no width, another code, a kind that is no column
/--
info: extern: ok count 2 metadata 65 bytes, pack 128 bytes
body:   ok count 2 metadata 65 bytes, pack 128 bytes
-/
#guard_msgs in #eval readAt .i64 good

/--
info: extern: type code 0: a type of no fixed width, which the own format holds no column of
body:   type code 0: a type of no fixed width, which the own format holds no column of
-/
#guard_msgs in #eval readAt .general good

/--
info: extern: byte 9: atom type code 1, found 7
body:   byte 9: atom type code 1, found 7
-/
#guard_msgs in #eval readAt .u1 good

/--
info: extern: byte 10: a column of kind 2, found kind 5
body:   byte 10: a column of kind 2, found kind 5
-/
#guard_msgs in
#eval readAt .i64 (match ownImage ⟨QAtomicType.i64.code.toUInt8, 5, 3, #[]⟩ with | .ok b => b | .error _ => .empty)

-- a u1 column holding a 2, refused by both, block by block by the extern
/--
info: extern: part 0 block 0: a u1 block of values 0 and 1, found base 0 and residual width 2
body:   a Frame of Reference column that is not 2 well-formed elements of Rel.QAtomicType.u1 (`Enc.wf?`)
-/
#guard_msgs in #eval readAt .u1 (match Kernel.Coc.encode 8 (dense [0, 2]) with
  | .foR m p => match ownImage ⟨QAtomicType.u1.code.toUInt8, 2, 2, #[m, p]⟩ with | .ok b => b | .error _ => .empty
  | _ => .empty)

-- the writer's layout (`Coc.foRStd`, the body's `Kernel.foROk`): `good` claiming 0 elements keeps its one block
/--
info: extern: a Frame of Reference column of 0 elements in the writer's layout (`Coc.foRStd`), found 65 metadata bytes and a 128-byte pack
body:   a Frame of Reference column of 0 elements in the writer's layout (`Coc.foRStd`), found 65 metadata bytes and a 128-byte pack
-/
#guard_msgs in #eval readAt .i64 (mutate good [(16, 0)])

/--
info: extern: no such file or directory (error code: 2)
  file: own-absent/x
body:   no such file or directory (error code: 2)
  file: own-absent/x
-/
#guard_msgs in #eval do let (m, s) ← both "own-absent/x"; IO.println s!"extern: {say m}\nbody:   {say s}"

/--
info: extern: inappropriate type (error code: 21, illegal operation on a directory)
  file: .
body:   inappropriate type (error code: 21, illegal operation on a directory)
-/
#guard_msgs in #eval do let (m, s) ← both "."; IO.println s!"extern: {say m}\nbody:   {say s}"

end Rel.Db.OwnTest
