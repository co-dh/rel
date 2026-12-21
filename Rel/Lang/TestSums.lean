module 
  public meta import Rel.Run.SetOps public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

rel_module

/-! `Tab.sums` (q's `sums` per key, `Rel/Run/SetOps.lean`) on the tables of a module's literals: ungrouped (one key),
    grouped by a key, positions missing, a non-simple `x` (the error naming the position), a step that wraps (that
    key's rows from there dropped), and `10^6` rows; then the row `Row.sums` in a program. Expected rows worked by
    hand below each. Not ported: `sumsI` (the old elaborator's refusal of `sums` at an `i32` object, a `rel_program`
    front-end message). -/

namespace Rel.Lang.TestSums
open Rel Rel.Prog

abbrev N : Obj := Obj.long
def one : N × N ⟶ N := {((0, 0), 3), ((0, 1), 4), ((0, 3), 5), ((0, 7), -2)}
def grp : N × N ⟶ N := {((1, 5), 1), ((0, 0), 3), ((1, 0), 7), ((0, 2), 5), ((0, 1), 4)}
def dup : N × N ⟶ N := {((0, 0), 3), ((0, 0), 4), ((0, 1), 1)}
def ovf : N × N ⟶ N := {((0, 0), 9223372036854775807), ((0, 1), 1), ((0, 2), 5), ((1, 0), 2), ((1, 1), -3)}
def ovn : N × N ⟶ N := {((0, 0), 9223372036854775807), ((0, 1), -9223372036854775808), ((0, 2), 1)}
def grpN : N × N ⟶ N := {((1, 5), 1), ((0, 0), -3), ((1, 0), 7), ((0, 2), 5), ((0, 1), 4)}
def nul : N × N ⟶ N := {((0, 0), 1), ((0, 1), -9223372036854775808), ((0, 2), 4), ((1, 0), -6), ((1, 4), 2)}
def sone : N × N ⟶ N := Row.sums one
def sgrp : N × N ⟶ N := Row.sums grpN
def sovf : N × N ⟶ N := Row.sums ovf
def snul : N × N ⟶ N := Row.sums nul
def sovn : N × N ⟶ N := Row.sums ovn
/-- the positions and the values two objects: positions in `P = 0…9`, values in `N` -/
abbrev P : Obj := Obj.long
def P.U : P ⟶ P := range 0 9
def x : N × P ⟶ N := {((0, 0), 3), ((0, 1), 4), ((0, 3), 5), ((1, 2), -2), ((1, 9), 9), ((1, 8), 6)}
def s : N × P ⟶ N := Row.sums x

/--
error: #rel_compile: `Rel.Lang.TestSums.sovf`: rel_program Rel.Lang.TestSums.prog.try: sovf: sums: i64 overflow at plus(9223372036854775807, 1)
---
error: #rel_compile: `Rel.Lang.TestSums.sovn`: rel_program Rel.Lang.TestSums.prog.try: sovn: sums: i64 overflow at plus(9223372036854775807, 1)
-/
#guard_msgs in
#rel_compile prog

-- one key: 3, 3+4, 3+4+5, 12−2; position 2 is missing, so position 3 follows position 1
#guard (do pure (← Tab.sums (← prog.one)).toList).toOption == some [((0,0),3),((0,1),7),((0,3),12),((0,7),10)]
-- key 0: 3, 7, 12; key 1 starts again from 0: 7, 8
#guard (do pure (← Tab.sums (← prog.grp)).toList).toOption == some [((0,0),3),((0,1),7),((0,2),12),((1,0),7),((1,5),8)]
-- two values at (0,0): the error names position 0
#guard match (do pure (← Tab.sums (← prog.dup)).toList) with
  | .error e => e.startsWith "sums: x is not simple: two values at the position 0 "
  | .ok _ => false
-- key 0: 2^63−1, then +1 leaves i64: the error names the running sum and the value (owner decision L)
#guard match (do pure (← Tab.sums (← prog.ovf)).toList) with
  | .error e => e == "sums: i64 overflow at plus(9223372036854775807, 1)"
  | .ok _ => false
-- the null adds `0` (owner decision O, q's `sums 1 0N 2 = 1 1 3`), so the step after it still leaves i64: the error
#guard match (do pure (← Tab.sums (← prog.ovn)).toList) with
  | .error e => e == "sums: i64 overflow at plus(9223372036854775807, 1)"
  | .ok _ => false
-- `10^6` rows `(0, i) ↦ 1`, one key: the row count and the last sum, both `10^6`
#guard (show Except String (Nat × Int64) from do
  let n : USize := 1000000
  let p ← Arr.pos n
  let t ← Tab.sums (⟨n, (← Arr.zeros .i64 n, p), ← colArr .first n .pos .pos .i64 .i64 [] [(.and, 0), (.or, 1)]⟩ :
    Tab (.prod .long .long) .long)
  let some s := (ValsB.rowsImpl (A := .long) t.val).back? | throw "sums: no rows"
  pure (t.n.toNat, s)).toOption == some (1000000, 1000000)
-- the row on the kernel path (`kernRows`): `sone` as `one` above; `sgrp` key 0: −3, −3+4, 1+5; key 1: 7, 8; `sovf` and
-- `sovn` fail `#rel_compile` as `ovf` and `ovn` above; `snul` key 0: 1, 1 (the null adds 0), 1+4; key 1: −6, −6+2
#guard (prog.sone.map (·.toList.isPerm [((0, 0), 3), ((0, 1), 7), ((0, 3), 12), ((0, 7), 10)])).toOption == some true
#guard (prog.sgrp.map (·.toList.isPerm [((0, 0), -3), ((0, 1), 1), ((0, 2), 6), ((1, 0), 7), ((1, 5), 8)])).toOption == some true
#guard (prog.snul.map (·.toList.isPerm [((0, 0), 1), ((0, 1), 1), ((0, 2), 5), ((1, 0), -6), ((1, 4), -4)])).toOption == some true
-- key 0: 3, 3+4, 7+5; key 1: −2, −2+6, 4+9 at positions 2, 8, 9
#guard (prog.s.map (·.toList.isPerm [((0, 0), 3), ((0, 1), 7), ((0, 3), 12), ((1, 2), -2), ((1, 8), 4), ((1, 9), 13)])).toOption == some true

-- f64 and f32 (owner decision O): a NaN (q's `0n`) is skipped and `±∞` kept. Key 0: 1, 1 (the NaN skipped), 1+2; key 1
-- a NaN first: 0, then +∞; key 2: +∞, then +∞ + −∞ has no image, so its row drops

-- f64 and f32 (owner decision O): a NaN (q's `0n`) is skipped and `±∞` kept. Key 0: 1, 1 (the NaN skipped), 1+2; key 1
-- a NaN first: 0, then +∞; key 2: +∞, then +∞ + −∞ has no image, so its row drops
#guard (show Except String (List ((Int64 × Int64) × UInt64)) from do
  let x := Arr.ofFn .f64 7 ([0x3ff0000000000000, 0x7ff8000000000000, 0x4000000000000000, 0xfff8000000000000,
    0x7ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000].getD · 0) ⟨by decide, by decide⟩
  let T : Tab (.prod .long .long) (.atom .f64) := ⟨7, (Alg.col [0, 0, 0, 1, 1, 2, 2], Alg.col [0, 1, 2, 0, 1, 0, 1]), x⟩
  pure (← Tab.sums T).toList).toOption == some [((0, 0), 0x3ff0000000000000), ((0, 1), 0x3ff0000000000000),
    ((0, 2), 0x4008000000000000), ((1, 0), 0), ((1, 1), 0x7ff0000000000000), ((2, 0), 0x7ff0000000000000)]
#guard (show Except String (List ((Int64 × Int64) × UInt32)) from do
  let x := Arr.ofFn .f32 7 ([0x3f800000, 0x7fc00000, 0x40000000, 0xffc00000, 0x7f800000, 0x7f800000, 0xff800000].getD · 0)
    ⟨by decide, by decide⟩
  let T : Tab (.prod .long .long) (.atom .f32) := ⟨7, (Alg.col [0, 0, 0, 1, 1, 2, 2], Alg.col [0, 1, 2, 0, 1, 0, 1]), x⟩
  pure (← Tab.sums T).toList).toOption == some [((0, 0), 0x3f800000), ((0, 1), 0x3f800000), ((0, 2), 0x40400000),
    ((1, 0), 0), ((1, 1), 0x7f800000), ((2, 0), 0x7f800000)]

end Rel.Lang.TestSums
