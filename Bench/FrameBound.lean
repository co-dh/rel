module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The aggregates `count`, `summarize`, `agg` on a frame of 5000 rows: each reads `length` or `sum` of a list, which
    runs as one pass. Expected rows by hand: `x` is `0…4999`, `i mod 10` sums to `500·45 = 22500`, and each
    residue holds 500 positions. `Rel.Lang.TestFrameBound` at ten times the rows. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Bench.FrameBound

/-- the digits `0…9` -/
def D : Obj.one ⟶ Obj.long := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)}
/-- `(a, b) ↦ a·k + b` -/
def ten (k : Obj.one ⟶ Obj.long) : Obj.long × Obj.long ⟶ Obj.long :=
  pair (pair π₁ ((⊤ : Obj.long × Obj.long ⟶ Obj.one) ≫ k) ≫ Row.times) π₂ ≫ plus
def d2 : Obj.one ⟶ Obj.long := pair D D ≫ ten {((), 10)}
/-- the leading digits `0…49` -/
def E : Obj.one ⟶ Obj.long := pair ({((), 0), ((), 1), ((), 2), ((), 3), ((), 4)} : Obj.one ⟶ Obj.long) D ≫ ten {((), 10)}
/-- the frame `0…4999`, each position its own value -/
def x : Obj.long ⟶ Obj.long := ran (pair E d2 ≫ ten {((), 100)})
def m10 : Obj.long ⟶ Obj.long := x ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 10)} : Obj.one ⟶ Obj.long)) ≫ Row.mod
def cnt : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) x
def sm : Obj.one ⟶ Obj.long := summarize (L m10 ≫ sum) x
def ag : Obj.long ⟶ Obj.long := agg m10° (length (𝟙 : Obj.long ⟶ Obj.long))

#rel_compile prog

#guard (prog.cnt.map Tab.toList).toOption == some [((), 5000)]
#guard (prog.sm.map Tab.toList).toOption == some [((), 22500)]
#guard (prog.ag.map Tab.toList).toOption == some [(0, 500), (1, 500), (2, 500), (3, 500), (4, 500), (5, 500), (6, 500), (7, 500), (8, 500), (9, 500)]

end Bench.FrameBound
