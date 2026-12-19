module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The aggregates `count`, `summarize`, `agg` on a frame of 500 rows: each reads `length` or `sum` of a list, which
    runs as one pass. Expected rows by hand: `x` is `0…499`, `i mod 10` sums to `50·45 = 2250`, and each
    residue holds 50 positions. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Lang.TestFrameBound

/-- the digits `0…9` -/
def D : Obj.one ⟶ Obj.long := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)}
/-- `(a, b) ↦ a·k + b` -/
def ten (k : Obj.one ⟶ Obj.long) : Obj.long × Obj.long ⟶ Obj.long :=
  pair (pair π₁ ((⊤ : Obj.long × Obj.long ⟶ Obj.one) ≫ k) ≫ Row.times) π₂ ≫ plus
def d2 : Obj.one ⟶ Obj.long := pair D D ≫ ten {((), 10)}
/-- the leading digits `0…4` -/
def E : Obj.one ⟶ Obj.long := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4)}
/-- the frame `0…499`, each position its own value -/
def x : Obj.long ⟶ Obj.long := ran (pair E d2 ≫ ten {((), 100)})
def m10 : Obj.long ⟶ Obj.long := x ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 10)} : Obj.one ⟶ Obj.long)) ≫ Row.mod
def cnt : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) x
def sm : Obj.one ⟶ Obj.long := summarize (L m10 ≫ sum) x
def ag : Obj.long ⟶ Obj.long := agg m10° (length (𝟙 : Obj.long ⟶ Obj.long))

#rel_compile prog

#guard (prog.cnt.map Tab.toList).toOption == some [((), 500)]
#guard (prog.sm.map Tab.toList).toOption == some [((), 2250)]
#guard (prog.ag.map Tab.toList).toOption == some [(0, 50), (1, 50), (2, 50), (3, 50), (4, 50), (5, 50), (6, 50), (7, 50), (8, 50), (9, 50)]

end Rel.Lang.TestFrameBound
