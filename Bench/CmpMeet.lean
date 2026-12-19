module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! `Rel.Lang.TestCmpMeet`'s `R0` at 10⁵ rows: `P` the positions 0…99999, `R0` each position to its successor
    and to its half. By hand: `i ≥ i div 2` always and `i ≥ i+1` never, so `R0 ⊓ ≥` is the half rows, its range
    0…49999; `i < i+1` always and `i < i div 2` never, so `R0 ⊓ <` is the successor rows, its range 1…100000;
    `R0 ⊓ 𝟙` is `(0,0)` alone. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Bench.CmpMeet

/-- the digits `0…9` -/
def D : Obj.one ⟶ Obj.long := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)}
/-- `(a, b) ↦ a·k + b` -/
def ten (k : Obj.one ⟶ Obj.long) : Obj.long × Obj.long ⟶ Obj.long :=
  pair (pair π₁ ((⊤ : Obj.long × Obj.long ⟶ Obj.one) ≫ k) ≫ Row.times) π₂ ≫ plus
def d2 : Obj.one ⟶ Obj.long := pair D D ≫ ten {((), 10)}
def d4 : Obj.one ⟶ Obj.long := pair d2 d2 ≫ ten {((), 100)}
def d5 : Obj.one ⟶ Obj.long := pair d4 D ≫ ten {((), 10)}
/-- the positions `0…99999` -/
def P : Obj.long ⟶ Obj.long := ran d5
/-- each position to its successor and to its half -/
def R0 : Obj.long ⟶ Obj.long :=
  P ≫ succ (𝟙 : Obj.long ⟶ Obj.long) ⊔ P ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 2)} : Obj.one ⟶ Obj.long)) ≫ Row.div
def c0 : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) R0
def cge : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) (ran (R0 ⊓ (leq (𝟙 : Obj.long ⟶ Obj.long))°))
def clt : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) (ran (R0 ⊓ «<» (𝟙 : Obj.long ⟶ Obj.long)))
def eq0 : Obj.long ⟶ Obj.long := R0 ⊓ 𝟙

#rel_compile prog
#guard (prog.c0.map Tab.toList).toOption == some [((), 100000)]
#guard (prog.cge.map Tab.toList).toOption == some [((), 50000)]
#guard (prog.clt.map Tab.toList).toOption == some [((), 100000)]
#guard (prog.eq0.map Tab.toList).toOption == some [(0, 0)]

end Bench.CmpMeet
