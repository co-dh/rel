module public import Rel.Programs.FrameCalc.Compile public meta import Rel.Programs.FrameCalc.Compile @[expose] public section

rel_module

/-! A comparison met with a table, `t ⊓ ≥`: the meet hands the comparison `t`'s pairs, so it tests those pairs one by
    one instead of the `dom t × ran t` box. Then `R0` at 10³ rows: `P` the positions 0…999, `R0` each to its
    successor and to its half, so `R0 ⊓ ≥` has range 0…499, `R0 ⊓ <` range 1…1000, `R0 ⊓ 𝟙` is `(0,0)`. Expected
    rows worked by hand. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Lang.TestCmpMeet

/-- `t` met with each comparison: the meet tests `t`'s pairs only. -/
def t : Obj.long ⟶ Obj.long := {(1, 0), (1, 1), (1, 2), (3, 5), (4, 4)}
def tGe : Obj.long ⟶ Obj.long := t ⊓ (leq (𝟙 : Obj.long ⟶ Obj.long))°
def tLt : Obj.long ⟶ Obj.long := t ⊓ «<» (𝟙 : Obj.long ⟶ Obj.long)
def tGt : Obj.long ⟶ Obj.long := t ⊓ («<» (𝟙 : Obj.long ⟶ Obj.long))°
def tLe : Obj.long ⟶ Obj.long := t ⊓ leq (𝟙 : Obj.long ⟶ Obj.long)
def tEq : Obj.long ⟶ Obj.long := t ⊓ 𝟙
def geT : Obj.long ⟶ Obj.long := (leq (𝟙 : Obj.long ⟶ Obj.long))° ⊓ t
def tNe : Obj.long ⟶ Obj.long := t ⊓ («<» (𝟙 : Obj.long ⟶ Obj.long) ⊔ («<» (𝟙 : Obj.long ⟶ Obj.long))°)

/-- the digits `0…9` -/
def D : Obj.one ⟶ Obj.long := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)}
/-- `(a, b) ↦ a·k + b` -/
def ten (k : Obj.one ⟶ Obj.long) : Obj.long × Obj.long ⟶ Obj.long :=
  pair (pair π₁ ((⊤ : Obj.long × Obj.long ⟶ Obj.one) ≫ k) ≫ Row.times) π₂ ≫ plus
def d2 : Obj.one ⟶ Obj.long := pair D D ≫ ten {((), 10)}
def d3 : Obj.one ⟶ Obj.long := pair d2 D ≫ ten {((), 10)}
/-- the positions `0…999` -/
def P : Obj.long ⟶ Obj.long := ran d3
/-- each position to its successor and to its half -/
def R0 : Obj.long ⟶ Obj.long :=
  P ≫ succ (𝟙 : Obj.long ⟶ Obj.long) ⊔ P ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 2)} : Obj.one ⟶ Obj.long)) ≫ Row.div
def c0 : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) R0
def cge : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) (ran (R0 ⊓ (leq (𝟙 : Obj.long ⟶ Obj.long))°))
def clt : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) (ran (R0 ⊓ «<» (𝟙 : Obj.long ⟶ Obj.long)))
def eq0 : Obj.long ⟶ Obj.long := R0 ⊓ 𝟙

#rel_compile prog

#guard (prog.tGe.map Tab.toList).toOption == some [(1, 0), (1, 1), (4, 4)]
#guard (prog.tLt.map Tab.toList).toOption == some [(1, 2), (3, 5)]
#guard (prog.tGt.map Tab.toList).toOption == some [(1, 0)]
#guard (prog.tLe.map Tab.toList).toOption == some [(1, 1), (1, 2), (3, 5), (4, 4)]
#guard (prog.tEq.map Tab.toList).toOption == some [(1, 1), (4, 4)]
#guard (prog.geT.map Tab.toList).toOption == some [(1, 0), (1, 1), (4, 4)]
#guard (prog.tNe.map Tab.toList).toOption == some [(1, 0), (1, 2), (3, 5)]
#guard (prog.c0.map Tab.toList).toOption == some [((), 1000)]
#guard (prog.cge.map Tab.toList).toOption == some [((), 500)]
#guard (prog.clt.map Tab.toList).toOption == some [((), 1000)]
#guard (prog.eq0.map Tab.toList).toOption == some [(0, 0)]

end Rel.Lang.TestCmpMeet

/-! A relation on two whole objects of 10⁵ values: 10¹⁰ pairs, past `crossMax`, its one failure. -/
namespace Rel.Lang.TestCmpMeet.Bad
abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 99999
def bad : M ⟶ M := M.U ≫ (⊤ : M ⟶ M) ≫ M.U
/--
error: #rel_compile: `Rel.Lang.TestCmpMeet.Bad.bad`: rel_program Rel.Lang.TestCmpMeet.Bad.prog.try: bad: cross: 100000 values of the left object by 100000 of the right is 10000000000 pairs, past the bound 268435456: a relation on two whole objects (`≤`, `<`, `⊤`) read where nothing bounds it to fewer pairs; meet it with a table (`T ∩ ≤` tests T's pairs only) or compose a smaller table on each side (`K ≤ L`)
---
error: #rel_compile: no `Rel.Lang.TestCmpMeet.Bad.M.U.den`: #rel_compile reify: `Rel.Lang.TestCmpMeet.Bad.M.U`: the kernel refuses Rel.Lang.TestCmpMeet.Bad.M.U.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs (error) in
#rel_compile prog
end Rel.Lang.TestCmpMeet.Bad
