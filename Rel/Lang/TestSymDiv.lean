module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! Symmetric division `R ÷ S`, the definition `R/S ∩ (S/R)°` (`Pre.symDiv`, `Tm.symDiv_den`): `x` to `y` when `R x`
    and `S y` are one image, within the universe of `N`. Expected rows worked by hand; the surface `÷` and the
    hand-written definition give them both. -/

rel_module

namespace Rel.Lang.TestSymDiv
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 3
def R : N ⟶ N := {(0, 1), (0, 2), (1, 1)}
def S : N ⟶ N := {(2, 1), (2, 2), (3, 1)}
def byDef : N ⟶ N := R / S ⊓ (S / R)°
def sd : N ⟶ N := symDiv R S

/--
error: #rel_compile: no `Rel.Lang.TestSymDiv.byDef.den`: #rel_compile reify: `Rel.Lang.TestSymDiv.byDef`: no object of the term ((Tm.call
          [] `Rel.Lang.TestSymDiv.R none [] prog.R.s).rdiv
      (Tm.call [] `Rel.Lang.TestSymDiv.S none [] prog.S.s) Tm.id Tm.id).meet
  ((Tm.call [] `Rel.Lang.TestSymDiv.S none [] prog.S.s).rdiv (Tm.call [] `Rel.Lang.TestSymDiv.R none [] prog.R.s) Tm.id
      Tm.id).conv is fixed by the Lean term
---
error: #rel_compile: no `Rel.Lang.TestSymDiv.sd.den`: #rel_compile reify: `Rel.Lang.TestSymDiv.sd`: no object of the term ((Tm.call
          [] `Rel.Lang.TestSymDiv.R none [] prog.R.s).rdiv
      (Tm.call [] `Rel.Lang.TestSymDiv.S none [] prog.S.s) Tm.id Tm.id).meet
  ((Tm.call [] `Rel.Lang.TestSymDiv.S none [] prog.S.s).rdiv (Tm.call [] `Rel.Lang.TestSymDiv.R none [] prog.R.s) Tm.id
      Tm.id).conv is fixed by the Lean term
-/
#guard_msgs in
#rel_compile prog

#guard (prog.byDef.map Tab.toList).toOption == some [(0, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)]
#guard (prog.sd.map Tab.toList).toOption == some [(0, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)]
-- the old `test R ÷ S = (R/S) ∩ (S/R)°`, by value
#guard (prog.sd.map Tab.toList).toOption == (prog.byDef.map Tab.toList).toOption

-- by hand: the images are `R 0 = {1,2}`, `R 1 = {1}`, `R 2 = R 3 = ∅` and `S 0 = S 1 = ∅`, `S 2 = {1,2}`, `S 3 = {1}`;
-- equal images pair `0 ↦ 2`, `1 ↦ 3`, and each of `2`, `3` (empty under `R`) with each of `0`, `1` (empty under `S`).

end Rel.Lang.TestSymDiv
