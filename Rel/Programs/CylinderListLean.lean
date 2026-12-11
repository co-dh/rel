import Rel.Lang.HomPrelude

/-! Shortest paths on a cylinder (B&dM §7.4) as plain Lean declarations (`doc/rel-lean-subset.zh.typ`): the pilot
    beside `Rel.Programs.CylinderList`. A column is `N A`, the candidate moves of one a set `P (N A)`. -/

namespace Rel.Programs.cylinderListLean
open Rel Rel.Prog
open Rel.Obj (L P)

variable {A B : Obj}

/-- n-tuple of A -/
@[rel] abbrev O.N (A : Obj) : Obj := L A
-- the relator beside the object function of the same name: both opened, so `N` is chosen by its argument's type
open O in
/-- its relator, the list map -/
@[rel] def M.N (S : A ⟶ B) : N A ⟶ N B := L S
open O M
/-- p.180: the set {up x, x, down x} -/
@[rel] def moves : N A ⟶ P (N A) := Λ (up ⊔ 𝟙 ⊔ down)

-- `up`, `down` rotate, so each array has one image: `Λ` of each is total, and so is `Λ` of their union with `𝟙`
@[rel] theorem upIdDom : dom (Λ (up (A := A) ⊔ 𝟙)) = 𝟙 := calc
  dom (Λ (up ⊔ 𝟙)) = 𝟙 := lamUnionDom up 𝟙 upDom lamIdDom

@[rel] theorem movesTotal : dom (moves (A := A)) = 𝟙 := calc
  dom moves = dom (Λ ((up ⊔ 𝟙) ⊔ down)) := by rel_step [moves] rfl
  _         = 𝟙                          := lamUnionDom (up ⊔ 𝟙) down upIdDom downDom

end Rel.Programs.cylinderListLean
