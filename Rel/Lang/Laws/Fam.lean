module

public import Rel.Lang.Hom

@[expose] public section

/-! # Families (§e): `f⟪F₁, …, Fₙ⟫` is `fam fun i => f (fib F₁ i) …` (`Rel.Prog.fib`, `Rel.Prog.fam`), and these are
    the laws of that currying. -/

namespace Rel.Prog
open Rel

variable {I A B : Obj}

/-! ## Pi allegory: a family `I ⟶ A×B` is its fibres `I → (A ⟶ B)` under Mathlib's Pi order -/

/-- `fib` is an order isomorphism `Rel(I, A×B) ≃o (I → Rel(A, B))` with inverse `fam`: so every lattice law of the
    Pi order (`OrderIso.map_inf`, `map_sup`, …) moves a family law to its fibres. -/
def fibIso : (I ⟶ A × B) ≃o (I.El → (A ⟶ B)) where
  toFun := fib
  invFun := fam
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h i p hp => h i p.1 p.2 hp, fun h i a b hp => h i (a, b) hp⟩

/-- The fibres of `f⟪…⟫` are `f` at the fibres. -/
@[rel law] theorem fibFam (G : I.El → (A ⟶ B)) : fib (fam G) = G := fibIso.apply_symm_apply G

/-- A family application is monotone in its fibres. -/
@[rel law] theorem famMono {G H : I.El → (A ⟶ B)} (h : G ≤ H) : fam G ≤ fam H := fibIso.symm.monotone h

/-- A family application of a meet of fibres is the meet of the families. -/
@[rel law] theorem famInf (G H : I.El → (A ⟶ B)) : fam (G ⊓ H) = fam G ⊓ fam H := fibIso.symm.map_inf G H

end Rel.Prog
