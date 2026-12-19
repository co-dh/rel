module

public import Rel.Lang.Den
public import Rel.Lang.Laws.FoldUP
public import Rel.Lang.PrefixFold

@[expose] public section

/-! # Fusing a fold into `prefix`: B&dM's `prefix ≫ ⦇[e, S]⦈ = ⦇[e, ⊤e ∪ S]⦈ʳ` (the note's `mss-prefix-sum`)

`F = foldDen Te Tp` is the left fold from the seed `Te` (`Tp` on (acc, x)), `G = foldrDen Te Tf` the right fold whose step
`Tf (x, u) = ⊤Te ∪ Tp (x, u)` either restarts at the seed or adds `x` to the fold of the rest. Sums on a bounded object
drop a value whose sum leaves the object, so the fusion holds only where `Tp` associates on the values met and the seed
commutes with it (`hc`, `hassoc`): no overflow. In the book's model (`Int`) they are the laws of `+` and `0`. -/

namespace Rel.Lang

variable {B : Obj}

open Rel.Core.Rel hiding inl inr junc

/-- `⊤e`, the one universe `1` of `⊤` composed with the seed `e`, relates every source to each value of `e`. -/
theorem Tm.topSeed_den {A B : Obj} (ρ : Val) (e : Tm .one B) (a : A.El) (u : B.El) :
    (Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) e : Tm A B).den ρ a u ↔ ∃ t, e.den ρ t u := by
  simp only [Tm.den, Relation.Comp]
  exact ⟨fun ⟨b, _, he⟩ => ⟨b, he⟩, fun ⟨t, he⟩ => ⟨t, ⟨(), trivial, ⟨0, by simp⟩, by trivial, by trivial⟩, he⟩⟩

theorem Tm.topSeed_rel {A B : Obj} (ρ : Val) (e : Tm .one B) :
    (Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) e : Tm A B).den ρ = fun _ u => ∃ t, e.den ρ t u :=
  funext fun a => funext fun u => propext (Tm.topSeed_den ρ e a u)

/-- The values of `ran e` are those of `e`. -/
theorem Tm.ran_seed_iff {B : Obj} (ρ : Val) (e : Tm .one B) (u : B.El) :
    (∃ a, (Tm.ran e).den ρ a u) ↔ ∃ t, e.den ρ t u := by
  simp only [Tm.ran_den, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, Function.flip_def]
  constructor
  · rintro ⟨a, rfl, b, -, h⟩
    exact ⟨b, h⟩
  · rintro ⟨t, h⟩
    exact ⟨u, rfl, t, h, h⟩

end Rel.Lang
