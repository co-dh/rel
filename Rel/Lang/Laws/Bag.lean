module

public import Rel.Lang.Den

@[expose] public section

/-! # Laws of `bagify : [B] ⟶ Bag B` (B&dM §10.3 p.256)

`bagify` is a surjective map: entire and simple as every graph, surjective as `Quot.mk`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel

variable {B : Obj}

/-- `bagify` is entire: `𝟙 ≤ bagify ≫ bagify°`, every list has its bag. -/
theorem bagify_entire : 𝟙 (Obj.El (.arr B)) ≤ bagifyDen ≫ bagifyDen° := fun _ _ h => h ▸ ⟨_, rfl, rfl⟩

/-- `bagify` is simple: `bagify° ≫ bagify ≤ 𝟙`, a list has one bag. -/
theorem bagify_simple : bagifyDen° ≫ bagifyDen ≤ 𝟙 (Obj.El (.bag B)) := fun _ _ ⟨_, h1, h2⟩ => h1.trans h2.symm

/-- `bagify` is surjective: `𝟙 ≤ bagify° ≫ bagify`, every bag is the bag of a list (`Quot.exists_rep`). -/
theorem bagify_surj : 𝟙 (Obj.El (.bag B)) ≤ bagifyDen° ≫ bagifyDen := fun m _ h => by
  subst h; obtain ⟨l, rfl⟩ := Quot.exists_rep m; exact ⟨l, rfl, rfl⟩

/-- `bagify ≫ bagify°` is `List.Perm`: two lists have one bag iff one permutes the other (`Multiset.coe_eq_coe`). -/
theorem bagify_perm : bagifyDen ≫ bagifyDen° = (List.Perm : List B.El → List B.El → Prop) :=
  Rel.Core.Rel.ext fun _ _ => (graph_recip_graph _ _ _ _).trans Multiset.coe_eq_coe

/-- `(bagify° × 𝟙) ≫ snoc ≫ bagify` (B&dM p.256 `snag`) puts the element into the bag: `(m, a) ↦ a ::ₘ m`. -/
theorem snag_den : (rprodMap bagifyDen° (𝟙 B.El) ≫ graph fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ bagifyDen =
    graph fun p : Multiset B.El × B.El => p.2 ::ₘ p.1 := by
  refine Rel.Core.Rel.ext fun ⟨m, a⟩ n => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨l, b⟩, ⟨hl, rfl⟩, rfl⟩, rfl⟩; simp only at hl; subst hl
    simpa [graph, bagifyDen] using (List.perm_append_singleton a l).symm
  · rintro rfl; obtain ⟨l, rfl⟩ := Quot.exists_rep m
    exact ⟨_, ⟨(l, a), ⟨rfl, rfl⟩, rfl⟩, by simpa [graph, bagifyDen] using (List.perm_append_singleton a l).symm⟩

end Rel.Lang
