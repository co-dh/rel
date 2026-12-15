import Rel.Lang.Den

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

end Rel.Lang
