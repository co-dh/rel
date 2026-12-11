import Rel.Lang.Hom
import Rel.Programs.CylinderList

/-! The prelude rows and laws `Rel.Programs.CylinderListLean` cites, restated at their objects (`A ⟶ B`) from the
    `.rel` programs' constants: the bridge until the prelude itself is written as `@[rel]` declarations. -/

namespace Rel.Prog
open Rel.Lang Rel.Programs

variable {A B : Obj}

@[rel law] def up : A.L ⟶ A.L := listFix.up.rel
@[rel law] def down : A.L ⟶ A.L := listFix.down.rel

@[rel law] theorem upDom : dom (Λ (up (A := A))) = 𝟙 := by
  rel_step [dom, Λ, up] (cylinderList.upDom.rel («upDom#0» := A))
@[rel law] theorem downDom : dom (Λ (down (A := A))) = 𝟙 := by
  rel_step [dom, Λ, down] (cylinderList.downDom.rel («downDom#0» := A))
@[rel law] theorem lamIdDom : dom (Λ (𝟙 : A ⟶ A)) = 𝟙 := by
  first
    | rel_step [dom, Λ, prelude.τ.rel] (prelude.lamIdDom.rel («lamIdDom#0» := A))
    | (have h := prelude.lamIdDom.rel («lamIdDom#0» := A)
       simpa only [dom, Λ, prelude.τ.rel, rel_recip, rel_norm] using h)
@[rel law] theorem lamUnionDom (R S : A ⟶ B) (h1 : dom (Λ R) = 𝟙) (h2 : dom (Λ S) = 𝟙) : dom (Λ (R ⊔ S)) = 𝟙 := by
  rel_step [dom, Λ] (prelude.lamUnionDom.rel (A := A) (B := B) R S (by rel_step [dom, Λ] h1) (by rel_step [dom, Λ] h2))

end Rel.Prog
