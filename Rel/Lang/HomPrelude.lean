import Rel.Lang.Hom
import Rel.Programs.CylinderList

/-! The prelude rows and laws `Rel.Programs.CylinderListLean` cites, restated at their objects (`A ⟶ B`) from the
    `.rel` programs' constants: the bridge until the prelude itself is written as `@[rel]` declarations. -/

namespace Rel.Prog
open Rel.Lang Rel.Programs

variable {A B C D : Obj}

/-- Its action on relations: `F(R,S) = R + R × S`. -/
@[rel law] def F (R : A ⟶ B) (S : C ⟶ D) : Obj.F A C ⟶ Obj.F B D := prelude.«⊕».rel R (R × S)
/-- The power relator: `P(R)` relates sets whose members `R` relates both ways (B&dM 4.6). -/
@[rel law] def P (R : A ⟶ B) : A.P ⟶ B.P :=
  (ldivDen ((memDen (A := B))° ≫ (elemsDen (B := B))°) (R° ≫ (memDen (A := A))° ≫ (elemsDen (B := A))°) 𝟙 𝟙)° ⊓
    ldivDen ((memDen (A := A))° ≫ (elemsDen (B := A))°) (R ≫ (memDen (A := B))° ≫ (elemsDen (B := B))°) 𝟙 𝟙

@[rel law] def nil : Obj.one ⟶ A.L := nilDen
@[rel law] def snoc : A.L × A ⟶ A.L := prelude.snoc.rel
@[rel law] def setify : A.L ⟶ A.P := prelude.setify.rel
@[rel law] def τ : A ⟶ A.P := prelude.τ.rel
@[rel law] def union : A.P.P ⟶ A.P := prelude.union.rel
@[rel law] def est (R : A ⟶ A) : A.L ⟶ A := prelude.est.rel R
@[rel law] def al : Obj.F A A.nonEmpty ⟶ A.nonEmpty := listFix.al.rel
@[rel law] def zip : A.L × B.L ⟶ (A × B).L := Core.Rel.graph fun p => List.zip p.1 p.2
@[rel law] def toList : A.nonEmpty ⟶ A.L := toListDen
@[rel law] def toNonEmpty : A.L ⟶ A.nonEmpty := toListDen°
@[rel law] def up : A.L ⟶ A.L := listFix.up.rel
@[rel law] def down : A.L ⟶ A.L := listFix.down.rel
@[rel law] def fold1 (w : A ⟶ B) (S : A × B ⟶ B) : A.L ⟶ B := prelude.fold1.rel w S
@[rel law] def cat : A.L × A.L ⟶ A.L := prelude.cat.rel
@[rel law] def concat : A.L.L ⟶ A.L := prelude.concat.rel
@[rel law] def drop (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L := prelude.drop.rel n
@[rel law] def take (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L := prelude.take.rel n
@[rel law] def nonEmpty : A.L ⟶ A.L := prelude.nonEmpty.rel

namespace Row
-- the rows a printed body names whose meaning is a word above, as in `Hom`'s `Row`
export Rel.Prog (toList toNonEmpty zip)
@[rel law] def α : Obj.F A A.nonEmpty ⟶ A.nonEmpty := Core.Rel.graph alphaNonEmptyEl
@[rel law] def «α°» : A.nonEmpty ⟶ Obj.F A A.nonEmpty := (Core.Rel.graph alphaNonEmptyEl)°
end Row

-- each word as the den term `X.rel` states, as `Hom`'s rows
attribute [rel_hom] zip toList toNonEmpty Row.α Row.«α°»

@[rel law] theorem upDom : dom (Λ (up (A := A)) ≫ unelems) = 𝟙 := by
  rel_step [dom, Λ, unelems, up] (cylinderList.upDom.rel («upDom#0» := A))
@[rel law] theorem downDom : dom (Λ (down (A := A)) ≫ unelems) = 𝟙 := by
  rel_step [dom, Λ, unelems, down] (cylinderList.downDom.rel («downDom#0» := A))
@[rel law] theorem lamIdDom : dom (Λ (𝟙 : A ⟶ A) ≫ unelems) = 𝟙 := by
  first
    | rel_step [dom, Λ, unelems, prelude.τ.rel] (prelude.lamIdDom.rel («lamIdDom#0» := A))
    | (have h := prelude.lamIdDom.rel («lamIdDom#0» := A)
       simpa only [dom, Λ, prelude.τ.rel, rel_recip, rel_norm] using h)
@[rel law] theorem lamUnionDom (R S : A ⟶ B) (h1 : dom (Λ R ≫ unelems) = 𝟙) (h2 : dom (Λ S ≫ unelems) = 𝟙) : dom (Λ (R ⊔ S) ≫ unelems) = 𝟙 := by
  rel_step [dom, Λ, unelems] (prelude.lamUnionDom.rel (A := A) (B := B) R S (by rel_step [dom, Λ, unelems] h1) (by rel_step [dom, Λ, unelems] h2))

-- group A laws
@[rel law] theorem upLax (R : A ⟶ B) : L R ≫ up ≤ up ≫ L R := listFix.upLax.rel R
@[rel law] theorem downLax (R : A ⟶ B) : L R ≫ down ≤ down ≫ L R := listFix.downLax' R
@[rel law] theorem idComm (R : A ⟶ B) : R ≫ 𝟙 = 𝟙 ≫ R := by rel_step [] (prelude.idComm.rel R)
@[rel law] theorem unionSlides {A' B' : Obj} (G : A ⟶ A') (H : B ⟶ B') (φ₁ φ₂ : A' ⟶ B') (ψ₁ ψ₂ : A ⟶ B)
    (h1 : G ≫ φ₁ ≤ ψ₁ ≫ H) (h2 : G ≫ φ₂ ≤ ψ₂ ≫ H) : G ≫ (φ₁ ⊔ φ₂) ≤ (ψ₁ ⊔ ψ₂) ≫ H :=
  aopA5_7.unionSlides.rel G H φ₁ φ₂ ψ₁ ψ₂ h1 h2
@[rel law] theorem Lconv (R : A ⟶ B) : (L R)° = L R° := listFix.Lconv.rel R
/-- `Λ` is lax natural: `G Λ(φ) ⊑ Λ(ψ) P(H)` when `Λ(ψ)` is total and `G φ ⊑ ψ H`, `G° ψ ⊑ φ H°`. -/
@[rel law] theorem lamLax {E : Obj} (G : D ⟶ A) (φ : A ⟶ B) (ψ : D ⟶ E) (H : E ⟶ B) (h0 : dom (Λ ψ ≫ unelems) = 𝟙)
    (h1 : G ≫ φ ≤ ψ ≫ H) (h2 : G° ≫ ψ ≤ φ ≫ H°) : G ≫ (Λ φ ≫ unelems) ≤ (Λ ψ ≫ unelems) ≫ P H := by
  rel_step [Λ, unelems, P] (prelude.lamLax.rel G φ ψ H (by rel_step [dom, Λ, unelems] h0) h1 h2)
@[rel law] theorem memLax (R : A ⟶ B) : L R ≫ ∋ ≤ ∋ ≫ R := prelude.memLax.rel R
@[rel law] theorem memLaxConv (R : A ⟶ B) : (L R)° ≫ ∋ ≤ ∋ ≫ R° := prelude.memLaxConv.rel R
@[rel law] theorem lamListMemDom : dom (Λ (∋ : A.L ⟶ A) ≫ unelems) = 𝟙 := by
  rel_step [dom, Λ, unelems, prelude.setify.rel] (prelude.lamListMemDom.rel («lamListMemDom#0» := A))
@[rel law] theorem juncComp (R : A ⟶ C) (S : B ⟶ C) (T : C ⟶ D) : [R, S] ≫ T = [R ≫ T, S ≫ T] :=
  listFix.juncComp.rel R S T
@[rel law] theorem inlJunc (R : A ⟶ C) (S : B ⟶ C) : inl ≫ [R, S] = R := listFix.inlJunc.rel R S
@[rel law] theorem inrJunc (R : A ⟶ C) (S : B ⟶ C) : inr ≫ [R, S] = S := listFix.inrJunc.rel R S
@[rel law] theorem Fcomp (R : A ⟶ B) (S : B ⟶ C) : L R ≫ L S = L (R ≫ S) := listFix.Fcomp.rel R S
@[rel law] theorem Lid : L (𝟙 : A ⟶ A) = 𝟙 := listFix.Lid.rel
/-- `F(R,S)` is the sum map `[R inl, (R×S) inr]` -/
@[rel law] theorem Fjunc (R : A ⟶ B) (S : C ⟶ D) : F R S = [R ≫ inl, (R × S) ≫ inr] := rfl
@[rel law] theorem zipLax2 (R : A ⟶ B) (S : C ⟶ D) : (L R × L S) ≫ zip ≤ zip ≫ L (R × S) := listFix.zipLax2.rel R S

end Rel.Prog
