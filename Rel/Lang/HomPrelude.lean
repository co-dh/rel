import Rel.Lang.Hom
import Rel.Programs.CylinderList
import Rel.Programs.Prelude.SourceLean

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
@[rel law] def al : Obj.F A A.nonEmpty ⟶ A.nonEmpty := listFix.al.rel
@[rel law] def zip : A.L × B.L ⟶ (A × B).L := Core.Rel.graph fun p => List.zip p.1 p.2
@[rel law] def toList : A.nonEmpty ⟶ A.L := toListDen
@[rel law] def toNonEmpty : A.L ⟶ A.nonEmpty := toListDen°
@[rel law] def up : A.L ⟶ A.L := listFix.up.rel
@[rel law] def down : A.L ⟶ A.L := listFix.down.rel

-- the generated prelude words this module's users compile (`#rel_compile` reads a foreign word only as a law)
attribute [rel law] Rel.Programs.preludeLean.snoc Rel.Programs.preludeLean.setify Rel.Programs.preludeLean.τ
  Rel.Programs.preludeLean.union Rel.Programs.preludeLean.est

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

-- group A laws
@[rel law] theorem upLax (R : A ⟶ B) : L R ≫ up ≤ up ≫ L R := listFix.upLax.rel R
@[rel law] theorem downLax (R : A ⟶ B) : L R ≫ down ≤ down ≫ L R := listFix.downLax' R
@[rel law] theorem Lconv (R : A ⟶ B) : (L R)° = L R° := listFix.Lconv.rel R
/-- `Λ` is lax natural: `G Λ(φ) ⊑ Λ(ψ) P(H)` when `Λ(ψ)` is total and `G φ ⊑ ψ H`, `G° ψ ⊑ φ H°`. -/
@[rel law] theorem lamLax {E : Obj} (G : D ⟶ A) (φ : A ⟶ B) (ψ : D ⟶ E) (H : E ⟶ B) (h0 : dom (Λ ψ ≫ unelems) = 𝟙)
    (h1 : G ≫ φ ≤ ψ ≫ H) (h2 : G° ≫ ψ ≤ φ ≫ H°) : G ≫ (Λ φ ≫ unelems) ≤ (Λ ψ ≫ unelems) ≫ P H := by
  rel_step [Λ, unelems, P] (prelude.lamLax.rel G φ ψ H (by rel_step [dom, Λ, unelems] h0) h1 h2)
@[rel law] theorem memLaxConv (R : A ⟶ B) : (L R)° ≫ ∋ ≤ ∋ ≫ R° := prelude.memLaxConv.rel R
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
