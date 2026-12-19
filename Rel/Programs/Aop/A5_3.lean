module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Sum laws of freyd §5.3 (`AOP/A5_3.lean`), as Lean declarations

`junc_comp`, `u₁_junc`, `u₂_junc` are Core's `junc_comp`, `inl_junc`, `inr_junc`; `junc_unique`, `Λ_junc` and
`sumMap_inter_junc_recip` are laws of the coproduct and the power allegory in `Rel/Lang/Laws/Prog.lean`, so none
is restated. `R = Λ(R)∋` needs a set of images at every point, so the `Λ` rows carry `dom(Λ(R)) = 𝟙`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D : Obj}

/-- Freyd.Alg.junc_recip_junc, 05-datatypes.typ:165 -/
theorem juncRecipJunc (U : A ⟶ D) (V : B ⟶ D) (R : A ⟶ C) (S : B ⟶ C) :
    [U, V]° ≫ [R, S] = U° ≫ R ⊔ V° ≫ S := calc
  [U, V]° ≫ [R, S] = (U° ≫ inl ⊔ V° ≫ inr) ≫ [R, S] := by rel_step [junc] rfl
  _ = (U° ≫ inl) ≫ [R, S] ⊔ (V° ≫ inr) ≫ [R, S] := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (U° ≫ inl) (V° ≫ inr) [R, S])
  _ = U° ≫ R ⊔ (V° ≫ inr) ≫ [R, S] := by rel_step [] (Core.Rel.inl_junc R S)
  _ = U° ≫ R ⊔ V° ≫ S := by rel_step [] (Core.Rel.inr_junc R S)

/-- Freyd.Alg.junc_eq_Λ_junc_eps, 05-datatypes.typ:157 -/
theorem juncEqLamJuncEps (R : A ⟶ C) (S : B ⟶ C) (hR : dom (Λ R) = 𝟙) (hS : dom (Λ S) = 𝟙) :
    [R, S] = [Λ R, Λ S] ≫ (elems ≫ «∋») := calc
  [R, S] = [Λ R ≫ (elems ≫ «∋»), S] := by rel_step [] (lamEps R hR)
  _ = [Λ R ≫ (elems ≫ «∋»), Λ S ≫ (elems ≫ «∋»)] := by rel_step [] (lamEps S hS)
  _ = [Λ R, Λ S] ≫ (elems ≫ «∋») := by rel_step [] (Core.Rel.junc_comp (Λ R) (Λ S) (elems ≫ «∋»))

/-- Freyd.Alg.u_junc_Λ_eps (first conjunct), 05-datatypes.typ:222 -/
theorem u1JuncLamEps (R : A ⟶ C) (S : B ⟶ C) (hR : dom (Λ R) = 𝟙) :
    (inl ≫ [Λ R, Λ S]) ≫ (elems ≫ «∋») = R := calc
  (inl ≫ [Λ R, Λ S]) ≫ (elems ≫ «∋») = Λ R ≫ (elems ≫ «∋») := by rel_step [] (Core.Rel.inl_junc (Λ R) (Λ S))
  _ = R := lamEps R hR

/-- Freyd.Alg.u_junc_Λ_eps (second conjunct), 05-datatypes.typ:222 -/
theorem u2JuncLamEps (R : A ⟶ C) (S : B ⟶ C) (hS : dom (Λ S) = 𝟙) :
    (inr ≫ [Λ R, Λ S]) ≫ (elems ≫ «∋») = S := calc
  (inr ≫ [Λ R, Λ S]) ≫ (elems ≫ «∋») = Λ S ≫ (elems ≫ «∋») := by rel_step [] (Core.Rel.inr_junc (Λ R) (Λ S))
  _ = S := lamEps S hS

end Rel.Programs.Aop

