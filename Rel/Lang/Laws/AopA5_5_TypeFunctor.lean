module

public import Rel.Lang.Laws.Map
public import Rel.Lang.PreludeRows
public import Rel.Lang.Laws.Cylinder

@[expose] public section

/-! # The list type functor `F(R)` of B&dM §2.7 (`AOP/A5_5_TypeFunctor.lean`), on the concrete core

`F(R) : [A] ⟶ [B]` is `mapDen (R.den ρ)`: equal lengths, related elementwise (`Rel.Lang.mapDen_iff`).
`Rel/Programs/Aop/A5_5_TypeFunctor.lean` states each law as `theorem <name> … by Rel.Lang.Tm.<name>_den`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

theorem Tm.fmap_den (ρ : Val) {A B : Obj} (R : Tm A B) :
    (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) R).den ρ = mapDen (R.den ρ) := by
  simp only [Tm.den, Tm.argDen]; exact Prim.den_mapRow _

theorem Tm.fmap_id_den {A : Obj} (ρ : Val) :
    (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr A)) (Tm.id (A := A))).den ρ = (Tm.id (A := .arr A)).den ρ := by
  rw [Tm.fmap_den, mapDen_eq_listRelator]; exact Core.listRelator.map_id _

theorem Tm.fmap_mono_den {A B : Obj} {R S : Tm A B} (ρ : Val) (h : R.den ρ ≤ S.den ρ) :
    (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) R).den ρ ≤ (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) S).den ρ := by
  simp only [Tm.fmap_den, mapDen_eq_listRelator]; exact Core.listRelator.map_mono h

theorem Tm.fmap_recip_den {A B : Obj} {R : Tm A B} (ρ : Val) :
    (Tm.conv (Tm.comp Tm.id (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) R))).den ρ =
      (Tm.arg (Tm.prim mapRow : Tm (.arr B) (.arr A)) (Tm.conv R)).den ρ := by
  show ((𝟙 _ ≫ (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) R).den ρ))° = (Tm.arg (Tm.prim mapRow : Tm (.arr B) (.arr A)) (Tm.conv R)).den ρ
  rw [Tm.fmap_den, Tm.fmap_den, Relation.eq_comp]; simp only [mapDen_eq_listRelator]; exact (Core.listRelator.map_recip _).symm


theorem Tm.fmap_fold_den {A B V : Obj} {f : Tm A B} {e : Tm .one V} {S : Tm (.prod V B) V} (ρ : Val) :
    (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) f) (Tm.fold (Tm.ran e) S)).den ρ =
      (Tm.fold (Tm.ran e) (Tm.comp (Tm.pair (Tm.comp Tm.outl Tm.id) (Tm.comp Tm.outr f)) S)).den ρ := by
  show (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) f).den ρ ≫ foldDen ((Tm.ran e).den ρ) (S.den ρ) = _
  rw [Tm.fmap_den]; exact mapDen_foldDen _ _ _

end Rel.Lang
