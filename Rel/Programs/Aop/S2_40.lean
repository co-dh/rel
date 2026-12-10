import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopS2_40

/-! # Power-allegory laws of freyd §2.4 (`Freyd/S2_40.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. The power object `P(β)` holds the finite sets of `β` and `Λ(R)` the set of
the images of `R`, so a law freyd states for every `R` (`UnguardedPowerAllegory`) carries the premise `dom(Λ(R)) = 𝟙`
where it needs a set at every point (`Rel/Lang/Laws/AopS2_40.lean`). -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopS2_40 where
    -- only the simple half of `Map(Λ(R))`: the entire half is the premise `dom(Λ(R)) = 𝟙` of the laws below
    theorem lamSimple(R : A ⟶ B) : Λ(R)°Λ(R) ⊑ 𝟙 by Rel.Lang.Tm.lam_simple_den  -- Freyd.Alg.Λ_is_map', 00-laws.typ:375
    -- Freyd.Alg.Λ_eps_eq', 00-laws.typ:378, 05-datatypes.typ:513, 07-optimisation.typ:714
    lean theorem lamEpsEq' {A B : Obj} (R0 : _root_.Rel A.El B.El) (h1 : Eq (α := _root_.Rel A.El A.El) (Eq ⊓ Relation.Comp (β := List B.El) (@Lang.lamDen A B R0) (Relation.Comp (β := { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (@Lang.elemsDen B)° (Relation.Comp (β := List B.El) (@Lang.elemsDen B) (@Lang.lamDen A B R0)°))) Eq) : Relation.Comp (β := List B.El) (@Lang.lamDen A B R0) (Relation.Comp (β := { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (@Lang.elemsDen B)° (Relation.Comp (β := List B.El) (@Lang.elemsDen B) (@Lang.memDen B))) = R0 := calc
        (Relation.Comp (β := B.arr.El) (@Lang.lamDen A B R0) (Relation.Comp (β := B.set.El) (@Lang.elemsDen B)° (Relation.Comp (β := B.arr.El) (@Lang.elemsDen B) (@Lang.memDen B))) : _root_.Rel A.El B.El)
        _ = (R0 : _root_.Rel A.El B.El) := by rel_step [] (lamEps.rel (A := A) (B := B) R0 (by rel_step [] h1))
    theorem singletonMapMonic : Λ(𝟙)Λ(𝟙)° ⊑ 𝟙 by Rel.Lang.Tm.lam_id_monic_den  -- Freyd.Alg.singletonMap_monic, 00-laws.typ:385
    theorem lamOfMap(f : A ⟶ B) if dom(f) = 𝟙, f°f ⊑ 𝟙 then Λ(f) = f Λ(𝟙) by Rel.Lang.Tm.lam_of_map_den  -- Freyd.Alg.Λ_of_map, 00-laws.typ:400, 05-datatypes.typ:694

    -- `Λ` into sets is `lamDen R ≫ elemsDen°` and `∋` on sets `elemsDen ≫ memDen`, as the generated `.rel` bodies spell them
    lean theorem lamSimple' {A B : Obj} (R : _root_.Rel A.El B.El) :
        (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°)° ≫ (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) ≤ 𝟙 (Obj.set B).El :=
      fun s t ⟨a, h1, h2⟩ => Rel.Lang.set_ext.2 fun b =>
        ((Rel.Lang.lamSet_iff R a s).1 h1 b).trans ((Rel.Lang.lamSet_iff R a t).1 h2 b).symm
    lean theorem singletonMapMonic' {A : Obj} :
        (Rel.Lang.lamDen (𝟙 A.El) ≫ Rel.Lang.elemsDen°) ≫ (Rel.Lang.lamDen (𝟙 A.El) ≫ Rel.Lang.elemsDen°)° ≤ 𝟙 A.El :=
      fun a a' ⟨s, h1, h2⟩ => (((Rel.Lang.lamSet_iff _ a' s).1 h2 a).1 (((Rel.Lang.lamSet_iff _ a s).1 h1 a).2 rfl)).symm
    lean theorem lamOfMap' {A B : Obj} (f : _root_.Rel A.El B.El) (hd : dom f = 𝟙 A.El) (hs : f° ≫ f ≤ 𝟙 B.El) :
        Rel.Lang.lamDen f ≫ Rel.Lang.elemsDen° = f ≫ (Rel.Lang.lamDen (𝟙 B.El) ≫ Rel.Lang.elemsDen°) :=
      Core.Rel.ext fun a s => by
        obtain ⟨⟨_, b⟩, ⟨_, hb⟩, _⟩ : dom f a a := by rw [hd]
        have one (c) (hc : f a c) : c = b := hs _ _ ⟨a, hc, hb⟩
        rw [Rel.Lang.lamSet_iff]
        constructor
        · intro h
          exact ⟨b, hb, (Rel.Lang.lamSet_iff _ b s).2 fun c => ⟨fun hc => (one c ((h c).1 hc)).symm, fun e => (h c).2 (e ▸ hb)⟩⟩
        · rintro ⟨b', hb', ht⟩ c
          obtain rfl := one b' hb'
          have ht' := (Rel.Lang.lamSet_iff _ _ s).1 ht c
          exact ⟨fun hc => ht'.1 hc ▸ hb', fun hc => ht'.2 (one c hc).symm⟩

-- not ported: Λ_is_map' (entire half): `dom(Λ(R)) = 𝟙` holds only for a flat target `β` (finite, ordered by `Obj.key`), and `β` is a type variable here; as a premise it would restate the conclusion
-- not ported: simple_le_Λ_eps: `[β]` holds every list, `Λ` only strictly ascending ones, so a simple `F : α ⟶ [β]` returning an unsorted list is not below `Λ(F∋)`
-- not ported: symm_div_eq_Λ_comp: `÷` is the division bounded by the universes `UB`, `UC` of the objects (§3.5), whose side conditions have no counterpart in the allegory identity; the elaborator fixes them per type, so the law has no statement over type variables
-- not ported: subset_eq_recip_supset: the Prelude defines no `⊆`, `⊇` (the freyd `subset`, `supset`), so the law has nothing to state

end Rel.Programs
