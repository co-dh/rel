import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA7_7_Filter

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA7_7_Filter where
    subseqC : [A] ⟶ [A] ≜ ⦇nil, cons ∪ π₂⦈ʳ   -- freyd's `subseq` on cons lists (the prelude's `subseq` is the same relation, a snoc fold)
    -- Stronger form of filter_alg_comm / filter_alg: `p` is any relation, not only a coreflexive (`pcons p` is `⟨π₁ p, π₂⟩cons`)
    theorem filterAlgComm(p : A ⟶ A) : subseqC L(p) = nil°nil ∪ (cons°(𝟙×(subseqC L(p)))(⟨π₁ p, π₂⟩cons ∪ π₂)) by Rel.Lang.Tm.filterAlgComm_den  -- Freyd.Alg.RelSet.Filter.filter_alg_comm, 07-optimisation.typ:538
    -- the right side is one `foldrStep`: seed `ran(nil)`, step `⟨π₁ p, π₂⟩cons ∪ π₂`
    lean theorem filterAlgComm' {A : Obj} (p : _root_.Rel A.El A.El) :
        subseqC ≫ Rel.Lang.listRelator.map p = Rel.Lang.foldrStep (𝟙 _ ⊓ (Rel.Lang.nilDen (A := .one))° ≫ Rel.Lang.nilDen)
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ⊔ Core.Rel.graph Prod.snd)
          (subseqC ≫ Rel.Lang.listRelator.map p) := by
      have ran : ∀ v : List A.El, (∃ a, (𝟙 _ ⊓ (Rel.Lang.nilDen (A := .one) (B := A))° ≫ Rel.Lang.nilDen) a v) ↔ v = [] :=
        fun v => ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨v, rfl, (), h, h⟩⟩
      simp only [← Rel.Lang.mapDen_eq_listRelator]
      exact (Rel.Lang.filtSubseq_fix ran ran (fun _ _ _ => Iff.rfl) fun x u w =>
        ⟨fun h => h.imp (fun ⟨⟨a, _⟩, ⟨⟨_, rfl, hp⟩, rfl⟩, e⟩ => ⟨a, hp, e⟩) id,
          fun h => h.imp (fun ⟨a, hp, e⟩ => ⟨(a, u), ⟨⟨x, rfl, hp⟩, rfl⟩, e⟩) id⟩).symm
    -- Freyd.Alg.RelSet.Filter.filter_alg, 07-optimisation.typ:539: `filterAlgComm` is the premise of `foldrUP`
    lean theorem filterAlg' {A : Obj} (R0 : _root_.Rel A.El A.El) : Eq (α := _root_.Rel (List A.El) (List A.El)) (Relation.Comp (β := List A.El) (@Lang.foldrDen A A.arr (@ran.rel Obj.one A.arr (@Lang.nilDen Obj.one A)) ((Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd)) (Lang.listRelator.map R0) : List A.El → List A.El → Prop) (@Lang.foldrDen A A.arr (@ran.rel Obj.one A.arr (@Lang.nilDen Obj.one A)) ((Core.Rel.rprodMap R0 Eq ≫ Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd) : _root_.Rel A.arr.El A.arr.El) := calc
        (Relation.Comp (β := A.arr.El) (@Lang.foldrDen A A.arr (@ran.rel Obj.one A.arr (@Lang.nilDen Obj.one A)) ((Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd)) (Lang.listRelator.map R0) : _root_.Rel (List A.El) (List A.El))
        _ = (@Lang.foldrDen A A.arr (@ran.rel Obj.one A.arr (@Lang.nilDen Obj.one A)) ((Core.Rel.rprodMap R0 Eq ≫ Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd) : _root_.Rel (List A.El) (List A.El)) := by rel_step [] (foldrUP.rel (B := A.arr) (A := A) (@Lang.nilDen Obj.one A) ((Core.Rel.rprodMap R0 Eq ≫ Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd) (Relation.Comp (β := A.arr.El) (@Lang.foldrDen A A.arr (@ran.rel Obj.one A.arr (@Lang.nilDen Obj.one A)) ((Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd)) (Lang.listRelator.map R0)) (by rel_step [] (filterAlgComm.rel (A := A) R0)))
    theorem filterMono(p : A ⟶ A, Q : [A] ⟶ [A]) if ⟨π₁, π₂ Q⟩cons ⊑ cons Q then ⟨π₁, π₂ Q⟩(⟨π₁ p, π₂⟩cons ∪ π₂) ⊑ (⟨π₁ p, π₂⟩cons ∪ π₂) Q by Rel.Lang.Tm.filterMono_den  -- Freyd.Alg.RelSet.Filter.filter_mono, 07-optimisation.typ:926
    lean theorem filterMono' {A : Obj} (p : _root_.Rel A.El A.El) (Q : _root_.Rel (Obj.arr A).El (Obj.arr A).El)
        (hQ : Core.Rel.rprodMap (𝟙 A.El) Q ≫ Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ≤
          Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ≫ Q) :
        Core.Rel.rprodMap (𝟙 A.El) Q ≫ (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ⊔ Core.Rel.graph Prod.snd) ≤
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ⊔ Core.Rel.graph Prod.snd) ≫ Q := by
      rintro ⟨x, u⟩ w ⟨⟨x', u'⟩, ⟨hx, hu⟩, ⟨⟨a, v⟩, ⟨⟨m, hm, hp⟩, hv⟩, hw⟩ | hw⟩
      · obtain ⟨_, rfl, hy⟩ := hQ (a, u) (a :: u') ⟨(a, u'), ⟨rfl, hu⟩, rfl⟩
        exact ⟨a :: u, .inl ⟨(a, u), ⟨⟨m, hm.trans hx.symm, hp⟩, rfl⟩, rfl⟩, by subst hv; rw [hw]; exact hy⟩
      · exact ⟨u, .inr rfl, by rw [hw]; exact hu⟩
    -- filterMono is the cons arm of `F(R°) S ⊑ S R°` with `R°` any `Q` such that cons commutes past it (stronger form; `Q = R°`, `R = length ≤ length°`, is an instance); the nil arm `nil ⊑ nil Q` is that same premise at `Q`

-- not ported: filter_cata_le (Freyd.Alg.RelSet.Filter.filter_cata_le, 07-optimisation.typ:1000): host types List/Nat/Decidable in the statement
-- not ported: filter_entire (07-optimisation.typ:1014), filter_eq_cata (07-optimisation.typ:880), filter_simple (07-optimisation.typ:1015), filter_step (07-optimisation.typ:955): host types List/Nat/Decidable in the statement, and `filter` needs `R = length ≤ length°` which has no universe at `[α]`
-- not ported: filter_mono_cons (07-optimisation.typ:946), id_le_pi2_lenLE_cons (07-optimisation.typ:919): a Lean function `fun q => q.2` as a relation, and the length preorder `R`

end Rel.Programs
