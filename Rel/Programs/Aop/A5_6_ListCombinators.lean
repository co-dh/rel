import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_6_ListCombinators
import Rel.Programs.Aop.A4_6
import Rel.Programs.Aop.A5_3

/-! # List-combinator laws of freyd `AOP/A5_6_ListCombinators.lean`, in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it (`Rel/Lang/Laws/AopA5_6_ListCombinators.lean`). -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA5_6_ListCombinators where
    theorem lamProdNiCons(R : A ⟶ B, S : B ⟶ C) if dom(Λ(R)) = 𝟙 then Λ(R S) = Λ(R)E(S) by Rel.Lang.Tm.lamE_den  -- Freyd.Alg.RelSet.ListRel.Λ_prod_ni_cons (R = 𝟙×∋, S = cons), 05-datatypes.typ:648
    lean theorem lamProdNiCons' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El)
        (h : dom.rel (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        Rel.Lang.lamDen (R ≫ S) ≫ Rel.Lang.elemsDen° =
          (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) ≫
            (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ S) ≫ Rel.Lang.elemsDen°) :=
      (absorption' R S h).symm
    theorem lamNilSingleton : nil Λ(𝟙) = Λ(nil) by Rel.Lang.Tm.lamNilSingleton_den  -- Freyd.Alg.RelSet.ListRel.Λ_nil_singleton (nil : 1 ⟶ [α], singletonMap = Λ(𝟙)), 05-datatypes.typ:695
    lean theorem lamNilSingleton' {A B : Obj} :
        Rel.Lang.nilDen (A := A) (B := B) ≫ (Rel.Lang.lamDen (𝟙 _) ≫ Rel.Lang.elemsDen°) =
          Rel.Lang.lamDen (Rel.Lang.nilDen (A := A) (B := B)) ≫ Rel.Lang.elemsDen° := by
      have e := Rel.Lang.lamDen_graph_comp (Y := B.arr) (Y' := A) (fun _ => []) (𝟙 _)
      rw [Relation.comp_eq] at e
      rw [← Relation.comp_assoc, Rel.Lang.nilDen, e]
    theorem prodNiUnionDist : ⟨π₁, π₂ ∋⟩ (cons ∪ π₂) = (⟨π₁, π₂ ∋⟩ cons) ∪ (⟨π₁, π₂ ∋⟩ π₂) by Rel.Lang.Tm.compJoin_den  -- Freyd.Alg.RelSet.ListRel.prod_ni_union_dist (𝟙×∋ written ⟨π₁, π₂ ∋⟩), 05-datatypes.typ:647
    lean theorem prodNiUnionDist' {A B C : Type} (R : _root_.Rel A B) (S T : _root_.Rel B C) :
        R ≫ (S ⊔ T) = (R ≫ S) ⊔ (R ≫ T) :=
      Core.Rel.ext fun _ _ => ⟨fun ⟨b, hr, hs⟩ => hs.elim (fun h => Or.inl ⟨b, hr, h⟩) fun h => Or.inr ⟨b, hr, h⟩,
        fun h => h.elim (fun ⟨b, hr, h⟩ => ⟨b, hr, Or.inl h⟩) fun ⟨b, hr, h⟩ => ⟨b, hr, Or.inr h⟩⟩
    theorem prodNiProjSlide : ⟨π₁, π₂ ∋⟩ π₂ = π₂ ∋ by Rel.Lang.Tm.pairOutr_den  -- Freyd.Alg.RelSet.ListRel.prod_ni_proj_slide, 05-datatypes.typ:701
    lean theorem prodNiProjSlide' {B C D : Type} (S : _root_.Rel (B × C) D) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst) S ≫ Core.Rel.graph Prod.snd = S :=
      Core.Rel.ext fun a d => ⟨fun ⟨_, ⟨_, hy⟩, hd⟩ => by subst hd; exact hy, fun h => ⟨(a.1, d), ⟨rfl, h⟩, rfl⟩⟩
    -- Freyd.Alg.RelSet.ListRel.prod_ni_union_slide, 05-datatypes.typ:656
    lean theorem prodNiUnionSlide' {«prodNiUnionSlide#0» : Obj}  : Eq (α := _root_.Rel («prodNiUnionSlide#0».El × List (List «prodNiUnionSlide#0».El)) (List «prodNiUnionSlide#0».El)) (Relation.Comp (β := «prodNiUnionSlide#0».El × List «prodNiUnionSlide#0».El) (Core.Rel.rprodMap Eq (@Lang.memDen «prodNiUnionSlide#0».arr)) (Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.rprodMap Eq (@Lang.memDen «prodNiUnionSlide#0».arr) ≫ Core.Rel.graph Prod.snd) (Relation.Comp (β := «prodNiUnionSlide#0».El × List «prodNiUnionSlide#0».El) (Core.Rel.rprodMap Eq (@Lang.memDen «prodNiUnionSlide#0».arr)) (Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd ≫ @Lang.memDen «prodNiUnionSlide#0».arr) := calc
        (Relation.Comp (β := («prodNiUnionSlide#0».prod «prodNiUnionSlide#0».arr).El) (Core.Rel.rprodMap Eq (@Lang.memDen «prodNiUnionSlide#0».arr)) (Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.rprodMap Eq (@Lang.memDen «prodNiUnionSlide#0».arr) ≫ Core.Rel.graph Prod.snd : _root_.Rel («prodNiUnionSlide#0».El × List (List «prodNiUnionSlide#0».El)) (List «prodNiUnionSlide#0».El))
        _ = (Relation.Comp (β := («prodNiUnionSlide#0».prod «prodNiUnionSlide#0».arr).El) (Core.Rel.rprodMap Eq (@Lang.memDen «prodNiUnionSlide#0».arr)) (Core.Rel.graph fun p => p.1 :: p.2) ⊔ Core.Rel.graph Prod.snd ≫ @Lang.memDen «prodNiUnionSlide#0».arr : _root_.Rel («prodNiUnionSlide#0».El × List (List «prodNiUnionSlide#0».El)) (List «prodNiUnionSlide#0».El)) := by rel_step [] (prodNiProjSlide.rel («prodNiProjSlide#0» := «prodNiUnionSlide#0») («prodNiProjSlide#1» := «prodNiUnionSlide#0».arr))
    theorem lamProjNi : Λ(π₂ ∋) = π₂ Λ(∋) by Rel.Lang.Tm.lamOutr_den  -- Freyd.Alg.RelSet.ListRel.Λ_proj_ni, STRONGER FORM: Λ(∋) = setify is not 𝟙 on an array that is not a set, so the right side keeps Λ(∋), 05-datatypes.typ:657
    lean theorem lamProjNi' {B C D : Obj} (R : _root_.Rel C.El D.El) :
        Rel.Lang.lamDen (A := B.prod C) (Core.Rel.graph (Prod.snd : B.El × C.El → C.El) ≫ R) ≫ Rel.Lang.elemsDen° =
          Core.Rel.graph (Prod.snd : B.El × C.El → C.El) ≫ (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) := by
      rw [Rel.Lang.lamDen_graph_comp (Y := C) (Y' := B.prod C), Relation.comp_assoc]
    -- Freyd.Alg.RelSet.ListRel.Λ_prod_ni_proj, STRONGER FORM as lamProjNi, 05-datatypes.typ:653
    lean theorem lamProdNiProj' {«lamProdNiProj#0» «lamProdNiProj#1» : Obj}  : Eq (α := _root_.Rel («lamProdNiProj#0».El × List «lamProdNiProj#1».El) { l : List «lamProdNiProj#1».El // List.Pairwise (ordVia «lamProdNiProj#1».ElK «lamProdNiProj#1».El) l }) (Relation.Comp (β := List «lamProdNiProj#1».El) (@Lang.lamDen («lamProdNiProj#0».prod «lamProdNiProj#1».arr) «lamProdNiProj#1» (Core.Rel.rprodMap Eq (@Lang.memDen «lamProdNiProj#1») ≫ Core.Rel.graph Prod.snd)) (@Lang.elemsDen «lamProdNiProj#1»)°) (Core.Rel.graph Prod.snd ≫ @setify.rel «lamProdNiProj#1») := calc
        (Relation.Comp (β := «lamProdNiProj#1».arr.El) (@Lang.lamDen («lamProdNiProj#0».prod «lamProdNiProj#1».arr) «lamProdNiProj#1» (Core.Rel.rprodMap Eq (@Lang.memDen «lamProdNiProj#1») ≫ Core.Rel.graph Prod.snd)) (@Lang.elemsDen «lamProdNiProj#1»)° : _root_.Rel («lamProdNiProj#0».El × List «lamProdNiProj#1».El) { l : List «lamProdNiProj#1».El // List.Pairwise (ordVia «lamProdNiProj#1».ElK «lamProdNiProj#1».El) l })
        _ = (Relation.Comp (β := «lamProdNiProj#1».arr.El) (@Lang.lamDen («lamProdNiProj#0».prod «lamProdNiProj#1».arr) «lamProdNiProj#1» (Core.Rel.graph Prod.snd ≫ @Lang.memDen «lamProdNiProj#1»)) (@Lang.elemsDen «lamProdNiProj#1»)° : _root_.Rel («lamProdNiProj#0».El × List «lamProdNiProj#1».El) { l : List «lamProdNiProj#1».El // List.Pairwise (ordVia «lamProdNiProj#1».ElK «lamProdNiProj#1».El) l }) := by rel_step [] (prodNiProjSlide.rel («prodNiProjSlide#0» := «lamProdNiProj#0») («prodNiProjSlide#1» := «lamProdNiProj#1»))
        _ = (Core.Rel.graph Prod.snd ≫ @setify.rel «lamProdNiProj#1» : _root_.Rel («lamProdNiProj#0».El × List «lamProdNiProj#1».El) { l : List «lamProdNiProj#1».El // List.Pairwise (ordVia «lamProdNiProj#1».ElK «lamProdNiProj#1».El) l }) := by rel_step [setify] (lamProjNi.rel («lamProjNi#0» := «lamProdNiProj#0») («lamProjNi#1» := «lamProdNiProj#1»))
    theorem sumMapJunc(R : A ⟶ B, S : A' ⟶ B', P : B ⟶ C, Q : B' ⟶ C) : [R inl, S inr] [P, Q] = [R P, S Q] by Rel.Lang.Tm.sumMapJunc_den  -- Freyd.Alg.RelSet.ListRel.subseq_alg_sum_map and subseq_alg_sum_junc (F(∋) is the sum map 𝟙+(𝟙×∋)), STRONGER FORM: R S P Q any relations, 05-datatypes.typ:675,679
    lean theorem sumMapJunc' {α α' β β' γ : Type} (R : _root_.Rel α β) (S : _root_.Rel α' β') (P : _root_.Rel β γ)
        (Q : _root_.Rel β' γ) :
        Core.Rel.junc (R ≫ Core.Rel.inl) (S ≫ Core.Rel.inr) ≫ Core.Rel.junc P Q = Core.Rel.junc (R ≫ P) (S ≫ Q) := by
      rw [Core.Rel.junc_comp, Relation.comp_assoc, Relation.comp_assoc, Core.Rel.inl_junc, Core.Rel.inr_junc]
    theorem subseqAlgLam :Λ([𝟙 inl, ⟨π₁, π₂ ∋⟩ inr] [nil, cons ∪ π₂]) = [nil Λ(𝟙), Λ(⟨π₁, π₂ ∋⟩ (cons ∪ π₂))] by Rel.Lang.Tm.subseqAlgLam_den  -- Freyd.Alg.RelSet.ListRel.subseq_alg_Λ (F(∋) = 𝟙+(𝟙×∋), via sumMapJunc), 05-datatypes.typ:660
    lean theorem subseqAlgLam' {N C D E : Obj} (X : _root_.Rel C.El D.El) (S : _root_.Rel D.El E.arr.El) :
        Rel.Lang.lamDen (A := N.sum C) (Core.Rel.junc (𝟙 _ ≫ Core.Rel.inl) (X ≫ Core.Rel.inr) ≫
            Core.Rel.junc (Rel.Lang.nilDen (A := N) (B := E)) S) ≫ Rel.Lang.elemsDen° =
          Core.Rel.junc (Rel.Lang.nilDen ≫ (Rel.Lang.lamDen (𝟙 _) ≫ Rel.Lang.elemsDen°))
            (Rel.Lang.lamDen (X ≫ S) ≫ Rel.Lang.elemsDen°) := by
      rw [sumMapJunc', Relation.eq_comp, aopA5_3.lamJunc.rel, lamNilSingleton']
    theorem subseqAlgLamNil(T : B ⟶ [[A]]) : [Λ(nil), Λ(T)] = [nil Λ(𝟙), Λ(T)] by Rel.Lang.Tm.lamNilJunc_den
    lean theorem subseqAlgLamNil' {N D E : Obj} (U : _root_.Rel D.El (Obj.set E.arr).El) :
        Core.Rel.junc (Rel.Lang.lamDen (Rel.Lang.nilDen (A := N) (B := E)) ≫ Rel.Lang.elemsDen°) U =
          Core.Rel.junc (Rel.Lang.nilDen ≫ (Rel.Lang.lamDen (𝟙 _) ≫ Rel.Lang.elemsDen°)) U := by
      rw [lamNilSingleton']
    -- `cpr`, `cpl`, `cpp` (B&dM p.125) are left folds `loop` whose state keeps the argument the step reads (`a`, `b`, `y`): a seed that depends on the input, which `⦇e, S⦈` cannot carry
    cpr : A×[B] ⟶ [A×B] ≜ ⟨⟨π₁, nil⟩, π₂⟩ loop(⟨π₁π₁, ⟨π₁π₂, ⟨π₁π₁, π₂⟩⟩snoc⟩) π₂
    cpl : [A]×B ⟶ [A×B] ≜ ⟨⟨π₂, nil⟩, π₁⟩ loop(⟨π₁π₁, ⟨π₁π₂, ⟨π₂, π₁π₁⟩⟩snoc⟩) π₂
    cpp : [A]×[B] ⟶ [A×B] ≜ ⟨⟨π₂, nil⟩, π₁⟩ loop(⟨π₁π₁, ⟨π₁π₂, ⟨π₂, π₁π₁⟩cpr⟩cat⟩) π₂
    theorem setifyCpr : cpr Λ(∋) = ⟨π₁, π₂ Λ(∋)⟩ Λ(⟨π₁, π₂ ∋⟩) by Rel.Lang.Tm.setifyCpr_den  -- Freyd.Alg.RelSet.ListRel.setify_cpr (setify = Λ(∋); 𝟙×∋ written ⟨π₁, π₂ ∋⟩), 05-datatypes.typ:588
    theorem setifyCpl : cpl Λ(∋) = ⟨π₁ Λ(∋), π₂⟩ Λ(⟨π₁ ∋, π₂⟩) by Rel.Lang.Tm.setifyCpl_den  -- Freyd.Alg.RelSet.ListRel.setify_cpl (∋×𝟙 written ⟨π₁ ∋, π₂⟩), 05-datatypes.typ:587
    theorem setifyCpp(U : [A] ⟶ P(A), V : [B] ⟶ P(B)) if U = Λ(∋), V = Λ(∋), dom(U) = 𝟙, dom(V) = 𝟙 then cpp Λ(∋) = ⟨π₁ U, π₂ V⟩ Λ(⟨π₁ ∋, π₂ ∋⟩) by Rel.Lang.Tm.setifyCpp_den  --Freyd.Alg.RelSet.ListRel.setify_cpp (∋×∋ written ⟨π₁ ∋, π₂ ∋⟩), PREMISES dom(Λ(∋)) = 𝟙 at [α] and [β]: Λ(∋) has no set where an atom type ties in Obj.lt, and cpp with one empty argument has no use for the other, 05-datatypes.typ:587
    lean theorem setifyCpr' {A B : Obj} :
        cpr.rel (X0 := A) (X1 := B) ≫ (Rel.Lang.lamDen (Rel.Lang.memDen (A := .prod A B)) ≫ Rel.Lang.elemsDen°) =
          Core.Rel.rpair (Core.Rel.graph Prod.fst)
              (Core.Rel.graph Prod.snd ≫ (Rel.Lang.lamDen (Rel.Lang.memDen (A := B)) ≫ Rel.Lang.elemsDen°)) ≫
            (Rel.Lang.lamDen (A := .prod A (.set B)) (B := .prod A B) (Core.Rel.rpair (Core.Rel.graph Prod.fst)
              (Core.Rel.graph Prod.snd ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen))) ≫ Rel.Lang.elemsDen°) := by
      refine Rel.Lang.setLamDen_transfer (Y := .prod A (.arr B)) (Y' := .prod A (.set B)) (C := .prod A B)
        (fun p => (p.1, p.2.1)) (Rel.Lang.setifyCprList (A := A) (B := B) fun a ys l => ?_)
        (Core.Rel.ext fun _ y => ?_) (Core.Rel.ext fun _ _ => ?_)
      · refine Iff.trans ?_ (Rel.Lang.cprDen_iff (T := ?T) ?hT a ys l)
        · simp only [Rel.Lang.loopDen, Relation.comp_assoc]; exact Iff.rfl
        case hT => intro s y w; simp [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, Prod.ext_iff]
      · simp only [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, flip, exists_eq_left, exists_eq_right]
        exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun ⟨h1, h2⟩ => ⟨(y.1, B.setOf y.2 ((Rel.Lang.lamDen_iff _ _ _).1 h2).1),
          ⟨h1, h2⟩, rfl⟩⟩
      · simp only [Rel.Lang.elemsDen, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, exists_eq_left]
    lean theorem setifyCpl' {A B : Obj} :
        cpl.rel (X0 := A) (X1 := B) ≫ (Rel.Lang.lamDen (Rel.Lang.memDen (A := .prod A B)) ≫ Rel.Lang.elemsDen°) =
          Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ (Rel.Lang.lamDen (Rel.Lang.memDen (A := A)) ≫ Rel.Lang.elemsDen°))
              (Core.Rel.graph Prod.snd) ≫
            (Rel.Lang.lamDen (A := .prod (.set A) B) (B := .prod A B) (Core.Rel.rpair
              (Core.Rel.graph Prod.fst ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)) (Core.Rel.graph Prod.snd)) ≫
                Rel.Lang.elemsDen°) := by
      refine Rel.Lang.setLamDen_transfer (Y := .prod (.arr A) B) (Y' := .prod (.set A) B) (C := .prod A B)
        (fun p => (p.1.1, p.2)) (Rel.Lang.setifyCplList (A := A) (B := B) fun xs b l => ?_)
        (Core.Rel.ext fun _ y => ?_) (Core.Rel.ext fun _ _ => ?_)
      · refine Iff.trans ?_ (Rel.Lang.cplDen_iff (T := ?T) ?hT xs b l)
        · simp only [Rel.Lang.loopDen, Relation.comp_assoc]; exact Iff.rfl
        case hT => intro s y w; simp [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, Prod.ext_iff]
      · simp only [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, flip, exists_eq_left, exists_eq_right]
        exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun ⟨h1, h2⟩ => ⟨(A.setOf y.1 ((Rel.Lang.lamDen_iff _ _ _).1 h1).1, y.2),
          ⟨h1, h2⟩, rfl⟩⟩
      · simp only [Rel.Lang.elemsDen, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, exists_eq_left]
    theorem subseqCata : subseq = ⦇nil, cons ∪ π₂⦈ʳ by Rel.Lang.Tm.subseqCata_den  -- Freyd.Alg.RelSet.ListRel.subseq_cata (the prelude's snoc fold = the cons fold), 05-datatypes.typ:547, 07-optimisation.typ:909, 08-thinning.typ:631

-- ported: Λ_nil_singleton (05-datatypes.typ:695), Λ_prod_ni_cons (05:648), prod_ni_union_dist (05:647), prod_ni_proj_slide (05:701), prod_ni_union_slide (05:656), Λ_proj_ni (05:657, stronger), Λ_prod_ni_proj (05:653, stronger), subseq_alg_sum_map (05:679), subseq_alg_sum_junc (05:675), subseq_alg_Λ (05:660), subseq_alg_Λ_nil (05:693), subseq_cata (05:547, 07:909, 08:631; via Tm.subseqDef_den), setify_cpr (05:588), setify_cpl (05:587), setify_cpp (05:587, with the two dom(Λ(∋)) = 𝟙 premises)
-- not ported: alphaR_eq_junc (07-optimisation.typ:443): the initial algebra `[nil, cons]` is the fold's own seed pair, a syntactic identity
-- not ported: concat_cata (05-datatypes.typ:568), sum_cata_nat (03-applications.typ:21): the prelude defines `concat`, `sum` as these folds, so the statement is a syntactic identity
-- not ported: list_cata (05-datatypes.typ:542), cplist_cata (05:603), cp_list (05:598), cp_list_alg (05:598): `L(R)` and `cpMap listRelator` are definitions as the very fold `⦇nil,(R×𝟙)cons⦈`; `cp` is a relator-indexed family and `cp_list` needs `powerRel`

-- not ported: setify_ni_iff (08-thinning.typ:421): `↔` of pointwise membership (inlistP), a statement about elements not a relation law
-- not ported: partition_concat (05:563), concat_glue (05:611): `partition`, `glue` are not in the prelude and freyd defines them by `∃` over the split; stating them means defining them as these very folds
-- not ported: segment_eq (07:708): `mss.segment` is defined as `suffix prefix` in Rel/Programs/Mss.lean, so the statement is a syntactic identity
-- not ported: suffix_cat (05:558): `suffix` is defined as `cat° π₂` in the prelude (Prelude.lean:71), a syntactic identity
-- not ported: prefix_cat (05:553, 07:508), prefix_cata (05:552, 07:457): `prefix` is the prelude fold, already stated in Rel/Programs/Prefix.lean (prefixRow / prefixFold)
-- not ported: prefix_cancel (07:481): `α prefix = F(prefix) prefAlg` needs `prefAlg` defined, and it is `foldCancel` (Laws/AopA5_5) at the prefix fold, whose algebra is freyd's alone
-- not ported: prefixP_iff_append (07:489): `∀`/`∃` over elements with `++`, a pointwise iff, not a relation law
-- not ported: length_cata (03:26), pair_sum_length_cata (03:49): prelude length/sum at a generic result object do not elaborate (lessons A9_1), and `length` is a Lean function used as a relation
-- not ported: total_eq (08:628): `graph (total f) = L(graph f) sum` with a Lean function `f : A → Int` as a relation and `sum` at Int; needs `L(R)` defined and a numeric object
-- not ported: listRelator_obj (03:17, 05:537): an equation of objects (`listRelator.obj A = dList A`), no relation
-- not ported: subseq_alg_Λ_junc (05:688): `Λ([R,S]) = [Λ(R), Λ(S)]` is the theorem `lamJunc` of Rel/Programs/Aop/A5_3.lean, cited not restated
-- not ported: subseq_alg_join (05:704), Λ_prod_ni_union (05:725), subseq_alg_transpose (05:737), Λ_subseq (05:634): the right side uses the power-object union `cup` and `powerRel`/`Λ_relCata`, neither has a closed term (lessons A5_4, A7_1est)

end Rel.Programs
