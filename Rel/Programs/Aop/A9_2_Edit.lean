import Rel.Programs.Prelude
import Rel.Lang.Laws.AopS2_10
import Rel.Lang.Laws.AopA9_2_Edit

/-! # Laws of freyd §9.2 `AOP/A9_2_Edit.lean` (edit distance), in Rel; rows not ported are listed at the end. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA9_2_Edit where
    obj N
    cpy : A ⟶ A+(A+A) ≜ inl
    del : A ⟶ A+(A+A) ≜ inl inr
    ins : A ⟶ A+(A+A) ≜ inr inr
    step : (A+(A+A))×([A]×[A]) ⟶ [A]×[A] ≜ ⟨⟨π₁cpy°,π₂π₁⟩cons,⟨π₁cpy°,π₂π₂⟩cons⟩ ∪ ⟨⟨π₁del°,π₂π₁⟩cons,π₂π₂⟩ ∪ ⟨π₂π₁,⟨π₁ins°,π₂π₂⟩cons⟩
    edit : [A+(A+A)] ⟶ [A]×[A] ≜ ⦇⟨nil,nil⟩, step⦈ʳ
    R(U : [A] ⟶ [A]) : [A] ⟶ [A] ≜ length ≤(N,N) (U length)°
    Rfull : [A+(A+A)] ⟶ [A+(A+A)] ≜ length ≤(N,N) length°
    dropStep : (A+(A+A))×([A+(A+A)]×[A+(A+A)]) ⟶ [A+(A+A)]×[A+(A+A)] ≜ ⟨⟨π₁ (cpy°cpy),π₂π₁⟩cons,⟨π₁cpy°del,π₂π₁⟩cons⟩ ∪ ⟨⟨π₁ (del°del),π₂π₁⟩cons,⟨π₁ (del°del),π₂π₂⟩cons⟩ ∪ ⟨⟨π₁ (ins°ins),π₂π₁⟩cons,π₂π₁⟩
    dropT : [A+(A+A)] ⟶ [A+(A+A)]×[A+(A+A)] ≜ ⦇⟨nil,nil⟩, dropStep⦈ʳ
    dropTgt : [A+(A+A)] ⟶ [A+(A+A)] ≜ dropT π₂
    -- freyd's `edit_dropTgt` is `=`; `drop({(∗,1)})` is partial at `[]` (freyd's maps `[]` to `[]`), so only `⊑` holds
    theorem editDropTgt : edit (𝟙×drop({(∗,1)})) ⊑ dropTgt edit by Rel.Lang.Tm.editDropTgt_den  -- Freyd.Alg.RelSet.Edit.edit_dropTgt, 09-dynamic.typ:433
    -- `R°` at a generic `Q` (stronger form): `R = length ≤(N,N) length°` compares `Int64.ofNat` lengths, which wrap at 2^63, so the rows are stated with what `R°` supplies as premises
    theorem dropTgtLe(Q : [A+(A+A)] ⟶ [A+(A+A)]) if nil°nil ⊑ Q, ⟨π₁, π₂ Q⟩cons ⊑ cons Q, ⟨π₁ cpy°del, π₂⟩cons ⊑ ⟨π₁ (cpy°cpy), π₂⟩cons Q, ⟨π₁ (ins°ins), π₂⟩π₂ ⊑ ⟨π₁ (ins°ins), π₂⟩cons Q then dropTgt ⊑ Q by Rel.Lang.Tm.dropTgtLe_den  -- Freyd.Alg.RelSet.Edit.dropTgt_le, 09-dynamic.typ:434
    theorem editTailSnd(Q : [A+(A+A)] ⟶ [A+(A+A)]) if dropTgt ⊑ Q then edit (𝟙×drop({(∗,1)})) ⊑ Q edit by Rel.Lang.Tm.editTailSnd_den  -- Freyd.Alg.RelSet.Edit.edit_tail_snd, 09-dynamic.typ:449
    dropStepS : (A+(A+A))×([A+(A+A)]×[A+(A+A)]) ⟶ [A+(A+A)]×[A+(A+A)] ≜ ⟨⟨π₁ (cpy°cpy),π₂π₁⟩cons,⟨π₁cpy°ins,π₂π₁⟩cons⟩ ∪ ⟨⟨π₁ (del°del),π₂π₁⟩cons,π₂π₁⟩ ∪ ⟨⟨π₁ (ins°ins),π₂π₁⟩cons,⟨π₁ (ins°ins),π₂π₂⟩cons⟩
    dropS : [A+(A+A)] ⟶ [A+(A+A)]×[A+(A+A)] ≜ ⦇⟨nil,nil⟩, dropStepS⦈ʳ
    dropSrc : [A+(A+A)] ⟶ [A+(A+A)] ≜ dropS π₂
    Vc : [A]×[A] ⟶ [A]×[A] ≜ suffix×suffix
    -- the rows below iterate `editTailSnd`'s step along `suffix = tail*`, `Q` standing for `R°` (reflexive, transitive)
    theorem editSuffixRight(Q : [A+(A+A)] ⟶ [A+(A+A)]) if dropTgt ⊑ Q, 𝟙 ⊑ Q, Q Q ⊑ Q then edit (𝟙×suffix) ⊑ Q edit by Rel.Lang.Tm.editSuffixRight_den  -- Freyd.Alg.RelSet.Edit.edit_suffix_right, 09-dynamic.typ:517
    theorem editSuffixLeft(Q : [A+(A+A)] ⟶ [A+(A+A)]) if dropSrc ⊑ Q, 𝟙 ⊑ Q, Q Q ⊑ Q then edit (suffix×𝟙) ⊑ Q edit by Rel.Lang.Tm.editSuffixLeft_den  -- Freyd.Alg.RelSet.Edit.edit_suffix_left, 09-dynamic.typ:519
    -- freyd's `V ≜ suffix°×suffix°`: the converse of the row `suffix` at `[α]` has no universe, so `V` is a parameter with
    -- `V° ⊑ Vc` (stronger form); `F(U,V) = 1+(U×V)` is the junction `[𝟙(1) inl, ⟨π₁U,π₂V⟩ inr]`, `U` any (freyd's `⊤`)
    theorem editVrecip(Q : [A+(A+A)] ⟶ [A+(A+A)]) if dropSrc ⊑ Q, dropTgt ⊑ Q, 𝟙 ⊑ Q, Q Q ⊑ Q then edit Vc ⊑ Q edit by Rel.Lang.Tm.editVrecip_den  -- Freyd.Alg.RelSet.Edit.edit_Vrecip, 09-dynamic.typ:357
    theorem editV(V : [A]×[A] ⟶ [A]×[A], Q : [A+(A+A)] ⟶ [A+(A+A)]) if V° ⊑ Vc, dropSrc ⊑ Q, dropTgt ⊑ Q, 𝟙 ⊑ Q, Q Q ⊑ Q then V edit° ⊑ edit° Q° by Rel.Lang.Tm.editV_den  -- Freyd.Alg.RelSet.Edit.edit_V, 09-dynamic.typ:513
    theorem editThinCondition(U : (A+(A+A)) ⟶ (A+(A+A)), V : [A]×[A] ⟶ [A]×[A], Q : [A+(A+A)] ⟶ [A+(A+A)]) if V° ⊑ Vc, dropSrc ⊑ Q, dropTgt ⊑ Q, 𝟙 ⊑ Q, Q Q ⊑ Q, ⟨π₁U, π₂Q°⟩cons ⊑ cons Q° then [𝟙(1) inl, ⟨π₁U,π₂V⟩ inr] [𝟙(1) inl, ⟨π₁,π₂ edit°⟩ inr] [nil, cons] ⊑ [𝟙(1) inl, ⟨π₁,π₂ edit°⟩ inr] [nil, cons] Q° by Rel.Lang.Tm.editThinCondition_den  -- Freyd.Alg.RelSet.Edit.edit_thin_condition, 09-dynamic.typ:509
    -- the `'` rows below cite the `Rel.Lang.*_rel` laws at the program's `.rel`; the iffs read each step and fold as
    -- the host function it computes (seed condition `True`)
    lean theorem stepIff {X0 : Obj} (o : X0.El ⊕ (X0.El ⊕ X0.El)) (p : List X0.El × List X0.El) (w) :
        aopA9_2_Edit.step.rel (X0 := X0) (o, p) w ↔ w = Rel.Lang.editStep o p := by
      delta aopA9_2_Edit.step.rel aopA9_2_Edit.cpy.rel aopA9_2_Edit.del.rel aopA9_2_Edit.ins.rel
      rcases o with c | c | c <;> simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr,
        Function.flip_def, Rel.Lang.editStep, Relation.Comp, Prod.ext_iff, eq_comm]
    lean theorem dropStepIff {X0 : Obj} (o : X0.El ⊕ (X0.El ⊕ X0.El)) (p) (w) :
        aopA9_2_Edit.dropStep.rel (X0 := X0) (o, p) w ↔ w = Rel.Lang.dropStep o p := by
      delta aopA9_2_Edit.dropStep.rel aopA9_2_Edit.cpy.rel aopA9_2_Edit.del.rel aopA9_2_Edit.ins.rel
      rcases o with c | c | c <;> simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr,
        Function.flip_def, Rel.Lang.dropStep, Relation.Comp, Prod.ext_iff, eq_comm]
    lean theorem dropStepSIff {X0 : Obj} (o : X0.El ⊕ (X0.El ⊕ X0.El)) (p) (w) :
        aopA9_2_Edit.dropStepS.rel (X0 := X0) (o, p) w ↔ w = Rel.Lang.dropStepS o p := by
      delta aopA9_2_Edit.dropStepS.rel aopA9_2_Edit.cpy.rel aopA9_2_Edit.del.rel aopA9_2_Edit.ins.rel
      rcases o with c | c | c <;> simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr,
        Function.flip_def, Rel.Lang.dropStepS, Relation.Comp, Prod.ext_iff, eq_comm]
    lean theorem editIff {X0 : Obj} (es : List (X0.El ⊕ (X0.El ⊕ X0.El))) (w) :
        aopA9_2_Edit.edit.rel (X0 := X0) es w ↔ True ∧ w = es.foldr Rel.Lang.editStep ([], []) :=
      (Rel.Lang.foldrDen_fun (E := X0.sum (X0.sum X0)) (V := X0.arr.prod X0.arr) _ (fun _ _ h => Prod.ext h.1 h.2)
        (fun o p w => aopA9_2_Edit.stepIff o p w) es w).trans (and_congr_left' (iff_true_intro ⟨(), rfl, rfl⟩))
    lean theorem dropTIff {X0 : Obj} (es : List (X0.El ⊕ (X0.El ⊕ X0.El))) (w) :
        aopA9_2_Edit.dropT.rel (X0 := X0) es w ↔ True ∧ w = es.foldr Rel.Lang.dropStep ([], []) :=
      (Rel.Lang.foldrDen_fun (E := X0.sum (X0.sum X0)) (V := (X0.sum (X0.sum X0)).arr.prod (X0.sum (X0.sum X0)).arr) _
        (fun _ _ h => Prod.ext h.1 h.2) (fun o p w => aopA9_2_Edit.dropStepIff o p w) es w).trans
        (and_congr_left' (iff_true_intro ⟨(), rfl, rfl⟩))
    lean theorem dropSIff {X0 : Obj} (es : List (X0.El ⊕ (X0.El ⊕ X0.El))) (w) :
        aopA9_2_Edit.dropS.rel (X0 := X0) es w ↔ True ∧ w = es.foldr Rel.Lang.dropStepS ([], []) :=
      (Rel.Lang.foldrDen_fun (E := X0.sum (X0.sum X0)) (V := (X0.sum (X0.sum X0)).arr.prod (X0.sum (X0.sum X0)).arr) _
        (fun _ _ h => Prod.ext h.1 h.2) (fun o p w => aopA9_2_Edit.dropStepSIff o p w) es w).trans
        (and_congr_left' (iff_true_intro ⟨(), rfl, rfl⟩))
    lean theorem editDropTgt' {X0 : Obj} :
        aopA9_2_Edit.edit.rel (X0 := X0) ≫ Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 _)
        (Core.Rel.graph Prod.snd ≫ prelude.drop.rel (Core.Rel.graph fun _ => 1)) ≤
          aopA9_2_Edit.dropTgt.rel ≫ aopA9_2_Edit.edit.rel :=
      Rel.Lang.editDropTgt_rel aopA9_2_Edit.editIff aopA9_2_Edit.dropTIff id
        fun _ _ h => (Rel.Lang.dropRel_one _ _).1 h
    lean theorem dropTgtLe' {X0 : Obj}
        (Q : _root_.Rel (List (X0.El ⊕ (X0.El ⊕ X0.El))) (List (X0.El ⊕ (X0.El ⊕ X0.El))))
        (h0 : (Rel.Lang.nilDen (A := .one) (B := X0.sum (X0.sum X0)))° ≫
          Rel.Lang.nilDen (B := X0.sum (X0.sum X0)) ≤ Q)
        (h1 : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫
          Core.Rel.graph (fun p => p.1 :: p.2) ≤
          Core.Rel.graph (fun p => p.1 :: p.2) ≫ Q)
        (h2 : Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ aopA9_2_Edit.cpy.rel° ≫ aopA9_2_Edit.del.rel) 
          (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph (fun p => p.1 :: p.2) ≤
          Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ aopA9_2_Edit.cpy.rel° ≫ aopA9_2_Edit.cpy.rel) 
          (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph (fun p => p.1 :: p.2) ≫ Q)
        (h3 : Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ aopA9_2_Edit.ins.rel° ≫ aopA9_2_Edit.ins.rel) 
          (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph Prod.snd ≤
          Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ aopA9_2_Edit.ins.rel° ≫ aopA9_2_Edit.ins.rel) 
          (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph (fun p => p.1 :: p.2) ≫ Q) :
        aopA9_2_Edit.dropTgt.rel ≤ Q := by
      delta aopA9_2_Edit.cpy.rel aopA9_2_Edit.del.rel aopA9_2_Edit.ins.rel at h2 h3
      refine Rel.Lang.dropTgtLe_rel aopA9_2_Edit.dropTIff (fun _ => h0 [] [] ⟨(), rfl, rfl⟩)
        (fun o es fs h => by obtain ⟨_, rfl, h⟩ := h1 (o, es) (o :: fs) ⟨(o, fs), ⟨rfl, es, rfl, h⟩, rfl⟩; exact h)
        (fun a es => ?_) (fun a es => ?_)
      · simpa [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, Function.flip_def] using
          h2 (.inl a, es) (.inr (.inl a) :: es)
      · simpa [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, Function.flip_def] using
          h3 (.inr (.inr a), es) es
    lean theorem editTailSnd' {X0 : Obj}
        (Q : _root_.Rel (List (X0.El ⊕ (X0.El ⊕ X0.El))) (List (X0.El ⊕ (X0.El ⊕ X0.El))))
        (hQ : aopA9_2_Edit.dropTgt.rel ≤ Q) : aopA9_2_Edit.edit.rel ≫ Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 _)
          (Core.Rel.graph Prod.snd ≫ prelude.drop.rel (Core.Rel.graph fun _ => 1)) ≤ Q ≫ aopA9_2_Edit.edit.rel :=
      fun a b h => let ⟨c, hc, hb⟩ := aopA9_2_Edit.editDropTgt' a b h; ⟨c, hQ _ _ hc, hb⟩
    lean theorem editSuffixRight' {X0 : Obj}
        (Q : _root_.Rel (List (X0.El ⊕ (X0.El ⊕ X0.El))) (List (X0.El ⊕ (X0.El ⊕ X0.El))))
        (hT : aopA9_2_Edit.dropTgt.rel ≤ Q) (h1 : 𝟙 _ ≤ Q) (h2 : Q ≫ Q ≤ Q) :
        aopA9_2_Edit.edit.rel ≫ Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 _)
          (Core.Rel.graph Prod.snd ≫ Rel.Lang.splitDen false X0.El) ≤ Q ≫ aopA9_2_Edit.edit.rel :=
      Rel.Lang.editSuffixRight_rel aopA9_2_Edit.editIff aopA9_2_Edit.dropTIff id hT h1 h2
        fun _ _ ⟨⟨_, rfl, h⟩, _, rfl, h'⟩ => ⟨h.symm, by simpa using (Rel.Lang.splitDen_iff false _ _).1 h'⟩
    lean theorem editSuffixLeft' {X0 : Obj}
        (Q : _root_.Rel (List (X0.El ⊕ (X0.El ⊕ X0.El))) (List (X0.El ⊕ (X0.El ⊕ X0.El))))
        (hS : aopA9_2_Edit.dropSrc.rel ≤ Q) (h1 : 𝟙 _ ≤ Q) (h2 : Q ≫ Q ≤ Q) :
        aopA9_2_Edit.edit.rel ≫ Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ Rel.Lang.splitDen false X0.El)
          (Core.Rel.graph Prod.snd ≫ 𝟙 _) ≤ Q ≫ aopA9_2_Edit.edit.rel :=
      Rel.Lang.editSuffixLeft_rel aopA9_2_Edit.editIff aopA9_2_Edit.dropSIff id hS h1 h2
        fun _ _ ⟨⟨_, rfl, h⟩, _, rfl, h'⟩ => ⟨by simpa using (Rel.Lang.splitDen_iff false _ _).1 h, h'.symm⟩
    lean theorem vcSuffix {X0 : Obj} (p q : List X0.El × List X0.El) (h : aopA9_2_Edit.Vc.rel p q) :
        q.1 <:+ p.1 ∧ q.2 <:+ p.2 := by
      obtain ⟨⟨_, rfl, h⟩, _, rfl, h'⟩ := h
      exact ⟨by simpa using (Rel.Lang.splitDen_iff false _ _).1 h, by simpa using (Rel.Lang.splitDen_iff false _ _).1 h'⟩
    lean theorem editVrecip' {X0 : Obj}
        (Q : _root_.Rel (List (X0.El ⊕ (X0.El ⊕ X0.El))) (List (X0.El ⊕ (X0.El ⊕ X0.El))))
        (hS : aopA9_2_Edit.dropSrc.rel ≤ Q) (hT : aopA9_2_Edit.dropTgt.rel ≤ Q) (h1 : 𝟙 _ ≤ Q) (h2 : Q ≫ Q ≤ Q) :
        aopA9_2_Edit.edit.rel ≫ aopA9_2_Edit.Vc.rel ≤ Q ≫ aopA9_2_Edit.edit.rel :=
      Rel.Lang.editVrecip_rel aopA9_2_Edit.editIff aopA9_2_Edit.dropTIff aopA9_2_Edit.dropSIff id id hS hT h1 h2
        aopA9_2_Edit.vcSuffix
    lean theorem editV' {X0 : Obj} (V : _root_.Rel (List X0.El × List X0.El) (List X0.El × List X0.El))
        (Q : _root_.Rel (List (X0.El ⊕ (X0.El ⊕ X0.El))) (List (X0.El ⊕ (X0.El ⊕ X0.El))))
        (hV : V° ≤ aopA9_2_Edit.Vc.rel) (hS : aopA9_2_Edit.dropSrc.rel ≤ Q) (hT : aopA9_2_Edit.dropTgt.rel ≤ Q)
        (h1 : 𝟙 _ ≤ Q) (h2 : Q ≫ Q ≤ Q) : V ≫ aopA9_2_Edit.edit.rel° ≤ aopA9_2_Edit.edit.rel° ≫ Q° :=
      Rel.Lang.editV_rel aopA9_2_Edit.editIff aopA9_2_Edit.dropTIff aopA9_2_Edit.dropSIff id id hS hT h1 h2
        fun p q h => aopA9_2_Edit.vcSuffix q p (hV q p h)
    lean theorem editThinCondition' {X0 : Obj} (U : _root_.Rel (X0.El ⊕ (X0.El ⊕ X0.El)) (X0.El ⊕ (X0.El ⊕ X0.El)))
        (V : _root_.Rel (List X0.El × List X0.El) (List X0.El × List X0.El))
        (Q : _root_.Rel (List (X0.El ⊕ (X0.El ⊕ X0.El))) (List (X0.El ⊕ (X0.El ⊕ X0.El))))
        (hV : V° ≤ aopA9_2_Edit.Vc.rel) (hS : aopA9_2_Edit.dropSrc.rel ≤ Q) (hT : aopA9_2_Edit.dropTgt.rel ≤ Q)
        (h1 : 𝟙 _ ≤ Q) (h2 : Q ≫ Q ≤ Q)
        (hC : Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ U) (Core.Rel.graph Prod.snd ≫ Q°) ≫
            Core.Rel.graph (fun p => p.1 :: p.2) ≤ Core.Rel.graph (fun p => p.1 :: p.2) ≫ Q°) :
        ((Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl)
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ U) (Core.Rel.graph Prod.snd ≫ V) ≫ Core.Rel.inr) ≫
          Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst)
            (Core.Rel.graph Prod.snd ≫ aopA9_2_Edit.edit.rel°) ≫ Core.Rel.inr)) ≫
          Core.Rel.junc (Core.Rel.graph fun _ : Unit => []) (Core.Rel.graph fun p => p.1 :: p.2)) ≤
        (Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rpair (Core.Rel.graph Prod.fst)
            (Core.Rel.graph Prod.snd ≫ aopA9_2_Edit.edit.rel°) ≫ Core.Rel.inr) ≫
          Core.Rel.junc (Core.Rel.graph fun _ : Unit => []) (Core.Rel.graph fun p => p.1 :: p.2)) ≫ Q° :=
      Rel.Lang.editThinCondition_rel aopA9_2_Edit.editIff aopA9_2_Edit.dropTIff aopA9_2_Edit.dropSIff id id hS hT h1 h2
        (fun p q h => aopA9_2_Edit.vcSuffix q p (hV q p h)) hC

-- not ported: F_obj (09-dynamic.typ:335), edit_cata (338), length_cata (349), R_eq (352), V_eq (355): syntactic identities once `edit`, `R`, `V`, `length` are defined as these folds
-- not ported: editFn_dropTgt_of_eq (09-dynamic.typ:403): host pointwise fact about `edit` as a Lean function; its content is `Rel.Lang.editDrop_core`, which `editDropTgt` uses
-- not ported: α_pres_R (09-dynamic.typ:387), edit_mono (505): `cons` is not monotone on `R = length ≤(N,N) length°` (`Int64.ofNat` lengths wrap: `|xs| = 0 ≤ |ys| = 2^63−1`, but `ofNat 1 ≤ ofNat 2^63` fails); at a generic `Q` the row is its own premise
-- not ported: edit_branch (537), edit_body_split (527): `V` and `F(⊤,V)` are statable as in `editThinCondition`; the one blocker is `P((𝟙×X)cons)` / `P(F(X)[nil,cons])`, powerRel at the relation `X` (the fixed point of the body, not a map): `E(f)` stands for `P(f)` only at a map (`estMap`), and `P(Y) = (∋°\(Y∋°)) ∩ ((∋Y)/∋)` does not elaborate (a right division by `∋` needs keys); replacing `P` by `E` on both sides is a different law, not a stronger form
-- not ported: mle_head_column (09-dynamic.typ:596): host functions `mle`, `column`, `head` over `ConsList`, no relation statement

end Rel.Programs
