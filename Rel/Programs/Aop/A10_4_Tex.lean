import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA10_4_Tex

/-! # Laws of freyd §10.4 (`AOP/A10_4_Tex.lean`), in Rel

The Set-model objects of the TeX problem (`Real`, `Interval`, `Decimal`) are host types (`Int × Nat` quotient, `Fin`),
so a statement about them is not a statement about relations. The fusion step (B&dM p.260) is stated for any seeds `e`,
`e'`, steps `S`, `S'` and the relation `R` (freyd's `inrange°`): `e` and `e'` are `1 ⟶ _` and `⦇e,S⦈ʳ` is the fold
over lists of `δ`. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA10_4_Tex where
    -- Freyd.Alg.RelSet.Tex.tex_fusion, 10-greedy.typ:583
    theorem texFusion(e : 1 ⟶ B, S : D×B ⟶ B, e' : 1 ⟶ C, S' : D×C ⟶ C, R : C ⟶ B) if e ⊑ e' R, ⟨π₁,π₂R⟩ S ⊑ S' R then ⦇e, S⦈ʳ ⊑ ⦇e', S'⦈ʳ R by Rel.Lang.Tm.tex_fusion_den
    lean theorem texFusion' {D B C : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (D.prod B).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (S' : _root_.Rel (D.prod C).El C.El) (R : _root_.Rel C.El B.El) (h1 : e ≤ e' ≫ R)
        (h2 : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ R) ≫ S ≤ S' ≫ R) :
        Rel.Lang.foldrDen (𝟙 _ ⊓ e° ≫ e) S ≤ Rel.Lang.foldrDen (𝟙 _ ⊓ e'° ≫ e') S' ≫ R :=
      Rel.Lang.foldrDen_fusion (fun _ ⟨_, _, m, _, hm⟩ => (h1 m _ hm).imp fun w ⟨hw, hR⟩ => ⟨⟨w, rfl, m, hw, hw⟩, hR⟩)
        (fun x w u _ hR hs => h2 (x, w) _ ⟨(x, u), ⟨rfl, w, rfl, hR⟩, hs⟩)
    -- Freyd.Alg.RelSet.Tex.tex_fusion_condition, 10-greedy.typ:44
    theorem texFusionCondition(e : 1 ⟶ B, S : D×B ⟶ B, e' : 1 ⟶ C, S' : D×C ⟶ C, R : C ⟶ B) if e ⊑ e' R, ⟨π₁,π₂R⟩ S ⊑ S' R then [e, ⟨π₁,π₂R⟩ S] ⊑ [e', S'] R by Rel.Lang.Tm.tex_fusion_condition_den
    lean theorem texFusionCondition' {ι β γ δ : Type} (e : _root_.Rel ι β) (S : _root_.Rel (δ × β) β) (e' : _root_.Rel ι γ)
        (S' : _root_.Rel (δ × γ) γ) (R : _root_.Rel γ β) (h1 : e ≤ e' ≫ R)
        (h2 : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ R) ≫ S ≤ S' ≫ R) :
        Core.Rel.junc e (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ R) ≫ S) ≤
          Core.Rel.junc e' S' ≫ R := by
      rw [Core.Rel.junc_comp]; exact Core.Rel.junc_mono h1 h2
    -- Freyd.Alg.RelSet.Tex.tex_greedy, 10-greedy.typ:46
    theorem texGreedy(X : A ⟶ [D], R : [D] ⟶ [D]) if 𝟙 ⊑ R, nil ⊤ ⊑ nil R then ((inl° ⊤ inr) ∪ 𝟙) (𝟙 ⊕ (𝟙×X)) [nil, cons] ⊑ (𝟙 ⊕ (𝟙×X)) [nil, cons] R by Rel.Lang.Tm.texGreedy_den
    lean theorem texGreedy' {γ δ α : Type} (X : _root_.Rel α (List δ)) (R : _root_.Rel (List δ) (List δ)) (h1 : 𝟙 _ ≤ R)
        (h2 : Core.Rel.graph (fun _ : γ => ([] : List δ)) ≫ ⊤ ≤ Core.Rel.graph (fun _ : γ => ([] : List δ)) ≫ R) :
        ((Core.Rel.inl° ≫ (⊤ : _root_.Rel γ (δ × α)) ≫ Core.Rel.inr) ⊔ 𝟙 _) ≫
            Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap (𝟙 δ) X ≫ Core.Rel.inr) ≫
            Core.Rel.junc (Core.Rel.graph fun _ : γ => ([] : List δ)) (Core.Rel.graph fun p : δ × List δ => p.1 :: p.2) ≤
          Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap (𝟙 δ) X ≫ Core.Rel.inr) ≫
            Core.Rel.junc (Core.Rel.graph fun _ : γ => ([] : List δ)) (Core.Rel.graph fun p : δ × List δ => p.1 :: p.2) ≫ R := by
      rintro x z ⟨y, hy, w, hF, halg⟩
      rcases hy with ⟨c, rfl, -⟩ | rfl
      · obtain ⟨m, rfl, hm⟩ := h2 c z ⟨[], rfl, trivial⟩
        exact ⟨Sum.inl c, Or.inl ⟨c, rfl, rfl⟩, [], Or.inl ⟨c, rfl, rfl⟩, hm⟩
      · exact ⟨w, hF, z, halg, h1 z z rfl⟩

-- not ported: round_recip (10-greedy.typ:530): `round°=interval inrange` is the definition of `round` on the host `Real` (a quotient of `Int × Nat`), not a law of relations
-- not ported: digit_unique (10-greedy.typ:627), f_agree (637), tex_extern (641): statements about `Real`/`Int`/`Fin 65536` host arithmetic (`IsDigit`, `Prog.f`)
-- not ported: run_input, run_pick0, run_pick1, run_pick2, run_pick3, run_cands3, run_out (10-greedy.typ:650-674): `#eval`-style checks of the integer program `Prog` on host `Int` lists, no relation statement
-- not ported: f_nil, f_cons (10-greedy.typ:630,633): host `List`/`Nat`/`Decidable` in the statement
-- not ported: f_eq (10-greedy.typ:620), tex_f (624), tex_laws (45): element ∃ over the inductive `Fn.f` on `Real`; `graph fun` of the host `Fn.f`, and `mu` over `Λ(...)` with `est Q` of the model objects

end Rel.Programs
