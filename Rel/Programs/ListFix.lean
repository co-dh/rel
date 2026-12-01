import Rel.Programs.Prelude
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.AopA5_5
import Rel.Lang.Laws.AopA5_5_TypeFunctor

/-! # The list as `fix(1 + E×X)`: law rows and the naturality calcs (`doc/list-as-fix.zh.typ` §3, §4)

Not in the prelude: `Laws.ListFix → Laws.Cylinder → PreludeConcat → Programs.Prelude`. A program using them opens
`Rel.Programs.prelude Rel.Programs.listFix`. -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program listFix where
    theorem foldrNil(e : 1 ⟶ B, S : A×B ⟶ B) : nil ⦇e, S⦈ʳ = e by Rel.Lang.Tm.foldrNil_den
    theorem foldrCons(e : 1 ⟶ B, S : A×B ⟶ B) : cons ⦇e, S⦈ʳ = (𝟙×⦇e, S⦈ʳ) S by Rel.Lang.Tm.foldrCons_den
    theorem foldrFusion(e : 1 ⟶ B, S : A×B ⟶ B, e' : 1 ⟶ C, S' : A×C ⟶ C, T : B ⟶ C) if e T = e', S T = (𝟙×T) S' then ⦇e, S⦈ʳ T = ⦇e', S'⦈ʳ by Rel.Lang.Tm.foldr_fusion_den
    theorem typeFunctor(S : A ⟶ B) : list(S) = ⦇nil, (S×𝟙)cons⦈ʳ by Rel.Lang.Tm.typeFunctor_den
    theorem prodCross(A : C ⟶ E, B : D ⟶ G) : (𝟙×B)(A×𝟙) = A×B by Rel.Lang.Tm.prodCross_den
    theorem prodCrossR(A : C ⟶ E, B : D ⟶ G) : (A×𝟙)(𝟙×B) = A×B by Rel.Lang.Tm.prodCrossR_den
    theorem zipLax2(S : A ⟶ B, T : C ⟶ D) : (list(S)×list(T)) zip ⊑ zip list(S×T) by Rel.Lang.Tm.zipLax2_den
    theorem tauNat(S : A ⟶ B) : τ list(S) = S τ by Rel.Lang.Tm.tauNat_den
    theorem fold1Fmap(f : C ⟶ A, w : A ⟶ B, S : A×B ⟶ B) : list(f) fold1(w, S) = fold1(f w, (f×𝟙) S) by Rel.Lang.Tm.fold1Fmap_den
    theorem fold1Lax(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ C, S' : A×C ⟶ C, T : C ⟶ B) if w ⊑ w' T, (𝟙×T) S ⊑ S' T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.fold1Lax_den
    theorem Fcomp(A : C ⟶ D, B : D ⟶ E) : list(A)list(B) = list(A B) by Rel.Lang.Tm.Fcomp_den
    -- `est` of a singleton is its member: `F(τ) ⊑ F(τ τ) F(est(S))`
    theorem tauEstPt(S : [A] ⟶ [A]) : τ ⊑ τ τ est(S) by Rel.Lang.Tm.tauEstPt_den
    theorem tauEst(S : [A] ⟶ [A]) : list(τ) ⊑ list(τ τ) list(est(S)) := calc
      list(τ)
        ⊑ := tauEstPt(S)
      list(τ τ est(S))
        = := Fcomp(τ τ, est(S))
      list(τ τ) list(est(S))
    theorem fold1UP(w : A ⟶ B, S : A×B ⟶ B, X : [A] ⟶ B) if X = τ°w ∪ (cons°(𝟙×X)S) then X = fold1(w, S) by Rel.Lang.Tm.fold1UP_den
    theorem fold1Ne(w : A ⟶ B, S : A×B ⟶ B) : ne fold1(w, S) = fold1(w, S) by Rel.Lang.Tm.fold1Ne_den
    theorem fold1Tau(w : A ⟶ B, S : A×B ⟶ B) : τ fold1(w, S) = w by Rel.Lang.Tm.fold1Tau_den
    theorem fold1Cons(w : A ⟶ B, S : A×B ⟶ B) : (𝟙×ne) cons fold1(w, S) = (𝟙×fold1(w, S)) S by Rel.Lang.Tm.fold1Cons_den
    theorem catNat(S : A ⟶ B) : (list(S)×list(S)) cat = cat list(S) by Rel.Lang.Tm.catNat_den
    theorem concatFold : ⦇nil, cat⦈ = concat by Rel.Lang.Tm.concatFold_den
    theorem nilF(S : A ⟶ B) : nil list(S) = nil by Rel.Lang.Tm.fmap_nil_den
    theorem foldFusion(e : 1 ⟶ B, f : B×A ⟶ B, e' : 1 ⟶ C, g : C×A ⟶ C, T : B ⟶ C) if e T = e', f T = (T×𝟙) g then ⦇e, f⦈ T = ⦇e', g⦈ by Rel.Lang.Tm.fold_fusion_den  -- Freyd.Alg.relCata_fusion, 02-categories.typ:96
    theorem fmapFusion(f : A ⟶ B, e : 1 ⟶ C, S : C×B ⟶ C) : list(f) ⦇e,S⦈ = ⦇e, (𝟙×f) S⦈ by Rel.Lang.Tm.fmap_fold_den

    up : [A] ⟶ [A] ≜ ⟨drop({(∗,1)}), at(0) τ⟩cat
    down : [A] ⟶ [A] ≜ ⟨take({(∗,-1)}) at(0) τ, drop({(∗,-1)})⟩cat
    P(S : A ⟶ B) : [A] ⟶ [B] ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°   -- each member of the target has an S-preimage in the source, and each of the source an S-image in the target

    theorem consNat(S : A ⟶ B) : cons list(S) = (S×list(S)) cons := calc
      cons list(S)
        = := typeFunctor(S)
      cons ⦇nil, (S×𝟙)cons⦈ʳ
        = := foldrCons(nil, (S×𝟙)cons)
      (𝟙×⦇nil, (S×𝟙)cons⦈ʳ) (S×𝟙) cons
        = := typeFunctor(S)
      (𝟙×list(S)) (S×𝟙) cons
        = := prodCross(S, list(S))
      (S×list(S)) cons

    -- the second premise of `foldFusion` at `concat`: `cat` is natural, then the two products fuse
    theorem catStep(S : A ⟶ B) : cat list(S) = (list(S)×𝟙)((𝟙×list(S))cat) := calc
      cat list(S)
        = := catNat(S)
      (list(S)×list(S)) cat
        = := prodCrossR(list(S), list(S))
      (list(S)×𝟙)((𝟙×list(S))cat)

    theorem concatNat(S : A ⟶ B) : concat list(S) = list(list(S)) concat := calc
      concat list(S)
        = := concatFold
      ⦇nil, cat⦈ list(S)
        = := foldFusion(nil, cat, nil, (𝟙×list(S))cat, list(S))
      ⦇nil, (𝟙×list(S))cat⦈
        = := fmapFusion(list(S), nil, cat)
      list(list(S)) ⦇nil, cat⦈
        = := concatFold
      list(list(S)) concat

end Rel.Programs
