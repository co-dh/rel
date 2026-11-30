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
    theorem foldrNil(e : 1 ⟶ β, S : α×β ⟶ β) : nil ⦇e, S⦈ʳ = e by Rel.Lang.Tm.foldrNil_den
    theorem foldrCons(e : 1 ⟶ β, S : α×β ⟶ β) : cons ⦇e, S⦈ʳ = (𝟙×⦇e, S⦈ʳ) S by Rel.Lang.Tm.foldrCons_den
    theorem foldrFusion(e : 1 ⟶ β, S : α×β ⟶ β, e' : 1 ⟶ γ, S' : α×γ ⟶ γ, T : β ⟶ γ) if e T = e', S T = (𝟙×T) S' then ⦇e, S⦈ʳ T = ⦇e', S'⦈ʳ by Rel.Lang.Tm.foldr_fusion_den
    theorem typeFunctor(S : α ⟶ β) : F(S) = ⦇nil, (S×𝟙)cons⦈ʳ by Rel.Lang.Tm.typeFunctor_den
    theorem prodCross(A : α ⟶ γ, B : β ⟶ δ) : (𝟙×B)(A×𝟙) = A×B by Rel.Lang.Tm.prodCross_den
    theorem prodCrossR(A : α ⟶ γ, B : β ⟶ δ) : (A×𝟙)(𝟙×B) = A×B by Rel.Lang.Tm.prodCrossR_den
    theorem zipLax2(S : α ⟶ β, T : γ ⟶ δ) : (F(S)×F(T)) zip ⊑ zip F(S×T) by Rel.Lang.Tm.zipLax2_den
    theorem tauNat(S : α ⟶ β) : τ F(S) = S τ by Rel.Lang.Tm.tauNat_den
    theorem fold1Fmap(f : γ ⟶ α, w : α ⟶ β, S : α×β ⟶ β) : F(f) fold1(w, S) = fold1(f w, (f×𝟙) S) by Rel.Lang.Tm.fold1Fmap_den
    theorem fold1Lax(w : α ⟶ β, S : α×β ⟶ β, w' : α ⟶ γ, S' : α×γ ⟶ γ, T : γ ⟶ β) if w ⊑ w' T, (𝟙×T) S ⊑ S' T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.fold1Lax_den
    theorem Fcomp(A : α ⟶ β, B : β ⟶ γ) : F(A)F(B) = F(A B) by Rel.Lang.Tm.Fcomp_den
    -- `est` of a singleton is its member: `F(τ) ⊑ F(τ τ) F(est(S))`
    theorem tauEstPt(S : [α] ⟶ [α]) : τ ⊑ τ τ est(S) by Rel.Lang.Tm.tauEstPt_den
    theorem tauEst(S : [α] ⟶ [α]) : F(τ) ⊑ F(τ τ) F(est(S)) := calc
      F(τ)
        ⊑ := tauEstPt(S)
      F(τ τ est(S))
        = := Fcomp(τ τ, est(S))
      F(τ τ) F(est(S))
    theorem fold1UP(w : α ⟶ β, S : α×β ⟶ β, X : [α] ⟶ β) if X = τ°w ∪ (cons°(𝟙×X)S) then X = fold1(w, S) by Rel.Lang.Tm.fold1UP_den
    theorem fold1Ne(w : α ⟶ β, S : α×β ⟶ β) : ne fold1(w, S) = fold1(w, S) by Rel.Lang.Tm.fold1Ne_den
    theorem fold1Tau(w : α ⟶ β, S : α×β ⟶ β) : τ fold1(w, S) = w by Rel.Lang.Tm.fold1Tau_den
    theorem fold1Cons(w : α ⟶ β, S : α×β ⟶ β) : (𝟙×ne) cons fold1(w, S) = (𝟙×fold1(w, S)) S by Rel.Lang.Tm.fold1Cons_den
    theorem catNat(S : α ⟶ β) : (F(S)×F(S)) cat = cat F(S) by Rel.Lang.Tm.catNat_den
    theorem concatFold : ⦇nil, cat⦈ = concat by Rel.Lang.Tm.concatFold_den
    theorem nilF(S : α ⟶ β) : nil F(S) = nil by Rel.Lang.Tm.fmap_nil_den
    theorem foldFusion(e : 1 ⟶ β, f : β×α ⟶ β, e' : 1 ⟶ γ, g : γ×α ⟶ γ, T : β ⟶ γ) if e T = e', f T = (T×𝟙) g then ⦇e, f⦈ T = ⦇e', g⦈ by Rel.Lang.Tm.fold_fusion_den  -- Freyd.Alg.relCata_fusion, 02-categories.typ:96
    theorem fmapFusion(f : α ⟶ β, e : 1 ⟶ γ, S : γ×β ⟶ γ) : F(f) ⦇e,S⦈ = ⦇e, (𝟙×f) S⦈ by Rel.Lang.Tm.fmap_fold_den

    up : [α] ⟶ [α] ≜ ⟨drop({(∗,1)}), at(0) τ⟩cat
    down : [α] ⟶ [α] ≜ ⟨take({(∗,-1)}) at(0) τ, drop({(∗,-1)})⟩cat
    P(S : α ⟶ β) : [α] ⟶ [β] ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°   -- each member of the target has an S-preimage in the source, and each of the source an S-image in the target

    theorem consNat(S : α ⟶ β) : cons F(S) = (S×F(S)) cons := calc
      cons F(S)
        = := typeFunctor(S)
      cons ⦇nil, (S×𝟙)cons⦈ʳ
        = := foldrCons(nil, (S×𝟙)cons)
      (𝟙×⦇nil, (S×𝟙)cons⦈ʳ) (S×𝟙) cons
        = := typeFunctor(S)
      (𝟙×F(S)) (S×𝟙) cons
        = := prodCross(S, F(S))
      (S×F(S)) cons

    -- the second premise of `foldFusion` at `concat`: `cat` is natural, then the two products fuse
    theorem catStep(S : α ⟶ β) : cat F(S) = (F(S)×𝟙)((𝟙×F(S))cat) := calc
      cat F(S)
        = := catNat(S)
      (F(S)×F(S)) cat
        = := prodCrossR(F(S), F(S))
      (F(S)×𝟙)((𝟙×F(S))cat)

    theorem concatNat(S : α ⟶ β) : concat F(S) = F(F(S)) concat := calc
      concat F(S)
        = := concatFold
      ⦇nil, cat⦈ F(S)
        = := foldFusion(nil, cat, nil, (𝟙×F(S))cat, F(S))
      ⦇nil, (𝟙×F(S))cat⦈
        = := fmapFusion(F(S), nil, cat)
      F(F(S)) ⦇nil, cat⦈
        = := concatFold
      F(F(S)) concat

end Rel.Programs
