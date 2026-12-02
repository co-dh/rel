import Rel.Programs.Prelude
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.AopA5_5
import Rel.Lang.Laws.AopA5_5_TypeFunctor
import Rel.Lang.Laws.AopA5_2

/-! # The list as `fix(1 + E×X)`: law rows and the naturality calcs (`doc/list-as-fix.zh.typ` §3, §4)

Not in the prelude: `Laws.ListFix → Laws.Cylinder → PreludeConcat → Programs.Prelude`. A program using them opens
`Rel.Programs.prelude Rel.Programs.listFix`. -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program listFix where
    theorem foldrNil(e : 1 ⟶ B, S : A×B ⟶ B) : nil ⦇e, S⦈ʳ = e by Rel.Lang.Tm.foldrNil_den
    theorem foldrCons(e : 1 ⟶ B, S : A×B ⟶ B) : cons ⦇e, S⦈ʳ = (𝟙×⦇e, S⦈ʳ) S by Rel.Lang.Tm.foldrCons_den
    theorem foldrFusion(e : 1 ⟶ B, S : A×B ⟶ B, e' : 1 ⟶ C, S' : A×C ⟶ C, T : B ⟶ C) if e T = e', S T = (𝟙×T) S' then ⦇e, S⦈ʳ T = ⦇e', S'⦈ʳ by Rel.Lang.Tm.foldr_fusion_den
    theorem typeFunctor(S : A ⟶ B) : L(S) = ⦇nil, (S×𝟙)cons⦈ʳ by Rel.Lang.Tm.typeFunctor_den
    theorem prodCross(A : C ⟶ E, B : D ⟶ G) : (𝟙×B)(A×𝟙) = A×B by Rel.Lang.Tm.prodCross_den
    theorem prodCrossR(A : C ⟶ E, B : D ⟶ G) : (A×𝟙)(𝟙×B) = A×B by Rel.Lang.Tm.prodCrossR_den
    theorem zipLax2(S : A ⟶ B, T : C ⟶ D) : (L(S)×L(T)) zip ⊑ zip L(S×T) by Rel.Lang.Tm.zipLax2_den
    theorem tauNat(S : A ⟶ B) : τ elems L(S) = S τ elems by Rel.Lang.Tm.tauNat_den
    theorem fold1Fmap(f : C ⟶ A, w : A ⟶ B, S : A×B ⟶ B) : L(f) fold1(w, S) = fold1(f w, (f×𝟙) S) by Rel.Lang.Tm.fold1Fmap_den
    theorem fold1Lax(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ C, S' : A×C ⟶ C, T : C ⟶ B) if w ⊑ w' T, (𝟙×T) S ⊑ S' T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.fold1Lax_den
    theorem Fcomp(A : C ⟶ D, B : D ⟶ E) : L(A)L(B) = L(A B) by Rel.Lang.Tm.Fcomp_den
    theorem Lmono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then L(R) ⊑ L(S) by Rel.Lang.Tm.fmap_mono_den
    theorem Lconv(R : A ⟶ B) : L(R)° = L(R°) by Rel.Lang.Tm.fmap_recip_den
    theorem Lid : L(𝟙) = 𝟙 by Rel.Lang.Tm.fmap_id_den
    -- `est` of a singleton is its member: `F(τ) ⊑ F(τ τ) F(est(S))`
    theorem tauEstPt(S : [A] ⟶ [A]) : τ elems ⊑ τ elems τ elems est(S) by Rel.Lang.Tm.tauEstPt_den
    theorem tauEst(S : [A] ⟶ [A]) : L(τ elems) ⊑ L(τ elems τ elems) L(est(S)) := calc
      L(τ elems)
        ⊑ := tauEstPt(S)
      L(τ elems τ elems est(S))
        = := Fcomp(τ elems τ elems, est(S))
      L(τ elems τ elems) L(est(S))
    theorem fold1UP(w : A ⟶ B, S : A×B ⟶ B, X : [A] ⟶ B) if X = (τ elems)°w ∪ (cons°(𝟙×X)S) then X = fold1(w, S) by Rel.Lang.Tm.fold1UP_den
    theorem fold1Ne(w : A ⟶ B, S : A×B ⟶ B) : ne fold1(w, S) = fold1(w, S) by Rel.Lang.Tm.fold1Ne_den
    theorem fold1Tau(w : A ⟶ B, S : A×B ⟶ B) : τ elems fold1(w, S) = w by Rel.Lang.Tm.fold1Tau_den
    theorem fold1Cons(w : A ⟶ B, S : A×B ⟶ B) : (𝟙×ne) cons fold1(w, S) = (𝟙×fold1(w, S)) S by Rel.Lang.Tm.fold1Cons_den
    theorem catNat(S : A ⟶ B) : (L(S)×L(S)) cat = cat L(S) by Rel.Lang.Tm.catNat_den
    theorem concatFold : ⦇nil, cat⦈ = concat by Rel.Lang.Tm.concatFold_den
    theorem nilF(S : A ⟶ B) : nil L(S) = nil by Rel.Lang.Tm.fmap_nil_den
    theorem foldFusion(e : 1 ⟶ B, f : B×A ⟶ B, e' : 1 ⟶ C, g : C×A ⟶ C, T : B ⟶ C) if e T = e', f T = (T×𝟙) g then ⦇e, f⦈ T = ⦇e', g⦈ by Rel.Lang.Tm.fold_fusion_den  -- Freyd.Alg.relCata_fusion, 02-categories.typ:96
    theorem fmapFusion(f : A ⟶ B, e : 1 ⟶ C, S : C×B ⟶ C) : L(f) ⦇e,S⦈ = ⦇e, (𝟙×f) S⦈ by Rel.Lang.Tm.fmap_fold_den

    up : [A] ⟶ [A] ≜ ⟨drop({(∗,1)}), at(0) τ elems⟩cat
    down : [A] ⟶ [A] ≜ ⟨take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)})⟩cat
    P(S : A ⟶ B) : [A] ⟶ [B] ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°   -- each member of the target has an S-preimage in the source, and each of the source an S-image in the target

    -- the laws of the primitives `up` and `down` are made of: each moves positions only, so `L(S)` passes it
    theorem forkLe(X : A ⟶ B, R : B ⟶ C, T : B ⟶ D) : X ⟨R, T⟩ ⊑ ⟨X R, X T⟩ by Rel.Lang.Tm.comp_pair_le_den
    theorem catFork(X : C ⟶ [A], Y : C ⟶ [A], S : A ⟶ B) : ⟨X L(S), Y L(S)⟩ cat = ⟨X, Y⟩ cat L(S) by Rel.Lang.Tm.catFork_den
    theorem headLax(S : A ⟶ B) : L(S) at(0) ⊑ at(0) S by Rel.Lang.Tm.headLax_den
    theorem dropOneLax(S : A ⟶ B) : L(S) drop({(∗,1)}) ⊑ drop({(∗,1)}) L(S) by Rel.Lang.Tm.dropOneLax_den
    theorem dropLastLax(S : A ⟶ B) : L(S) drop({(∗,-1)}) ⊑ drop({(∗,-1)}) L(S) by Rel.Lang.Tm.dropLastLax_den
    theorem takeLastLax(S : A ⟶ B) : L(S) take({(∗,-1)}) ⊑ take({(∗,-1)}) L(S) by Rel.Lang.Tm.takeLastLax_den

    -- `⊑`, not `=`: `L(S)` before a fork splits it only one way
    theorem upLax(S : A ⟶ B) : L(S) up ⊑ up L(S) := calc
      L(S) up
        := ≜ up
      L(S) ⟨drop({(∗,1)}), at(0) τ elems⟩cat
        ⊑ := forkLe(L(S), drop({(∗,1)}), at(0) τ elems)
      ⟨L(S) drop({(∗,1)}), L(S) at(0) τ elems⟩cat
        ⊑ := dropOneLax(S)
      ⟨drop({(∗,1)}) L(S), L(S) at(0) τ elems⟩cat
        ⊑ := headLax(S)
      ⟨drop({(∗,1)}) L(S), at(0) S τ elems⟩cat
        = := tauNat(S)
      ⟨drop({(∗,1)}) L(S), at(0) τ elems L(S)⟩cat
        = := catFork(drop({(∗,1)}), at(0) τ elems, S)
      ⟨drop({(∗,1)}), at(0) τ elems⟩cat L(S)
        := ≜ up
      up L(S)

    theorem downLax(S : A ⟶ B) : L(S) down ⊑ down L(S) := calc
      L(S) down
        := ≜ down
      L(S) ⟨take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)})⟩cat
        ⊑ := forkLe(L(S), take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)}))
      ⟨L(S) take({(∗,-1)}) at(0) τ elems, L(S) drop({(∗,-1)})⟩cat
        ⊑ := takeLastLax(S)
      ⟨take({(∗,-1)}) L(S) at(0) τ elems, L(S) drop({(∗,-1)})⟩cat
        ⊑ := headLax(S)
      ⟨take({(∗,-1)}) at(0) S τ elems, L(S) drop({(∗,-1)})⟩cat
        = := tauNat(S)
      ⟨take({(∗,-1)}) at(0) τ elems L(S), L(S) drop({(∗,-1)})⟩cat
        ⊑ := dropLastLax(S)
      ⟨take({(∗,-1)}) at(0) τ elems L(S), drop({(∗,-1)}) L(S)⟩cat
        = := catFork(take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)}), S)
      ⟨take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)})⟩cat L(S)
        := ≜ down
      down L(S)

    theorem consNat(S : A ⟶ B) : cons L(S) = (S×L(S)) cons := calc
      cons L(S)
        = := typeFunctor(S)
      cons ⦇nil, (S×𝟙)cons⦈ʳ
        = := foldrCons(nil, (S×𝟙)cons)
      (𝟙×⦇nil, (S×𝟙)cons⦈ʳ) (S×𝟙) cons
        = := typeFunctor(S)
      (𝟙×L(S)) (S×𝟙) cons
        = := prodCross(S, L(S))
      (S×L(S)) cons

    -- the second premise of `foldFusion` at `concat`: `cat` is natural, then the two products fuse
    theorem catStep(S : A ⟶ B) : cat L(S) = (L(S)×𝟙)((𝟙×L(S))cat) := calc
      cat L(S)
        = := catNat(S)
      (L(S)×L(S)) cat
        = := prodCrossR(L(S), L(S))
      (L(S)×𝟙)((𝟙×L(S))cat)

    theorem concatNat(S : A ⟶ B) : concat L(S) = L(L(S)) concat := calc
      concat L(S)
        = := concatFold
      ⦇nil, cat⦈ L(S)
        = := foldFusion(nil, cat, nil, (𝟙×L(S))cat, L(S))
      ⦇nil, (𝟙×L(S))cat⦈
        = := fmapFusion(L(S), nil, cat)
      L(L(S)) ⦇nil, cat⦈
        = := concatFold
      L(L(S)) concat

end Rel.Programs
