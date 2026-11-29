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
    theorem foldrNil(e : 1 ⟶ β, S : α×β ⟶ β) : nil ⦇[e, S]⦈ʳ = e by Rel.Lang.Tm.foldrNil_den
    theorem foldrCons(e : 1 ⟶ β, S : α×β ⟶ β) : cons ⦇[e, S]⦈ʳ = (𝟙×⦇[e, S]⦈ʳ) S by Rel.Lang.Tm.foldrCons_den
    theorem foldrFusion(e : 1 ⟶ β, S : α×β ⟶ β, e' : 1 ⟶ γ, S' : α×γ ⟶ γ, T : β ⟶ γ) if e T = e', S T = (𝟙×T) S' then ⦇[e, S]⦈ʳ T = ⦇[e', S']⦈ʳ by Rel.Lang.Tm.foldr_fusion_den
    theorem typeFunctor(S : α ⟶ β) : F(S) = ⦇[nil, (S×𝟙)cons]⦈ʳ by Rel.Lang.Tm.typeFunctor_den
    theorem prodCross(A : α ⟶ γ, B : β ⟶ δ) : (𝟙×B)(A×𝟙) = A×B by Rel.Lang.Tm.prodCross_den
    theorem zipLax2(S : α ⟶ β, T : γ ⟶ δ) : (F(S)×F(T)) zip ⊑ zip F(S×T) by Rel.Lang.Tm.zipLax2_den
    theorem tauNat(S : α ⟶ β) : τ F(S) = S τ by Rel.Lang.Tm.tauNat_den
    -- BLOCKED: `fold1(w, S)` elaborates as a `Tm.call` of the prelude `fold1` (the right side as the program-local form
    -- `listFix.…fold1.form.0.1`), not as `Tm.fold1Of`; these two rows wait for a statement at the call
    -- theorem fold1Fmap(f : γ ⟶ α, w : α ⟶ β, S : α×β ⟶ β) : F(f) fold1(w, S) = fold1(f w, (f×𝟙) S) by Rel.Lang.Tm.fold1Fmap_den
    -- theorem fold1Lax(w : α ⟶ β, S : α×β ⟶ β, w' : α ⟶ γ, S' : α×γ ⟶ γ, T : γ ⟶ β) if w ⊑ w' T, (𝟙×T) S ⊑ S' T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.fold1Lax_den
    theorem catNat(S : α ⟶ β) : (F(S)×F(S)) cat = cat F(S) by Rel.Lang.Tm.catNat_den
    theorem concatFold : ⦇[nil, cat]⦈ = concat by Rel.Lang.Tm.concatFold_den
    theorem nilF(S : α ⟶ β) : nil F(S) = nil by Rel.Lang.Tm.fmap_nil_den
    theorem foldFusion(e : 1 ⟶ β, f : β×α ⟶ β, e' : 1 ⟶ γ, g : γ×α ⟶ γ, T : β ⟶ γ) if e T = e', f T = (T×𝟙) g then ⦇[e, f]⦈ T = ⦇[e', g]⦈ by Rel.Lang.Tm.fold_fusion_den  -- Freyd.Alg.relCata_fusion, 02-categories.typ:96
    theorem fmapFusion(f : α ⟶ β, e : 1 ⟶ γ, S : γ×β ⟶ γ) : F(f) ⦇[e,S]⦈ = ⦇[e, (𝟙×f) S]⦈ by Rel.Lang.Tm.fmap_fold_den

    -- BLOCKED: `prodCross` proves its right side behind the guard `dom A × dom B`; cited at `B = F(S)` (an operand on
    -- demand, so the step's `S×F(S)` elaborates raw) the calc matcher cannot drop it, since `Embed.denRules` drops only
    -- the `uni` guard. `catStep` also needs the mirrored order `(A×𝟙)(𝟙×B) = A×B`; `concatNat` waits on `catStep`.
    --     theorem consNat(S : α ⟶ β) : cons F(S) = (S×F(S)) cons := calc
    --       cons F(S)
    --         = := typeFunctor(S)
    --       cons ⦇[nil, (S×𝟙)cons]⦈ʳ
    --         = := foldrCons(nil, (S×𝟙)cons)
    --       (𝟙×⦇[nil, (S×𝟙)cons]⦈ʳ) (S×𝟙) cons
    --         = := typeFunctor(S)
    --       (𝟙×F(S)) (S×𝟙) cons
    --         = := prodCross(S, F(S))
    --       (S×F(S)) cons
    -- 
    --     -- the second premise of `foldFusion` at `concat`: `cat` is natural, then the two products fuse
    --     theorem catStep(S : α ⟶ β) : cat F(S) = (F(S)×𝟙)((𝟙×F(S))cat) := calc
    --       cat F(S)
    --         = := catNat(S)
    --       (F(S)×F(S)) cat
    --         = := prodCross(F(S), F(S))
    --       (F(S)×𝟙)((𝟙×F(S))cat)
    -- 
    --     theorem concatNat(S : α ⟶ β) : concat F(S) = F(F(S)) concat := calc
    --       concat F(S)
    --         = := concatFold
    --       ⦇[nil, cat]⦈ F(S)
    --         = := foldFusion(nil, cat, nil, (𝟙×F(S))cat, F(S))
    --       ⦇[nil, (𝟙×F(S))cat]⦈
    --         = := fmapFusion(F(S), nil, cat)
    --       F(F(S)) ⦇[nil, cat]⦈
    --         = := concatFold
    --       F(F(S)) concat

end Rel.Programs
