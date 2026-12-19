module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.PartyDen

@[expose] public section

rel_module

/-! # Laws of freyd §7.3 (`AOP/A7_3_Party.lean`, planning a company party), as Lean declarations

Not ported:
- include_monotonic (07-optimisation.typ:1279): `branchMonotonic` at `g = π₂`, `h = cons`, cited so in `partyMono`.
- party_absorb (07-optimisation.typ:1243): `absorption` at `X`, `π₁ ⊔ π₂`, a restated law.
- graph_le_Λ_est (1391): the `≤` half of `estMap` (A7_1), which needs no `dom(Λ f) = 𝟙` premise.
- cost_eq (1083), R_eq (1088), include_eq (1097), exclude_eq (1101), party_eq (1109): the point-free form is the
  definition itself (`cost ≜ F(r) sum`, `R ≜ cost ≤ cost°`, …; Rel/Programs/Party.lean states them as definitions).
- concat_monotonic (1312), cons_monotonic (1316): `cost` is a sum and rel has no additive law for `sum`/`plus` over
  fixed-width atoms; both are the premises `L(R°) C ≤ C R°`, `(𝟙 × R°) cons ≤ cons R°` below.
- party_laws (1115): the fold runs over the rose tree, which rel does not have (Rel/Programs/Party.lean uses a hylo).
- exStaff_ratings (1122), party_example_costs (1149), party_listrr_example (1197), party_list_choose_example (1172),
  run_best (1145), run_kept (1129), run_kept_b (1133), run_kept_c (1137): host `Rose`/`List`/`Int` values; the same
  totals are the `check`s of Rel/Programs/Party.lean. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.RelSet.Party.chooseR_monotonic (07-optimisation.typ:1306), `choose = π₁ ⊔ π₂`: `(R × R)° choose ≤ choose R°`
for any `R`. -/
theorem chooseRMonotonic (R : B ⟶ B) : (R × R)° ≫ (π₁ ⊔ π₂) ≤ (π₁ ⊔ π₂) ≫ R° :=
  calc (R × R)° ≫ (π₁ ⊔ π₂) = (R° × R°) ≫ (π₁ ⊔ π₂) := by rel_step [] (Core.BiRelator.map_recip Core.BiRelator.prod R R)
    _ = (R° × R°) ≫ π₁ ⊔ (R° × R°) ≫ π₂ := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (R° × R°) π₁ π₂)
    _ ≤ π₁ ≫ R° ⊔ π₂ ≫ R° := sup_le_sup (prodCompFst R° R°) (prodCompSnd R° R°)
    _ = (π₁ ⊔ π₂) ≫ R° := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) π₁ π₂ R°)

/-- Freyd.Alg.RelSet.Party.branch_monotonic (07-optimisation.typ:1271), stronger form: `R` any relation on `[α]`, `C`
any `[[α]] ⟶ [α]`; the `g`, `h` rows and `L(R°) C ≤ C R°` (concat_monotonic) are premises. -/
theorem branchMonotonic (R : A.L ⟶ A.L) (g : A.L × A.L ⟶ A.L) (h : A × A.L ⟶ A.L) (C : A.L.L ⟶ A.L)
    (hg : (R × R)° ≫ g ≤ g ≫ R°) (hh : (𝟙 × R°) ≫ h ≤ h ≫ R°) (hC : L R° ≫ C ≤ C ≫ R°) :
    (𝟙 × L (R × R)°) ≫ (𝟙 × L g ≫ C) ≫ h ≤ ((𝟙 × L g ≫ C) ≫ h) ≫ R° :=
  calc (𝟙 × L (R × R)°) ≫ (𝟙 × L g ≫ C) ≫ h = (𝟙 × L (R × R)° ≫ L g ≫ C) ≫ h := by
        rel_step [] (Core.BiRelator.map_comp Core.BiRelator.prod (α := A.El) 𝟙 𝟙 (L (R × R)°) (L g ≫ C))
    _ = (𝟙 × L ((R × R)° ≫ g) ≫ C) ≫ h := by rel_step [L] (Core.listRelator.map_comp (R × R)° g)
    _ ≤ (𝟙 × L (g ≫ R°) ≫ C) ≫ h :=
        Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl
          (Core.Rel.comp_mono (Core.MonoRelator.map_mono _ hg) le_rfl)) le_rfl
    _ = (𝟙 × L g ≫ L R° ≫ C) ≫ h := by rel_step [L] (Core.listRelator.map_comp g R°)
    _ ≤ (𝟙 × L g ≫ C ≫ R°) ≫ h :=
        Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl (Core.Rel.comp_mono le_rfl hC)) le_rfl
    _ = (𝟙 × L g ≫ C) ≫ (𝟙 × R°) ≫ h := by
        rel_step [] (Core.BiRelator.map_comp Core.BiRelator.prod (α := A.El) 𝟙 𝟙 (L g ≫ C) R°)
    _ ≤ (𝟙 × L g ≫ C) ≫ h ≫ R° := Core.Rel.comp_mono le_rfl hh
    _ = ((𝟙 × L g ≫ C) ≫ h) ≫ R° := by rel_step [] rfl

/-- Freyd.Alg.RelSet.Party.exclude_monotonic (07-optimisation.typ:1281), `exclude = π₂ L(g) C`, stronger form: `g` is
any `[α] × [α] ⟶ [α]` with its row as premise (`g = π₁ ⊔ π₂` by `chooseRMonotonic`). -/
theorem excludeMonotonic (R : A.L ⟶ A.L) (g : A.L × A.L ⟶ A.L) (C : A.L.L ⟶ A.L) (hg : (R × R)° ≫ g ≤ g ≫ R°)
    (hC : L R° ≫ C ≤ C ≫ R°) : ((𝟙 : A ⟶ A) × L (R × R)°) ≫ π₂ ≫ L g ≫ C ≤ (π₂ ≫ L g ≫ C) ≫ R° :=
  calc (𝟙 × L (R × R)°) ≫ π₂ ≫ L g ≫ C = ((𝟙 × L (R × R)°) ≫ π₂) ≫ L g ≫ C := by rel_step [] rfl
    _ ≤ (π₂ ≫ L (R × R)°) ≫ L g ≫ C := Core.Rel.comp_mono (prodCompSnd 𝟙 (L (R × R)°)) le_rfl
    _ = π₂ ≫ L ((R × R)° ≫ g) ≫ C := by rel_step [L] (Core.listRelator.map_comp (R × R)° g)
    _ ≤ π₂ ≫ L (g ≫ R°) ≫ C :=
        Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (Core.MonoRelator.map_mono _ hg) le_rfl)
    _ = π₂ ≫ L g ≫ L R° ≫ C := by rel_step [L] (Core.listRelator.map_comp g R°)
    _ ≤ π₂ ≫ L g ≫ C ≫ R° := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl hC)
    _ = (π₂ ≫ L g ≫ C) ≫ R° := by rel_step [] rfl

/-- Freyd.Alg.RelSet.Party.party_mono (07-optimisation.typ:1230), at the base functor `𝟙 × L(-)` of the rose tree,
`S = ⟨include, exclude⟩` and `choose = π₁ ⊔ π₂`. -/
theorem partyMono (R : A.L ⟶ A.L) (C : A.L.L ⟶ A.L) (hh : (𝟙 × R°) ≫ cons ≤ cons ≫ R°) (hC : L R° ≫ C ≤ C ≫ R°) :
    (𝟙 × L (R × R)°) ≫ ⟨(𝟙 × L π₂ ≫ C) ≫ cons, π₂ ≫ L (π₁ ⊔ π₂) ≫ C⟩ ≤
      ⟨(𝟙 × L π₂ ≫ C) ≫ cons, π₂ ≫ L (π₁ ⊔ π₂) ≫ C⟩ ≫ (R × R)° :=
  calc (𝟙 × L (R × R)°) ≫ ⟨(𝟙 × L π₂ ≫ C) ≫ cons, π₂ ≫ L (π₁ ⊔ π₂) ≫ C⟩
        ≤ ⟨(𝟙 × L (R × R)°) ≫ (𝟙 × L π₂ ≫ C) ≫ cons, (𝟙 × L (R × R)°) ≫ π₂ ≫ L (π₁ ⊔ π₂) ≫ C⟩ :=
          compPairLe (𝟙 × L (R × R)°) ((𝟙 × L π₂ ≫ C) ≫ cons) (π₂ ≫ L (π₁ ⊔ π₂) ≫ C)
    _ ≤ ⟨((𝟙 × L π₂ ≫ C) ≫ cons) ≫ R°, (π₂ ≫ L (π₁ ⊔ π₂) ≫ C) ≫ R°⟩ :=
          Core.Rel.rpair_mono (branchMonotonic R π₂ cons C (le_trans (Core.Rel.comp_mono
            (ge_of_eq (Core.BiRelator.map_recip Core.BiRelator.prod R R)) le_rfl) (prodCompSnd R° R°)) hh hC) (excludeMonotonic R (π₁ ⊔ π₂) C (chooseRMonotonic R) hC)
    _ = ⟨(𝟙 × L π₂ ≫ C) ≫ cons, π₂ ≫ L (π₁ ⊔ π₂) ≫ C⟩ ≫ (R° × R°) := by
          rel_step [] (Core.Rel.rpair_rprodMap ((𝟙 × L π₂ ≫ C) ≫ cons) (π₂ ≫ L (π₁ ⊔ π₂) ≫ C) R° R°)
    _ = ⟨(𝟙 × L π₂ ≫ C) ≫ cons, π₂ ≫ L (π₁ ⊔ π₂) ≫ C⟩ ≫ (R × R)° := by
          rel_step [] (Core.BiRelator.map_recip Core.BiRelator.prod R R)

open Rel.Programs.companyParty in
/-- **partySet** of the program `Rel/Programs/PartyCalc.lean` (B&dM §7.3 p.177, companion 07-optimisation.typ "Planning a
    company party"): the parties of an employee of `E.U`, as sets, are the sets under him with no one beside his boss.
    The premises are PartyCalc's tests `bossSimple` (`B°B ⊑ 𝟙`, two subtrees are disjoint) and `partyDom`
    (`E.U ⊑ dom(party(B))`, no cycle below). On `E.U` the fold is the uncut one (`partyCut`), whose parties are the
    independent sets under `e` (`partySetForest`, from `Lang.partySet_sem`). -/
theorem partySet (B : E ⟶ E) (hs : B° ≫ B ≤ 𝟙) (hd : E.U ≤ dom (party B)) :
    E.U ≫ party B ≫ setify = E.U ≫ Λ (under B) ≫ elems ≫ subseq ≫ (𝟙 - dom (∋ ⊓ ∋ ≫ B)) ≫ setify :=
  calc E.U ≫ party B ≫ setify = E.U ≫ uncutParty B ≫ setify := by rel_step [] (partyCut B hd)
    _ = E.U ≫ Λ (under B) ≫ elems ≫ subseq ≫ (𝟙 - dom (∋ ⊓ ∋ ≫ B)) ≫ setify := by rel_step [] (partySetForest B hs hd)

open Rel.Programs.companyParty in
/-- **cMax** of the program `Rel/Programs/PartyCalc.lean` (B&dM §7.3 p.178, companion 07-optimisation.typ "Planning a
    company party"): the larger of the best include/exclude costs `c(B, r)` is the cost of a best party. The premises
    are PartyCalc's tests `ratingSimple` (`r°r ⊑ 𝟙`), `bossIn` (`B ⊑ E.U B`, the recursion stays in `E.U`), `partyLam`
    (each employee's parties form a list) and `partyCost` (every party costs a word of `N`). On `E.U` `c` is the uncut
    fold of `tally` read as `Lang.ST` (`cCut`), `max` is `Lang.MX`, and `uncutMax` (from `Lang.cMax_sem`) gives a best
    party's cost; `lamEst` and `costEq` read `best` and `cost` back. -/
theorem cMax (B : E ⟶ E) (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (hb : B ≤ E.U ≫ B) (hl : E.U ≤ dom (Λ (party B)))
    (hc : E.U ≫ party B ≤ party B ≫ dom (cost r)) :
    E.U ≫ c B r ≫ (N.U × N.U) ≫ Row.max ≫ N.U = E.U ≫ best B r ≫ cost r :=
  calc E.U ≫ c B r ≫ (N.U × N.U) ≫ Row.max ≫ N.U = E.U ≫ uncutC B r ≫ (N.U × N.U) ≫ Row.max ≫ N.U := by
        rel_step [] (cCut B r hb)
    _ = E.U ≫ uncutC B r ≫ Lang.MX inN := by rel_step [] maxEq
    _ = E.U ≫ Lang.lamDen (party B) ≫ Lang.estR r inN ≫ Lang.Cost r inN := by rel_step [] (uncutMax B r hr hb hl hc)
    _ = E.U ≫ best B r ≫ Lang.Cost r inN := by rel_step [best] (lamEst (party B) r)
    _ = E.U ≫ best B r ≫ cost r := by rel_step [] (costEq r)

open Rel.Programs.companyParty in
/-- **gfoldBest** of the program `Rel/Programs/PartyCalc.lean` (B&dM §7.3 p.178, companion 07-optimisation.typ "Planning a
    company party"): the better part of the greedy pair `gfold(B, r)` is a best party. Premises as `cMax`. On `E.U`
    `gfold` is the uncut fold of `Lang.SG` (`gfoldCut`), `lamEst` reads `est(R(r)°)` as `Lang.estR`, and `uncutGreedy`
    (from `Lang.gfoldBest_sem`) makes the pick a best party. -/
theorem gfoldBest (B : E ⟶ E) (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (hb : B ≤ E.U ≫ B) (hl : E.U ≤ dom (Λ (party B)))
    (hc : E.U ≫ party B ≤ party B ≫ dom (cost r)) :
    E.U ≫ gfold B r ≫ Λ choose ≫ est (R r)° ≤ E.U ≫ best B r :=
  calc E.U ≫ gfold B r ≫ Λ choose ≫ est (R r)° = E.U ≫ uncutG B r ≫ Λ choose ≫ est (R r)° := by
        rel_step [] (gfoldCut B r hb)
    _ = E.U ≫ uncutG B r ≫ Lang.lamDen choose ≫ Lang.estR r inN := by rel_step [] (lamEst choose r)
    _ ≤ E.U ≫ Lang.lamDen (party B) ≫ Lang.estR r inN := by rel_step [] (uncutGreedy B r hr hb hl hc)
    _ = E.U ≫ best B r := by rel_step [best] (lamEst (party B) r)

open Rel.Programs.companyParty in
/-- **guestsBest** of the program `Rel/Programs/PartyCalc.lean` (B&dM §7.3 p.178, companion 07-optimisation.typ
    "Planning a company party"): the guests of an employee form, as a set, a best party. Premises as `cMax` and
    `partyDom` (`E.U ⊑ dom(party(B))`). `guestsLaw` (from `Lang.guestsBest_sem`, with `win` and `guests` read by
    `winCB` and `guestsIff`) gives a best party of the guests; `lamEst` reads `best` back. -/
theorem guestsBest (B : E ⟶ E) (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (hb : B ≤ E.U ≫ B) (hd : E.U ≤ dom (party B))
    (hl : E.U ≤ dom (Λ (party B))) (hc : E.U ≫ party B ≤ party B ≫ dom (cost r)) :
    E.U ≫ Λ (guests B r) ≤ E.U ≫ best B r ≫ setify :=
  calc E.U ≫ Λ (guests B r) ≤ E.U ≫ Lang.lamDen (party B) ≫ Lang.estR r inN ≫ (setify : E.L ⟶ E.P) := by
        rel_step [] (guestsLaw B r hr hb hd hl hc)
    _ = E.U ≫ best B r ≫ setify := by rel_step [best] (lamEst (party B) r)

end Rel.Programs.Aop

