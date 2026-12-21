module 



public import Rel.Lang.KnapsackDen @[expose] public section

rel_module

/-! # Laws of AOP §8.4 knapsack (`AOP/A8_4_Knapsack.lean`) as Lean declarations

The row holds for any `Q` (freyd's `Q = R ∩ (weight ≤ weight°)` on the items, `R = value ≥ value°`), so
`knap_sort_drop`, the same law at `R`, is `knapMonoDrop` at `R`. `knapLaws` is companion (8.4.1a) steps 2-3 at the
program `Rel/Programs/Knapsack.lean` runs. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Companion (8.4b) rows 2-3, the `[nil,π₂]` half (p.94), Freyd.Alg.RelSet.Knapsack.knap_mono_drop (08-thinning.typ): `⟨π₁ Q, π₂⟩ π₁ ⊑ π₁ Q`. -/
theorem knapMonoDrop (Q : A ⟶ A) : ⟨π₁ ≫ Q, π₂ (A := A) (B := B)⟩ ≫ π₁ ≤ π₁ ≫ Q :=
  calc ⟨π₁ ≫ Q, π₂ (A := A) (B := B)⟩ ≫ π₁ = dom (π₂ (A := A) (B := B)) ≫ (π₁ ≫ Q) := pairOutl _ _
    _ ≤ 𝟙 ≫ (π₁ ≫ Q) := Core.Rel.comp_mono inf_le_left le_rfl
    _ = π₁ ≫ Q := Relation.eq_comp

open Rel.Programs.knapsack in
/-- **knap_spec**, companion (8.4.1a) step 1 (knap-laws, p.95; B&dM p.206), cata-fusion: `Λ(subseq within(w)) est(R) =
    Λ⦇nil, S⦈ est(R)`, `s = p`. The book's premise "weights non-negative" holds on the invariant `D` (items non-negative,
    totals in `Num.U`), which the test data `X` meets (`xInv`): `subseq` keeps it (`subInv`), fusion runs at
    `T = D ⊓ within` (`knapNilT`, `knapSnocT`), and `knapFoldInv` drops `D ⊓` from the step again. -/
theorem knapSpec : s = p :=
  calc s = K.U ≫ Λ (X ≫ subseq ≫ within) ≫ est R := rfl
    _ = K.U ≫ Λ (X ≫ D ≫ subseq ≫ within) ≫ est R := by rel_step [] xInv.symm
    _ = K.U ≫ Λ (X ≫ D ≫ subseq ≫ (D ⊓ within)) ≫ est R := by rel_step [] subInv
    _ = K.U ≫ Λ (X ≫ D ≫ ⦇nil, snoc ≫ (D ⊓ within) ⊔ π₁⦈) ≫ est R := by rel_step [subseq] (foldDropFusion knapNilT knapSnocT)
    _ = K.U ≫ Λ (X ≫ D ≫ ⦇nil, S⦈) ≫ est R := by rel_step [] knapFoldInv
    _ = p := by rel_step [Rel.Programs.knapsack.p] xInv

open Rel.Programs.knapsack in
/-- Companion (8.4.1a), knap_laws (p.95; B&dM p.206): the thinned fold refines the specification,
    `⦇[[] τ, cpr ⟨h₁,h₂⟩ merge(R) thinL(Q)]⦈ minL(R) ⊑ Λ(subseq within(w)) est(R)`: Theorem 8.2 with the body split
    (`knapThinning`), then cata-fusion (`foldDropFusion`, as `knapSpec`). The premises are the book's: `nil` and
    `snoc` keep the weight within (`hnil`, `hw`), `Q` a preorder and `R` a connected preorder, `snoc` monotonic
    on them (`hm`, `ho`). `leq Num.U` relates values in `range 0 60` only, so `hR1`, `hQ1`, `hc` are false over
    `Item.L` (a packing worth more than 60): the #guards of Knapsack.lean stay the check; `knapSpec` is the second step premise-free on the test data. -/
theorem knapLaws (hnil : (nil : Obj.one ⟶ Item.L) ≫ within = nil) (hw : snoc ≫ within = (within × 𝟙) ≫ snoc ≫ within)
    (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hR1 : 𝟙 ≤ R) (hR : R ≫ R ≤ R) (hc : ⊤ ≤ R ⊔ R°)
    (hm : (Q × 𝟙) ≫ snoc ≫ within ≤ snoc ≫ within ≫ Q) (ho : (R × 𝟙) ≤ snoc ≫ R ≫ snoc°) :
    (⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R : Item.L ⟶ Item.L) ≤ Λ (subseq ≫ within) ≫ est R :=
  calc (⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R : Item.L ⟶ Item.L) ≤ Λ ⦇nil, S⦈ ≫ est R :=
        knapThinning hnil hQ1 hQ hR1 hR hc hm ho
    _ = Λ (subseq ≫ within) ≫ est R := by rel_step [Rel.Programs.knapsack.S, subseq] (foldDropFusion hnil hw)

open Rel.Programs.knapsack in
/-- **knap-laws** at the program's data, companion (8.4.1a) (p.95; B&dM p.206): the thinned fold refines the
    specification, `knap ⊑ s`. Theorem 8.2 runs at the integer orders `Rz`, `Qz`, `Wz`, whose premises hold over every
    packing (`knapThinningZ`); on the invariant packings `X` reaches (`xInv`) they are the program's `R`, `Q`, `within`
    (`knapPU`, `knapLamU`, `estU`, `knapFoldInvZ`); `Λ` fuses with the map `X` (`knapLamX`) and `knapSpec` closes. -/
theorem knapRefines : knap ≤ s :=
  calc knap = K.U ≫ X ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R := by
        rel_step [Rel.Programs.knapsack.knap, Rel.Programs.knapsack.kept, X, K.U] (rangeIdem 0 3)
    _ = K.U ≫ X ≫ D ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R := by rel_step [] xInv.symm
    _ = K.U ≫ X ≫ D ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ U ≫ est R := by rel_step [] knapPU
    _ = K.U ≫ X ≫ D ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ U ≫ est Rz := by rel_step [] estU
    _ = K.U ≫ X ≫ D ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est Rz := by rel_step [] knapPU.symm
    _ ≤ K.U ≫ X ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ est Rz := by rel_step [] knapThinningZ
    _ = K.U ≫ X ≫ D ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ est Rz := by rel_step [] xInv.symm
    _ = K.U ≫ X ≫ D ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ U ≫ est Rz := by rel_step [] knapLamU
    _ = K.U ≫ X ≫ D ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ U ≫ est R := by rel_step [] estU.symm
    _ = K.U ≫ X ≫ D ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ est R := by rel_step [] knapLamU.symm
    _ = K.U ≫ X ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ est R := by rel_step [] xInv
    _ = K.U ≫ Λ (X ≫ ⦇nil, snoc ≫ Wz ⊔ π₁⦈) ≫ est R := by rel_step [] knapLamX.symm
    _ = K.U ≫ Λ (X ≫ D ≫ ⦇nil, snoc ≫ Wz ⊔ π₁⦈) ≫ est R := by rel_step [] xInv.symm
    _ = K.U ≫ Λ (X ≫ D ≫ ⦇nil, S⦈) ≫ est R := by rel_step [] knapFoldInvZ
    _ = p := by rel_step [Rel.Programs.knapsack.p] xInv
    _ = s := knapSpec.symm

end Rel.Programs.Aop
