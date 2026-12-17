import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §10.3 (`AOP/A10_3_Tardy.lean`) as Lean declarations

Not restated: `pickBranchLe` (if `P ⊑ H` then `P Y ⊑ H Y`) is `Core.Rel.comp_mono h le_rfl`; `gFn_inl` (10.3a,
p.144, `g ≜ [zero, penalty]`: `inl [Z, P] = Z`) is `Core.Rel.inl_junc`.
Ported over parameters: `k_mono` as `kMono`, `cost_alg_k` as `costAlgK`, `tardy_mono` as `tardyMono`,
`cost_alg_bmax` as `costAlgBmax`, `bagify_recip_le` as `bagifyRecipLe` and `tardy_tail` as `tardyTail`, with
`zero`, `penalty`, `bmax`, `cost` and `≥` parameters and the facts the book reads off the integers (`cost`'s
equations, `bmax` commutative and monotone, (10.7) `add_le`) hypotheses, as knapsack takes `Num.U` (owner R); the
concrete program on `Obj.long` is `Rel.Programs.tardy`.
Not ported: `R_eq` (a syntactic identity: `R` is defined as `cost ≫ ge° ≫ cost°`); `penalty_eq_bagPenalty`;
`tardy_greedy` (10.3d) and `tardy_branch` (`est_arm₂_le` over `F Unit Job` with `Bag Job`); the runs are
`Rel.Programs.tardy`'s. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop.Tardy

variable {A : Obj}

/-- B&dM (10.3c), p.256 (freyd `bagify_cata`, AOP/A10_3_Tardy.lean:235): `bagify = ⦇nil, snag⦈`, the bag of a list is
    the fold placing each element in the bag of the elements before it. -/
theorem bagifyCata : (bagify : A.L ⟶ A.Bag) = ⦇nil ≫ bagify, snag⦈ := calc
  (bagify : A.L ⟶ A.Bag) = 𝟙 ≫ bagify := by rel_step [] (Relation.eq_comp (r := bagify (A := A)))
  _ = ⦇Λ (⊥ : Obj.one ⟶ A) ≫ elems, Row.snoc⦈ ≫ bagify := by rel_step [] (foldLReflect (A := A))
  _ = ⦇(Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ bagify, (bagify° × 𝟙) ≫ Row.snoc ≫ bagify⦈ := foldFusion rfl snocBagify
  _ = ⦇nil ≫ bagify, snag⦈ := by rel_step [nil, snoc, snag, cat] (snocRow (A := A))

/-- B&dM p.256 `add` (freyd `AddP`): `(x, a)` to `x` with `a` inserted at any position, the split `x = u ++ v` joined
    back as `u ++ a :: v`; named `insertAny` because `add` is the sum of numbers (plan fork G). -/
def insertAny : A.L × A ⟶ A.L := (cat° × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ cat

/-- B&dM (10.8), p.256, Exercise 10.8 (freyd `bagify_recip_cata`, AOP/A10_3_Tardy.lean:452):
    `[nil, snag] bagify° = F(bagify°) [nil, insertAny]`, so `bagify°` is a fold on bags. -/
theorem bagifyRecipCata :
    ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify° =
      [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, insertAny] := calc
  ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify°
      = ([(nil ≫ bagify) ≫ bagify°, snag ≫ bagify°] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (Core.Rel.junc_comp (nil (A := Obj.one) ≫ bagify (A := A)) snag bagify°)
  _ = ([nil, snag ≫ bagify°] : Obj.one + (A.Bag × A) ⟶ A.L) := by rel_step [nil] (nilBagifyRecip (A := A))
  _ = ([nil, (bagify° × 𝟙) ≫ Row.snoc ≫ bagify ≫ bagify°] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [snag, snoc, cat] (snocRow (A := A))
  _ = ([nil, (bagify° × 𝟙) ≫ (Row.cat° × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ Row.cat]
        : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (bagifyRecipSnoc (A := A))
  _ = ([nil, (bagify° × 𝟙) ≫ insertAny] : Obj.one + (A.Bag × A) ⟶ A.L) := by rel_step [insertAny, cat] (catRow (C := A))
  _ = ([inl ≫ [nil, insertAny], (bagify° × 𝟙) ≫ insertAny] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (Core.Rel.inl_junc (nil (A := Obj.one)) (insertAny (A := A)))
  _ = ([inl ≫ [nil, insertAny], (bagify° × 𝟙) ≫ inr ≫ [nil, insertAny]] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (Core.Rel.inr_junc (nil (A := Obj.one)) (insertAny (A := A)))
  _ = [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, insertAny] :=
      by rel_step [] (Core.Rel.junc_comp (inl (A := Obj.one) (B := A.L × A)) (((bagify (A := A))° × 𝟙) ≫ inr)
        (junc (nil (A := Obj.one)) (insertAny (A := A))))

section Cost

variable {N : Obj}

/-- B&amp;dM p.256 (companion tardy-defn, 10-greedy.typ:341): `k ≜ [zero, assocr (𝟙 × ((bagify° × 𝟙) penalty)) bmax]`, the
    step `cost` is a fold of once the schedule carries its bag; `zero`, `penalty` and `bmax` are parameters, since
    the penalty `ct − due` is signed and rel has no signed object. -/
def kStep (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) : Obj.one + ((N × A.Bag) × A) ⟶ N :=
  [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax]

/-- companion (10.2) tardy-k-mono (PDF p.145), B&amp;dM Exercise 10.5, p.258: `F(≥ × 𝟙) k ⊑ k ≥` — a larger cost before the
    last job gives a larger cost after it. One step per reason: `F` on the arms, `assocr` natural, `≥` past
    `𝟙 × penalty`, `bmax` monotone in its first argument (`hb`), `≥` reflexive (`hr`), the arms back. -/
theorem kMono (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (ge : N ⟶ N) (hr : 𝟙 ≤ ge)
    (hb : (ge × 𝟙) ≫ bmax ≤ bmax ≫ ge) :
    ([inl, ((ge × 𝟙) × 𝟙) ≫ inr] : Obj.one + ((N × A.Bag) × A) ⟶ Obj.one + ((N × A.Bag) × A)) ≫ kStep zero penalty bmax
      ≤ kStep zero penalty bmax ≫ ge :=
  calc ([inl, ((ge × 𝟙) × 𝟙) ≫ inr] : Obj.one + ((N × A.Bag) × A) ⟶ Obj.one + ((N × A.Bag) × A)) ≫ kStep zero penalty bmax
      = [zero, ((ge × 𝟙) × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by
        rel_step [kStep] (Core.Rel.sumMap_junc 𝟙 ((ge × 𝟙) × 𝟙) zero (pair (π₁ ≫ π₁) (pair (π₁ ≫ π₂) π₂) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax))
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (ge × (𝟙 × 𝟙)) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by
        rel_step [] (prodAssocNat (C := A.Bag) (E := A.Bag) (P := A) (Q := A) ge 𝟙 𝟙)
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (ge × 𝟙) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by rel_step [] (prodId (A := A.Bag) (B := A))
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ (ge × 𝟙) ≫ bmax] := by
        rel_step [] (prodInterchange ge ((bagify° × 𝟙) ≫ penalty))
    _ ≤ [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax ≫ ge] := by rel_step [] hb
    _ ≤ [zero ≫ ge, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax ≫ ge] := by rel_step [] hr
    _ = kStep zero penalty bmax ≫ ge := by
        rel_step [kStep] (Core.Rel.junc_comp zero (pair (π₁ ≫ π₁) (pair (π₁ ≫ π₂) π₂) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax) ge)

/-- companion (10.3b) tardy-cost-k (PDF p.144), B&amp;dM p.256: `α cost = F⟨cost, bagify⟩ k` — the cost of a schedule is got
    from the cost and the bag of the schedule before its last job, and that job. `cost`'s two equations (`hnil`,
    `hsnoc`: `cost (xs ⧺ [j]) = bmax (cost xs, penalty (xs, j))`) and `penalty` reading only the bag (`hpen`) are
    hypotheses over the parameters, as in `kMono`. -/
theorem costAlgK (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (cost : A.L ⟶ N)
    (hnil : nil ≫ cost = zero) (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ bmax)
    (hpen : (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ penalty = penalty) :
    ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      = [inl, (⟨cost, bagify⟩ × 𝟙) ≫ inr] ≫ kStep zero penalty bmax :=
  calc ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost = ([nil ≫ cost, Row.snoc ≫ cost] : Obj.one + (A.L × A) ⟶ N) := by
        rel_step [] (Core.Rel.junc_comp (nil (A := Obj.one)) Row.snoc cost)
    _ = [zero, Row.snoc ≫ cost] := by rel_step [] hnil
    _ = [zero, ⟨π₁ ≫ cost, penalty⟩ ≫ bmax] := by rel_step [] hsnoc
    _ = [zero, ⟨π₁ ≫ cost, (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ penalty⟩ ≫ bmax] := by rel_step [] hpen.symm
    _ = [zero, ⟨π₁ ≫ cost, bagify × 𝟙⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by
        rel_step [] (pairProd (π₁ ≫ cost) (prod bagify 𝟙) 𝟙 ((bagify° × 𝟙) ≫ penalty))
    _ = [zero, (⟨cost, bagify⟩ × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by
        rel_step [] (pairProdAssocr (P := A) cost bagify)
    _ = [inl, (⟨cost, bagify⟩ × 𝟙) ≫ inr] ≫ kStep zero penalty bmax := by
        rel_step [kStep] (Core.Rel.sumMap_junc 𝟙 (prod (pair cost bagify) 𝟙) zero (pair (π₁ ≫ π₁) (pair (π₁ ≫ π₂) π₂) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax))

/-- B&dM p.255 (companion tardy-defn): `R ≜ cost ≤ cost°`, a schedule to each one costing no less; `≤` is `ge°`. -/
def R (cost : A.L ⟶ N) (ge : N ⟶ N) : A.L ⟶ A.L := cost ≫ ge° ≫ cost°

/-- companion (10.4)/(10.7) tardy-mono (PDF p.145), B&dM (10.2) p.256: `F(R° ∩ bagify bagify°) α ⊑ α R°` — improving the
    schedule before the last job, among schedules of the same bag, improves the whole schedule. One step, as the book:
    Proposition 9.3 (`Relator.pres_in_context`) at the snoc base functor `snocBase`, `S ≜ bagify`, `≼ ≜ ≥`, with
    `costAlgK` and `kMono`; `cost` a map (`hE`, `hS`), as freyd's `graph Fn.cost`. -/
theorem tardyMono (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (cost : A.L ⟶ N) (ge : N ⟶ N)
    (hr : 𝟙 ≤ ge) (hb : (ge × 𝟙) ≫ bmax ≤ bmax ≫ ge) (hnil : nil ≫ cost = zero)
    (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ bmax) (hpen : (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ penalty = penalty)
    (hE : 𝟙 ≤ cost ≫ cost°) (hS : cost° ≫ cost ≤ 𝟙) :
    ([inl, (((R cost ge)° ⊓ (bagify ≫ bagify°)) × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc]
      ≤ [nil, Row.snoc] ≫ (R cost ge)° :=
  calc ([inl, (((R cost ge)° ⊓ (bagify ≫ bagify°)) × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.L × A))
        ≫ [nil, Row.snoc]
      ≤ [nil, Row.snoc] ≫ (R cost ge)° := by
        rel_step [R] (Core.Relator.pres_in_context (snocBase _) hE hS bagifyRecipComp.le
          (costAlgK zero penalty bmax cost hnil hsnoc hpen) (kMono zero penalty bmax ge hr hb))

/-- companion (10.5) tardy-defn (PDF p.145), B&dM p.256: `g ≜ [zero, penalty]`, the penalty of the last job. -/
def g (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) : Obj.one + (A.L × A) ⟶ N := [zero, penalty]

/-- companion (10.6) tardy-defn (PDF p.145), B&dM p.256: `m ≜ [zero, π₁ cost]`, the cost of the schedule before the
    last job (B&dM's `h`). -/
def m (zero : Obj.one ⟶ N) (cost : A.L ⟶ N) : Obj.one + (A.L × A) ⟶ N := [zero, π₁ ≫ cost]

/-- companion (10.4) tardy-cost-bmax (PDF p.145), B&dM Exercise 10.6, p.256: `α cost = ⟨g, m⟩ bmax` — the cost of a
    schedule is the larger of the penalty of its last job and the cost of the schedule before it. One step per
    reason: `cost`'s equations (`hnil`, `hsnoc`), `bmax` commutes (`hcomm`) and `bmax(0, 0) = 0` (`hz`), then the
    junction/split exchange `Core.Rel.junc_rpair`. -/
theorem costAlgBmax (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (cost : A.L ⟶ N)
    (hnil : nil ≫ cost = zero) (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ bmax)
    (hcomm : ⟨π₂, π₁⟩ ≫ bmax = bmax) (hz : ⟨zero, zero⟩ ≫ bmax = zero) :
    ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost = ⟨g zero penalty, m zero cost⟩ ≫ bmax :=
  calc ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost = ([nil ≫ cost, Row.snoc ≫ cost] : Obj.one + (A.L × A) ⟶ N) := by
        rel_step [] (Core.Rel.junc_comp (nil (A := Obj.one)) Row.snoc cost)
    _ = [zero, Row.snoc ≫ cost] := by rel_step [] hnil
    _ = [zero, ⟨π₁ ≫ cost, penalty⟩ ≫ bmax] := by rel_step [] hsnoc
    _ = [zero, ⟨π₁ ≫ cost, penalty⟩ ≫ ⟨π₂, π₁⟩ ≫ bmax] := by rel_step [] hcomm
    _ = [zero, ⟨penalty, π₁ ≫ cost⟩ ≫ bmax] := by rel_step [] (pairSwap (π₁ ≫ cost) penalty)
    _ = [⟨zero, zero⟩ ≫ bmax, ⟨penalty, π₁ ≫ cost⟩ ≫ bmax] := by rel_step [] hz
    _ = ([⟨zero, zero⟩, ⟨penalty, π₁ ≫ cost⟩] : Obj.one + (A.L × A) ⟶ N × N) ≫ bmax := by
        rel_step [] (Core.Rel.junc_comp (pair zero zero) (pair penalty (π₁ ≫ cost)) bmax)
    _ = ⟨[zero, penalty], [zero, π₁ ≫ cost]⟩ ≫ bmax := by
        rel_step [] (Core.Rel.junc_rpair zero zero penalty (π₁ ≫ cost))
    _ = ⟨g zero penalty, m zero cost⟩ ≫ bmax := by rel_step [g, m] rfl

/-- companion (10.3) tardy-bag-le (PDF p.147), B&dM p.256, "putting (10.7) and (10.8) together":
    `[nil, snag] bagify° ⊑ F(bagify°) m ≤ cost°` — a schedule of a bag costs at least the cost of the rest after its last
    job. One step per reason: (10.8) `bagifyRecipCata`, (10.7) under `[nil, −]` (`hadd`: inserting a job never lowers
    the cost, a premise over the parameters, as the book needs `ct`, `wt` non-negative), `cost` entire (`hE`),
    `nil cost = zero`, `≤` reflexive (`hr`), the definitions of `R` and `m`. -/
theorem bagifyRecipLe (zero : Obj.one ⟶ N) (cost : A.L ⟶ N) (ge : N ⟶ N) (hr : 𝟙 ≤ ge) (hnil : nil ≫ cost = zero)
    (hE : 𝟙 ≤ cost ≫ cost°) (hadd : insertAny ≤ π₁ ≫ R cost ge) :
    ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify°
      ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ m zero cost ≫ ge° ≫ cost° :=
  calc ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify°
        = [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, insertAny] := by rel_step [] (bagifyRecipCata (A := A))
    _ ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, π₁ ≫ R cost ge] := by rel_step [] hadd
    _ ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil ≫ cost ≫ cost°, π₁ ≫ R cost ge] := by
        rel_step [] (Core.Rel.comp_mono (le_refl (nil (A := Obj.one) (B := A))) hE)
    _ = [inl, (bagify° × 𝟙) ≫ inr] ≫ [zero ≫ cost°, π₁ ≫ R cost ge] := by rel_step [] hnil
    _ ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ [zero ≫ ge° ≫ cost°, π₁ ≫ R cost ge] := by
        rel_step [] (Core.Rel.comp_mono (Core.Rel.recip_mono hr) (le_refl cost°))
    _ = [inl, (bagify° × 𝟙) ≫ inr] ≫ [zero ≫ ge° ≫ cost°, π₁ ≫ cost ≫ ge° ≫ cost°] := by rel_step [R] rfl
    _ = [inl, (bagify° × 𝟙) ≫ inr] ≫ m zero cost ≫ ge° ≫ cost° := by
        rel_step [m] (Core.Rel.junc_comp zero (π₁ (B := A) ≫ cost) (ge° ≫ cost°))

/-- companion (10.3e) tardy-tail (PDF p.148), B&dM p.257, "to complete the proof it is sufficient to show":
    `⟨g ≤, m ≤⟩ ⟨g, α cost⟩° α ⊑ α R` — a job whose penalty is at most the last penalty, put after a schedule costing
    at most the cost before the last job, gives a schedule costing at most the whole. One step per reason: `cost`
    entire (`hE`), `α cost = ⟨g, α cost⟩ bmax` (`habs`, the last penalty is below the cost), `⟨g, α cost⟩` simple
    (`hg`, `hc`: both are maps), `bmax` monotone (`hb`, after pairing absorbs the product), (10.4) `costAlgBmax`, the definition of `R`. -/
theorem tardyTail (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (cost : A.L ⟶ N) (ge : N ⟶ N)
    (hnil : nil ≫ cost = zero) (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ bmax)
    (hcomm : ⟨π₂, π₁⟩ ≫ bmax = bmax) (hz : ⟨zero, zero⟩ ≫ bmax = zero) (hE : 𝟙 ≤ cost ≫ cost°)
    (habs : ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      = ⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ ≫ bmax)
    (hg : (g zero penalty)° ≫ g zero penalty ≤ 𝟙)
    (hc : (([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost)° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost ≤ 𝟙)
    (hb : (ge° × ge°) ≫ bmax ≤ bmax ≫ ge°) :
    ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩
        ≫ (⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ : Obj.one + (A.L × A) ⟶ N × N)°
        ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)
      ≤ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ R cost ge :=
  calc ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩
        ≫ (⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ : Obj.one + (A.L × A) ⟶ N × N)°
        ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)
      ≤ ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩
        ≫ (⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ : Obj.one + (A.L × A) ⟶ N × N)°
        ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost ≫ cost° := by rel_step [] hE
    _ = ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩
        ≫ (⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ : Obj.one + (A.L × A) ⟶ N × N)°
        ≫ ⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ ≫ bmax ≫ cost° := by rel_step [] habs
    _ ≤ ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩ ≫ bmax ≫ cost° := by
        rel_step [] (Core.Rel.rpair_simple hg hc)
    _ = ⟨g zero penalty, m zero cost⟩ ≫ (ge° × ge°) ≫ bmax ≫ cost° := by
        rel_step [] (pairProd (g zero penalty) (m zero cost) ge° ge°)
    _ ≤ ⟨g zero penalty, m zero cost⟩ ≫ bmax ≫ ge° ≫ cost° := by rel_step [] hb
    _ = ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost ≫ ge° ≫ cost° := by
        rel_step [] (costAlgBmax zero penalty bmax cost hnil hsnoc hcomm hz)
    _ = ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ R cost ge := by rel_step [R] rfl

end Cost

end Rel.Programs.Aop.Tardy
