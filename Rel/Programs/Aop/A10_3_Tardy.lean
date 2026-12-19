module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.PreludeLeanDen

@[expose] public section

rel_module

/-! # Laws of freyd §10.3 (`AOP/A10_3_Tardy.lean`) as Lean declarations

Not restated: `pickBranchLe` (if `P ⊑ H` then `P Y ⊑ H Y`) is `Core.Rel.comp_mono h le_rfl`; `gFn_inl` (10.3a,
p.144, `g ≜ [zero, penalty]`: `inl [Z, P] = Z`) is `Core.Rel.inl_junc`.
Ported over parameters: `k_mono` as `kMono`, `cost_alg_k` as `costAlgK`, `tardy_mono` as `tardyMono`,
`cost_alg_bmax` as `costAlgBmax`, `bagify_recip_le` as `bagifyRecipLe` and `tardy_tail` as `tardyTail`, with
`zero`, `penalty`, `bmax`, `cost` and `≥` parameters and the facts the book reads off the integers (`cost`'s
equations, `bmax` commutative and monotone, (10.7) `add_le`) hypotheses, as knapsack takes `Num.U` (owner R); the
concrete program on `Obj.long` is `Rel.Programs.tardy`.
`bagify_recip_alg` (its `⊑` half) as `bagifyRecipAlg`, `tardy_modular` as `tardyModular`, `Q_choice` as `qChoice` over
a bag-penalty parameter `f` and `tardy_greedy` (10.3d) as `tardyGreedy`, `tardy_laws` as `tardyLaws` (Theorem 10.1 in context, `greedySnocContext`,
at `H ≜ bagify°`, freyd `tardy_H`/`hylo_fixed` as `tardyFix`).
Not ported: `R_eq` (a syntactic identity: `R` is defined as `cost ≫ ge° ≫ cost°`); `penalty_eq_bagPenalty`;
`tardy_branch` (`est_arm₂_le` over `F Unit Job` with `Bag Job`); `alg_cost_self` (`habs` stays a premise); the runs
are `Rel.Programs.tardy`'s.
The order premises are relative to a universe `U` the costs take (`hzU`, `hcU`, `hpU`): `≥` reflexive on `U`
(`U ≤ ge`) and `bmax` monotone with its second argument in `U`, so the unrelativised statement is the case `U = 𝟙`.
`tardyLawsLong` is the instance at `Obj.long`, `bmax = Row.max`, `≤ = leq U` for `U = lo…hi` without the null word
(`Num.U` of `Rel.Programs.tardy`), every premise on `max` and `≤` discharged by a law (`maxComm`, `maxIdem`,
`maxMono`, `maxMonoGe`, `rangeGe`, `leqTrans`). -/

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


/-- B&dM p.255 (freyd `hylo_fixed` at `tardy_H`): `H = bagify°` is the fixed point `β° F(bagify°) α = bagify°`,
    `β = [nil, snag]`, `α = [nil, snoc]`: `β°` as a sum (`junc_recip`), the junctions taken apart, then `bagifyCata`'s
    fold read back through its cancellation (`foldLCancel`) and conversed. -/
theorem tardyFix :
    ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)° ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
      ≫ [nil, Row.snoc] = (bagify : A.L ⟶ A.Bag)° := calc
  ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)° ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
      ≫ [nil, Row.snoc]
      = ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)° ≫ [nil, (bagify° × 𝟙) ≫ Row.snoc] := by
        rel_step [] (Core.Rel.sumMap_junc 𝟙 ((bagify (A := A))° × 𝟙) (nil (A := Obj.one)) (Row.snoc (A := A)))
  _ = (nil ≫ bagify)° ≫ nil ⊔ snag° ≫ (bagify° × 𝟙) ≫ Row.snoc := by
        rel_step [] (Core.Rel.junc_recip_junc (nil (A := Obj.one) ≫ bagify (A := A)) snag (nil (A := Obj.one))
          (((bagify (A := A))° × 𝟙) ≫ Row.snoc))
  _ = (nil ≫ bagify)° ≫ nil ⊔ snag° ≫ (bagify × 𝟙)° ≫ Row.snoc := by rel_step [] (prodRecip (bagify (A := A)) 𝟙)
  _ = (nil° ≫ (nil ≫ bagify) ⊔ Row.snoc° ≫ (bagify × 𝟙) ≫ snag)° := by rel_step [] rfl
  _ = (nil° ≫ (nil ≫ bagify) ⊔ Row.snoc° ≫ (⦇nil ≫ bagify, snag⦈ × 𝟙) ≫ snag)° := by rel_step [] (bagifyCata (A := A))
  _ = (⦇nil ≫ bagify, snag⦈ : A.L ⟶ A.Bag)° := by rel_step [nil] (foldLCancel (nil ≫ bagify) (snag (A := A)))
  _ = (bagify : A.L ⟶ A.Bag)° := by rel_step [] (bagifyCata (A := A))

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
theorem kMono (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (ge U : N ⟶ N) (hr : U ≤ ge)
    (hzU : zero ≤ zero ≫ U) (hpU : penalty ≤ penalty ≫ U) (hb : (ge × U) ≫ bmax ≤ bmax ≫ ge) :
    ([inl, ((ge × 𝟙) × 𝟙) ≫ inr] : Obj.one + ((N × A.Bag) × A) ⟶ Obj.one + ((N × A.Bag) × A)) ≫ kStep zero penalty bmax
      ≤ kStep zero penalty bmax ≫ ge :=
  calc ([inl, ((ge × 𝟙) × 𝟙) ≫ inr] : Obj.one + ((N × A.Bag) × A) ⟶ Obj.one + ((N × A.Bag) × A)) ≫ kStep zero penalty bmax
      = [zero, ((ge × 𝟙) × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by
        rel_step [kStep] (Core.Rel.sumMap_junc 𝟙 ((ge × 𝟙) × 𝟙) zero (pair (π₁ ≫ π₁) (pair (π₁ ≫ π₂) π₂) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax))
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (ge × (𝟙 × 𝟙)) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by
        rel_step [] (prodAssocNat (C := A.Bag) (E := A.Bag) (P := A) (Q := A) ge 𝟙 𝟙)
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (ge × 𝟙) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax] := by rel_step [] (prodId (A := A.Bag) (B := A))
    _ ≤ [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (ge × 𝟙) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty ≫ U)) ≫ bmax] := by rel_step [] hpU
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (ge × 𝟙) ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ (𝟙 × U) ≫ bmax] := by
        rel_step [] (prodComp (A := N) (B := N) (C := N) 𝟙 𝟙 ((bagify° × 𝟙) ≫ penalty) U)
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ (ge × 𝟙) ≫ (𝟙 × U) ≫ bmax] := by
        rel_step [] (prodInterchange ge ((bagify° × 𝟙) ≫ penalty))
    _ = [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ (ge × U) ≫ bmax] := by
        rel_step [] (prodComp ge 𝟙 𝟙 U)
    _ ≤ [zero, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax ≫ ge] := by rel_step [] hb
    _ ≤ [zero ≫ U, ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ((bagify° × 𝟙) ≫ penalty)) ≫ bmax ≫ ge] := by rel_step [] hzU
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
        rel_step [] (Core.Rel.rpair_rprodMap (π₁ ≫ cost) (prod bagify 𝟙) 𝟙 ((bagify° × 𝟙) ≫ penalty))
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
theorem tardyMono (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (cost : A.L ⟶ N) (ge U : N ⟶ N)
    (hr : U ≤ ge) (hzU : zero ≤ zero ≫ U) (hpU : penalty ≤ penalty ≫ U)
    (hb : (ge × U) ≫ bmax ≤ bmax ≫ ge) (hnil : nil ≫ cost = zero)
    (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ bmax) (hpen : (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ penalty = penalty)
    (hE : 𝟙 ≤ cost ≫ cost°) (hS : cost° ≫ cost ≤ 𝟙) :
    ([inl, (((R cost ge)° ⊓ (bagify ≫ bagify°)) × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc]
      ≤ [nil, Row.snoc] ≫ (R cost ge)° :=
  calc ([inl, (((R cost ge)° ⊓ (bagify ≫ bagify°)) × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.L × A))
        ≫ [nil, Row.snoc]
      ≤ [nil, Row.snoc] ≫ (R cost ge)° := by
        rel_step [R] (Core.Relator.pres_in_context (snocBase _) hE hS bagifyRecipComp.le
          (costAlgK zero penalty bmax cost hnil hsnoc hpen) (kMono zero penalty bmax ge U hr hzU hpU hb))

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
    _ = [zero, ⟨penalty, π₁ ≫ cost⟩ ≫ bmax] := by rel_step [] (Core.Rel.rpair_swap (π₁ ≫ cost) penalty)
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
theorem bagifyRecipLe (zero : Obj.one ⟶ N) (cost : A.L ⟶ N) (ge U : N ⟶ N) (hr : U ≤ ge) (hcU : cost ≤ cost ≫ U)
    (hnil : nil ≫ cost = zero)
    (hE : 𝟙 ≤ cost ≫ cost°) (hadd : insertAny ≤ π₁ ≫ R cost ge) :
    ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify°
      ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ m zero cost ≫ ge° ≫ cost° :=
  calc ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify°
        = [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, insertAny] := by rel_step [] (bagifyRecipCata (A := A))
    _ ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, π₁ ≫ R cost ge] := by rel_step [] hadd
    _ ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil ≫ cost ≫ cost°, π₁ ≫ R cost ge] := by
        rel_step [] (Core.Rel.comp_mono (le_refl (nil (A := Obj.one) (B := A))) hE)
    _ ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil ≫ cost ≫ U° ≫ cost°, π₁ ≫ R cost ge] := by
        rel_step [] (Core.Rel.recip_mono hcU)
    _ = [inl, (bagify° × 𝟙) ≫ inr] ≫ [zero ≫ U° ≫ cost°, π₁ ≫ R cost ge] := by rel_step [] hnil
    _ ≤ [inl, (bagify° × 𝟙) ≫ inr] ≫ [zero ≫ ge° ≫ cost°, π₁ ≫ R cost ge] := by rel_step [] (Core.Rel.recip_mono hr)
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
        ≫ [nil (A := Obj.one), Row.snoc (A := A)] ≫ cost ≫ cost° := by rel_step [] hE
    _ = ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩
        ≫ (⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ : Obj.one + (A.L × A) ⟶ N × N)°
        ≫ ⟨g zero penalty, [nil (A := Obj.one), Row.snoc (A := A)] ≫ cost⟩ ≫ bmax ≫ cost° := by rel_step [] habs
    _ ≤ ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩ ≫ bmax ≫ cost° := by
        rel_step [] (Core.Rel.rpair_simple hg hc)
    _ = ⟨g zero penalty, m zero cost⟩ ≫ (ge° × ge°) ≫ bmax ≫ cost° := by
        rel_step [] (Core.Rel.rpair_rprodMap (g zero penalty) (m zero cost) ge° ge°)
    _ ≤ ⟨g zero penalty, m zero cost⟩ ≫ bmax ≫ ge° ≫ cost° := by rel_step [] hb
    _ = ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost ≫ ge° ≫ cost° := by
        rel_step [] (costAlgBmax zero penalty bmax cost hnil hsnoc hcomm hz)

/-- B&dM p.257 (freyd `bagify_recip_alg`, AOP/A10_3_Tardy.lean:769), the half the greedy step uses:
    `[nil, snag]° F(bagify°) [nil, snoc] ⊑ bagify°` — a schedule built on any ordering of a bag's front is an ordering
    of the bag. One step per reason: `F` keeps converses, `F` past the junction, `snag`'s definition, (10.3c) the
    step `snocBagify`, the junction absorbs `bagify`, `[nil, snoc]` simple. -/
theorem bagifyRecipAlg :
    ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°
        ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc]
      ≤ (bagify : A.L ⟶ A.Bag)° := calc
  ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°
        ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc]
      = (([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A))
          ≫ ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag))° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) :=
        by rel_step [] (Core.Relator.map_recip (snocBase A.El) (bagify (A := A)))
  _ = ([nil ≫ bagify, (bagify × 𝟙) ≫ snag] : Obj.one + (A.L × A) ⟶ A.Bag)°
        ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) :=
        by rel_step []
          (Core.Rel.sumMap_junc 𝟙 ((bagify (A := A)) × 𝟙) (nil (A := Obj.one) ≫ bagify) snag)
  _ = ([nil ≫ bagify, (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ Row.snoc ≫ bagify] : Obj.one + (A.L × A) ⟶ A.Bag)°
        ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) := by rel_step [snag, snoc, cat] (snocRow (A := A))
  _ = ([nil ≫ bagify, Row.snoc ≫ bagify] : Obj.one + (A.L × A) ⟶ A.Bag)°
        ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) := by rel_step [] (snocBagify (A := A))
  _ = (([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ bagify)° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) :=
        by rel_step [] (Core.Rel.junc_comp (nil (A := Obj.one)) Row.snoc (bagify (A := A)))
  _ = (Core.Rel.graph (Rel.Lang.listSnoc A).alpha ≫ bagify)° ≫ Core.Rel.graph (Rel.Lang.listSnoc A).alpha := by
        rel_step [nil] (juncNilSnoc (A := A))
  _ ≤ (bagify : A.L ⟶ A.Bag)° := by rel_step [] (Core.Rel.graph_simple (Rel.Lang.listSnoc A).alpha)

/-- B&dM p.257, the modular law twice (freyd `tardy_modular`, AOP/A10_3_Tardy.lean:828):
    `(Q F(bagify°) α) ∩ (F(bagify°) M) ⊑ F(bagify°) ((F(bagify) Q F(bagify°)) ∩ (M α°)) α` — the two schedules share
    the decomposition `F(bagify°)` picks, so the meet moves inside it. One step per reason: `∩` commutes, the modular
    law, `F` keeps converses, `∩` commutes, the modular law. -/
theorem tardyModular (Q : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.Bag × A)) (M : Obj.one + (A.L × A) ⟶ A.L) :
    (Q ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc])
        ⊓ (([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ M)
      ≤ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ ((([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ Q
            ≫ [inl, (bagify° × 𝟙) ≫ inr])
          ⊓ (M ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)°)) ≫ [nil, Row.snoc] := calc
  (Q ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc])
        ⊓ (([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ M)
      = (([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ M)
        ⊓ (Q ≫ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, Row.snoc]) :=
        by rel_step [] (inf_comm (Q ≫ [inl, ((bagify (A := A))° × 𝟙) ≫ inr] ≫ [nil (A := Obj.one), Row.snoc (A := A)])
          ([inl, ((bagify (A := A))° × 𝟙) ≫ inr] ≫ M))
  _ ≤ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ (M ⊓ (([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))°
          ≫ Q ≫ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, Row.snoc])) :=
        by rel_step [] (Core.Allegory.modular' (C := Core.RelObj) [inl, ((bagify (A := A))° × 𝟙) ≫ inr] M
          (Q ≫ [inl, ((bagify (A := A))° × 𝟙) ≫ inr] ≫ [nil (A := Obj.one), Row.snoc (A := A)]))
  _ = ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ (M ⊓ (([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A))
          ≫ Q ≫ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, Row.snoc])) :=
        by rel_step [] (Core.Relator.map_recip (snocBase A.El) (bagify (A := A)))
  _ = ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ ((([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A))
          ≫ Q ≫ [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, Row.snoc]) ⊓ M) :=
        by rel_step [] (inf_comm M
          ([inl, ((bagify (A := A)) × 𝟙) ≫ inr] ≫ Q ≫ [inl, ((bagify (A := A))° × 𝟙) ≫ inr]
            ≫ [nil (A := Obj.one), Row.snoc (A := A)]))
  _ ≤ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ ((([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ Q
            ≫ [inl, (bagify° × 𝟙) ≫ inr])
          ⊓ (M ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)°)) ≫ [nil, Row.snoc] :=
        by rel_step [] (Core.Rel.modular
          ([inl, ((bagify (A := A)) × 𝟙) ≫ inr] ≫ Q ≫ [inl, ((bagify (A := A))° × 𝟙) ≫ inr])
          [nil (A := Obj.one), Row.snoc (A := A)] M)

/-- B&dM p.257, the choice of `Q` (freyd `Q_choice`, AOP/A10_3_Tardy.lean:785): `F(bagify) Q F(bagify°) = g ≤ g°` at
    `Q ≜ f ≤ f°`, `f` the bag penalty, which `F(bagify)` turns into `g` (`hf`, a premise over the parameters, as
    `costAlgK`'s `hpen`). One step per reason: `hf`, `F` keeps converses, `hf` under the converse. -/
theorem qChoice (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (ge : N ⟶ N) (f : Obj.one + (A.Bag × A) ⟶ N)
    (hf : ([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ f = g zero penalty) :
    ([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ (f ≫ ge° ≫ f°)
        ≫ [inl, (bagify° × 𝟙) ≫ inr]
      = g zero penalty ≫ ge° ≫ (g zero penalty)° := calc
  ([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ (f ≫ ge° ≫ f°)
        ≫ [inl, (bagify° × 𝟙) ≫ inr]
      = g zero penalty ≫ ge° ≫ f° ≫ [inl, (bagify° × 𝟙) ≫ inr] := by rel_step [] hf
  _ = g zero penalty ≫ ge° ≫ f° ≫ ([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A))° :=
        by rel_step [] (Core.Relator.map_recip (snocBase A.El) (bagify (A := A)))
  _ = g zero penalty ≫ ge° ≫ (g zero penalty)° := by rel_step [] hf

/-- companion (10.3d) tardy-greedy (PDF p.148), B&dM (10.3) p.257 (freyd `tardy_greedy`, AOP/A10_3_Tardy.lean:902):
    the greedy condition in context, `(Q ∩ β β°) F(bagify°) α ⊑ F(bagify°) α R` at `Q ≜ f ≤ f°`, `β = [nil, snag]` —
    a schedule of a bag ending in a job of least penalty is no worse than any schedule of the same bag. One step per
    hint of the book: `∩` past composition, `bagifyRecipAlg`, (10.3) `bagifyRecipLe`, `tardyModular`, `qChoice`,
    `pairRecipPair`, (10.3e) `tardyTail`; the integer facts are those rows' premises. -/
theorem tardyGreedy (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (cost : A.L ⟶ N) (ge : N ⟶ N)
    (f : Obj.one + (A.Bag × A) ⟶ N) (U : N ⟶ N) (hr : U ≤ ge) (hcU : cost ≤ cost ≫ U) (hnil : nil ≫ cost = zero)
    (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ bmax) (hcomm : ⟨π₂, π₁⟩ ≫ bmax = bmax)
    (hz : ⟨zero, zero⟩ ≫ bmax = zero) (hE : 𝟙 ≤ cost ≫ cost°) (hadd : insertAny ≤ π₁ ≫ R cost ge)
    (habs : ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      = ⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ ≫ bmax)
    (hg : (g zero penalty)° ≫ g zero penalty ≤ 𝟙)
    (hc : (([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost)° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      ≤ 𝟙)
    (hb : (ge° × ge°) ≫ bmax ≤ bmax ≫ ge°)
    (hf : ([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ f = g zero penalty) :
    ((f ≫ ge° ≫ f°) ⊓ (([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ [nil ≫ bagify, snag]°))
        ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc]
      ≤ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc] ≫ R cost ge :=
  calc
  ((f ≫ ge° ≫ f°) ⊓ (([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ [nil ≫ bagify, snag]°))
        ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc]
      ≤ (f ≫ ge° ≫ f° ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc])
        ⊓ (([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ [nil ≫ bagify, snag]° ≫ [inl, (bagify° × 𝟙) ≫ inr]
          ≫ [nil, Row.snoc]) :=
        by rel_step [] (Core.Allegory.inf_comp_le (C := Core.RelObj.{0}) (f ≫ ge° ≫ f°)
          ([nil (A := Obj.one) ≫ bagify (A := A), snag] ≫ [nil (A := Obj.one) ≫ bagify (A := A), snag]°)
          ([inl, ((bagify (A := A))° × 𝟙) ≫ inr] ≫ [nil (A := Obj.one), Row.snoc (A := A)]))
  _ ≤ (f ≫ ge° ≫ f° ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc])
        ⊓ (([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify°) := by rel_step [] (bagifyRecipAlg (A := A))
  _ ≤ (f ≫ ge° ≫ f° ≫ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc])
        ⊓ (([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ m zero cost ≫ ge° ≫ cost°) :=
        by rel_step [] (bagifyRecipLe zero cost ge U hr hcU hnil hE hadd)
  _ ≤ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ ((([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ (f ≫ ge° ≫ f°)
            ≫ [inl, (bagify° × 𝟙) ≫ inr])
          ⊓ (m zero cost ≫ ge° ≫ cost° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)°)) ≫ [nil, Row.snoc] :=
        by rel_step [] (tardyModular (f ≫ ge° ≫ f°) (m zero cost ≫ ge° ≫ cost°))
  _ = ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ ((g zero penalty ≫ ge° ≫ (g zero penalty)°)
          ⊓ (m zero cost ≫ ge° ≫ cost° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)°)) ≫ [nil, Row.snoc] :=
        by rel_step [] (qChoice zero penalty ge f hf)
  _ = ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A))
        ≫ ⟨g zero penalty ≫ ge°, m zero cost ≫ ge°⟩
        ≫ (⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ : Obj.one + (A.L × A) ⟶ N × N)°
        ≫ [nil, Row.snoc] :=
        by rel_step [] (pairRecipPair (g zero penalty ≫ ge°) (m zero cost ≫ ge°) (g zero penalty)
          ([nil (A := Obj.one), Row.snoc (A := A)] ≫ cost))
  _ ≤ ([inl, (bagify° × 𝟙) ≫ inr] : Obj.one + (A.Bag × A) ⟶ Obj.one + (A.L × A)) ≫ [nil, Row.snoc] ≫ R cost ge :=
        by rel_step [] (tardyTail zero penalty bmax cost ge hnil hsnoc hcomm hz hE habs hg hc hb)

/-- B&dM p.255: `R = cost ≤ cost°` is reflexive, `cost` entire (`hE`) with values in `U` (`hcU`) and `≤` reflexive
    on `U` (`hr`). -/
theorem rRefl (cost : A.L ⟶ N) (ge U : N ⟶ N) (hr : U ≤ ge) (hcU : cost ≤ cost ≫ U) (hE : 𝟙 ≤ cost ≫ cost°) :
    𝟙 ≤ R cost ge :=
  calc (𝟙 : A.L ⟶ A.L) ≤ cost ≫ cost° := hE
    _ ≤ cost ≫ U° ≫ cost° := by rel_step [] (Core.Rel.recip_mono hcU)
    _ ≤ cost ≫ ge° ≫ cost° := by rel_step [] (Core.Rel.recip_mono hr)
    _ = R cost ge := by rel_step [R] rfl

/-- B&dM p.255: `R = cost ≤ cost°` is transitive, `cost` simple (`hS`) and `≥` transitive (`hge`). -/
theorem rTrans (cost : A.L ⟶ N) (ge : N ⟶ N) (hge : ge° ≫ ge° ≤ ge°) (hS : cost° ≫ cost ≤ 𝟙) :
    R cost ge ≫ R cost ge ≤ R cost ge :=
  calc R cost ge ≫ R cost ge = cost ≫ ge° ≫ cost° ≫ cost ≫ ge° ≫ cost° := by rel_step [R] rfl
    _ ≤ cost ≫ ge° ≫ ge° ≫ cost° := by rel_step [] hS
    _ ≤ cost ≫ ge° ≫ cost° := by rel_step [] hge
    _ = R cost ge := by rel_step [R] rfl

/-- B&dM p.255: `α = [nil, snoc]` is simple, the graph of the list algebra (`juncNilSnoc`). -/
theorem nilSnocSimple : ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)° ≫ [nil, Row.snoc] ≤ 𝟙 :=
  calc ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L)° ≫ [nil, Row.snoc]
      = (Core.Rel.graph (Rel.Lang.listSnoc A).alpha)° ≫ Core.Rel.graph (Rel.Lang.listSnoc A).alpha := by
        rel_step [nil] (juncNilSnoc (A := A))
    _ ≤ 𝟙 := by rel_step [] (Core.Rel.graph_simple (Rel.Lang.listSnoc A).alpha)

/-- **tardy-laws** (10.3d headline), companion §10.3 (PDF p.148), B&dM p.257 (freyd `tardy_laws`): the schedule of
    least maximum penalty is refined by the greedy fold committing a job of least penalty last,
    `μX. Λ([nil, snag]°) est(Q) F(X) α ⊑ Λ(bagify°) est(R)` at `Q ≜ f ≤ f°`: Theorem 10.1 in context
    (`greedySnocContext`) at `H ≜ bagify°` (`tardyFix`), monotonicity among schedules of one bag (`tardyMono`), the
    greedy condition among decompositions of one bag (`tardyGreedy`), `R` a preorder (`rRefl`, `rTrans`), `α` simple
    (`nilSnocSimple`). The integer facts are the parameters' premises; `Λ(bagify°)` is entire on bags, a bag having finitely
    many orderings (`lamBagifyRecipDom`). -/
theorem tardyLaws (zero : Obj.one ⟶ N) (penalty : A.L × A ⟶ N) (bmax : N × N ⟶ N) (cost : A.L ⟶ N) (ge : N ⟶ N)
    (f : Obj.one + (A.Bag × A) ⟶ N) (U : N ⟶ N) (hr : U ≤ ge) (hge : ge° ≫ ge° ≤ ge°)
    (hb1 : (ge × U) ≫ bmax ≤ bmax ≫ ge) (hzU : zero ≤ zero ≫ U) (hcU : cost ≤ cost ≫ U) (hpU : penalty ≤ penalty ≫ U)
    (hnil : nil ≫ cost = zero) (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ bmax)
    (hpen : (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ penalty = penalty) (hcomm : ⟨π₂, π₁⟩ ≫ bmax = bmax)
    (hz : ⟨zero, zero⟩ ≫ bmax = zero) (hE : 𝟙 ≤ cost ≫ cost°) (hS : cost° ≫ cost ≤ 𝟙)
    (hadd : insertAny ≤ π₁ ≫ R cost ge)
    (habs : ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      = ⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ ≫ bmax)
    (hg : (g zero penalty)° ≫ g zero penalty ≤ 𝟙)
    (hc : (([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost)° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      ≤ 𝟙)
    (hb : (ge° × ge°) ≫ bmax ≤ bmax ≫ ge°)
    (hf : ([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ f = g zero penalty) :
    Core.Rel.mu (fun X => Λ ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°
        ≫ ((elems ≫ «∋») ⊓ (((f ≫ ge° ≫ f°) ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr] ≫ [nil, Row.snoc]) ≤
      Λ (bagify : A.L ⟶ A.Bag)° ≫ ((elems ≫ «∋») ⊓ ((R cost ge ⊔ 𝟙) / (elems ≫ «∋»))°) :=
  calc Core.Rel.mu (fun X => Λ ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°
        ≫ ((elems ≫ «∋») ⊓ (((f ≫ ge° ≫ f°) ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr] ≫ [nil, Row.snoc])
    _ = 𝟙 ≫ Core.Rel.mu (fun X => Λ ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°
        ≫ ((elems ≫ «∋») ⊓ (((f ≫ ge° ≫ f°) ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr] ≫ [nil, Row.snoc]) := by
        rel_step [] rfl
    _ ≤ Λ (bagify : A.L ⟶ A.Bag)° ≫ ((elems ≫ «∋») ⊓ ((R cost ge ⊔ 𝟙) / (elems ≫ «∋»))°) := by
        rel_step [] (greedySnocContext [nil (A := Obj.one) ≫ bagify (A := A), snag]° (f ≫ ge° ≫ f°)
          [nil (A := Obj.one), Row.snoc (A := A)] bagify° (R cost ge) 𝟙 le_rfl (by rel_step [] sectId) lamBagifyRecipDom.ge tardyFix (rRefl cost ge U hr hcU hE) (rTrans cost ge hge hS)
          (le_trans (Core.Rel.comp_mono inf_le_left le_rfl)
            (tardyMono zero penalty bmax cost ge U hr hzU hpU hb1 hnil hsnoc hpen hE hS))
          nilSnocSimple
          (tardyGreedy zero penalty bmax cost ge f U hr hcU hnil hsnoc hcomm hz hE hadd habs hg hc hb hf))

/-- **tardy-laws at `Obj.long`** (owner R: a signed quantity is `Obj.long`, a law needing no wrap holds under a
    universe premise): `tardyLaws` at `bmax = Row.max`, `≤ = leq U` for `U = lo…hi` a range without the null (the
    program's `Num.U` is `-60…60`). Every premise on `max` and `≤` is a law: ``≥` reflexive on `U`
    (`rangeGe`), `≤` and transitive (`leqTrans`), `max` monotone (`maxMonoGe`, `maxMono`), commutative (`maxComm`) and
    idempotent at `zero` (`maxIdem`); the premises on `zero`, `penalty`, `cost` and `f` stay. -/
theorem tardyLawsLong (lo hi : Int) (hlo : -9223372036854775808 < lo) (zero : Obj.one ⟶ Obj.long)
    (penalty : A.L × A ⟶ Obj.long) (cost : A.L ⟶ Obj.long) (f : Obj.one + (A.Bag × A) ⟶ Obj.long)
    (hzS : zero° ≫ zero ≤ 𝟙) (hzU : zero ≤ zero ≫ range lo hi) (hcU : cost ≤ cost ≫ range lo hi)
    (hpU : penalty ≤ penalty ≫ range lo hi)
    (hnil : nil ≫ cost = zero) (hsnoc : Row.snoc ≫ cost = ⟨π₁ ≫ cost, penalty⟩ ≫ Row.max)
    (hpen : (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ penalty = penalty) (hE : 𝟙 ≤ cost ≫ cost°) (hS : cost° ≫ cost ≤ 𝟙)
    (hadd : insertAny ≤ π₁ ≫ R cost (leq (range lo hi))°)
    (habs : ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      = ⟨g zero penalty, ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost⟩ ≫ Row.max)
    (hg : (g zero penalty)° ≫ g zero penalty ≤ 𝟙)
    (hc : (([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost)° ≫ ([nil, Row.snoc] : Obj.one + (A.L × A) ⟶ A.L) ≫ cost
      ≤ 𝟙)
    (hf : ([inl, (bagify × 𝟙) ≫ inr] : Obj.one + (A.L × A) ⟶ Obj.one + (A.Bag × A)) ≫ f = g zero penalty) :
    Core.Rel.mu (fun X => Λ ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°
        ≫ ((elems ≫ «∋») ⊓ (((f ≫ leq (range lo hi) ≫ f°) ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr]
        ≫ [nil, Row.snoc]) ≤
      Λ (bagify : A.L ⟶ A.Bag)° ≫ ((elems ≫ «∋») ⊓ ((R cost (leq (range lo hi))° ⊔ 𝟙) / (elems ≫ «∋»))°) :=
  calc Core.Rel.mu (fun X => Λ ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°
        ≫ ((elems ≫ «∋») ⊓ (((f ≫ leq (range lo hi) ≫ f°) ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr]
        ≫ [nil, Row.snoc])
    _ ≤ Λ (bagify : A.L ⟶ A.Bag)° ≫ ((elems ≫ «∋») ⊓ ((R cost (leq (range lo hi))° ⊔ 𝟙) / (elems ≫ «∋»))°) := by
        rel_step [] (tardyLaws zero penalty Row.max cost (leq (range lo hi))° f (range lo hi)
          (rangeGe lo hi) (leqTrans lo hi) (maxMonoGe lo hi hlo) hzU hcU hpU hnil hsnoc hpen
          maxComm (maxIdem zero lo hi hlo hzS hzU) hE hS hadd habs hg hc (maxMono lo hi hlo) hf)

end Cost

end Rel.Programs.Aop.Tardy
