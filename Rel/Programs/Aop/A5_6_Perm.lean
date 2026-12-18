import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.PreludeLeanDen

rel_module

/-! # B&dM §5.6 "Permutations" (p.130–131): bags by `bnil`, `bcons`, and `perm` as a cons-list fold

rel's bag is `Obj.bag` (a `Multiset`), not a free algebra: `bnil`, `bcons` are Mathlib's `0`, `Multiset.cons` as graphs
(`Rel.Prog`, beside `bagify`), and the book's definition `bagify = ⦇bnil, bcons⦈` is the theorem `bagifyCons`. Book composition is right to left; `≫` is left to
right, so the book's `f·g` is `g ≫ f`. The snoc side (`snag`, B&dM §10.3) is `Rel.Programs.Aop.Tardy`.
Not ported: `perms = ⦇wrap nil, list add · cpr⦈` (p.131): rel has no law for `Λ` of a right fold `⦇e, f⦈ʳ`
(`Core.InitialAlgebra.lam_fold` is stated on the initial algebra, with no bridge to `⦇e, f⦈ʳ`). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop.Perm

variable {A B C : Obj}

/-- B&dM p.130 `assocl`: `(a, (b, c)) ↦ ((a, b), c)`. -/
def assocl : A × (B × C) ⟶ (A × B) × C := ⟨⟨π₁, π₂ ≫ π₁⟩, π₂ ≫ π₂⟩
/-- B&dM p.130 `assocr`: `((a, b), c) ↦ (a, (b, c))`. -/
def assocr : (A × B) × C ⟶ A × (B × C) := ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩
/-- B&dM p.130 `swap`: `(a, b) ↦ (b, a)`. -/
def swap : A × B ⟶ B × A := ⟨π₂, π₁⟩
/-- B&dM p.130 `exch = assocr · (swap × id) · assocl`: `(a, (b, c)) ↦ (b, (a, c))`. -/
def exch : A × (B × C) ⟶ B × (A × C) := assocl ≫ (swap × 𝟙) ≫ assocr
/-- B&dM p.131 `add = cat · (id × cons) · exch · (id × cat°)`: `(a, x) ↦ y ⧺ [a] ⧺ z` with `y ⧺ z = x`; named `insertAny`
    because `add` is the sum of numbers (as `Tardy.insertAny`, its snoc sibling). -/
def insertAny : A × A.L ⟶ A.L := (𝟙 × cat°) ≫ exch ≫ (𝟙 × cons) ≫ cat

/-- B&dM p.130 `exch = assocr (swap × id) assocl` as one pairing, `(a, (b, c)) ↦ (b, (a, c))`: every arrow a graph of
    a function, so both sides reduce to one graph (`graph_comp`, `rpair_graph`, `rprodMap_graph`). -/
theorem assoclSwapAssocr : (exch : A × (B × C) ⟶ B × (A × C)) = ⟨π₂ ≫ π₁, ⟨π₁, π₂ ≫ π₂⟩⟩ := calc
  (exch : A × (B × C) ⟶ B × (A × C)) = ⟨⟨π₁, π₂ ≫ π₁⟩, π₂ ≫ π₂⟩ ≫ (⟨π₂, π₁⟩ × Core.Rel.graph id) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ := by
        rel_step [exch, assocl, swap, assocr] (Core.Rel.graph_id (α := C.El))
  _ = ⟨π₂ ≫ π₁, ⟨π₁, π₂ ≫ π₂⟩⟩ := by
        rel_step [pair, prod, π₁, π₂, Core.Rel.graph_comp, Core.Rel.rpair_graph, Core.Rel.graph_comp, Core.Rel.rpair_graph,
          Core.Rel.rprodMap_graph, Core.Rel.graph_comp, Core.Rel.rpair_graph, Core.Rel.graph_comp] rfl

/-- B&dM p.130: `bcons (id × bcons) = bcons (id × bcons) exch`, the order of a bag's elements is irrelevant: `bconsSwap`,
    then `exch` as a pairing. -/
theorem bconsExch : (𝟙 × bcons (A := A)) ≫ bcons = exch ≫ (𝟙 × bcons) ≫ bcons := calc
  (𝟙 × bcons (A := A)) ≫ bcons = ⟨π₂ ≫ π₁, ⟨π₁, π₂ ≫ π₂⟩⟩ ≫ (𝟙 × bcons) ≫ bcons := by rel_step [] (bconsSwap (A := A))
  _ = exch ≫ (𝟙 × bcons) ≫ bcons := by rel_step [] (assoclSwapAssocr (A := A) (B := A) (C := A.Bag))

/-- B&dM p.130: bagging `a :: x` puts `a` into the bag of `x`, `bagify · cons = bcons · (id × bagify)`: both sides graphs
    (`graph_comp`, `rprodMap_graph`, `graph_id`), equal as `↑(a :: x) = a ::ₘ ↑x` holds by definition. -/
theorem consBcons : (cons ≫ bagify : A × A.L ⟶ A.Bag) = (𝟙 × bagify) ≫ bcons := calc
  (cons ≫ bagify : A × A.L ⟶ A.Bag) = Core.Rel.graph (fun p : A.El × List A.El => p.1 ::ₘ (p.2 : Multiset A.El)) := by
        rel_step [cons, bagify, Core.Rel.graph_comp] rfl
  _ = (Core.Rel.graph id × bagify) ≫ bcons := by
        rel_step [bcons, bagify, prod, Core.Rel.rprodMap_graph, Core.Rel.graph_comp] rfl
  _ = (𝟙 × bagify) ≫ bcons := by rel_step [] (Core.Rel.graph_id (α := A.El))

/-- B&dM p.130, the book's definition of `bagify`: `bagify = ⦇bnil, bcons⦈` on cons lists, by reflection `foldRId`,
    fusion (`foldrFusion`) with `consBcons`, and `nil` a graph (`↑[] = 0` by definition); mirror of `Tardy.bagifyCata`. -/
theorem bagifyCons : (bagify : A.L ⟶ A.Bag) = ⦇bnil, bcons⦈ʳ := calc
  (bagify : A.L ⟶ A.Bag) = 𝟙 ≫ bagify := by rel_step [] (Relation.eq_comp (r := bagify (A := A)))
  _ = ⦇Λ (⊥ : Obj.one ⟶ A) ≫ elems, cons⦈ʳ ≫ bagify := by rel_step [] (foldRId (A := A))
  _ = ⦇(Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ bagify, bcons⦈ʳ := foldrFusion rfl consBcons
  _ = ⦇Core.Rel.graph (fun _ => ([] : List A.El)) ≫ bagify, bcons⦈ʳ := by rel_step [] (nilGraph (A := A))
  _ = ⦇bnil, bcons⦈ʳ := by rel_step [bnil, bagify, Core.Rel.graph_comp] rfl

/-- B&dM p.131 (exercise): `perm · cons = perm · cons · (id × perm)` at `perm = bagify° · bagify` (`Prelude.permBag`):
    `consBcons`, `bagify` surjective (`bagifyRecipComp`) and `×` a functor. -/
theorem permCons : (cons : A × A.L ⟶ A.L) ≫ bagify ≫ bagify° = (𝟙 × (bagify ≫ bagify°)) ≫ cons ≫ bagify ≫ bagify° := calc
  (cons : A × A.L ⟶ A.L) ≫ bagify ≫ bagify° = (𝟙 × bagify) ≫ (𝟙 × bagify°) ≫ cons ≫ bagify ≫ bagify° := by
        rel_step [] (consBagify (A := A))
  _ = (𝟙 × (bagify ≫ bagify°)) ≫ cons ≫ bagify ≫ bagify° := by
        rel_step [] (prodComp (A := A) (B := A) (C := A) 𝟙 𝟙 (bagify (A := A)) bagify°)

/-- `swap` is natural: `(R × id) · swap = swap · (id × R)`, both the pair `⟨π₂ R, π₁⟩` (`rpair_rprodMap`, `rpair_swap`). -/
theorem swapNat {P Q : Obj} (R : P ⟶ Q) : (⟨π₂, π₁⟩ : A × P ⟶ P × A) ≫ (R × 𝟙) = (𝟙 × R) ≫ ⟨π₂, π₁⟩ := calc
  (⟨π₂, π₁⟩ : A × P ⟶ P × A) ≫ (R × 𝟙) = ⟨π₂ ≫ R, π₁⟩ := by
        rel_step [] (Core.Rel.rpair_rprodMap (π₂ (A := A) (B := P)) (π₁ (A := A) (B := P)) R 𝟙)
  _ = (𝟙 × R) ≫ ⟨π₂, π₁⟩ := by rel_step [] (Core.Rel.rpair_swap (π₁ (A := A) (B := P)) (π₂ ≫ R))

/-- `exch · (id × cons)` is `Tardy.insertAny`'s middle pairing after `swap`: every arrow a graph of a function. -/
theorem exchCons : (exch ≫ (𝟙 × cons) : A × (A.L × A.L) ⟶ A.L × A.L) = ⟨π₂, π₁⟩ ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ := calc
  (exch ≫ (𝟙 × cons) : A × (A.L × A.L) ⟶ A.L × A.L) = ⟨π₂ ≫ π₁, ⟨π₁, π₂ ≫ π₂⟩⟩ ≫ (Core.Rel.graph id × cons) := by
        rel_step [assoclSwapAssocr] (Core.Rel.graph_id (α := A.L.El))
  _ = ⟨π₂, π₁⟩ ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ := by
        rel_step [cons, pair, prod, π₁, π₂, Core.Rel.graph_comp, Core.Rel.rpair_graph, Core.Rel.graph_comp, Core.Rel.rpair_graph,
          Core.Rel.rprodMap_graph, Core.Rel.graph_comp, Core.Rel.rpair_graph, Core.Rel.graph_comp] rfl

/-- B&dM p.131: `bagify° · bcons = add · (id × bagify°)`, so `bagify°` folds `bcons` into `add`: `bcons` through `snoc`
    (`snocBcons`, `bagify` surjective), the snoc step `bagifyRecipSnoc` of Exercise 10.8, `swap` natural, `exch` a pairing. -/
theorem bconsBagifyRecip : (bcons : A × A.Bag ⟶ A.Bag) ≫ bagify° = (𝟙 × bagify°) ≫ insertAny := calc
  (bcons : A × A.Bag ⟶ A.Bag) ≫ bagify° = ⟨π₂, π₁⟩ ≫ ⟨π₂, π₁⟩ ≫ bcons ≫ bagify° := by
        rel_step [] (Core.Rel.rpair_swap (π₂ (A := A) (B := A.Bag)) (π₁ (A := A) (B := A.Bag)))
  _ = ⟨π₂, π₁⟩ ≫ ((bagify° ≫ bagify) × 𝟙) ≫ ⟨π₂, π₁⟩ ≫ bcons ≫ bagify° := by rel_step [] (bagifyRecipComp (A := A))
  _ = ⟨π₂, π₁⟩ ≫ (bagify° × 𝟙) ≫ (bagify × 𝟙) ≫ ⟨π₂, π₁⟩ ≫ bcons ≫ bagify° := by
        rel_step [] (prodComp (A := A.Bag) (B := A.L) (C := A.Bag) (E := A) (P := A) (Q := A) bagify° bagify 𝟙 𝟙)
  _ = ⟨π₂, π₁⟩ ≫ (bagify° × 𝟙) ≫ Row.snoc ≫ bagify ≫ bagify° := by rel_step [] (snocBcons (A := A))
  _ = ⟨π₂, π₁⟩ ≫ (bagify° × 𝟙) ≫ (Row.cat° × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ Row.cat := by
        rel_step [] (bagifyRecipSnoc (A := A))
  _ = ⟨π₂, π₁⟩ ≫ ((bagify° ≫ Row.cat°) × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ Row.cat := by
        rel_step [] (prodComp (A := A.Bag) (B := A.L) (C := A.L × A.L) (E := A) (P := A) (Q := A) bagify° (Row.cat (A := A))° 𝟙 𝟙)
  _ = (𝟙 × (bagify° ≫ Row.cat°)) ≫ ⟨π₂, π₁⟩ ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ Row.cat := by
        rel_step [] (swapNat (A := A) (bagify° ≫ (Row.cat (A := A))°))
  _ = (𝟙 × bagify°) ≫ (𝟙 × Row.cat°) ≫ ⟨π₂, π₁⟩ ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ Row.cat := by
        rel_step [] (prodComp (A := A) (B := A) (C := A) (E := A.Bag) (P := A.L) (Q := A.L × A.L) 𝟙 𝟙 bagify° (Row.cat (A := A))°)
  _ = (𝟙 × bagify°) ≫ (𝟙 × Row.cat°) ≫ exch ≫ (𝟙 × cons) ≫ Row.cat := by rel_step [] (exchCons (A := A))
  _ = (𝟙 × bagify°) ≫ insertAny := by rel_step [insertAny, cat] (catRow (C := A))

/-- B&dM p.131, the step the book skips ("depends on the fact that bags can be viewed as an initial algebra"):
    `perm = ⦇nil, add⦈` on cons lists, `perm = bagify° · bagify`: `bagifyCons`, fusion of `bagify°` (`foldrFusion`) with
    `bconsBagifyRecip`, and `↑[] = 0` (`nilBagifyRecip`). -/
theorem permCata : (bagify ≫ bagify° : A.L ⟶ A.L) = ⦇nil, insertAny⦈ʳ := calc
  (bagify ≫ bagify° : A.L ⟶ A.L) = ⦇bnil, bcons⦈ʳ ≫ bagify° := by rel_step [] (bagifyCons (A := A))
  _ = ⦇bnil ≫ bagify°, insertAny⦈ʳ := foldrFusion rfl bconsBagifyRecip
  _ = ⦇(Core.Rel.graph (fun _ => ([] : List A.El)) ≫ bagify) ≫ bagify°, insertAny⦈ʳ := by
        rel_step [bnil, bagify, Core.Rel.graph_comp] rfl
  _ = ⦇(Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ bagify ≫ bagify°, insertAny⦈ʳ := by rel_step [] (nilGraph (A := A))
  _ = ⦇nil, insertAny⦈ʳ := by rel_step [nil] (nilBagifyRecip (A := A))

end Rel.Programs.Aop.Perm
