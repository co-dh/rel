module

public import Rel.Lang.PreludeLeanDen
public import Rel.Programs.Bitonic

@[expose] public section

namespace Rel.Programs.Bitonic
open Rel Rel.Prog Rel.Prelude

/-! # Den bridge of the bitonic tours (AOP §8.6): Theorem 8.2 at their data

Companion §8.6 (tour-defn, tour-mono, tour-laws; B&dM pp.211-215, freyd `AOP/A8_6_Tour.lean`). The program is
`Rel.Programs.Bitonic` on journeys `[C] × (C × C)`, the initial algebra `listParam` of `F(X) = (C × C) + C × X`;
here its words are read on elements (`wrapEl`, `consEl`, `replaceHeadEl`, `startEl`, `droplEl`, `droprEl`), the
cost is freyd's `outcost`, `incost` at a city cost `tc`, and the thinning order is freyd's
`Q ≜ R ∩ next₂ next₂° ∩ head₂ head₂°`: the book's `Q` without the `head₂` conjunct is refuted there
(`tour_mono_dropl_Q_false`). -/

variable {C : Obj}

/-- the journeys' initial algebra: `listParam` at `F(X) = (C × C) + C × X` -/
abbrev I (C : Obj) := Rel.Lang.listParam C (C.prod C)

/-- `wrap` on elements: `[a, b]` -/
def wrapEl (p : C.El × C.El) : (Journey C).El := ([], p)
/-- `cons` on elements: `[a] ⧺ x` -/
def consEl (a : C.El) (x : (Journey C).El) : (Journey C).El := (a :: x.1, x.2)
/-- tour-defn: `head = α° [π₁, π₁]`, the first city -/
def headEl (x : (Journey C).El) : C.El := x.1.headD x.2.1
/-- tour-defn: `next = α° [π₂, π₂ head]`, the second city -/
def nextEl (x : (Journey C).El) : C.El := match x.1 with
  | [] => x.2.2
  | _ :: xs => xs.headD x.2.1
/-- `replaceHead` on elements: the first city replaced by `a` -/
def replaceHeadEl (a : C.El) (x : (Journey C).El) : (Journey C).El := match x.1 with
  | [] => ([], (a, x.2.2))
  | _ :: xs => (a :: xs, x.2)

theorem head_cons (a : C.El) (x : (Journey C).El) : headEl (consEl a x) = a := rfl
theorem next_cons (a : C.El) (x : (Journey C).El) : nextEl (consEl a x) = headEl x := rfl
theorem head_replaceHead (a : C.El) (x : (Journey C).El) : headEl (replaceHeadEl a x) = a := by
  rcases x with ⟨_ | ⟨b, xs⟩, c, d⟩ <;> rfl
theorem next_replaceHead (a : C.El) (x : (Journey C).El) : nextEl (replaceHeadEl a x) = nextEl x := by
  rcases x with ⟨_ | ⟨b, xs⟩, c, d⟩ <;> rfl

/-- `start` on elements -/
def startEl (p : C.El × C.El) : (Tour C).El := (wrapEl p, wrapEl p)
/-- `dropl` on elements -/
def droplEl (a : C.El) (t : (Tour C).El) : (Tour C).El := (replaceHeadEl a t.1, consEl a t.2)
/-- `dropr` on elements -/
def droprEl (a : C.El) (t : (Tour C).El) : (Tour C).El := (consEl a t.1, replaceHeadEl a t.2)

/-- the two arms of the specification step: `f₁ = [start, dropl]`, `f₂ = [start, dropr]` -/
abbrev f₁ : (C.El × C.El) ⊕ (C.El × (Tour C).El) → (Tour C).El := Sum.elim startEl fun q => droplEl q.1 q.2
abbrev f₂ : (C.El × C.El) ⊕ (C.El × (Tour C).El) → (Tour C).El := Sum.elim startEl fun q => droprEl q.1 q.2

/-- `α = [wrap, cons]` is the graph of `listParam`'s `α` -/
theorem alphaGraph : (α : Obj.F (C × C) (Journey C) C ⟶ Journey C) = Core.Rel.graph (I C).alpha := by
  funext s y
  apply propext
  rcases s with p | ⟨a, x⟩ <;> obtain ⟨ys, r⟩ := y <;> simp [α, wrap, jcons, junc, Core.Rel.junc, pair, Core.Rel.rpair, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, cons, Row.nil, Rel.Lang.nilDen, Core.Rel.graph, Relation.Comp, Core.Rel.inl, Core.Rel.inr, flip, Rel.Lang.listParam, Core.InitialAlgebra.ofWf, Rel.Lang.alphaParam, Prod.ext_iff]
  aesop

theorem replaceHeadGraph :
    (replaceHead : C × Journey C ⟶ Journey C) = Core.Rel.graph fun q => replaceHeadEl q.1 q.2 := by
  rw [replaceHead, alphaGraph]
  funext q y
  apply propext
  obtain ⟨a, ⟨_ | ⟨b, xs⟩, c, d⟩⟩ := q <;> obtain ⟨ys, r⟩ := y <;> simp [wrap, jcons, pair, Core.Rel.rpair, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, cons, Row.nil, Rel.Lang.nilDen, Core.Rel.graph, Relation.Comp, Core.Rel.inl, Core.Rel.inr, inl, inr, flip, Rel.Lang.listParam, Core.InitialAlgebra.ofWf, Rel.Lang.alphaParam, replaceHeadEl, Prod.ext_iff]
  aesop

theorem startGraph : (start : C × C ⟶ Tour C) = Core.Rel.graph startEl := by
  funext p t
  apply propext
  obtain ⟨⟨y1, r1⟩, ⟨y2, r2⟩⟩ := t
  simp [wrap, start, pair, Core.Rel.rpair, Row.nil, Rel.Lang.nilDen, Core.Rel.graph, Relation.Comp, startEl, wrapEl, Prod.ext_iff]
  aesop

theorem droplGraph : (dropl : C × Tour C ⟶ Tour C) = Core.Rel.graph fun q => droplEl q.1 q.2 := by
  rw [dropl, replaceHeadGraph]
  funext q t
  apply propext
  obtain ⟨a, ⟨x1, r1⟩, ⟨x2, r2⟩⟩ := q
  obtain ⟨⟨y1, s1⟩, ⟨y2, s2⟩⟩ := t
  simp [jcons, pair, Core.Rel.rpair, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, cons, Core.Rel.graph, Relation.Comp, droplEl, consEl, Prod.ext_iff]

theorem droprGraph : (dropr : C × Tour C ⟶ Tour C) = Core.Rel.graph fun q => droprEl q.1 q.2 := by
  rw [dropr, replaceHeadGraph]
  funext q t
  apply propext
  obtain ⟨a, ⟨x1, r1⟩, ⟨x2, r2⟩⟩ := q
  obtain ⟨⟨y1, s1⟩, ⟨y2, s2⟩⟩ := t
  simp [jcons, pair, Core.Rel.rpair, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, cons, Core.Rel.graph, Relation.Comp, droprEl, consEl, Prod.ext_iff]

/-- `[start, dropl]` is the graph of `f₁` -/
theorem startDropl : ([start, dropl] : Obj.F (C × C) (Tour C) C ⟶ Tour C) = Core.Rel.graph f₁ := by
  rw [startGraph, droplGraph]; exact Core.Rel.junc_graph _ _

/-- `[start, dropr]` is the graph of `f₂` -/
theorem startDropr : ([start, dropr] : Obj.F (C × C) (Tour C) C ⟶ Tour C) = Core.Rel.graph f₂ := by
  rw [startGraph, droprGraph]; exact Core.Rel.junc_graph _ _

/-- the specification step is Theorem 8.2's `f₁p₁ ∪ f₂p₂`, `p₁ = p₂ = 𝟙` -/
@[rel law] theorem specGraph : (spec : Obj.F (C × C) (Tour C) C ⟶ Tour C) = Core.Rel.graph f₁ ≫ 𝟙 ⊔ Core.Rel.graph f₂ ≫ 𝟙 := by
  rw [← startDropl, ← startDropr, Relation.comp_eq, Relation.comp_eq]
  funext s t
  apply propext
  rcases s with p | q <;>
    simp [spec, junc, Core.Rel.junc, Relation.Comp, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip]

section
variable (tc : C.El × C.El → Int)

/-- tour-defn: `outcost [a₀,…,aₙ] = tc (a₀,a₁) + ⋯ + tc (aₙ₋₁,aₙ)`, on the cities in front of the last two `q` -/
def outL (q : C.El × C.El) : List C.El → Int
  | [] => tc q
  | a :: xs => tc (a, xs.headD q.1) + outL q xs
/-- tour-defn: `incost [a₀,…,aₙ] = tc (a₁,a₀) + ⋯ + tc (aₙ,aₙ₋₁)` -/
def inL (q : C.El × C.El) : List C.El → Int
  | [] => tc (q.2, q.1)
  | a :: xs => tc (xs.headD q.1, a) + inL q xs
/-- tour-defn: `outcost` -/
def outcost (x : (Journey C).El) : Int := outL tc x.2 x.1
/-- tour-defn: `incost` -/
def incost (x : (Journey C).El) : Int := inL tc x.2 x.1
/-- tour-defn: `cost (x, y) = outcost x + incost y` -/
def cost (t : (Tour C).El) : Int := outcost tc t.1 + incost tc t.2

theorem outcost_replaceHead (a : C.El) (x : (Journey C).El) :
    outcost tc (replaceHeadEl a x) = outcost tc x - tc (headEl x, nextEl x) + tc (a, nextEl x) := by
  rcases x with ⟨_ | ⟨b, xs⟩, c, d⟩ <;> simp only [outcost, replaceHeadEl, outL, headEl, nextEl, List.headD] <;> omega

theorem incost_replaceHead (a : C.El) (x : (Journey C).El) :
    incost tc (replaceHeadEl a x) = incost tc x - tc (nextEl x, headEl x) + tc (nextEl x, a) := by
  rcases x with ⟨_ | ⟨b, xs⟩, c, d⟩ <;> simp only [incost, replaceHeadEl, inL, headEl, nextEl, List.headD] <;> omega

theorem outcost_cons (a : C.El) (x : (Journey C).El) : outcost tc (consEl a x) = tc (a, headEl x) + outcost tc x := rfl
theorem incost_cons (a : C.El) (x : (Journey C).El) : incost tc (consEl a x) = tc (headEl x, a) + incost tc x := rfl

/-- B&dM p.215 (freyd `cost_dropl`): the cost of `dropl (a, (x, y))` -/
theorem cost_dropl (a : C.El) (t : (Tour C).El) :
    cost tc (droplEl a t) = cost tc t + tc (a, nextEl t.1) - tc (headEl t.1, nextEl t.1) + tc (headEl t.2, a) := by
  simp only [cost, droplEl, outcost_replaceHead, incost_cons]; omega

/-- B&dM p.215 (freyd `cost_dropr`): the cost of `dropr (a, (x, y))` -/
theorem cost_dropr (a : C.El) (t : (Tour C).El) :
    cost tc (droprEl a t) = cost tc t + tc (a, headEl t.1) - tc (nextEl t.2, headEl t.2) + tc (nextEl t.2, a) := by
  simp only [cost, droprEl, incost_replaceHead, outcost_cons]; omega

/-- tour-defn: `R ≜ cost ≤ cost°` -/
def R : _root_.Rel (Tour C).El (Tour C).El := fun t u => cost tc t ≤ cost tc u
/-- `Q ≜ R ∩ next₂ next₂° ∩ head₂ head₂°` (freyd's `Q`) -/
def Q : _root_.Rel (Tour C).El (Tour C).El := fun t u =>
  cost tc t ≤ cost tc u ∧ nextEl t.1 = nextEl u.1 ∧ nextEl t.2 = nextEl u.2 ∧ headEl t.1 = headEl u.1 ∧
    headEl t.2 = headEl u.2

/-- `dropl` keeps `Q`: both cost deltas are the same number, and the heads and second cities are fixed by `Q` -/
theorem droplQ (a : C.El) (u u' : (Tour C).El) (hq : Q tc u u') : Q tc (droplEl a u) (droplEl a u') := by
  obtain ⟨hc, hn1, hn2, hh1, hh2⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cost_dropl, cost_dropl, hn1, hh1, hh2]; omega
  · exact (next_replaceHead a u.1).trans (hn1.trans (next_replaceHead a u'.1).symm)
  · exact hh2
  · exact (head_replaceHead a u.1).trans (head_replaceHead a u'.1).symm
  · rfl

/-- `dropr` keeps `Q` -/
theorem droprQ (a : C.El) (u u' : (Tour C).El) (hq : Q tc u u') : Q tc (droprEl a u) (droprEl a u') := by
  obtain ⟨hc, hn1, hn2, hh1, hh2⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cost_dropr, cost_dropr, hn2, hh1, hh2]; omega
  · exact hh1
  · exact (next_replaceHead a u.2).trans (hn2.trans (next_replaceHead a u'.2).symm)
  · rfl
  · exact (head_replaceHead a u.2).trans (head_replaceHead a u'.2).symm

/-- tour-mono, the `dropl` row at `Q`: `F(Q) [start, dropl] ⊑ [start, dropl] Q` -/
@[rel law] theorem monoL :
    [inl, (𝟙 × Q tc) ≫ inr] ≫ [start, dropl] ≤ ([start, dropl] : Obj.F (C × C) (Tour C) C ⟶ Tour C) ≫ Q tc := by
  rw [startDropl, show ([inl, (𝟙 × Q tc) ≫ inr] : Obj.F (C × C) (Tour C) C ⟶ Obj.F (C × C) (Tour C) C) =
    (Lang.plusF (C.prod C) C).relator.map (Q tc) from junc_inl_eq_liftRel _]
  rintro s m ⟨t, hst, hy⟩
  subst hy
  rcases s with p | ⟨a, u⟩ <;> rcases t with p' | ⟨b, u'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at hst
  · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, rfl, le_rfl, rfl, rfl, rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    exact ⟨droplEl a u, rfl, droplQ tc a u u' hq⟩

/-- tour-mono, the `dropr` row at `Q`: `F(Q) [start, dropr] ⊑ [start, dropr] Q` -/
@[rel law] theorem monoR :
    [inl, (𝟙 × Q tc) ≫ inr] ≫ [start, dropr] ≤ ([start, dropr] : Obj.F (C × C) (Tour C) C ⟶ Tour C) ≫ Q tc := by
  rw [startDropr, show ([inl, (𝟙 × Q tc) ≫ inr] : Obj.F (C × C) (Tour C) C ⟶ Obj.F (C × C) (Tour C) C) =
    (Lang.plusF (C.prod C) C).relator.map (Q tc) from junc_inl_eq_liftRel _]
  rintro s m ⟨t, hst, hy⟩
  subst hy
  rcases s with p | ⟨a, u⟩ <;> rcases t with p' | ⟨b, u'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at hst
  · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, rfl, le_rfl, rfl, rfl, rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    exact ⟨droprEl a u, rfl, droprQ tc a u u' hq⟩

/-- `Q` is reflexive -/
@[rel law] theorem qRefl : 𝟙 ≤ Q tc := by rintro p _ rfl; exact ⟨le_rfl, rfl, rfl, rfl, rfl⟩
/-- `Q` is transitive -/
@[rel law] theorem qTrans : Q tc ≫ Q tc ≤ Q tc := by
  rintro p r ⟨q, ⟨h1, a1, a2, a3, a4⟩, h2, b1, b2, b3, b4⟩
  exact ⟨h1.trans h2, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
/-- `Q ⊑ R` -/
@[rel law] theorem qR : Q tc ≤ R tc := fun _ _ h => h.1
/-- `R` is transitive -/
@[rel law] theorem rTrans : R tc ≫ R tc ≤ R tc := by rintro p r ⟨q, h1, h2⟩; exact le_trans h1 h2

end

/-- The data of Theorem 8.2 at the tours (companion tour-laws, B&dM p.215): `f₁ = [start, dropl]`,
    `f₂ = [start, dropr]`, `p₁ = p₂ = 𝟙`, sorted by `⊤` (`merge ⊤ = cat`), thinned by `Q`, minimised by `R`, from the
    book's premises in rel words: `Q` a preorder below the preorder `R`, and tour-mono (`hl`, `hr`; `monoL`, `monoR`
    at the cost's `Q`). -/
def tourThin (Q R : Tour C ⟶ Tour C) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQR : Q ≤ R) (hR : R ≫ R ≤ R)
    (hl : [inl, (𝟙 × Q) ≫ inr] ≫ [start, dropl] ≤ ([start, dropl] : Obj.F (C × C) (Tour C) C ⟶ Tour C) ≫ Q)
    (hr : [inl, (𝟙 × Q) ≫ inr] ≫ [start, dropr] ≤ ([start, dropr] : Obj.F (C × C) (Tour C) C ⟶ Tour C) ≫ Q) :
    Core.BinThin (Lang.plusF (C.prod C) C).relator (Tour C).El where
  f₁ := f₁
  f₂ := f₂
  p₁ := 𝟙
  p₂ := 𝟙
  le := ⊤
  Q := Q
  R := R
  hp₁ := le_rfl
  hp₂ := le_rfl
  Q_refl := hQ1
  Q_trans := hQ
  Q_le_R := hQR
  R_trans := hR
  mono₁ := by
    rw [Relation.comp_eq]
    rwa [startDropl, show ([inl, (𝟙 × Q) ≫ inr] : Obj.F (C × C) (Tour C) C ⟶ Obj.F (C × C) (Tour C) C) =
      (Lang.plusF (C.prod C) C).relator.map Q from junc_inl_eq_liftRel _] at hl
  mono₂ := by
    rw [Relation.comp_eq]
    rwa [startDropr, show ([inl, (𝟙 × Q) ≫ inr] : Obj.F (C × C) (Tour C) C ⟶ Obj.F (C × C) (Tour C) C) =
      (Lang.plusF (C.prod C) C).relator.map Q from junc_inl_eq_liftRel _] at hr
  le_refl := le_top
  le_trans := le_top
  le_conn := le_sup_left
  ord₁ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩
  ord₂ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩

/-- every tour of a journey, listed: the bound that makes `Λ⦇start, dropl ∪ dropr⦈ʳₚ` entire -/
def toursL (q : C.El × C.El) : List C.El → List (Tour C).El
  | [] => [startEl q]
  | a :: xs => (toursL q xs).flatMap fun t => [droplEl a t, droprEl a t]

/-- A journey has finitely many tours: `Λ⦇start, dropl ∪ dropr⦈ʳₚ` is entire, `thinningFold`'s premise in the set
    model (as `paraDom` for the paragraphs). -/
@[rel law] theorem tourDom : dom (Λ (⦇start, dropl ⊔ dropr⦈ʳₚ : Journey C ⟶ Tour C)) = 𝟙 := by
  have sub : (⦇start, dropl ⊔ dropr⦈ʳₚ : Journey C ⟶ Tour C) ≤ fun x t => t ∈ toursL x.2 x.1 := by
    rintro ⟨xs, q⟩ t h
    rw [foldRP_iff] at h
    induction xs generalizing t with
    | nil =>
      rw [startGraph] at h
      exact List.mem_singleton.2 h
    | cons a xs ih =>
      obtain ⟨c, hc, hd⟩ := h
      simp only [toursL, List.mem_flatMap]
      refine ⟨c, ih c hc, ?_⟩
      rcases hd with hd | hd
      · rw [droplGraph] at hd
        exact hd ▸ List.mem_cons_self ..
      · rw [droprGraph] at hd
        exact hd ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)
  exact lamBoundEntire fun x => ⟨toursL x.2 x.1, fun t h => sub x t h⟩

/-- `E = 𝟙` is `α°`-closed, Theorem 8.2's premise on the inputs it reads -/
@[rel law] theorem tourE : (𝟙 ≫ (Core.Rel.graph (I C).alpha)° : _root_.Rel (Journey C).El ((Lang.plusF (C.prod C) C).relator.F (Journey C).El)) ≤
    𝟙 ≫ (Core.Rel.graph (I C).alpha)° ≫ (Lang.plusF (C.prod C) C).relator.map 𝟙 :=
  le_of_eq (by rw [Core.Relator.map_id, Relation.comp_eq])

/-- companion tour-laws (B&dM p.215): the program's step `cpL ⟨list [start, dropl], list [start, dropr]⟩ merge(⊤)
    thinL(Q)` refines Theorem 8.2's body at `tourThin` (`mergeSpec`, `thinLSpec`; `filter 𝟙` keeps every candidate). -/
@[rel law] theorem tourBody (Q : Tour C ⟶ Tour C) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (X : Journey C ⟶ (Tour C).L) :
    𝟙 ≫ (Core.Rel.graph (I C).alpha)° ≫ (Lang.plusF (C.prod C) C).relator.map X ≫ [inl ≫ step Q, inr ≫ step Q] ≤
      (Core.Rel.graph (I C).alpha)° ≫ (Lang.plusF (C.prod C) C).relator.map X ≫ (Lang.listPlusCp (C.prod C) C).cpL ≫
        Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph f₁) ≫ Core.Sorting.spec.filter 𝟙)
          (Core.listRelator.map (Core.Rel.graph f₂) ≫ Core.Sorting.spec.filter 𝟙) ≫
        Core.Sorting.spec.merge ⊤ ≫ Core.Sorting.spec.thinL Q := by
  have keep : ∀ (f : (C.El × C.El) ⊕ (C.El × (Tour C).El) → (Tour C).El),
      (Core.listRelator.map (Core.Rel.graph f) : _root_.Rel _ (List (Tour C).El)) ≤
        Core.listRelator.map (Core.Rel.graph f) ≫ Core.Sorting.spec.filter 𝟙 :=
    fun _ x y h => ⟨y, h, List.Sublist.refl _, fun _ => ⟨fun h => ⟨h, rfl⟩, And.left⟩⟩
  rw [Relation.eq_comp, show ([inl ≫ step Q, inr ≫ step Q] : Obj.F (C × C) (Tour C).L C ⟶ (Tour C).L) = step Q from
    Core.Rel.junc_eta _, step, startDropl, startDropr]
  refine Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono
    (Core.Rel.rpair_mono (keep _) (keep _))
    (Core.Rel.comp_mono (mergeSpec le_top le_sup_left) (thinLSpec hQ1 hQ)))))

end Rel.Programs.Bitonic
