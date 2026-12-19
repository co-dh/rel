module

public import Rel.Lang.PreludeLeanDen
public import Rel.Programs.Paragraph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Den bridge of the paragraph problem (AOP §8.5): Theorem 8.2 at its data

Companion §8.5 (para-defn, para-mono, para-laws; PDF pp.98-101, B&dM pp.207-210). The integer readings `widthZ`,
`wasteZ`, `okZ`, `RZ`, `QZ` of the program's Rel words (`Paragraph.width` …, over `Obj.long`). The word lengths are a parameter
`len` and the line width a parameter `w`, the facts the book reads off them premises (`hlen`: no word has negative
length, without which para-mono fails, freyd `AOP/A8_5_Paragraph.lean`). The paragraphs are non-empty arrays of
non-empty arrays (`(W.L⁺).L⁺`) built by the fold over `listPlus W` (`F(X) = W + W × X`); the specification step is
`[start, new ∪ glue (ok w)]`, sorted by `≼ ≜ ⊤` (the book's `P ≜ ⊤`) and thinned by `Q ≜ R ∩ head head°`. -/

namespace Rel.Programs.Paragraph
open Rel Rel.Prog Rel.Prelude

variable {W : Obj} (len : W.El → Int) (w : Int)

/-- para-defn: `width ≜ ⦇[length, (length × 𝟙) plus succ]⦈`, the words' lengths plus one space between neighbours -/
def widthZ (l : (Line W).El) : Int := (l.1.map len).sum + ((l.1.length : Int) - 1)

/-- `head` read on elements: the first line -/
def headEl (p : (Para W).El) : (Line W).El := p.1.head p.2

/-- the summand of `collect ≜ list(sqr) sum` -/
def sqr (n : Int) : Int := n * n

/-- `init list(white w) collect` on the lines: the last line wastes nothing -/
def wasteL : List (Line W).El → Int
  | [] => 0
  | [_] => 0
  | x :: y :: t => sqr (w - widthZ len x) + wasteL (y :: t)

/-- para-defn: `waste w` -/
def wasteZ (p : (Para W).El) : Int := wasteL len w p.1

/-- `start` read on elements: `[[a]]` -/
def startEl (a : W.El) : (Para W).El := ⟨[⟨[a], List.cons_ne_nil _ _⟩], List.cons_ne_nil _ _⟩
/-- `new` read on elements: `[[a]] ⧺ xs` -/
def newEl (a : W.El) (p : (Para W).El) : (Para W).El := ⟨⟨[a], List.cons_ne_nil _ _⟩ :: p.1, List.cons_ne_nil _ _⟩
/-- `glue` read on elements: `[[a] ⧺ head xs] ⧺ tail xs` -/
def glueEl (a : W.El) (p : (Para W).El) : (Para W).El :=
  ⟨⟨a :: (headEl p).1, List.cons_ne_nil _ _⟩ :: p.1.tail, List.cons_ne_nil _ _⟩

/-- `head` is the graph of `headEl` -/
@[rel law] theorem headGraph : (head : Para W ⟶ Line W) = Core.Rel.graph headEl := by
  funext p l
  apply propext
  obtain ⟨x, rfl⟩ := Lang.alphaNonEmptyEl_onto p
  rcases x with m | ⟨m, q⟩ <;>
    simp [head, junc, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Row.α, π₁, Core.Rel.π₁, Core.Rel.graph,
      Relation.Comp, Lang.alphaNonEmptyEl, headEl, flip, eq_comm]
  exact ⟨fun h => h.elim And.left And.left, fun h => (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩

/-- the two arms of the specification step as functions: `f₁ = [start, new]`, `f₂ = [start, glue]` -/
abbrev f₁ : W.El ⊕ (W.El × (Para W).El) → (Para W).El := Sum.elim startEl fun q => newEl q.1 q.2
abbrev f₂ : W.El ⊕ (W.El × (Para W).El) → (Para W).El := Sum.elim startEl fun q => glueEl q.1 q.2

/-- `[start, new]` is the graph of `f₁` -/
theorem startNew : ([start, new] : Obj.F W (Para W) ⟶ Para W) = Core.Rel.graph f₁ := by
  funext s m
  apply propext
  rcases s with a | ⟨a, p⟩ <;>
    simp [start, new, junc, Core.Rel.junc, inl, inr, Core.Rel.inl, Core.Rel.inr, Row.α, prod, Core.Rel.rprodMap,
      Core.Rel.graph, Relation.Comp, Lang.alphaNonEmptyEl, startEl, newEl, flip, eq_comm]
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨_, List.cons_ne_nil _ _, _, p.2, ⟨rfl, rfl⟩, rfl⟩

/-- `[start, glue]` is the graph of `f₂` -/
theorem startGlue : ([start, glue] : Obj.F W (Para W) ⟶ Para W) = Core.Rel.graph f₂ := by
  funext s m
  apply propext
  rcases s with a | ⟨a, p⟩
  · simp [start, junc, Core.Rel.junc, inl, inr, Core.Rel.inl, Core.Rel.inr, Row.α, Core.Rel.graph, Relation.Comp,
      Lang.alphaNonEmptyEl, startEl, flip, eq_comm]
  · obtain ⟨x, rfl⟩ := Lang.alphaNonEmptyEl_onto p
    rcases x with l | ⟨l, q⟩ <;>
      simp [glue, junc, Core.Rel.junc, inl, inr, Core.Rel.inl, Core.Rel.inr, Row.α, pair, Core.Rel.rpair, π₁, π₂,
        Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, Relation.Comp, Lang.alphaNonEmptyEl, glueEl, headEl, flip, eq_comm]
    · constructor
      · rintro ⟨_, _, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨_, l.2, rfl, rfl⟩
    · constructor
      · rintro (⟨_, _, ⟨rfl, hq⟩, rfl⟩ | ⟨_, ⟨⟨_, rfl⟩, _⟩, _, _, rfl⟩)
        · exact absurd hq q.2
        · rfl
      · rintro rfl; exact Or.inr ⟨_, ⟨⟨l.2, rfl⟩, q.2⟩, l.2, q.2, rfl⟩

/-- the specification step is Theorem 8.2's `f₁p₁ ∪ f₂p₂`, `p₁ = 𝟙`, `p₂ = ok` -/
@[rel law] theorem specGraph (ok : Para W ⟶ Para W) (hok : ok ≤ 𝟙) :
    spec ok = Core.Rel.graph f₁ ≫ 𝟙 ⊔ Core.Rel.graph f₂ ≫ ok := by
  rw [← startNew, ← startGlue]
  funext s m
  apply propext
  rcases s with a | ⟨a, p⟩ <;>
    simp [spec, junc, Core.Rel.junc, inl, inr, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, flip]
  intro x hx h1 h2
  cases hok _ _ h2
  exact h1

/-- para-defn: `ok w`, the first line fits -/
def okZ : _root_.Rel (Para W).El (Para W).El := Core.Rel.corefl fun p => widthZ len (headEl p) ≤ w
/-- para-defn: `R ≜ waste ≤ waste°` -/
def RZ : _root_.Rel (Para W).El (Para W).El := fun p q => wasteZ len w p ≤ wasteZ len w q
/-- para-defn: `Q ≜ R ∩ head head°`: no more wasteful, with the same first line -/
def QZ : _root_.Rel (Para W).El (Para W).El := fun p q => wasteZ len w p ≤ wasteZ len w q ∧ headEl p = headEl q

theorem sqr_nonneg (n : Int) : 0 ≤ sqr n := mul_self_nonneg n

theorem wasteL_nonneg : ∀ l : List (Line W).El, 0 ≤ wasteL len w l
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: y :: t => Int.add_nonneg (sqr_nonneg _) (wasteL_nonneg (y :: t))

theorem width_cons (a : W.El) (l : (Line W).El) :
    widthZ len ⟨a :: l.1, List.cons_ne_nil _ _⟩ = len a + widthZ len l + 1 := by
  obtain ⟨l, hl⟩ := l
  simp only [widthZ, List.map_cons, List.sum_cons, List.length_cons]
  push_cast
  ring

theorem waste_new (a : W.El) (p : (Para W).El) : wasteZ len w (newEl a p) = sqr (w - len a) + wasteZ len w p := by
  obtain ⟨_ | ⟨x, t⟩, hp⟩ := p
  · exact absurd rfl hp
  · simp [wasteZ, newEl, wasteL, widthZ]

/-- para-mono, the `new` row: `F(Q) [start, new] ⊑ [start, new] Q` -/
@[rel law] theorem monoNew : [inl, (𝟙 × QZ len w) ≫ inr] ≫ [start, new] ≤ ([start, new] : Obj.F W (Para W) ⟶ Para W) ≫ QZ len w := by
  rw [startNew, show ([inl, (𝟙 × QZ len w) ≫ inr] : Obj.F W (Para W) ⟶ Obj.F W (Para W)) = (Lang.plusF W).relator.map (QZ len w) from
    junc_inl_eq_liftRel _]
  rintro s m ⟨t, hst, hy⟩
  subst hy
  rcases s with a | ⟨a, p⟩ <;> rcases t with b | ⟨b, p'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : a = b := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, rfl, le_rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    refine ⟨newEl a p, rfl, ?_, rfl⟩
    show wasteZ len w (newEl a p) ≤ wasteZ len w (newEl a p')
    exact (waste_new len w a p).trans_le ((Int.add_le_add_left hq.1 _).trans_eq (waste_new len w a p').symm)

/-- para-mono, the `glue` row (B&dM p.209): `glue (ok w)` is monotonic on `Q`, not on `R`: a paragraph no more
    wasteful with the same first line stays so after the word is glued in front, as long as the glued line fits
    (`hlen`: a one-line paragraph cannot be glued into one whose first line overflows) -/
@[rel law] theorem monoGlue (hlen : ∀ a, 0 ≤ len a) :
    [inl, (𝟙 × QZ len w) ≫ inr] ≫ [start, glue] ≫ okZ len w ≤ ([start, glue] ≫ okZ len w : Obj.F W (Para W) ⟶ Para W) ≫ QZ len w := by
  rw [startGlue, show ([inl, (𝟙 × QZ len w) ≫ inr] : Obj.F W (Para W) ⟶ Obj.F W (Para W)) = (Lang.plusF W).relator.map (QZ len w) from
    junc_inl_eq_liftRel _]
  rintro s m ⟨t, hst, y, hy, hok⟩
  obtain ⟨rfl, hw⟩ := hok
  subst hy
  rcases s with a | ⟨a, p⟩ <;> rcases t with b | ⟨b, p'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : a = b := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, ⟨_, rfl, rfl, hw⟩, le_rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    obtain ⟨hr, hh⟩ := hq
    obtain ⟨_ | ⟨x, t⟩, hp⟩ := p
    · exact absurd rfl hp
    obtain ⟨_ | ⟨x', t'⟩, hp'⟩ := p'
    · exact absurd rfl hp'
    obtain rfl : x = x' := hh
    have hw' : widthZ len (headEl (glueEl a ⟨x :: t, hp⟩)) ≤ w := hw
    refine ⟨glueEl a ⟨x :: t, hp⟩, ⟨_, rfl, rfl, hw'⟩, ?_, rfl⟩
    show wasteL len w (⟨a :: x.1, _⟩ :: t) ≤ wasteL len w (⟨a :: x.1, _⟩ :: t')
    have hr : wasteL len w (x :: t) ≤ wasteL len w (x :: t') := hr
    have hw'' : len a + widthZ len x + 1 ≤ w := (width_cons len a x).symm.trans_le hw'
    rcases t with _ | ⟨y, r⟩ <;> rcases t' with _ | ⟨y', r'⟩
    · exact le_rfl
    · exact Int.add_nonneg (sqr_nonneg _) (wasteL_nonneg len w _)
    · exfalso
      simp only [wasteL] at hr
      have h1 := wasteL_nonneg len w (y :: r)
      have h2 := hlen a
      unfold sqr at hr
      nlinarith
    · simp only [wasteL] at hr ⊢
      linarith

/-- The data of Theorem 8.2 at the paragraph (companion para-laws, B&dM p.210): `f₁p₁ = [start, new]`,
    `f₂p₂ = [start, glue] ok`, sorted by `⊤`, thinned by `Q`, minimised by `R`, from the book's premises in rel words:
    `ok` a test, `Q` a preorder below the preorder `R`, and para-mono (`hn`, `hg`; `monoNew`, `monoGlue` at the
    paragraph's `Q`). -/
def paraThin (ok Q R : Para W ⟶ Para W) (hok : ok ≤ 𝟙) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQR : Q ≤ R)
    (hR : R ≫ R ≤ R) (hn : [inl, (𝟙 × Q) ≫ inr] ≫ [start, new] ≤ ([start, new] : Obj.F W (Para W) ⟶ Para W) ≫ Q)
    (hg : [inl, (𝟙 × Q) ≫ inr] ≫ [start, glue] ≫ ok ≤ ([start, glue] ≫ ok : Obj.F W (Para W) ⟶ Para W) ≫ Q) :
    Core.BinThin (Lang.plusF W).relator (Para W).El where
  f₁ := f₁
  f₂ := f₂
  p₁ := 𝟙
  p₂ := ok
  le := ⊤
  Q := Q
  R := R
  hp₁ := le_rfl
  hp₂ := hok
  Q_refl := hQ1
  Q_trans := hQ
  Q_le_R := hQR
  R_trans := hR
  mono₁ := by
    rw [Relation.comp_eq]
    rw [startNew, show ([inl, (𝟙 × Q) ≫ inr] : Obj.F W (Para W) ⟶ Obj.F W (Para W)) = (Lang.plusF W).relator.map (Q) from
    junc_inl_eq_liftRel _] at hn
    exact hn
  mono₂ := by
    rw [startGlue, show ([inl, (𝟙 × Q) ≫ inr] : Obj.F W (Para W) ⟶ Obj.F W (Para W)) = (Lang.plusF W).relator.map (Q) from
    junc_inl_eq_liftRel _] at hg
    exact hg
  le_refl := le_top
  le_trans := le_top
  le_conn := le_sup_left
  ord₁ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩
  ord₂ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩

/-- every partition of the words, listed: the bound that makes `Λ⦇spec ok⦈` entire -/
def parts : List W.El → List (Para W).El
  | [] => []
  | [a] => [startEl a]
  | a :: b :: t => (parts (b :: t)).flatMap fun p => [newEl a p, glueEl a p]

/-- A list of words has finitely many partitions: `Λ⦇spec ok⦈` is entire, `thinningFold`'s premise in the set model. -/
@[rel law] theorem paraDom (ok : Para W ⟶ Para W) (hok : ok ≤ 𝟙) : dom (Λ (⦇spec ok⦈ : W.L⁺ ⟶ Para W)) = 𝟙 := by
  have sub : (⦇spec ok⦈ : W.L⁺ ⟶ Para W) ≤ fun x p => p ∈ parts x.1 := by
    rw [foldInitial, specGraph ok hok]
    refine Core.Rel.mu_le ?_
    rintro x m ⟨s, hs, t, ht, hm⟩
    obtain rfl : x = Lang.alphaNonEmptyEl s := hs
    have hm : m = f₁ t ∨ m = f₂ t := by
      rcases hm with ⟨y, rfl, rfl⟩ | ⟨y, rfl, hy⟩
      exacts [Or.inl rfl, Or.inr (hok _ _ hy).symm]
    rcases s with a | ⟨a, ⟨l, hl⟩⟩ <;> rcases t with b | ⟨b, p⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at ht
    · obtain rfl : a = b := Sum.liftRel_inl_inl.1 ht
      rcases hm with rfl | rfl <;> exact List.mem_singleton_self _
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · obtain ⟨ha, hp⟩ := Sum.liftRel_inr_inr.1 ht
      obtain rfl : a = b := ha
      obtain ⟨c, l, rfl⟩ : ∃ c l', l = c :: l' := List.exists_cons_of_ne_nil hl
      have hp : p ∈ parts (c :: l) := hp
      show m ∈ parts (a :: c :: l)
      simp only [parts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      rcases hm with rfl | rfl
      · exact ⟨p, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr rfl⟩
  exact lamBoundEntire fun x => ⟨parts x.1, fun p h => sub x p h⟩

/-- `E = 𝟙` is `α°`-closed, Theorem 8.2's premise on the inputs it reads -/
@[rel law] theorem paraE : (𝟙 ≫ (Core.Rel.graph (Lang.listPlus W).alpha)° : _root_.Rel W.L⁺.El ((Lang.plusF W).relator.F W.L⁺.El)) ≤
    𝟙 ≫ (Core.Rel.graph (Lang.listPlus W).alpha)° ≫ (Lang.plusF W).relator.map 𝟙 :=
  le_of_eq (by rw [Core.Relator.map_id, Relation.comp_eq])

/-- companion para-body-split (p.100): the program's step `cpL ⟨list [start, new], list [start, glue] filter ok⟩
    merge(⊤) thinL(Q)` refines Theorem 8.2's body at `paraThin` (`filterSpec`, `mergeSpec`, `thinLSpec`). -/
@[rel law] theorem paraBody (ok Q : Para W ⟶ Para W) (hok : ok ≤ 𝟙) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (X : W.L⁺ ⟶ (Para W).L) :
    𝟙 ≫ (Core.Rel.graph (Lang.listPlus W).alpha)° ≫ (Lang.plusF W).relator.map X ≫ step ok Q ≤
      (Core.Rel.graph (Lang.listPlus W).alpha)° ≫ (Lang.plusF W).relator.map X ≫ (Lang.listPlusCp W).cpL ≫
        Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph f₁) ≫ Core.Sorting.spec.filter 𝟙)
          (Core.listRelator.map (Core.Rel.graph f₂) ≫ Core.Sorting.spec.filter ok) ≫
        Core.Sorting.spec.merge ⊤ ≫ Core.Sorting.spec.thinL Q := by
  rw [Relation.eq_comp, step, cpFRow, startNew, startGlue]
  refine Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono
    (Core.Rel.rpair_mono (fun x y h => ⟨y, h, List.Sublist.refl _, fun _ => ⟨fun h => ⟨h, rfl⟩, And.left⟩⟩)
      (Core.Rel.comp_mono le_rfl (filterSpec hok)))
    (Core.Rel.comp_mono (mergeSpec le_top le_sup_left) (thinLSpec hQ1 hQ)))))

/-- para-laws at the integer readings (companion p.100; B&dM p.210): with word lengths `len` (none negative) and line
    width `w`, Theorem 8.2 (`thinningFold` at `paraThin`, as `Aop.paraLaws`) at `okZ`, `QZ`, `RZ` with every premise
    proved: `okZ` a test, `QZ` a preorder below the preorder `RZ`, para-mono `monoNew`, `monoGlue`. -/
@[rel law] theorem paraThinningZ (hlen : ∀ a, 0 ≤ len a) :
    (⦇step (okZ len w) (QZ len w)⦈ ≫ setify ≫ est (RZ len w) : W.L⁺ ⟶ Para W) ≤
      Λ ⦇spec (okZ len w)⦈ ≫ est (RZ len w) := by
  have hok : okZ len w ≤ 𝟙 := fun _ _ h => h.1
  have hQ1 : 𝟙 ≤ QZ len w := by rintro p _ rfl; exact ⟨le_rfl, rfl⟩
  have hQ : QZ len w ≫ QZ len w ≤ QZ len w := fun _ _ ⟨_, h₁, h₂⟩ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  have hR : RZ len w ≫ RZ len w ≤ RZ len w := fun _ _ ⟨_, h₁, h₂⟩ => le_trans h₁ h₂
  rw [← Relation.eq_comp (r := (⦇step (okZ len w) (QZ len w)⦈ ≫ setify ≫ est (RZ len w) : W.L⁺ ⟶ Para W))]
  exact thinningFold (Rel.Lang.listPlus W) (Rel.Lang.listPlusCp W)
    (paraThin _ _ _ hok hQ1 hQ (fun _ _ h => h.1) hR (monoNew len w) (monoGlue len w hlen)) 𝟙 _ _ _ _
    (foldInitial _) (foldInitial _) (specGraph _ hok) paraE (paraBody _ _ hok hQ1 hQ _) (paraDom _ hok)

end Rel.Programs.Paragraph
