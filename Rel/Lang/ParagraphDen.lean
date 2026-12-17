import Rel.Lang.PreludeLeanDen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Den bridge of the paragraph problem (AOP §8.5): Theorem 8.2 at its data

Companion §8.5 (para-defn, para-mono, para-laws; PDF pp.98-101, B&dM pp.207-210). The word lengths are a parameter
`len` and the line width a parameter `w`, the facts the book reads off them premises (`hlen`: no word has negative
length, without which para-mono fails, freyd `AOP/A8_5_Paragraph.lean`). The paragraphs are non-empty arrays of
non-empty arrays (`(W.L⁺).L⁺`) built by the fold over `listPlus W` (`F(X) = W + W × X`); the specification step is
`[start, new ∪ glue (ok w)]`, sorted by `≼ ≜ ⊤` (the book's `P ≜ ⊤`) and thinned by `Q ≜ R ∩ head head°`. -/

namespace Rel.Programs.Paragraph
open Rel Rel.Prog Rel.Prelude

variable {W : Obj} (len : W.El → Int) (w : Int)

/-- a line: a non-empty array of words -/
abbrev Line (W : Obj) : Obj := W.L⁺
/-- a paragraph: a non-empty array of lines -/
abbrev Para (W : Obj) : Obj := (Line W).L⁺

/-- para-defn: `width ≜ ⦇[length, (length × 𝟙) plus succ]⦈`, the words' lengths plus one space between neighbours -/
def width (l : (Line W).El) : Int := (l.1.map len).sum + ((l.1.length : Int) - 1)

/-- the first line of a paragraph -/
def head (p : (Para W).El) : (Line W).El := p.1.head p.2

/-- the summand of `collect ≜ list(sqr) sum` -/
def sqr (n : Int) : Int := n * n

/-- `init list(white w) collect` on the lines: the last line wastes nothing -/
def wasteL : List (Line W).El → Int
  | [] => 0
  | [_] => 0
  | x :: y :: t => sqr (w - width len x) + wasteL (y :: t)

/-- para-defn: `waste w` -/
def waste (p : (Para W).El) : Int := wasteL len w p.1

/-- para-defn: `start ≜ wrap wrap`, the one-line one-word paragraph `[[a]]` -/
def start (a : W.El) : (Para W).El := ⟨[⟨[a], List.cons_ne_nil _ _⟩], List.cons_ne_nil _ _⟩
/-- para-defn: `new (a, xs) = [[a]] ⧺ xs`, the word on a new line -/
def new (a : W.El) (p : (Para W).El) : (Para W).El := ⟨⟨[a], List.cons_ne_nil _ _⟩ :: p.1, List.cons_ne_nil _ _⟩
/-- para-defn: `glue (a, xs) = [[a] ⧺ head xs] ⧺ tail xs`, the word in front of the first line -/
def glue (a : W.El) (p : (Para W).El) : (Para W).El :=
  ⟨⟨a :: (head p).1, List.cons_ne_nil _ _⟩ :: p.1.tail, List.cons_ne_nil _ _⟩

/-- the two arms of the specification step: `f₁ = [start, new]`, `f₂ = [start, glue]` -/
abbrev f₁ : W.El ⊕ (W.El × (Para W).El) → (Para W).El := Sum.elim start fun q => new q.1 q.2
abbrev f₂ : W.El ⊕ (W.El × (Para W).El) → (Para W).El := Sum.elim start fun q => glue q.1 q.2

/-- para-defn: `ok w`, the first line fits -/
def ok : _root_.Rel (Para W).El (Para W).El := Core.Rel.corefl fun p => width len (head p) ≤ w
/-- para-defn: `R ≜ waste ≤ waste°` -/
def R : _root_.Rel (Para W).El (Para W).El := fun p q => waste len w p ≤ waste len w q
/-- para-defn: `Q ≜ R ∩ head head°`: no more wasteful, with the same first line -/
def Q : _root_.Rel (Para W).El (Para W).El := fun p q => waste len w p ≤ waste len w q ∧ head p = head q

theorem sqr_nonneg (n : Int) : 0 ≤ sqr n := mul_self_nonneg n

theorem wasteL_nonneg : ∀ l : List (Line W).El, 0 ≤ wasteL len w l
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: y :: t => Int.add_nonneg (sqr_nonneg _) (wasteL_nonneg (y :: t))

theorem width_cons (a : W.El) (l : (Line W).El) :
    width len ⟨a :: l.1, List.cons_ne_nil _ _⟩ = len a + width len l + 1 := by
  obtain ⟨l, hl⟩ := l
  simp only [width, List.map_cons, List.sum_cons, List.length_cons]
  push_cast
  ring

theorem waste_new (a : W.El) (p : (Para W).El) : waste len w (new a p) = sqr (w - len a) + waste len w p := by
  obtain ⟨_ | ⟨x, t⟩, hp⟩ := p
  · exact absurd rfl hp
  · simp [waste, new, wasteL, width]

/-- para-mono, the `new` row: `F(Q) [start, new] ⊑ [start, new] Q` -/
theorem monoNew : (Lang.plusF W).relator.map (Q len w) ≫ (Core.Rel.graph f₁ ≫ 𝟙) ≤ (Core.Rel.graph f₁ ≫ 𝟙) ≫ Q len w := by
  rintro s m ⟨t, hst, y, hy, rfl⟩
  subst hy
  rcases s with a | ⟨a, p⟩ <;> rcases t with b | ⟨b, p'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : a = b := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, ⟨_, rfl, rfl⟩, le_rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    refine ⟨new a p, ⟨_, rfl, rfl⟩, ?_, rfl⟩
    show waste len w (new a p) ≤ waste len w (new a p')
    exact (waste_new len w a p).trans_le ((Int.add_le_add_left hq.1 _).trans_eq (waste_new len w a p').symm)

/-- para-mono, the `glue` row (B&dM p.209): `glue (ok w)` is monotonic on `Q`, not on `R`: a paragraph no more
    wasteful with the same first line stays so after the word is glued in front, as long as the glued line fits
    (`hlen`: a one-line paragraph cannot be glued into one whose first line overflows) -/
theorem monoGlue (hlen : ∀ a, 0 ≤ len a) :
    (Lang.plusF W).relator.map (Q len w) ≫ (Core.Rel.graph f₂ ≫ ok len w) ≤ (Core.Rel.graph f₂ ≫ ok len w) ≫ Q len w := by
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
    have hw' : width len (head (glue a ⟨x :: t, hp⟩)) ≤ w := hw
    refine ⟨glue a ⟨x :: t, hp⟩, ⟨_, rfl, rfl, hw'⟩, ?_, rfl⟩
    show wasteL len w (⟨a :: x.1, _⟩ :: t) ≤ wasteL len w (⟨a :: x.1, _⟩ :: t')
    have hr : wasteL len w (x :: t) ≤ wasteL len w (x :: t') := hr
    have hw'' : len a + width len x + 1 ≤ w := (width_cons len a x).symm.trans_le hw'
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
    `f₂p₂ = [start, glue] (ok w)`, sorted by `⊤`, thinned by `Q`, minimised by `R`. -/
def paraThin (hlen : ∀ a, 0 ≤ len a) : Core.BinThin (Lang.plusF W).relator (Para W).El where
  f₁ := f₁
  f₂ := f₂
  p₁ := 𝟙
  p₂ := ok len w
  le := ⊤
  Q := Q len w
  R := R len w
  hp₁ := le_rfl
  hp₂ := fun _ _ h => h.1
  Q_refl := by rintro p _ rfl; exact ⟨le_rfl, rfl⟩
  Q_trans := by rintro p r ⟨q, ⟨h1, e1⟩, h2, e2⟩; exact ⟨h1.trans h2, e1.trans e2⟩
  Q_le_R := fun _ _ h => h.1
  R_trans := by rintro p r ⟨q, h1, h2⟩; exact le_trans h1 h2
  mono₁ := monoNew len w
  mono₂ := monoGlue len w hlen
  le_refl := le_top
  le_trans := le_top
  le_conn := le_sup_left
  ord₁ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩
  ord₂ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩

/-- the specification step `[start, new ∪ glue (ok w)]` -/
def spec : Obj.F W (Para W) ⟶ Para W := Core.Rel.graph f₁ ⊔ Core.Rel.graph f₂ ≫ ok len w

/-- every partition of the words, listed: the bound that makes `Λ⦇spec⦈` entire -/
def parts : List W.El → List (Para W).El
  | [] => []
  | [a] => [start a]
  | a :: b :: t => (parts (b :: t)).flatMap fun p => [new a p, glue a p]

/-- A list of words has finitely many partitions: `Λ⦇spec⦈` is entire, `thinningFold`'s premise in the set model. -/
theorem paraDom : dom (Λ (⦇spec len w⦈ : W.L⁺ ⟶ Para W)) = 𝟙 := by
  have sub : (⦇spec len w⦈ : W.L⁺ ⟶ Para W) ≤ fun x p => p ∈ parts x.1 := by
    rw [foldInitial]
    refine Core.Rel.mu_le ?_
    rintro x m ⟨s, hs, t, ht, hm⟩
    obtain rfl : x = Lang.alphaNonEmptyEl s := hs
    rcases s with a | ⟨a, ⟨l, hl⟩⟩ <;> rcases t with b | ⟨b, p⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at ht
    · obtain rfl : a = b := Sum.liftRel_inl_inl.1 ht
      rcases hm with rfl | ⟨y, rfl, rfl, -⟩ <;> exact List.mem_singleton_self _
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · obtain ⟨ha, hp⟩ := Sum.liftRel_inr_inr.1 ht
      obtain rfl : a = b := ha
      obtain ⟨c, l, rfl⟩ : ∃ c l', l = c :: l' := List.exists_cons_of_ne_nil hl
      have hp : p ∈ parts (c :: l) := hp
      show m ∈ parts (a :: c :: l)
      simp only [parts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      rcases hm with rfl | ⟨y, rfl, rfl, -⟩
      · exact ⟨p, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr rfl⟩
  exact lamBoundEntire fun x => ⟨parts x.1, fun p h => sub x p h⟩

/-- the book's thinned step `cpL ⟨list f₁ filter p₁, list f₂ filter p₂⟩ merge(⊤) thinL(Q)` at `paraThin` -/
def step (hlen : ∀ a, 0 ≤ len a) : Obj.F W (Para W).L ⟶ (Para W).L :=
  (Lang.listPlusCp W).cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph (paraThin len w hlen).f₁) ≫
      Core.Sorting.spec.filter (paraThin len w hlen).p₁)
    (Core.listRelator.map (Core.Rel.graph (paraThin len w hlen).f₂) ≫ Core.Sorting.spec.filter (paraThin len w hlen).p₂) ≫
    Core.Sorting.spec.merge (paraThin len w hlen).le ≫ Core.Sorting.spec.thinL (paraThin len w hlen).Q

/-- companion para-laws (§8.5, p.100; B&dM p.210): the fold that thins the candidate paragraphs at each word by `Q`,
    then `setify est(R)`, refines the specification `Λ⦇[start, new ∪ glue (ok w)]⦈ est(R)`: Theorem 8.2 on non-empty
    arrays (`thinningFold` at `listPlus`) at `paraThin`; `paraDom` discharges the set model's premise. -/
theorem paraLaws (hlen : ∀ a, 0 ≤ len a) :
    (⦇step len w hlen⦈ ≫ setify ≫ est (R len w) : W.L⁺ ⟶ Para W) ≤ Λ ⦇spec len w⦈ ≫ est (R len w) :=
  calc (⦇step len w hlen⦈ ≫ setify ≫ est (R len w) : W.L⁺ ⟶ Para W)
      = 𝟙 ≫ ⦇step len w hlen⦈ ≫ setify ≫ est (R len w) := Relation.eq_comp.symm
    _ ≤ Λ ⦇spec len w⦈ ≫ est (R len w) :=
      thinningFold (X := W.L⁺) (A := Para W) (Lang.listPlus W) (Lang.listPlusCp W) (paraThin len w hlen) 𝟙 _ _ _ _
        (foldInitial _) (foldInitial _) (by simp only [spec, paraThin, Relation.comp_eq]; rfl)
        (le_of_eq (by rw [Core.Relator.map_id, Relation.comp_eq])) (by rw [Relation.eq_comp]; exact le_rfl) (paraDom len w)

end Rel.Programs.Paragraph
