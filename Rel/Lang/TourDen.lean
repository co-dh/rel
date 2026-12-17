import Rel.Lang.PreludeLeanDen
import Rel.Lang.Laws.Lambek

/-! # Den bridge of the bitonic tours (AOP §8.6): Theorem 8.2 at their data

Companion §8.6 (tour-defn, tour-mono, tour-laws; B&dM pp.211-215, freyd `AOP/A8_6_Tour.lean`). A journey is a
cons-list of cities of length at least two, `μ(F)` at `F(X) = (C × C) + C × X` (`plusF (C × C) C`, start object
`C × C` apart from the element object `C`), so its initial algebra is `PF.initial` on `Obj.fix`; a tour is a pair of
journeys. The cost is a parameter whose two facts the book reads off it (p.215, freyd `cost_dropl`, `cost_dropr`)
are premises. The thinning order is freyd's `Q ≜ R ∩ next₂ next₂° ∩ head₂ head₂°`: the book's `Q` without the
`head₂` conjunct is refuted there (`tour_mono_dropl_Q_false`). -/

namespace Rel.Programs.Bitonic
open Rel Rel.Prog Rel.Prelude

variable {C : Obj}

/-- `F(X) = (C × C) + C × X`, the base functor of journeys -/
abbrev JF (C : Obj) : Lang.PF Obj true := Lang.plusF (C.prod C) C
/-- a journey: `μ(F)`, `[a, b]` being `wrap (a, b)` -/
abbrev Journey (C : Obj) : Obj := .fix (JF C)
/-- a bitonic tour: the outward journey and the return -/
abbrev Tour (C : Obj) : Obj := (Journey C).prod (Journey C)

/-- `α°` read as a function: `α` is a bijection (Lambek, `PF.alpha_injective`, `PF.alpha_surjective`) -/
noncomputable def out (x : (Journey C).El) : (C.El × C.El) ⊕ (C.El × (Journey C).El) :=
  Classical.choose ((JF C).alpha_surjective x)

theorem alpha_out (x : (Journey C).El) : (JF C).alpha (out x) = x := Classical.choose_spec ((JF C).alpha_surjective x)

theorem out_alpha (s : (JF C).El (Journey C).El) : out ((JF C).alpha s) = s :=
  (JF C).alpha_injective (alpha_out _)

/-- `wrap (a, b) = [a, b]` -/
def wrap (p : C.El × C.El) : (Journey C).El := (JF C).alpha (.inl p)
/-- `cons (a, x) = [a] ⧺ x` -/
def cons (a : C.El) (x : (Journey C).El) : (Journey C).El := (JF C).alpha (.inr (a, x))

/-- tour-defn: `head = α° [π₁, π₁]` -/
noncomputable def head (x : (Journey C).El) : C.El := Sum.elim (·.1) (·.1) (out x)
/-- tour-defn: `next = α° [π₂, π₂ head]`, the second city -/
noncomputable def next (x : (Journey C).El) : C.El := Sum.elim (·.2) (fun q => head q.2) (out x)
/-- tour-defn: `replaceHead = (𝟙 × α°) dist (F(π₂)) α`, the first city replaced by `a` -/
noncomputable def replaceHead (a : C.El) (x : (Journey C).El) : (Journey C).El :=
  Sum.elim (fun p => wrap (a, p.2)) (fun q => cons a q.2) (out x)

theorem out_wrap (p : C.El × C.El) : out (wrap p) = .inl p := out_alpha _
theorem out_cons (a : C.El) (x : (Journey C).El) : out (cons a x) = .inr (a, x) := out_alpha _

theorem head_cons (a : C.El) (x : (Journey C).El) : head (cons a x) = a := by simp [head, out_cons]
theorem next_cons (a : C.El) (x : (Journey C).El) : next (cons a x) = head x := by simp [next, out_cons]

theorem head_replaceHead (a : C.El) (x : (Journey C).El) : head (replaceHead a x) = a := by
  unfold replaceHead; rcases out x with p | q <;> simp [head, out_wrap, out_cons]

theorem next_replaceHead (a : C.El) (x : (Journey C).El) : next (replaceHead a x) = next x := by
  unfold replaceHead next; rcases out x with p | q <;> simp [out_wrap, out_cons]

theorem head_wrap (p : C.El × C.El) : head (wrap p) = p.1 := by simp [head, out_wrap]
theorem next_wrap (p : C.El × C.El) : next (wrap p) = p.2 := by simp [next, out_wrap]
theorem replaceHead_wrap (a : C.El) (p : C.El × C.El) : replaceHead a (wrap p) = wrap (a, p.2) := by
  simp [replaceHead, out_wrap]
theorem replaceHead_cons (a b : C.El) (x : (Journey C).El) : replaceHead a (cons b x) = cons a x := by
  simp [replaceHead, out_cons]

/-- a journey is `[a, b]` or `[a] ⧺ x`: `α` is onto (Lambek) -/
theorem journey_cases (x : (Journey C).El) : (∃ p, x = wrap p) ∨ ∃ a y, x = cons a y := by
  obtain ⟨s, rfl⟩ := (JF C).alpha_surjective x
  rcases s with p | ⟨a, y⟩
  exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨a, y, rfl⟩]

/-- `[a] ⧺ y` stores one row in front of `y`'s: the measure the journeys' recursion descends on -/
theorem length_cons (a : C.El) (y : (Journey C).El) : (cons a y).1.length = y.1.length + 1 := by
  simp [cons, Lang.PF.alpha, Lang.PF.split]

/-- the fold over `F(X) = (C × C) + C × X` read on elements (B&dM's structural recursion on `ConsList`, freyd's
    `outcost`, `incost` by `cases`): `w` at `[a, b]`, `c a y r` at `[a] ⧺ y` given `r` at `y` -/
noncomputable def jrec {β : Type} (w : C.El × C.El → β) (c : C.El → (Journey C).El → β → β)
    (x : (Journey C).El) : β :=
  match h : out x with
  | .inl p => w p
  | .inr (a, y) => c a y (jrec w c y)
termination_by x.1.length
decreasing_by
  have e : x = cons a y := (alpha_out x).symm.trans (congrArg _ h)
  have l := length_cons a y
  rw [← e] at l
  omega

theorem jrec_wrap {β : Type} (w : C.El × C.El → β) (c : C.El → (Journey C).El → β → β) (p : C.El × C.El) :
    jrec w c (wrap p) = w p := by
  rw [jrec.eq_1 w c (wrap p)]; split
  · next q h => rw [out_wrap] at h; cases h; rfl
  · next a y h => rw [out_wrap] at h; cases h

theorem jrec_cons {β : Type} (w : C.El × C.El → β) (c : C.El → (Journey C).El → β → β) (a : C.El)
    (y : (Journey C).El) : jrec w c (cons a y) = c a y (jrec w c y) := by
  rw [jrec.eq_1 w c (cons a y)]; split
  · next q h => rw [out_cons] at h; cases h
  · next b z h => rw [out_cons] at h; cases h; rfl

/-- tour-defn: `start (a, b) = ([a, b], [a, b])` -/
def start (p : C.El × C.El) : (Tour C).El := (wrap p, wrap p)
/-- tour-defn: `dropl (a, (x, y)) = (replaceHead (a, x), [a] ⧺ y)` -/
noncomputable def dropl (a : C.El) (t : (Tour C).El) : (Tour C).El := (replaceHead a t.1, cons a t.2)
/-- tour-defn: `dropr (a, (x, y)) = ([a] ⧺ x, replaceHead (a, y))` -/
noncomputable def dropr (a : C.El) (t : (Tour C).El) : (Tour C).El := (cons a t.1, replaceHead a t.2)

/-- the two arms of the specification step: `f₁ = [start, dropl]`, `f₂ = [start, dropr]` -/
noncomputable abbrev f₁ : (C.El × C.El) ⊕ (C.El × (Tour C).El) → (Tour C).El := Sum.elim start fun q => dropl q.1 q.2
noncomputable abbrev f₂ : (C.El × C.El) ⊕ (C.El × (Tour C).El) → (Tour C).El := Sum.elim start fun q => dropr q.1 q.2

variable (tc : C.El × C.El → Int)

/-- tour-defn: `outcost [a₀,…,aₙ] = tc (a₀,a₁) + ⋯ + tc (aₙ₋₁,aₙ)` -/
noncomputable def outcost : (Journey C).El → Int := jrec tc fun a x s => tc (a, head x) + s
/-- tour-defn: `incost [a₀,…,aₙ] = tc (a₁,a₀) + ⋯ + tc (aₙ,aₙ₋₁)` -/
noncomputable def incost : (Journey C).El → Int := jrec (fun p => tc (p.2, p.1)) fun a x s => tc (head x, a) + s
/-- tour-defn: `cost (x, y) = outcost x + incost y` -/
noncomputable def cost (t : (Tour C).El) : Int := outcost tc t.1 + incost tc t.2

theorem outcost_replaceHead (a : C.El) (x : (Journey C).El) :
    outcost tc (replaceHead a x) = outcost tc x - tc (head x, next x) + tc (a, next x) := by
  rcases journey_cases x with ⟨⟨b, d⟩, rfl⟩ | ⟨b, y, rfl⟩
  · simp only [outcost, replaceHead_wrap, jrec_wrap, head_wrap, next_wrap]; omega
  · simp only [outcost, replaceHead_cons, jrec_cons, head_cons, next_cons]; omega

theorem incost_replaceHead (a : C.El) (x : (Journey C).El) :
    incost tc (replaceHead a x) = incost tc x - tc (next x, head x) + tc (next x, a) := by
  rcases journey_cases x with ⟨⟨b, d⟩, rfl⟩ | ⟨b, y, rfl⟩
  · simp only [incost, replaceHead_wrap, jrec_wrap, head_wrap, next_wrap]; omega
  · simp only [incost, replaceHead_cons, jrec_cons, head_cons, next_cons]; omega

/-- B&dM p.215 (freyd `cost_dropl`): the cost of `dropl (a, (x, y))` -/
theorem cost_dropl (a : C.El) (t : (Tour C).El) :
    cost tc (dropl a t) = cost tc t + tc (a, next t.1) - tc (head t.1, next t.1) + tc (head t.2, a) := by
  simp only [cost, dropl, outcost_replaceHead, incost, jrec_cons]; omega

/-- B&dM p.215 (freyd `cost_dropr`): the cost of `dropr (a, (x, y))` -/
theorem cost_dropr (a : C.El) (t : (Tour C).El) :
    cost tc (dropr a t) = cost tc t + tc (a, head t.1) - tc (next t.2, head t.2) + tc (next t.2, a) := by
  simp only [cost, dropr, incost_replaceHead, outcost, jrec_cons]; omega

/-- tour-defn: `R ≜ cost ≤ cost°` -/
def R : _root_.Rel (Tour C).El (Tour C).El := fun t u => cost tc t ≤ cost tc u
/-- `Q ≜ R ∩ next₂ next₂° ∩ head₂ head₂°` (freyd's `Q`) -/
def Q : _root_.Rel (Tour C).El (Tour C).El := fun t u =>
  cost tc t ≤ cost tc u ∧ next t.1 = next u.1 ∧ next t.2 = next u.2 ∧ head t.1 = head u.1 ∧ head t.2 = head u.2

/-- `dropl` keeps `Q`: both cost deltas are the same number, and the heads and second cities are fixed by `Q` -/
theorem droplQ (a : C.El) (u u' : (Tour C).El) (hq : Q tc u u') : Q tc (dropl a u) (dropl a u') := by
  obtain ⟨hc, hn1, hn2, hh1, hh2⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cost_dropl, cost_dropl, hn1, hh1, hh2]; omega
  · show next (replaceHead a u.1) = next (replaceHead a u'.1)
    rw [next_replaceHead, next_replaceHead]; exact hn1
  · show next (cons a u.2) = next (cons a u'.2)
    rw [next_cons, next_cons]; exact hh2
  · show head (replaceHead a u.1) = head (replaceHead a u'.1)
    rw [head_replaceHead, head_replaceHead]
  · show head (cons a u.2) = head (cons a u'.2)
    rw [head_cons, head_cons]

/-- `dropr` keeps `Q` -/
theorem droprQ (a : C.El) (u u' : (Tour C).El) (hq : Q tc u u') : Q tc (dropr a u) (dropr a u') := by
  obtain ⟨hc, hn1, hn2, hh1, hh2⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cost_dropr, cost_dropr, hn2, hh1, hh2]; omega
  · show next (cons a u.1) = next (cons a u'.1)
    rw [next_cons, next_cons]; exact hh1
  · show next (replaceHead a u.2) = next (replaceHead a u'.2)
    rw [next_replaceHead, next_replaceHead]; exact hn2
  · show head (cons a u.1) = head (cons a u'.1)
    rw [head_cons, head_cons]
  · show head (replaceHead a u.2) = head (replaceHead a u'.2)
    rw [head_replaceHead, head_replaceHead]

/-- tour-mono, the `dropl` row at `Q`: `F(Q) [start, dropl] ⊑ [start, dropl] Q` -/
theorem monoL :
    (JF C).relator.map (Q tc) ≫ (Core.Rel.graph f₁ ≫ 𝟙) ≤ (Core.Rel.graph f₁ ≫ 𝟙) ≫ Q tc := by
  rintro s m ⟨t, hst, y, hy, rfl⟩
  subst hy
  rcases s with p | ⟨a, u⟩ <;> rcases t with p' | ⟨b, u'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, ⟨_, rfl, rfl⟩, le_rfl, rfl, rfl, rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    exact ⟨dropl a u, ⟨_, rfl, rfl⟩, droplQ tc a u u' hq⟩

/-- tour-mono, the `dropr` row at `Q`: `F(Q) [start, dropr] ⊑ [start, dropr] Q` -/
theorem monoR :
    (JF C).relator.map (Q tc) ≫ (Core.Rel.graph f₂ ≫ 𝟙) ≤ (Core.Rel.graph f₂ ≫ 𝟙) ≫ Q tc := by
  rintro s m ⟨t, hst, y, hy, rfl⟩
  subst hy
  rcases s with p | ⟨a, u⟩ <;> rcases t with p' | ⟨b, u'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, ⟨_, rfl, rfl⟩, le_rfl, rfl, rfl, rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    exact ⟨dropr a u, ⟨_, rfl, rfl⟩, droprQ tc a u u' hq⟩

/-- The data of Theorem 8.2 at the tours (companion tour-laws, B&dM p.215): `f₁ = [start, dropl]`,
    `f₂ = [start, dropr]`, `p₁ = p₂ = 𝟙`, sorted by `⊤` (`merge ⊤ = cat`), thinned by `Q`, minimised by `R`. -/
noncomputable def tourThin : Core.BinThin (JF C).relator (Tour C).El where
  f₁ := f₁
  f₂ := f₂
  p₁ := 𝟙
  p₂ := 𝟙
  le := ⊤
  Q := Q tc
  R := R tc
  hp₁ := le_rfl
  hp₂ := le_rfl
  Q_refl := by rintro p _ rfl; exact ⟨le_rfl, rfl, rfl, rfl, rfl⟩
  Q_trans := by
    rintro p r ⟨q, ⟨h1, a1, a2, a3, a4⟩, h2, b1, b2, b3, b4⟩
    exact ⟨h1.trans h2, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  Q_le_R := fun _ _ h => h.1
  R_trans := by rintro p r ⟨q, h1, h2⟩; exact le_trans h1 h2
  mono₁ := monoL tc
  mono₂ := monoR tc
  le_refl := le_top
  le_trans := le_top
  le_conn := le_sup_left
  ord₁ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩
  ord₂ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩

/-- the journeys' initial algebra -/
noncomputable abbrev I (C : Obj) := Lang.PF.initial (JF C)

/-- `jrec` is a fold: `⟨𝟙, jrec w c⟩ = ⦇[⟨wrap, w⟩, ⟨cons (𝟙 × π₁), c (𝟙 × ·)⟩]⦈` into `Journey × β` (the
    paramorphism as a fold of the tupled algebra), the unique solution of the fold equation (`fold_unique`) -/
theorem jrec_fold {β : Type} (w : C.El × C.El → β) (c : C.El → (Journey C).El → β → β) :
    Core.Rel.graph (fun x => (x, jrec w c x)) = (I C).fold (Core.Rel.graph (Sum.elim (fun p => (wrap p, w p))
      fun q : C.El × ((Journey C).El × β) => (cons q.1 q.2.1, c q.1 q.2.1 q.2.2))) := by
  refine (I C).fold_unique _ (funext fun s => funext fun r => propext ⟨?_, ?_⟩)
  · rintro ⟨x, hx, hr⟩
    obtain rfl : x = (JF C).alpha s := hx
    obtain rfl := hr
    rcases s with (p : C.El × C.El) | ⟨(a : C.El), (y : (Journey C).El)⟩
    · refine ⟨.inl p, ?_, ?_⟩
      · simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod,
          Core.Relator.const, Core.Relator.idR]
        exact Sum.LiftRel.inl rfl
      · show _ = (wrap p, w p)
        rw [← jrec_wrap w c p]; rfl
    · refine ⟨.inr (a, (y, jrec w c y)), ?_, ?_⟩
      · simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod,
          Core.Relator.const, Core.Relator.idR]
        exact Sum.LiftRel.inr ⟨rfl, rfl⟩
      · show _ = (cons a y, c a y (jrec w c y))
        rw [← jrec_cons w c a y]; rfl
  · rintro ⟨t, ht, hr⟩
    obtain rfl := hr
    rcases s with (p : C.El × C.El) | ⟨(a : C.El), (y : (Journey C).El)⟩ <;>
      rcases t with (p' : C.El × C.El) | ⟨(b : C.El), (u : (Journey C).El × β)⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at ht
    · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 ht
      refine ⟨wrap p, rfl, ?_⟩
      show (wrap p, w p) = (wrap p, jrec w c (wrap p))
      rw [jrec_wrap]
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · obtain ⟨ha, hu⟩ := Sum.liftRel_inr_inr.1 ht
      obtain rfl : a = b := ha
      obtain rfl : u = (y, jrec w c y) := hu
      refine ⟨cons a y, rfl, ?_⟩
      show (cons a y, c a y (jrec w c y)) = (cons a y, jrec w c (cons a y))
      rw [jrec_cons]

/-- tour-defn: the specification step `[start, dropl ∪ dropr]` -/
noncomputable def spec : _root_.Rel ((C.El × C.El) ⊕ (C.El × (Tour C).El)) (Tour C).El :=
  Core.Rel.graph f₁ ⊔ Core.Rel.graph f₂

/-- the book's thinned step `cpL ⟨list f₁, list f₂⟩ merge(⊤) thinL(Q)` at `tourThin` -/
noncomputable def step :
    _root_.Rel ((C.El × C.El) ⊕ (C.El × (Tour C).L.El)) (Tour C).L.El :=
  (Lang.listPlusCp (C.prod C) C).cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph (tourThin tc).f₁) ≫
      Core.Sorting.spec.filter (tourThin tc).p₁)
    (Core.listRelator.map (Core.Rel.graph (tourThin tc).f₂) ≫
      Core.Sorting.spec.filter (tourThin tc).p₂) ≫
    Core.Sorting.spec.merge (tourThin tc).le ≫ Core.Sorting.spec.thinL (tourThin tc).Q

/-- every tour of a journey, listed: the bound that makes `Λ⦇spec⦈` entire -/
noncomputable def tours : (Journey C).El → List (Tour C).El :=
  jrec (fun p => [start p]) fun a _ ts => ts.flatMap fun t => [dropl a t, dropr a t]

/-- A journey has finitely many tours: `Λ⦇spec⦈` is entire, `thinningFold`'s premise in the set model (as
    `paraDom` for the paragraphs). -/
theorem tourDom : dom (Λ ((I C).fold spec : Journey C ⟶ Tour C)) = 𝟙 := by
  have sub : ((I C).fold spec : Journey C ⟶ Tour C) ≤ fun x t => t ∈ tours x := by
    refine Core.Rel.mu_le ?_
    rintro x m ⟨s, hs, t, ht, hm⟩
    obtain rfl : x = (JF C).alpha s := hs
    have hm : m = f₁ t ∨ m = f₂ t := hm
    rcases s with (p : C.El × C.El) | ⟨(a : C.El), (y : (Journey C).El)⟩ <;>
      rcases t with (p' : C.El × C.El) | ⟨(b : C.El), (u : (Tour C).El)⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at ht
    · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 ht
      show m ∈ tours (wrap p)
      unfold tours; rw [jrec_wrap]
      rcases hm with rfl | rfl <;> exact List.mem_singleton_self _
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · obtain ⟨ha, hu⟩ := Sum.liftRel_inr_inr.1 ht
      obtain rfl : a = b := ha
      have hu : u ∈ tours y := hu
      show m ∈ tours (cons a y)
      unfold tours; rw [jrec_cons, List.mem_flatMap]
      rcases hm with rfl | rfl
      · exact ⟨u, hu, List.mem_cons_self ..⟩
      · exact ⟨u, hu, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
  exact lamBoundEntire fun x => ⟨tours x, fun t h => sub x t h⟩

/-- companion tour-laws (§8.6, B&dM p.215): the fold that thins the candidate tours at each city by `Q`, then
    `setify est(R)`, refines `Λ⦇[start, dropl ∪ dropr]⦈ est(R)`: Theorem 8.2 (`thinningFold`) at `PF.initial` of
    `F(X) = (C × C) + C × X` with `listPlusCp (C × C) C`. -/
theorem tourLaws :
    ((I C).fold (step tc) ≫ setify ≫ est (R tc) : Journey C ⟶ Tour C) ≤
      Λ ((I C).fold spec : Journey C ⟶ Tour C) ≫ est (R tc) :=
  calc ((I C).fold (step tc) ≫ setify ≫ est (R tc) : Journey C ⟶ Tour C)
      = 𝟙 ≫ (I C).fold (step tc) ≫ setify ≫ est (R tc) := Relation.eq_comp.symm
    _ ≤ Λ ((I C).fold spec : Journey C ⟶ Tour C) ≫ est (R tc) :=
      thinningFold (X := Journey C) (A := Tour C) (I C) (Lang.listPlusCp (C.prod C) C) (tourThin tc) 𝟙
        _ _ _ _ rfl rfl (by simp only [spec, tourThin, Relation.comp_eq]; rfl)
        (le_of_eq (by rw [Core.Relator.map_id, Relation.comp_eq])) (by rw [Relation.eq_comp]; exact le_rfl) tourDom

end Rel.Programs.Bitonic
