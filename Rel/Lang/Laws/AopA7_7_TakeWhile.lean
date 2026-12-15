import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.Eunion

/-! # Laws of freyd `AOP/A7_7_TakeWhile.lean` (B&dM Ex 7.39), at the list datatype

`prefC = ⦇nil, discNil ⊔ cons⦈ʳ` (the prefixes) and the step `⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil` of `prefC ≫ L(p)`
(`discNil` is freyd's `⊸ nil`, `nil` at `A × A.L`). The laws here are what the rows of
`Rel/Programs/Aop/A7_7_TakeWhile.lean` cite: each reads list cells (`[]`, `x :: xs`) or a set's members, which no
relation law of `Rel.Prog` names, so each is proved pointwise, for ANY `p` (freyd assumes `p` coreflexive) and any `Q`. -/

namespace Rel.Prog
open Rel.Prelude

variable {A B : Obj}

/-- freyd's `⊸ nil`: `nil` at `A × A.L`, the step that ends a prefix. -/
@[rel law] def discNil : A × A.L ⟶ A.L := nil
/-- freyd's `prefix` on cons lists (the prelude's `prefix`, `cat° ≫ π₁`, by `prefixPrefC`). -/
@[rel law] def prefC : A.L ⟶ A.L := ⦇nil, discNil ⊔ cons⦈ʳ

theorem nil_iff (a : A.El) (l : List B.El) : (nil : A ⟶ B.L) a l ↔ l = [] := by
  rw [nil, Λ_elems, Rel.Lang.lamDen_iff]
  constructor
  · rintro ⟨-, h⟩
    exact List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)
  · rintro rfl
    exact ⟨List.Pairwise.nil, fun b => by simp⟩

theorem prefC_nil (v : List A.El) : (prefC : A.L ⟶ A.L) [] v ↔ v = [] := by
  rw [prefC, foldR_iff, List.foldr_nil, nil_iff]

/-- A prefix of `x :: xs` is `[]` or `x` before a prefix of `xs`. -/
theorem prefC_cons (x : A.El) (xs v : List A.El) : (prefC : A.L ⟶ A.L) (x :: xs) v ↔ ∃ c, prefC xs c ∧ (v = [] ∨ v = x :: c) := by
  rw [prefC, foldR, Rel.Lang.foldrDen_cons]
  refine exists_congr fun c => and_congr Iff.rfl ?_
  show discNil (x, c) v ∨ v = x :: c ↔ _
  rw [discNil, nil_iff]

theorem prefC_nilAll (xs : List A.El) : (prefC : A.L ⟶ A.L) xs [] := by
  induction xs with
  | nil => exact (prefC_nil []).2 rfl
  | cons x xs ih => exact (prefC_cons x xs []).2 ⟨[], ih, Or.inl rfl⟩

theorem twStep_iff (p : A ⟶ A) (x : A.El) (u w : List A.El) :
    (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil) (x, u) w ↔ (∃ a, p x a ∧ w = a :: u) ∨ w = [] := by
  show (⟨π₁ ≫ p, π₂⟩ ≫ cons) (x, u) w ∨ discNil (x, u) w ↔ _
  rw [discNil, nil_iff]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨⟨a, u'⟩, ⟨⟨_, rfl, hp⟩, rfl⟩, rfl⟩
    exact ⟨a, hp, rfl⟩
  · rintro ⟨a, hp, rfl⟩
    exact ⟨(a, u), ⟨⟨x, rfl, hp⟩, rfl⟩, rfl⟩

/-- The prelude's `prefix = cat° π₁` reads `v <+: xs`. -/
theorem prefix_iff (xs v : List A.El) : («prefix» : A.L ⟶ A.L) xs v ↔ v <+: xs := by
  simp only [«prefix», cat, Relation.Comp, flip, catRP_iff]
  constructor
  · rintro ⟨⟨a, b⟩, h, hv⟩
    rw [catRP_iff] at h
    obtain rfl : v = a := by simpa [π₁, Core.Rel.graph] using hv
    exact ⟨b, h.symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(v, t), (catRP_iff _ _ _).2 rfl, rfl⟩

/-- B&dM p.126, the `nil` half of `prefix = ⦇nil, nil ∪ cons⦈`: the one prefix of `[]` is `[]`. -/
@[rel law] theorem prefixNil : (nil : Obj.one ⟶ A.L) ≫ «prefix» = nil := by
  funext u w
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨v, hv, h⟩
    rw [nil_iff] at hv
    subst hv
    exact (nil_iff _ _).2 (List.prefix_nil.1 ((prefix_iff _ _).1 h))
  · rw [nil_iff] at h
    subst h
    exact ⟨[], (nil_iff _ _).2 rfl, (prefix_iff _ _).2 List.nil_prefix⟩

/-- B&dM p.126, the `cons` half: a prefix of `x :: xs` is `[]` or `x` before a prefix of `xs`. -/
@[rel law] theorem prefixCons : cons ≫ «prefix» = (𝟙 × «prefix») ≫ (discNil ⊔ cons : A × A.L ⟶ A.L) := by
  funext q w
  obtain ⟨x, xs⟩ := q
  refine propext ⟨?_, ?_⟩
  · rintro ⟨_, rfl, h⟩
    rcases List.prefix_cons_iff.1 ((prefix_iff _ _).1 h) with rfl | ⟨t, rfl, ht⟩
    · exact ⟨(x, []), ⟨rfl, (prefix_iff _ _).2 List.nil_prefix⟩, Or.inl ((nil_iff _ _).2 rfl)⟩
    · exact ⟨(x, t), ⟨rfl, (prefix_iff _ _).2 ht⟩, Or.inr rfl⟩
  · rintro ⟨⟨x', u⟩, ⟨hx, hu⟩, h⟩
    obtain rfl : x' = x := hx.symm
    refine ⟨x' :: xs, rfl, (prefix_iff _ _).2 ?_⟩
    rcases h with h | h
    · rw [show w = [] from (nil_iff _ _).1 h]
      exact List.nil_prefix
    · obtain rfl := h
      exact List.prefix_cons_iff.2 (Or.inr ⟨u, rfl, (prefix_iff _ _).1 hu⟩)

/-- B&dM p.126 `prefix = ⦇nil, nil ∪ cons⦈`: `prefix` meets both equations of the fold, so by `foldrUP` it is the
fold. A law of its own because a calc step cites a law applied to Rel terms, never `(foldrUP …).2 ⟨…⟩`. -/
@[rel law] theorem prefixPrefC : «prefix» = (prefC : A.L ⟶ A.L) :=
  (foldrUP nil _ _).2 ⟨prefixNil, prefixCons⟩

/-- `prefC ≫ L(p)` at `[]` (freyd's `takewhile_alg_comm`, its `nil` half): the one prefix of `[]` is `[]`. -/
@[rel law] theorem takewhileNil (p : A ⟶ A) : (nil : Obj.one ⟶ A.L) ≫ prefC ≫ L p = nil := by
  funext u w
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨v, hv, c, hc, hw⟩
    rw [nil_iff] at hv
    subst hv
    obtain rfl := (prefC_nil c).1 hc
    exact (nil_iff _ _).2 (List.forall₂_nil_left_iff.1 hw)
  · rw [nil_iff] at h
    subst h
    exact ⟨[], (nil_iff _ _).2 rfl, [], (prefC_nil _).2 rfl, List.Forall₂.nil⟩

/-- `prefC ≫ L(p)` at `x :: xs` (freyd's `takewhile_alg_comm`, its `cons` half): a prefix of `x :: xs` mapped by
`L(p)` is `[]` or `a` (with `p x a`) before a mapped prefix of `xs`. -/
@[rel law] theorem takewhileCons (p : A ⟶ A) :
    cons ≫ prefC ≫ L p = (𝟙 × (prefC ≫ L p)) ≫ (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil) := by
  funext q w
  obtain ⟨x, xs⟩ := q
  refine propext ⟨?_, ?_⟩
  · rintro ⟨_, rfl, v, hv, hm⟩
    obtain ⟨y, hy, hS⟩ := (prefC_cons x xs v).1 hv
    rcases hS with rfl | rfl
    · exact ⟨(x, []), ⟨rfl, [], prefC_nilAll xs, List.Forall₂.nil⟩,
        (twStep_iff p x [] w).2 (Or.inr (List.forall₂_nil_left_iff.1 hm))⟩
    · obtain ⟨a, ws, hP, hws, rfl⟩ := List.forall₂_cons_left_iff.1 hm
      exact ⟨(x, ws), ⟨rfl, y, hy, hws⟩, (twStep_iff p x ws _).2 (Or.inl ⟨a, hP, rfl⟩)⟩
  · rintro ⟨⟨x', u⟩, ⟨hx, v, hv, hm⟩, hS⟩
    obtain rfl : x' = x := hx.symm
    rcases (twStep_iff p x' u w).1 hS with ⟨a, hP, rfl⟩ | rfl
    · exact ⟨x' :: xs, rfl, x' :: v, (prefC_cons x' xs _).2 ⟨v, hv, Or.inr rfl⟩, List.Forall₂.cons hP hm⟩
    · exact ⟨x' :: xs, rfl, [], (prefC_cons x' xs _).2 ⟨v, hv, Or.inl rfl⟩, List.Forall₂.nil⟩

/-- freyd's `takewhile_alg` (07:528): `prefC L(p)` is the fold of `[nil, ⟨π₁ p, π₂⟩ cons ∪ ⊸ nil]`, by `foldrUP`
at its two halves. -/
@[rel law] theorem takewhileAlg (p : A ⟶ A) : prefC ≫ L p = ⦇nil, ⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil⦈ʳ :=
  (foldrUP nil _ _).2 ⟨takewhileNil p, takewhileCons p⟩

/-- `(𝟙 × Q) ⊸ nil ≤ ⊸ nil` (freyd's `takewhile_mono_disc`), for any `Q`: `⊸` discards the pair. -/
@[rel law] theorem takewhileMonoDisc (Q : A.L ⟶ A.L) : ⟨π₁, π₂ ≫ Q⟩ ≫ discNil ≤ (discNil : A × A.L ⟶ A.L) :=
  fun _ _ ⟨_, _, h⟩ => (nil_iff _ _).2 ((nil_iff _ _).1 h)

/-- `⟨π₁ p, π₂ Q⟩ cons ≤ ⟨π₁ p, π₂⟩ cons Q` (freyd's `takewhile_mono_slide`), for any `p` and any `Q` that `cons`
commutes past. -/
@[rel law] theorem takewhileMonoSlide (p : A ⟶ A) (Q : A.L ⟶ A.L) (hQ : ⟨π₁, π₂ ≫ Q⟩ ≫ cons ≤ cons ≫ Q) :
    ⟨π₁ ≫ p, π₂ ≫ Q⟩ ≫ cons ≤ (⟨π₁ ≫ p, π₂⟩ ≫ cons) ≫ Q := by
  rintro ⟨x, u⟩ w ⟨⟨a, u'⟩, ⟨⟨b, hb, hp⟩, c, hc, hq⟩, rfl⟩
  subst b c
  obtain ⟨_, rfl, hv⟩ := hQ (a, u) (a :: u') ⟨(a, u'), ⟨rfl, _, rfl, hq⟩, rfl⟩
  exact ⟨_, ⟨(a, u), ⟨⟨x, rfl, hp⟩, rfl⟩, rfl⟩, hv⟩

/-- `nil ≤ nil Q` at any source, from `Q` keeping `[]` (`nil° nil ≤ Q` at the terminal object). -/
@[rel law] theorem nilKeep (Q : B.L ⟶ B.L) (h : (nil : Obj.one ⟶ B.L)° ≫ nil ≤ Q) : (nil : A ⟶ B.L) ≤ nil ≫ Q := by
  intro a w hw
  obtain rfl := (nil_iff a w).1 hw
  exact ⟨[], (nil_iff _ _).2 rfl, h [] [] ⟨(), (nil_iff _ _).2 rfl, (nil_iff _ _).2 rfl⟩⟩

/-- `Λ(prefC L(p)) est(Q)` is simple (freyd's `takewhile_simple`) for any `Q` such that two mapped prefixes that
`Q ∪ 𝟙` orders both ways are equal: the extreme of a set is unique. -/
@[rel law] theorem takewhileSimple (p : A ⟶ A) (Q : A.L ⟶ A.L)
    (h : (prefC ≫ L p)° ≫ (prefC ≫ L p) ⊓ ((Q ⊔ 𝟙) ⊓ (Q ⊔ 𝟙)°) ≤ 𝟙) :
    (Λ (prefC ≫ L p) ≫ est Q)° ≫ (Λ (prefC ≫ L p) ≫ est Q) ≤ 𝟙 := by
  have hl : Λ (prefC ≫ L p) ≫ est Q = Rel.Lang.lamDen (prefC ≫ L p) ≫ (∋ ⊓ ((Q ⊔ 𝟙) / ∋)°) := by
    rw [estSet, Row.est_cor, ← Relation.comp_assoc, Λ_elems]
  rw [hl]
  rintro ws zs ⟨u, ⟨ys, hy, he⟩, ys', hy', he'⟩
  obtain rfl := Rel.Lang.lamDen_unique _ hy hy'
  obtain ⟨-, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hy
  exact h ws zs ⟨⟨u, (hm ws).1 he.1, (hm zs).1 he'.1⟩, he.2 zs he'.1, he'.2 ws he.1⟩

/-- The prelude's `suffix = cat° π₂` reads `v <:+ xs`. -/
@[rel law] theorem suffix_iff (xs v : List A.El) : (suffix : A.L ⟶ A.L) xs v ↔ v <:+ xs := by
  simp only [suffix, cat, Relation.Comp, flip]
  constructor
  · rintro ⟨⟨a, b⟩, h, hv⟩
    rw [catRP_iff] at h
    obtain rfl : v = b := by simpa [π₂, Core.Rel.graph] using hv
    exact ⟨a, h.symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t, v), (catRP_iff _ _ _).2 rfl, rfl⟩

/-- `Λ(suffix)` has a set at every list: the suffixes of `xs` are its `drop`s. -/
@[rel law] theorem lamSuffixEntire : dom (Λ (suffix : A.L ⟶ A.L)) = 𝟙 :=
  lamBoundEntire fun xs => ⟨(List.range (xs.length + 1)).map xs.drop, fun v h => by
    obtain ⟨t, rfl⟩ := (suffix_iff _ _).1 h
    exact List.mem_map.2 ⟨t.length, List.mem_range.2 (by simp; omega), List.drop_left⟩⟩

/-- The sum of `[]` is `0`. -/
@[rel law] theorem sumNil : (sum : Obj.long.L ⟶ Obj.long) [] 0 :=
  (Lang.foldDen_iff _ _ _ _).2
    ⟨[0], rfl, ⟨0, by simp only [ran]; exact ⟨rfl, (), rfl, rfl⟩⟩, fun t ht => absurd ht (Nat.not_lt_zero _), rfl⟩

/-- `≥` on `Int64`, made reflexive, is transitive: `est(≥)`'s premise. -/
@[rel law] theorem geqTrans : ((· ≥ ·) ⊔ 𝟙 : Obj.long ⟶ Obj.long) ≫ ((· ≥ ·) ⊔ 𝟙) ≤ (· ≥ ·) ⊔ 𝟙 := by
  rintro a c ⟨b, h1 | rfl, h2 | rfl⟩
  exacts [Or.inl (le_trans h2 h1), Or.inl h1, Or.inl h2, Or.inr rfl]

/-- Every list has a greatest prefix sum: the sums form a set (`Int64` is finite) holding `0`, the sum of `[]`. -/
@[rel law] theorem prefixSumMax : dom ((«prefix» ≫ sum) ⊓ («prefix» ≫ sum)° \ ((· ≥ ·) ⊔ 𝟙 : Obj.long ⟶ Obj.long)°) = 𝟙 :=
  maxEntire _ _ (lamLongEntire _) (Core.Rel.ext fun xs xs' => ⟨fun h => h.1, fun e => ⟨e, by
    subst e; exact ⟨0, ⟨[], (prefix_iff _ _).2 List.nil_prefix, sumNil⟩, [], (prefix_iff _ _).2 List.nil_prefix, sumNil⟩⟩⟩)
    le_sup_right geqTrans fun a b _ => (le_total a b).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)

end Rel.Prog
