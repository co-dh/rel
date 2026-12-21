module public import Rel.Programs.Prelude.Lean
 @[expose] public section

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

/-- `prefix` is reflexive, `xs = xs ⧺ []`: `𝟙 ⊑ prefix` -/
@[rel law] theorem idLePrefix : (𝟙 : A.L ⟶ A.L) ≤ «prefix» := by
  rintro xs _ rfl
  exact (prefix_iff xs xs).2 (List.prefix_refl xs)

/-- the empty list has no head: `nil at(0) = ⊥` -/
@[rel law] theorem nilAt {X : Obj} : (nil : X ⟶ A.L) ≫ «at» 0 = ⊥ := by
  funext x a; apply propext; constructor
  · rintro ⟨l, hl, h⟩; rw [(nil_iff x l).1 hl] at h; simp [«at»] at h
  · intro h; exact (h : False).elim

/-- a prefix of the tail gives a prefix of the list: `(𝟙 × prefix°) cons ⊑ cons prefix°` -/
@[rel law] theorem consPrefixRecip : (𝟙 × «prefix»°) ≫ (cons : A × A.L ⟶ A.L) ≤ cons ≫ «prefix»° := by
  rintro ⟨x, xs⟩ _ ⟨⟨y, ys⟩, ⟨rfl, h⟩, rfl⟩
  exact ⟨x :: xs, rfl, (prefix_iff _ _).2 (List.cons_prefix_cons.2 ⟨rfl, (prefix_iff _ _).1 h⟩)⟩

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
    ⟨π₁ ≫ p, π₂ ≫ Q⟩ ≫ cons ≤ (⟨π₁ ≫ p, π₂⟩ ≫ cons) ≫ Q :=
  calc ⟨π₁ ≫ p, π₂ ≫ Q⟩ ≫ cons
    -- ⟨π₁ p, π₂ Q⟩ = p × Q
    _ = (p × Q) ≫ cons := by rel_step [] (Core.Rel.rpair_comp_eq_rprodMap p Q)
    -- the product relator keeps composition: p × Q = (p × 𝟙)(𝟙 × Q)
    _ = (p × 𝟙) ≫ (𝟙 × Q) ≫ cons := by rel_step [] (Core.BiRelator.prod.map_comp p (𝟙 : A ⟶ A) (𝟙 : A.L ⟶ A.L) Q)
    -- 𝟙 × Q = ⟨π₁, π₂ Q⟩
    _ = (p × 𝟙) ≫ ⟨π₁, π₂ ≫ Q⟩ ≫ cons := by rel_step [] (Core.Rel.rpair_fst_eq_rprodMap Q)
    -- the premise
    _ ≤ (p × 𝟙) ≫ cons ≫ Q := by rel_step [] hQ
    -- p × 𝟙 = ⟨π₁ p, π₂⟩
    _ = (⟨π₁ ≫ p, π₂⟩ ≫ cons) ≫ Q := by rel_step [] (Core.Rel.rpair_snd_eq_rprodMap p)

/-- `nil = ⊤ nil₁`: the empty list at any source factors through the unit, by `Λ` fusion at the map `⊤ : A ⟶ 1`. -/
@[rel law] theorem nilTop : (nil : A ⟶ B.L) = (⊤ : A ⟶ Obj.one) ≫ (nil : Obj.one ⟶ B.L) :=
  calc (nil : A ⟶ B.L)
    -- ⊤ ⊥ = ⊥
    _ = Λ ((⊤ : A ⟶ Obj.one) ≫ ⊥) ≫ elems := by
        rel_step [nil] (Core.DistributiveAllegory.comp_bot (C := Core.RelObj) (X := .of A.El) (Y := .of Obj.one.El)
          (Z := .of B.El) ⊤)
    -- Λ fusion: ⊤ into the unit is a map
    _ = ((⊤ : A ⟶ Obj.one) ≫ Λ ⊥) ≫ elems := by
        rel_step [] (lamFusion (⊥ : Obj.one ⟶ B) (Core.Rel.unitObj.top_entire (.of A.El))
          (le_top.trans (Core.Allegory.UnitObj.top_le_id Core.Rel.unitObj)))
    _ = (⊤ : A ⟶ Obj.one) ≫ (nil : Obj.one ⟶ B.L) := by rel_step [nil] Relation.comp_assoc

/-- `nil ≤ nil Q` at any source, from `Q` keeping `[]` (`nil° nil ≤ Q` at the terminal object). -/
@[rel law] theorem nilKeep (Q : B.L ⟶ B.L) (h : (nil : Obj.one ⟶ B.L)° ≫ nil ≤ Q) : (nil : A ⟶ B.L) ≤ nil ≫ Q :=
  calc (nil : A ⟶ B.L)
    _ = (⊤ : A ⟶ Obj.one) ≫ (nil : Obj.one ⟶ B.L) := nilTop
    -- nil₁ is entire: a graph
    _ = (⊤ : A ⟶ Obj.one) ≫ 𝟙 ≫ (nil : Obj.one ⟶ B.L) := by rel_step [] Relation.eq_comp
    _ ≤ (⊤ : A ⟶ Obj.one) ≫ ((nil : Obj.one ⟶ B.L) ≫ (nil : Obj.one ⟶ B.L)°) ≫ nil :=
        Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (by rw [nil, nilGraph]; exact (Core.Rel.graph_map _).1) le_rfl)
    _ ≤ (⊤ : A ⟶ Obj.one) ≫ nil ≫ Q := by rel_step [] h
    _ = (nil : A ⟶ B.L) ≫ Q := by rel_step [] (nilTop (A := A) (B := B))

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
  ⟨[], by
    unfold catMaybes filter snoc cat nil; rw [Prog.snocRow, Prog.nilGraph]; simp only [rel_den, rel_hom]
    rw [Lang.foldDen_empty]; simp [Core.Rel.graph, flip], (Lang.foldDen_iff _ _ _ _).2
    ⟨[0], rfl, ⟨0, by simp only [ran]; exact ⟨rfl, (), rfl, rfl⟩⟩, fun t ht => absurd ht (Nat.not_lt_zero _), rfl⟩⟩

/-- `≥` on `Int64`, made reflexive, is transitive: `est(≥)`'s premise. -/
@[rel law] theorem geqTrans : ((· ≥ ·) ⊔ 𝟙 : Obj.long ⟶ Obj.long) ≫ ((· ≥ ·) ⊔ 𝟙) ≤ (· ≥ ·) ⊔ 𝟙 := by
  rintro a c ⟨b, h1 | rfl, h2 | rfl⟩
  exacts [Or.inl (le_trans h2 h1), Or.inl h1, Or.inl h2, Or.inr rfl]

/-- Every list has a greatest prefix sum: the sums form a set (`Int64` is finite) holding `0`, the sum of `[]`. -/
@[rel law] theorem prefixSumMax : dom ((«prefix» ≫ sum) ⊓ («prefix» ≫ sum)° \ ((· ≥ ·) ⊔ 𝟙 : Obj.long ⟶ Obj.long)°) = 𝟙 :=
  maxEntire _ _ (lamLongEntire _) (Core.Rel.ext fun xs xs' => ⟨fun h => h.1, fun e => ⟨e, by
    subst e; exact ⟨0, ⟨[], (prefix_iff _ _).2 List.nil_prefix, sumNil⟩, [], (prefix_iff _ _).2 List.nil_prefix, sumNil⟩⟩⟩)
    le_sup_right geqTrans fun a b _ => (le_total a b).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)

/-- The scan's fold `⦇e⟨𝟙, τ⟩, ⟨w, Λ(w ⊔ π₂π₂ elems ∋)⟩⦈ʳ` relates `xs` to `(g, s)` iff `⦇e, f⦈ʳ` relates `xs` to `g`
    and `s` is the set of `⦇e, f⦈ʳ`'s values on the suffixes of `xs`, `⦇e, f⦈ʳ` simple. -/
private theorem scanFold_iff (e : Obj.one ⟶ B) (f : A × B ⟶ B) (hs : (foldR e f)° ≫ foldR e f ≤ 𝟙) :
    ∀ (xs : List A.El) (p : B.El × B.set.El),
      foldR (e ≫ pair 𝟙 τ) (pair (prod 𝟙 π₁ ≫ f) (Λ (prod 𝟙 π₁ ≫ f ⊔ π₂ ≫ π₂ ≫ elems ≫ «∋»))) xs p ↔
        foldR e f xs p.1 ∧ Rel.Lang.lamDen (suffix ≫ foldR e f) xs (Obj.elems p.2)
  | [], (u, s) => by
    have h0 : ∀ c, foldR e f [] c ↔ ∃ m, e m c := fun c => by
      unfold foldR; rw [Rel.Lang.foldrDen_empty]
      simp only [ran, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
      constructor
      · rintro ⟨a, -, m, -, hm⟩; exact Exists.intro m hm
      · rintro ⟨m, hm⟩; exact Exists.intro c (And.intro rfl (Exists.intro m (And.intro hm hm)))
    have hE : ∀ v v', (∃ m, e m v) → (∃ m, e m v') → v = v' := fun v v' h h' => hs v v' ⟨[], (h0 v).2 h, (h0 v').2 h'⟩
    have hsuf : ∀ c, (suffix ≫ foldR e f) [] c ↔ ∃ m, e m c := fun c => by
      simp only [Relation.Comp, suffix_iff, List.suffix_nil]
      exact ⟨fun ⟨_, rfl, h⟩ => (h0 c).1 h, fun h => ⟨[], rfl, (h0 c).2 h⟩⟩
    rw [h0, Rel.Lang.lamDen_iff]
    simp only [hsuf]
    unfold foldR; rw [Rel.Lang.foldrDen_empty]
    simp only [ran, τ, Λ, pair, Core.Rel.rpair, Relation.Comp, flip, Rel.Lang.lamDen_iff, Pi.inf_apply, inf_Prop_eq,
      Rel.Lang.elemsDen, Core.Rel.graph]
    constructor
    · rintro ⟨a, rfl, m, -, v, hv, rfl, l, ⟨hp, hl⟩, rfl⟩
      exact ⟨⟨m, hv⟩, hp, fun b => (hl b).trans ⟨fun h => h ▸ ⟨m, hv⟩, fun hb => hE _ _ ⟨m, hv⟩ hb⟩⟩
    · rintro ⟨⟨m, hm⟩, hp, hl⟩
      have h1 : ∀ b, b ∈ Obj.elems s ↔ u = b := fun b => (hl b).trans ⟨fun hb => hE _ _ ⟨m, hm⟩ hb, fun h => h ▸ ⟨m, hm⟩⟩
      exact ⟨(u, s), rfl, m, ⟨u, hm, rfl, Obj.elems s, ⟨hp, h1⟩, rfl⟩, u, hm, rfl, Obj.elems s, ⟨hp, h1⟩, rfl⟩
  | x :: xs, (u, s) => by
    have ih := scanFold_iff e f hs xs
    have hG : ∀ ys v v', foldR e f ys v → foldR e f ys v' → v = v' := fun ys v v' h h' => hs v v' ⟨ys, h, h'⟩
    -- a value on a suffix of `x :: xs` is `f` at `(x, v)`, or a value on a suffix of `xs`
    have hsuf : ∀ v, foldR e f xs v → ∀ c, (suffix ≫ foldR e f) (x :: xs) c ↔ f (x, v) c ∨ (suffix ≫ foldR e f) xs c :=
      fun v hv c => by
        simp only [Relation.Comp, suffix_iff, List.suffix_cons_iff]
        constructor
        · rintro ⟨t, rfl | ht, hc⟩
          · obtain ⟨v', hv', hc⟩ := (Rel.Lang.foldrDen_cons _ _ _ _ _).1 hc
            exact .inl (hG xs v v' hv hv' ▸ hc)
          · exact .inr ⟨t, ht, hc⟩
        · rintro (hc | ⟨t, ht, hc⟩)
          · exact ⟨_, .inl rfl, (Rel.Lang.foldrDen_cons _ _ _ _ _).2 ⟨v, hv, hc⟩⟩
          · exact ⟨t, .inr ht, hc⟩
    -- the step `⟨w, Λ(w ⊔ π₂π₂ elems ∋)⟩` at `(x, (v, t))`: `f` at `(x, v)`, and the set of its values and `t`'s
    have hstep : ∀ (v g : B.El) (t r : B.set.El),
        pair (prod 𝟙 π₁ ≫ f) (Λ (prod 𝟙 π₁ ≫ f ⊔ π₂ ≫ π₂ ≫ elems ≫ «∋»)) (x, (v, t)) (g, r) ↔
          f (x, v) g ∧ (Obj.elems r).Pairwise B.lt ∧ ∀ c, c ∈ Obj.elems r ↔ f (x, v) c ∨ c ∈ Obj.elems t := fun v g t r => by
      simp [pair, prod, Λ, π₁, π₂, elems, «∋», Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph, Relation.Comp,
        Rel.Lang.lamDen_iff, Rel.Lang.memDen, flip]
    unfold foldR at ih hG hsuf ⊢
    rw [Rel.Lang.foldrDen_cons, Rel.Lang.foldrDen_cons, Rel.Lang.lamDen_iff]
    constructor
    · rintro ⟨⟨v, t⟩, hF, hS⟩
      obtain ⟨hv, ht⟩ := (ih (v, t)).1 hF
      obtain ⟨hg, hp, hm⟩ := (hstep v u t s).1 hS
      obtain ⟨-, htm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 ht
      exact ⟨⟨v, hv, hg⟩, hp, fun c => (hm c).trans (by rw [hsuf v hv c, htm c])⟩
    · rintro ⟨⟨v, hv, hg⟩, hp, hm⟩
      let P : B.El → Prop := fun c => (suffix ≫ foldR e f) xs c
      have hPm : ∀ c, P c → c ∈ Obj.elems s := fun c h => (hm c).2 ((hsuf v hv c).2 (.inr h))
      have hpf := hp.filter fun c => @decide (P c) (Classical.dec _)
      refine ⟨(v, B.setOf _ hpf), (ih _).2 ⟨hv, ?_⟩, (hstep v u _ s).2 ⟨hg, hp, fun c => ?_⟩⟩
      · rw [Obj.elems_setOf]
        refine (Rel.Lang.lamDen_iff _ _ _).2 ⟨hpf, fun c => ?_⟩
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hPm c h, h⟩⟩
      · rw [Obj.elems_setOf]; simp only [List.mem_filter, decide_eq_true_eq]
        exact (hm c).trans ((hsuf v hv c).trans (or_congr_right ⟨fun h => ⟨hPm c h, h⟩, fun h => h.2⟩))

/-- Companion (7.2.5f) p. 61, the scan lemma of Exercise 7.40 (07-optimisation.typ:840): for a function `⦇e, f⦈ʳ`, the set of its values on the
    suffixes is the second half of the fold `⦇e⟨𝟙, τ⟩, ⟨w, Λ(w ⊔ π₂π₂ elems ∋)⟩⦈ʳ`, `w = (𝟙 × π₁) f`, which carries
    `⦇e, f⦈ʳ` beside it. -/
@[rel law] theorem scanLemma (e : Obj.one ⟶ B) (f : A × B ⟶ B) (hs : (foldR e f)° ≫ foldR e f ≤ 𝟙)
    (ht : dom (foldR e f) = 𝟙) :
    Λ (suffix ≫ foldR e f) =
      foldR (e ≫ pair 𝟙 τ) (pair (prod 𝟙 π₁ ≫ f) (Λ (prod 𝟙 π₁ ≫ f ⊔ π₂ ≫ π₂ ≫ elems ≫ «∋»))) ≫ π₂ := by
  funext xs S
  apply propext
  simp only [Λ, π₂, Relation.Comp, flip, Rel.Lang.elemsDen, Core.Rel.graph]
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hd : dom (foldR e f) xs xs := by rw [ht]
    obtain ⟨-, u, hu, -⟩ := hd
    exact ⟨(u, S), (scanFold_iff e f hs xs (u, S)).2 ⟨hu, hl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Obj.elems p.2, ((scanFold_iff e f hs xs p).1 hp).2, rfl⟩

/-- `Λ(X) est(Q)` is simple where `Q` made reflexive is antisymmetric: two extremes of one set are each
    `Q`-above the other. -/
@[rel law] theorem lamEstSimple {C : Obj} (X : C ⟶ B) (Q : B ⟶ B) (ha : (Q ⊔ 𝟙) ⊓ (Q ⊔ 𝟙)° ≤ 𝟙) :
    (Λ X ≫ est Q)° ≫ (Λ X ≫ est Q) ≤ 𝟙 := by
  have hl : Λ X ≫ est Q = Rel.Lang.lamDen X ≫ (∋ ⊓ ((Q ⊔ 𝟙) / ∋)°) := by
    rw [estSet, Row.est_cor, ← Relation.comp_assoc, Λ_elems]
  rw [hl]
  rintro b b' ⟨a, ⟨l, hk, hb⟩, l', hk', hb'⟩
  obtain rfl := Rel.Lang.lamDen_unique X hk hk'
  exact ha b b' ⟨hb.2 b' hb'.1, hb'.2 b hb.1⟩

/-- `Λ(R) est(Q)` where `Λ(R)` has an array at `a`: an `R`-image `Q`-below or equal to every other -/
theorem lamEst_iff_of {X B : Obj} (R : X ⟶ B) (Q : B ⟶ B) {a : X.El} (hR : ∃ ys, Rel.Lang.lamDen R a ys) (b : B.El) :
    (Λ R ≫ est Q) a b ↔ R a b ∧ ∀ b', R a b' → (Q ⊔ 𝟙) b b' := by
  have hl : Λ R ≫ est Q = Rel.Lang.lamDen R ≫ («∋» ⊓ ((Q ⊔ 𝟙) / «∋»)°) := by
    rw [estSet, Row.est_cor, ← Relation.comp_assoc, Λ_elems]
  rw [hl]
  obtain ⟨ys, hys⟩ := hR
  have hm := ((Rel.Lang.lamDen_iff R a ys).1 hys).2
  simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Core.Rel.rdiv_apply, «∋», Rel.Lang.memDen]
  constructor
  · rintro ⟨zs, hz, hb, hq⟩
    obtain rfl := Rel.Lang.lamDen_unique R hys hz
    exact ⟨(hm b).1 hb, fun b' h => hq b' ((hm b').2 h)⟩
  · rintro ⟨hb, hq⟩
    exact ⟨ys, hys, (hm b).2 hb, fun b' h => hq b' ((hm b').1 h)⟩

/-- `≥` on `Int64`, made reflexive, is antisymmetric: `est(≥)` has at most one value. -/
@[rel law] theorem geqAntisym : ((· ≥ ·) ⊔ 𝟙 : Obj.long ⟶ Obj.long) ⊓ ((· ≥ ·) ⊔ 𝟙)° ≤ 𝟙 := by
  rintro a b ⟨h1 | h1, h2 | h2⟩
  · exact le_antisymm h2 h1
  · exact h2.symm
  · exact h1
  · exact h1

/-- `≥` on `Int64`, made reflexive, is total: any two are comparable. -/
@[rel law] theorem geqTotal : (⊤ : Obj.long ⟶ Obj.long) ≤ ((· ≥ ·) ⊔ 𝟙) ⊔ ((· ≥ ·) ⊔ 𝟙)° :=
  fun a b _ => (le_total a b).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)

/-- `snoc` reads `xs ++ [a]`: `(𝟙 × τ) cat` with `τ a = [a]` and `cat` the append. -/
theorem snoc_iff (xs : List A.El) (a : A.El) (zs : List A.El) :
    (snoc : A.L × A ⟶ A.L) (xs, a) zs ↔ zs = xs ++ [a] := by
  simp only [snoc, Λ_elems]
  simp only [cat, prod, Relation.Comp, Core.Rel.rprodMap, Lang.lamDen_id_iff]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨h1, h2⟩, h⟩
    change xs = u at h1; change v = [a] at h2; subst h1 h2
    exact (catRP_iff _ _ _).1 h
  · rintro rfl
    exact ⟨(xs, [a]), ⟨rfl, rfl⟩, (catRP_iff _ _ _).2 rfl⟩

/-- `snoc` is entire: every list and element have their `xs ++ [a]`. -/
@[rel law] theorem snocEntire : dom (snoc : A.L × A ⟶ A.L) = 𝟙 :=
  inf_eq_left.2 fun p _ e => e ▸ ⟨p.1 ++ [p.2], (snoc_iff p.1 p.2 _).2 rfl, (snoc_iff p.1 p.2 _).2 rfl⟩

/-- `cons` is entire: every element and list have their `x :: xs`. -/
@[rel law] theorem consEntire : dom (cons : A × A.L ⟶ A.L) = 𝟙 := Core.Rel.dom_graph _

/-- `cons` is simple: one `x :: xs`. -/
@[rel law] theorem consSimple : (cons : A × A.L ⟶ A.L)° ≫ cons ≤ 𝟙 := fun _ _ ⟨_, h1, h2⟩ => h1.trans h2.symm

/-- `snoc` is simple: one `xs ++ [a]`. -/
@[rel law] theorem snocSimple : (snoc : A.L × A ⟶ A.L)° ≫ snoc ≤ 𝟙 :=
  fun _ _ ⟨p, h1, h2⟩ => ((snoc_iff p.1 p.2 _).1 h1).trans ((snoc_iff p.1 p.2 _).1 h2).symm

/-- `snoc` is injective: `xs ++ [a]` determines `xs` and `a`. -/
@[rel law] theorem snocInj : (snoc : A.L × A ⟶ A.L) ≫ snoc° ≤ 𝟙 := by
  rintro ⟨xs, a⟩ ⟨ys, b⟩ ⟨_, h1, h2⟩
  have e := ((snoc_iff xs a _).1 h1).symm.trans ((snoc_iff ys b _).1 h2)
  obtain ⟨rfl, h⟩ := List.append_inj' e rfl
  obtain rfl := List.singleton_inj.1 h
  rfl


set_option quotPrecheck false in
/-- the kept parts `m` of the cuts `u = m ⧺ q` whose cut-off part `q` lies in `P` -/
local notation "cutR" P => ((⟨π₁ ≫ cat°, π₂⟩ ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor ((P / ∋)°)) ≫ π₁ ≫ π₁) : A.L × _ ⟶ A.L)

theorem cutIff {Y : Obj} (P : Y ⟶ A) (u : List A.El) (y : Y.El) (m : List A.El) :
    (cutR P) (u, y) m ↔ ∃ q, u = m ++ q ∧ ∀ t ∈ q, P y t := by
  simp only [Relation.Comp, flip, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, pair, Core.Rel.rpair, dom,
    Pi.inf_apply, inf_Prop_eq, cor, Core.Rel.rdiv_apply, «∋», Rel.Lang.memDen, Rel.Lang.listMem]
  simp [cat]
  exact exists_congr fun q => and_congr_left fun _ => catRP_iff (C := A) m q u

/-- `z` a proper prefix of `w` -/
theorem properPrefixIff (z w : List A.El) : ((cat° ≫ ((𝟙 : A.L ⟶ A.L) × dom (cons°)) ≫ π₁)° : A.L ⟶ A.L) z w ↔ ∃ t r, w = z ++ t :: r := by
  simp only [Relation.Comp, flip, Prog.π₁, Core.Rel.π₁, Core.Rel.graph, dom, Prog.prod, Core.BiRelator.prod,
    Core.Rel.rprodMap]
  constructor
  · rintro ⟨⟨a, v⟩, hc, ⟨a', v'⟩, ⟨rfl, rfl, ⟨t, r⟩, hv, -⟩, rfl⟩
    have hw := (catRP_iff (C := A) z v w).1 hc
    simp [Prog.cons, Core.Rel.graph] at hv
    exact ⟨t, r, by rw [hw, hv]⟩
  · rintro ⟨t, r, rfl⟩
    exact ⟨(z, t :: r), (catRP_iff (C := A) z (t :: r) _).2 rfl, (z, t :: r), ⟨rfl, rfl, (t, r), rfl, rfl⟩, rfl⟩

/-- the cuts whose kept part does not end in a letter in `P` -/
theorem cutLastIff {Y : Obj} (P : Y ⟶ A) (u : List A.El) (y : Y.El) (m : List A.El) :
    ((⟨π₁ ≫ cat°, π₂⟩ ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor ((P / ∋)°)) ≫ (𝟙 - dom (π₁ ≫ π₁ ≫ last ⊓ π₂ ≫ P)) ≫ π₁ ≫ π₁) : A.L × Y ⟶ A.L) (u, y) m ↔ (∃ q, u = m ++ q ∧ ∀ t ∈ q, P y t) ∧ ∀ m0 e, m = m0 ++ [e] → ¬ P y e := by
  simp only [Relation.Comp, flip, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, pair, Core.Rel.rpair, dom,
    Pi.inf_apply, inf_Prop_eq, cor, Core.Rel.rdiv_apply, «∋», Rel.Lang.memDen, Rel.Lang.listMem, Pi.sdiff_apply, sdiff_eq,
    Pi.compl_apply, compl_iff_not, last]
  simp [cat]
  constructor
  · rintro ⟨q, hc, hq, hn⟩
    exact ⟨⟨q, (catRP_iff (C := A) m q u).1 hc, hq⟩, fun m0 e he hp =>
      hn m0 e ((snoc_iff m0 e m).2 he) hp m0 ((snoc_iff m0 e m).2 he) hp⟩
  · rintro ⟨⟨q, hu, hq⟩, hn⟩
    exact ⟨q, (catRP_iff (C := A) m q u).2 hu, hq, fun x e hs _ _ _ hp => hn x e ((snoc_iff x e m).1 hs) hp⟩

/-- the cuts of a list are finitely many: `Λ(cut)` has an array at every point -/
@[rel law] theorem cutLam {Y : Obj} (P : Y ⟶ A) : ∀ p, ∃ ys, Rel.Lang.lamDen (cutR P) p ys := by
  rintro ⟨u, y⟩
  exact Rel.Lang.lamDen_total _ _ u.inits
    (fun b hb => by obtain ⟨q, hq, -⟩ := (cutIff P u y b).1 hb; exact List.mem_inits _ _ |>.2 ⟨q, hq.symm⟩)
    (fun b c _ _ e => Obj.key_inj _ b c e)

/-- among the cuts `u = m ⧺ q` with `q` in `P`, the shortest kept part `m` is the one not ending in a letter in `P`:
    the kept part of B&dM's `takewhile` (7.39) run from the right -/
@[rel law] theorem cutShortest {Y : Obj} (P : Y ⟶ A) :
    Λ (cutR P) ≫ est ((cat° ≫ ((𝟙 : A.L ⟶ A.L) × dom (cons°)) ≫ π₁)° : A.L ⟶ A.L) = ((⟨π₁ ≫ cat°, π₂⟩ ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor ((P / ∋)°)) ≫ (𝟙 - dom (π₁ ≫ π₁ ≫ last ⊓ π₂ ≫ P)) ≫ π₁ ≫ π₁) : A.L × Y ⟶ A.L) := by
  funext p w
  obtain ⟨u, y⟩ := p
  refine propext ((lamEst_iff_of _ _ (cutLam P (u, y)) w).trans (Iff.trans ?_ (cutLastIff P u y w).symm))
  have hK := cutIff P u y
  have hS := properPrefixIff (A := A)
  generalize (cutR P) = K at hK ⊢
  generalize ((cat° ≫ ((𝟙 : A.L ⟶ A.L) × dom (cons°)) ≫ π₁)° : A.L ⟶ A.L) = S at hS ⊢
  simp only [hK, hS, Pi.sup_apply, sup_Prop_eq]
  constructor
  · rintro ⟨hw, hmin⟩
    refine And.intro hw fun m0 e he hp => ?_
    obtain ⟨q, hu, hq⟩ := hw
    rcases hmin m0 (Exists.intro (e :: q) (And.intro (by rw [hu, he]; simp)
        fun t ht => (List.mem_cons.1 ht).elim (· ▸ hp) (hq t))) with
      ⟨t, r, h⟩ | h
    · have := congrArg List.length h; rw [he] at this; simp at this
    · rw [he] at h; simpa using h
  · rintro ⟨⟨q, hu, hq⟩, hn⟩
    refine And.intro (Exists.intro q (And.intro hu hq)) fun w' hw' => ?_
    obtain ⟨q', hu', hq'⟩ := hw'
    rcases List.append_eq_append_iff.1 (hu.symm.trans hu') with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · rcases a' with _ | ⟨t, r⟩
      · exact Or.inr (by simpa using h1.symm)
      · exact Or.inl (Exists.intro t (Exists.intro r h1))
    · rcases List.eq_nil_or_concat c' with rfl | ⟨c0, e, rfl⟩
      · exact Or.inr (by simpa using h1)
      · exact (hn (w' ++ c0) e (by rw [h1]; simp) (hq' e (by rw [h2]; simp))).elim

end Rel.Prog
