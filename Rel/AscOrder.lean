module

 public import Rel.ObjOrder

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The row `asc`'s meaning: `asc(P) : ℕ ⟶ B` numbers the set `dom P` in `Obj.lt` order, and the law that makes the
numbering one: a list strictly ascending in `Obj.lt` is fixed by its elements. -/

namespace Rel

/-- **A strictly ascending list is fixed by its elements**: two lists ascending strictly in `Obj.lt` with one set of
elements are one list. -/
theorem lt_sorted_unique {B : Obj} : ∀ {l l' : List B.El}, l.Pairwise B.lt → l'.Pairwise B.lt →
    (∀ b, b ∈ l ↔ b ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).2 List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hm => absurd ((hm a).1 List.mem_cons_self) List.not_mem_nil
  | a :: l, b :: l', h, h', hm => by
    rw [List.pairwise_cons] at h h'
    -- the heads: each is in the other list, so neither is below the other
    have hab : a = b := by
      rcases List.mem_cons.1 ((hm a).1 List.mem_cons_self) with e | ha
      · exact e
      rcases List.mem_cons.1 ((hm b).2 List.mem_cons_self) with e | hb
      · exact e.symm
      exact absurd (h.1 b hb) (Obj.lt_asymm B (h'.1 a ha))
    subst hab
    have ne : ∀ {l : List B.El}, (∀ x ∈ l, B.lt a x) → a ∉ l := fun hl ha => Obj.lt_irrefl B a (hl a ha)
    refine congrArg _ (lt_sorted_unique h.2 h'.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · rcases List.mem_cons.1 ((hm x).1 (List.mem_cons_of_mem _ hx)) with rfl | h2
      · exact absurd hx (ne h.1)
      · exact h2
    · rcases List.mem_cons.1 ((hm x).2 (List.mem_cons_of_mem _ hx)) with rfl | h2
      · exact absurd hx (ne h'.1)
      · exact h2

/-- Among the elements of a list ascending by `Obj.lt`, those before its `k`-th are exactly the first `k`. -/
theorem lt_take_iff {B : Obj} {ys : List B.El} (hp : ys.Pairwise B.lt) {k : Nat} {a : B.El} (hk : ys[k]? = some a)
    (b : B.El) : b ∈ ys.take k ↔ b ∈ ys ∧ B.lt b a := by
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hk
  constructor
  · intro hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [List.length_take] at hi
    simp only [List.getElem_take]
    exact ⟨List.getElem_mem _, List.pairwise_iff_getElem.1 hp i k _ hk' (by omega)⟩
  · rintro ⟨hb, hl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · exact List.mem_iff_getElem.2 ⟨i, by rw [List.length_take]; omega, by simp⟩
    · exact absurd hl (Obj.lt_irrefl _ _)
    · exact absurd (List.pairwise_iff_getElem.1 hp k i hk' hi h) (Obj.lt_asymm B hl)

/-- **`asc(P)`'s meaning**, `p` the set `dom P`: `j` to the `j`-th element (from 0) of the list holding exactly `p`,
strictly ascending in `Obj.lt` (`Lang.lamDen`'s list), so `a` to the number of elements of `p` below it. -/
def ascDen (B : Obj) (p : B.El → Prop) (j : Int64) (a : B.El) : Prop :=
  ∃ ys : List B.El, ys.Pairwise B.lt ∧ (∀ b, b ∈ ys ↔ p b) ∧ ∃ k, ys[k]? = some a ∧ j = Int64.ofNat k

/-- The least `T`-preimages: `p` with some `T p b` and no `q` below it in `Obj.lt` with `T q b`, as
`agg(T°, at(0))` reads the head of each ascending `Λ(T°)`. -/
def firstsDen {A B : Obj} (T : A.El → B.El → Prop) (p : A.El) : Prop := ∃ b, T p b ∧ ∀ q, T q b → ¬ A.lt q p

/-- **`distinct(x) = firstOcc(x) x`'s meaning** (`Rel.Programs.frameGroup.distinct`): `j` of `dom x` to `x` at the
`j`-th least first position (`ascDen` of `firstsDen x`). -/
def distinctDen {B : Obj} (T : Obj.El .long → B.El → Prop) (j : Obj.El .long) (b : B.El) : Prop :=
  (∃ c, T j c) ∧ ∃ p, ascDen .long (firstsDen T) j p ∧ T p b

/-- **`iasc(c)`'s meaning**, q's `iasc` of a column `c : I ⟶ B` (`Rel.Prelude.iasc`): `j` to the position `i` of the
`j`-th pair `(c i, i)` in `Obj.lt` order, lexicographic, so ties go by position (`ascDen` of the pairs). -/
def iascDen {I B : Obj} (T : I.El → B.El → Prop) (j : Int64) (i : I.El) : Prop :=
  ∃ v, ascDen (.prod B I) (fun p => T p.2 p.1) j (v, i)

/-- **`iasc(T) T` on a coreflexive `T` is `asc(T)`**: the pairs `(T i, i)` of a coreflexive are the `(b, b)`, in the
order of `b` (`Obj.lt_prod`), so the position of the `j`-th is the `j`-th element of `dom T`. Off a coreflexive it
fails: `7 3 7` sorts to `3 7 7`, where the set numbering is `3 7`. -/
theorem iascDen_corefl {B : Obj} {T : B.El → B.El → Prop} (hT : ∀ a b, T a b → a = b) :
    (fun j b => ∃ i, iascDen T j i ∧ T i b) = ascDen B fun b => ∃ c, T b c := by
  have diag : ∀ a b : B.El, (Obj.prod B B).lt (a, a) (b, b) ↔ B.lt a b := fun a b =>
    (Obj.lt_prod B B a b a b).trans ⟨fun h => h.elim id (·.2), .inl⟩
  funext j b; apply propext
  constructor
  · rintro ⟨i, ⟨v, ys, hp, hm, k, hk, rfl⟩, hib⟩
    obtain rfl := hT _ _ hib
    have hd : ∀ p ∈ ys, p.2 = p.1 := fun p h => hT _ _ ((hm p).1 h)
    refine ⟨ys.map Prod.snd, List.pairwise_map.2 (hp.imp_of_mem fun {p q} hp' hq' h => ?_), fun a => ?_, k, ?_, rfl⟩
    · obtain ⟨p₁, p₂⟩ := p; obtain ⟨q₁, q₂⟩ := q
      obtain rfl : p₂ = p₁ := hd _ hp'; obtain rfl : q₂ = q₁ := hd _ hq'
      exact (diag _ _).1 h
    · constructor
      · intro h
        obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 h
        exact ⟨p.1, (hm p).1 hpm⟩
      · rintro ⟨c, hc⟩
        obtain rfl := hT _ _ hc
        exact List.mem_map.2 ⟨(a, a), (hm (a, a)).2 hc, rfl⟩
    · rw [List.getElem?_map, hk]; rfl
  · rintro ⟨ys, hp, hm, k, hk, rfl⟩
    obtain ⟨c, hc⟩ := (hm b).1 (List.mem_of_getElem? hk)
    obtain rfl := hT _ _ hc
    refine ⟨b, ⟨b, ys.map fun a => (a, a), List.pairwise_map.2 (hp.imp fun h => (diag _ _).2 h), fun p => ?_, k,
      by rw [List.getElem?_map, hk]; rfl, rfl⟩, hc⟩
    obtain ⟨p₁, p₂⟩ := p
    constructor
    · intro h
      obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      obtain ⟨c', hc'⟩ := (hm a).1 ha
      have e := hT _ _ hc'; subst e
      exact hc'
    · intro h
      have e : p₂ = p₁ := hT _ _ h; subst e
      exact List.mem_map.2 ⟨p₂, (hm p₂).2 ⟨p₂, h⟩, rfl⟩

end Rel
