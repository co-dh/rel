module

 public import Rel.Run.Order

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

end Rel
