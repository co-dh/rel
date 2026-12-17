module

public import Rel.Lang.Den

@[expose] public section

/-! The merge loop on the state `((xs, ys), acc)` as a `loopDen` fact, apart from any prelude: `mstep` moves one head
    onto `acc`, and `loopDen_merge` ends the clocked loop at `List.merge`. Both the row's text (`PreludeMerge`) and the
    Lean prelude's `merge` (`PreludeLeanDen.mergeRow`) read through it, so it imports neither prelude. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc
open Classical

/-- One round of the merge loop on `((xs, ys), acc)`: the head of `xs` when it is `le`-before the head of `ys` or `ys`
    is empty, else the head of `ys`. -/
def mstep {α : Type} (le : α → α → Bool) : (List α × List α) × List α → (List α × List α) × List α
  | ((a :: xs, b :: ys), acc) => if le a b then ((xs, b :: ys), acc ++ [a]) else ((a :: xs, ys), acc ++ [b])
  | ((a :: xs, []), acc) => ((xs, []), acc ++ [a])
  | (([], b :: ys), acc) => (([], ys), acc ++ [b])
  | s => s

/-- A round keeps `acc ++ merge xs ys` and takes one element off the lists. -/
theorem mstep_inv {α : Type} (le : α → α → Bool) (s : (List α × List α) × List α) (h : s.1.1 ≠ [] ∨ s.1.2 ≠ []) :
    (mstep le s).2 ++ List.merge (mstep le s).1.1 (mstep le s).1.2 le = s.2 ++ List.merge s.1.1 s.1.2 le ∧
      (mstep le s).1.1.length + (mstep le s).1.2.length + 1 = s.1.1.length + s.1.2.length := by
  obtain ⟨⟨xs, ys⟩, acc⟩ := s
  rcases xs with _ | ⟨a, xs⟩ <;> rcases ys with _ | ⟨b, ys⟩
  · simp at h
  · simp [mstep]
  · simp [mstep]
  · by_cases hab : le a b <;> simp [mstep, hab] <;> omega

/-- `mstep` run `t` times. -/
def miter {α : Type} (le : α → α → Bool) : Nat → (List α × List α) × List α → (List α × List α) × List α
  | 0, s => s
  | t + 1, s => mstep le (miter le t s)

/-- After `t ≤ n` rounds from `((x, y), [])`, `n = |x| + |y|`: the invariant of `mstep_inv`. -/
theorem mstep_iter {α : Type} (le : α → α → Bool) (x y : List α) (t : Nat) (ht : t ≤ x.length + y.length) :
    (miter le t ((x, y), [])).2 ++ List.merge (miter le t ((x, y), [])).1.1 (miter le t ((x, y), [])).1.2 le =
        List.merge x y le ∧
      (miter le t ((x, y), [])).1.1.length + (miter le t ((x, y), [])).1.2.length = x.length + y.length - t := by
  induction t with
  | zero => simp [miter]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hne : (miter le t ((x, y), [])).1.1 ≠ [] ∨ (miter le t ((x, y), [])).1.2 ≠ [] := by
      refine Classical.byContradiction fun hc => ?_
      simp only [not_or, ne_eq, not_not] at hc
      simp [hc.1, hc.2] at h2
      omega
    obtain ⟨h3, h4⟩ := mstep_inv le _ hne
    rw [miter]
    exact ⟨h3.trans h1, by omega⟩

/-- The loop with step `T = mstep` (on non-final states) from `((x, y), [])` clocked by `x ++ y` ends at `merge x y`. -/
theorem loopDen_merge {B : Obj} (le : B.El → B.El → Bool)
    (T : _root_.Rel (Obj.El (.prod (.prod (.prod (.arr B) (.arr B)) (.arr B)) B))
      (Obj.El (.prod (.prod (.arr B) (.arr B)) (.arr B))))
    (hT : ∀ s e w, T (s, e) w ↔ (s.1.1 ≠ [] ∨ s.1.2 ≠ []) ∧ w = mstep le s) (x y : List B.El) (c) :
    loopDen T (((x, y), []), x ++ y) c ↔ c = (([], []), List.merge x y le) := by
  rw [loopDen_iff]
  have hlen : (x ++ y).length = x.length + y.length := List.length_append
  constructor
  · rintro ⟨g, hg0, hg, rfl⟩
    have hgi : ∀ t, t ≤ x.length + y.length → g t = miter le t ((x, y), []) := by
      intro t
      induction t with
      | zero => intro _; exact hg0
      | succ t ih =>
        intro ht
        have := (hT _ _ _).1 (hg t (by simp only [hlen]; omega))
        rw [this.2, ih (by omega)]; rfl
    simp only [hlen]
    obtain ⟨h1, h2⟩ := mstep_iter le x y _ (Nat.le_refl _)
    rw [← hgi _ (Nat.le_refl _)] at h1 h2
    have e1 : (g (x.length + y.length)).1.1 = [] := List.length_eq_zero_iff.1 (by omega)
    have e2 : (g (x.length + y.length)).1.2 = [] := List.length_eq_zero_iff.1 (by omega)
    rw [e1, e2] at h1
    simp only [List.nil_merge, List.append_nil] at h1
    exact Prod.ext (Prod.ext e1 e2) h1
  · rintro rfl
    refine ⟨fun t => miter le t ((x, y), []), rfl, fun t ht => ?_, ?_⟩
    · have ht' : t < x.length + y.length := by simpa [hlen] using ht
      obtain ⟨h1, h2⟩ := mstep_iter le x y t (Nat.le_of_lt ht')
      refine (hT _ _ _).2 ⟨?_, rfl⟩
      refine Classical.byContradiction fun hc => ?_
      simp only [not_or, ne_eq, not_not] at hc
      simp [hc.1, hc.2] at h2
      omega
    · simp only [hlen]
      obtain ⟨h1, h2⟩ := mstep_iter le x y _ (Nat.le_refl _)
      generalize miter le (x.length + y.length) ((x, y), []) = s at h1 h2 ⊢
      obtain ⟨⟨xs, ys⟩, acc⟩ := s
      simp only [Nat.sub_self, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [List.nil_merge, List.append_nil] at h1
      simp [h1]

/-- A left fold `loop(T)` whose step is a function `f` of the state and the element is `List.foldl f`. -/
theorem loopDen_foldl {X Y : Obj} {T : _root_.Rel (Obj.El (.prod X Y)) (Obj.El X)} {f : X.El → Y.El → X.El}
    (hT : ∀ s y w, T (s, y) w ↔ w = f s y) (s : X.El) (l : List Y.El) (c : X.El) :
    loopDen T (s, l) c ↔ c = l.foldl f s := by
  rw [loopDen_iff]
  have tk : ∀ t (h : t < l.length), l.take (t + 1) = l.take t ++ [l[t]] := fun t h => by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  have key : ∀ g : Nat → X.El, g 0 = s → (∀ t (ht : t < l.length), T (g t, l[t]'ht) (g (t + 1))) →
      ∀ t, t ≤ l.length → g t = (l.take t).foldl f s := by
    intro g h0 hg t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      rw [(hT _ _ _).1 (hg t (by omega)), ih (by omega), tk t (by omega), List.foldl_append]
      rfl
  constructor
  · rintro ⟨g, h0, hg, rfl⟩
    simpa using key g h0 hg _ (Nat.le_refl _)
  · rintro rfl
    refine ⟨fun t => (l.take t).foldl f s, by simp, fun t ht => (hT _ _ _).2 ?_, by simp⟩
    show List.foldl f s (l.take (t + 1)) = f (List.foldl f s (l.take t)) l[t]
    rw [tk t ht, List.foldl_append]
    rfl

/-- `⟨⟨g, nil⟩, h⟩ loop(T) π₂`, a left fold seeded `(g z, [])` over `h z` read at its accumulator, is `List.foldl`:
    the shape of `cpr`, `cpl`, `cpp`, whose state keeps the argument the step reads. -/
theorem loopNil_foldl {Z W C Y : Obj} {T : _root_.Rel (Obj.El (.prod (.prod W (.arr C)) Y)) (Obj.El (.prod W (.arr C)))}
    {f : W.El × List C.El → Y.El → W.El × List C.El} (hT : ∀ s y w, T (s, y) w ↔ w = f s y)
    (g : Z.El → W.El) (h : Z.El → List Y.El) (z : Z.El) (l : List C.El) :
    ((Core.Rel.rpair (Core.Rel.rpair (Core.Rel.graph g) nilDen) (Core.Rel.graph h) ≫ loopDen T) ≫
      Core.Rel.graph Prod.snd) z l ↔ l = ((h z).foldl f (g z, [])).2 := by
  constructor
  · rintro ⟨b, ⟨⟨⟨u, v⟩, ys⟩, ⟨⟨rfl, rfl⟩, rfl⟩, hX⟩, rfl⟩
    rw [(loopDen_foldl (X := .prod W (.arr C)) hT _ _ _).1 hX]
  · rintro rfl
    exact ⟨_, ⟨((g z, []), h z), ⟨⟨rfl, rfl⟩, rfl⟩, (loopDen_foldl (X := .prod W (.arr C)) hT _ _ _).2 rfl⟩, rfl⟩

end Rel.Lang
