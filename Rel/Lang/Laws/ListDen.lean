module

public import Rel.Lang.Den

@[expose] public section

/-! # List rows read pointwise, below both preludes: `F` of a function, the left fold onto the sublists -/

namespace Rel.Lang


/-- `F` of a function `f` maps it over the list. -/
theorem mapDen_graph {A B : Obj} (f : A.El → B.El) (m : List A.El) (w : List B.El) :
    mapDen (fun p ys => ys = f p : _root_.Rel (Obj.El A) (Obj.El B)) m w ↔ w = m.map f := by
  rw [mapDen_iff]
  constructor
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simp [hl]) fun t h1 h2 => ?_
    rw [List.getElem_map]; exact h t (by simpa using h2) h1
  · rintro rfl; exact ⟨by simp, fun t ht ht' => by simp⟩

/-- The left fold with step `u ++ [x] ∨ u` from `[]` relates `xs` to its sublists. -/
theorem foldDen_sublist {E : Obj} {Te : _root_.Rel (Obj.El (.arr E)) (Obj.El (.arr E))}
    {TS : _root_.Rel (Obj.El (.prod (.arr E) E)) (Obj.El (.arr E))} (hTe : ∀ v, (∃ a, Te a v) ↔ v = [])
    (hS : ∀ u x v, TS (u, x) v ↔ v = u ++ [x] ∨ v = u) (xs w : List E.El) : foldDen Te TS xs w ↔ w.Sublist xs := by
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n := ⟨_, rfl⟩
  induction n generalizing xs w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    rw [foldDen_empty, hTe]; exact List.sublist_nil.symm
  | succ n ih =>
    obtain ⟨L, x, rfl⟩ := (List.eq_nil_or_concat xs).resolve_left (by rintro rfl; simp at hn)
    rw [List.concat_eq_append] at *
    have hL : L.length = n := by simpa using hn
    rw [foldDen_snoc, List.sublist_append_iff]
    constructor
    · rintro ⟨u, hu, h⟩
      rcases (hS u x w).1 h with rfl | rfl
      · exact ⟨u, [x], rfl, (ih L u hL).1 hu, List.Sublist.refl _⟩
      · exact ⟨_, [], by simp, (ih L _ hL).1 hu, List.nil_sublist _⟩
    · rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
      rcases List.sublist_cons_iff.1 h₂ with h3 | ⟨r, hr, h4⟩
      · obtain rfl := List.sublist_nil.1 h3
        exact ⟨l₁, (ih L l₁ hL).2 h₁, (hS l₁ x _).2 (Or.inr (by simp))⟩
      · obtain rfl := List.sublist_nil.1 h4
        subst hr
        exact ⟨l₁, (ih L l₁ hL).2 h₁, (hS l₁ x _).2 (Or.inl rfl)⟩

end Rel.Lang
