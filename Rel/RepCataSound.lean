import Rel.RepCataDen

namespace Rel
open Rel.Kernel Rel.Verify Enc Rel.Rep Rel.Lang
open Rel.Lang.GenK (bind_ok)

theorem Tab.rootOf_spec {F : PF Obj true} {n : USize} {B : Obj} {X : Vals (.fix F) n} {L : Levels}
    {X₀ : Tab (.atom .i64) B} {t : Tab (.fix F) B}
    (h : Tab.rootOf X L X₀ = .ok t) (wX : Vals.WF X) (w0 : X₀.WF) :
    t.WF ∧ (n.toNat = 0 ∨ ∃ a c a', L.bounds 0 = .ok (a, c, a') ∧ c.toNat = n.toNat) ∧
      ∀ x y, t.Holds x y ↔ ∃ i : Fin n.toNat, X.row i = x ∧ X₀.Holds (keyN i.1) y := by
  obtain ⟨m, lo, hi, d, S⟩ := X
  unfold Tab.rootOf at h
  by_cases hn : n = 0
  · subst hn
    simp only [if_true] at h
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases h
    refine ⟨Tab.zero_wf hz, Or.inl rfl, fun x y => ?_⟩
    rw [Tab.zero_holds hz]
    exact ⟨False.elim, fun ⟨i, _⟩ => absurd i.2 (by simp)⟩
  · simp only [hn, if_false] at h
    obtain ⟨u0, -, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    obtain ⟨k, hk, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨u, hu, h⟩ := bind_ok h
    by_cases he : u.1 ≠ 0
    · simp [he, bind, Except.bind] at h
    simp only [if_neg he] at h
    obtain ⟨u1, -, h⟩ := bind_ok h
    obtain ⟨⟨a, c0, a'⟩, hL, h⟩ := bind_ok h
    by_cases hc : c0 ≠ n
    · simp [hc, bind, Except.bind] at h
    simp only [if_neg hc] at h
    obtain ⟨u2, -, h⟩ := bind_ok h
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨C, hC, h⟩ := bind_ok h
    have wP : Tab.WF (⟨n, ⟨m, lo, hi, d, S⟩, p⟩ : Tab (.fix F) (.atom .i64)) := ⟨wX, trivial⟩
    have wC := Tab.comp_wf hC wP w0
    refine ⟨Tab.canon_wf h wC, Or.inr ⟨a, c0, a', hL, by rw [show c0 = n by simpa using hc]⟩, fun x y => ?_⟩
    rw [Tab.canon_holds h wC, Tab.comp_holds hC wP w0]
    constructor
    · rintro ⟨b', ⟨i, hk', hv⟩, h0⟩
      subst hv
      rw [Vals.row_atom, Arr.pos_get hp] at h0
      exact ⟨i, hk', h0⟩
    · rintro ⟨i, hk', h0⟩
      exact ⟨keyN i.1, ⟨i, hk', by rw [Vals.row_atom, Arr.pos_get hp]; rfl⟩, h0⟩

end Rel
