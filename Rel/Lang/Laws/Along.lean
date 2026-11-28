import Rel.Lang.PreludeDfn
import Rel.RepSymRank

/-! # `∀_f` as `¬∃¬` (T5): the prelude `all` text against the Core `every`

`Tm.allDef f P = ran(f) − ran((dom(f) − P) f)` is `ran f ∩ ∀_f(P)`; the step from "no failing preimage" to "every
preimage is in `P`" is classical, so this lives outside `Rel.Core`. -/

namespace Rel.Lang
open Rel.Core.Rel (every)
open scoped Rel.Core.Rel

/-- The failing part `ran((dom(f) − P) f)` at a pair: `b` has a preimage `m` of `f` outside `P`. `Tm.den` is unfolded
    by `show`-style defeq so that `dom` and `ran` go through their own lemmas, not through the row match. -/
theorem Tm.allDef_fail_den (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (b b' : B.El) :
    (Tm.ran (.comp (.diff (.dom f) P) f)).den ρ b b' ↔ b = b' ∧ ∃ m, (∃ y, f.den ρ m y) ∧ ¬P.den ρ m m ∧ f.den ρ m b := by
  rw [Tm.ran_den']
  refine and_congr Iff.rfl ⟨fun ⟨m, k, hd, hf⟩ => ?_, fun ⟨m, ⟨y, hy⟩, hP, hf⟩ => ?_⟩
  · obtain ⟨rfl, y, hy⟩ := (Tm.dom_den' ρ f m k).1 hd.1
    have hP : ¬P.den ρ m m := hd.2
    exact ⟨m, ⟨y, hy⟩, hP, hf⟩
  · exact ⟨m, m, ⟨(Tm.dom_den' ρ f m m).2 ⟨rfl, y, hy⟩, hP⟩, hf⟩

/-- `all(f, P) = (𝟙 ∩ f° f) ∩ ∀_f(P)` for a coreflexive `P`: the `b` with some preimage, all of whose preimages lie
    in `P` (`𝟙 ∩ f° f` is `ran f`). -/
theorem Tm.allDef_den (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (hP : ∀ x y, P.den ρ x y → x = y) :
    (Tm.allDef f P).den ρ = (Core.Rel.id _ ∩ (f.den ρ)° ≫ f.den ρ) ∩ every (f.den ρ) (P.den ρ) := by
  funext b b'; apply propext
  have h : (Tm.allDef f P).den ρ b b' ↔ (Tm.ran f).den ρ b b' ∧ ¬(Tm.ran (.comp (.diff (.dom f) P) f)).den ρ b b' :=
    Iff.rfl
  rw [h, Tm.allDef_fail_den, Tm.ran_den']
  simp only [every, Core.Rel.inter, Core.Rel.comp, Core.Rel.recip, Core.Rel.ldiv_apply, Core.Rel.id]
  constructor
  · rintro ⟨⟨rfl, a, ha⟩, hn⟩
    refine ⟨⟨rfl, a, ha, ha⟩, rfl, fun x hx => ⟨x, ?_, hx⟩⟩
    refine Classical.byContradiction fun hPx => ?_
    exact hn ⟨rfl, x, ⟨_, hx⟩, hPx, hx⟩
  · rintro ⟨⟨rfl, a, ha, _⟩, -, hall⟩
    refine ⟨⟨rfl, a, ha⟩, ?_⟩
    rintro ⟨-, x, -, hnP, hx⟩
    obtain ⟨c, hc, -⟩ := hall x hx
    exact hnP (by obtain rfl := hP _ _ hc; exact hc)

/-- The `\` text inside a universe `U ⊒ ran f` is the prelude `all`: `ran(f) ∩ (f \ P f)` within `U`. -/
theorem Tm.allDef_ldiv_den (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (U : Tm B B)
    (hP : ∀ x y, P.den ρ x y → x = y) :
    (Tm.meet (Tm.ran f) (Tm.ldiv f (Tm.comp P f) U U)).den ρ = (Tm.allDef f P).den ρ := by
  funext b b'; apply propext
  have h : (Tm.allDef f P).den ρ b b' ↔ (Tm.ran f).den ρ b b' ∧ ¬(Tm.ran (.comp (.diff (.dom f) P) f)).den ρ b b' :=
    Iff.rfl
  have h2 : (Tm.meet (Tm.ran f) (Tm.ldiv f (Tm.comp P f) U U)).den ρ b b' ↔
      (Tm.ran f).den ρ b b' ∧ ldivDen (f.den ρ) (P.den ρ ≫ f.den ρ) (U.den ρ) (U.den ρ) b b' := Iff.rfl
  rw [h, h2, Tm.allDef_fail_den, Tm.ran_den', ldivDen_iff]
  simp only [Core.Rel.comp]
  constructor
  · rintro ⟨⟨rfl, a, ha⟩, hall, -⟩
    refine ⟨⟨rfl, a, ha⟩, ?_⟩
    rintro ⟨-, x, -, hnP, hx⟩
    obtain ⟨c, hc, -⟩ := hall x hx
    exact hnP (by obtain rfl := hP _ _ hc; exact hc)
  · rintro ⟨⟨rfl, a, ha⟩, hn⟩
    refine ⟨⟨rfl, a, ha⟩, fun x hx => ⟨x, ?_, hx⟩, Or.inl ⟨a, ha⟩⟩
    refine Classical.byContradiction fun hPx => ?_
    exact hn ⟨rfl, x, ⟨_, hx⟩, hPx, hx⟩

end Rel.Lang
