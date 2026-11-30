import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.Eunion
import Rel.Lang.PreludeSetify

/-! The two book laws of the cylinder on the power relator `P` (B&dM §7.4 pp.179-183), `N` the array and `P` the Egli-Milner
    relator `P(S) = (∋ S)/∋ ∩ ((∋ S°)/∋)°` of the program's definition, a set held as a strictly ascending array:

* `Tm.pEst_den`: `S S ⊑ S` gives `P(est(S)) est(S) ⊑ union est(S)`, `union = Λ(∋ ∋)`;
* `Tm.transLax_den`: `P(F(S)) trans ⊑ trans F(P(S))`, `trans = ⦇F(τ), zip F(cons setify)⦈` on the rows. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

variable {A B : Obj}

/-- The Egli-Milner relator at arrays: each member of the target has an `S`-preimage in the source, each member of the
    source an `S`-image in the target. -/
def pDen (S : Core.Rel (Obj.El A) (Obj.El B)) : Core.Rel (Obj.El (.arr A)) (Obj.El (.arr B)) :=
  fun xs ys => (∀ c ∈ ys, ∃ a ∈ xs, S a c) ∧ ∀ a ∈ xs, ∃ c ∈ ys, S a c

/-- The call of the program's `P(S) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°` (variable `k` the argument, constant `c` at objects `os`). -/
def Tm.pCall (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (S : Tm A B) : Tm (.arr A) (.arr B) :=
  .arg (.call [k] c cv os (.meet (.rdiv (.comp .id (.comp .mem (.var k))) (.comp .id .mem) .id .id)
    (.conv (.rdiv (.comp .id (.comp .mem (.conv (.comp .id (.var k))))) (.comp .id .mem) .id .id)))) S

theorem Tm.pCall_den (ρ : Val) {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (S : Tm A B) :
    (Tm.pCall k c cv os S).den ρ = pDen (S.den ρ) := by
  funext xs ys
  apply propext
  simp only [Tm.pCall, Tm.den, Tm.argDen, Val.args, Val.bind_apply, pDen]
  constructor
  · rintro ⟨h1, h2⟩
    have hA := (rdivDen_iff.1 h1).1
    have hB := (rdivDen_iff.1 h2).1
    refine ⟨fun c hc => ?_, fun a ha => ?_⟩
    · obtain ⟨_, rfl, a, ha, hS⟩ := hA c ⟨ys, rfl, hc⟩
      exact ⟨a, ha, hS⟩
    · obtain ⟨_, rfl, c, hc, _, rfl, hS⟩ := hB a ⟨xs, rfl, ha⟩
      exact ⟨c, hc, hS⟩
  · rintro ⟨hA, hB⟩
    refine ⟨rdivDen_iff.2 ⟨fun c ⟨_, hm, hc⟩ => ?_, .inr ⟨⟨xs, rfl⟩, ⟨ys, rfl⟩⟩⟩,
      rdivDen_iff.2 ⟨fun a ⟨_, hm, ha⟩ => ?_, .inr ⟨⟨ys, rfl⟩, ⟨xs, rfl⟩⟩⟩⟩
    · subst hm
      obtain ⟨a, ha, hS⟩ := hA c hc
      exact ⟨xs, rfl, a, ha, hS⟩
    · subst hm
      obtain ⟨c, hc, hS⟩ := hB a ha
      exact ⟨ys, rfl, c, hc, a, rfl, hS⟩

end Rel.Lang
