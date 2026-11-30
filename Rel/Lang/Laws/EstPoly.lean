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

/-- **`pEst`**: with `TQ` transitive, a member `b` of a `TQ`-extreme `ys` of the extremes of each `xs ∈ xss` is `TQ`-below
    every `c` of the union `z` of `xss`: `c` is in some `xs`, whose extreme `y ∈ ys` is `TQ`-below `c` and `b` is below `y`. -/
theorem pEst_den (TQ : Core.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B)))
    (htr : ∀ b c d, TQ (b, c) (b, c) → TQ (c, d) (c, d) → TQ (b, d) (b, d)) :
    pDen (estDen TQ) ≫ estDen TQ ⊑ lamDen (memDen ≫ memDen) ≫ estDen TQ := by
  refine Core.Rel.le_iff.2 ?_
  rintro xss b ⟨ys, ⟨hP1, hP2⟩, hb⟩
  obtain ⟨hby, hbmax⟩ := (estDen_iff' TQ ys b).1 hb
  obtain ⟨z, hz⟩ := lamDen_total (memDen ≫ memDen) xss xss.flatten
    (fun c ⟨xs, hxs, hc⟩ => List.mem_flatten.2 ⟨xs, hxs, hc⟩) (fun b c _ _ h => Obj.key_inj B b c h)
  obtain ⟨-, hzm⟩ := (lamDen_iff _ xss z).1 hz
  refine ⟨z, hz, (estDen_iff' _ _ _).2 ⟨?_, fun c hc hcb => ?_⟩⟩
  · obtain ⟨xs, hxs, hest⟩ := hP1 b hby
    exact (hzm b).2 ⟨xs, hxs, ((estDen_iff' _ _ _).1 hest).1⟩
  · obtain ⟨xs, hxs, hcx⟩ := (hzm c).1 hc
    obtain ⟨y, hy, hest⟩ := hP2 xs hxs
    obtain ⟨-, hymax⟩ := (estDen_iff' _ _ _).1 hest
    by_cases hcy : c = y
    · subst hcy; exact hbmax c hy hcb
    · by_cases hyb : y = b
      · subst hyb; exact hymax c hcx hcy
      · exact htr b y c (hbmax y hy hyb) (hymax c hcx hcy)

/-- `pEst` as the program elaborates it, `S` the variable `0` with `S S ⊑ S`: `P(est(S)) est(S) ⊑ union est(S)`. -/
theorem Tm.pEst_den {B : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val)
    (h : Core.Rel.le (Tm.den ρ ((Tm.var 0 : Tm B B).comp (Tm.var 0))) (Tm.den ρ (Tm.var 0 : Tm B B))) :
    Core.Rel.le
      (Tm.den ρ ((Tm.pCall k c cv os (Tm.est (pairTest (Tm.var 0 : Tm B B)))).comp (Tm.est (pairTest (Tm.var 0 : Tm B B)))))
      (Tm.den ρ ((Tm.lam (.comp .mem .mem) : Tm (.arr (.arr B)) (.arr B)).comp (Tm.est (pairTest (Tm.var 0 : Tm B B))))) := by
  have htr : ∀ b c d, (pairTest (Tm.var 0 : Tm B B)).den ρ (b, c) (b, c) →
      (pairTest (Tm.var 0 : Tm B B)).den ρ (c, d) (c, d) → (pairTest (Tm.var 0 : Tm B B)).den ρ (b, d) (b, d) :=
    fun b c d h1 h2 => (Tm.pairTest_den ρ _ b d).2 (Core.Rel.le_iff.1 h b d
      ⟨c, (Tm.pairTest_den ρ _ b c).1 h1, (Tm.pairTest_den ρ _ c d).1 h2⟩)
  have key := Rel.Lang.pEst_den ((pairTest (Tm.var 0 : Tm B B)).den ρ) htr
  simp only [Tm.den, Tm.pCall_den, Tm.est_den]
  exact key

end Rel.Lang
