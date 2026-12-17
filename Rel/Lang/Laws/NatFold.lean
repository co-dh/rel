module

public import Rel.Core.Initial
public import Rel.Lang.Laws.Relator

@[expose] public section

/-! # `ℕ` as the initial algebra of `1 + X` (architecture §8 row 6′)

`Obj.nat`, whose carrier is Lean's `Nat`, with `α = [0, succ]`; `natC = [0, succ]°` sends `m + 1` to `m`, so `c ∋ᶠ`
descends `n, n−1, …, 0` and `natUP` is Theorem 6.3 (a). -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc
open Rel.Core (hyloStep)

/-- `F(X) = 1 + X`, the shape of `[0, succ]`. -/
abbrev natF : PF Obj true := .sum .one (.X 0) rfl

/-- `[0, succ]°`: `0` to `inl ()`, `m + 1` to `inr m`. -/
abbrev natC : _root_.Rel (Obj.El .nat) (natF.El (Obj.El .nat)) :=
  (Core.Rel.junc (graph fun _ : Unit => (0 : Nat)) (graph Nat.succ))°

/-- `c ∋ᶠ` of `ℕ`: below `m + 1` is `m`, so it is well-founded by `n` itself. -/
theorem natWf (n : Nat) : Acc (fun x a => ∃ s, natC a s ∧ natF.mem (Obj.El .nat) s x) n := by
  induction n using Nat.strongRecOn with
  | _ k ih =>
    refine Acc.intro k fun y ⟨s, hs, hy⟩ => ?_
    rcases s with u | m
    · exact (junc_inl.1 hy).elim
    · obtain rfl : m = y := junc_inr.1 hy
      have hk := junc_inr.1 hs
      simp only [graph] at hk
      exact ih m (by first | (change Nat.succ m = k at hk; omega) | (change k = Nat.succ m at hk; omega))

/-- `⦇h⦈` on `ℕ`, `hylo([0, succ]°, h)`: the least `X = [0, succ]° F(X) h`. -/
def natDen {B : Type} (h : _root_.Rel (natF.El B) B) : _root_.Rel (Obj.El .nat) B :=
  mu (hyloStep natF.relator.toMonoRelator natC h)

/-- The fold's universal property on `ℕ` (B&dM (5.12)): `X = [0, succ]° F(X) h` has the one solution `natDen h`. -/
theorem natUP {B : Type} (h : _root_.Rel (natF.El B) B) (X : _root_.Rel (Obj.El .nat) B) :
    X = hyloStep natF.relator.toMonoRelator natC h X ↔ X = natDen h :=
  ⟨fun hX => Rel.Core.thm63_unique natF.membership _ (Rel.Core.inductive_of_acc natWf) hX
    (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm, fun e => e ▸ (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm⟩

/-- `natDen h` pointwise: `0 ↦ h(inl ())`, `m + 1 ↦ h(inr c)` where `m ↦ c`. -/
theorem natDen_iff {B : Type} (h : _root_.Rel (natF.El B) B) (n : Nat) (w : B) :
    natDen h n w ↔ (n = 0 ∧ h (.inl ()) w) ∨ ∃ m, n = m + 1 ∧ ∃ c, natDen h m c ∧ h (.inr c) w := by
  have hm : ∀ (X : _root_.Rel Nat B) s t, natF.relator.toMonoRelator.map X s t ↔ Sum.LiftRel (@Eq Unit) X s t :=
    fun _ _ _ => Iff.rfl
  conv_lhs => rw [(natUP h (natDen h)).2 rfl]
  have hc : ∀ s, natC n s ↔ Core.Rel.junc (graph fun _ : Unit => (0 : Nat)) (graph Nat.succ) s n := fun _ => Iff.rfl
  simp only [hyloStep, Relation.Comp, hm, hc]
  constructor
  · rintro ⟨s, hs, t, hst, hw⟩
    cases hst with
    | inl e => cases e; have e := junc_inl.1 hs; simp only [graph] at e; exact .inl ⟨by omega, hw⟩
    | inr hX => have e := junc_inr.1 hs; simp only [graph] at e; exact .inr ⟨_, by omega, _, hX, hw⟩
  · rintro (⟨rfl, hw⟩ | ⟨m, rfl, c, hc, hw⟩)
    · exact ⟨.inl (), junc_inl.2 rfl, _, .inl rfl, hw⟩
    · exact ⟨.inr m, junc_inr.2 rfl, _, .inr hc, hw⟩

end Rel.Lang
