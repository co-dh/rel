module

public import Rel.Lang.Laws.HyloUP

@[expose] public section

/-! # `ℕ` as the initial algebra of `1 + X` (architecture §8 row 6′)

The non-negative `long`s, with `α = [0, succ]`, are a view of `Obj.long` as arrays are of `[nil, cons]`: no `Nat` twin
object. `natC = [0, succ]°` is defined only at `n ≥ 0`, so `c ∋ᶠ` descends `n, n−1, …, 0` and `natUP` is `hyloUP`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `F(X) = 1 + X`, the shape of `[0, succ]`. -/
abbrev natF : PF Obj true := .sum .one (.X 0) rfl

/-- The non-negative `long`s, the ones `toInt` sends into `ℕ`, as a coreflexive. -/
abbrev natN : _root_.Rel (Obj.El .long) (Obj.El .long) := 𝟙 _ ⊓ (graph Int64.toInt ∘r (graph (Nat.cast : ℕ → ℤ))°) ∘r
  (graph Int64.toInt ∘r (graph (Nat.cast : ℕ → ℤ))°)°

/-- The row `succ` (`succOn`) between non-negative `long`s: a negative `m`, null, and the wrap at `2^63 − 1` have no
    image. -/
abbrev natSucc : _root_.Rel (Obj.El .long) (Obj.El .long) := natN ∘r succOn .long ∘r natN

theorem natN_iff (a b : Obj.El .long) : natN a b ↔ a = b ∧ 0 ≤ a.toInt := by
  simp only [natN, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, Core.Rel.graph]
  refine and_congr_right fun _ => ⟨fun ⟨k, ⟨_, rfl, hk⟩, _⟩ => by omega, fun h => ?_⟩
  subst_vars
  exact ⟨b.toInt.toNat, ⟨_, rfl, (Int.toNat_of_nonneg h).symm⟩, _, rfl, (Int.toNat_of_nonneg h).symm⟩

/-- `succ` on a non-negative `long` whose successor is non-negative adds one. -/
theorem natSucc_toInt {m n : Obj.El .long} (h : natSucc m n) : 0 ≤ m.toInt ∧ n.toInt = m.toInt + 1 := by
  obtain ⟨_, ha, _, hs, hb⟩ := h
  obtain ⟨rfl, h0⟩ := (natN_iff _ _).1 ha
  obtain ⟨rfl, h1⟩ := (natN_iff _ _).1 hb
  simp only [succOn, Core.Rel.graph, Kernel.Ew.intStep] at hs
  subst hs
  refine ⟨h0, ?_⟩
  have := Int64.toInt_lt m
  split_ifs at h1 ⊢ <;> simp_all [Alg.nul, Int64.toInt_add, Int.bmod] <;> omega

/-- `[0, succ]°` on the non-negative `long`s: `0` to `inl ()`, `k + 1` to `inr k`; a negative `n` has no image. -/
abbrev natC : _root_.Rel (Obj.El .long) (natF.El (Obj.El .long)) :=
  (Core.Rel.junc (graph fun _ : Unit => (0 : Obj.El .long)) natSucc)°

/-- `c ∋ᶠ` of `ℕ`: below `m + 1` is `m`, so it is well-founded by `n.toInt.toNat`. -/
theorem natWf (n : Obj.El .long) : Acc (fun x a => ∃ s, natC a s ∧ natF.mem (Obj.El .long) s x) n := by
  induction h : n.toInt.toNat using Nat.strongRecOn generalizing n with
  | _ k ih =>
    refine Acc.intro n fun y ⟨s, hs, hy⟩ => ?_
    rcases s with u | m
    · exact (junc_inl.1 hy).elim
    · have := natSucc_toInt (junc_inr.1 hs)
      obtain rfl : m = y := junc_inr.1 hy
      exact ih _ (by omega) m rfl

/-- `⦇h⦈` on `ℕ`, `hylo([0, succ]°, h)`: the least `X = [0, succ]° F(X) h`. -/
def natDen {B : Type} (h : _root_.Rel (natF.El B) B) : _root_.Rel (Obj.El .long) B :=
  mu (hyloStep natF.relator.toMonoRelator natC h)

/-- The fold's universal property on `ℕ` (B&dM (5.12)): `X = [0, succ]° F(X) h` has the one solution `natDen h`. -/
theorem natUP {B : Type} (h : _root_.Rel (natF.El B) B) (X : _root_.Rel (Obj.El .long) B) :
    X = hyloStep natF.relator.toMonoRelator natC h X ↔ X = natDen h :=
  hyloUP _ _ _ natF.mem (fun R S s h t => natF.mapDen_local R S s h t) natWf X

end Rel.Lang
