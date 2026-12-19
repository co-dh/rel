module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # B&dM §2.6: the naturals `ℕ = μ(1 + X)` and three folds over them (`AOP/A2_6.lean`), as Lean declarations

`ℕ` is the atom `Obj.nat` with `α = [zer, suc]`. `addN(m) = ⦇m, suc⦈` (the book's `plus m`; `plus` is a builtin),
`even = ⦇tt, not⦈`, `geq = ⦇zer, 𝟙 ⊔ suc⦈` (`0 ≥ n` iff `n = 0`; `suc m ≥ n` iff `n` is `k` or `suc k` with
`m ≥ k`). The old rows `addAlg`, `evenAlg`, `geqAlg` are the fold's defining equation, the law `foldNCancel` of
`Rel/Lang/Laws/Prog.lean` at each algebra, so they are not restated; each row below is that law on one summand. -/


open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

-- companion (2.6f), p.10: the algebras `[zero, succ]`, `[m, succ]`, `[true, not]` and the folds they give

/-- The book's `zero`. -/
def zer : Obj.one ⟶ Obj.nat := {((), 0)}

/-- The book's `succ`. -/
def suc : Obj.nat ⟶ Obj.nat := succ 𝟙

/-- The book's `plus m`. -/
def addN (m : Obj.one ⟶ Obj.nat) : Obj.nat ⟶ Obj.nat := ⦇m, suc⦈

/-- q's `not` on booleans. -/
def not : Obj.atom .u1 ⟶ Obj.atom .u1 := {(false, true), (true, false)}

/-- The constant `true`, the seed of `even`. -/
def tt : Obj.one ⟶ Obj.atom .u1 := {((), true)}

/-- `even n`: `true` at `0`, negated at each `succ`. -/
def even : Obj.nat ⟶ Obj.atom .u1 := ⦇tt, not⦈

/-- `geq` relates `m` to each `n ≤ m`. -/
def geq : Obj.nat ⟶ Obj.nat := ⦇zer, 𝟙 ⊔ suc⦈

-- the book's `plus m zero = m`, `plus m (succ n) = succ (plus m n)`: `foldNCancel` on each summand of `1 + ℕ`
theorem addZer (m : Obj.one ⟶ Obj.nat) : zer ≫ addN m = m := calc
  zer ≫ addN m = inl ≫ [zer, suc] ≫ addN m := by rel_step [] (Core.Rel.inl_junc zer suc)
  _ = inl ≫ [m, addN m ≫ suc] := by rel_step [zer, suc, addN] (foldNCancel m (succ 𝟙))
  _ = m := by rel_step [] (Core.Rel.inl_junc m (addN m ≫ suc))

theorem addSuc (m : Obj.one ⟶ Obj.nat) : suc ≫ addN m = addN m ≫ suc := calc
  suc ≫ addN m = inr ≫ [zer, suc] ≫ addN m := by rel_step [] (Core.Rel.inr_junc zer suc)
  _ = inr ≫ [m, addN m ≫ suc] := by rel_step [zer, suc, addN] (foldNCancel m (succ 𝟙))
  _ = addN m ≫ suc := by rel_step [] (Core.Rel.inr_junc m (addN m ≫ suc))

-- `even zero = true`, `even (succ n) = not (even n)`
theorem evenZer : zer ≫ even = tt := calc
  zer ≫ even = inl ≫ [zer, suc] ≫ even := by rel_step [] (Core.Rel.inl_junc zer suc)
  _ = inl ≫ [tt, even ≫ not] := by rel_step [zer, suc, even] (foldNCancel tt not)
  _ = tt := by rel_step [] (Core.Rel.inl_junc tt (even ≫ not))

theorem evenSuc : suc ≫ even = even ≫ not := calc
  suc ≫ even = inr ≫ [zer, suc] ≫ even := by rel_step [] (Core.Rel.inr_junc zer suc)
  _ = inr ≫ [tt, even ≫ not] := by rel_step [zer, suc, even] (foldNCancel tt not)
  _ = even ≫ not := by rel_step [] (Core.Rel.inr_junc tt (even ≫ not))

-- `0 ≥ n` iff `n = 0`; `suc m ≥ n` iff `m ≥ k` and `n` is `k` or `suc k`
theorem geqZer : zer ≫ geq = zer := calc
  zer ≫ geq = inl ≫ [zer, suc] ≫ geq := by rel_step [] (Core.Rel.inl_junc zer suc)
  _ = inl ≫ [zer, geq ≫ (𝟙 ⊔ suc)] := by rel_step [zer, suc, geq] (foldNCancel zer (𝟙 ⊔ suc))
  _ = zer := by rel_step [] (Core.Rel.inl_junc zer (geq ≫ (𝟙 ⊔ suc)))

theorem geqSuc : suc ≫ geq = geq ≫ (𝟙 ⊔ suc) := calc
  suc ≫ geq = inr ≫ [zer, suc] ≫ geq := by rel_step [] (Core.Rel.inr_junc zer suc)
  _ = inr ≫ [zer, geq ≫ (𝟙 ⊔ suc)] := by rel_step [zer, suc, geq] (foldNCancel zer (𝟙 ⊔ suc))
  _ = geq ≫ (𝟙 ⊔ suc) := by rel_step [] (Core.Rel.inr_junc zer (geq ≫ (𝟙 ⊔ suc)))

/-- Companion (2.6g), p.11 (Freyd.Alg.Nat.nat_fold_spec): `α h = F(h) [c, f] ⟺ zero h = c ∧ succ h = h f` — `h` is
    a homomorphism from `α = [zero, succ]` to `[c, f]` exactly when `h` sends `zero` to `c` and `succ h = h f`.
    `F(h) = 𝟙 + h` and `α` are written out (`[inl, h inr]`, `[zer, suc]`), so the rows "definition of F" and
    "since α = [zero,succ]" are the statement; `juncEq` is the two cancellation rows, zero arm and succ arm. -/
theorem natFoldSpec {A : Obj} (h : Obj.nat ⟶ A) (c : Obj.one ⟶ A) (f : A ⟶ A) :
    ([zer, suc] ≫ h = [inl, h ≫ inr] ≫ [c, f]) ↔ (zer ≫ h = c ∧ suc ≫ h = h ≫ f) := calc
  ([zer, suc] ≫ h = [inl, h ≫ inr] ≫ [c, f]) ↔ ([zer, suc] ≫ h = [c, h ≫ f]) := by
    rel_step [] (Core.Rel.sumMap_junc 𝟙 h c f)
  _ ↔ ([zer ≫ h, suc ≫ h] = [c, h ≫ f]) := by rel_step [] (Core.Rel.junc_comp zer suc h)
  _ ↔ (zer ≫ h = c ∧ suc ≫ h = h ≫ f) := by rel_step [] (juncEq (zer ≫ h) c (suc ≫ h) (h ≫ f))

end Rel.Programs.Aop
