import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §9.3 (`AOP/A9_3_Bracket.lean`) as Lean declarations

`sz` is a parameter (freyd's `sz` is a recursion on `list⁺`, which the proof never reads).
Not ported: everything over `Tree A` — rel has no recursive datatype `tree A`, only lists — `flatten_cata`, `R_eq`,
`mct_cost_alg`, `mct_g_mono`, `mct_mono`, `mct_rec`, `col_rec`, `row_rec`, the equation lemmas of
`row`/`col`/`mix`/`next`, `array_cons`, `col_cons`, `tops_rec`, `rests_eq`, `newrows_rec`, `array_apply`,
`mix_apply`, `mct_branch`, `mct_laws`, `mct_prog`, `size_eq_sz_flatten`, `run_*`; `splits_eq` (`splits` is a
structural recursion on `list⁺`, `zip` is not in the prelude). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D : Obj}

/-- `g ≜ [zero, (𝟙×sz)² opb π₁]`: the cost of a node from the cost and the size of each flattening. -/
def g (Z : A ⟶ C) (sz : A.L ⟶ D) (opb : (C × D) × (C × D) ⟶ C × D) : A + ((C × A.L) × (C × A.L)) ⟶ C :=
  [Z, (((𝟙 × sz) × (𝟙 × sz)) ≫ opb) ≫ π₁]

/-- companion (9.5) `mct-cost` (p.123), Freyd.Alg.RelSet.Bracket.gFn_inl: the first step's reason "definition of `g`;
    coproducts" at a tip, `inl g = Z`, the β-law of `[Z, _]`. -/
theorem gFnInl (Z : A ⟶ C) (sz : A.L ⟶ D) (opb : (C × D) × (C × D) ⟶ C × D) : inl ≫ g Z sz opb = Z :=
  calc inl ≫ g Z sz opb = Z := by rel_step [g, inl, junc] (Core.Rel.inl_junc Z ((((𝟙 × sz) × (𝟙 × sz)) ≫ opb) ≫ π₁))

/-- companion (9.6) `mct-g-mono` (p.124), Freyd AOP.A9_3_Bracket.mct_g_mono: `F(≤ × 𝟙) g ⊑ g ≤`, `g` monotonic in
    its two costs, at a reflexive `≤` and an `opb` monotonic in its costs. -/
theorem mctGMono (Z : A ⟶ C) (sz : A.L ⟶ D) (opb : (C × D) × (C × D) ⟶ C × D) (le : C ⟶ C)
    (hrefl : 𝟙 ≤ le) (hopb : ((le × 𝟙) × (le × 𝟙)) ≫ opb ≫ π₁ ≤ opb ≫ π₁ ≫ le) :
    (𝟙 ⊕ ((le × 𝟙) × (le × 𝟙))) ≫ g Z sz opb ≤ g Z sz opb ≫ le :=
  calc ((𝟙 ⊕ ((le × 𝟙) × (le × 𝟙))) ≫ g Z sz opb : A + ((C × A.L) × (C × A.L)) ⟶ C)
    -- (R + S) [T, U] = [R T, S U], at g's definition
    _ = [𝟙 ≫ Z, ((le × 𝟙) × (le × 𝟙)) ≫ (((𝟙 × sz) × (𝟙 × sz)) ≫ opb) ≫ π₁] := by
        rel_step [g, sumRelator] (Core.Rel.sumMap_junc 𝟙 ((le × 𝟙) × (le × 𝟙)) Z ((((𝟙 × sz) × (𝟙 × sz)) ≫ opb) ≫ π₁))
    -- × preserves composition, outer
    _ = [Z, (((le × 𝟙) ≫ (𝟙 × sz)) × ((le × 𝟙) ≫ (𝟙 × sz))) ≫ opb ≫ π₁] := by
        rel_step [prod] (Core.BiRelator.prod.map_comp (le × 𝟙) (𝟙 × sz) (le × 𝟙) (𝟙 × sz))
    -- × preserves composition, inner: (≤ × 𝟙)(𝟙 × sz) = ≤ × sz
    _ = [Z, ((le × sz) × (le × sz)) ≫ opb ≫ π₁] := by
        rel_step [prod] (Core.BiRelator.prod.map_comp le 𝟙 𝟙 sz)
    -- × preserves composition, inner, backwards: ≤ × sz = (𝟙 × sz)(≤ × 𝟙)
    _ = [Z, (((𝟙 × sz) ≫ (le × 𝟙)) × ((𝟙 × sz) ≫ (le × 𝟙))) ≫ opb ≫ π₁] := by
        rel_step [prod] (Core.BiRelator.prod.map_comp 𝟙 le sz 𝟙)
    -- × preserves composition, outer, backwards
    _ = [Z, ((𝟙 × sz) × (𝟙 × sz)) ≫ ((le × 𝟙) × (le × 𝟙)) ≫ opb ≫ π₁] := by
        rel_step [prod] (Core.BiRelator.prod.map_comp (𝟙 × sz) (le × 𝟙) (𝟙 × sz) (le × 𝟙))
    -- opb monotonic in its costs
    _ ≤ [Z, ((𝟙 × sz) × (𝟙 × sz)) ≫ opb ≫ π₁ ≫ le] := by rel_step [] hopb
    -- ≤ reflexive: Z ⊑ Z ≤
    _ ≤ [Z ≫ le, ((𝟙 × sz) × (𝟙 × sz)) ≫ opb ≫ π₁ ≫ le] := by rel_step [] hrefl
    -- [R, S] T = [R T, S T], at g's definition
    _ = g Z sz opb ≫ le := by rel_step [g, junc] (Core.Rel.junc_comp Z ((((𝟙 × sz) × (𝟙 × sz)) ≫ opb) ≫ π₁) le)

end Rel.Programs.Aop
