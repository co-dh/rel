module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.PreludeLeanDen
public import Rel.Lang.Laws.Tree

@[expose] public section

rel_module

/-! # Laws of freyd §9.3 (`AOP/A9_3_Bracket.lean`) as Lean declarations

`sz` is a parameter (freyd's `sz` is a recursion on `list⁺`, which the proof never reads).
Not ported: everything over `Tree A` (the tip tree `Obj.tipTree A = μ(A + X×X)`, `Rel.Lang.Laws.Tree`; its rows need
more than the tree, see GEN-E1) — `flatten_cata`, `R_eq`,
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

/-- companion (9.5) `mct-cost` (p.232), Freyd.Alg.RelSet.Bracket.gFn_inl: the first step's reason "definition of `g`;
    coproducts" at a tip, `inl g = Z`, the β-law of `[Z, _]`. -/
theorem gFnInl (Z : A ⟶ C) (sz : A.L ⟶ D) (opb : (C × D) × (C × D) ⟶ C × D) : inl ≫ g Z sz opb = Z :=
  calc inl ≫ g Z sz opb = Z := by rel_step [g] (Core.Rel.inl_junc Z ((((𝟙 × sz) × (𝟙 × sz)) ≫ opb) ≫ π₁))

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
        rel_step [] (Core.BiRelator.prod.map_comp (le × 𝟙) (𝟙 × sz) (le × 𝟙) (𝟙 × sz))
    -- × preserves composition, inner: (≤ × 𝟙)(𝟙 × sz) = ≤ × sz
    _ = [Z, ((le × sz) × (le × sz)) ≫ opb ≫ π₁] := by
        rel_step [] (Core.BiRelator.prod.map_comp le 𝟙 𝟙 sz)
    -- × preserves composition, inner, backwards: ≤ × sz = (𝟙 × sz)(≤ × 𝟙)
    _ = [Z, (((𝟙 × sz) ≫ (le × 𝟙)) × ((𝟙 × sz) ≫ (le × 𝟙))) ≫ opb ≫ π₁] := by
        rel_step [] (Core.BiRelator.prod.map_comp 𝟙 le sz 𝟙)
    -- × preserves composition, outer, backwards
    _ = [Z, ((𝟙 × sz) × (𝟙 × sz)) ≫ ((le × 𝟙) × (le × 𝟙)) ≫ opb ≫ π₁] := by
        rel_step [] (Core.BiRelator.prod.map_comp (𝟙 × sz) (le × 𝟙) (𝟙 × sz) (le × 𝟙))
    -- opb monotonic in its costs
    _ ≤ [Z, ((𝟙 × sz) × (𝟙 × sz)) ≫ opb ≫ π₁ ≫ le] := by rel_step [] hopb
    -- ≤ reflexive: Z ⊑ Z ≤
    _ ≤ [Z ≫ le, ((𝟙 × sz) × (𝟙 × sz)) ≫ opb ≫ π₁ ≫ le] := by rel_step [] hrefl
    -- [R, S] T = [R T, S T], at g's definition
    _ = g Z sz opb ≫ le := by rel_step [g] (Core.Rel.junc_comp Z ((((𝟙 × sz) × (𝟙 × sz)) ≫ opb) ≫ π₁) le)

/-- companion (9.10) `row-rec` (p.128), Freyd AOP.A9_3_Bracket.row_rec: `row = ⟨mct, tail row⟩ cons` for
    `row ≜ tails mct′`, at any `mct`. The prelude's `tails` keeps the empty suffix, so the law holds on every non-empty
    list (`dom (at 0)`), the book's `nonsingle` being its restriction. -/
theorem rowRec (mct : A.L ⟶ B) :
    (dom («at» 0) ≫ tails ≫ L mct : A.L ⟶ B.L) = dom («at» 0) ≫ ⟨mct, tail ≫ tails ≫ L mct⟩ ≫ cons :=
  calc (dom («at» 0) ≫ tails ≫ L mct : A.L ⟶ B.L)
    -- tails = ⟨𝟙, tail tails⟩ cons on a non-empty list
    _ = dom («at» 0) ≫ ⟨𝟙, tail ≫ tails⟩ ≫ cons ≫ L mct := by rel_step [] (tailsUnfold (A := A))
    -- cons natural: cons mct′ = (mct × mct′) cons
    _ = dom («at» 0) ≫ ⟨𝟙, tail ≫ tails⟩ ≫ (mct × L mct) ≫ cons := by rel_step [] (consNat mct)
    -- ⟨R, S⟩(mct × V) = ⟨R mct, S V⟩
    _ = dom («at» 0) ≫ ⟨mct, tail ≫ tails ≫ L mct⟩ ≫ cons := by
        rel_step [] (Core.Rel.rpair_rprodMap 𝟙 (tail ≫ tails) mct (L mct))

section Tree
open Rel.Lang

/-- companion mct-defn, freyd AOP.A9_3_Bracket.flatten (p.232): `flatten ≜ ⦇[wrap, cat]⦈ : tree A ⟶ L A` on the tip tree,
    a list's `wrap` being `⟨nil, 𝟙⟩ snoc` (`τ` is the singleton set). -/
def flatten : A.tipTree ⟶ A.L := (PF.initial (tipF A)).fold [⟨nil, 𝟙⟩ ≫ snoc, cat]

/-- companion mct-defn (p.232): `⟨cost, size⟩ ≜ ⦇[opt, opb]⦈`, cost tupled with size because cost alone is no fold. -/
def costSize (opt : A ⟶ C × D) (opb : (C × D) × (C × D) ⟶ C × D) : A.tipTree ⟶ C × D :=
  (PF.initial (tipF A)).fold [opt, opb]

/-- `flatten sz = size` (companion (9.5) step 2, p.232): both are the fold of `[st, sb]`, by fusion twice; `sz` a
    homomorphism from `[wrap, cat]` to `[st, sb]` is where `sb` associative enters (freyd `sz_cat`). -/
theorem flattenSz (st : A ⟶ D) (sb : D × D ⟶ D) (sz : A.L ⟶ D) (opt : A ⟶ C × D) (opb : (C × D) × (C × D) ⟶ C × D)
    (hsz : [⟨nil, 𝟙⟩ ≫ snoc, cat] ≫ sz = (tipF A).relator.map sz ≫ [st, sb])
    (hopb : [opt, opb] ≫ π₂ = (tipF A).relator.map π₂ ≫ [st, sb]) :
    flatten ≫ sz = costSize opt opb ≫ π₂ :=
  calc flatten ≫ sz
    -- fusion: `[wrap, cat] sz = F(sz) [st, sb]`
    _ = (PF.initial (tipF A)).fold [st, sb] := by
        rel_step [flatten] (Core.InitialAlgebra.fold_fusion (PF.initial (tipF A)) _ _ sz hsz)
    -- fusion: `[opt, opb] π₂ = F(π₂) [st, sb]`
    _ = costSize opt opb ≫ π₂ := by
        rel_step [costSize] (Core.InitialAlgebra.fold_fusion (PF.initial (tipF A)) _ _ π₂ hopb)

/-- `⟨cost, flatten⟩` (companion (9.5), p.232): what `g` reads of a subtree. -/
def costFlat (opt : A ⟶ C × D) (opb : (C × D) × (C × D) ⟶ C × D) : A.tipTree ⟶ C × A.L :=
  ⟨costSize opt opb ≫ π₁, flatten⟩

/-- companion (9.5) `mct-cost` (p.232), freyd AOP.A9_3_Bracket.mct_cost_alg: `(𝟙 + ⟨cost, flatten⟩²) g = [tip, bin] cost`,
    the cost of a node reads only the cost and the flattening of its subtrees; `opt = ⟨zero, st⟩`, `cost = ⟨cost, size⟩ π₁`.
    Premises: `st` entire, the algebra simple (`fold_simple`, B&dM Cor 6.2), `sz` and the size half of `opb` as in
    `flattenSz`. -/
theorem mctCost (Z : A ⟶ C) (st : A ⟶ D) (opt : A ⟶ C × D) (sb : D × D ⟶ D) (sz : A.L ⟶ D)
    (opb : (C × D) × (C × D) ⟶ C × D) (hopt : ⟨Z, st⟩ = opt) (hst : 𝟙 ≤ st ≫ st°)
    (hS : [opt, opb]° ≫ [opt, opb] ≤ 𝟙)
    (hsz : [⟨nil, 𝟙⟩ ≫ snoc, cat] ≫ sz = (tipF A).relator.map sz ≫ [st, sb])
    (hopb : [opt, opb] ≫ π₂ = (tipF A).relator.map π₂ ≫ [st, sb]) :
    ((𝟙 ⊕ (costFlat opt opb × costFlat opt opb)) ≫ g Z sz opb : A + (A.tipTree × A.tipTree) ⟶ C) =
      [tip, bin] ≫ costSize opt opb ≫ π₁ :=
  calc ((𝟙 ⊕ (costFlat opt opb × costFlat opt opb)) ≫ g Z sz opb : A + (A.tipTree × A.tipTree) ⟶ C)
    -- definition of `g`; coproducts: `(R + S) [T, U] = [R T, S U]`
    _ = [Z, (costFlat opt opb × costFlat opt opb) ≫ ((𝟙 × sz) × (𝟙 × sz)) ≫ opb ≫ π₁] := by
        rel_step [g, sumRelator] (Core.Rel.sumMap_junc 𝟙 ((costFlat opt opb) × (costFlat opt opb)) Z (((𝟙 × sz) × (𝟙 × sz)) ≫ opb ≫ π₁))
    -- products: `×` keeps composition
    _ = [Z, ((costFlat opt opb ≫ (𝟙 × sz)) × (costFlat opt opb ≫ (𝟙 × sz))) ≫ opb ≫ π₁] := by
        rel_step [] (Core.BiRelator.map_comp Core.BiRelator.prod (costFlat opt opb) (𝟙 × sz) (costFlat opt opb) (𝟙 × sz))
    -- products: `⟨R, S⟩ (T × U) = ⟨R T, S U⟩`
    _ = [Z, (⟨costSize opt opb ≫ π₁, flatten ≫ sz⟩ × ⟨costSize opt opb ≫ π₁, flatten ≫ sz⟩) ≫ opb ≫ π₁] := by
        rel_step [costFlat] (Core.Rel.rpair_rprodMap (costSize opt opb ≫ π₁) flatten 𝟙 sz)
    -- `flatten sz = size`, since `sb` is associative
    _ = [Z, (⟨costSize opt opb ≫ π₁, costSize opt opb ≫ π₂⟩ × ⟨costSize opt opb ≫ π₁, costSize opt opb ≫ π₂⟩) ≫
          opb ≫ π₁] := by
        rel_step [] (flattenSz st sb sz opt opb hsz hopb)
    -- `⟨cost, size⟩ ≜ ⦇[opt, opb]⦈`, a simple fold entering the pair
    _ = [Z, ((costSize opt opb ≫ ⟨π₁, π₂⟩) × (costSize opt opb ≫ ⟨π₁, π₂⟩)) ≫ opb ≫ π₁] := by
        rel_step [] (Core.Rel.simple_comp_rpair (Core.InitialAlgebra.fold_simple (PF.initial (tipF A)) (PF.membership (tipF A)) hS) π₁ π₂)
    -- `⟨π₁, π₂⟩ = 𝟙`
    _ = [Z, (costSize opt opb × costSize opt opb) ≫ opb ≫ π₁] := by
        rel_step [] (pairFstSnd (A := C) (B := D))
    -- coproducts: `inr [opt, opb] = opb`
    _ = [Z, (costSize opt opb × costSize opt opb) ≫ inr ≫ [opt, opb] ≫ π₁] := by
        rel_step [] (Core.Rel.inr_junc opt opb)
    -- at a node `bin ⟨cost, size⟩ = ⟨cost, size⟩² opb` (cancellation)
    _ = [Z, bin ≫ costSize opt opb ≫ π₁] := by
        rel_step [costSize] (binFold [opt, opb])
    -- `tip cost = zero`: `⟨zero, st⟩ π₁ = zero`, `st` entire
    _ = [⟨Z, st⟩ ≫ π₁, bin ≫ costSize opt opb ≫ π₁] := by
        rel_step [] (Core.Rel.rpair_fst (R := Z) hst)
    -- `opt = ⟨zero, st⟩`
    _ = [opt ≫ π₁, bin ≫ costSize opt opb ≫ π₁] := by rel_step [] hopt
    -- coproducts: `inl [opt, opb] = opt`
    _ = [inl ≫ [opt, opb] ≫ π₁, bin ≫ costSize opt opb ≫ π₁] := by
        rel_step [] (Core.Rel.inl_junc opt opb)
    -- at a tip `tip ⟨cost, size⟩ = opt` (cancellation)
    _ = [tip ≫ costSize opt opb ≫ π₁, bin ≫ costSize opt opb ≫ π₁] := by
        rel_step [costSize] (tipFold [opt, opb])
    -- coproducts: `[tip cost, bin cost] = [tip, bin] cost`
    _ = [tip, bin] ≫ costSize opt opb ≫ π₁ := by
        rel_step [] (Core.Rel.junc_comp tip bin (costSize opt opb ≫ π₁))

end Tree

end Rel.Programs.Aop
