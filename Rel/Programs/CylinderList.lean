import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.Vec

rel_module

/-! # The cylinder of B&dM §7.4 p.180–183 (`rel_program cylinderList`), on `N` and `L⁺`, as Lean declarations

A row of the cylinder is an `n`-tuple of squares (`A.N n`, B&dM's `N A`); the input is a non-empty list of rows
(`L⁺`), and a path is a non-empty list of squares. `generate` is B&dM's `F(𝟙, moves trans N(union)) zip N(cp P(α))`:
every path one row longer, a set per square; `paths` unions them. The greedy `Q` keeps the cheapest path per square
(`N(min R)` with `min R = elems est R`). `fusion` is p.182–183's derivation, `cylLaws` its conclusion: the cheapest of
the greedy paths is a cheapest of all paths.

`F(𝟙, X)` is written `[inl, (𝟙 × X) ≫ inr]`, the map of the section relator `sectRelator`; `moves` `trans`
`setifyN` are the `Core.laxNat` instances `movesT` `transT` `setifyT` of `Rel.Lang.Laws.Vec`. The list program on `L` stays in `Rel.Programs.Cylinder`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.ListFix
open Core.Rel (comp_mono junc_mono)
open Core.BiRelator (map_mono)
open Core.BiRelator renaming prod → biProd

namespace Rel.Programs.CylinderList

variable {A B : Obj} {n : ℕ}

/-- B&dM p.182: every path one row longer, a set of them per square of the new row -/
def generate : Obj.F (A.N n) (A.L⁺.P.N n) ⟶ A.L⁺.P.N n :=
  [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α)

/-- every path down the rows -/
def paths : (A.N n).L⁺ ⟶ A.L⁺.P := ⦇generate⦈ ≫ setifyN ≫ union

/-- B&dM p.182: the greedy step, the cheapest path per square (`min R = est R`) -/
def Q (R : A.L⁺ ⟶ A.L⁺) : Obj.F (A.N n) (A.L⁺.N n) ⟶ A.L⁺.N n :=
  [inl, (𝟙 × (moves ≫ trans ≫ N (est R))) ≫ inr] ≫ zipF ≫ N Row.α

/-- the union premise of `cylLaws`: `estConcat` read on sets, for `R` transitive -/
theorem unionEst (R : B ⟶ B) (h2 : R ≫ R ≤ R) :
    L (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) ≤ (setify ≫ union) ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) :=
  calc L (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) ≤ Λ ∋ ≫ P (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := mapEstSetify
    _ ≤ Λ ∋ ≫ Λ (elems ≫ ∋ ≫ elems ≫ ∋) ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := comp_mono le_rfl (pEst h2)
    _ = (setify ≫ union) ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [setify, union] rfl

/-- B&dM p.182–183, the fusion condition, read from `Q` up to `generate` (the book goes the other way: (7.13),
    naturality of zip, functors, distribution over union (7.11), naturality of trans, naturality of moves), for `α`
    monotone on `R` and `R` transitive. -/
theorem fusion (R : A.L⁺ ⟶ A.L⁺) (h1 : [inl, (𝟙 × R) ≫ inr] ≫ Row.α ≤ Row.α ≫ R) (h2 : R ≫ R ≤ R) :
    ([inl, (𝟙 × N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] : Obj.F (A.N n) (A.L⁺.P.N n) ⟶ Obj.F (A.N n) (A.L⁺.N n)) ≫
      Q R ≤ generate ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) :=
  calc [inl, (𝟙 × N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] ≫ Q R
        = [inl, (𝟙 × N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] ≫ [inl, (𝟙 × (moves ≫ trans ≫ N (est R))) ≫ inr] ≫
            zipF ≫ N Row.α := by rel_step [Q] rfl
    _ = [inl, (𝟙 × N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] ≫
          [inl, (𝟙 × (moves ≫ trans ≫ N (elems ≫ Row.est (dom (π₁ ≫ R ⊓ π₂))))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] (estSet R)
    _ = [inl, (𝟙 × N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] ≫ [inl, (𝟙 × (moves ≫ trans ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫
            zipF ≫ N Row.α := by rel_step [] (Row.est_cor R)
    -- functors
    _ = [inl, (𝟙 × (N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ moves ≫ trans ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [sectRelator]
        (Core.Relator.map_comp (sectRelator (A.N n)) (N (n := n) (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))
          (moves ≫ trans ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))))
    _ = [inl, (𝟙 × ((N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ moves) ≫ trans ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] rfl
    -- naturality of moves
    _ ≤ [inl, (𝟙 × ((moves ≫ P (N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ trans ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α :=
      comp_mono (junc_mono le_rfl (comp_mono (map_mono biProd le_rfl (comp_mono (movesLax (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) le_rfl))
        le_rfl)) le_rfl
    _ = [inl, (𝟙 × (moves ≫ P (N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ trans ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] rfl
    -- naturality of trans: the lax naturality of `transT` whiskered by `moves` and `N(min R)`
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N (P (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α :=
      comp_mono (junc_mono le_rfl (comp_mono (map_mono biProd le_rfl
        (Core.laxNat_whisker (transT n) moves (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) (N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))))) le_rfl)) le_rfl
    -- functors
    _ = [inl, (𝟙 × (moves ≫ trans ≫ N (P (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) (P (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))
    -- distribution over union (7.11)
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N (union ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α :=
      comp_mono (junc_mono le_rfl (comp_mono (map_mono biProd le_rfl
        (comp_mono le_rfl (comp_mono le_rfl (Core.MonoRelator.map_mono (Core.Relator.toMonoRelator (vecRelator n)) (pEst h2))))) le_rfl)) le_rfl
    -- functors
    _ = [inl, (𝟙 × ((moves ≫ trans ≫ N union) ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) union (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))
    _ = [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ [inl, (𝟙 × N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] ≫ zipF ≫
          N Row.α := by
      rel_step [sectRelator]
        (Core.Relator.map_comp (sectRelator (A.N n)) (moves ≫ trans ≫ N (n := n) union) (N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))))
    -- naturality of zip: the lax naturality of `zipFT` whiskered by `F(𝟙, moves trans N(union))` and `N(α)`
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫ N [inl, (𝟙 × (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] ≫
          N Row.α :=
      Core.laxNat_whisker (zipFT A n) [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) (N Row.α)
    -- functors
    _ = [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫
          N ([inl, (𝟙 × (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] ≫ Row.α) := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) [inl, (𝟙 × (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ inr] Row.α)
    -- (7.13)
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) :=
      comp_mono le_rfl (comp_mono le_rfl (Core.MonoRelator.map_mono (Core.Relator.toMonoRelator (vecRelator n)) (alpha713 h1)))
    -- functors
    _ = [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α) ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) (cp ≫ P Row.α) (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))
    _ = generate ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) := by rel_step [generate] rfl

/-- B&dM p.182 `cyl_laws`: the cheapest of the greedy paths is a cheapest of all paths. -/
theorem cylLaws (R : A.L⁺ ⟶ A.L⁺) (h1 : [inl, (𝟙 × R) ≫ inr] ≫ Row.α ≤ Row.α ≫ R) (h2 : R ≫ R ≤ R) :
    (⦇Q R⦈ : (A.N n).L⁺ ⟶ _) ≫ toListN ≫ setify ≫ est R ≤ paths ≫ est R :=
  calc (⦇Q R⦈ : (A.N n).L⁺ ⟶ _) ≫ toListN ≫ setify ≫ est R
        = (⦇Q R⦈ : (A.N n).L⁺ ⟶ _) ≫ toListN ≫ Row.est (dom (π₁ ≫ R ⊓ π₂)) := by rel_step [] (estList R)
    _ = (⦇Q R⦈ : (A.N n).L⁺ ⟶ _) ≫ toListN ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [] (Row.est_cor R)
    _ ≤ (⦇generate⦈ ≫ N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ toListN ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := comp_mono (foldLax (Q R) generate (N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) (fusion R h1 h2)) le_rfl
    _ = ⦇generate⦈ ≫ (N (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ toListN) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [] rfl
    _ = ⦇generate⦈ ≫ (toListN ≫ L (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [N] (toListNNat (n := n) (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))
    _ = ⦇generate⦈ ≫ toListN ≫ L (elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [] rfl
    _ ≤ ⦇generate⦈ ≫ toListN ≫ (setify ≫ union) ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := comp_mono le_rfl (comp_mono le_rfl (unionEst R h2))
    _ = paths ≫ elems ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [paths, setifyN] rfl
    _ = paths ≫ elems ≫ Row.est (dom (π₁ ≫ R ⊓ π₂)) := by rel_step [] (Row.est_cor R)
    _ = paths ≫ est R := by rel_step [] (estSet R)

end Rel.Programs.CylinderList
