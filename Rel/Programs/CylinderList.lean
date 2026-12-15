import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.Vec

rel_module

/-! # The cylinder of B&dM §7.4 p.180–183 (`rel_program cylinderList`), on `N` and `L⁺`, as Lean declarations

A row of the cylinder is an `n`-tuple of squares (`A.vec n`, B&dM's `N A`); the input is a non-empty list of rows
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
def generate : Obj.F (A.vec n) (A.nonEmpty.P.vec n) ⟶ A.nonEmpty.P.vec n :=
  [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α)

/-- every path down the rows -/
def paths : (A.vec n).nonEmpty ⟶ A.nonEmpty.P := ⦇generate⦈ ≫ setifyN ≫ union

/-- B&dM p.182: the greedy step, the cheapest path per square (`min R = elems est R`) -/
def Q (R : A.nonEmpty ⟶ A.nonEmpty) : Obj.F (A.vec n) (A.nonEmpty.vec n) ⟶ A.nonEmpty.vec n :=
  [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α

/-- the union premise of `cylLaws`: `estConcat` read on sets, for `R` transitive -/
theorem unionEst (R : B ⟶ B) (h2 : R ≫ R ≤ R) :
    L (elems ≫ est R) ≫ est R ≤ (setify ≫ union) ≫ elems ≫ est R :=
  calc L (elems ≫ est R) ≫ est R ≤ Λ ∋ ≫ P (elems ≫ est R) ≫ elems ≫ est R := mapEstSetify
    _ ≤ Λ ∋ ≫ Λ (elems ≫ ∋ ≫ elems ≫ ∋) ≫ elems ≫ est R := comp_mono le_rfl (pEst h2)
    _ = (setify ≫ union) ≫ elems ≫ est R := by rel_step [setify, union] rfl

/-- B&dM p.182–183, the fusion condition, read from `Q` up to `generate` (the book goes the other way: (7.13),
    naturality of zip, functors, distribution over union (7.11), naturality of trans, naturality of moves), for `α`
    monotone on `R` and `R` transitive. -/
theorem fusion (R : A.nonEmpty ⟶ A.nonEmpty) (h1 : [inl, (𝟙 × R) ≫ inr] ≫ Row.α ≤ Row.α ≫ R) (h2 : R ≫ R ≤ R) :
    ([inl, (𝟙 × N (elems ≫ est R)) ≫ inr] : Obj.F (A.vec n) (A.nonEmpty.P.vec n) ⟶ Obj.F (A.vec n) (A.nonEmpty.vec n)) ≫
      Q R ≤ generate ≫ N (elems ≫ est R) :=
  calc [inl, (𝟙 × N (elems ≫ est R)) ≫ inr] ≫ Q R
        = [inl, (𝟙 × N (elems ≫ est R)) ≫ inr] ≫ [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N (elems ≫ est R))) ≫ inr] ≫
            zipF ≫ N Row.α := by rel_step [Q] rfl
    -- functors
    _ = [inl, (𝟙 × (N (elems ≫ est R) ≫ moves ≫ Prelude.trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [sectRelator]
        (Core.Relator.map_comp (sectRelator (A.vec n)) (N (n := n) (elems ≫ est R))
          (moves ≫ Prelude.trans ≫ N (elems ≫ est R)))
    _ = [inl, (𝟙 × ((N (elems ≫ est R) ≫ moves) ≫ Prelude.trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] rfl
    -- naturality of moves
    _ ≤ [inl, (𝟙 × ((moves ≫ P (N (elems ≫ est R))) ≫ Prelude.trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α :=
      comp_mono (junc_mono le_rfl (comp_mono (map_mono biProd le_rfl (comp_mono (movesLax (elems ≫ est R)) le_rfl))
        le_rfl)) le_rfl
    _ = [inl, (𝟙 × (moves ≫ P (N (elems ≫ est R)) ≫ Prelude.trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] rfl
    -- naturality of trans: the lax naturality of `transT` whiskered by `moves` and `N(min R)`
    _ ≤ [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N (P (elems ≫ est R)) ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α :=
      comp_mono (junc_mono le_rfl (comp_mono (map_mono biProd le_rfl
        (Core.laxNat_whisker (transT n) moves (elems ≫ est R) (N (elems ≫ est R)))) le_rfl)) le_rfl
    -- functors
    _ = [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N (P (elems ≫ est R) ≫ elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) (P (elems ≫ est R)) (elems ≫ est R))
    -- distribution over union (7.11)
    _ ≤ [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N (union ≫ elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α :=
      comp_mono (junc_mono le_rfl (comp_mono (map_mono biProd le_rfl
        (comp_mono le_rfl (comp_mono le_rfl (Core.MonoRelator.map_mono (Core.Relator.toMonoRelator (vecRelator n)) (pEst h2))))) le_rfl)) le_rfl
    -- functors
    _ = [inl, (𝟙 × ((moves ≫ Prelude.trans ≫ N union) ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) union (elems ≫ est R))
    _ = [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N union)) ≫ inr] ≫ [inl, (𝟙 × N (elems ≫ est R)) ≫ inr] ≫ zipF ≫
          N Row.α := by
      rel_step [sectRelator]
        (Core.Relator.map_comp (sectRelator (A.vec n)) (moves ≫ Prelude.trans ≫ N (n := n) union) (N (elems ≫ est R)))
    -- naturality of zip: the lax naturality of `zipFT` whiskered by `F(𝟙, moves trans N(union))` and `N(α)`
    _ ≤ [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N union)) ≫ inr] ≫ zipF ≫ N [inl, (𝟙 × (elems ≫ est R)) ≫ inr] ≫
          N Row.α :=
      Core.laxNat_whisker (zipFT A n) [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N union)) ≫ inr] (elems ≫ est R) (N Row.α)
    -- functors
    _ = [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N union)) ≫ inr] ≫ zipF ≫
          N ([inl, (𝟙 × (elems ≫ est R)) ≫ inr] ≫ Row.α) := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) [inl, (𝟙 × (elems ≫ est R)) ≫ inr] Row.α)
    -- (7.13)
    _ ≤ [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α ≫ elems ≫ est R) :=
      comp_mono le_rfl (comp_mono le_rfl (Core.MonoRelator.map_mono (Core.Relator.toMonoRelator (vecRelator n)) (alpha713 h1)))
    -- functors
    _ = [inl, (𝟙 × (moves ≫ Prelude.trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α) ≫ N (elems ≫ est R) := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) (cp ≫ P Row.α) (elems ≫ est R))
    _ = generate ≫ N (elems ≫ est R) := by rel_step [generate] rfl

/-- B&dM p.182 `cyl_laws`: the cheapest of the greedy paths is a cheapest of all paths. -/
theorem cylLaws (R : A.nonEmpty ⟶ A.nonEmpty) (h1 : [inl, (𝟙 × R) ≫ inr] ≫ Row.α ≤ Row.α ≫ R) (h2 : R ≫ R ≤ R) :
    (⦇Q R⦈ : (A.vec n).nonEmpty ⟶ _) ≫ toListN ≫ est R ≤ paths ≫ elems ≫ est R :=
  calc (⦇Q R⦈ : (A.vec n).nonEmpty ⟶ _) ≫ toListN ≫ est R
        ≤ (⦇generate⦈ ≫ N (elems ≫ est R)) ≫ toListN ≫ est R := comp_mono (foldLax (Q R) generate (N (elems ≫ est R)) (fusion R h1 h2)) le_rfl
    _ = ⦇generate⦈ ≫ (N (elems ≫ est R) ≫ toListN) ≫ est R := by rel_step [] rfl
    _ = ⦇generate⦈ ≫ (toListN ≫ L (elems ≫ est R)) ≫ est R := by rel_step [N] (toListNNat (n := n) (elems ≫ est R))
    _ = ⦇generate⦈ ≫ toListN ≫ L (elems ≫ est R) ≫ est R := by rel_step [] rfl
    _ ≤ ⦇generate⦈ ≫ toListN ≫ (setify ≫ union) ≫ elems ≫ est R := comp_mono le_rfl (comp_mono le_rfl (unionEst R h2))
    _ = paths ≫ elems ≫ est R := by rel_step [paths, setifyN] rfl

end Rel.Programs.CylinderList
