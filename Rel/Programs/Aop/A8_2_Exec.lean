import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Executable paths in a layered network, B&dM §8.2d (`AOP/A8_2_Exec.lean`), in Rel

`relCata_F_eps_eq_nelist` is `lplusEpsFold`: `L⁺(∋)` is the fold of `F(∋, 𝟙) α` over `listPlus` (`F(A, X) = A + A × X`).
The executable code (`minPath`, `cpl`, `pathsExec`, `mcp`) is Lean host code, not a Rel statement. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- companion §8.2 `relCata_F_eps_eq_nelist` (p.196, B&dM p.196): `L⁺(∋) = ⦇F(∋, 𝟙) α⦈`, the fold over the initial
    algebra of `F(A, X) = A + A × X` (`⦇ ⦈` is `listPlus`'s fold, `Prog.foldInitial`) that takes one vertex out of each
    layer: `L⁺` is the type functor of that fold (`lplusTypeFunctor`) at `R = ∋`. -/
theorem lplusEpsFold : (lplus (elems (A := A) ≫ ∋) : A.P.L⁺ ⟶ A.L⁺) = ⦇[(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α⦈ :=
  calc (lplus (elems (A := A) ≫ ∋) : A.P.L⁺ ⟶ A.L⁺) = ⦇[(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α⦈ := by
        rel_step [lplus] (lplusTypeFunctor (elems (A := A) ≫ ∋))

/-- The paths through finite layers are finitely many: `Λ⦇F(∋, 𝟙) α⦈` is entire, `⦇F(∋, 𝟙) α⦈` being `L⁺(∋)`
    (`lplusEpsFold`), which keeps `Λ(∋)` entire (`lamLplusDom`); the premise Corollary 8.1 reads in the set model free. -/
theorem lplusEpsDom : dom (Λ ⦇[(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α⦈) = 𝟙 :=
  calc dom (Λ ⦇[(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α⦈) = dom (Λ (lplus (elems (A := A) ≫ ∋))) := by rel_step [] (lplusEpsFold (A := A))
    _ = 𝟙 := by rel_step [lplus] (lamLplusDom (lamSetMemDom (A := A)))

/-- companion §8.2 `thinning_paths` (path-laws, p.198, B&dM p.198): a cheapest path through the layers, as a fold that
    keeps the `Q`-thinned set of paths at each layer, `⦇Λ(F(𝟙, ∋) F(∋, 𝟙) α) thin(Q)⦈ est(R) ⊑ Λ(L⁺(∋)) est(R)`. Two
    steps: Corollary 8.1 at `L⁺` (`Prog.lamThin`, `F(∋, 𝟙) α` monotonic on `Q` the path-mono premise `hS`), then
    `L⁺(∋)` as that fold (`lplusEpsFold`). `Q`, `R` are parameters (the book's cost orders read host `Int`). -/
theorem thinningPaths {Q R : A.L⁺ ⟶ A.L⁺} (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQR : Q ≤ R) (hR : R ≫ R ≤ R)
    (hS : [inl, (𝟙 × Q) ≫ inr] ≫ [(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α ≤ ([(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α) ≫ Q) :
    ⦇Λ ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] ≫ [(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α) ≫ Rel.Core.DivisionAllegory.thin (C := Rel.Core.RelObj) (X := .of A.L⁺.El) (Y := .of A.L⁺.P.El) (elems ≫ ∋) Q⦈ ≫ est R ≤ Λ (lplus (elems (A := A) ≫ ∋)) ≫ est R :=
  calc ⦇Λ ([inl, (𝟙 × (elems ≫ ∋)) ≫ inr] ≫ [(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α) ≫ Rel.Core.DivisionAllegory.thin (C := Rel.Core.RelObj) (X := .of A.L⁺.El) (Y := .of A.L⁺.P.El) (elems ≫ ∋) Q⦈ ≫ est R
    _ ≤ Λ ⦇[(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α⦈ ≫ est R := by rel_step [est] (lamThin ([(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α) hQ1 hQ hQR hR hS (lplusEpsDom (A := A)))
    _ = Λ (lplus (elems (A := A) ≫ ∋)) ≫ est R := by rel_step [] (lplusEpsFold (A := A))

-- not ported: F_obj (Freyd.Alg.Paths.F_obj, 08-thinning.typ:255): an equation of objects `F.obj B X = ⟨B ⊕ B×X⟩`, `rfl`; the base functor is not a Rel term (Obj is closed, no relator parameter)
-- not ported: alphaR_F (Freyd.Alg.Paths.alphaR_F, 08-thinning.typ:257): `alphaR = graph con` at the object `F.obj (dE A) (dCL A A)`; a syntactic identity once `F` is spelled `A + A×X`, and `con` is a host constructor
-- not ported: minpath_spec (Freyd.Alg.Paths.minpath_spec, 08-thinning.typ:276): structure parameter `[Paths A]`, Rel has no parameterised structures
-- not ported: thinning_paths (Freyd.Alg.Paths.thinning_paths, 08-thinning.typ:348): structure parameter `[Paths A]`
-- not ported: run_cheapest, run_kept (Freyd.Alg.Paths.run_cheapest, run_kept, 08-thinning.typ:401, 404): host `List`/`Nat`/`Decidable` in the statement

end Rel.Programs.Aop
