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

/-- companion §8.2 (p.196), the fold condition of `relCata_F_eps_eq_nelist`: `α L⁺(∋) = F(𝟙, L⁺(∋)) F(∋, 𝟙) α`, by
    `α` natural (`alNat`), `×` a bifunctor (`prodComp`) and `[ , ]` absorbing a sum map (`sumMap_junc`). -/
theorem lplusEpsAlg : (Row.α ≫ lplus (elems (A := A) ≫ ∋) : Obj.F A.P A.P.L⁺ ⟶ A.L⁺) = [inl, (𝟙 × lplus (elems (A := A) ≫ ∋)) ≫ inr] ≫ [(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α :=
  calc (Row.α ≫ lplus (elems (A := A) ≫ ∋) : Obj.F A.P A.P.L⁺ ⟶ A.L⁺)
      = [(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × lplus (elems (A := A) ≫ ∋)) ≫ inr] ≫ Row.α := by rel_step [lplus] (alNat (elems (A := A) ≫ ∋))
    _ = [(elems (A := A) ≫ ∋) ≫ inl, ((𝟙 × lplus (elems (A := A) ≫ ∋)) ≫ ((elems (A := A) ≫ ∋) × 𝟙)) ≫ inr] ≫ Row.α := by
        rel_step [] (prodComp 𝟙 (elems (A := A) ≫ ∋) (lplus (elems (A := A) ≫ ∋)) 𝟙)
    _ = [inl, (𝟙 × lplus (elems (A := A) ≫ ∋)) ≫ inr] ≫ [(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α := by
        rel_step [junc, inl, inr, prod] (Core.Rel.sumMap_junc 𝟙 (𝟙 × lplus (elems (A := A) ≫ ∋)) ((elems (A := A) ≫ ∋) ≫ inl) (((elems (A := A) ≫ ∋) × 𝟙) ≫ inr))

/-- companion §8.2 `relCata_F_eps_eq_nelist` (p.196, B&dM p.196): `L⁺(∋) = ⦇F(∋, 𝟙) α⦈`, the fold over the initial
    algebra of `F(A, X) = A + A × X` (`⦇ ⦈` is `listPlus`'s fold, `Prog.foldInitial`) that takes one vertex out of each
    layer: the fold's universal property at `lplusEpsAlg`. -/
theorem lplusEpsFold : (lplus (elems (A := A) ≫ ∋) : A.P.L⁺ ⟶ A.L⁺) = ⦇[(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α⦈ :=
  calc (lplus (elems (A := A) ≫ ∋) : A.P.L⁺ ⟶ A.L⁺) = ⦇[(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α⦈ := (foldUP ([(elems (A := A) ≫ ∋) ≫ inl, ((elems (A := A) ≫ ∋) × 𝟙) ≫ inr] ≫ Row.α) (lplus (elems (A := A) ≫ ∋))).2 lplusEpsAlg

-- not ported: F_obj (Freyd.Alg.Paths.F_obj, 08-thinning.typ:255): an equation of objects `F.obj B X = ⟨B ⊕ B×X⟩`, `rfl`; the base functor is not a Rel term (Obj is closed, no relator parameter)
-- not ported: alphaR_F (Freyd.Alg.Paths.alphaR_F, 08-thinning.typ:257): `alphaR = graph con` at the object `F.obj (dE A) (dCL A A)`; a syntactic identity once `F` is spelled `A + A×X`, and `con` is a host constructor
-- not ported: minpath_spec (Freyd.Alg.Paths.minpath_spec, 08-thinning.typ:276): structure parameter `[Paths A]`, Rel has no parameterised structures
-- not ported: thinning_paths (Freyd.Alg.Paths.thinning_paths, 08-thinning.typ:348): structure parameter `[Paths A]`
-- not ported: run_cheapest, run_kept (Freyd.Alg.Paths.run_cheapest, run_kept, 08-thinning.typ:401, 404): host `List`/`Nat`/`Decidable` in the statement

end Rel.Programs.Aop
