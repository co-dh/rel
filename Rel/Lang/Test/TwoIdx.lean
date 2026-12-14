import Rel.Lang.Laws.Fam
import Rel.Programs.Blocks

rel_module

/-! A family of two indices, `mem` at `St` and `ζ ≫ mem` at `N` (the `k`-th state's pairs), runs at `St×N`: the fibre
    at `(s,k)` is `s ∩ ζ(k)`. Against the same meet written by hand (`kMeet`), and at `(s₀,0)`, `(s₀,1)` (`z₀`, `z₁`). -/

namespace Rel.Programs.twoIdx
open Rel Rel.Prog Rel.Prelude Rel.Programs.blocks

def k (S T : X ⟶ X) : X ⟶ X := S ⊓ T
def z₀ : St ⟶ X × X := ⟨s₀, s₀ ≫ ⊤ ≫ N.U ≫ {(0,0)}⟩ ≫ k⟪π₁ ≫ mem, π₂ ≫ ζ ≫ mem⟫
def z₁ : St ⟶ X × X := ⟨s₀, s₀ ≫ ⊤ ≫ N.U ≫ {(1,1)}⟩ ≫ k⟪π₁ ≫ mem, π₂ ≫ ζ ≫ mem⟫

/--
warning: #rel_compile: no `Rel.Programs.twoIdx.z₀.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.twoIdx.z₁.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen] -/
#guard_msgs in
#rel_compile prog

/-- The family of a meet is the meet of the families. -/
theorem kMeet : k⟪π₁ ≫ mem, π₂ ≫ ζ ≫ mem⟫ = (π₁ ≫ mem) ⊓ (π₂ ≫ ζ ≫ mem) :=
  calc k⟪π₁ ≫ mem, π₂ ≫ ζ ≫ mem⟫ = fam (fib (π₁ ≫ mem) ⊓ fib (π₂ ≫ ζ ≫ mem)) := by rel_step [k] rfl
    _ = fam (fib (π₁ ≫ mem)) ⊓ fam (fib (π₂ ≫ ζ ≫ mem)) := by rel_step [] (famInf _ _)
    _ = (π₁ ≫ mem) ⊓ (π₂ ≫ ζ ≫ mem) := by rel_step [] rfl

-- `ζ(0) = S₀`; `ζ(1)` is `S₀` with `C` moved to the table, so `s₀ ∩ ζ(1)` lacks `(C,A)`
#guard (prog.z₀.map Tab.toList).toOption.map (·.map (·.2)) == some [(0, 0), (1, 1), (2, 0)]
#guard (prog.z₁.map Tab.toList).toOption.map (·.map (·.2)) == some [(0, 0), (1, 1)]

end Rel.Programs.twoIdx
