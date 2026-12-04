module

public import Rel.KernelSpec.FindMember
public import Rel.KernelSpec.Encoding
public import Rel.Kernel.Value
public import Rel.Kernel.Elementwise
public import Rel.Kernel.Eval.Val

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Verify.Elementwise` the Rel kernels reach; `Rel.Verify.Elementwise` imports it. -/


namespace Rel.Verify

open Rel

/-! ### `Ew.intStep` verb by verb
Each is proved by reducing `intStep` at its verb (`show`), never by unfolding it under `simp`/`rw`: the unfolded body
carries the `panic!` of its last branch, and a proof term holding it is a panic site of the `panic` gate. Cite these
instead of `Ew.intStep`. -/

open Rel.Kernel

theorem Ew.intStep_add (nul x y : Int64) : Ew.intStep Ew.add nul x y = if x = nul ∨ y = nul then nul else x + y := by
  show (if x == nul || y == nul then nul else x + y) = _; simp only [Bool.or_eq_true, beq_iff_eq]
theorem Ew.intStep_sub (nul x y : Int64) : Ew.intStep Ew.sub nul x y = if x = nul ∨ y = nul then nul else x - y := by
  show (if x == nul || y == nul then nul else x - y) = _; simp only [Bool.or_eq_true, beq_iff_eq]
theorem Ew.intStep_mul (nul x y : Int64) : Ew.intStep Ew.mul nul x y = if x = nul ∨ y = nul then nul else x * y := by
  show (if x == nul || y == nul then nul else x * y) = _; simp only [Bool.or_eq_true, beq_iff_eq]
theorem Ew.intStep_lesser (nul x y : Int64) : Ew.intStep Ew.lesser nul x y = if x < y then x else y := rfl
theorem Ew.intStep_greater (nul x y : Int64) : Ew.intStep Ew.greater nul x y = if y < x then x else y := rfl
theorem Ew.intStep_idiv (nul x y : Int64) : Ew.intStep Ew.idiv nul x y =
    if x = nul ∨ y = nul ∨ y = 0 then nul else Int64.ofInt (Int.fdiv x.toInt y.toInt) := by
  show (if x == nul || y == nul || y == 0 then nul else Int64.ofInt (Int.fdiv x.toInt y.toInt)) = _
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]
theorem Ew.intStep_imod (nul x y : Int64) : Ew.intStep Ew.imod nul x y =
    if x = nul ∨ y = nul ∨ y = 0 then nul else Int64.ofInt (Int.fmod x.toInt y.toInt) := by
  show (if x == nul || y == nul || y == 0 then nul else Int64.ofInt (Int.fmod x.toInt y.toInt)) = _
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

end Rel.Verify

namespace Rel.Verify

open Rel Rel.Eval

-- `general` has no atom, so each constructor below takes `h : t ≠ .general`; it is implicit here
-- because the term on the left already carries it.
@[simp] theorem nullAtom_type (t : QAtomicType) {h : t ≠ .general} : (nullAtom t h).type = t := by
  cases t <;> first | exact absurd rfl h | rfl

end Rel.Verify
