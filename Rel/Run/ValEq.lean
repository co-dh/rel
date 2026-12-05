module

/-
  Equality of columns as Rel reads it: `ColB.eqK`, element by element through kernels.
-/
public import Rel.Run.Arith

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

namespace Rel

open Rel Rel.Kernel

deriving instance DecidableEq for QAtom

/-- Whether `x` and `y` hold the same elements: `colMap .ne` read at `t`, so a narrow type's high bits do not count,
    then `Arr.zeroK`. Never their bytes: two encodings of one column differ in their blocks. -/
def Arr.eqK {t : QAtomicType} {n : USize} (x y : Arr t n) : Except String Bool := do
  pure (← Arr.zeroK (← colArr .ne n x.enc y.enc .u1 t (hF := .inl rfl))).1

/-- Whether `x` and `y` have the same null rows (`nulMask`) and the same value on each other row: their values compared
    after `Tab.fillNulCol`, since `.ne` refuses a null row. -/
def Opt.eqK {t : QAtomicType} {n : USize} (x y : Opt t n) : Except String Bool := do
  if !(← Arr.eqK (← x.nulMask) (← y.nulMask)) then return false
  Arr.eqK (← Tab.fillNulCol n x) (← Tab.fillNulCol n y)

/-- Whether `x` and `y` are the same column: one type, one length, then `Arr.eqK` or `Opt.eqK` by the ownership `o`. -/
def ColB.eqK {o : Bool} {t u : QAtomicType} {n m : USize} (x : ColB o t n) (y : ColB o u m) : Except String Bool :=
  if h : t = u ∧ n = m then
    match o, (cast (by rw [h.1, h.2]) x : ColB o u m), y with
    | false, x, y => Arr.eqK x y
    | true, x, y => Opt.eqK x y
  else pure false

end Rel
