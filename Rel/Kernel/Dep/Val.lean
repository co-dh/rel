module

public import Rel.Kernel.Value

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Dep.Val` the Rel kernels reach; `Rel.Dep.Val` imports it. -/


namespace Rel.Dep

open Rel

/-- The stored bits of an `f32` and an `f64` atom and the id of a `sym` atom: their own types, not `UInt32`/`UInt64`,
    so instance search stops here and finds their key order (`atomKey`: IEEE totalOrder, a symbol as an `i64`), not
    the bit order of the word type. `implicit_reducible`: hidden from instance search, yet a word is one in a term's
    implicit type, so `simp` rewrites `(some w).getD d` at `Carrier .f64` (Lean's `ReducibilityStatus`). -/
@[implicit_reducible] def F32Bits := UInt32
@[inherit_doc F32Bits, implicit_reducible] def F64Bits := UInt64
@[inherit_doc F32Bits, implicit_reducible] def SymId := UInt64

-- what the word type has but its order; a float literal is the word of the float it denotes (`Float.toBits`), so
-- `3` and `3.0` are both 0x4008000000000000; a bit pattern is written as one (`UInt64.ofNat 0x…`)
instance : DecidableEq F32Bits := inferInstanceAs (DecidableEq UInt32)
instance : Inhabited F32Bits := inferInstanceAs (Inhabited UInt32)
instance : Hashable F32Bits := inferInstanceAs (Hashable UInt32)
instance : Repr F32Bits := inferInstanceAs (Repr UInt32)
instance : ToString F32Bits := inferInstanceAs (ToString UInt32)
instance {n : Nat} : OfNat F32Bits n := ⟨(OfNat.ofNat n : Float32).toBits⟩
instance : OfScientific F32Bits := ⟨fun m s e => (OfScientific.ofScientific m s e : Float32).toBits⟩
instance : Neg F32Bits := ⟨fun w => let f := -Float32.ofBits w; (if f == 0 then (0 : Float32) else f).toBits⟩
instance : DecidableEq F64Bits := inferInstanceAs (DecidableEq UInt64)
instance : Inhabited F64Bits := inferInstanceAs (Inhabited UInt64)
instance : Hashable F64Bits := inferInstanceAs (Hashable UInt64)
instance : Repr F64Bits := inferInstanceAs (Repr UInt64)
instance : ToString F64Bits := inferInstanceAs (ToString UInt64)
instance {n : Nat} : OfNat F64Bits n := ⟨(OfNat.ofNat n : Float).toBits⟩
instance : OfScientific F64Bits := ⟨fun m s e => (OfScientific.ofScientific m s e : Float).toBits⟩
-- `-x` of a literal is the word of the negated float, `-0.0` written `0.0` as the run normalises it (`Elab.litWord`)
instance : Neg F64Bits := ⟨fun w => let f := -Float.ofBits w; (if f == 0 then (0 : Float) else f).toBits⟩
instance : DecidableEq SymId := inferInstanceAs (DecidableEq UInt64)
instance : Inhabited SymId := inferInstanceAs (Inhabited UInt64)
instance : Hashable SymId := inferInstanceAs (Hashable UInt64)
instance : Repr SymId := inferInstanceAs (Repr UInt64)
instance : ToString SymId := inferInstanceAs (ToString UInt64)
instance {n : Nat} : OfNat SymId n := inferInstanceAs (OfNat UInt64 n)

/-- The payload an atom of each atomic type carries — the fiber of `QAtom` over `QAtom.type`.
Types that share a representation share a carrier: a `date` and an `int` are both `Int32`, and
q's own `type` is what tells them apart, exactly as in `QAtom`.

Reducible so that instance search sees through it: without that, `(2 : Carrier .short)` fails
to find `OfNat` and every literal has to be written at its representation type instead of at
its q type, which defeats the point of indexing by the q type. -/
@[reducible] def Carrier : QAtomicType → Type
  -- `general` is a placeholder type (no column holds one), so its carrier is one point
  | .general => Unit
  | .u1 => Bool
  | .u8 | .char => UInt8
  | .i16 => Int16
  | .i32 | .date => Int32
  | .i8 => Int8
  | .i64 | .datetime => Int64
  | .f32 => F32Bits
  | .f64 => F64Bits
  | .sym => SymId
  | .nat => Nat

-- a float literal, whole or decimal, is the word of the float it denotes
#guard (3 : Carrier .f64) == UInt64.ofNat 0x4008000000000000 && (3.0 : Carrier .f64) == UInt64.ofNat 0x4008000000000000
#guard (3 : Carrier .f32) == UInt32.ofNat 0x40400000 && (2.5 : Carrier .f32) == UInt32.ofNat 0x40200000
#guard (-0.5 : Carrier .f64) == UInt64.ofNat 0xBFE0000000000000 && (-0 : Carrier .f64) == (0 : Carrier .f64)

/-- The payload of an atom already known to be at `t`; `none` at any other type, and at `general`, which no atom
has. The partiality is the price of reading an *unindexed* atom, and it is paid only at the boundary — inside
`QLean/Dep/` the index travels with the value. -/
def Carrier.of? : (t : QAtomicType) → QAtom → Option (Carrier t)
  | .u1, .u1 x => some x
  | .u8, .u8 x => some x
  | .char, .char x => some x
  | .i8, .i8 x => some x
  | .i16, .i16 x => some x
  | .i32, .i32 x => some x
  | .date, .date x => some x
  | .i64, .i64 x => some x
  | .f32, .f32 x => some x
  | .f64, .f64 x => some x
  | .datetime, .datetime x => some x
  | .sym, .sym x => some x
  | .nat, .nat x => some x.toNat
  | _, _ => none

/-- Every atom is readable at its own type: a value that arrived untyped — off the wire, out
of the interpreter — always enters the indexed world, and only at the type it already had. -/
theorem Carrier.of?_type (a : QAtom) : (Carrier.of? a.type a).isSome := by
  cases a <;> rfl

end Rel.Dep
