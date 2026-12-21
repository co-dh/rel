module public import Rel.Programs.Edit.Compile @[expose] public section

rel_module

/-! # String edit (B&dM §9.2) at length ≤ 2

`Rel.Programs.Edit`'s specification and tabulation on every pair of strings of length ≤ 2 over `{a,b}`: the strings
from two fold rounds (`r₂`), the edit sequences from four (`r₄`). -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.Edit

namespace Bench.Edit

/-- The array 0…3: edit sequences of length ≤ 4, which hold every edit sequence of a pair of strings of length ≤ 2. -/
def r₄ : Obj.one ⟶ N.L := Λ (⊤ ≫ N.U ≫ {(0,0),(1,1),(2,2),(3,3)}) ≫ elems
def spec₂ : A.L × A.L ⟶ Op.L := spec r₂ r₄
def Dmle₂ : A.L × A.L ⟶ Op.L := Dmle r₂

/--
error: #rel_compile: no `Bench.Edit.spec₂.den`: #rel_compile reify: `Bench.Edit.spec₂`: no row law's right side is it: fun a
    b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Bench.Edit.Dmle₂.den`: #rel_compile reify: `Bench.Edit.Dmle₂`: no row law's right side is it: fun a
    b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
-/
#guard_msgs in
#rel_compile prog

end Bench.Edit
