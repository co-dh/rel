module public import Rel.Lang.RelCompile
 public meta import Rel.Lang.RelCompile  @[expose] public section

set_option rel_compile.plan true

/-! `#rel_compile` refuses a `range` on a base object, which has no universe to bound, naming the declaration to add. -/

rel_module

namespace Rel.Lang.TestCompileRangeErr

open Rel Rel.Prog

def raw : Obj.long ⟶ Obj.long := range 0 9

/--
error: #rel_compile: `Rel.Lang.TestCompileRangeErr.raw`: `range` on the base object `Rel.Obj.long` bounds nothing (it has no universe, so it runs as 𝟙); declare the object and its universe instead: `abbrev X : Obj := Rel.Obj.long`, `def X.U : X ⟶ X := range lo hi`
-/
#guard_msgs in
#rel_compile prog

end Rel.Lang.TestCompileRangeErr
