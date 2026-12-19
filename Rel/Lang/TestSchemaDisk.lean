module public import Rel.Lang.RelCompile
public import Rel.Lang.TestSchemaDiskText public meta import Rel.Lang.RelCompile public meta import Rel.Lang.TestSchemaDiskText public import Rel.Lang.RelDisk public meta import Rel.Lang.RelDisk public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! `schema% "dir"` (`doc/dataframe-design.zh.typ` F1, `doc/rel-lean-subset.zh.typ` 其它语句): `T` read from the
    directory `TestSchemaDiskText.fixture` writes, its columns at `i64`, `i32` and `[char]`; `q` type-checks only at
    the object the file gives `qty`. The input is a parameter, applied here to the rows on disk written as a literal. -/

-- `schema%` reads the table when `T` is elaborated: written here, whatever is cached of `TestSchemaDiskText`
#eval Rel.Lang.TestSchemaDisk.fixture "/data/tmp/rel-test-schema-disk/trade"

rel_module

namespace Rel.Lang.TestSchemaDisk
open Rel Rel.Prog

/-- the atoms `trade`'s columns are at, declared before `schema%` reads them -/
abbrev i64 : Obj := .atom .i64
abbrev i32 : Obj := .atom .i32
abbrev char : Obj := .atom .char
def T : Obj := schema% "/data/tmp/rel-test-schema-disk/trade"
/-- the column `qty` of `T = (id × qty) × name` -/
def q (x : Obj.long ⟶ T) : Obj.long ⟶ i32 := x ≫ (π₁ ≫ π₂ : (i64 × i32) × char.L ⟶ i32)
def x₁ : Obj.long ⟶ (i64 × i32) × char.L := {(0, ((1, 0), ['a'])), (1, ((2, 10), ['b', 'c'])), (2, ((3, 20), ['d']))}
def q₁ : Obj.long ⟶ i32 := q x₁

/--
warning: #rel_compile: no `Rel.Lang.TestSchemaDisk.q.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Lang.TestSchemaDisk.x₁.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Obj.arr, UInt8.instOfNat]
---
warning: #rel_compile: no `Rel.Lang.TestSchemaDisk.q₁.den`: simp leaves the run term's side with [UInt8.instOfNat]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.q₁.map Tab.toList).toOption == some [(0, 0), (1, 10), (2, 20)]

-- a directory with no `.d` is refused where `schema%` names it
/--
error: schema% /data/tmp/rel-test-schema-disk/none: no such file or directory (error code: 2)
  file: /data/tmp/rel-test-schema-disk/none/.d.lo
-/
#guard_msgs in
example : Obj := schema% "/data/tmp/rel-test-schema-disk/none"

end Rel.Lang.TestSchemaDisk
