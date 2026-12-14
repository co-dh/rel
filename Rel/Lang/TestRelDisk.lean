import Rel.Lang.RelCompile
import Rel.Lang.TestSchemaDisk

/-! The data statements as Lean (`doc/rel-lean-subset.zh.typ` 其它语句): `schema%`, `@[rel input]`, `@[rel dictionary]`
    and `@[rel output]` in a `rel_module`, run against `TestSchemaDisk.tradesIO`, the same program in `rel_program` text. -/

-- `schema%` reads the table when `T` is elaborated: written here, whatever is cached of `TestSchemaDisk`
#eval Rel.Lang.TestSchemaDisk.ioFixture

rel_module

namespace Rel.Lang.TestRelDisk
open Rel Rel.Prog

/-- the atoms `trade`'s columns are at, declared before `schema%` reads them -/
def i64 : Obj := .atom .i64
def i32 : Obj := .atom .i32
def char : Obj := .atom .char
def T : Obj := schema% "/data/tmp/rel-test-rel-disk/trade"
/-- the rows: an unbounded `obj P` -/
abbrev P : Obj := Obj.long
def S : Obj := .atom .sym
def C : Obj := .atom .char
@[rel input "/data/tmp/rel-test-rel-disk/trade"] opaque x : P ⟶ T
@[rel input csv "/data/tmp/rel-test-rel-disk/s.csv"] opaque s : P ⟶ S
@[rel dictionary] opaque D : S ⟶ C.L
@[rel output "/data/tmp/rel-test-rel-disk/old/y"] def y : P ⟶ T := x
@[rel output csv "/data/tmp/rel-test-rel-disk/old/t.csv"] def texts : P ⟶ C.L := s ≫ D

-- an input is read at run time: a definition that reads one has no `den` yet (its slot of ρ is no parameter)
/--
warning: #rel_compile: no `Rel.Lang.TestRelDisk.y.den`: its run term reads 1 parameter slots of ρ #[ρ 0 (Obj.atom QAtomicType.i64) ((Obj.atom QAtomicType.i64 × Obj.atom QAtomicType.i32) × (Obj.atom QAtomicType.char).arr)], where it takes 0 parameters
---
warning: #rel_compile: no `Rel.Lang.TestRelDisk.texts.den`: its run term reads 2 parameter slots of ρ #[ρ 0 (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.sym), ρ 1 (Obj.atom QAtomicType.sym) (Obj.atom QAtomicType.char).arr], where it takes 0 parameters
-/
#guard_msgs in
#rel_compile prog

-- the same inputs and outputs as the text program
#guard reprStr prog.inputs == reprStr TestSchemaDisk.tradesIO.inputs
#guard reprStr prog.outputs == reprStr TestSchemaDisk.tradesIO.outputs

-- both write the same bytes: the table `y` and the texts of the symbols
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  TestSchemaDisk.ioFixture
  let d := "/data/tmp/rel-test-rel-disk/old"
  TestSchemaDisk.tradesIO.io
  let a ← TestSchemaDisk.tree d
  IO.FS.removeDirAll d
  prog.io
  return !a.isEmpty && a == (← TestSchemaDisk.tree d)

-- the schema `[k : K, …]` written out is the one read from the directory
#guard T = schema [id : i64, qty : i32, name : char.L]

-- refused where written: a directory with no `.d`, an atom with no object, an attribute on the wrong declaration
/--
error: schema% /data/tmp/rel-test-rel-disk/none: no such file or directory (error code: 2)
  file: /data/tmp/rel-test-rel-disk/none/.d.lo
-/
#guard_msgs in
example : Obj := schema% "/data/tmp/rel-test-rel-disk/none"

/--
error: @[rel input|dictionary] `Rel.Lang.TestRelDisk.x'`: an input or the dictionary is an `opaque`: its value is read at run time, unknown to a proof
-/
#guard_msgs in
@[rel input "/data/tmp/rel-test-rel-disk/trade"] def x' : P ⟶ T := x

/--
error: @[rel output] `Rel.Lang.TestRelDisk.z`: an output is a definition (`def`), whose value the run writes
-/
#guard_msgs in
@[rel output "/data/tmp/rel-test-rel-disk/new/z"] opaque z : P ⟶ T

/--
error: the separator '→' is not one byte
-/
#guard_msgs in
@[rel input csv '→' "/data/tmp/rel-test-rel-disk/s.csv"] opaque s' : P ⟶ S

end Rel.Lang.TestRelDisk

namespace Rel.Lang.TestRelDiskAtomless
open Rel
/--
error: schema% /data/tmp/rel-test-rel-disk/trade: a column is at the atom i64, so at the object `i64`, which is not declared; declare it before: `def i64 : Obj := .atom .i64`
-/
#guard_msgs in
example : Obj := schema% "/data/tmp/rel-test-rel-disk/trade"
end Rel.Lang.TestRelDiskAtomless
