module public import Rel.Lang.RelCompile
public import Rel.Lang.TestSchemaDiskText public meta import Rel.Lang.RelCompile public meta import Rel.Lang.TestSchemaDiskText public import Rel.Lang.RelDisk public meta import Rel.Lang.RelDisk public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! The data statements as Lean (`doc/rel-lean-subset.zh.typ` 其它语句): `schema%`, inputs as parameters
    and the reads and writes in `main`, run against `TestSchemaDisk.tradesIO`, the same program in `rel_program` text. -/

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
def y (x : P ⟶ T) : P ⟶ T := x
def texts (s : P ⟶ S) (D : S ⟶ C.L) : P ⟶ C.L := s ≫ D
/-- a definition applying another -/
def y' (x : P ⟶ T) : P ⟶ T := y x

-- each definition has its `den`, for every value of its parameters, and runs on tables as `prog.c.run`
-- (`TestRelDiskMain`: a `rel_module` holds Rel declarations only, so `main` is in a module of its own)
#guard_msgs in
#rel_compile prog
example := @y.den
example := @texts.den
example := @y'.den

-- an input is a parameter, never an `opaque`
opaque z : P ⟶ T
/--
error: #rel_compile: `Rel.Lang.TestRelDisk.z` is an `opaque`; an input or the dictionary is a parameter `(z : A ⟶ B)` of each definition that reads it, and `main : IO Unit` reads it from disk and applies the definition to it (`n.c.run`)
-/
#guard_msgs in
#rel_compile prog2

-- the schema `[k : K, …]` written out is the one read from the directory
#guard T = schema [id : i64, qty : i32, name : char.L]

-- refused where written: a directory with no `.d`, an atom with no object
/--
error: schema% /data/tmp/rel-test-rel-disk/none: no such file or directory (error code: 2)
  file: /data/tmp/rel-test-rel-disk/none/.d.lo
-/
#guard_msgs in
example : Obj := schema% "/data/tmp/rel-test-rel-disk/none"

end Rel.Lang.TestRelDisk

namespace Rel.Lang.TestRelDiskAtomless
open Rel
/--
error: schema% /data/tmp/rel-test-rel-disk/trade: a column is at the atom i64, so at the object `i64`, which is not declared; declare it before: `def i64 : Obj := .atom .i64`
-/
#guard_msgs in
example : Obj := schema% "/data/tmp/rel-test-rel-disk/trade"
end Rel.Lang.TestRelDiskAtomless