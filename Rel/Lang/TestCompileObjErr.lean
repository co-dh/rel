module public import Rel.Lang.RelCompile
 public meta import Rel.Lang.RelCompile  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! `#rel_compile` refuses an object or a literal it cannot store, at the declaration to fix. -/

rel_module

namespace Rel.Lang.TestCompileObjErr

open Rel Rel.Prog

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
def big : N ⟶ N := {(1, 41)}
abbrev Job : Obj := Obj.long
def Job.U : Job ⟶ Job := range 0 1
abbrev Job.AxleF : Job.El := 1
abbrev Job.AxleB : Job.El := 0
abbrev Two : Obj := Obj.long
def Two.U : Two ⟶ Two := range 0 2
abbrev Two.a : Two.El := 0
abbrev Two.b : Two.El := 1
abbrev Three : Obj := Obj.long
def Three.U : Three ⟶ Three := range 0 2
abbrev Three.a : Three.El := 0
abbrev Three.b : Three.El := 1
abbrev Three.c : Three.El := 5
abbrev Dup : Obj := Obj.long
def Dup.U : Dup ⟶ Dup := range 0 1
abbrev Dup.a : Dup.El := 0
abbrev Dup.b : Dup.El := 0
abbrev One : Obj := Obj.long
def One.U : One ⟶ One := range 0 0
abbrev One.a : One.El := 0
abbrev Off : Obj := Obj.long
def Off.U : Off ⟶ Off := range 1 2
abbrev Off.a : Off.El := 1
abbrev Off.b : Off.El := 2
abbrev B : Obj := .atom .u1
abbrev G : Obj := .atom .general

/--
error: #rel_compile: `Rel.Lang.TestCompileObjErr.big`: 41 is not in N = 0…40
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.Job.AxleF`: the element 0 of `Rel.Lang.TestCompileObjErr.Job` is 1, not its code 0
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.Two`: its universe 0…2 is not `0…1`, the codes of its elements [a, b]
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.Three.c`: the element 2 of `Rel.Lang.TestCompileObjErr.Three` is 5, not its code 2
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.Dup.b`: the element 1 of `Rel.Lang.TestCompileObjErr.Dup` is 0, not its code 1
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.One`: its one element [a] makes it the object `Obj.one`, the element `()`; `Obj.long` with a universe has two or more
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.Off`: its universe 1…2 is not `0…1`, the codes of its elements [a, b]
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.B`: an object of u1 is not declared: no literal of u1 is stored; the atoms are [u8, i16, i32, i64, f32, f64, char, i8, sym, date, datetime, nat]
---
error: #rel_compile: `Rel.Lang.TestCompileObjErr.G`: an object of general is not declared: no literal of general is stored; the atoms are [u8, i16, i32, i64, f32, f64, char, i8, sym, date, datetime, nat]
-/
#guard_msgs in
#rel_compile prog

end Rel.Lang.TestCompileObjErr
