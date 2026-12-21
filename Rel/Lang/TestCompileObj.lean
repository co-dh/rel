module public import Rel.Lang.RelCompile
 public meta import Rel.Lang.RelCompile  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! `#rel_compile` objects and literals: a range object, an object of named elements (element `i` is the code `i`),
    and a literal at a float atom. -/

rel_module

namespace Rel.Lang.TestCompileObj

open Rel Rel.Prog

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
abbrev Job : Obj := Obj.long
def Job.U : Job ⟶ Job := range 0 2
abbrev Job.AxleF : Job.El := 0
abbrev Job.AxleB : Job.El := 1
abbrev Job.Hub : Job.El := 2
def j : Job ⟶ N := {(Job.AxleF, 1), (Job.AxleB, 2), (Job.Hub, 40)}
abbrev F : Obj := .atom .f64
def x : F ⟶ F := {(3, 1)}
def y : F ⟶ F := {(3.0, 2.5)}
abbrev F4 : Obj := .atom .f32
def z : F4 ⟶ F4 := {(3, 2.5)}

#guard_msgs in
#rel_compile prog

-- element `i` of `Job` is stored at the code `i`
#guard reprStr (prog.j.map Tab.toList) == reprStr (Except.ok (ε := String) [((0 : Int64), (1 : Int64)), (1, 2), (2, 40)])
example := j.den
-- the literal `3` at `f64` is the word of `3.0` (0x4008000000000000), `1` that of `1.0`
#guard reprStr (prog.x.map Tab.toList) == reprStr (Except.ok (ε := String) [((4613937818241073152 : UInt64), (4607182418800017408 : UInt64))])
example := x.den
-- the decimal `3.0` is the same word as `3`; `2.5` is 0x4004000000000000
#guard reprStr (prog.y.map Tab.toList) == reprStr (Except.ok (ε := String) [((4613937818241073152 : UInt64), (4612811918334230528 : UInt64))])
example := y.den
-- at `f32`: `3` is 0x40400000, `2.5` is 0x40200000
#guard reprStr (prog.z.map Tab.toList) == reprStr (Except.ok (ε := String) [((1077936128 : UInt32), (1075838976 : UInt32))])
example := z.den

end Rel.Lang.TestCompileObj
