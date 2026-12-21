module public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

rel_module

/-! The rows with a fused form and a definition (`length`, `sum`) on lists over a bounded object `M = 0…19999`,
    large enough that enumerating `M` per list element shows in the build time; then the same inside definitions
    generic over their target, called at `M`. A sum `M` does not hold has no row: `sum` is cut to `M` by `M.U`.
    Expected rows worked by hand. Not ported: `fusedQ`, `fusedQs` (the old elaborator's refusal of the fold base `0`
    outside `Q = 1…5`, a `rel_program` front-end message) -/

namespace Rel.Lang.TestFusedM
open Rel Rel.Prog Rel.Prelude
variable {A B : Obj}

abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 19999
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
def xs : Obj.one ⟶ M.L := {((), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])}
def ys : K ⟶ M.L := {(0, [19999, 1]), (1, [19999, 0]), (2, [5, 0])}
def x2 : Obj.one ⟶ M.L := pair xs xs ≫ cat
def x4 : Obj.one ⟶ M.L := pair x2 x2 ≫ cat
def x8 : Obj.one ⟶ M.L := pair x4 x4 ≫ cat
def xn : Obj.one ⟶ M := xs ≫ length M.U
def zn : Obj.one ⟶ M := x8 ≫ length M.U
def zsm : Obj.one ⟶ M := x8 ≫ sum ≫ M.U
def xsm : Obj.one ⟶ M := xs ≫ sum ≫ M.U
def yn : K ⟶ M := ys ≫ length M.U
def ysm : K ⟶ M := ys ≫ sum ≫ M.U
/-- the count and the sum of a list, generic over the object `B` whose universe `U` cuts them -/
def lenG [OfNat B.El 0] (U : B ⟶ B) (x : Obj.one ⟶ A.L) : Obj.one ⟶ B := x ≫ length U
def sumG [OfNat B.El 0] (U : B ⟶ B) (x : Obj.one ⟶ B.L) : Obj.one ⟶ B := x ≫ sum ≫ U
def ws : Obj.one ⟶ M.L := {((), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10])}
def w4 : Obj.one ⟶ M.L := pair (pair ws ws ≫ cat) (pair ws ws ≫ cat) ≫ cat
def zs : Obj.one ⟶ M.L := {((), [19999, 1])}
def gn : Obj.one ⟶ M := lenG M.U w4
def gs : Obj.one ⟶ M := sumG M.U w4
def gz : Obj.one ⟶ M := sumG M.U zs

/--
error: #rel_compile: no `Rel.Lang.TestFusedM.M.U.den`: #rel_compile reify: `Rel.Lang.TestFusedM.M.U`: the kernel refuses Rel.Lang.TestFusedM.M.U.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.xn.den`: #rel_compile reify: `Rel.Lang.TestFusedM.xn`: the kernel refuses Rel.Lang.TestFusedM.xn.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.zn.den`: #rel_compile reify: `Rel.Lang.TestFusedM.zn`: the kernel refuses Rel.Lang.TestFusedM.zn.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.zsm.den`: #rel_compile reify: `Rel.Lang.TestFusedM.zsm`: the kernel refuses Rel.Lang.TestFusedM.zsm.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.xsm.den`: #rel_compile reify: `Rel.Lang.TestFusedM.xsm`: the kernel refuses Rel.Lang.TestFusedM.xsm.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.yn.den`: #rel_compile reify: `Rel.Lang.TestFusedM.yn`: the kernel refuses Rel.Lang.TestFusedM.yn.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.ysm.den`: #rel_compile reify: `Rel.Lang.TestFusedM.ysm`: the kernel refuses Rel.Lang.TestFusedM.ysm.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.lenG.den`: #rel_compile reify: `Rel.Lang.TestFusedM.lenG`: a literal at Obj.one ⟶ B, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Lang.TestFusedM.sumG.den`: #rel_compile reify: `Rel.Lang.TestFusedM.sumG`: a literal at Obj.one ⟶ B, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Lang.TestFusedM.gn.den`: #rel_compile reify: `Rel.Lang.TestFusedM.gn`: the kernel refuses Rel.Lang.TestFusedM.gn.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.gs.den`: #rel_compile reify: `Rel.Lang.TestFusedM.gs`: the kernel refuses Rel.Lang.TestFusedM.gs.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Rel.Lang.TestFusedM.gz.den`: #rel_compile reify: `Rel.Lang.TestFusedM.gz`: the kernel refuses Rel.Lang.TestFusedM.gz.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#rel_compile prog

-- by hand: `xs` is `1 2 … 10` thirty times: 300 elements, sum 30 × 55 = 1650; `x8` is `xs` eight times: 2400
-- elements, sum 13200. `ys`: every row has two elements; row 0 sums to 20000, which `M` does not hold, so it has no
-- sum; row 1 sums to 19999, row 2 to 5. `w4` is `1 2 … 10` four times: 40 elements, sum 220; `zs` sums to 20000
#guard (prog.xn.map (·.toList.isPerm [((), 300)])).toOption == some true
#guard (prog.xsm.map (·.toList.isPerm [((), 1650)])).toOption == some true
#guard (prog.zn.map (·.toList.isPerm [((), 2400)])).toOption == some true
#guard (prog.zsm.map (·.toList.isPerm [((), 13200)])).toOption == some true
#guard (prog.yn.map (·.toList.isPerm [(0, 2), (1, 2), (2, 2)])).toOption == some true
#guard (prog.ysm.map (·.toList.isPerm [(1, 19999), (2, 5)])).toOption == some true
#guard (prog.gn.map (·.toList.isPerm [((), 40)])).toOption == some true
#guard (prog.gs.map (·.toList.isPerm [((), 220)])).toOption == some true
#guard (prog.gz.map (·.toList.isPerm [])).toOption == some true

end Rel.Lang.TestFusedM
