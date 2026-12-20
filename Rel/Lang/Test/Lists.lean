module public import Rel.Programs.Prelude.Lean.Compile
-- `perm° = perm` (`permRecip`), which `#rel_compile` reads for the converse of `perm`
public import Rel.Lang.PreludeLeanDen public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.PreludeLeanDen @[expose] public section

rel_module

/-! The list rows of §b on arrays built by `Λ` and `cons`: `x` is `a ↦ [3 1 2]`, `b ↦ [1 5]`; `y` is `a ↦ [7]`,
    `b ↦ [8 9]`; `z` is `a ↦ [3 3 1 2]`; `at(i)` from `0`; orders on demand (`R ≜ length ≤ length°` on `[N]`, which
    has no universe); `concat`; a converse of a call. `K = {a,b}` as the codes `0 1`. Each old `print` and
    `test e = literal` is a definition and a `#guard` on its rows worked by hand, compared as a set; each
    `test e₁ = e₂` a `#guard` comparing both sides. The `trips`/`errAt` rows went with the old text front
    end; its `drop` of the count `−1` is `rdrop {((), 1)}` (owner G: a count past the length has no image). -/

namespace Rel.Lang.Test.lists
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
def x : K ⟶ N.L := ⟨({(0, 3), (1, 1)} : K ⟶ N), Λ ({(0, 1), (0, 2), (1, 5)} : K ⟶ N) ≫ elems⟩ ≫ cons
def y : K ⟶ N.L := K.U ≫ Λ ({(0, 7), (1, 8), (1, 9)} : K ⟶ N) ≫ elems
def z : K ⟶ N.L := ⟨({(0, 3)} : K ⟶ N), x⟩ ≫ cons
def i1 : K ⟶ N.L.L := x ≫ inits
def t1 : K ⟶ N.L.L := x ≫ tails
def c1 : K ⟶ N.L := ⟨x, y⟩ ≫ cat
def c2 : K ⟶ N.L × N.L := x ≫ cat°
def zp : K ⟶ (N × N).L := ⟨x, y⟩ ≫ zip
def sn : K ⟶ N.L := ⟨x, ({(0, 4), (1, 6)} : K ⟶ N)⟩ ≫ snoc
def us : K ⟶ N.L × N := x ≫ snoc°
def dm : K ⟶ N.L := x ≫ rdrop {((), 1)}
def ic : K ⟶ N.L := x ≫ inits ≫ concat
def pm : K ⟶ N.L := y ≫ perm
def sz : K ⟶ N.L := z ≫ setify ≫ elems
def od : K ⟶ N.L := x ≫ ordered (leq N.U)
def so : K ⟶ N.L := x ≫ sort (leq N.U)
def sq : K ⟶ N.L := y ≫ subseq
-- `thinL(≤)` runs the one-pass thinning: each element bumped into the thinned rest keeps the lower of the two
def tl : K ⟶ N.L := x ≫ thinL (leq N.U)
def mg : K ⟶ N.L := K.U ≫ ⟨Λ ({(0, 1), (0, 5)} : K ⟶ N) ≫ elems, Λ ({(0, 2), (0, 3)} : K ⟶ N) ≫ elems⟩ ≫ merge (leq N.U)
def lp : K ⟶ N := ⟨({(0, 0), (1, 1)} : K ⟶ N), x⟩ ≫ loop plus
-- `at(i)`, positions from `0`, and a position past every array's end the empty relation; `drop(1) at(i) = at(i+1)`
def a0 : K ⟶ N := x ≫ «at» 0
def a1 : K ⟶ N := x ≫ «at» 1
def a2 : K ⟶ N := x ≫ «at» 2
def a3 : K ⟶ N := x ≫ «at» 3
def da0 : K ⟶ N := x ≫ drop {((), 1)} ≫ «at» 0
def da1 : K ⟶ N := x ≫ drop {((), 1)} ≫ «at» 1
def da2 : K ⟶ N := x ≫ drop {((), 1)} ≫ «at» 2
def e : K ⟶ N.L := {(0, [3, 1, 2]), (1, [])}
def e0 : K ⟶ N := e ≫ «at» 0
def e2 : K ⟶ N := e ≫ «at» 2
def e12 : K ⟶ N := e ≫ «at» 12
-- orders on demand (§a): each row runs its order on the pairs it compares; `R`'s strict converse as `<°` between the lengths
def Ls : K ⟶ N.L.L := {(0, [[1, 2], [3], [8]]), (1, [[5], [4, 6, 7], [9]])}
def G : K ⟶ N.L.P := K.U ≫ Λ (Ls ≫ ∋)
def R : N.L ⟶ N.L := length N.U ≫ leq N.U ≫ (length N.U)°
def p : N.L ⟶ N.L := dom (length N.U ≫ ({(1, 1)} : N ⟶ N))
def o1 : K ⟶ N.L := G ≫ est R
def o2 : K ⟶ N.L.L := G ≫ elems ≫ front R
def o3 : K ⟶ N.L.L := Ls ≫ filter p
def o4 : K ⟶ N.L.L := Ls ≫ takewhile p
def o5 : K ⟶ N.L.L := ({(0, [[3], [1, 2]]), (1, [[1, 2], [3]])} : K ⟶ N.L.L) ≫ ordered R
def o6 : K ⟶ N.L.L := Ls ≫ sort R
def o7 : K ⟶ N.L.L := Ls ≫ thinL R
def o8 : K ⟶ N.L.L := ⟨Ls ≫ sort R, ({(0, [[1, 2]]), (1, [[5]])} : K ⟶ N.L.L)⟩ ≫ merge R
def o9 : K ⟶ N := K.U ≫ Λ ({(0, 3), (0, 1), (1, 5)} : K ⟶ N) ≫ est (leq N.U)
def o10 : K ⟶ N.L := G ≫ est (length N.U ≫ («<» N.U)° ≫ (length N.U)°)
-- `concat` is `List.flatten`: order and duplicates kept
def w : K ⟶ N.L.L := ⟨⟨({(0, 3)} : K ⟶ N), Λ ({(0, 1)} : K ⟶ N) ≫ elems⟩ ≫ cons,
  ⟨Λ ({(0, 2)} : K ⟶ N) ≫ elems, Λ (Λ ({(0, 1)} : K ⟶ N) ≫ elems) ≫ elems⟩ ≫ cons⟩ ≫ cons
def d : K ⟶ N.L.L := K.U ≫ ⟨Λ ({(0, 1)} : K ⟶ N) ≫ elems, ⟨Λ ({(1, 1)} : K ⟶ N) ≫ elems,
  Λ (Λ ({(0, 1)} : K ⟶ N) ≫ elems) ≫ elems⟩ ≫ cons⟩ ≫ cons
def e' : K ⟶ N.L.L := K.U ≫ Λ (⟨({(0, 3)} : K ⟶ N), Λ ({(0, 1)} : K ⟶ N) ≫ elems⟩ ≫ cons) ≫ elems
def wc : K ⟶ N.L := w ≫ concat
def dc : K ⟶ N.L := d ≫ concat
def ec : K ⟶ N.L := e' ≫ concat
-- a converse of a call: `perm°`, and `f°` of a definition `f` is the converse of `f`'s body
def f : K ⟶ N.L := y
def v1 : K ⟶ N.L := y ≫ perm°
def v2 : K ⟶ N.L := y ≫ (f° ≫ y)°

/--
error: rel_program Rel.Lang.Test.lists.prog: i1: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
c1: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
c2: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
sn: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
us: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
ic: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
pm: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
od: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
so: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
sq: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
mg: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
lp: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
o1: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
o3: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
o5: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
o6: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
o8: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
o9: a leaf on demand ran with its domain unknown
o10: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
wc: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
dc: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
ec: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
v1: a leaf on demand ran with its domain unknown
---
error: `Rel.Lang.Test.lists.prog`: its statement uses [Rel.Lang.Program], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
#rel_compile prog

-- `v1` (`perm°`) compiles to a `Decl`, not a run (`prog.v1 : Decl`): no rows to compare
#guard (prog.i1.map (·.toList.isPerm [(0, [[], [3], [3, 1], [3, 1, 2]]), (1, [[], [1], [1, 5]])])).toOption == some true
#guard (prog.t1.map (·.toList.isPerm [(0, [[3, 1, 2], [1, 2], [2], []]), (1, [[1, 5], [5], []])])).toOption == some true
#guard (prog.c1.map (·.toList.isPerm [(0, [3, 1, 2, 7]), (1, [1, 5, 8, 9])])).toOption == some true
#guard (prog.c2.map (·.toList.isPerm [(0, ([], [3, 1, 2])), (0, ([3], [1, 2])), (0, ([3, 1], [2])), (0, ([3, 1, 2], [])),
  (1, ([], [1, 5])), (1, ([1], [5])), (1, ([1, 5], []))])).toOption == some true
#guard (prog.zp.map (·.toList.isPerm [(0, [(3, 7)]), (1, [(1, 8), (5, 9)])])).toOption == some true
#guard (prog.sn.map (·.toList.isPerm [(0, [3, 1, 2, 4]), (1, [1, 5, 6])])).toOption == some true
#guard (prog.us.map (·.toList.isPerm [(0, ([3, 1], 2)), (1, ([1], 5))])).toOption == some true
#guard (prog.dm.map (·.toList.isPerm [(0, [3, 1]), (1, [1])])).toOption == some true
#guard (prog.ic.map (·.toList.isPerm [(0, [3, 3, 1, 3, 1, 2]), (1, [1, 1, 5])])).toOption == some true
#guard (prog.pm.map (·.toList.isPerm [(0, [7]), (1, [8, 9]), (1, [9, 8])])).toOption == some true
#guard (prog.sz.map (·.toList.isPerm [(0, [1, 2, 3])])).toOption == some true
#guard (prog.od.map (·.toList.isPerm [(1, [1, 5])])).toOption == some true
#guard (prog.so.map (·.toList.isPerm [(0, [1, 2, 3]), (1, [1, 5])])).toOption == some true
#guard (prog.sq.map (·.toList.isPerm [(0, []), (0, [7]), (1, []), (1, [8]), (1, [8, 9]), (1, [9])])).toOption == some true
#guard (prog.tl.map (·.toList.isPerm [(0, [1]), (1, [1])])).toOption == some true
#guard (prog.mg.map (·.toList.isPerm [(0, [1, 2, 3, 5]), (1, [])])).toOption == some true
#guard (prog.lp.map (·.toList.isPerm [(0, 6), (1, 7)])).toOption == some true
#guard (prog.a0.map (·.toList.isPerm [(0, 3), (1, 1)])).toOption == some true
#guard (prog.a1.map (·.toList.isPerm [(0, 1), (1, 5)])).toOption == some true
#guard (prog.a2.map (·.toList.isPerm [(0, 2)])).toOption == some true
#guard (prog.a3.map (·.toList.isPerm [])).toOption == some true
#guard (do let a ← prog.da0; let b ← prog.a1; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.da1; let b ← prog.a2; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.da2; let b ← prog.a3; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (prog.e0.map (·.toList.isPerm [(0, 3)])).toOption == some true
#guard (prog.e2.map (·.toList.isPerm [(0, 2)])).toOption == some true
#guard (prog.e12.map (·.toList.isPerm [])).toOption == some true
#guard (prog.o1.map (·.toList.isPerm [(0, [3]), (0, [8]), (1, [5]), (1, [9])])).toOption == some true
#guard (prog.o2.map (·.toList.isPerm [(0, [[3], [8]]), (1, [[5], [9]])])).toOption == some true
#guard (prog.o3.map (·.toList.isPerm [(0, [[3], [8]]), (1, [[5], [9]])])).toOption == some true
#guard (prog.o4.map (·.toList.isPerm [(0, []), (1, [[5]])])).toOption == some true
#guard (prog.o5.map (·.toList.isPerm [(0, [[3], [1, 2]])])).toOption == some true
#guard (prog.o6.map (·.toList.isPerm [(0, [[3], [8], [1, 2]]), (0, [[8], [3], [1, 2]]), (1, [[5], [9], [4, 6, 7]]),
  (1, [[9], [5], [4, 6, 7]])])).toOption == some true
#guard (prog.o7.map (·.toList.isPerm [(0, [[3]]), (0, [[8]]), (1, [[5]]), (1, [[9]])])).toOption == some true
#guard (prog.o8.map (·.toList.isPerm [(0, [[3], [8], [1, 2], [1, 2]]), (0, [[8], [3], [1, 2], [1, 2]]),
  (1, [[5], [9], [5], [4, 6, 7]]), (1, [[9], [5], [5], [4, 6, 7]])])).toOption == some true
#guard (prog.o9.map (·.toList.isPerm [(0, 1), (1, 5)])).toOption == some true
#guard (prog.o10.map (·.toList.isPerm [(0, [1, 2]), (1, [4, 6, 7])])).toOption == some true
#guard (prog.wc.map (·.toList.isPerm [(0, [3, 1, 2, 1])])).toOption == some true
#guard (prog.dc.map (·.toList.isPerm [(0, [1, 1]), (1, [1])])).toOption == some true
#guard (prog.ec.map (·.toList.isPerm [(0, [3, 1]), (1, [])])).toOption == some true
#guard (prog.v2.map (·.toList.isPerm [(0, [7]), (1, [8, 9])])).toOption == some true

end Rel.Lang.Test.lists
