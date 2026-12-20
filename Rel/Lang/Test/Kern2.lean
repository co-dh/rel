module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The kernel path (`GenK`, steps T2, T3): every node of `kernT2` has a kernel body, so the program runs on the
    five kernels. Each old `test e = literal` is the literal as a definition `eE`, compared by value as a set (a
    table's rows come in its own order: `rd`'s by value). -/

rel_module

namespace Rel.Lang.Test.kernT2
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5
def r : N ⟶ N := {(1, 2), (2, 3), (3, 3)}
def s : N ⟶ N := {(2, 1), (3, 4), (3, 3)}
def c : N ⟶ N := r ≫ s
def v : N ⟶ N := r°
def m : N ⟶ N := r ⊓ s°
def j : N ⟶ N := r ⊔ s
def d : N ⟶ N := r - s°
def dr : N ⟶ N := dom r
def rr : N ⟶ N := ran r
def i : N ⟶ N := r ≫ 𝟙
def z : N ⟶ N := r ≫ ⊥
def p : N ⟶ N × N := {(1, (2, 3)), (2, (3, 3)), (2, (4, 4))}
def q : N ⟶ N × N := {(2, (3, 3)), (5, (1, 1))}
def pc : N ⟶ N := p ≫ p° ≫ r
def pv : N × N ⟶ N := p°
def pm : N ⟶ N × N := p ⊓ q
def pj : N ⟶ N × N := p ⊔ q
def pd : N ⟶ N × N := p - q
def pdom : N ⟶ N := dom p
def pran : N × N ⟶ N × N := ran p
-- T3: `⊤ π₁ π₂ ⟨R,S⟩ × \ /`, `ν`, `μ`
def t : N ⟶ N := r ≫ ⊤ ≫ s°
def o1 : N ⟶ N := p ≫ π₁
def o2 : N ⟶ N := p ≫ π₂
def pr : N ⟶ N × N := ⟨r, s°⟩
def px : N × N ⟶ N × N := r × s
def ld : N ⟶ N := N.U ≫ (r \ s) ≫ N.U
def rd : N ⟶ N := N.U ≫ (s / r) ≫ N.U
def pl : N × N ⟶ N := p \ r
def fn : N ⟶ N := Core.Rel.nu fun X => (r ⊔ s) ⊓ X ≫ X
def fm : N ⟶ N := Core.Rel.mu fun X => r ⊔ X ≫ r
def plRan : N × N ⟶ N := ran p ≫ pl
def plOff : N × N ⟶ N := ({((0, 0), (0, 0))} : N × N ⟶ N × N) ≫ pl
-- the rows worked by hand from each definition's relations, not read from a run
def cE : N ⟶ N := {(1, 1), (2, 3), (2, 4), (3, 3), (3, 4)}
def vE : N ⟶ N := {(2, 1), (3, 2), (3, 3)}
def mE : N ⟶ N := {(1, 2), (3, 3)}
def jE : N ⟶ N := {(1, 2), (2, 1), (2, 3), (3, 3), (3, 4)}
def dE : N ⟶ N := {(2, 3)}
def drE : N ⟶ N := {(1, 1), (2, 2), (3, 3)}
def rrE : N ⟶ N := {(2, 2), (3, 3)}
def iE : N ⟶ N := {(1, 2), (2, 3), (3, 3)}
-- `p p°` is `{(1,1),(2,2)}`, then `r`
def pcE : N ⟶ N := {(1, 2), (2, 3)}
def pvE : N × N ⟶ N := {((2, 3), 1), ((3, 3), 2), ((4, 4), 2)}
def pmE : N ⟶ N × N := {(2, (3, 3))}
def pjE : N ⟶ N × N := {(1, (2, 3)), (2, (3, 3)), (2, (4, 4)), (5, (1, 1))}
def pdE : N ⟶ N × N := {(1, (2, 3)), (2, (4, 4))}
def pdomE : N ⟶ N := {(1, 1), (2, 2)}
def pranE : N × N ⟶ N × N := {((2, 3), (2, 3)), ((3, 3), (3, 3)), ((4, 4), (4, 4))}
-- `dom(r) × dom(s)`: `{1,2,3} × {2,3}`
def tE : N ⟶ N := {(1, 2), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3)}
def o1E : N ⟶ N := {(1, 2), (2, 3), (2, 4)}
def o2E : N ⟶ N := {(1, 3), (2, 3), (2, 4)}
def prE : N ⟶ N × N := {(1, (2, 2)), (3, (3, 3))}
def pxE : N × N ⟶ N × N := {((1, 2), (2, 1)), ((1, 3), (2, 3)), ((1, 3), (2, 4)), ((2, 2), (3, 1)), ((2, 3), (3, 3)),
  ((2, 3), (3, 4)), ((3, 2), (3, 1)), ((3, 3), (3, 3)), ((3, 3), (3, 4))}
-- `x (r\s) y` iff every `a` with `a r x` has `a s y`: `2` and `3` (`r`'s range) reach no `y`, the others all
def ldE : N ⟶ N := {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
  (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)}
-- `x (s/r) y` iff `x s z` for every `z` with `y r z`: `y` off `dom(r)` is reached from every `x`
def rdE : N ⟶ N := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4),
  (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (3, 2), (3, 3)}
-- `p\r` on `ran(p)`, and on one pair off it (which reaches every `y`); its other 32 such pairs are not written
def plRanE : N × N ⟶ N := {((2, 3), 2), ((3, 3), 3), ((4, 4), 3)}
def plOffE : N × N ⟶ N := {((0, 0), 0), ((0, 0), 1), ((0, 0), 2), ((0, 0), 3), ((0, 0), 4), ((0, 0), 5)}
-- the greatest `X ⊑ r ∪ s` with `X ⊑ X X`: one step from `r ∪ s` leaves these, which are stable
def fnE : N ⟶ N := {(2, 3), (3, 3), (3, 4)}
-- `r`'s transitive closure
def fmE : N ⟶ N := {(1, 2), (1, 3), (2, 3), (3, 3)}

/--
error: #rel_compile: no `Rel.Lang.Test.kernT2.ld.den`: #rel_compile reify: `Rel.Lang.Test.kernT2.ld`: no object of the term (Tm.call
      [] `Rel.Lang.Test.kernT2.r none [] prog.r.s).ldiv
  (Tm.call [] `Rel.Lang.Test.kernT2.s none [] prog.s.s) Tm.id Tm.id is fixed by the Lean term
---
error: #rel_compile: no `Rel.Lang.Test.kernT2.rd.den`: #rel_compile reify: `Rel.Lang.Test.kernT2.rd`: no object of the term (Tm.call
      [] `Rel.Lang.Test.kernT2.s none [] prog.s.s).rdiv
  (Tm.call [] `Rel.Lang.Test.kernT2.r none [] prog.r.s) Tm.id Tm.id is fixed by the Lean term
---
error: #rel_compile: no `Rel.Lang.Test.kernT2.pl.den`: #rel_compile reify: `Rel.Lang.Test.kernT2.pl`: no object of the term (Tm.call
      [] `Rel.Lang.Test.kernT2.p none [] prog.p.s).ldiv
  (Tm.call [] `Rel.Lang.Test.kernT2.r none [] prog.r.s) Tm.id Tm.id is fixed by the Lean term
---
error: #rel_compile: no `Rel.Lang.Test.kernT2.plRan.den`: #rel_compile reify: `Rel.Lang.Test.kernT2.plRan`: no object of the term ((Tm.prim
          ranRow).arg
      (Tm.call [] `Rel.Lang.Test.kernT2.p none [] prog.p.s)).comp
  ((Tm.call [] `Rel.Lang.Test.kernT2.p none [] prog.p.s).ldiv (Tm.call [] `Rel.Lang.Test.kernT2.r none [] prog.r.s)
    Tm.id Tm.id) is fixed by the Lean term
---
error: #rel_compile: no `Rel.Lang.Test.kernT2.plOff.den`: #rel_compile reify: `Rel.Lang.Test.kernT2.plOff`: no object of the term (Tm.val
      (Gen.relV (Obj.atom QAtomicType.i64 × Obj.atom QAtomicType.i64)
          (Obj.atom QAtomicType.i64 × Obj.atom QAtomicType.i64) (USize.ofNat 1)
          (Gen.pairV false (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
            (Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯) (Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯))
          (Gen.pairV false (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
            (Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯) (Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯))).1).comp
  ((Tm.call [] `Rel.Lang.Test.kernT2.p none [] prog.p.s).ldiv (Tm.call [] `Rel.Lang.Test.kernT2.r none [] prog.r.s)
    Tm.id Tm.id) is fixed by the Lean term
-/
#guard_msgs in
#rel_compile prog

#guard (prog.r.map Tab.toList).toOption == some [(1, 2), (2, 3), (3, 3)]
#guard (prog.s.map Tab.toList).toOption == some [(2, 1), (3, 3), (3, 4)]
#guard (prog.z.map Tab.toList).toOption == some []
#guard (prog.p.map Tab.toList).toOption == some [(1, (2, 3)), (2, (3, 3)), (2, (4, 4))]
#guard (prog.q.map Tab.toList).toOption == some [(2, (3, 3)), (5, (1, 1))]
#guard (do pure ((← prog.c.map Tab.toList).isPerm (← prog.cE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.v.map Tab.toList).isPerm (← prog.vE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.m.map Tab.toList).isPerm (← prog.mE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.j.map Tab.toList).isPerm (← prog.jE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.d.map Tab.toList).isPerm (← prog.dE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.dr.map Tab.toList).isPerm (← prog.drE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rr.map Tab.toList).isPerm (← prog.rrE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.i.map Tab.toList).isPerm (← prog.iE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pc.map Tab.toList).isPerm (← prog.pcE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pv.map Tab.toList).isPerm (← prog.pvE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pm.map Tab.toList).isPerm (← prog.pmE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pj.map Tab.toList).isPerm (← prog.pjE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pd.map Tab.toList).isPerm (← prog.pdE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pdom.map Tab.toList).isPerm (← prog.pdomE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pran.map Tab.toList).isPerm (← prog.pranE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.t.map Tab.toList).isPerm (← prog.tE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.o1.map Tab.toList).isPerm (← prog.o1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.o2.map Tab.toList).isPerm (← prog.o2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pr.map Tab.toList).isPerm (← prog.prE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.px.map Tab.toList).isPerm (← prog.pxE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.ld.map Tab.toList).isPerm (← prog.ldE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rd.map Tab.toList).isPerm (← prog.rdE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.plRan.map Tab.toList).isPerm (← prog.plRanE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.plOff.map Tab.toList).isPerm (← prog.plOffE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.fn.map Tab.toList).isPerm (← prog.fnE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.fm.map Tab.toList).isPerm (← prog.fmE.map Tab.toList))).toOption == some true

-- not vacuous: the kernel tables have rows
#guard (prog.c.map (·.n.toNat)).toOption == some 5
#guard [prog.t, prog.o1, prog.ld, prog.fn, prog.fm].all fun x => (x.map (·.n.toNat)).toOption.any (0 < ·)
#guard (prog.pr.map (·.n.toNat)).toOption.any (0 < ·)
#guard (prog.px.map (·.n.toNat)).toOption.any (0 < ·)

end Rel.Lang.Test.kernT2
