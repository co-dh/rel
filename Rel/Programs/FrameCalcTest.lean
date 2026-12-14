import Rel.Programs.FrameCalc

rel_module

/-! One `#guard` per row of `Rel.Programs.FrameCalc` that no theorem describes (`doc/rel-lean-subset.zh.typ` E4), on a
    four-row fixture `x` (`v = 5 3 5 1`), against values worked by hand. Its own module, because one `#rel_compile` of
    the library and its fixtures runs past a declaration's heartbeats.
    No `.den` (warnings): `t2` `tm1` `rg` `fb` `nu` by the prelude's `asc` (`nu` also leaves `Obj.prod` `Prod.snd`),
    `fo` by `«at»`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Programs.FrameCalcTest

def x : Obj.long ⟶ Obj.long := {(0, 5), (1, 3), (2, 5), (3, 1)}
def c : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) x
def t2 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} x
def tm1 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) {((), -1)} x
def d1 : Obj.long ⟶ Obj.long := Drop (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} x

def rg : Obj.long ⟶ Obj.long := range (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} {((), 3)} x
def fb : Obj.long ⟶ Obj.long := filterBy (𝟙 : Obj.long ⟶ Obj.long) ({(5, 5)} : Obj.long ⟶ Obj.long) x
def rl : Obj.long ⟶ Obj.long := rolling (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} (L x ≫ Rel.Prelude.sum) x
def cs : Obj.long ⟶ Obj.long := cumSum x
def sh : Obj.long ⟶ Obj.one + Obj.long := shift {((), 1)} x
def df : Obj.long ⟶ Obj.one + Obj.long := diff {((), 1)} x
def nx : Obj.long ⟶ Obj.one + Obj.long := next {((), 1)} x

def fo : Obj.one ⟶ Obj.one + Obj.long := firstOrNothing x
def lo : Obj.one ⟶ Obj.one + Obj.long := lastOrNothing (𝟙 : Obj.long ⟶ Obj.long) x
def nu : Obj.one ⟶ Obj.long := nulls (𝟙 : Obj.long ⟶ Obj.long) (𝟙 : Obj.one + Obj.long ⟶ Obj.one + Obj.long) nx
def fi : Obj.long ⟶ Obj.one + Obj.long := fills (𝟙 : Obj.long ⟶ Obj.long) nx
def hs : Obj.long ⟶ Obj.long × Obj.long := hstack (𝟙 : Obj.long ⟶ Obj.long) x cs
def nl2 : Obj.long ⟶ Obj.one + Obj.long := nullLift2 plus sh nx


#rel_compile prog

#guard (prog.nu.map Tab.toList).toOption == some [((), 1)]
#guard (prog.fi.map Tab.toList).toOption == some [(0, .inr 3), (1, .inr 5), (2, .inr 1), (3, .inr 1)]
#guard (prog.x.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 5), (3, 1)]
#guard (prog.c.map Tab.toList).toOption == some [((), 4)]
#guard (prog.t2.map Tab.toList).toOption == some [(0, 5), (1, 3)]
#guard (prog.tm1.map Tab.toList).toOption == some [(0, 1)]
#guard (prog.d1.map Tab.toList).toOption == some [(0, 3), (1, 5), (2, 1)]
#guard (prog.rg.map Tab.toList).toOption == some [(0, 3), (1, 5)]
#guard (prog.fb.map Tab.toList).toOption == some [(0, 5), (1, 5)]
#guard (prog.rl.map Tab.toList).toOption == some [(0, 5), (1, 8), (2, 8), (3, 6)]
#guard (prog.cs.map Tab.toList).toOption == some [(0, 5), (1, 8), (2, 13), (3, 14)]
#guard (prog.sh.map Tab.toList).toOption == some [(0, .inl ()), (1, .inr 5), (2, .inr 3), (3, .inr 5)]
#guard (prog.df.map Tab.toList).toOption == some [(0, .inl ()), (1, .inr (-2)), (2, .inr 2), (3, .inr (-4))]
#guard (prog.nx.map Tab.toList).toOption == some [(0, .inr 3), (1, .inr 5), (2, .inr 1), (3, .inl ())]
#guard (prog.fo.map Tab.toList).toOption == some [((), .inr 5)]
#guard (prog.lo.map Tab.toList).toOption == some [((), .inr 1)]
#guard (prog.hs.map Tab.toList).toOption == some [(0, 5, 5), (1, 3, 8), (2, 5, 13), (3, 1, 14)]
#guard (prog.nl2.map Tab.toList).toOption == some [(0, .inl ()), (1, .inr 10), (2, .inr 4), (3, .inl ())]

end Rel.Programs.FrameCalcTest
