module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! One `#guard` per row of `Rel.Programs.FrameCalc` that no theorem describes (`doc/rel-lean-subset.zh.typ` E4), on a
    four-row fixture `x` (`v = 5 3 5 1`), against values worked by hand. Its own module, because one `#rel_compile` of
    the library and its fixtures runs past a declaration's heartbeats.
    No `.den` (warnings): `fb` `nu` by the prelude's `asc` (`nu` also leaves `Obj.prod` `Prod.snd`), `fo` and `t2` `tm1`
    `d1` `rd1` `rg` by `«at»`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Programs.FrameCalcTest

def x : Obj.long ⟶ Obj.long := {(0, 5), (1, 3), (2, 5), (3, 1)}
def c : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) x
def t2 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} x
def tm1 : Obj.long ⟶ Obj.long := RTake (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} x
def d1 : Obj.long ⟶ Obj.long := Drop (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} x
def rd1 : Obj.long ⟶ Obj.long := RDrop (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} x

def rg : Obj.long ⟶ Obj.long := range (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} {((), 3)} x
def fb : Obj.long ⟶ Obj.long := filterBy (𝟙 : Obj.long ⟶ Obj.long) ({(5, 5)} : Obj.long ⟶ Obj.long) x
def rl : Obj.long ⟶ Obj.long := rolling (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} (L x ≫ sum) x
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
-- `TestFrameCols`' lists of keys `A B C` coded `0 1 2`: `A B` is a piece of rows 0 and 2
def cK : Obj.long ⟶ Obj.long.L := {(0, [0, 1, 2]), (1, [1, 0]), (2, [2, 0, 1])}
def ct : Obj.long ⟶ Obj.long := Row.dom (cK ≫ contains ({([0, 1], [0, 1])} : Obj.long.L ⟶ Obj.long.L))
-- `TestFrameText`'s texts, lists of `char`
abbrev C : Obj := .atom .char
def tx : Obj.long ⟶ C.L := {(0, ['a', ',', 'b']), (1, ['a', ',', ',', 'b']), (2, []), (3, ['a', 'b', ',']), (4, ['5'])}
def so : Obj.long ⟶ C.L.L := tx ≫ splitOn ({([','], [','])} : C.L ⟶ C.L)
def tx2 : Obj.long ⟶ C.L := {(0, ['a', 'b', 'a', 'b', 'a']), (1, ['a', 'b', 'a', 'b']), (2, ['x', 'a', 'b', 'a', 'y'])}
def so2 : Obj.long ⟶ C.L.L := tx2 ≫ splitOn ({(['a', 'b', 'a'], ['a', 'b', 'a'])} : C.L ⟶ C.L)
-- the automaton's input coded: a digit is itself, `a` is 10 (its transition table is indexed by the code)
-- `[0-9]+`: state 0 the start, 1 after a digit, 1 accepting
def dfa : Obj.long × Obj.long ⟶ Obj.long := {((0, 0), 1), ((1, 0), 1), ((0, 1), 1), ((1, 1), 1), ((0, 2), 1), ((1, 2), 1), ((0, 3), 1), ((1, 3), 1), ((0, 4), 1), ((1, 4), 1), ((0, 5), 1), ((1, 5), 1), ((0, 6), 1), ((1, 6), 1), ((0, 7), 1), ((1, 7), 1), ((0, 8), 1), ((1, 8), 1), ((0, 9), 1), ((1, 9), 1)}
def nums : Obj.long ⟶ Obj.long.L := {(0, [2, 0, 2, 4]), (1, [1, 2, 10]), (2, []), (3, [7]), (4, [10, 1])}
def acc : Obj.long ⟶ Obj.long := {(1, 1)}
def q0 : Obj.one ⟶ Obj.long := {((), 0)}
def mt : Obj.long ⟶ Obj.long := Row.dom (nums ≫ «match» dfa q0 acc)
def ma : Obj.long ⟶ Obj.long.L := nums ≫ matchAll dfa q0 acc


#rel_compile prog

#guard (prog.nu.map Tab.toList).toOption == some [((), 1)]
#guard (prog.fi.map Tab.toList).toOption == some [(0, .inr 3), (1, .inr 5), (2, .inr 1), (3, .inr 1)]
#guard (prog.x.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 5), (3, 1)]
#guard (prog.c.map Tab.toList).toOption == some [((), 4)]
#guard (prog.t2.map Tab.toList).toOption == some [(0, 5), (1, 3)]
#guard (prog.tm1.map Tab.toList).toOption == some [(0, 1)]
#guard (prog.d1.map Tab.toList).toOption == some [(0, 3), (1, 5), (2, 1)]
#guard (prog.rd1.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 5)]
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
#guard (prog.ct.map Tab.toList).toOption == some [(0, 0), (2, 2)]
-- `,` cuts: "a,,b" has an empty piece between the commas, "ab," an empty last piece, "" one empty piece
#guard (prog.so.map Tab.toList).toOption ==
  some [(0, [['a'], ['b']]), (1, [['a'], [], ['b']]), (2, [[]]), (3, [['a', 'b'], []]), (4, [['5']])]
-- leftmost non-overlapping: "ababa" at "aba" is "" then "ba"; "abab" is "" "b"; "xabay" is "x" "y"
#guard (prog.so2.map Tab.toList).toOption == some [(0, [[], ['b', 'a']]), (1, [[], ['b']]), (2, [['x'], ['y']])]
-- "2024" and "7" are digits only; "" ends in the start state 0, not accepting
#guard (prog.mt.map Tab.toList).toOption == some [(0, 0), (3, 3)]
-- every digit run, every piece of one included: "12a" has "1" "2" "12", "a1" has "1"
#guard (do pure ((← prog.ma.map Tab.toList).isPerm [(0, [2]), (0, [0]), (0, [4]), (0, [2, 0]), (0, [0, 2]), (0, [2, 4]),
  (0, [2, 0, 2]), (0, [0, 2, 4]), (0, [2, 0, 2, 4]), (1, [1]), (1, [2]), (1, [1, 2]), (3, [7]), (4, [1])])).toOption == some true

end Rel.Programs.FrameCalcTest
