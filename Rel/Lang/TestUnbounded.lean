module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

rel_module

/-! The unbounded number object (`N`, universe `𝟙`: every `Int64` is an element, so nothing of it is
    materialised): `succ`, `plus`, `<` and the rows on it read only what their context bounds. Expected rows worked
    by hand, on the 4-row frame `x` (position ↦ value) and the set `p` = {2,5,7,9}. Not ported: `unboundedBad` (the
    old run's error text for a lone `<`, a `rel_program` front-end message) -/

namespace Rel.Lang.TestUnbounded
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def x : N ⟶ N := {(0, 30), (1, 10), (2, 40), (3, 20)}
def p : N ⟶ N := {(2, 2), (5, 5), (7, 7), (9, 9)}
def xs : Obj.one ⟶ N.L := {((), [5, 0, 7, 0])}
def big : N ⟶ N := {(3, 3), (5, 5), (7, 7)}
def sp : N ⟶ N := dom x ≫ succ 𝟙
def dbl : N ⟶ N := x ≫ pair 𝟙 𝟙 ≫ plus
def tk : N ⟶ N := dom («<» 𝟙 ≫ ({(2, 2)} : N ⟶ N)) ≫ x
def ps : Obj.one ⟶ N.L := xs ≫ positions 𝟙 big
def pss : Obj.one ⟶ N.L := ps ≫ setify ≫ E (succ 𝟙) ≫ elems
def lt2 : N ⟶ N := dom x ≫ «<» 𝟙 ≫ dom x
def gt : N ⟶ N := p ≫ («<» 𝟙)° ≫ p
def ge : N ⟶ N := p ≫ (leq 𝟙)° ≫ p
def pl : N ⟶ N := p ≫ pair p p ≫ plus
def len : Obj.one ⟶ N := xs ≫ length 𝟙
def rank : N ⟶ N := p ≫ Λ ((«<» 𝟙)° ≫ p) ≫ elems ≫ length 𝟙
def wh : N ⟶ N := rank°

#rel_compile prog

-- by hand: `sp` each position to the next; `dbl` each value doubled; `tk` (take 2) the positions below 2; `5 0 7 0`
-- has its elements of {3,5,7} at positions 0 and 2, `pss` those plus one; `lt2` the pairs of positions in order;
-- `gt`, `ge` the pairs of `p` in descending (or equal) order; `pl` each element doubled; `len` 4 elements; `rank`
-- each element of `p` to the count of elements below it, `wh` its converse
#guard (prog.sp.map (·.toList.isPerm [(0, 1), (1, 2), (2, 3), (3, 4)])).toOption == some true
#guard (prog.dbl.map (·.toList.isPerm [(0, 60), (1, 20), (2, 80), (3, 40)])).toOption == some true
#guard (prog.tk.map (·.toList.isPerm [(0, 30), (1, 10)])).toOption == some true
#guard (prog.ps.map (·.toList.isPerm [((), [0, 2])])).toOption == some true
#guard (prog.pss.map (·.toList.isPerm [((), [1, 3])])).toOption == some true
#guard (prog.lt2.map (·.toList.isPerm [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])).toOption == some true
#guard (prog.gt.map (·.toList.isPerm [(5, 2), (7, 2), (7, 5), (9, 2), (9, 5), (9, 7)])).toOption == some true
#guard (prog.ge.map (·.toList.isPerm [(2, 2), (5, 2), (5, 5), (7, 2), (7, 5), (7, 7), (9, 2), (9, 5), (9, 7), (9, 9)])).toOption == some true
#guard (prog.pl.map (·.toList.isPerm [(2, 4), (5, 10), (7, 14), (9, 18)])).toOption == some true
#guard (prog.len.map (·.toList.isPerm [((), 4)])).toOption == some true
#guard (prog.rank.map (·.toList.isPerm [(2, 0), (5, 1), (7, 2), (9, 3)])).toOption == some true
#guard (prog.wh.map (·.toList.isPerm [(0, 2), (1, 5), (2, 7), (3, 9)])).toOption == some true

end Rel.Lang.TestUnbounded
