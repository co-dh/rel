module public import Rel.Lang.RelCompile
 public meta import Rel.Lang.RelCompile  public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! The text rows of the frame library (`doc/dataframe-design.zh.typ` F3). `splitOn` and `match`/`matchAll` against
    rows worked by hand are `Rel.Programs.FrameCalcTest`'s `so so2 mt ma` (the old `frameText` block's four tests, on
    coded texts). Here `ymd` (q's `"D"$`): a text to the day it spells, both separators, no row for a text that
    spells none. A text is a list of code points of `char`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Lang.TestFrameText

#guard Db.Csv.daysFrom 2024 1 15 = 19737
#guard ["2024.01.15", "2024-01-15", "2024.01-15", "2024.02.30", "24.01.15", "2024/01/15"].map
  (Db.Csv.ymd ·.toUTF8.toList) == [some 19737, some 19737, none, none, none, none]

abbrev C : Obj := .atom .char
abbrev D : Obj := .atom .date
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5

def txt : N ⟶ C.L := {(0, ['2', '0', '2', '4', '.', '0', '1', '.', '1', '5']), (1, ['2', '0', '2', '4', '-', '0', '1', '-', '1', '5']),
  (2, ['2', '0', '2', '4', '.', '0', '2', '.', '3', '0']), (3, ['2', '0', '2', '4', '.', '0', '1', '-', '1', '5']),
  (4, ['1', '5', '/', '0', '1', '/', '2', '0', '2', '4']), (5, ['2', '0', '0', '0', '.', '0', '2', '.', '2', '9'])}
def days : N ⟶ D := txt ≫ Row.ymd

/--
error: #rel_compile: no `Rel.Lang.TestFrameText.days.den`: #rel_compile reify: `Rel.Lang.TestFrameText.days`: no constructor of `Tm`, row law or definition reads it: ymdDen
  C.L D
-/
#guard_msgs in
#rel_compile prog

-- 2024.01.15 is day 19737, 2000.02.29 day 11016
#guard (prog.days.map Tab.toList).toOption == some [(0, 19737), (1, 19737), (5, 11016)]

end Rel.Lang.TestFrameText
