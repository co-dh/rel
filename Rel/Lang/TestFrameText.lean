import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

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

-- char literal once GEN-M3's RelAttr change lands: "2024.01.15" "2024-01-15" "2024.02.30" "2024.01-15" "15/01/2024"
-- "2000.02.29"
def txt : N ⟶ C.L := {(0, [50, 48, 50, 52, 46, 48, 49, 46, 49, 53]), (1, [50, 48, 50, 52, 45, 48, 49, 45, 49, 53]),
  (2, [50, 48, 50, 52, 46, 48, 50, 46, 51, 48]), (3, [50, 48, 50, 52, 46, 48, 49, 45, 49, 53]),
  (4, [49, 53, 47, 48, 49, 47, 50, 48, 50, 52]), (5, [50, 48, 48, 48, 46, 48, 50, 46, 50, 57])}
def days : N ⟶ D := txt ≫ Row.ymd

#rel_compile prog

-- 2024.01.15 is day 19737, 2000.02.29 day 11016
#guard (prog.days.map Tab.toList).toOption == some [(0, 19737), (1, 19737), (5, 11016)]

end Rel.Lang.TestFrameText
