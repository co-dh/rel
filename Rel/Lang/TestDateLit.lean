module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! q's `date` atom and the `char` atom in a `rel_module`: a day is its integer, days since 1970-01-01, proleptic
    Gregorian; a text `[C]` is written with Char literals, each its byte. The date and time literals (`2024.01.15`,
    `2024.01.15D12:30:00.5`), the text literals `"…"`, the settling of a literal by its verbs and the printing of a day
    are the text front end's and have no `rel_module` form. The readers
    of the day and of the char word are checked below on every value. -/

namespace Rel.Lang.TestDateLit
open Rel Rel.Prog Rel.Prelude Rel.Db.Csv

-- the CSV writer's day text at `.` read back by the literal's reader, on every day of the years 0001–9999
-- (0001-01-01 = -719162, 9999-12-31 = 2932896), and on no day outside them
#guard (List.range 3652059).all fun k => let z := (k : Int) - 719162; ymd (dayText z) == some z
#guard [-719163, 2932897].all fun z => ymd (dayText z) == none
#guard dayText 19737 == bytes "2024.01.15"

-- every byte's char word in its octal form read back by the `char` atom's reader, and a plain letter
#guard (List.range 256).all fun b => Rel.Lang.charOf (bytes s!"\"\\{b / 64}{b / 8 % 8}{b % 8}\"") == some b
#guard Rel.Lang.charOf (bytes "\"N\"") == some 78
#guard [bytes "\"\\400\"", bytes "\"\\08\"", bytes "\"\"\"", bytes "N"].all (Rel.Lang.charOf · == none)

/-- 2024.01.15, 1969.12.31, 2024.02.29, 1970.01.01, 1900.01.01, 2000.02.29: 2024-01-01 is 54·365 + 13 leap days
    (1972…2020) = 19723, so 2024.02.29 = 19723 + 31 + 28; 2000.02.29 = 10957 + 59; 1900.01.01 = -(70·365 + 17) -/
abbrev D : Obj := .atom .date
def d : Obj.long ⟶ D := {(0, 19737), (1, -1), (2, 19782), (3, 0), (4, -25567), (5, 11016)}
/-- `<` at `date`: `d(i) < d(j)` for some `j`, every `i` but the largest, 2 (19782) -/
def before : Obj.long ⟶ Obj.long := Row.dom (d ≫ «<» 𝟙 ≫ d°)

/-- Char literals are bytes: "NY" 78 89; "TK, main" 84 75 44 32 109 97 105 110; a quote 34 and a backslash 92 -/
abbrev C : Obj := .atom .char
def t : Obj.long ⟶ C.L :=
  {(0, ['N', 'Y']), (1, ['T', 'K', ',', ' ', 'm', 'a', 'i', 'n']), (2, ['a', '"', 'b', '\\', 'c']), (4, [])}
def codes : Obj.long ⟶ C.L := {(0, [78, 89]), (1, [84, 75, 44, 32, 109, 97, 105, 110]), (2, [97, 34, 98, 92, 99]), (4, [])}

/-- warning: #rel_compile: no `Rel.Lang.TestDateLit.t.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Obj.arr, UInt8.instOfNat] -/
#guard_msgs in
#rel_compile prog

#guard (prog.before.map Tab.toList).toOption == some [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5)]
#guard (do pure ((← prog.t.map Tab.toList) == (← prog.codes.map Tab.toList))).toOption == some true

end Rel.Lang.TestDateLit
