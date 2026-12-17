import Rel.Lang.RelCompile

/-! The IO statements as plain Lean (`doc/rel-lean-subset.zh.typ` 其它语句), ported from `TestIO`'s `trades`: an
    `input t` is a parameter of each definition that reads it; a `test … where t ≜ L` is the definition applied to
    the table `L`, checked by `#guard`; `print … where` is `#eval`. -/

rel_module

namespace Rel.Lang.TestRelIO
open Rel Rel.Prog

/-- `obj N`; the old `obj K = {A,B,C}` is `N` too, its codes 0 1 2 -/
abbrev N : Obj := Obj.long
/-- the old `schema Trade = {sym : K, px : N, qty : N}`, written as the product it is, `(sym × px) × qty`: a projection
    or a literal at `schema [sym : N, …]` unfolds it to `Schema.objR`, which is no Rel vocabulary and has no `OfNat` -/
abbrev Trade : Obj := (N × N) × N
/-- the rows of `t` whose qty is above 100 (`100 < qty`), their sym and px. The old `filterBy` also renumbered the
    rows; `FrameCalc.filterBy` is typed at `Obj.long`, which `#rel_compile` refuses beside a named `N` (`unknown
    object 'long'`), so the rows keep their keys here -/
def big (t : N ⟶ Trade) : N ⟶ N × N := dom (t ≫ π₂ ≫ («<» (𝟙 : N ⟶ N))° ≫ ({(100, ())} : N ⟶ Obj.one)) ≫ t ≫ π₁
def bigPx (t : N ⟶ Trade) : N ⟶ N := big t ≫ π₂

/-- the tables of the old `where t ≜ …` -/
def t₁ : N ⟶ Trade := {(0, ((0, 10), 500)), (1, ((1, 20), 50))}
def t₂ : N ⟶ Trade := {(0, ((0, 10), 500)), (1, ((1, 20), 50)), (2, ((2, 30), 101))}
def t₃ : N ⟶ Trade := {(0, ((1, 20), 50))}
def t₄ : N ⟶ Trade := {(0, ((2, 7), 200))}
def big₁ : N ⟶ N × N := big t₁
def bigPx₂ : N ⟶ N := bigPx t₂
def sym₃ : N ⟶ N := t₃ ≫ π₁ ≫ π₁
def bigPx₄ : N ⟶ N := bigPx t₄

#rel_compile prog

-- by hand: qty 500 > 100 keeps row 0 only; with a third row of qty 101 rows 0 and 2 are kept
#guard (prog.big₁.map Tab.toList).toOption == some [(0, (0, 10))]
#guard (prog.bigPx₂.map Tab.toList).toOption == some [(0, 10), (2, 30)]
#guard (prog.sym₃.map Tab.toList).toOption == some [(0, 1)]
/-- info: some [(0, 7)] -/
#guard_msgs in
#eval (prog.bigPx₄.map Tab.toList).toOption

end Rel.Lang.TestRelIO
