module

public import Rel.Lang.RelCompile
public import Rel.Programs.FrameCalc.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.FrameCalc.Compile

@[expose] public section

/-! The IO statements as plain Lean (`doc/rel-lean-subset.zh.typ` 其它语句), ported from `TestIO`'s `trades`: an
    `input t` is a parameter of each definition that reads it; a `test … where t ≜ L` is the definition applied to
    the table `L`, checked by `#guard`; `print … where` is `#eval`. -/

rel_module

namespace Rel.Lang.TestRelIO
open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

/-- `obj N`; the old `obj K = {A,B,C}` is `N` too, its codes 0 1 2 -/
abbrev N : Obj := Obj.long
/-- the old `schema Trade = {sym : K, px : N, qty : N}`, written as the product it is, `(sym × px) × qty`: a projection
    or a literal at `schema [sym : N, …]` unfolds it to `Schema.objR`, which is no Rel vocabulary and has no `OfNat` -/
abbrev Trade : Obj := (N × N) × N
/-- the rows of `t` whose qty is above 100 (`100 < qty`), renumbered (`filterBy`), their sym and px: `filterBy` is
    typed at `Obj.long`, which `N` is -/
def big {K : Obj} (t : N ⟶ (K × N) × N) : N ⟶ K × N :=
  filterBy 𝟙 (dom (π₂ ≫ («<» 𝟙)° ≫ ({(100, ())} : N ⟶ Obj.one))) t ≫ π₁
def bigPx {K : Obj} (t : N ⟶ (K × N) × N) : N ⟶ N := big t ≫ π₂
/-- the old `tradesIO.pxOf`: each symbol to the px of its rows in `big` -/
def pxOf {K : Obj} (t : N ⟶ (K × N) × N) : K ⟶ N := (big t ≫ π₁)° ≫ big t ≫ π₂
/-- the symbols of `TestIOMain`'s CSV: a run instantiates an object variable at `general`, so the CSV's `sym` column
    is read by `big` and `pxOf` at `S` -/
abbrev S : Obj := .atom .sym
def bigS (t : N ⟶ (S × N) × N) : N ⟶ S × N := big t
def pxOfS (t : N ⟶ (S × N) × N) : S ⟶ N := pxOf t

/-! The old `TestIO` IO programs' definitions, each at the symbol `S` its CSV reads (`TestIOMain` runs them). -/

/-- the texts of the symbols, lists of `char` -/
abbrev C : Obj := .atom .char
/-- the old `csvSymIO`'s and `libMeetIO`'s `both` and `common`: two inputs met on their symbol ids -/
def both (a b : N ⟶ S) : N ⟶ S := a ⊔ b
def common (a b : N ⟶ S) : N ⟶ S := a ⊓ b
/-- the old `unenumIO`: each id of `a` as its text through the dictionary `D` -/
def texts (a : N ⟶ S) (D : S ⟶ C.L) : N ⟶ C.L := unenum a D
/-- `<` pulled back along `r`: `x < y` when `r x < r y`; at a symbol `r = rank(D)`, the order of the texts -/
def ltBy {A : Obj} (r : A ⟶ N) : A ⟶ A := r ≫ «<» 𝟙 ≫ r°
/-- the old `symLtIO`, `symPolyIO`, `symPolyGenIO`: pairs of positions of `a` in the text order of their symbols -/
def lts (a : N ⟶ S) (D : S ⟶ C.L) : N ⟶ N := a ≫ ltBy (rank 𝟙 D) ≫ a°
def rk (D : S ⟶ C.L) : S ⟶ N := rank 𝟙 D
/-- `asc` along `r`: `j ↦` the element of `ran(R)` whose `r` is the `j`-th smallest -/
def ascBy {B : Obj} (R : N ⟶ B) (r : B ⟶ N) : N ⟶ B := dom R ≫ asc 𝟙 (ran (R ≫ r)) ≫ (ran R ≫ r)°
/-- the old `symAscGenIO` and `symAscIO`: the symbols of `a` in text order, as ids and as texts -/
def ns (a : N ⟶ S) (D : S ⟶ C.L) : N ⟶ S := ascBy a (rank 𝟙 D)
def sorted (a : N ⟶ S) (D : S ⟶ C.L) : N ⟶ C.L := ns a D ≫ D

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
#guard (prog.bigPx₂.map Tab.toList).toOption == some [(0, 10), (1, 30)]
#guard (prog.sym₃.map Tab.toList).toOption == some [(0, 1)]
/-- info: some [(0, 7)] -/
#guard_msgs in
#eval (prog.bigPx₄.map Tab.toList).toOption

end Rel.Lang.TestRelIO
