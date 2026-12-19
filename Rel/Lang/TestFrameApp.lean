module

public import Rel.Programs.FrameJoinCalc
public meta import Rel.Programs.FrameJoinCalc

@[expose] public section

rel_module

/-! A dataframe application (doc/dataframe-design.zh.typ F6), ported from the old `rel_program tradeApp`: its four
    frames are parameters of each definition that reads them (`TestFrameAppMain` reads them from CSV and writes the
    results); each check gives them the tables `tt`, `qq`, `mm`, `vv`, expected rows worked by hand (sym `C` has no
    quote and no venue; A's quotes 2 and 3 tie at time 3). A date is its day count (2024.01.15 is 19737): `rel_module`
    has no date literal. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Rel.Lang.TestFrameApp

abbrev N : Obj := Obj.long
/-- `obj K = {A,B,C}`, coded 0 1 2 -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev D : Obj := .atom .date
abbrev Pr : Obj := .atom .f64
abbrev C : Obj := .atom .char
/-- the old schemas as the left-nested products they are: `Trade = {sym, day, time, price, size}` -/
abbrev Trade : Obj := (((K × D) × N) × Pr) × N
abbrev Quote : Obj := (K × N) × N
abbrev Venue : Obj := K × C.L
abbrev Mark : Obj := K × (Obj.one + N)
def sym : Trade ⟶ K := π₁ ≫ π₁ ≫ π₁ ≫ π₁
def day : Trade ⟶ D := π₁ ≫ π₁ ≫ π₁ ≫ π₂
def time : Trade ⟶ N := π₁ ≫ π₁ ≫ π₂
def price : Trade ⟶ Pr := π₁ ≫ π₂
def size : Trade ⟶ N := π₂
def qsym : Quote ⟶ K := π₁ ≫ π₁
def qtime : Quote ⟶ N := π₁ ≫ π₂
def bid : Quote ⟶ N := π₂

-- size ≥ 100, then per sym (sum of size, count): keyed by sym
def big (trades : N ⟶ Trade) : N ⟶ Trade :=
  filterBy 𝟙 (dom (size ≫ («<» 𝟙)° ≫ ({(99, ())} : N ⟶ Obj.one))) trades
def bySym (trades : N ⟶ Trade) : K ⟶ N × N :=
  agg (big trades ≫ sym)° ⟨L (big trades ≫ size) ≫ sum, length 𝟙⟩
-- the two largest prices
def top2 (trades : N ⟶ Trade) : N ⟶ Trade := topK 𝟙 {((), 2)} price trades
-- the trades after the first day, and the size traded per day (a `date` filtered by order, then a group key)
def late (trades : N ⟶ Trade) : N ⟶ Trade :=
  filterBy 𝟙 (dom (day ≫ («<» 𝟙)° ≫ ({(19737, ())} : D ⟶ Obj.one))) trades
def perDay (trades : N ⟶ Trade) : D ⟶ N := agg (trades ≫ day)° (L (trades ≫ size) ≫ sum)
-- trades per day
def perDayN (trades : N ⟶ Trade) : D ⟶ N := agg (trades ≫ day)° (length 𝟙)
-- each trade with the bid of its sym's latest quote at or before its time, null when there is none
def withBid (trades : N ⟶ Trade) (quotes : N ⟶ Quote) : N ⟶ ((K × N) × Pr) × (Obj.one + N) :=
  aj 𝟙 sym time qsym qtime trades quotes ≫ ⟨π₁ ≫ ⟨⟨sym, time⟩, price⟩, π₂ ≫ [inl, bid ≫ inr]⟩
-- running size within each sym, in position order
def cumSize (trades : N ⟶ Trade) : N ⟶ K × N := ⟨trades ≫ sym, sumsBy (trades ≫ sym) (trades ≫ size)⟩
-- every trade with each quote of its sym, or once with the null; the nulls are the trades of an unquoted sym
def lj (trades : N ⟶ Trade) (quotes : N ⟶ Quote) : N ⟶ Trade × (Obj.one + Quote) := leftJoin 𝟙 sym qsym trades quotes
def unquoted (trades : N ⟶ Trade) (quotes : N ⟶ Quote) : Obj.one ⟶ N := nulls 𝟙 π₂ (lj trades quotes)
-- a text column carried through a join: each trade with its sym's venue (C has none)
def tradeVenue (trades : N ⟶ Trade) (venues : N ⟶ Venue) : N ⟶ (K × N) × C.L :=
  innerJoin 𝟙 sym π₁ trades venues ≫ ⟨⟨π₁ ≫ sym, π₁ ≫ time⟩, π₂ ≫ π₂⟩
-- a nullable input column: its null count, and q's fills on it
def markNulls (marks : N ⟶ Mark) : Obj.one ⟶ N := nulls 𝟙 π₂ marks
def filled (marks : N ⟶ Mark) : N ⟶ Mark := ⟨marks ≫ π₁, fills 𝟙 (marks ≫ π₂)⟩

def tt : N ⟶ Trade := {(0, ((((K.A, 19737), 1), 10.5), 100)), (1, ((((K.B, 19737), 2), 20.25), 50)),
  (2, ((((K.A, 19737), 3), 11.5), 200)), (3, ((((K.C, 19738), 3), 7.75), 300)), (4, ((((K.B, 19738), 5), 21.5), 150)),
  (5, ((((K.A, 19739), 5), 12.5), 50)), (6, ((((K.C, 19739), 6), 8.25), 100))}
def qq : N ⟶ Quote :=
  {(0, ((K.A, 0), 9)), (1, ((K.B, 1), 19)), (2, ((K.A, 3), 10)), (3, ((K.A, 3), 11)), (4, ((K.B, 4), 20)), (5, ((K.A, 6), 13))}
-- the marks: px null at rows 0 2 4
def ms : N ⟶ K := {(0, K.A), (1, K.B), (2, K.C), (3, K.A), (4, K.B)}
def mm : N ⟶ Mark := ⟨ms, dom ms ≫ tot {(1, 5), (3, 7)}⟩
def vv : N ⟶ Venue := {(0, (K.A, ['N', 'Y'])), (1, (K.B, ['L', 'N', ',', ' ', 'm', 'a', 'i', 'n']))}

def bySym₁ : K ⟶ N × N := bySym tt
def top2₁ : N ⟶ Trade := top2 tt
def late₁ : N ⟶ Trade := late tt
def perDay₁ : D ⟶ N := perDay tt
def perDayN₁ : D ⟶ N := perDayN tt
def tradeVenue₁ : N ⟶ (K × N) × C.L := tradeVenue tt vv
-- a null bid read as 0
def withBid₁ : N ⟶ ((K × N) × Pr) × N := withBid tt qq ≫ ⟨π₁, π₂ ≫ [{((), 0)}, 𝟙]⟩
def bidNulls₁ : Obj.one ⟶ N := nulls 𝟙 π₂ (withBid tt qq)
def markNulls₁ : Obj.one ⟶ N := markNulls mm
def filled₁ : N ⟶ K × N := filled mm ≫ ⟨π₁, π₂ ≫ [{((), 0)}, 𝟙]⟩
def cumSize₁ : N ⟶ K × N := cumSize tt
def ljCount₁ : Obj.one ⟶ N := count 𝟙 (lj tt qq)
def unquoted₁ : Obj.one ⟶ N := unquoted tt qq
def unquotedRows₁ : N ⟶ K × N := filterNothing 𝟙 π₂ (lj tt qq) ≫ π₁ ≫ ⟨sym, time⟩

end Rel.Lang.TestFrameApp
