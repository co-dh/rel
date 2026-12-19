module   public import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameJoinCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The dataframe library on tables with named columns (PLAN D.9/D.11): each entry is a definition whose parameter is
    the input table at a schema, `t : N ⟶ Trade`, and whose target is the output schema. A schema is its left-nested
    product (`Trade = ((sym × px) × qty) × side`) and a column its projection. The entries run here on the literal
    tables `tt`, `dd`; every expected row is worked by hand from them. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Rel.Lang.TestFrameSchema

abbrev N : Obj := Obj.long
/-- `{A,B,C,D}` -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 3
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev K.D : K.El := 3
/-- `{buy,sell}` -/
abbrev S : Obj := Obj.long
def S.U : S ⟶ S := range 0 1
abbrev S.buy : S.El := 0
abbrev S.sell : S.El := 1
/-- `{tech,fin,na}` -/
abbrev E : Obj := Obj.long
def E.U : E ⟶ E := range 0 2
abbrev E.tech : E.El := 0
abbrev E.fin : E.El := 1
abbrev E.na : E.El := 2

/-- `{sym : K, px : N, qty : N, side : S}` -/
abbrev Trade : Obj := ((K × N) × N) × S
def sym : Trade ⟶ K := π₁ ≫ π₁ ≫ π₁
def px : Trade ⟶ N := π₁ ≫ π₁ ≫ π₂
def qty : Trade ⟶ N := π₁ ≫ π₂
def side : Trade ⟶ S := π₂
/-- `{sym : K, sector : E}` -/
abbrev Dim : Obj := K × E

/-- select -/
def sel (t : N ⟶ Trade) : N ⟶ K × N := t ≫ pair sym px
/-- filterBy: side = buy; qty > 4 -/
def buys (t : N ⟶ Trade) : N ⟶ Trade := filterBy 𝟙 (Row.dom (side ≫ ({(S.buy, S.buy)} : S ⟶ S))) t
def big (t : N ⟶ Trade) : N ⟶ Trade :=
  filterBy 𝟙 (Row.dom (qty ≫ above {(4, ())})) t
/-- derive val = px × qty: `TradeV = Trade × N` is `Trade` with one more column, so `⟨𝟙, …⟩` reaches it -/
def derived (t : N ⟶ Trade) : N ⟶ Trade × N := t ≫ pair 𝟙 (pair px qty ≫ Row.times)
/-- sortBy px -/
def byPx (t : N ⟶ Trade) : N ⟶ Trade := sortBy 𝟙 px t
/-- aggregate by sym: sum of qty, count; groups in first-occurrence order A B C D: `{sym, qty, n}` -/
def bySym (t : N ⟶ Trade) : N ⟶ (K × N) × N :=
  aggregate 𝟙 sym (pair (L (t ≫ qty) ≫ sum) (length 𝟙)) t ≫ pair (pair π₁ (π₂ ≫ π₁)) (π₂ ≫ π₂)
/-- innerJoin on sym: row 4 (`D`) has no match: `{sym, px, sector}` -/
def enrich (t : N ⟶ Trade) (d : N ⟶ Dim) : N ⟶ (K × N) × E :=
  innerJoin 𝟙 sym π₁ t d ≫ pair (pair (π₁ ≫ sym) (π₁ ≫ px)) (π₂ ≫ π₂)
/-- leftJoin on sym: the missing `D` gets the sector `na` -/
def sector (t : N ⟶ Trade) (d : N ⟶ Dim) : N ⟶ K × E :=
  leftJoin 𝟙 sym π₁ t d ≫ pair (π₁ ≫ sym) (π₂ ≫ [({((), E.na)} : Obj.one ⟶ E), π₂])
/-- topK by px -/
def top3 (t : N ⟶ Trade) : N ⟶ Trade := topK 𝟙 {((), 3)} px t

/-- the input tables; `D` has no row in `dd` -/
def tt : N ⟶ Trade := {(0, (((K.A, 10), 5), S.buy)), (1, (((K.B, 20), 3), S.sell)), (2, (((K.A, 12), 2), S.sell)),
  (3, (((K.C, 7), 10), S.buy)), (4, (((K.D, 30), 1), S.buy)), (5, (((K.B, 18), 4), S.buy)),
  (6, (((K.C, 9), 6), S.sell)), (7, (((K.A, 11), 8), S.buy))}
def dd : N ⟶ Dim := {(0, (K.A, E.tech)), (1, (K.B, E.fin)), (2, (K.C, E.tech))}

def sel₁ : N ⟶ K × N := sel tt
def selPx₁ : N ⟶ N := sel tt ≫ π₂
def buys₁ : N ⟶ Trade := buys tt
def big₁ : N ⟶ Trade := big tt
def val₁ : N ⟶ N := derived tt ≫ π₂
def dSym₁ : N ⟶ K := derived tt ≫ π₁ ≫ sym
def tSym₁ : N ⟶ K := tt ≫ sym
def byPx₁ : N ⟶ Trade := byPx tt
def bySym₁ : N ⟶ (K × N) × N := bySym tt
def enrich₁ : N ⟶ (K × N) × E := enrich tt dd
def sector₁ : N ⟶ K × E := sector tt dd
def top3₁ : N ⟶ Trade := top3 tt

#rel_compile prog

#guard (prog.sel₁.map Tab.toList).toOption == some [(0, (K.A, 10)), (1, (K.B, 20)), (2, (K.A, 12)), (3, (K.C, 7)),
  (4, (K.D, 30)), (5, (K.B, 18)), (6, (K.C, 9)), (7, (K.A, 11))]
-- the result's columns read by their projections
#guard (prog.selPx₁.map Tab.toList).toOption == some [(0, 10), (1, 20), (2, 12), (3, 7), (4, 30), (5, 18), (6, 9), (7, 11)]
#guard (prog.buys₁.map Tab.toList).toOption == some [(0, (((K.A, 10), 5), S.buy)), (1, (((K.C, 7), 10), S.buy)),
  (2, (((K.D, 30), 1), S.buy)), (3, (((K.B, 18), 4), S.buy)), (4, (((K.A, 11), 8), S.buy))]
#guard (prog.big₁.map Tab.toList).toOption == some [(0, (((K.A, 10), 5), S.buy)), (1, (((K.C, 7), 10), S.buy)),
  (2, (((K.C, 9), 6), S.sell)), (3, (((K.A, 11), 8), S.buy))]
#guard (prog.val₁.map Tab.toList).toOption == some [(0, 50), (1, 60), (2, 24), (3, 70), (4, 30), (5, 72), (6, 54), (7, 88)]
#guard (do pure ((← prog.dSym₁.map Tab.toList) == (← prog.tSym₁.map Tab.toList))).toOption == some true
#guard (prog.byPx₁.map Tab.toList).toOption == some [(0, (((K.C, 7), 10), S.buy)), (1, (((K.C, 9), 6), S.sell)),
  (2, (((K.A, 10), 5), S.buy)), (3, (((K.A, 11), 8), S.buy)), (4, (((K.A, 12), 2), S.sell)),
  (5, (((K.B, 18), 4), S.buy)), (6, (((K.B, 20), 3), S.sell)), (7, (((K.D, 30), 1), S.buy))]
#guard (prog.bySym₁.map Tab.toList).toOption == some [(0, ((K.A, 15), 3)), (1, ((K.B, 7), 2)), (2, ((K.C, 16), 2)),
  (3, ((K.D, 1), 1))]
#guard (prog.enrich₁.map Tab.toList).toOption == some [(0, ((K.A, 10), E.tech)), (1, ((K.B, 20), E.fin)),
  (2, ((K.A, 12), E.tech)), (3, ((K.C, 7), E.tech)), (4, ((K.B, 18), E.fin)), (5, ((K.C, 9), E.tech)),
  (6, ((K.A, 11), E.tech))]
#guard (prog.sector₁.map Tab.toList).toOption == some [(0, (K.A, E.tech)), (1, (K.B, E.fin)), (2, (K.A, E.tech)),
  (3, (K.C, E.tech)), (4, (K.D, E.na)), (5, (K.B, E.fin)), (6, (K.C, E.tech)), (7, (K.A, E.tech))]
#guard (prog.top3₁.map Tab.toList).toOption == some [(0, (((K.D, 30), 1), S.buy)), (1, (((K.B, 20), 3), S.sell)),
  (2, (((K.B, 18), 4), S.buy))]

end Rel.Lang.TestFrameSchema
