import Rel.Programs.FrameJoinCalc

rel_module

/-! REL-TICK-BENCH: seven tick-database queries over a tick table `t` (key = row index; `Tick = {time, sym, price,
    size}`, the left-nested product) and a small reference table `r` (`Ref = {sym, sector}`), each a definition taking
    its tables, so `Bench/TickRun.lean` reads the tables, runs one query (`prog.X.run`) and writes its answer. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Bench.Tick

/-- `{time, sym, price, size}` -/
abbrev Tick : Obj := ((Obj.long × Obj.long) × Obj.long) × Obj.long
def time : Tick ⟶ Obj.long := π₁ ≫ π₁ ≫ π₁
def sym : Tick ⟶ Obj.long := π₁ ≫ π₁ ≫ π₂
def price : Tick ⟶ Obj.long := π₁ ≫ π₂
def size : Tick ⟶ Obj.long := π₂

/-- projection of two columns: `{sym, price}` -/
def proj (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := t ≫ pair sym price
/-- where: time in 10:00–11:00 (µs after midnight) and price above 0 -/
def wh (t : Obj.long ⟶ Tick) : Obj.long ⟶ Tick :=
  filterBy 𝟙 (Row.dom (time ≫ Row.dom ((«<» 𝟙)° ≫ ({(36000000000, ())} : Obj.long ⟶ Obj.one)) ≫
      Row.dom («<» 𝟙 ≫ ({(39600000000, ())} : Obj.long ⟶ Obj.one))) ≫
    Row.dom (price ≫ Row.dom ((«<» 𝟙)° ≫ ({(0, ())} : Obj.long ⟶ Obj.one)))) t
/-- pointwise: notional = price × size -/
def notional (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long := t ≫ pair price size ≫ Row.times
/-- last price by sym, groups in first-occurrence order: `{sym, price}` -/
def lastPx (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := Row.lastBy (t ≫ sym) (t ≫ price)
/-- by sym: Σ price×size and Σ size (vwap's numerator and denominator): `{sym, notional, size}` -/
def bySym (t : Obj.long ⟶ Tick) : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long :=
  Row.sumBy (t ≫ sym) (t ≫ pair (pair price size ≫ Row.times) size) ≫ pair (pair π₁ (π₂ ≫ π₁)) (π₂ ≫ π₂)
/-- distinct of one column -/
def dist (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long := distinct 𝟙 (t ≫ sym)
/-- inner join with the reference table on sym: `{price, sector}` -/
def joined (t : Obj.long ⟶ Tick) (r : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  innerJoin 𝟙 sym π₁ t r ≫ pair (π₁ ≫ price) (π₂ ≫ π₂)

/-- micro bench of `take`/`rtake` (TAKE-SHORT): per sym, Σ price over its first (last) `k` ticks, a sym of fewer
    ticks has no row (owner G): `{sym, Σ}` -/
def takeK (k : Obj.one ⟶ Obj.long) (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long :=
  aggregate 𝟙 sym (take k ≫ L (t ≫ price) ≫ sum) t
def rtakeK (k : Obj.one ⟶ Obj.long) (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long :=
  aggregate 𝟙 sym (rtake k ≫ L (t ≫ price) ≫ sum) t
def take5 (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := takeK {((), 5)} t
def rtake5 (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := rtakeK {((), 5)} t

/-- an answer's row count and the sum of one of its columns, compared against q's (not timed): `{rows, total}` -/
def chk (c : B ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long × Obj.long :=
  pair (count 𝟙 x) (summarize (L (x ≫ c) ≫ sum) x)
/-- a check is written as the one row 0 of a table -/
def row0 : Obj.long ⟶ Obj.one := {(0, ())}
def cProj (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := row0 ≫ chk π₂ (proj t)
def cWhere (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := row0 ≫ chk size (wh t)
def cNotional (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := row0 ≫ chk 𝟙 (notional t)
def cJoin (t : Obj.long ⟶ Tick) (r : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  row0 ≫ chk π₂ (joined t r)

/-! The queries on three ticks worked by hand. -/

def t₁ : Obj.long ⟶ Tick := {(0, (((1, 0), 10), 2)), (1, (((2, 1), 20), 3)), (2, (((3, 0), 30), 4))}
def r₁ : Obj.long ⟶ Obj.long × Obj.long := {(0, (0, 5)), (1, (1, 7))}
def tw : Obj.long ⟶ Tick :=
  {(0, (((36000000001, 0), 10), 2)), (1, (((1, 1), 20), 3)), (2, (((39599999999, 0), 30), 4)), (3, (((36000000002, 1), 0), 5))}
def proj₁ : Obj.long ⟶ Obj.long × Obj.long := proj t₁
def wh₁ : Obj.long ⟶ Tick := wh tw
def notional₁ : Obj.long ⟶ Obj.long := notional t₁
def lastPx₁ : Obj.long ⟶ Obj.long × Obj.long := lastPx t₁
def bySym₁ : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long := bySym t₁
def dist₁ : Obj.long ⟶ Obj.long := dist t₁
def joined₁ : Obj.long ⟶ Obj.long × Obj.long := joined t₁ r₁
def cJoin₁ : Obj.long ⟶ Obj.long × Obj.long := cJoin t₁ r₁
def take₁ : Obj.long ⟶ Obj.long × Obj.long := takeK {((), 1)} t₁
def rtake₁ : Obj.long ⟶ Obj.long × Obj.long := rtakeK {((), 1)} t₁
def take₂ : Obj.long ⟶ Obj.long × Obj.long := takeK {((), 2)} t₁

#rel_compile prog

#guard (prog.proj₁.map Tab.toList).toOption == some [(0, (0, 10)), (1, (1, 20)), (2, (0, 30))]
#guard (prog.wh₁.map Tab.toList).toOption == some [(0, (((36000000001, 0), 10), 2)), (1, (((39599999999, 0), 30), 4))]
#guard (prog.notional₁.map Tab.toList).toOption == some [(0, 20), (1, 60), (2, 120)]
#guard (prog.lastPx₁.map Tab.toList).toOption == some [(0, (0, 30)), (1, (1, 20))]
#guard (prog.bySym₁.map Tab.toList).toOption == some [(0, ((0, 140), 6)), (1, ((1, 60), 3))]
#guard (prog.dist₁.map Tab.toList).toOption == some [(0, 0), (1, 1)]
#guard (prog.joined₁.map Tab.toList).toOption == some [(0, (10, 5)), (1, (20, 7)), (2, (30, 5))]
#guard (prog.cJoin₁.map Tab.toList).toOption == some [(0, (3, 17))]
#guard (prog.take₁.map Tab.toList).toOption == some [(0, (0, 10)), (1, (1, 20))]
#guard (prog.rtake₁.map Tab.toList).toOption == some [(0, (0, 30)), (1, (1, 20))]
#guard (prog.take₂.map Tab.toList).toOption == some [(0, (0, 40))]

end Bench.Tick
