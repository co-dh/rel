module public import Rel.Programs.FrameJoinCalc.Compile public meta import Rel.Programs.FrameJoinCalc.Compile @[expose] public section

set_option rel_compile.plan true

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
/-- the derived column notional = price × size -/
def amt : Tick ⟶ Obj.long := lift2 Row.times price size

/-- projection of two columns: `{sym, price}` -/
def proj (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := t ≫ pair sym price
/-- where: time in 10:00–11:00 (µs after midnight) and price above 0 -/
def wh (t : Obj.long ⟶ Tick) : Obj.long ⟶ Tick :=
  filterBy (Row.dom (time ≫ above {(36000000000, ())} ≫ below {(39600000000, ())}) ≫ Row.dom (price ≫ above {(0, ())})) t
/-- pointwise: notional = price × size -/
def notional (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long := t ≫ amt
/-- last price by sym, groups in first-occurrence order: `{sym, price}` -/
def lastPx (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := Row.lastBy (t ≫ sym) (t ≫ price)
/-- by sym: Σ price×size and Σ size (vwap's numerator and denominator): `{sym, notional, size}` -/
def bySym (t : Obj.long ⟶ Tick) : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long :=
  Row.sumBy (t ≫ sym) (t ≫ pair amt size) ≫ pair (pair π₁ (π₂ ≫ π₁)) (π₂ ≫ π₂)
/-- distinct of one column -/
def dist (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long := distinct (t ≫ sym)
/-- inner join with the reference table on sym: `{price, sector}` -/
def joined (t : Obj.long ⟶ Tick) (r : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  innerJoin sym π₁ t r ≫ pair (π₁ ≫ price) (π₂ ≫ π₂)

/-- micro bench of `take`/`rtake` (TAKE-SHORT): per sym, Σ price over its first (last) `k` ticks, a sym of fewer
    ticks has no row (owner G): `{sym, Σ}` -/
def takeK (k : Obj.one ⟶ Obj.long) (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long :=
  aggregate sym (take k ≫ L (t ≫ price) ≫ sum) t
def rtakeK (k : Obj.one ⟶ Obj.long) (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long :=
  aggregate sym (rtake k ≫ L (t ≫ price) ≫ sum) t
def take5 (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := takeK {((), 5)} t
def rtake5 (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := rtakeK {((), 5)} t

/-- IASC9: q's `iasc price`, `asc distinct sym`, `rank price` and `select from t where sym in r.sym`; the last three `asc`
    a coreflexive, which runs the set row `asc` (`Tm.ascGen`) -/
def gradePx (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long := iasc (t ≫ price)
def ascSym (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long := asc (ran (t ≫ sym))
def rankPx (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long := rank (t ≫ price)
def semi (t : Obj.long ⟶ Tick) (r : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Tick := semiJoin sym π₁ t r

/-- a check, an answer's `countSum` compared against q's (not timed), is written as the one row 0 of a table -/
def row0 : Obj.long ⟶ Obj.one := {(0, ())}
def cProj (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := row0 ≫ countSum 𝟙 π₂ (proj t)
def cWhere (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := row0 ≫ countSum 𝟙 size (wh t)
def cNotional (t : Obj.long ⟶ Tick) : Obj.long ⟶ Obj.long × Obj.long := row0 ≫ countSum 𝟙 𝟙 (notional t)
def cJoin (t : Obj.long ⟶ Tick) (r : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  row0 ≫ countSum 𝟙 π₂ (joined t r)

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
def tg : Obj.long ⟶ Tick := {(0, (((1, 1), 30), 2)), (1, (((2, 0), 10), 3)), (2, (((3, 1), 20), 4)), (3, (((4, 0), 10), 5))}
def gradePx₁ : Obj.long ⟶ Obj.long := gradePx tg
def ascSym₁ : Obj.long ⟶ Obj.long := ascSym tg
def rankPx₁ : Obj.long ⟶ Obj.long := rankPx tg
def semi₁ : Obj.long ⟶ Tick := semi tg {(0, (1, 7))}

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
#guard (prog.gradePx₁.map Tab.toList).toOption == some [(0, 1), (1, 3), (2, 2), (3, 0)]
#guard (prog.ascSym₁.map Tab.toList).toOption == some [(0, 0), (1, 1)]
-- the prelude's `rank` numbers the distinct values (q `(asc distinct x)?x`), not q's `rank` (`iasc iasc x`)
#guard (prog.rankPx₁.map Tab.toList).toOption == some [(0, 2), (1, 0), (2, 1), (3, 0)]
#guard (prog.semi₁.map Tab.toList).toOption == some [(0, (((1, 1), 30), 2)), (1, (((3, 1), 20), 4))]

end Bench.Tick
