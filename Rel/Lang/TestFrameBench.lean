import Rel.Lang.TestFrameScale

rel_module

/-! Five queries of TPC-H shape (Q1, Q3, Q4, Q6, Q13) over a generated star schema at the unbounded positions, each a
    frame-verb composition over named columns, checked against closed forms at 10² lineitem rows here and at 10³ and
    over in `Bench/FrameBench.lean`. Lineitem row `i` has digits `d0 = i mod 10`, `d1 = (i div 10) mod 10`,
    `d2 = (i div 100) mod 10` and `H = n/1000` blocks of 1000; order `o = i div 10 = 10a + b`, customer
    `c = 5a + b div 3`. Money is integer cents, dates day numbers: `price = i+1`, `discount = d0` (%),
    `quantity = 1 + 5·d1`, `orderdate = 20·d2`, `shipdate = 20·d2 + d0 + 1`. A schema is its left-nested product
    (`LI = (((((((orderkey × partkey) × quantity) × price) × discount) × shipdate) × returnflag) × linestatus)`), a
    column its projection; `x ≤ n` is `(< ∪ 𝟙)` then the point `n`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
  Rel.Lang.TestFrameScale

namespace Rel.Lang.TestFrameBench

abbrev LI : Obj := (((((((Obj.long × Obj.long) × Obj.long) × Obj.long) × Obj.long) × Obj.long) × Obj.long) × Obj.long)
def orderkey : LI ⟶ Obj.long := π₁ ≫ π₁ ≫ π₁ ≫ π₁ ≫ π₁ ≫ π₁ ≫ π₁
def quantity : LI ⟶ Obj.long := π₁ ≫ π₁ ≫ π₁ ≫ π₁ ≫ π₁ ≫ π₂
def price : LI ⟶ Obj.long := π₁ ≫ π₁ ≫ π₁ ≫ π₁ ≫ π₂
def discount : LI ⟶ Obj.long := π₁ ≫ π₁ ≫ π₁ ≫ π₂
def shipdate : LI ⟶ Obj.long := π₁ ≫ π₁ ≫ π₂
def returnflag : LI ⟶ Obj.long := π₁ ≫ π₂
def linestatus : LI ⟶ Obj.long := π₂
/-- `{orderkey, custkey, orderdate, priority}` -/
abbrev Ord : Obj := ((Obj.long × Obj.long) × Obj.long) × Obj.long
def oOrderkey : Ord ⟶ Obj.long := π₁ ≫ π₁ ≫ π₁
def oCustkey : Ord ⟶ Obj.long := π₁ ≫ π₁ ≫ π₂
def orderdate : Ord ⟶ Obj.long := π₁ ≫ π₂
def priority : Ord ⟶ Obj.long := π₂
/-- `{custkey, segment}` -/
abbrev Cust : Obj := Obj.long × Obj.long

/-- the points below, at or above the point `n` -/
def lt (n : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long := Row.dom («<» 𝟙 ≫ n)
def le (n : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long := Row.dom ((«<» 𝟙 ⊔ 𝟙) ≫ n)
def gt (n : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long := Row.dom ((«<» 𝟙)° ≫ n)
def ge (n : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long := Row.dom (((«<» 𝟙)° ⊔ 𝟙) ≫ n)

def F5 : Obj.one ⟶ Obj.long := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4)}
def tenth : Obj.long ⟶ Obj.long := sec Row.div {((), 10)}
def d0 : Obj.long ⟶ Obj.long := sec Row.mod {((), 10)}
def lineitem (P : Obj.one ⟶ Obj.long) : Obj.long ⟶ LI :=
  ran P ≫ pair (pair (pair (pair (pair (pair (pair tenth (sec Row.mod {((), 200)}))
    (tenth ≫ d0 ≫ sec Row.times {((), 5)} ≫ sec plus {((), 1)})) (succ 𝟙)) d0)
    (pair (tenth ≫ tenth ≫ d0 ≫ sec Row.times {((), 20)}) (d0 ≫ succ 𝟙) ≫ plus)) (d0 ≫ sec Row.mod {((), 3)}))
    (tenth ≫ d0 ≫ sec Row.mod {((), 2)})
def orders (P : Obj.one ⟶ Obj.long) : Obj.long ⟶ Ord :=
  ran P ≫ pair (pair (pair 𝟙 (pair (tenth ≫ sec Row.times {((), 5)}) (d0 ≫ sec Row.div {((), 3)}) ≫ plus))
    (tenth ≫ d0 ≫ sec Row.times {((), 20)})) (sec Row.mod {((), 5)})
def customer (P : Obj.one ⟶ Obj.long) : Obj.long ⟶ Cust := ran P ≫ pair 𝟙 (sec Row.mod {((), 5)})
/-- price·(100 − discount), the discounted price in cents·% -/
def rev : LI ⟶ Obj.long := pair price (pair ((⊤ : LI ⟶ Obj.one) ≫ {((), 100)}) discount ≫ minus) ≫ Row.times

/-- B1 (Q1): shipdate ≤ 100 keeps d2 < 5 -/
def b1f (x : Obj.long ⟶ LI) : Obj.long ⟶ LI := filterBy 𝟙 (Row.dom (shipdate ≫ le {(100, ())})) x
/-- per (returnflag, linestatus): Σ quantity, Σ price, Σ rev, count, by key -/
def b1 (x : Obj.long ⟶ LI) : Obj.long ⟶ (Obj.long × Obj.long) × (Obj.long × (Obj.long × (Obj.long × Obj.long))) :=
  sortBy 𝟙 π₁ (aggregate 𝟙 (pair returnflag linestatus) (pair (L (b1f x ≫ quantity) ≫ sum)
    (pair (L (b1f x ≫ price) ≫ sum) (pair (L (b1f x ≫ rev) ≫ sum) (length 𝟙)))) (b1f x))
/-- B3 (Q3): segment 1 and orderdate < 85, joined -/
def co (c : Obj.long ⟶ Cust) (o : Obj.long ⟶ Ord) : Obj.long ⟶ Cust × Ord :=
  innerJoin 𝟙 π₁ oCustkey (filterBy 𝟙 (Row.dom (π₂ ≫ ({(1, 1)} : Obj.long ⟶ Obj.long))) c)
    (filterBy 𝟙 (Row.dom (orderdate ≫ lt {(85, ())})) o)
/-- with the lines of shipdate > 85 -/
def b3j (c : Obj.long ⟶ Cust) (o : Obj.long ⟶ Ord) (l : Obj.long ⟶ LI) : Obj.long ⟶ (Cust × Ord) × LI :=
  innerJoin 𝟙 (π₂ ≫ oOrderkey) orderkey (co c o) (filterBy 𝟙 (Row.dom (shipdate ≫ gt {(85, ())})) l)
/-- Σ rev per order, the 10 largest -/
def b3 (c : Obj.long ⟶ Cust) (o : Obj.long ⟶ Ord) (l : Obj.long ⟶ LI) : Obj.long ⟶ Obj.long × Obj.long :=
  topK 𝟙 {((), 10)} π₂ (aggregate 𝟙 (π₂ ≫ orderkey) (L (b3j c o l ≫ π₂ ≫ rev) ≫ sum) (b3j c o l))
/-- B4 (Q4): orders with 20 ≤ orderdate < 60 having a line of quantity < 20; count per priority, by priority -/
def b4 (o : Obj.long ⟶ Ord) (l : Obj.long ⟶ LI) : Obj.long ⟶ Obj.long × Obj.long :=
  sortBy 𝟙 π₁ (valueCounts 𝟙 priority (semiJoin 𝟙 oOrderkey orderkey
    (filterBy 𝟙 (Row.dom (orderdate ≫ ge {(20, ())}) ≫ Row.dom (orderdate ≫ lt {(60, ())})) o)
    (filterBy 𝟙 (Row.dom (quantity ≫ lt {(20, ())})) l)))
/-- B6 (Q6): 20 ≤ shipdate < 60, 5 ≤ discount ≤ 7, quantity < 24 -/
def b6f (x : Obj.long ⟶ LI) : Obj.long ⟶ LI :=
  filterBy 𝟙 (Row.dom (shipdate ≫ ge {(20, ())}) ≫ Row.dom (shipdate ≫ lt {(60, ())}) ≫
    Row.dom (discount ≫ ge {(5, ())}) ≫ Row.dom (discount ≫ le {(7, ())}) ≫ Row.dom (quantity ≫ lt {(24, ())})) x
/-- Σ price·discount -/
def b6 (x : Obj.long ⟶ LI) : Obj.one ⟶ Obj.long := summarize (L (b6f x ≫ pair price discount ≫ Row.times) ≫ sum) (b6f x)
/-- B13 (Q13): orders per customer, 0 for none (the null side counts 0), then customers per order count -/
def b13 (c : Obj.long ⟶ Cust) (o : Obj.long ⟶ Ord) : Obj.long ⟶ Obj.long × Obj.long :=
  sortByDesc 𝟙 π₂ (valueCounts 𝟙 π₂ (aggregate 𝟙 (π₁ ≫ π₁)
    (L (leftJoin 𝟙 π₁ oCustkey c o ≫ π₂ ≫ [({((), 0)} : Obj.one ⟶ Obj.long), (⊤ : Ord ⟶ Obj.one) ≫ {((), 1)}]) ≫ sum)
    (leftJoin 𝟙 π₁ oCustkey c o)))

/-! n = 10² lineitem rows, 10 orders, 5 customers: below one block of 1000 (d2 = 0), so the values are the run's, and
    B3, B4, B6 select no row (shipdate ≤ 10, orderdate 0). -/

def li2 : Obj.long ⟶ LI := lineitem d2
def od2 : Obj.long ⟶ Ord := orders D
def cu2 : Obj.long ⟶ Cust := customer F5
def e1 : Obj.long ⟶ (Obj.long × Obj.long) × (Obj.long × (Obj.long × (Obj.long × Obj.long))) := b1 li2
def e3 : Obj.long ⟶ Obj.long × Obj.long := b3 cu2 od2 li2
def e4 : Obj.long ⟶ Obj.long × Obj.long := b4 od2 li2
def e6 : Obj.one ⟶ Obj.long := b6 li2
def e13 : Obj.long ⟶ Obj.long × Obj.long := b13 cu2 od2

/-! `joinOn`'s pairs at 1500 · 55001 (below the pair bound): read only on the 1500 pairs `J` selects (`i = j` for
    `i < 1500`), never built whole. The old second spelling `asc(ran(⟨𝟙, J⟩)) ⟨π₁ x, π₂ y⟩` is `innerJoin`'s body. -/

def xBig : Obj.long ⟶ Obj.long := ran d4 ≫ lt {(1500, ())}
def yBig : Obj.long ⟶ Obj.long := ran d5 ≫ le {(55000, ())}
def cBig : Obj.one ⟶ Obj.long := count 𝟙 (innerJoin 𝟙 (𝟙 : Obj.long ⟶ Obj.long) 𝟙 xBig yBig)

#rel_compile prog

#guard (prog.e1.map Tab.toList).toOption == some [(0, ((0, 0), (420, (910, (86680, 20))))), (1, ((0, 1), (520, (1110, (105780, 20))))),
  (2, ((1, 0), (315, (675, (64710, 15))))), (3, ((1, 1), (390, (825, (79110, 15))))),
  (4, ((2, 0), (315, (690, (65460, 15))))), (5, ((2, 1), (390, (840, (79710, 15)))))]
#guard (prog.e3.map Tab.toList).toOption == some []
#guard (prog.e4.map Tab.toList).toOption == some []
#guard (prog.e6.map Tab.toList).toOption == some []
#guard (prog.e13.map Tab.toList).toOption == some [(0, (3, 3)), (1, (1, 1)), (2, (0, 1))]
#guard (prog.cBig.map Tab.toList).toOption == some [((), 1500)]

end Rel.Lang.TestFrameBench
