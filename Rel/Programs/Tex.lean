module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

/-! # TeX: the shortest decimal of a fraction (B&dM §10.4)

B&dM §10.4 (diag/aop/10-greedy.typ, "tex"; companion §10.4, pp.150-152): `intern` reads a decimal as the nearest
multiple of `2⁻¹⁶`; `extern` is its shortest inverse. The spec's `Real` is exact as a rational pair `(p, q)` of
`Obj.long`, `p/q` with `q > 0` (owner R, 2026-12-18): `val` of a decimal of `k` digits is `(m, 10ᵏ)`, and every
comparison cross-multiplies against `w = 2¹⁷`, so nothing wraps while `10ᵏ·2¹⁷ < 2⁶³`, i.e. `k ≤ 13` digits. -/

rel_module

namespace Rel.Programs.tex
open Rel Rel.Prog Rel.Prelude

/-- every integer of the problem: numerators, denominators, digits, `[0, 2¹⁶)`; one object, since the run reads
    each name of `Obj.long` as its own object; no universe, so the run bounds none of them -/
abbrev Num : Obj := Obj.long
/-- tex-defn: a real of this problem, `(p, q)` read as `p/q` -/
abbrev Real : Obj := Num × Num
/-- tex-defn: an interval `(a, b)` of reals -/
abbrev Interval : Obj := Real × Real
/-- the instances -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 3

def zeroN : Obj.one ⟶ Num := {((), 0)}
def oneN : Obj.one ⟶ Num := {((), 1)}
def two : Obj.one ⟶ Num := {((), 2)}
def ten : Obj.one ⟶ Num := {((), 10)}
/-- tex-defn: `w ≜ 2¹⁷` -/
def w : Obj.one ⟶ Num := {((), 131072)}

/-- `<` on reals by cross-multiplication: `p₁/q₁ < p₂/q₂ ⟺ p₁·q₂ < p₂·q₁` for `q₁, q₂ > 0` -/
def lt : Real × Real ⟶ Real × Real :=
  dom (⟨⟨π₁ ≫ π₁, π₂ ≫ π₂⟩ ≫ Row.times, ⟨π₂ ≫ π₁, π₁ ≫ π₂⟩ ≫ Row.times⟩ ≫ Row.lt)
/-- tex-defn: `zero`, the value `0/1` of the empty decimal -/
def zero : Obj.one ⟶ Real := ⟨zeroN, oneN⟩
/-- tex-defn: `shift(d, r) = (d + r)/10`, on `(p, q)`: `(d·q + p, 10·q)` -/
def shift : Num × Real ⟶ Real :=
  ⟨⟨⟨π₁, π₂ ≫ π₂⟩ ≫ Row.times, π₂ ≫ π₁⟩ ≫ plus, ⟨⊤ ≫ ten, π₂ ≫ π₂⟩ ≫ Row.times⟩
/-- tex-defn: `val ≜ ⦇[zero, shift]⦈`, a decimal's value, read from its last digit -/
def val : Num.L ⟶ Real := foldR zero shift
/-! ## The interval state (B&dM p.261, (10.9); owner R 12-18, option D)

The state is the program's pair `(p, q)`, read `(p/w, q/w)`, with the digits still allowed `k`: `interval n` starts at
`((2n−1, 2n+1), 13)` and a digit `d` leaves `((10p − w·d, 10q − w·d), k − 1)` (`step°`), so `H` yields at most 13
digits by construction, and `Dec` bounds the specification's decimals alike, so no product of `inrange` wraps. -/

/-- the state `((p, q), k)` -/
abbrev Ix : Obj := (Num × Num) × Num
def thirteen : Obj.one ⟶ Num := {((), 13)}
/-- `(2n−1, 2n+1)`, the program's `interval` -/
def start : Num ⟶ Num × Num := ⟨⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ oneN⟩ ≫ minus, ⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ oneN⟩ ≫ plus⟩
/-- tex-defn: `interval n = ((2n−1)/w, (2n+1)/w)`, 13 digits allowed -/
def interval : Num ⟶ Ix := ⟨start, ⊤ ≫ thirteen⟩
/-- the state's interval `(p/w, q/w)` -/
def iv : Ix ⟶ Interval := ⟨⟨π₁ ≫ π₁, ⊤ ≫ w⟩, ⟨π₁ ≫ π₂, ⊤ ≫ w⟩⟩
/-- tex-defn: the test `a < r < b` on an interval `(a, b)` and a real `r` -/
def inT : Interval × Real ⟶ Interval × Real := dom (⟨π₁ ≫ π₁, π₂⟩ ≫ lt) ≫ dom (⟨π₂, π₁ ≫ π₂⟩ ≫ lt)
/-- tex-defn: `r inrange (a, b) ⟺ a < r < b` -/
noncomputable def inrange : Ix ⟶ Real := iv ≫ ⟨𝟙, ⊤⟩ ≫ inT ≫ π₂
/-- tex-defn: `round r = n ⟺ 2n−1 < w·r < 2n+1`, i.e. `r` inside `interval n` -/
noncomputable def round : Real ⟶ Num := ⟨𝟙, ⊤⟩ ≫ dom (⟨π₂ ≫ interval ≫ iv, π₁⟩ ≫ inT) ≫ π₂
/-- the lengths `0…13` -/
def lens : Obj.one ⟶ Num := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9), ((), 10), ((), 11), ((), 12), ((), 13)}
/-- a digit -/
def digit : Obj.one ⟶ Num := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)}
/-- the decimals the specification reads: at most 13 digits, each in `0…9` -/
def Dec : Num.L ⟶ Num.L := L (ran digit) ≫ dom (Row.length ≫ ran lens)
/-- tex-defn: `intern ≜ val round`, on `Dec` -/
noncomputable def intern : Num.L ⟶ Num := Dec ≫ val ≫ round
/-- `a < 0 < b`: the empty decimal's value `0` is inside (the arm `arb°`) -/
def stopT : Ix ⟶ Ix := dom (⟨π₁ ≫ π₁, ⊤ ≫ zeroN⟩ ≫ Row.lt) ≫ dom (⟨⊤ ≫ zeroN, π₁ ≫ π₂⟩ ≫ Row.lt) ≫ dom (π₂ ≫ ran lens)
/-- `10x − w·d` at the digit `d` -/
def back (x : Num × Ix ⟶ Num) : Num × Ix ⟶ Num := ⟨⟨⊤ ≫ ten, x⟩ ≫ Row.times, ⟨⊤ ≫ w, π₁⟩ ≫ Row.times⟩ ≫ minus
/-- `step°` (10.9): a digit `d` and the state it leaves, `((10p − w·d, 10q − w·d), k − 1)`, where a digit is left
    (`1 ≤ k`) and `0 < 10q − w·d < w` -/
def unstep : Ix ⟶ Num × Ix :=
  ⟨⊤ ≫ digit, dom (π₂ ≫ ran lens) ≫ dom (⟨⊤ ≫ zeroN, π₂⟩ ≫ Row.lt)⟩ ≫ ⟨π₁, ⟨⟨back (π₂ ≫ π₁ ≫ π₁), back (π₂ ≫ π₁ ≫ π₂)⟩, ⟨π₂ ≫ π₂, ⊤ ≫ oneN⟩ ≫ minus⟩⟩ ≫
    dom (⟨⊤ ≫ zeroN, π₂ ≫ π₁ ≫ π₂⟩ ≫ Row.lt) ≫ dom (⟨π₂ ≫ π₁ ≫ π₂, ⊤ ≫ w⟩ ≫ Row.lt)
/-- tex-defn: `T = [arb, step]°`: stop where `a < 0 < b`, a digit where it leaves a legal state -/
def T : Ix ⟶ Obj.one + (Num × Ix) := stopT ≫ ⊤ ≫ inl ⊔ unstep ≫ inr
/-- tex-defn: `Q ≜ (l° !° r) ∪ 𝟙`, stopping preferred where it is legal -/
def Q : Obj.one + (Num × Ix) ⟶ Obj.one + (Num × Ix) :=
  ((inl : Obj.one ⟶ Obj.one + (Num × Ix))° ≫ (⊤ : Num × Ix ⟶ Obj.one)° ≫ inr) ⊔ 𝟙
/-- `wid k = 2·10^(13−k)`, the width `q − p` after `13 − k` digits -/
def wid : Num ⟶ Num := {(0, 20000000000000), (1, 2000000000000), (2, 200000000000), (3, 20000000000), (4, 2000000000), (5, 200000000), (6, 20000000), (7, 2000000), (8, 200000), (9, 20000), (10, 2000), (11, 200), (12, 20), (13, 2)}
/-- (10.9) on the states: `k ≤ 13`, `0 < q < w` and `q − p = wid k` -/
def P : Ix ⟶ Ix := dom (π₂ ≫ ran lens) ≫ dom (⟨⊤ ≫ zeroN, π₁ ≫ π₂⟩ ≫ Row.lt) ≫ dom (⟨π₁ ≫ π₂, ⊤ ≫ w⟩ ≫ Row.lt) ≫
  dom (π₂ ≫ wid ⊓ ⟨π₁ ≫ π₂, π₁ ≫ π₁⟩ ≫ minus)

/-- a decimal's length, bounded by the universe the order reads; tex-defn `R ≜ length ≤ length°` is written in place
    in `spec`: `length°` runs only tested on the pairs `est` meets, so `R` alone has no table -/
abbrev Len : Obj := Obj.long
def Len.U : Len ⟶ Len := range 0 20

/-! ## The program in integer arithmetic (B&dM p.263, tex-extern)

`f(p, q) = []` if `p < 0`, else `d : f(10p − w·d, 10q − w·d)` with `d = (10q) div w`; `extern n = f(2n−1, 2n+1)`. The pair
`(p, q)` stands for the interval `(p/w, q/w)`. -/

/-- the program's state: the pair `(p, q)` and the digits emitted so far -/
abbrev St : Obj := (Num × Num) × Num.L
/-- `d = (10q) div w` -/
def dig : Num × Num ⟶ Num := ⟨⟨⊤ ≫ ten, π₂⟩ ≫ Row.times, ⊤ ≫ w⟩ ≫ Row.div
/-- `10x − w·d` -/
def sub (x : Num × Num ⟶ Num) : Num × Num ⟶ Num := ⟨⟨⊤ ≫ ten, x⟩ ≫ Row.times, ⟨⊤ ≫ w, dig⟩ ≫ Row.times⟩ ≫ minus
/-- one digit: `d` appended, `(p, q)` to `(10p − w·d, 10q − w·d)` -/
def next : St ⟶ St := ⟨⟨π₁ ≫ sub π₁, π₁ ≫ sub π₂⟩, ⟨π₂, π₁ ≫ dig⟩ ≫ snoc⟩
/-- `p < 0`: stop -/
def stop : St ⟶ St := dom (⟨π₁ ≫ π₁, ⊤ ≫ zeroN⟩ ≫ Row.lt)
/-- the recursion's step, a no-op once stopped -/
def step : St × Num ⟶ St := π₁ ≫ (stop ⊔ (𝟙 - stop) ≫ next)
/-- six steps bound the recursion: the width `q − p = 2·10ᵏ` passes `w > q` by `k = 5`, so `p < 0` -/
def fuel : Obj.one ⟶ Num.L := {((), [0, 0, 0, 0, 0, 0])}
/-- tex-extern: `extern n = f(2n−1, 2n+1)`. `loop`, not a fold: the seed `(2n−1, 2n+1)` reads the input `n`, and the
    run has no unfold (`hyloL` is refused: "a term that needs keys where none are supplied") -/
def extern : Num ⟶ Num.L := ⟨⟨start, ⊤ ≫ (nil : Obj.one ⟶ Num.L)⟩, ⊤ ≫ fuel⟩ ≫ loop step ≫ π₂

/-! ## tex-run -/

/-- the inputs: `8192` (`0.125`, the book's run), `6554` (`≈ 0.1`), `32768` (`0.5`), `0` -/
def X : K ⟶ Num := {(0, 8192), (1, 6554), (2, 32768), (3, 0)}
/-- the decimals of at most three digits, the spec's candidates for these inputs -/
def cands : Obj.one ⟶ Num.L := ({((), [0, 0, 0])} : Obj.one ⟶ Num.L) ≫ «prefix» ≫ L (⊤ ≫ digit)
/-- The specification after `Λ(intern°) = interval Λ(inrange val°)` (B&dM p.260), on the candidates: a shortest
    decimal whose value is inside `interval n` -/
def spec : K ⟶ Num.L := X ≫ Λ (⟨interval ≫ iv, ⊤ ≫ cands⟩ ≫ dom (⟨π₁, π₂ ≫ val⟩ ≫ inT) ≫ π₂) ≫ est (Row.length ≫ leq Len.U ≫ Row.length°)
/-- the program on the inputs -/
def run : K ⟶ Num.L := X ≫ extern
/-- tex-defn examples: decimals, their values and their internal representations -/
def ex : K ⟶ Num.L := {(0, [1, 2, 5]), (1, [1]), (2, [5]), (3, [])}
def exVal : K ⟶ Real := ex ≫ val
def exInterval : K ⟶ Ix := X ≫ interval
/-- tex-run: the decompositions `T` offers at `interval n`: one digit each, `8192` its `1` -/
def exT : K ⟶ Obj.one + (Num × Ix) := X ≫ interval ≫ T
/-- tex-run: the pair the program stops at, `(−1000, 1000)` for `8192` after the digits 1, 2, 5 -/
def final : K ⟶ Num × Num := X ≫ ⟨⟨start, ⊤ ≫ (nil : Obj.one ⟶ Num.L)⟩, ⊤ ≫ fuel⟩ ≫ loop step ≫ π₁

-- the den simp set closes neither the list append nor the prefix and est these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.tex.next.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.tex.step.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.tex.extern.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.tex.cands.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.true]
---
warning: #rel_compile: no `Rel.Programs.tex.spec.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.tex.run.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.tex.final.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
-/
#guard_msgs in
#rel_compile prog

-- tex-defn: val [1,2,5] = 125/1000, val [] = 0/1; interval 8192 = (16383/w, 16385/w)
#guard prog.exVal.map Tab.toList == .ok [(0, (125, 1000)), (1, (1, 10)), (2, (5, 10)), (3, (0, 1))]
#guard prog.exInterval.map Tab.toList == .ok [(0, ((16383, 16385), 13)), (1, ((13107, 13109), 13)),
  (2, ((65535, 65537), 13)), (3, ((-1, 1), 13))]
-- tex-run: `T` at `interval n`: the one digit (10.9) admits, and at `0` also the stop
#guard (do let a ← prog.exT; pure ((a.toList : List (Int64 × (Unit ⊕ (Int64 × ((Int64 × Int64) × Int64))))) ==
  [(0, Sum.inr (1, ((32758, 32778), 12))), (1, Sum.inr (1, ((-2, 18), 12))), (2, Sum.inr (5, ((-10, 10), 12))), (3, Sum.inl ()),
    (3, Sum.inr (0, ((-10, 10), 12)))])) == .ok true
-- tex-run: the program is the specification on the runs, 8192 giving the book's 0.125
#guard prog.run.map Tab.toList == prog.spec.map Tab.toList
#guard prog.run.map Tab.toList == .ok [(0, [1, 2, 5]), (1, [1]), (2, [5]), (3, [])]
#guard prog.final.map Tab.toList == .ok [(0, (-1000, 1000)), (1, (-2, 18)), (2, (-10, 10)), (3, (-1, 1))]

end Rel.Programs.tex
