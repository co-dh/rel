import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean.Compile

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
/-- tex-defn: `interval n = ((2n−1)/w, (2n+1)/w)` -/
def interval : Num ⟶ Interval :=
  ⟨⟨⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ oneN⟩ ≫ minus, ⊤ ≫ w⟩, ⟨⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ oneN⟩ ≫ plus, ⊤ ≫ w⟩⟩
/-- tex-defn: the test `a < r < b` on an interval `(a, b)` and a real `r` -/
def inT : Interval × Real ⟶ Interval × Real := dom (⟨π₁ ≫ π₁, π₂⟩ ≫ lt) ≫ dom (⟨π₂, π₁ ≫ π₂⟩ ≫ lt)
/-- tex-defn: `r inrange (a, b) ⟺ a < r < b` -/
noncomputable def inrange : Interval ⟶ Real := ⟨𝟙, ⊤⟩ ≫ inT ≫ π₂
/-- tex-defn: `round r = n ⟺ 2n−1 < w·r < 2n+1`, i.e. `r` inside `interval n` -/
noncomputable def round : Real ⟶ Num := ⟨𝟙, ⊤⟩ ≫ dom (⟨π₂ ≫ interval, π₁⟩ ≫ inT) ≫ π₂
/-- tex-defn: `intern ≜ val round` -/
noncomputable def intern : Num.L ⟶ Num := val ≫ round

/-- a decimal's length, bounded by the universe the order reads; tex-defn `R ≜ length ≤ length°` is written in place
    in `spec`: `length°` runs only tested on the pairs `est` meets, so `R` alone has no table -/
abbrev Len : Obj := Obj.long
def Len.U : Len ⟶ Len := range 0 20

/-! ## The program in integer arithmetic (B&dM p.263, tex-extern)

`f(p, q) = []` if `p < 0`, else `d : f(10p − w·d, 10q − w·d)` with `d = (10q) div w`; `extern n = f(2n−1, 2n+1)`. The pair
`(p, q)` stands for the interval `(p/w, q/w)`. -/

/-- the program's state: the pair `(p, q)` and the digits emitted so far -/
abbrev St : Obj := (Num × Num) × Num.L
/-- `(2n−1, 2n+1)`, the program's `interval` -/
def start : Num ⟶ Num × Num := ⟨⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ oneN⟩ ≫ minus, ⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ oneN⟩ ≫ plus⟩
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
/-- a digit -/
def digit : Obj.one ⟶ Num := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)}
/-- the decimals of at most three digits, the spec's candidates for these inputs -/
def cands : Obj.one ⟶ Num.L := ({((), [0, 0, 0])} : Obj.one ⟶ Num.L) ≫ «prefix» ≫ L (⊤ ≫ digit)
/-- The specification after `Λ(intern°) = interval Λ(inrange val°)` (B&dM p.260), on the candidates: a shortest
    decimal whose value is inside `interval n` -/
def spec : K ⟶ Num.L := X ≫ Λ (⟨interval, ⊤ ≫ cands⟩ ≫ dom (⟨π₁, π₂ ≫ val⟩ ≫ inT) ≫ π₂) ≫ est (Row.length ≫ leq Len.U ≫ Row.length°)
/-- the program on the inputs -/
def run : K ⟶ Num.L := X ≫ extern
/-- tex-defn examples: decimals, their values and their internal representations -/
def ex : K ⟶ Num.L := {(0, [1, 2, 5]), (1, [1]), (2, [5]), (3, [])}
def exVal : K ⟶ Real := ex ≫ val
def exInterval : K ⟶ Interval := X ≫ interval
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
#guard prog.exInterval.map Tab.toList == .ok [(0, ((16383, 131072), (16385, 131072))),
  (1, ((13107, 131072), (13109, 131072))), (2, ((65535, 131072), (65537, 131072))), (3, ((-1, 131072), (1, 131072)))]
-- tex-run: the program is the specification on the runs, 8192 giving the book's 0.125
#guard prog.run.map Tab.toList == prog.spec.map Tab.toList
#guard prog.run.map Tab.toList == .ok [(0, [1, 2, 5]), (1, [1]), (2, [5]), (3, [])]
#guard prog.final.map Tab.toList == .ok [(0, (-1000, 1000)), (1, (-2, 18)), (2, (-10, 10)), (3, (-1, 1))]

end Rel.Programs.tex
