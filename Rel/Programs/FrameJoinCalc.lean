import Rel.Programs.FrameGroupCalc

rel_module

/-! # The dataframe library, part 3: joins and row concatenation (`doc/dataframe-design.zh.typ` §3.2, §3.3), as Lean
    declarations

The rows of `Rel.Programs.frameJoin`, ported on `Rel.Programs.FrameCalc` and `Rel.Programs.FrameGroupCalc`: positions
are `Obj.long`, and a row that counts or numbers takes the position universe `U`. The fixtures are
`Rel.Programs.FrameJoinCalcTest`. The old `rel_program frameJoin` stays while the `TestFrame*` files and the benches
open it.

The joins number their matching pairs with `asc` on a pair `(i, j)`, in the prelude's `lt` (`Prod.Lex`).

`aj`'s tie-break `take({(∗,-1)}) at(0)` is the prelude's `last`.

Not ported:
- `getDummies`: its target `⟨T ↦ 1+1⟩` is a family object, which a Lean def has no form for. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc

namespace Rel.Programs.FrameJoinCalc

variable {B D H K P T W : Obj} [OfNat P.El 0]

/-- The matching position pairs. -/
def J (a : B ⟶ K) (b : D ⟶ K) (x : P ⟶ B) (y : P ⟶ D) : P ⟶ P := x ≫ a ≫ (y ≫ b)°
def semiJoin (U : P ⟶ P) (a : B ⟶ K) (b : D ⟶ K) (x : P ⟶ B) (y : P ⟶ D) :
    P ⟶ B :=
  Row.dom x ≫ asc U (Row.dom (J a b x y)) ≫ x
def antiJoin (U : P ⟶ P) (a : B ⟶ K) (b : D ⟶ K) (x : P ⟶ B) (y : P ⟶ D) :
    P ⟶ B :=
  Row.dom x ≫ asc U (Row.dom x - Row.dom (J a b x y)) ≫ x

/-- The matching pairs `k` numbered in `(i, j)` order, as the rows of both frames. -/
def joinOn (U : P ⟶ P) (k : P ⟶ P) (x : P ⟶ B) (y : P ⟶ D) :
    P ⟶ B × D :=
  asc U (ran (pair 𝟙 k)) ≫ pair (π₁ ≫ x) (π₂ ≫ y)
def innerJoin (U : P ⟶ P) (a : B ⟶ K) (b : D ⟶ K) (x : P ⟶ B) (y : P ⟶ D) :
    P ⟶ B × D :=
  joinOn U (J a b x y) x y
/-- Every pair of rows: the inner join on the constant key, at `1 = {∗}` so its `⊤` has a universe (§a). -/
def crossJoin (U : P ⟶ P) (x : P ⟶ B) (y : P ⟶ D) : P ⟶ B × D :=
  innerJoin U (⊤ : B ⟶ Obj.one) (⊤ : D ⟶ Obj.one) x y
-- the left joins stay at `long`: their `asc` orders `P × (1+P)`, and the order of `1+P` is an atom's only
/-- Every row of `x`, with its matches in `y` or `inl` where it has none. -/
def leftJoin (U : Obj.long ⟶ Obj.long) (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ B × (Obj.one + D) :=
  asc U (ran (pair 𝟙 (Row.dom x ≫ tot (J a b x y)))) ≫ pair (π₁ ≫ x) (nullLift y π₂)
/-- Every row of `y`, with its matches in `x` or `inl` where it has none: the left join with the sides swapped. -/
def rightJoin (U : Obj.long ⟶ Obj.long) (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ (Obj.one + B) × D :=
  leftJoin U b a y x ≫ pair π₂ π₁

/-- `<>`: `y`'s positions shifted past `x`'s, written as `(dom(y) (+n))°` since `(+n)°` reads its whole universe. -/
def append (U : P ⟶ P) (x y : P ⟶ B) : P ⟶ B :=
  x ⊔ (Row.dom y ≫ pair 𝟙 ((⊤ : P ⟶ Obj.one) ≫ count U x) ≫ plus)° ≫ y
/-- The left join, then `y`'s rows with no match, null on the left. -/
def fullOuterJoin (U : Obj.long ⟶ Obj.long) (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ (Obj.one + B) × (Obj.one + D) :=
  append U (leftJoin U a b x y ≫ pair (π₁ ≫ inr) π₂) (antiJoin U b a y x ≫ pair ((⊤ : D ⟶ Obj.one) ≫ inl) inr)
/-- q's aj, linear: `r` counts `y`'s rows of a key up to a time (`sums` along the time), so `m` meets the latest
    `u ≤ t`; `last` of the matches is q's tie-break; `Row.dom x` before `tot`: its `𝟙 - dom` has no universe. -/
def aj (U : P ⟶ P) (k : B ⟶ K) (t : B ⟶ T) (h : D ⟶ K) (u : D ⟶ T) (x : P ⟶ B)
    (y : P ⟶ D) : P ⟶ B × (Obj.one + D) :=
  let r := pair π₁ (Row.sums (counts U (ran (x ≫ pair k t)) (y ≫ pair h u)°))
  let m := x ≫ pair k t ≫ r ≫ (y ≫ pair h u ≫ r)°
  pair x (Row.dom x ≫ tot (agg m last ≫ y))
def unionRows (U : P ⟶ P) (x y : P ⟶ B) : P ⟶ B := distinct U (append U x y)
def intersect (U : P ⟶ P) (x y : P ⟶ B) : P ⟶ B :=
  distinct U (semiJoin U (𝟙 : B ⟶ B) (𝟙 : B ⟶ B) x y)
def difference (U : P ⟶ P) (x y : P ⟶ B) : P ⟶ B :=
  distinct U (antiJoin U (𝟙 : B ⟶ B) (𝟙 : B ⟶ B) x y)
def symmetricDifference (U : P ⟶ P) (x y : P ⟶ B) : P ⟶ B :=
  append U (difference U x y) (difference U y x)

/-- Pivot long: each row once per value column `a`, `b`, as (id, column name, value); `melt` drops the id. -/
def pivotLong (U : P ⟶ P) (i : B ⟶ H) (s : Obj.one ⟶ T) (a : B ⟶ W) (t : Obj.one ⟶ T) (b : B ⟶ W)
    (x : P ⟶ B) : P ⟶ H × (T × W) :=
  append U (x ≫ pair i (pair ((⊤ : B ⟶ Obj.one) ≫ s) a)) (x ≫ pair i (pair ((⊤ : B ⟶ Obj.one) ≫ t) b))
def melt (U : P ⟶ P) (s : Obj.one ⟶ T) (a : B ⟶ W) (t : Obj.one ⟶ T) (b : B ⟶ W)
    (x : P ⟶ B) : P ⟶ T × W :=
  pivotLong U (𝟙 : B ⟶ B) s a t b x ≫ π₂

/-- Pivot wide: one row per key `k` of `x`, in first-occurrence order, its columns `w`. -/
def pivotOn (U : P ⟶ P) (k : B ⟶ K) (w : K ⟶ W) (x : P ⟶ B) : P ⟶ K × W :=
  firstOcc U (x ≫ k) ≫ x ≫ k ≫ pair 𝟙 w
/-- The column of the value `s` of `q`: `f` of the rows with that (key, value), null at a key with none. -/
def pivotCol (k : B ⟶ K) (q : B ⟶ T) (s : Obj.one ⟶ T) (f : P.L ⟶ D) (x : P ⟶ B) :
    K ⟶ Obj.one + D :=
  ran (x ≫ k) ≫ tot (pair 𝟙 ((⊤ : K ⟶ Obj.one) ≫ s) ≫ agg (x ≫ pair k q)° f)
def pivotWide (U : P ⟶ P) (k : B ⟶ K) (q : B ⟶ T) (s t : Obj.one ⟶ T) (f : P.L ⟶ D)
    (x : P ⟶ B) : P ⟶ K × ((Obj.one + D) × (Obj.one + D)) :=
  pivotOn U k (pair (pivotCol k q s f x) (pivotCol k q t f x)) x
/-- get_dummies' column of the value `s` of `c`: `inr` where a row's `c` is `s`, `inl` elsewhere. -/
def dummy (c : B ⟶ T) (s : Obj.one ⟶ T) (x : P ⟶ B) : P ⟶ Obj.one + Obj.one :=
  Row.dom x ≫ tot (x ≫ c ≫ s°)

#rel_compile prog

end Rel.Programs.FrameJoinCalc
