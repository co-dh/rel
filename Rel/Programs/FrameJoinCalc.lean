import Rel.Programs.FrameGroupCalc

rel_module

/-! # The dataframe library, part 3: joins and row concatenation (`doc/dataframe-design.zh.typ` §3.2, §3.3), as Lean
    declarations

The rows of `Rel.Programs.frameJoin`, ported on `Rel.Programs.FrameCalc` and `Rel.Programs.FrameGroupCalc`: positions
are `Obj.long`, and a row that counts or numbers takes the position universe `U`. The fixtures are
`Rel.Programs.FrameJoinCalcTest`. The old `rel_program frameJoin` stays while the `TestFrame*` files and the benches
open it.

The joins number their matching pairs with `asc` on a pair `(i, j)`, in the prelude's `lt` (`Prod.Lex`).

Not ported:
- `crossJoin`, `rightJoin`, `fullOuterJoin`: no test reads them (`crossJoin`'s `⊤` key reaches `#rel_compile`
  with no universe);
- `aj`: its tie-break is the prelude's `take`, which `#rel_compile` refuses (`unknown name 'take'`);
- `getDummies`: its target `⟨T ↦ 1+1⟩` is a family object, which a Lean def has no form for. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc

namespace Rel.Programs.FrameJoinCalc

variable {B D H K T W : Obj}

/-- The matching position pairs. -/
def J (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) : Obj.long ⟶ Obj.long := x ≫ a ≫ (y ≫ b)°
def semiJoin (U : Obj.long ⟶ Obj.long) (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ B :=
  Row.dom x ≫ asc U (Row.dom (J a b x y)) ≫ x
def antiJoin (U : Obj.long ⟶ Obj.long) (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ B :=
  Row.dom x ≫ asc U (Row.dom x - Row.dom (J a b x y)) ≫ x

/-- The matching pairs `k` numbered in `(i, j)` order, as the rows of both frames. -/
def joinOn (U : Obj.long ⟶ Obj.long) (k : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ B × D :=
  asc U (ran (pair 𝟙 k)) ≫ pair (π₁ ≫ x) (π₂ ≫ y)
def innerJoin (U : Obj.long ⟶ Obj.long) (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ B × D :=
  joinOn U (J a b x y) x y
/-- Every row of `x`, with its matches in `y` or `inl` where it has none. -/
def leftJoin (U : Obj.long ⟶ Obj.long) (a : B ⟶ K) (b : D ⟶ K) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) :
    Obj.long ⟶ B × (Obj.one + D) :=
  asc U (ran (pair 𝟙 (Row.dom x ≫ tot (J a b x y)))) ≫ pair (π₁ ≫ x) (nullLift y π₂)

/-- `<>`: `y`'s positions shifted past `x`'s, written as `(dom(y) (+n))°` since `(+n)°` reads its whole universe. -/
def append (U : Obj.long ⟶ Obj.long) (x y : Obj.long ⟶ B) : Obj.long ⟶ B :=
  x ⊔ (Row.dom y ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ count U x) ≫ plus)° ≫ y
def unionRows (U : Obj.long ⟶ Obj.long) (x y : Obj.long ⟶ B) : Obj.long ⟶ B := distinct U (append U x y)
def intersect (U : Obj.long ⟶ Obj.long) (x y : Obj.long ⟶ B) : Obj.long ⟶ B :=
  distinct U (semiJoin U (𝟙 : B ⟶ B) (𝟙 : B ⟶ B) x y)
def difference (U : Obj.long ⟶ Obj.long) (x y : Obj.long ⟶ B) : Obj.long ⟶ B :=
  distinct U (antiJoin U (𝟙 : B ⟶ B) (𝟙 : B ⟶ B) x y)
def symmetricDifference (U : Obj.long ⟶ Obj.long) (x y : Obj.long ⟶ B) : Obj.long ⟶ B :=
  append U (difference U x y) (difference U y x)

/-- Pivot long: each row once per value column `a`, `b`, as (id, column name, value); `melt` drops the id. -/
def pivotLong (U : Obj.long ⟶ Obj.long) (i : B ⟶ H) (s : Obj.one ⟶ T) (a : B ⟶ W) (t : Obj.one ⟶ T) (b : B ⟶ W)
    (x : Obj.long ⟶ B) : Obj.long ⟶ H × (T × W) :=
  append U (x ≫ pair i (pair ((⊤ : B ⟶ Obj.one) ≫ s) a)) (x ≫ pair i (pair ((⊤ : B ⟶ Obj.one) ≫ t) b))
def melt (U : Obj.long ⟶ Obj.long) (s : Obj.one ⟶ T) (a : B ⟶ W) (t : Obj.one ⟶ T) (b : B ⟶ W)
    (x : Obj.long ⟶ B) : Obj.long ⟶ T × W :=
  pivotLong U (𝟙 : B ⟶ B) s a t b x ≫ π₂

/-- Pivot wide: one row per key `k` of `x`, in first-occurrence order, its columns `w`. -/
def pivotOn (U : Obj.long ⟶ Obj.long) (k : B ⟶ K) (w : K ⟶ W) (x : Obj.long ⟶ B) : Obj.long ⟶ K × W :=
  firstOcc U (x ≫ k) ≫ x ≫ k ≫ pair 𝟙 w
/-- The column of the value `s` of `q`: `f` of the rows with that (key, value), null at a key with none. -/
def pivotCol (k : B ⟶ K) (q : B ⟶ T) (s : Obj.one ⟶ T) (f : Obj.long.L ⟶ D) (x : Obj.long ⟶ B) :
    K ⟶ Obj.one + D :=
  ran (x ≫ k) ≫ tot (pair 𝟙 ((⊤ : K ⟶ Obj.one) ≫ s) ≫ agg (x ≫ pair k q)° f)
def pivotWide (U : Obj.long ⟶ Obj.long) (k : B ⟶ K) (q : B ⟶ T) (s t : Obj.one ⟶ T) (f : Obj.long.L ⟶ D)
    (x : Obj.long ⟶ B) : Obj.long ⟶ K × ((Obj.one + D) × (Obj.one + D)) :=
  pivotOn U k (pair (pivotCol k q s f x) (pivotCol k q t f x)) x
/-- get_dummies' column of the value `s` of `c`: `inr` where a row's `c` is `s`, `inl` elsewhere. -/
def dummy (c : B ⟶ T) (s : Obj.one ⟶ T) (x : Obj.long ⟶ B) : Obj.long ⟶ Obj.one + Obj.one :=
  Row.dom x ≫ tot (x ≫ c ≫ s°)

#rel_compile prog

end Rel.Programs.FrameJoinCalc
