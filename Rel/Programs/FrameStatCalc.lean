module public import Rel.Programs.FrameGroupCalc @[expose] public section

rel_module

/-! # The dataframe library, part 3: real-valued statistics (`doc/dataframe-design.zh.typ` §3.1), as Lean declarations

The rows of the former `rel_program frameStat` (q's names), ported on `FrameCalc`/`FrameGroupCalc`: each lands in the
float object `F = f64`, values cast to `F` (`Row.«$»`) before they are summed or multiplied, so integer and float
columns both work. The text's rows are generic in `φ`; here `#rel_compile` checks a row that calls `avg` and `sqrt` at
an object variable as `i64` ("divide on dev#0: dev#0 is an object of i64"), so `F` is fixed (no `f32` result). A row
that counts takes the position universe `U`, as FrameCalc's rows do. The constants `0` and `1` at `F` are the casts of
the integers. `describe`'s max is `last` of the ascending set (the text's `take(-1) at(0)`, as `FrameCalc.splitOn` reads
it). -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc

namespace Rel.Programs.FrameStatCalc

/-- The float object every statistic lands in. -/
abbrev F : Obj := .atom .f64

variable {B C D : Obj}

/-- The mean, on the array of a column's values (`summarize(L(c) ≫ avg, c)`, `aggregate(a, L(x ≫ c) ≫ avg, x)`). -/
def avg [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : C.L ⟶ F := catMaybes ≫ L (Row.«$» : C ⟶ F) ≫ ⟨sum, length U ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫ Row.divide
/-- The pairs neither side of which is null. -/
def nonNullPair [OfNat C.El 0] : C × C ⟶ C × C := dom (π₁ ≫ nonNull) ≫ dom (π₂ ≫ nonNull)
/-- The population covariance: mean of the products less the product of the means, a pair holding a null dropped. -/
def cov [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : (C × C).L ⟶ F :=
  filter nonNullPair ≫ L ⟨π₁ ≫ (Row.«$» : C ⟶ F), π₂ ≫ (Row.«$» : C ⟶ F)⟩ ≫
    ⟨L Row.times ≫ (avg U : F.L ⟶ F), ⟨L π₁ ≫ (avg U : F.L ⟶ F), L π₂ ≫ (avg U : F.L ⟶ F)⟩ ≫ Row.times⟩ ≫ minus
/-- The sample covariance, scaled by `n/(n−1)`; none at one row (`n/0` times `0` is NaN, no row). -/
def scov [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : (C × C).L ⟶ F :=
  filter nonNullPair ≫ ⟨cov U, ⟨length U ≫ (Row.«$» : Obj.long ⟶ F),
    ⟨length U, (⊤ : (C × C).L ⟶ Obj.one) ≫ {((), 1)}⟩ ≫ minus ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫ Row.divide⟩ ≫
    Row.times
def var [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : C.L ⟶ F := L ⟨𝟙, 𝟙⟩ ≫ cov U
def svar [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : C.L ⟶ F := L ⟨𝟙, 𝟙⟩ ≫ scov U
def dev [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : C.L ⟶ F := (var U : C.L ⟶ F) ≫ (Row.sqrt : F ⟶ F)
def sdev [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : C.L ⟶ F := (svar U : C.L ⟶ F) ≫ (Row.sqrt : F ⟶ F)
/-- q's `cor` (the prelude's `cor` is the coreflexive of a relation's pairs). -/
def corr [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : (C × C).L ⟶ F :=
  ⟨cov U, ⟨L π₁ ≫ dev U, L π₂ ≫ dev U⟩ ≫ Row.times⟩ ≫ Row.divide
/-- Population skewness (DataHaskell's `skewness'`, m3/m2^1.5): m3 = E[x³] − μ(3σ² + μ²), each value cast before it
    is cubed. -/
def skewness [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) : C.L ⟶ F :=
  ⟨⟨L ((Row.«$» : C ⟶ F) ≫ ⟨⟨𝟙, 𝟙⟩ ≫ Row.times, 𝟙⟩ ≫ Row.times) ≫ (avg U : F.L ⟶ F),
      ⟨avg U, ⟨⟨var U, ⟨var U, var U⟩ ≫ plus⟩ ≫ plus, ⟨avg U, avg U⟩ ≫ Row.times⟩ ≫ plus⟩ ≫ Row.times⟩ ≫ minus,
    ⟨var U, dev U⟩ ≫ Row.times⟩ ≫ Row.divide
/-- The position `h = p·(n−1)` on `c` sorted (DataHaskell's `quantiles'`), none unless `0 ≤ p ≤ 1`. -/
def quantilePos (U : Obj.long ⟶ Obj.long) (p : Obj.one ⟶ F) (c : Obj.long ⟶ C) : Obj.one ⟶ F :=
  Row.dom (⟨p, ({((), 0)} : Obj.one ⟶ Obj.long) ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫ cor (leq (𝟙 : F ⟶ F))°) ≫
    Row.dom (⟨p, ({((), 1)} : Obj.one ⟶ Obj.long) ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫ cor (leq (𝟙 : F ⟶ F))) ≫
    ⟨p, ⟨count U c, {((), 1)}⟩ ≫ minus ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫ Row.times
/-- Linear interpolation (DataHaskell `quantiles'`): at `h` on `c` sorted, the rows `i` with `|h − i| < 1` weighted
    `1 − |h − i|`; q's `med` is `p = 0.5`. -/
def quantile (U : Obj.long ⟶ Obj.long) (p : Obj.one ⟶ F) (c : Obj.long ⟶ C) : Obj.one ⟶ F :=
  let e : Obj.long ⟶ F := ⟨(⊤ : Obj.long ⟶ Obj.one) ≫ quantilePos U p c, Row.dom c ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫ minus
  let w : Obj.long ⟶ F := ⟨(⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ≫ (Row.«$» : Obj.long ⟶ F),
    ⟨e, ⟨(⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ Obj.long) ≫ (Row.«$» : Obj.long ⟶ F), e⟩ ≫ minus⟩ ≫ Row.max⟩ ≫ minus
  let q : Obj.long ⟶ F := Row.dom (⟨w, (⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ Obj.long) ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫
    cor («<» (𝟙 : F ⟶ F))°) ≫ ⟨w, sortBy U 𝟙 c ≫ (Row.«$» : C ⟶ F)⟩ ≫ Row.times
  summarize (L q ≫ sum) q
/-- No interpolation, so any ordered `C` (DataHaskell `genericPercentile`): the sorted row at position `⌊h⌋`. -/
def genericPercentile (U : Obj.long ⟶ Obj.long) (p : Obj.one ⟶ F) (c : Obj.long ⟶ C) : Obj.one ⟶ C :=
  quantilePos U p c ≫ (Row.floor : F ⟶ Obj.long) ≫ Row.dom c ≫ sortBy U 𝟙 c
/-- Per row `(x − mean)/std`, the sample std (n − 1); none at one row. -/
def zScore [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ F :=
  ⟨⟨c ≫ (Row.«$» : C ⟶ F), (⊤ : Obj.long ⟶ Obj.one) ≫ summarize (L c ≫ avg U) c⟩ ≫ minus,
    (⊤ : Obj.long ⟶ Obj.one) ≫ summarize (L c ≫ sdev U) c⟩ ≫ Row.divide
def valueProportions (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ C × F :=
  valueCounts U a x ≫
    ⟨π₁, ⟨π₂ ≫ (Row.«$» : Obj.long ⟶ F), (⊤ : C × Obj.long ⟶ Obj.one) ≫ count U x ≫ (Row.«$» : Obj.long ⟶ F)⟩ ≫ Row.divide⟩
/-- count, mean, std (pandas: the sample one, null at one row), min, max of a column, each but count skipping the null. -/
def describe [OfNat C.El 0] (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) :
    Obj.one ⟶ Obj.long × (F × ((Obj.one + F) × (C × C))) :=
  ⟨summarize (L c ≫ catMaybes ≫ length U) c, ⟨summarize (L c ≫ avg U) c, ⟨tot (summarize (L c ≫ sdev U) c),
    ⟨summarize (L c ≫ catMaybes ≫ Λ «∋» ≫ elems ≫ «at» 0) c, summarize (L c ≫ catMaybes ≫ Λ «∋» ≫ elems ≫ last) c⟩⟩⟩⟩
/-- The days from `b` to `a`, at any date object `D`: each date read as its day count. -/
def daysBetween (a b : Obj.long ⟶ D) : Obj.long ⟶ Obj.long := ⟨a ≫ (Row.«$» : D ⟶ Obj.long), b ≫ (Row.«$» : D ⟶ Obj.long)⟩ ≫ minus

end Rel.Programs.FrameStatCalc
