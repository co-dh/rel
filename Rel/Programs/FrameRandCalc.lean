import Rel.Programs.FrameGroupCalc

rel_module

/-! # The random source of the dataframe library (`doc/dataframe-design.zh.typ` F8), as Lean declarations

The rows of `Rel.Programs.frameRand`, ported on `Rel.Programs.FrameCalc`: `rand(s, x)` is splitmix64 (`Row.mix`) at the
counter `i + s` of each position `i`, a pure hash, so every row answers the same for the same seed `s`. The draws are
`Obj.long` (the old `R : i64`), so the old cast `𝟙 $ R` of a position is `𝟙`. The fixtures are
`Rel.Lang.TestFrameRand`.

Not ported: `randomSplit`, `randomRest`, `kFolds`: they read `div`, `mod`, `times`, not yet `Rel.Prog` words (GEN-F2),
and an `f64` fraction. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc

namespace Rel.Programs.FrameRandCalc

variable {B C : Obj}

/-- The seeded stream (numpy `default_rng(s)`, as a relation): position `i` to the draw `mix(i + s)`; it has no domain
    of its own, so a reader bounds it (`rand`, `Take U n (mkRandom s)`). -/
def mkRandom (s : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long :=
  pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ s) ≫ plus ≫ Row.mix
def rand (s : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ Obj.long := Row.dom x ≫ mkRandom s
/-- The rows in the order of their draws (`iasc` is stable, so equal draws keep position order). -/
def shuffle (U : Obj.long ⟶ Obj.long) (s : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Row.dom x ≫ iasc U (rand s x) ≫ x
def sample (U : Obj.long ⟶ Obj.long) (s n : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Take U n (shuffle U s x)
/-- `sample` within each group of `x ≫ a` (pandas `groupby(a).sample(n)`): in `shuffle`'s order, the rows whose count
    within their group (`sumsBy` of ones, from 1) is at most `n`; one group is `sample`. -/
def stratifiedSample (U : Obj.long ⟶ Obj.long) (s n : Obj.one ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) :
    Obj.long ⟶ B :=
  let y := shuffle U s x
  Row.dom y ≫ asc U (Row.dom (pair (sumsBy (y ≫ a) (Row.dom y ≫ (⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 1)} : Obj.one ⟶ Obj.long)))
    ((⊤ : Obj.long ⟶ Obj.one) ≫ n) ≫ cor (leq (𝟙 : Obj.long ⟶ Obj.long)))) ≫ y

#rel_compile prog

end Rel.Programs.FrameRandCalc
