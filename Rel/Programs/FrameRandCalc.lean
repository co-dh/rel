module

public import Rel.Programs.FrameStatCalc

@[expose] public section

rel_module

/-! # The random source of the dataframe library (`doc/dataframe-design.zh.typ` F8), as Lean declarations

The rows of the former `rel_program frameRand`, ported on `Rel.Programs.FrameCalc`: `rand(s, x)` is splitmix64
(`Row.mix`) at the counter `i + s` of each position `i`, a pure hash, so every row answers the same for the same seed
`s`. The draws are `Obj.long` (the old `R : i64`), so the old cast `𝟙 $ R` of a position is `𝟙`. The fixtures are
`Rel.Lang.TestFrameRand`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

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
/-- The rows whose draw is below `p·2^63`, read as `draw div 2^10 < p·2^53` so the draw is an exact `f64`;
    `randomRest` is the other rows, so the two split `x`. -/
def randomSplit (s : Obj.one ⟶ Obj.long) (p : Obj.one ⟶ F) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Row.dom (⟨⟨rand s x, (⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 1024)} : Obj.one ⟶ Obj.long)⟩ ≫ Row.div ≫
      (Row.«$» : Obj.long ⟶ F),
    (⊤ : Obj.long ⟶ Obj.one) ≫ ⟨p, ({((), 9007199254740992.0)} : Obj.one ⟶ F)⟩ ≫ Row.times⟩ ≫
      cor («<» (𝟙 : F ⟶ F))) ≫ x
def randomRest (s : Obj.one ⟶ Obj.long) (p : Obj.one ⟶ F) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  (Row.dom x - Row.dom (randomSplit s p x)) ≫ x
/-- The fold of each row, `0 … k − 1`. -/
def kFolds (s k : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ Obj.long :=
  ⟨rand s x, (⊤ : Obj.long ⟶ Obj.one) ≫ k⟩ ≫ Row.mod

end Rel.Programs.FrameRandCalc
