import Rel.Programs.FrameGroup

/-! The rows of `TestFrameStat` left in the text front end: the second moments at an `f64` column (`#rel_compile`
    checks the cast inside `var`, `cov`, `skewness` at it as `import Rel.Programs.FrameGroup

 from `f64` to `i64`: "$ from F (f64) to cov#4 (i64):
    not every f64 value is a i64 value") and the result at an `f32` object (`FrameStatCalc` fixes `F = f64`, and its
    cast to `f32` is refused: "$ from F (f64) to H (f32): not every f64 value is a f32 value, and $ keeps a number's
    value"). The mean and quantiles at `f64` and the date column run in `TestFrameStat`; `cumSum` at `f64` is
    `Row.sums` (`TestFrameTyped`'s `fsx`). -/

namespace Rel.Lang.TestFrameStatT

-- an `f64` column: the same definitions, the cast to `F` the identity
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup Rel.Programs.frameStat in
rel_program frameStatFloatT where
    obj N
    obj F : f64
    -- 0.5 2 3.5: mean 2; mean square (0.25 + 4 + 12.25)/3 = 5.5, var 5.5 − 4 = 1.5, svar 1.5·3/2 = 2.25, sdev 1.5
    f : N ⟶ F ≜ {(0,0.5),(1,2.0),(2,3.5)}
    test summarize(L(f) var, f) = {(∗,1.5)}
    test summarize(L(f) svar, f) = {(∗,2.25)}
    test summarize(L(f) sdev, f) = {(∗,1.5)}
    -- (x − 2)/1.5
    test zScore(f) = {(0,-1.0),(1,0.0),(2,1.0)}
    -- count 3, mean 2, sample std 1.5, min 0.5, max 3.5
    test describe(f) ⟨π₁, ⟨π₂ π₁, ⟨π₂ π₂ π₁ [{(∗,-1.0)}, 𝟙], π₂ π₂ π₂⟩⟩⟩ = {(∗,(3,(2.0,(1.5,(0.5,3.5)))))}
    -- symmetric: E[x³] = (0.125 + 8 + 42.875)/3 = 17 = 2·(3·1.5 + 4), so 0
    test summarize(L(f) skewness, f) = {(∗,0.0)}
    -- 0 0 0 0 2.5 (`s5` of `frameStatT` halved): μ = 0.5, var 1.25 − 0.25 = 1, E[x³] = 3.125, m3 = 3.125 − 0.5·3.25 = 1.5
    s5 : N ⟶ F ≜ {(0,0.0),(1,0.0),(2,2.5),(3,0.0),(4,0.0)}
    test summarize(L(s5) skewness, s5) = {(∗,1.5)}
    -- a = 0.5 1.5, b = 2a: E[ab] = 2.5, cov 2.5 − 1·2 = 0.5, devs 0.5 1, corr 1
    a : N ⟶ F ≜ {(0,0.5),(1,1.5)}
    b : N ⟶ F ≜ {(0,1.0),(1,3.0)}
    test summarize(L(⟨a, b⟩) cov, a) = {(∗,0.5)}
    test summarize(L(⟨a, b⟩) corr, a) = {(∗,1.0)}

-- the result at an `f32` object: the typed definition fixes `φ` at `H`, whose `sum` adds in `f64` and rounds once
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup Rel.Programs.frameStat in
rel_program frameStatF32T where
    obj N
    obj H : f32
    t : N ⟶ N ≜ {(0,1),(1,4),(2,7)}
    m : 1 ⟶ H ≜ summarize(L(t) avg, t)
    test m = {(∗,4.0)}

end Rel.Lang.TestFrameStatT
