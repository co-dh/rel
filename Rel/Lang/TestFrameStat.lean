module public import Rel.Lang.TestFrameStatSum public import Rel.Lang.TestFrameStatMom public import Rel.Lang.TestFrameStatBig public import Rel.Lang.TestFrameStatQuant public import Rel.Lang.TestFrameStatDay public import Rel.Lang.TestFrameStatFlt public import Rel.Lang.TestFrameStatFltMom public import Rel.Lang.TestFrameStatF32

/-! The real-valued statistics of `Rel.Programs.FrameStatCalc` (`avg` `var` `svar` `dev` `sdev` `cov` `scov` `corr`
    `quantile` `genericPercentile` `skewness` `zScore` `valueProportions` `describe`) on integer and `f64` columns,
    against values worked by hand, exact in binary. The `Quant`, `Day` (a date column) and `Flt` (an `f64`
    column, `FltMom` its second moments) rows compile on their own; `TestFrameStatF32` pins the refused cast of
    a mean to `f32`. -/
