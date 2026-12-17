import Rel.Programs.FrameGroup

/-! The rows of `TestFrameCols` left in the text front end: a negative `take` count and `pow` with a cast integer
    base. `describe`, `var` and `cov` run in `TestFrameStat` (`ds`, `vr`, `cv`). The fixture `frameData` is
    `TestFrameCols`' own. -/

namespace Rel.Lang.TestFrameColsT

-- `I` (not `P`, prelude's relator) holds 16 positions for an 8-row frame
open Rel.Programs.prelude in
rel_program frameData where
    obj K = {A,B,C}
    obj N = 0…40
    obj I = 0…15
    x : I ⟶ K×N ≜ {(0,(B,5)),(1,(A,3)),(2,(B,5)),(3,(C,1)),(4,(A,7)),(5,(C,2)),(6,(B,1)),(7,(A,3))}

-- max as the last of the sorted set: `take(-1)`, a negative count
open Rel.Programs.prelude Rel.Programs.frame frameData in
rel_program frameColsT where
    test summarize(L(x π₂) Λ(∋) elems last, x) = {(∗,7)}

-- `pow` with a cast integer base: `#rel_compile` reads `⟨a ≫ $, …⟩ ≫ xexp` at `a`'s `i64`, so these rows stay here
open Rel.Programs.prelude frameData in
rel_program framePow where
    obj F : f64
    obj L : i64
    a : I ⟶ L ≜ {(0,-2),(1,3),(2,0),(3,1)}
    e : I ⟶ L ≜ {(0,3),(1,2),(2,0),(3,5)}
    three : I ⟶ L ≜ ⊤ {(∗,3)}
    test ⟨a $ F, three $ F⟩xexp = {(0,-8.0),(1,27.0),(2,0.0),(3,1.0)}
    test ⟨a $ F, e $ F⟩xexp = {(0,-8.0),(1,9.0),(2,1.0),(3,1.0)}
    -- derive `v^v` on the fixture: `v = 5 3 5 1 7 2 1 3`
    test x ⟨𝟙, ⟨π₂ $ F, π₂ $ F⟩xexp⟩ = {(0,((B,5),3125.0)),(1,((A,3),27.0)),(2,((B,5),3125.0)),(3,((C,1),1.0)),
      (4,((A,7),823543.0)),(5,((C,2),4.0)),(6,((B,1),1.0)),(7,((A,3),27.0))}

-- by hand: `(-2)^3 = -8`, `3^3 = 27`, `0^3 = 0`; `3^2 = 9`, `0^0 = 1`, `1^5 = 1`; `5^5 = 3125`, `7^7 = 823543`

end Rel.Lang.TestFrameColsT
