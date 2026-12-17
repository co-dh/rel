import Rel.Programs.FrameGroup

/-! The rows of `TestFrameCols` left in the text front end: a negative `take` count (an open owner question) and
    `describe`, which reads `frameStat` (no Lean port yet). The fixture `frameData` is `TestFrameCols`' own. -/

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
    test summarize(L(x π₂) Λ(∋) elems take({(∗,-1)}) at(0), x) = {(∗,7)}

-- describe `v` (`frameStat`, a program of its own: its float objects would take part in reading the literals above):
-- count 8, mean 27/8 = 3.375, min 1, max 7; std √(255/56) ≈ 2.1339 is no float, so it is pinned in (2.125, 2.25):
-- 2.125² = 4.515625 < 255/56 < 5.0625 = 2.25²
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameStat frameData in
rel_program frameDescribe where
    obj F : f64
    test describe(x π₂) ⟨π₁, ⟨π₂ π₁, π₂ π₂ π₂⟩⟩ = {(∗,(8,(3.375,(1,7))))}
    test describe(x π₂) π₂ π₂ π₁ [{(∗,-1.0)}, 𝟙] <° {(2.125,∗)} = {(∗,∗)}
    test describe(x π₂) π₂ π₂ π₁ [{(∗,-1.0)}, 𝟙] < {(2.25,∗)} = {(∗,∗)}
    -- squares up to 49 and products v·2v up to 98 leave `N = 0…40`: mean square 123/8, var 123/8 − 3.375² = 255/64;
    -- cov(v, 2v) = 246/8 − 3.375·6.75 = 255/32
    test summarize(L(x π₂) var, x) = {(∗,3.984375)}
    test summarize(L(⟨x π₂, x π₂ ⟨𝟙,𝟙⟩plus⟩) cov, x) = {(∗,7.96875)}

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
