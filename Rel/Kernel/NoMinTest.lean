module

public import Rel.Kernel.NoMin
public import Rel.Kernel.TestKit
public meta import Rel.Kernel.NoMin
public meta import Rel.Kernel.Scatter
public meta import Rel.Kernel.TestKit

@[expose] public section

/-! `knoMin`'s `decide`-beside-`#guard` pairs: each `example` evaluates the Lean body, each `#guard` the Rust export
`qlean_k_nomin`, against one literal. -/

namespace Rel.Kernel.NoMinTest
open Enc
open TestKit (u)

-- plain columns: small words, a negative base, a base at the least word, a range spanning all 64 bits (unknown)
example : knoMin .i64 (u 2) (wordsFoR #[5, 7]) = true := by decide +kernel
#guard knoMin .i64 (u 2) (wordsFoR #[5, 7]) == true
example : knoMin .i64 (u 2) (wordsFoR #[0xffffffffc4653600, 1000000000]) = true := by decide +kernel
#guard knoMin .i64 (u 2) (wordsFoR #[0xffffffffc4653600, 1000000000]) == true
example : knoMin .i64 (u 2) (wordsFoR #[0x8000000000000000, 1]) = false := by decide +kernel
#guard knoMin .i64 (u 2) (wordsFoR #[0x8000000000000000, 1]) == false
example : knoMin .i64 (u 2) (wordsFoR #[0x8000000000000001, 0x7fffffffffffffff]) = false := by decide +kernel
#guard knoMin .i64 (u 2) (wordsFoR #[0x8000000000000001, 0x7fffffffffffffff]) == false
-- no rows, `pos`, and a metadata too short to be one
example : knoMin .i64 (u 0) (wordsFoR #[]) = true := by decide +kernel
#guard knoMin .i64 (u 0) (wordsFoR #[]) == true
example : knoMin .i64 (u 5) .pos = true := by decide +kernel
#guard knoMin .i64 (u 5) .pos == true
example : knoMin .i64 (u 1) (.foR .empty .empty) = false := by decide +kernel
#guard knoMin .i64 (u 1) (.foR .empty .empty) == false

-- a flagged block: its null is residual 0, so a non-null row is at least `base + 1`
example : knoMin .i64 (u 3) (wordsFoR #[3, 0, 5] (nulMap #[0, 1, 0])) = true := by decide +kernel
#guard knoMin .i64 (u 3) (wordsFoR #[3, 0, 5] (nulMap #[0, 1, 0])) == true
example : knoMin .i64 (u 3) (wordsFoR #[0x8000000000000001, 0, 5] (nulMap #[0, 1, 0])) = false := by decide +kernel
#guard knoMin .i64 (u 3) (wordsFoR #[0x8000000000000001, 0, 5] (nulMap #[0, 1, 0])) == false

-- The base itself may be the forbidden word when residual zero is reserved.
example : knoMin .i64 (u 2) (wordsFoR #[0x8000000000000001, 0] (nulMap #[0, 1])) = true := by decide +kernel
#guard knoMin .i64 (u 2) (wordsFoR #[0x8000000000000001, 0] (nulMap #[0, 1])) == true

end Rel.Kernel.NoMinTest
