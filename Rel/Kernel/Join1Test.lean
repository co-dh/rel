module

public import Rel.Kernel.Join1
public import Rel.Kernel.TestKit
public meta import Rel.Kernel.TestKit
public meta import Rel.Kernel.Join1

@[expose] public section

/-! `kjoin1`'s `decide`-beside-`#guard` pairs: each `example` evaluates the Lean body, each `#guard` the Rust export
`qlean_k_join1`, against one literal. -/

namespace Rel.Kernel.Join1Test
open Enc
open TestKit (u)

/-- `xs` as an `i64` key column in the `foR` the kernels answer (`wordsFoR`). -/
def col (xs : List UInt64) : AscKey × Enc := (.atom .i64, wordsFoR xs.toArray)

abbrev Ans := String ⊕ Option (Nat × List UInt64 × List UInt64)

/-- An answer as its error, `none`, or its count and the words `Enc.raw` reads from `iR` and `iS` (`k` of each, `k`
the count the literal expects, as a `USize` the kernel reduces). -/
def view (k : USize) : Except String (Option (Nat × Enc × Enc)) → Ans
  | .error s => .inl s
  | .ok none => .inr none
  | .ok (some (c, r, s)) => .inr (some (c, (raw .i64 k r).toList, (raw .i64 k s).toList))

-- R middle `3 1 4 1`, S keys `1 5 3`: rows 0, 1, 3 meet S rows 2, 0, 0; row 2 meets none
def meet : Ans := .inr (some (3, [0, 1, 3], [2, 0, 0]))
example : view (u 3) (kjoin1 (u 7) (u 4) [col [3, 1, 4, 1, 1, 5, 3]]) = meet := by decide +kernel
#guard view (u 3) (kjoin1 (u 7) (u 4) [col [3, 1, 4, 1, 1, 5, 3]]) == meet
-- an S key repeated, early or late, is `none`, whatever R holds
example : view (u 0) (kjoin1 (u 5) (u 2) [col [7, 8, 1, 1, 3]]) = .inr none := by decide +kernel
#guard view (u 0) (kjoin1 (u 5) (u 2) [col [7, 8, 1, 1, 3]]) == .inr none
example : view (u 0) (kjoin1 (u 6) (u 2) [col [7, 8, 3, 1, 2, 3]]) = .inr none := by decide +kernel
#guard view (u 0) (kjoin1 (u 6) (u 2) [col [7, 8, 3, 1, 2, 3]]) == .inr none
-- two columns: `(1,0) (1,1)` in S are two keys; R `(1,1) (2,0) (1,0)` meet S rows 1, none, 0
def two : Ans := .inr (some (2, [0, 2], [1, 0]))
example : view (u 2) (kjoin1 (u 5) (u 3) [col [1, 2, 1, 1, 1], col [1, 0, 0, 0, 1]]) = two := by decide +kernel
#guard view (u 2) (kjoin1 (u 5) (u 3) [col [1, 2, 1, 1, 1], col [1, 0, 0, 0, 1]]) == two
-- two columns where S repeats `(1,1)` though each column alone has a repeat only
example : view (u 0) (kjoin1 (u 4) (u 1) [col [1, 1, 2, 1], col [1, 1, 1, 1]]) = .inr none := by decide +kernel
#guard view (u 0) (kjoin1 (u 4) (u 1) [col [1, 1, 2, 1], col [1, 1, 1, 1]]) == .inr none
-- no R row, no S row, and no column (every row the empty key: one S row meets every R row, two are a repeat)
def empty : Ans := .inr (some (0, [], []))
example : view (u 0) (kjoin1 (u 2) (u 0) [col [1, 2]]) = empty := by decide +kernel
#guard view (u 0) (kjoin1 (u 2) (u 0) [col [1, 2]]) == empty
example : view (u 0) (kjoin1 (u 2) (u 2) [col [1, 2]]) = empty := by decide +kernel
#guard view (u 0) (kjoin1 (u 2) (u 2) [col [1, 2]]) == empty
def all : Ans := .inr (some (2, [0, 1], [0, 0]))
example : view (u 2) (kjoin1 (u 3) (u 2) []) = all := by decide +kernel
#guard view (u 2) (kjoin1 (u 3) (u 2) []) == all
example : view (u 0) (kjoin1 (u 4) (u 2) []) = .inr none := by decide +kernel
#guard view (u 0) (kjoin1 (u 4) (u 2) []) == .inr none
-- `f64` at `kasc`'s equality, the stored bits: `-0.0` and `0.0` are two keys
def floats : Ans := .inr (some (2, [0, 1], [1, 0]))
example : view (u 2) (kjoin1 (u 4) (u 2) [(.atom .f64, wordsFoR #[0x8000000000000000, 0, 0, 0x8000000000000000])]) =
    floats := by decide +kernel
#guard view (u 2) (kjoin1 (u 4) (u 2) [(.atom .f64, wordsFoR #[0x8000000000000000, 0, 0, 0x8000000000000000])]) == floats
-- the errors in order: a column that does not read, named by its place in `es`; then `n > N`
def short : Ans := .inl "join1: es[1]: asc: foR: 0 blocks of 2^10 and a 0-byte pack are not the layout of 3 elements"
example : view (u 0) (kjoin1 (u 3) (u 4) [col [1, 2, 3], col []]) = short := by decide +kernel
#guard view (u 0) (kjoin1 (u 3) (u 4) [col [1, 2, 3], col []]) == short
def past : Ans := .inl "join1: 3 R rows past the 2 rows"
example : view (u 0) (kjoin1 (u 2) (u 3) [col [1, 2]]) = past := by decide +kernel
#guard view (u 0) (kjoin1 (u 2) (u 3) [col [1, 2]]) == past

/-- `xs` with the rows `ns` null (`1+atom`, in band) as an `i64` key column; a null row's word is never read. -/
def ncol (xs : List UInt64) (ns : List Nat) : AscKey × Enc :=
  (.atom .i64, wordsFoR xs.toArray (Column.packIds 1 xs.length fun i => (ns.contains i).toNat))

-- all nulls are one key: R `null 1`, S `null 2` meet at the null; S `null null` is a repeat
def nul : Ans := .inr (some (1, [0], [0]))
example : view (u 1) (kjoin1 (u 4) (u 2) [ncol [0, 1, 0, 2] [0, 2]]) = nul := by decide +kernel
#guard view (u 1) (kjoin1 (u 4) (u 2) [ncol [0, 1, 0, 2] [0, 2]]) == nul
example : view (u 0) (kjoin1 (u 3) (u 1) [ncol [0, 5, 9] [1, 2]]) = .inr none := by decide +kernel
#guard view (u 0) (kjoin1 (u 3) (u 1) [ncol [0, 5, 9] [1, 2]]) == .inr none

/-! `cells` keys: rows are equal when their cells have one length and equal element codes. -/

def cells (n c : USize) (lo hi : List UInt64) (els : List (AscKey × Enc)) (ix : List UInt64) : AscKey × Enc :=
  (.cells n c (wordsFoR lo.toArray) (wordsFoR hi.toArray) els, wordsFoR ix.toArray)

-- payload `5 1 5`; cells `[]`, `[5]`, `[5,1]`, `[1]`, `[5]`: R rows name cells 1 2 0, S rows cells 4 3: R row 0
-- (`[5]`) meets S row 0 (cell 4, `[5]`)
def cs : Ans := .inr (some (1, [0], [0]))
example : view (u 1) (kjoin1 (u 5) (u 3)
    [cells (u 5) (u 3) [0, 0, 0, 1, 2] [0, 1, 2, 2, 3] [col [5, 1, 5]] [1, 2, 0, 4, 3]]) = cs := by decide +kernel
#guard view (u 1) (kjoin1 (u 5) (u 3)
    [cells (u 5) (u 3) [0, 0, 0, 1, 2] [0, 1, 2, 2, 3] [col [5, 1, 5]] [1, 2, 0, 4, 3]]) == cs

-- past a block of `2 ^ 10`, `#guard` only: R `0 … 1999` against S `1999 … 1000` (descending, so the sorted pass does
-- not decide), then against S with `1000` again at its end
#guard view (u 1000) (kjoin1 (u 3000) (u 2000) [col ((List.range 2000 ++ (List.range 1000).reverse.map (· + 1000)).map Nat.toUInt64)]) ==
  .inr (some (1000, (List.range' 1000 1000).map Nat.toUInt64, (List.range 1000).reverse.map Nat.toUInt64))
#guard view (u 0) (kjoin1 (u 3001) (u 2000) [col ((List.range 2000 ++ (List.range 1000).reverse.map (· + 1000) ++ [1000]).map Nat.toUInt64)]) ==
  .inr none
-- S ascending with no repeat, and with one at its end; R in shuffled order (`7 i mod 2000`)
#guard view (u 2000) (kjoin1 (u 4000) (u 2000) [col (((List.range 2000).map (7 * · % 2000) ++ List.range 2000).map Nat.toUInt64)]) ==
  .inr (some (2000, (List.range 2000).map Nat.toUInt64, (List.range 2000).map fun i => (7 * i % 2000).toUInt64))
#guard view (u 0) (kjoin1 (u 4001) (u 2000) [col (((List.range 2000).map (7 * · % 2000) ++ List.range 2000 ++ [1999]).map Nat.toUInt64)]) ==
  .inr none

end Rel.Kernel.Join1Test
