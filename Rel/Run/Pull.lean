module

public import Rel.Run.Comp
public import Rel.Run.SetOps

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `pull(c, Q) = dom(c ≫ Q)` (`doc/rel-architecture.zh.typ` 用途 1) without the composition's sort when `c`'s values
are atoms: `Q`'s keys, read as `keyChain t` words, as a membership bitmap over their span (`kscatter`), each row of `c` reading its bit
(`kgather`), the hit rows kept (`Tab.keep`) and their keys deduplicated (`Tab.dom`). Only kernels run. -/

namespace Rel
open Rel.Kernel

namespace Tab

/-- The chain taking a word of `t` to the word `pull` compares: an integer-stored atom's value as an `i64` (`widen`),
so keys crossing 0 span their values, not their zero-extended words; any other atom's word as stored, one to one with
its elements. A float keeps its raw bits, whose order is not its value's: its span is one of bit patterns, which seldom
fits, so it mostly falls back to the sort. -/
def keyChain (t : QAtomicType) : List (Op × UInt64) := if t.intOrd then widen t else []

/-- The signed least and greatest of the `m` words of `x` read at `t` through `keyChain t` (`kscan .min`, `.max`
folds), `(0, 0)` when `m = 0`. -/
def colSpan (t : QAtomicType) (m : USize) (x : Enc) : Except String (UInt64 × UInt64) := do
  let z ← colConst m 0
  let lo := (← kscan .min false t .i64 m (some z) [(m, x), (m, x)] (keyChain t) [] true).2.getD 0
  let hi := (← kscan .max false t .i64 m (some z) [(m, x), (m, x)] (keyChain t) [] true).2.getD 0
  pure (lo, hi)

/-- Each of `c`'s `n` rows' bit: 1 iff its value is a key of `Q` (`Tab.pullHit_bit`). Cells `1 .. span` hold `Q`'s
span `[lo, hi]` (`span = hi - lo + 1`), a key `k` at `k - lo + 1`; a value `x` reads cell `min(x - lo, span) + 1`,
unsigned (the signed `.min` meets both sides shifted by `2^63`), so a value outside the span reads cell `span + 1`,
which no key fills. -/
def pullHit {t : QAtomicType} {C : Obj} (n : USize) (v : Enc) (Q : Tab (.atom t) C) (lo hi : UInt64) :
    Except String Enc := do
  let span := hi - lo + 1
  let bm ← kscatter .last Q.n (← colMap .first Q.n Q.key.enc Q.key.enc .i64 t (keyChain t) [(.add, 1 - lo)])
    (← colConst Q.n 1) (span.toNat + 2).toUSize 0
  kgather n (← colMap .first n v v .i64 t (keyChain t) [(.add, 0x8000000000000000 - lo), (.min, 0x8000000000000000 + span),
    (.add, 0x8000000000000001)]) (span.toNat + 2).toUSize bm

/-- Whether the bitmap of the key span `[lo, hi]` fits: no larger than the two inputs' `n + m` rows, and `hi - lo + 1` not
wrapped to 0. -/
abbrev pullFits (lo hi : UInt64) (n m : USize) : Prop := hi - lo + 1 ≠ 0 ∧ (hi - lo).toNat + 2 ≤ n.toNat + m.toNat

/-- **`pull(c, Q) = dom(c ≫ Q)` on atom values**, compared as their `keyChain t` words (one to one with the elements): `dom` of the rows of `c` whose value is a key of `Q` (`pullHit`)
where the bitmap of `Q`'s span is no larger than the two inputs' rows (`hi - lo + 2 ≤ c.n + Q.n`), so it costs no
more memory than one column, and the span `hi - lo + 1` does not wrap to 0 (`Q` spanning every long); else
`dom(c ≫ Q)` (`Tab.comp`, which sorts). -/
def pull {A C : Obj} {t : QAtomicType} (c : Tab A (.atom t)) (Q : Tab (.atom t) C) : Except String (Tab A A) := do
  let (lo, hi) ← colSpan t Q.n Q.key.enc
  if pullFits lo hi c.n Q.n then dom (← c.keep (← pullHit c.n c.val.enc Q lo hi))
  else dom (← c.comp Q)

/-- `pull(c, Q) = dom(c ≫ Q)` at any middle object `B`: `Tab.pull` where `B` is an atom (its words an integer range), else `dom(c ≫ Q)`
(`Tab.comp`, which sorts); chosen by the object, never by the shape of a term (§B10c). -/
def pullAt {A B C : Obj} (c : Tab A B) (Q : Tab B C) : Except String (Tab A A) := match B, c, Q with
  | .atom _, c, Q => c.pull Q
  | _, c, Q => do dom (← c.comp Q)

end Tab

end Rel
