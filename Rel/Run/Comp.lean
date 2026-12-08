module

public import Rel.Run.Cols
public import Rel.Run.SetOps
public import Rel.Run.Pack

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! Converse and composition as compositions of the five kernels (PLAN 6.14 W3), at the `Tab → Tab` boundary, on the
encoded columns as they are, in the style of `Rel/Run/Canon.lean`.

`R ≫ S` ranks the middle values of both sides in one order: the middle columns of `R.val` and `S.key` concatenated
(`ValsB.concat`, CONCAT of `doc/finished/rel-kernels.md`), `kasc` → `kseen` numbers the groups of equal middle values; `kasc`
being stable, a group's sorted rows are its `R` rows, then its `S` rows. Per group `kscatter (.add)` counts both runs,
each sorted `R` row `q` of group `G` expands to `cS[G]` output rows (`expand`), and its row at offset `u`
pairs `R` row `p[q]` with `S` row `p[f[G] + cR[G] + u] - n`. Both sides are `kgather`ed there
and the answer is `Tab.canon`ed. No column is decoded or re-encoded: every argument is a kernel's answer or a side's
own column; the output count is the one element `Arr.read` reads. -/

namespace Rel
open  Rel.Kernel Rel.Verify

namespace Tab
variable {A B C : Obj}

/-- **`R°`**: the two sides swapped, then `canon`, as the old converse (`Gen.conv`: `ofC (r.rel°, _)`). -/
def conv (R : Tab A B) : Except String (Tab B A) := Tab.canon ⟨R.n, R.val, R.key⟩

/-- The groups of `R ≫ S` (first `R`, then `S`): the groups of equal middle values (`kasc` → `kseen` over
`ValsB.concat` of `R.val` and `S.key`; `N` rows, permutation `p`, group `g` of each sorted row, first sorted row `f`
of each of the `K` groups), per group the run of `R` rows (`cR`, those whose input row `p[q]` is below `n`) and of
`S` rows (`cS`), and the output rows of each group (`w = cR * cS`). -/
def compGroups (R : Tab A B) (S : Tab B C) :
    Except String (USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) := do
  let n := R.n; let m := S.n
  -- `.lt`, `.max`, `.div`, `.mod` read counts, row numbers and offsets signed: every one is below `n * m + n + m`
  if 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat then throw s!"comp: {n} × {m} rows past 2^63"
  let N ← catRows n m
  let es ← ValsB.cols (← ValsB.concat N R.val S.key)
  let (vs, p) ← kasc N es
  let (k, g, f) ← kseen N ((es.map (·.1)).zip vs)
  let K := k.toUSize
  -- `p < n` as one `kscan` with the constant in its post chain (`gt` reads `n` on its left), no `colConst`
  -- (`colMap_const_eq`)
  let cR ← kscatter .add N g (← colMap .first N p p .i64 .i64 [] [(.gt, n.toUInt64)]) K 0
  let cS ← colMap .sub K (← kscatter .add N g (← colConst N 1) K 0) cR
  pure (N, p, g, f, K, cR, cS, ← colMap .mul K cR cS)

/-- The output rows of `compGroups`' answer for the sorted rows whose word in `mk` is 1 (`R` rows only): sorted row `q`
of group `G = g[q]` expands to `mk[q] · cS[G]` rows (`expand`), its row at offset `u` pairing `R` row `p[q]` with `S`
row `p[f[G] + cR[G] + u] - n`; both sides `kgather`ed there, then `canon`. -/
def compExpand (R : Tab A B) (S : Tab B C) (mk : Enc) :
    USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String (Tab A C)
  | (N, p, g, f, K, cR, cS, _) => do
    let (T, Q, u) ← expand N (← colMap .mul N mk (← kgather N g K cS))
    let s0 ← kgather N g K (← colMap .add K f cR)
    let iR ← kgather T Q N p
    let pq ← kgather T (← colMap .add T (← kgather T Q N s0) u) N p
    -- `pq - n` as `pq + (0 - n)` in one `kscan`'s post chain, no `colConst` (`colMap_const_eq`)
    let iS ← colMap .first T pq pq .i64 .i64 [] [(.add, 0 - R.n.toUInt64)]
    Tab.canon ⟨T, ← ValsB.gather T iR R.key, ← ValsB.gather T iS S.val⟩

/-- The `R` rows among `compGroups`' sorted rows: word `q` is `p[q] < n`, as `compGroups` reads it for `cR`. -/
def compMask (n : USize) : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String Enc
  | (N, p, _) => colMap .first N p p .i64 .i64 [] [(.gt, n.toUInt64)]

/-- **`R ≫ S` in one expansion**: `compGroups`, then `compExpand` of all `R` rows at once; its peak is the expansion
`Σ cR·cS`, before `canon` removes duplicates. -/
def compOne (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := do
  let x ← compGroups R S; compExpand R S (← compMask R.n x) x

/-- The most output rows `Tab.comp` expands at once before `canon`: past it `R` goes in blocks. At `n = 2^24` (50M
output rows, `Bench/CompProf`) 3 blocks of `2^24` take the peak from 3.77 to 2.95 GB and 6 blocks only to 2.84 GB, the
last `canon` over all rows being the floor; so `2^24` takes most of the saving at the least time. -/
def blockRows : Nat := 2 ^ 24

/-- The blocks of `R ≫ S` from `compGroups`' answer `x` when its expansion is past `bound` (`none`: one block), cut by
`R`'s key rank, so the blocks' answers come in key order and their concatenation reaches the last `canon` sorted:
`kasc` → `kseen` over `R.key` number the key groups, a key group's output rows are its rows' widths `cS[g]` summed, and
a key group starts a block when the window `(P - 1) / bound` of its last output row (`P` the prefix sum) differs from the
previous key group's, or when it or the previous one alone reaches `bound`. A key group is never split; `nb` is the
count of blocks, and an `R` row's block is its key group's. -/
def compCuts (bound : Nat) (R : Tab A B) (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) :
    Except String (Option (Nat × Arr .i64 R.n)) := do
  let (N, p, g, _, K, _, cS, w) := x
  if (← colTotal .add K w) ≤ bound then pure none else do
  let n := R.n
  let es ← ValsB.cols R.key
  let (vk, pk) ← kasc n es
  let (k, gk, _) ← kseen n ((es.map (·.1)).zip vk)
  let kk := k.toUSize
  -- each sorted row's width back at its input row (`kscatter .last` through `p`), then summed per key group
  let W ← colMap .mul N (← compMask n x) (← kgather N g K cS)
  let wk ← kscatter .add n gk (← kgather n pk N (← kscatter .last N p W N 0)) kk 0
  let (P, _) ← colPrefixN .add kk wk
  -- each constant operand a post step (`colMap_const_eq`): `max (x - 1) 0` as `[(.add, 0 - 1), (.max, 0)]`, then
  -- `/ max bound 1` as `(.rdiv, max bound 1)`
  let dec : List (Op × UInt64) := [(.add, 0 - 1), (.max, 0)]
  let win ← colMap .first kk P P .i64 .i64 [] (dec ++ [(.rdiv, (max bound 1).toUInt64)])
  let big ← colMap .first kk wk wk .i64 .i64 [] [(.le, (max bound 1).toUInt64)]
  let prev ← colMap .first kk .pos .pos .i64 .i64 [] dec
  let cut ← colMap .or kk (← colMap .ne kk win (← kgather kk prev kk win))
    (← colMap .or kk big (← kgather kk prev kk big))
  match hI : colPrefixN .add kk (← colMap .and kk cut (← colMap .first kk .pos .pos .i64 .i64 [] [(.lt, 0)])) with
  | .error s => throw s
  | .ok (I, nb) =>
    let gR ← kscatter .last n pk gk n 0
    pure (some (nb + 1, ← Arr.gather n gR (Arr.mk I (colPrefixN_closed hI).2.1 (colPrefixN_closed hI).2.2)))

/-- Adjacent pairs of `ts` concatenated (`Tab.concat`): one round of `concats`. -/
def concatPairs {k v : Obj} : List (Tab k v) → Except String (List (Tab k v))
  | a :: b :: ts => do pure ((← a.concat b) :: (← concatPairs ts))
  | ts => pure ts

/-- The tables `ts` concatenated in order by rounds of adjacent pairs, at most `fuel` rounds: each row is copied once
per round, where a left fold would copy the first table once per table. -/
def concats {k v : Obj} : Nat → List (Tab k v) → Except String (Tab k v)
  | _, [t] => pure t
  | 0, _ => throw "comp: concats out of rounds"
  | fuel + 1, ts => concatPairs ts >>= concats fuel

/-- `f 0, …, f (n - 1)` in order before `acc`: `(List.range n).mapM f` with no index list, which the run path may not
build (`listban`). -/
def mapUpTo {α : Type} (f : Nat → Except String α) : Nat → List α → Except String (List α)
  | 0, acc => pure acc
  | j + 1, acc => do mapUpTo f j ((← f j) :: acc)

/-- **`R ≫ S` over the blocks `bid`** (`nb` of them, one word per row of `R`): `bid` clamped into `[0, nb - 1]`
(`Arr.clampShift`), so every row of `R` is in one block whatever `bid` holds. Each sorted row reads its row's block
(`kscatter .last` of the clamped words over `.pos`, fill `nb` at the `S` rows, then `kgather` through `p`), block `j` is
`compExpand` of the sorted rows whose word is `j`, and the blocks' tables are concatenated and `canon`ed once. Only
`R` is cut, so each block is exact on its own with no claim on `bid`. -/
def compBlocks (R : Tab A B) (S : Tab B C) (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) (nb : Nat)
    (bid : Arr .i64 R.n) : Except String (Tab A C) := do
  if 2 ^ 63 ≤ nb then throw s!"comp: {nb} blocks past 2^63"
  let (N, p, _) := x
  let c ← bid.clampShift (nb - 1).toUInt64 0
  let bq ← kgather N p N (← kscatter .last R.n .pos c.enc N nb.toUInt64)
  let bs ← mapUpTo (fun j => do compExpand R S (← colMap .first N bq bq .i64 .i64 [] [(.eq, j.toUInt64)]) x) nb []
  (← concats nb bs).canon

/-- The output rows of `compGroups`' answer before `canon`: the last word of the prefix sum of `w`. -/
def compRows : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String Nat
  | (_, _, _, _, K, _, _, w) => colTotal .add K w

/-- `R ≫ S` from `compGroups`' answer `x`: `compExpand` of all `R` rows where the expansion is within `bound`, else
`compBlocks` over `compCuts`' blocks. -/
def compFrom (bound : Nat) (R : Tab A B) (S : Tab B C)
    (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) : Except String (Tab A C) := do
  match ← compCuts bound R x with
  | none => compExpand R S (← compMask R.n x) x
  | some (nb, bid) => compBlocks R S x nb bid

/-- **`R ≫ S` expanding at most about `bound` rows at once**: `compOne` where `R.n · S.n` is within `bound`, else
`compFrom`. Each block is deduplicated (`canon`) before the blocks are concatenated, so the peak is a block plus the
result, not the whole expansion. -/
def compWith (bound : Nat) (R : Tab A B) (S : Tab B C) : Except String (Tab A C) :=
  if R.n.toNat * S.n.toNat ≤ bound then compOne R S else compGroups R S >>= compFrom bound R S

/-- **`R ≫ S`** (first `R`, then `S`): `compWith blockRows`. -/
def comp (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := compWith blockRows R S

/-- `compExpand`'s atom value column is `foR`: its last step is `canon` (`canon_val_foR`). -/
theorem compExpand_val_foR {t : QAtomicType} {R : Tab A B} {S : Tab B (.atom t)} {mk : Enc} {x} {T : Tab A (.atom t)}
    (h : compExpand R S mk x = .ok T) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  simp only [compExpand, bind, Except.bind] at h
  repeat' (split at h <;> try (cases h; done))
  exact canon_val_foR h

/-- **`R ≫ S`'s atom value column is `foR`**, never a frame's `.pos`: every exit of `compWith` is a `canon`. So the
    ids of a composition with a frame serve as a `sym` column (`Table.intern`). -/
theorem comp_val_foR {t : QAtomicType} {R : Tab A B} {S : Tab B (.atom t)} {T : Tab A (.atom t)}
    (h : R.comp S = .ok T) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  unfold comp compWith at h
  split at h
  · simp only [compOne, bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
    exact compExpand_val_foR h
  simp only [bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨x, -, h⟩ := h
  simp only [compFrom, bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨o, -, h⟩ := h
  rcases o with _ | ⟨nb, bid⟩ <;> dsimp only at h
  · rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
    exact compExpand_val_foR h
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold compBlocks at h
  by_cases hnb : 2 ^ 63 ≤ nb
  · simp [hnb] at h; cases h
  simp only [hnb, if_false, bind] at h
  repeat (rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h)
  exact canon_val_foR h

end Tab

end Rel

