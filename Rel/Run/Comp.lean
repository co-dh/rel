module

public import Rel.Run.Cols
public import Rel.Run.SetOps
public import Rel.Run.Pack
public import Rel.Kernel.Join1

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

/-- **`R°`**: the two sides swapped, no `canon` (decision J). -/
def conv (R : Tab A B) : Except String (Tab B A) := pure ⟨R.n, R.val, R.key⟩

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

/-- The output rows of `compGroups`' answer for `L` sorted rows, given by their groups `G` and input rows `P`, whose
word in `mk` is 1 (`R` rows only): the `q`-th, of group `G[q]`, expands to `mk[q] · cS[G[q]]` rows (`expand`), its row at
offset `u` pairing `R` row `P[q]` with `S` row `p[f[G[q]] + cR[G[q]] + u] - n`; both sides `kgather`ed there, then
`canon`. All sorted rows are `(N, g, p)`; a block of `compBlocks` passes its own `L` rows read in key order, so its
passes are sized `L` and read `G`, `P` in order, not `N` words at random. -/
def compExpand (R : Tab A B) (S : Tab B C) (L : USize) (G P mk : Enc) :
    USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String (Tab A C)
  | (N, p, _, f, K, cR, cS, _) => do
    let (T, Q, u) ← expand L (← colMap .mul L mk (← kgather L G K cS))
    let s0 ← kgather L G K (← colMap .add K f cR)
    let iR ← kgather T Q L P
    let pq ← kgather T (← colMap .add T (← kgather T Q L s0) u) N p
    -- `pq - n` as `pq + (0 - n)` in one `kscan`'s post chain, no `colConst` (`colMap_const_eq`)
    let iS ← colMap .first T pq pq .i64 .i64 [] [(.add, 0 - R.n.toUInt64)]
    Tab.canon ⟨T, ← ValsB.gather T iR R.key, ← ValsB.gather T iS S.val⟩

/-- The `R` rows among `compGroups`' sorted rows: word `q` is `p[q] < n`, as `compGroups` reads it for `cR`. -/
def compMask (n : USize) : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String Enc
  | (N, p, _) => colMap .first N p p .i64 .i64 [] [(.gt, n.toUInt64)]

/-- **`R ≫ S` in one expansion**: `compGroups`, then `compExpand` of all `R` rows at once; its peak is the expansion
`Σ cR·cS`, before `canon` removes duplicates. -/
def compOne (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := do
  let x ← compGroups R S; compExpand R S x.1 x.2.2.1 x.2.1 (← compMask R.n x) x

/-- The most output rows `Tab.comp` expands at once before `canon`: past it `R` goes in blocks. At `n = 2^24` (50M
output rows, `Bench/CompProf`) 3 blocks of `2^24` take the peak from 3.77 to 2.95 GB and 6 blocks only to 2.84 GB, the
last `canon` over all rows being the floor; so `2^24` takes most of the saving at the least time. -/
def blockRows : Nat := 2 ^ 24

/-- The blocks of `R ≫ S` from `compGroups`' answer `x`, cut by `R`'s key rank (`kasc` of `R.key`'s columns `es`:
sorted columns `vk`, grade `pk`), so the blocks' answers come in key order and their concatenation reaches the last
`canon` sorted: `kseen` numbers the key groups, a key group's output rows are its rows' widths `cS[g]` summed, and
a key group starts a block when the window `(P - 1) / bound` of its last output row (`P` the prefix sum) differs from the
previous key group's, or when it or the previous one alone reaches `bound`. A key group is never split; `nb` is the
count of blocks, and an `R` row's block is its key group's. -/
def compCuts (bound : Nat) (R : Tab A B) (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc)
    (es : List (AscKey × Enc)) (vk : List Enc) (pk : Enc) : Except String (Nat × Arr .i64 R.n) := do
  let (N, p, g, _, K, _, cS, _) := x
  let n := R.n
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
    pure (nb + 1, ← Arr.gather n gR (Arr.mk I (colPrefixN_closed hI).2.1 (colPrefixN_closed hI).2.2))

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

/-- Word `j` of the `m` words `e` as a count: one row `kgather`ed, its `colPrefixN` count. -/
def wordAt (m : USize) (e : Enc) (j : Nat) : Except String Nat := do
  pure (← colPrefixN .add 1 (← kgather 1 (← shiftCol 1 j.toUInt64) m e)).2

/-- **`R ≫ S` over the blocks `bid`** (`nb` of them, one word per row of `R`), `R`'s rows in the order of the grade `pk`:
`bid` clamped into `[0, nb - 1]` (`Arr.clampShift`), block `j` holds `cb[j]` rows (`kscatter .add`), and is
`compExpand` of the `R` rows at grade positions `[P[j] - cb[j], P[j])` (`P` the running sum of `cb`): their slices of
`pk` and of `gk`, the group of each graded `R` row, so a block reads its rows in order. The ranges cover every grade position once whatever `bid` holds; the blocks'
tables are concatenated and `canon`ed once. -/
def compBlocks (R : Tab A B) (S : Tab B C) (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) (pk : Enc)
    (nb : Nat) (bid : Arr .i64 R.n) : Except String (Tab A C) := do
  if 2 ^ 63 ≤ nb then throw s!"comp: {nb} blocks past 2^63"
  let (N, p, g, _) := x
  let c ← bid.clampShift (nb - 1).toUInt64 0
  let cb ← kscatter .add R.n c.enc (← colConst R.n 1) nb.toUSize 0
  let (P, _) ← colPrefixN .add nb.toUSize cb
  let gk ← kgather R.n pk N (← kscatter .last N p g N 0)
  let bs ← mapUpTo (fun j => do
    let L ← wordAt nb.toUSize cb j
    let ix ← shiftCol L.toUSize ((← wordAt nb.toUSize P j) - L).toUInt64
    compExpand R S L.toUSize (← kgather L.toUSize ix R.n gk) (← kgather L.toUSize ix R.n pk) (← colConst L.toUSize 1) x)
    nb []
  (← concats nb bs).canon

/-- The output rows of `compGroups`' answer before `canon`: the last word of the prefix sum of `w`. -/
def compRows : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String Nat
  | (_, _, _, _, K, _, _, w) => colTotal .add K w

/-- `R ≫ S` from `compGroups`' answer `x`: `compExpand` of all `R` rows where the expansion is within `bound`, else
`compBlocks` over `compCuts`' blocks, both reading one `kasc` of `R.key`. -/
def compFrom (bound : Nat) (R : Tab A B) (S : Tab B C)
    (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) : Except String (Tab A C) := do
  if (← compRows x) ≤ bound then compExpand R S x.1 x.2.2.1 x.2.1 (← compMask R.n x) x else
  let es ← ValsB.cols R.key
  let (vk, pk) ← kasc R.n es
  let (nb, bid) ← compCuts bound R x es vk pk
  compBlocks R S x pk nb bid

/-- The signed least and greatest of the `m` words of `x` read at `t` through `chain` (`kscan .min`, `.max` folds),
`(0, 0)` when `m = 0`. -/
def colSpan (t : QAtomicType) (chain : List (Op × UInt64)) (m : USize) (x : Enc) : Except String (UInt64 × UInt64) := do
  let z ← colConst m 0
  let lo := (← kscan .min false t .i64 m (some z) [(m, x), (m, x)] chain [] true).2.getD 0
  let hi := (← kscan .max false t .i64 m (some z) [(m, x), (m, x)] chain [] true).2.getD 0
  pure (lo, hi)

/-- Whether the bitmap of the key span `[lo, hi]` fits: no larger than the two inputs' `n + m` rows, and `hi - lo + 1` not
wrapped to 0. -/
abbrev pullFits (lo hi : UInt64) (n m : USize) : Prop := hi - lo + 1 ≠ 0 ∧ (hi - lo).toNat + 2 ≤ n.toNat + m.toNat

/-- **`R ≫ S` by address** (COMP-GATHER, owner D 2026-12-17) where the middle object is an atom, `S`'s keys are
distinct and their span `[lo, hi]` of words fits `pullFits`: `S` row `j` writes `j + 1` at its key's cell `k - lo + 1`
(`kscatter`), each key reads its own `j + 1` back (no two `S` rows share a cell), and `R` row `i` reads `hit[i]` at its
value's cell (`kgather`, `pullHit`'s cells), meeting `S` row `hit[i] - 1` where `hit[i] ≠ 0`. Both sides are
`kgather`ed there and `canon`ed: O(`R.n + S.n`) words, no sort. Where `S`'s keys are its positions (`Enc.pos`) row `i`
meets row `R.val[i]` directly: O(`R.n`). `none` where the span or the keys do not qualify. -/
def compHit {t : QAtomicType} {C : Obj} (R : Tab A (.atom t)) (S : Tab (.atom t) C) :
    Except String (Option (Tab A C)) := do
  -- `S` keyed by its positions (`Enc.pos`): row `j` holds key `j`, so `R` row `i` meets row `R.val[i]` where that is
  -- below `S.n`, read off `R`'s rows alone; the bitmap below would scatter every one of the `S.n` keys
  if S.key.enc.isPos ∧ S.n.toNat < 2 ^ 63 then
    let bits ← colMap .first R.n R.val.enc R.val.enc .i64 t [] [(.add, 0x8000000000000000),
      (.gt, 0x8000000000000000 + S.n.toUInt64)]
    let (M, sel) ← whereCol R.n bits
    let iS ← kgather M sel R.n R.val.enc
    some <$> Tab.canon ⟨M, ← ValsB.gather M sel R.key, ← ValsB.gather M iS S.val⟩
  else
    let (lo, hi) ← colSpan t [] S.n S.key.enc
    let span := hi - lo + 1
    let cells := (span.toNat + 2).toUSize
    -- `S.n ≤ span`: more rows than cells cannot have distinct keys, so skip the scatter and its check
    if pullFits lo hi R.n S.n ∧ S.n.toNat ≤ span.toNat then
      let ix ← colMap .first S.n S.key.enc S.key.enc .i64 t [] [(.add, 1 - lo)]
      let js ← shiftCol S.n 1
      let bm ← kscatter .last S.n ix js cells 0
      let (dlo, dhi) ← colSpan .i64 [] S.n (← colMap .sub S.n (← kgather S.n ix cells bm) js)
      -- every key reads its own `j + 1` back, so no two `S` rows share a cell
      if dlo = 0 ∧ dhi = 0 then
        let cv ← colMap .first R.n R.val.enc R.val.enc .i64 t [] [(.add, 0x8000000000000000 - lo),
          (.min, 0x8000000000000000 + span), (.add, 0x8000000000000001)]
        let hit ← kgather R.n cv cells bm
        let (M, sel) ← whereCol R.n (← colMap .first R.n hit hit .i64 .i64 [] [(.ne, 0)])
        let g ← kgather M sel R.n hit
        let iS ← colMap .first M g g .i64 .i64 [] [(.add, 0 - 1)]
        some <$> Tab.canon ⟨M, ← ValsB.gather M sel R.key, ← ValsB.gather M iS S.val⟩
      else pure none
    else pure none

/-- **`R ≫ S` where no two `S` rows share a middle value** (owner approval 2026-12-12, KJOIN1): `kjoin1` over the
middle columns of `R.val` and `S.key` concatenated pairs each `R` row with the one `S` row it meets, so both sides are
`kgather`ed there and `canon`ed, with no `kasc`, `kseen` or expansion; `none` where two `S` rows share a middle
value, on which `compWith` takes the general path. At an atom middle object `compHit` runs first, by address. -/
def comp1 (R : Tab A B) (S : Tab B C) : Except String (Option (Tab A C)) := do
  if let some T ← (match B, R, S with | .atom _, R, S => compHit R S | _, _, _ => pure none) then return some T
  let N ← catRows R.n S.n
  match ← kjoin1 N R.n (← ValsB.cols (← ValsB.concat N R.val S.key)) with
  | none => pure none
  | some (k, iR, iS) =>
    let T := k.toUSize
    pure (some (← Tab.canon ⟨T, ← ValsB.gather T iR R.key, ← ValsB.gather T iS S.val⟩))

/-- **`R ≫ S` expanding at most about `bound` rows at once**: `comp1` where no two `S` rows share a middle value, else
`compOne` where `R.n · S.n` is within `bound`, else `compFrom`. Each block is deduplicated (`canon`) before the blocks
are concatenated, so the peak is a block plus the result, not the whole expansion. -/
def compWith (bound : Nat) (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := do
  match ← comp1 R S with
  | some T => pure T
  | none => if R.n.toNat * S.n.toNat ≤ bound then compOne R S else compGroups R S >>= compFrom bound R S

/-- **`R ≫ S`** (first `R`, then `S`): `compWith blockRows`. -/
def comp (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := compWith blockRows R S

/-- `compExpand`'s atom value column is `foR`: its last step is `canon` (`canon_val_foR`). -/
theorem compExpand_val_foR {t : QAtomicType} {R : Tab A B} {S : Tab B (.atom t)} {L : USize} {G P mk : Enc} {x}
    {T : Tab A (.atom t)} (h : compExpand R S L G P mk x = .ok T) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  simp only [compExpand, bind, Except.bind] at h
  repeat' (split at h <;> try (cases h; done))
  exact canon_val_foR h

/-- `compHit`'s atom value column is `foR`: its last step is `canon`. -/
theorem compHit_val_foR {s t : QAtomicType} {R : Tab A (.atom s)} {S : Tab (.atom s) (.atom t)} {T : Tab A (.atom t)}
    (h : compHit R S = .ok (some T)) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  simp only [compHit, bind, Except.bind, Functor.map, Except.map] at h
  repeat' (split at h <;> try (cases h; done))
  all_goals (cases h; exact canon_val_foR (by assumption))

/-- `comp1`'s atom value column is `foR`: its last step is `canon`. -/
theorem comp1_val_foR {t : QAtomicType} {R : Tab A B} {S : Tab B (.atom t)} {T : Tab A (.atom t)}
    (h : comp1 R S = .ok (some T)) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  simp only [comp1, bind, Except.bind] at h
  repeat' (split at h <;> try (cases h; done))
  all_goals first
    | (cases h; exact canon_val_foR (by assumption))
    | (cases h; rename_i hm; split at hm
       · exact compHit_val_foR hm
       · cases hm)

/-- **`R ≫ S`'s atom value column is `foR`**, never a frame's `.pos`: every exit of `compWith` is a `canon`. So the
    ids of a composition with a frame serve as a `sym` column (`Table.intern`). -/
theorem comp_val_foR {t : QAtomicType} {R : Tab A B} {S : Tab B (.atom t)} {T : Tab A (.atom t)}
    (h : R.comp S = .ok T) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  unfold comp compWith at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i ho
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact comp1_val_foR ho
  split at h
  · simp only [compOne, bind, Except.bind] at h
    repeat' (split at h <;> try (cases h; done))
    exact compExpand_val_foR h
  simp only [compFrom, compBlocks, bind, Except.bind] at h
  repeat' (split at h <;> try (cases h; done))
  all_goals first | exact compExpand_val_foR h | exact canon_val_foR h

end Tab

end Rel
