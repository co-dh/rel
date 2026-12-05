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
their product is the group's output width, `expand` places the groups, and output row `t` of group `G` at offset `u` within it
pairs `R` row `p[f[G] + u / cS[G]]` with `S` row `p[f[G] + cR[G] + u % cS[G]] - n`. Both sides are `kgather`ed there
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

/-- The output rows of `compGroups`' groups: each output row's group `G` and offset `u` in it (`expand` of `w`), its
`R` and `S` input rows, both sides `kgather`ed there, then `canon`. -/
def compExpand (R : Tab A B) (S : Tab B C) :
    USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String (Tab A C)
  | (N, p, _, f, K, cR, cS, w) => do
    let n := R.n
    let (T, G, u) ← expand K w
    let ft ← kgather T G K f
    let ct ← kgather T G K cS
    let iR ← kgather T (← colMap .add T ft (← colMap .div T u ct)) N p
    let qS ← colMap .add T (← colMap .add T ft (← kgather T G K cR)) (← colMap .mod T u ct)
    let pq ← kgather T qS N p
    -- `pq - n` as `pq + (0 - n)` in one `kscan`'s post chain, no `colConst` (`colMap_const_eq`)
    let iS ← colMap .first T pq pq .i64 .i64 [] [(.add, 0 - n.toUInt64)]
    Tab.canon ⟨T, ← ValsB.gather T iR R.key, ← ValsB.gather T iS S.val⟩

/-- **`R ≫ S` in one expansion**: `compGroups`, then `compExpand` of all its groups at once; its peak is the
expansion `Σ cR·cS`, before `canon` removes duplicates. -/
def compOne (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := compGroups R S >>= compExpand R S

/-- The most output rows `Tab.comp` expands at once before `canon`: past it the groups go in blocks. -/
def blockRows : Nat := 2 ^ 24

/-- The blocks of `compGroups`' answer `x` when its expansion `T` is past `bound` (`none`: one block). A group starts
a block when the window `(P - 1) / bound` of its last output row (`P` the prefix sum of `w`) differs from the previous
group's, or when it or the previous group alone reaches `bound`: groups are never split, and a block is one group or
below `2 · bound` rows. The block of each group is the prefix sum of those starts; an `R` row's block is its
group's (`kscatter .last` of `g` through `p`, then `kgather`). `nb` is the count of blocks. -/
def compCuts (bound : Nat) (n : USize) :
    USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String (Option (Nat × Arr .i64 n))
  | (N, p, g, _, K, _, _, w) =>
    match hP : colPrefix .add K w with
    | .error s => throw s
    | .ok P => do if (← lastCount K P (colPrefix_closed hP).2.1 (colPrefix_closed hP).2.2) ≤ bound then pure none else do
      -- each constant operand a post step (`colMap_const_eq`): `max (x - 1) 0` as `[(.add, 0 - 1), (.max, 0)]`, then
      -- `/ max bound 1` as `(.rdiv, max bound 1)`
      let dec : List (Op × UInt64) := [(.add, 0 - 1), (.max, 0)]
      let win ← colMap .first K P P .i64 .i64 [] (dec ++ [(.rdiv, (max bound 1).toUInt64)])
      let big ← colMap .first K w w .i64 .i64 [] [(.le, (max bound 1).toUInt64)]
      let prev ← colMap .first K .pos .pos .i64 .i64 [] dec
      let pw ← kgather K prev K win
      let pb ← kgather K prev K big
      let cut ← colMap .or K (← colMap .ne K win pw) (← colMap .or K big pb)
      match hI : colPrefix .add K (← colMap .and K cut (← colMap .first K .pos .pos .i64 .i64 [] [(.lt, 0)])) with
      | .error s => throw s
      | .ok I =>
        let rowG ← kgather n .pos N (← kscatter .last N p g N 0)
        pure (some ((← lastCount K I (colPrefix_closed hI).2.1 (colPrefix_closed hI).2.2) + 1,
          ← Arr.gather n rowG (Arr.mk I (colPrefix_closed hI).2.1 (colPrefix_closed hI).2.2)))

/-- Block `j` of `R ≫ S`: the rows of `R` whose block word in `c` is `j` (`keep`), composed with `S` by `compOne`. -/
def compBlock (R : Tab A B) (S : Tab B C) (c : Enc) (j : Nat) : Except String (Tab A C) := do
  compOne (← R.keep (← colMap .first R.n c c .i64 .i64 [] [(.eq, j.toUInt64)])) S

/-- **`R ≫ S` over the blocks `bid`** (`nb` of them, one word per row of `R`): `bid` clamped into `[0, nb - 1]`
(`Arr.clampShift`), so every row of `R` is in one block whatever `bid` holds; the blocks' tables met by `∪`. Only
`R` is cut: `S` whole in every block makes each block exact on its own, with no claim that `bid` is a function of the
middle value. The accumulator is `pack`ed before each `∪` (as `fixOn`'s rounds are), so its payload stays the live
rows' and not every block's; the last `∪` is not packed, so the answer is still a `canon`. -/
def compBlocks (R : Tab A B) (S : Tab B C) (nb : Nat) (bid : Arr .i64 R.n) : Except String (Tab A C) := do
  if 2 ^ 63 ≤ nb then throw s!"comp: {nb} blocks past 2^63"
  let c ← bid.clampShift (nb - 1).toUInt64 0
  (Array.range (nb - 1)).foldlM (fun acc j => do (← acc.pack).union (← compBlock R S c.enc (j + 1))) (← compBlock R S c.enc 0)

/-- The output rows of `compGroups`' answer before `canon`: the last word of the prefix sum of `w` (`compCuts`' `P`). -/
def compRows : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc → Except String Nat
  | (_, _, _, _, K, _, _, w) => match hP : colPrefix .add K w with
    | .error s => throw s
    | .ok P => lastCount K P (colPrefix_closed hP).2.1 (colPrefix_closed hP).2.2

/-- `R ≫ S` from `compGroups`' answer `x`: `compExpand` where the expansion is within `bound`, else `compBlocks` over
`compCuts`' blocks. -/
def compFrom (bound : Nat) (R : Tab A B) (S : Tab B C)
    (x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc) : Except String (Tab A C) := do
  match ← compCuts bound R.n x with
  | none => compExpand R S x
  | some (nb, bid) => compBlocks R S nb bid

/-- **`R ≫ S` expanding at most about `bound` rows at once**: `compOne` where `R.n · S.n` is within `bound`, else
`compFrom`. Each block is deduplicated (`canon`) before the `∪`, so the peak is a block plus the result, not the
whole expansion. -/
def compWith (bound : Nat) (R : Tab A B) (S : Tab B C) : Except String (Tab A C) :=
  if R.n.toNat * S.n.toNat ≤ bound then compOne R S else compGroups R S >>= compFrom bound R S

/-- **`R ≫ S`** (first `R`, then `S`): `compWith blockRows`. -/
def comp (R : Tab A B) (S : Tab B C) : Except String (Tab A C) := compWith blockRows R S

/-- `compExpand`'s atom value column is `foR`: its last step is `canon` (`canon_val_foR`). -/
theorem compExpand_val_foR {t : QAtomicType} {R : Tab A B} {S : Tab B (.atom t)} {x} {T : Tab A (.atom t)}
    (h : compExpand R S x = .ok T) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  simp only [compExpand, bind, Except.bind] at h
  repeat' (split at h <;> try (cases h; done))
  exact canon_val_foR h

/-- A `pack`-then-`∪` fold (`compBlocks`) keeps an atom value column `foR`: each `∪` is a `canon`. -/
theorem foldlM_union_val_foR {t : QAtomicType} {f : Nat → Except String (Tab A (.atom t))} :
    ∀ (L : List Nat) (acc T : Tab A (.atom t)), L.foldlM (fun acc j => do (← acc.pack).union (← f j)) acc = .ok T →
      (∃ md pk, Arr.enc acc.val = .foR md pk) → ∃ md pk, Arr.enc T.val = .foR md pk
  | [], acc, T, h, ha => by simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ha
  | j :: L, acc, T, h, _ => by
    rw [List.foldlM_cons] at h; simp only [bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨acc', h1, h2⟩ := h
    simp only [union, bind, Except.bind_eq_ok'] at h1; obtain ⟨_, -, _, -, _, -, hu⟩ := h1
    exact foldlM_union_val_foR L acc' T h2 (canon_val_foR hu)

/-- **`R ≫ S`'s atom value column is `foR`**, never a frame's `.pos`: every exit of `compWith` is a `canon`. So the
    ids of a composition with a frame serve as a `sym` column (`Table.intern`). -/
theorem comp_val_foR {t : QAtomicType} {R : Tab A B} {S : Tab B (.atom t)} {T : Tab A (.atom t)}
    (h : R.comp S = .ok T) : ∃ md pk, Arr.enc T.val = .foR md pk := by
  unfold comp compWith at h
  split at h
  · simp only [compOne, bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
    exact compExpand_val_foR h
  simp only [bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨x, -, h⟩ := h
  simp only [compFrom, bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨o, -, h⟩ := h
  rcases o with _ | ⟨nb, bid⟩ <;> dsimp only at h
  · exact compExpand_val_foR h
  unfold compBlocks at h
  split at h; · cases h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨T0, h0, h⟩ := h
  rw [← Array.foldlM_toList] at h
  refine foldlM_union_val_foR _ _ _ h ?_
  simp only [compBlock, compOne, bind] at h0; rw [Except.bind_eq_ok'] at h0; obtain ⟨_, -, h0⟩ := h0
  rw [Except.bind_eq_ok'] at h0; obtain ⟨_, -, h0⟩ := h0
  rw [Except.bind_eq_ok'] at h0; obtain ⟨_, -, h0⟩ := h0
  exact compExpand_val_foR h0

end Tab

end Rel
