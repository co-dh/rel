module

public import Rel.Run.Core
public import Rel.Kernel.Seen
public import Rel.KernelSpec.Closure
public import Rel.KernelSpec.NoMin
-- v4.33: a `#guard` evaluates at compile time, so what it runs is imported `meta`
public meta import Rel.Run.Core
public meta import Rel.Kernel.Coc

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The column helpers below `Canon`: a constant column, a pointwise map, a side gathered at positions, WHERE, and a bit
matrix read back as rows (`Tab.ofBits`). Apart from `Canon` because `Rel.bits` (`Lazy.lean`) reads with `Tab.ofBits`,
and `Canon`'s `Tab.dom`/`Tab.ran` would then reach every module that opens both `Tab` and `Alg`, making `dom` ambiguous. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- The source column of a successful `kgather` is one every kernel reads (`foRWords` accepted it). -/
theorem kgather_valid {a : QAtomicType} {m n : USize} {ix e o : Enc} (h : kgather m ix n e a = .ok o) : Kernel.Enc.Valid n e := by
  unfold kgather at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  rename_i ws hws
  exact (foRWords_valid _ _ _).2 _ hws

/-- **A gathered column is a column of its type**, nulls included: the source is a valid column under `Enc.WF`, so a
`foR` one at a type with a width, whose words at `u1` but a null's are below `2`; a gathered row that is no null reads a
source row that is no null (its flag moves with it, `raw_kgather`), so its word is one of them. -/
theorem kgather_keeps_wf {a t : QAtomicType} {n m : USize} {ix e o : Enc} (hw : Enc.WF t n e)
    (h : kgather m ix n e a = .ok o) : Enc.WF t m o := by
  have hv := kgather_valid h
  obtain ⟨his, -, hlt, rfl⟩ := raw_kgather m ix n e o h
  cases e with
  | foR md pk =>
    have hw' : t.width.isSome = true ∧ (t = .u1 → ∀ i < n.toNat, ∀ v,
        Column.foROpt md pk (Column.blockStarts md) i = some v → v.toNat < 2) ∧
        n.toNat ≤ Column.blk md * Column.nblk md := by
      cases t <;> simp only [Enc.WF] at hw <;>
        first | exact ⟨hw.1, hw.2.1, hw.2.2.1⟩ | exact ⟨hw.1, fun _ => hw.2.1 trivial, hw.2.2.1⟩ | exact ⟨hw.1, fun h => absurd h (by decide), hw.2.1⟩
    refine (wordsFoR_nul (a := a) _ _ (by rw [Array.size_map, his])).2.2.2 hw'.1 fun hu k hk hk0 => ?_
    rw [Array.size_map] at hk
    have hi := hlt k (by omega)
    rw [Array.getElem?_eq_getElem hk, Option.getD_some] at hi
    -- the gathered row is no null (`hk0`), so neither is the source row it reads
    have hnn : Column.foRNul md pk (Column.blockStarts md) (Enc.raw .i64 m ix)[k].toNat = false := by
      by_cases hN : hasNul (.foR md pk) = true
      · rw [if_pos hN, nulMap] at hk0
        rw [Verify.bitAt_packOf _ _ _ (by rw [Array.size_map]; exact hk)] at hk0
        simp only [Array.getElem?_map, Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, foRNuls,
          Array.getElem?_range, hi, if_true] at hk0
        revert hk0; cases Column.foRNul md pk (Column.blockStarts md) (Enc.raw .i64 m ix)[k].toNat <;> decide
      · exact foRNul_of_plain (Bool.eq_false_iff.2 hN) (Nat.lt_of_lt_of_le hi hw'.2.2)
    simp only [Array.getElem_map, raw_foR .i64 8 rfl (by decide : QAtomicType.i64 ≠ .u1), Array.getElem?_map,
      Array.getElem?_range, hi, if_true, Option.map_some, Option.getD_some, Nat.reduceMul, ofNat_toNat_mod64]
    exact UInt64.lt_iff_toNat_lt.2 (hw'.2.1 hu _ hi _ (by simp [Column.foROpt, hnn]))
  | pos =>
    -- `pos` is a column only at `i64` (`Enc.WF`), where the gathered words need no bound
    cases t <;> simp only [Enc.WF] at hw
    simp only [hasNul, Bool.false_eq_true, if_false]
    exact (wordsFoR_closed (a := a) _ (by rw [Array.size_map, his])).2.2 rfl (fun h => absurd h (by decide))

/-- `n` cells holding the word `w`: `kscatter` of no rows. -/
def colConst (n : USize) (w : UInt64) : Except String Enc := kscatter .last 0 .pos .pos n w

/-- **`colConst n w` is a plain column** (`kscatter_closed`, `kscatter_plain`): `Enc.WF` at `i64`, no null. -/
theorem colConst_plain {n : USize} {w : UInt64} {e : Enc} (h : colConst n w = .ok e) :
    Enc.WF .i64 n e ∧ hasNul e = false :=
  ⟨(kscatter_closed h).2.2 (by decide) (by decide), kscatter_plain h rfl⟩

/-- `colConst n 0` read as booleans is `n` zeros: marks that start no segment (`kscan`'s `seg`). -/
theorem colConst_zero {n : USize} {z : Enc} (h : colConst n 0 = .ok z) :
    ∀ i < n.toNat, (Enc.raw .u1 n z)[i]?.getD 0 = 0 := by
  intro i hi
  have hz : colConst n 0 = .ok (wordsFoR (Array.replicate n.toNat 0)) := by
    simp [colConst, kscatter, Op.readsDivisor, foRWords, foROk, noNul, hasNul, scatterWords, Enc.raw,
      QAtomicType.width, bind, Except.bind, pure, Except.pure]
    simp [wordsFoR, Coc.encode]
  obtain rfl := Except.ok.inj (hz.symm.trans h)
  have h64 := (wordsFoR_closed (n := n) (Array.replicate n.toNat 0) (by simp)).2.1
  obtain ⟨md, pk, hE⟩ : ∃ md pk, wordsFoR (Array.replicate n.toNat 0) = .foR md pk := ⟨_, _, rfl⟩
  have hu : Enc.raw .u1 n (.foR md pk) = (Enc.raw .i64 n (.foR md pk)).map fun w => UInt64.ofNat (w.toNat % 2) := by
    simp only [Enc.raw, QAtomicType.width, Array.map_map]
    refine Array.ext (by simp) fun j _ _ => ?_
    simp
  rw [hE] at h64 ⊢
  rw [hu, h64]
  simp [hi]

/-- `op` row by row over the `n` words of `a` and `b` read at `s`, each through `chain pre`, the answer through
`chain post`: `out[i] = post(op(pre(a[i]), pre(b[i])))` written at `t`, in one `kscan` pass with every row starting a
segment (`seg = none`: no column is written for it). `.first` over the two columns is a stream (`kscanStream`), not a map. -/
def colMap (op : Op) (n : USize) (a b : Enc) (t : QAtomicType := .i64) (s : QAtomicType := .i64)
    (pre post : List (Op × UInt64) := []) : Except String Enc := do
  let r ← kscan op false s t n none [(n, a), (n, b)] pre post
  pure r.1

/-- `colMap`'s answer is a column every kernel reads, `Enc.WF` at `t`, holding no null (`kscan_closed`). -/
theorem colMap_closed {op : Op} {n : USize} {a b o : Enc} {t s : QAtomicType} {pre post : List (Op × UInt64)}
    (hs : kscanStream op [(n, a), (n, b)] pre post = false) (h : colMap op n a b t s pre post = .ok o)
    (hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false := by nulfree) :
    Kernel.Enc.Valid n o ∧ Enc.WF t n o ∧ hasNul o = false := by
  unfold colMap at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  exact kscan_closed (fun h => absurd h (by rw [hs]; decide)) hF hr

/-- `colMap`'s answer is in the writers' layout whatever its sources hold (`kscan_wf`). -/
theorem colMap_valid {op : Op} {n : USize} {a b o : Enc} {t s : QAtomicType} {pre post : List (Op × UInt64)}
    (h : colMap op n a b t s pre post = .ok o) : Kernel.Enc.Valid n o := by
  unfold colMap at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  exact (kscan_wf hr).1

/-- `colMap` of one column with itself under an op that orders null (`Op.nulFold`), a null row of it included, answers a
column every kernel reads, `Enc.WF` at `t` (`kscan_nul_row` where `a` holds a null, `colMap_closed` where not). -/
theorem colMap_closed_nul {op b : Op} {fill : UInt64} (hnf : op.nulFold = some (b, fill)) {n : USize} {a o : Enc}
    {t s : QAtomicType} {post : List (Op × UInt64)} (ht : t.width.isSome) (hsw : s.width.isSome)
    (hW : Enc.WF s n a) (hs : kscanStream op [(n, a), (n, a)] [] post = false)
    (h : colMap op n a a t s [] post = .ok o) : Kernel.Enc.Valid n o ∧ Enc.WF t n o := by
  have hWs : ∀ p ∈ [(n, a), (n, a)], Enc.WF s p.1 p.2 := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact hW
  by_cases hN : hasNul a = true
  · unfold colMap at h; simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨out, nl, -, -, -, hV, hF, -⟩ := kscan_nul_row hnf hw hsw hs hWs ⟨(n, a), by simp, hN⟩ hr
    exact ⟨hV, hF⟩
  · exact (colMap_closed hs h (Or.inr fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simpa using hN)).imp_right And.left

/-- The rows `ix` (`m` positions) of the column `x`: `kgather` at `ix`, an `Arr` again by `kgather_keeps_wf`. -/
def Arr.gather {t : QAtomicType} {n : USize} (m : USize) (ix : Enc) (x : Arr t n) : Except String (Arr t m) :=
  match h : kgather m ix n x.enc with
  | .ok o => .ok (Arr.mk o (kgather_keeps_wf x.wf h)
      (by rw [Verify.kgather_plain h x.plain]; exact Verify.hasNul_wordsFoR _))
  | .error s => .error s

/-- A gather of a nullable column holds no non-null forbidden word: an unflagged row reads an unflagged source row. -/
theorem Opt.kgather_noMin {t : QAtomicType} {n m : USize} {ix o : Enc} (x : Opt t n) (h : kgather m ix n x.enc t = .ok o) :
    Enc.NoMin t m o := by
  obtain ⟨his, hes, hlt, rfl⟩ := raw_kgather m ix n x.enc o h
  intro k hk h0 hr
  have hki : k < (Enc.raw .i64 m ix).size := by omega
  have hj := hlt k hk
  rw [Array.getElem?_eq_getElem hki, Option.getD_some] at hj
  generalize hws : (Enc.raw .i64 m ix).map (fun i => (Enc.raw .i64 n x.enc)[i.toNat]?.getD 0) = ws at h0 hr
  generalize hnul : (if hasNul x.enc then nulMap ((Enc.raw .i64 m ix).map fun i => (foRNuls n x.enc)[i.toNat]?.getD 0)
    else .empty) = nul at h0 hr
  have hsz : ws.size = m.toNat := by rw [← hws, Array.size_map, his]
  have hk' : k < ws.size := by omega
  cases hb : Column.bitAt nul k
  · have h0' : (foRNuls n x.enc)[(Enc.raw .i64 m ix)[k].toNat]? = some 0 := by
      by_cases hN : hasNul x.enc = true
      · rw [if_pos hN] at hnul
        rw [← hnul, nulMap, Verify.bitAt_packOf _ _ _ (by rw [Array.size_map]; exact hki)] at hb
        simp only [Array.getElem?_map, Array.getElem?_eq_getElem hki, Option.map_some, Option.getD_some] at hb
        have hs : (Enc.raw .i64 m ix)[k].toNat < (foRNuls n x.enc).size := by
          cases x.enc <;> simp [foRNuls, hj]
        rw [Array.getElem?_eq_getElem hs] at hb ⊢
        simpa using hb
      · exact foRNuls_plain x.wf (Bool.eq_false_iff.2 hN) hj
    have hs : (Enc.raw .i64 m ix)[k].toNat < (Enc.raw .i64 n x.enc).size := by omega
    have hwk : ws[k] = (Enc.raw .i64 n x.enc)[(Enc.raw .i64 m ix)[k].toNat] := by
      simp [← hws, Array.getElem?_eq_getElem hs]
    have hne : ws[k] ≠ t.forbidden.toUInt64 := fun hc => x.noMin _ hj h0' (by
      rw [Array.getElem?_eq_getElem hs, ← hwk, hc])
    rw [raw_wordsFoR_of_bit t ws nul hsz k hk' hb (.inl hne)] at hr
    exact hne (Option.some.inj hr)
  · rw [foRNuls_wordsFoR t ws nul hsz.symm k hk' (fun hf => absurd (hb.symm.trans hf) (by decide)), hb] at h0
    exact absurd (Option.some.inj h0) (by decide)

/-- The rows `ix` (`m` positions) of the nullable column `x`: `kgather`, which moves each row's null flag with its word
(`raw_kgather`), so a null row gathers to a null row; an `Opt` again (`kgather_keeps_wf`, `Opt.kgather_noMin`). -/
def Opt.gather {t : QAtomicType} {n : USize} (m : USize) (ix : Enc) (x : Opt t n) : Except String (Opt t m) :=
  match h : kgather m ix n x.enc t with
  | .ok o => .ok (Opt.mk o (kgather_keeps_wf x.wf h) (x.kgather_noMin h))
  | .error s => .error s

/-- The rows `ix` (`m` positions) of an atom column at ownership `o`: `Arr.gather`, or `Opt.gather` where a row may be null. -/
def ColB.gather : {o : Bool} → {t : QAtomicType} → {n : USize} → (m : USize) → Enc → ColB o t n →
    Except String (ColB o t m)
  | false, _, _, m, ix, x => Arr.gather m ix x
  | true, _, _, m, ix, x => Opt.gather m ix x

/-- The rows `ix` of `x`, at either ownership `o`: a summand's null rows gather to null rows (`Opt.gather`). -/
def ValsB.gather (m : USize) (ix : Enc) : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n →
    Except String (ValsB o A m)
  | _, .atom _, _, x => ColB.gather m ix x
  | _, .prod _ _, _, x => do pure (← ValsB.gather m ix x.1, ← ValsB.gather m ix x.2)
  | _, .arr _, _, ⟨c, lo, hi, f⟩ => do pure ⟨c, ← ColB.gather m ix lo, ← ColB.gather m ix hi, f⟩
  | _, .set _, _, ⟨c, lo, hi, f⟩ => do pure ⟨c, ← ColB.gather m ix lo, ← ColB.gather m ix hi, f⟩
  | _, .nonEmpty _, _, ⟨c, lo, hi, f⟩ | _, .vec _ _, _, ⟨c, lo, hi, f⟩ | _, .bag _, _, ⟨c, lo, hi, f⟩ => do pure ⟨c, ← ColB.gather m ix lo, ← ColB.gather m ix hi, f⟩
  | _, .sum _ _, _, s => match ValsB.view s with
    | .opt h x => do pure (ValsB.ofOpt h (← Opt.gather m ix x))
    | .gen h tag x y =>
      do pure (ValsB.ofGen h (← Arr.gather m ix tag) (← ValsB.gather m ix x) (← ValsB.gather m ix y))
  -- no column, but `ix` is checked as every side's is: gathering the positions `0 … n-1` refuses an index past `n`
  | _, .one, n, _ => do let _ ← Arr.gather m ix (Arr.mk (t := .i64) (n := n) .pos trivial rfl); pure ()
  | _, .fix _, _, ⟨c, lo, hi, d, f⟩ => do pure ⟨c, ← ColB.gather m ix lo, ← ColB.gather m ix hi, d, f⟩

/-- The positions of the `1` words among the `m` words `b` (each `0` or `1`), ascending, and their count `K`. WHERE
as `scan → scatter`, O(m) and no sort: the prefix sum `s` of `b` (`kscan .add`, one segment) returns the count `K` as
its fold result; `m = 0` folds no row and returns `none`, and an empty `where` counts `0` positions by definition, so
`none` is `K = 0`. The destination `d = s − b` (`colMap .sub`) is the number of kept rows before each row: a kept row's
own cell `0 … K − 1`, and a dropped row's the next kept row's cell, which that later row overwrites (`kscatter .last`,
the last row winning), or the spare cell `K` past every kept row. `kscatter` of `pos` at `d` into `K + 1` cells, then
`kgather` of the first `K` (at `pos`): 6 kernel calls (`colConst`, `kscan`, `colMap` = `colConst` + `kscan`,
`kscatter`, `kgather`), where `kasc ≫ kseen` took 13. `m` is below `B`, so `K + 1 ≤ m + 1` cells fit a `USize`. -/
def whereCol (m : USize) (b : Enc) : Except String (USize × Enc) :=
  let B := min (USize.size - 1) (2 ^ 63)
  if m.toNat < B then do
    let z ← colConst m 0
    let sk ← kscan .add false .i64 .i64 m z [(m, z), (m, b)]
    let K := (sk.2.getD 0).toNat.toUSize
    let d ← colMap .sub m sk.1 b
    let e ← kscatter .last m d .pos (K.toNat + 1).toUSize 0
    (K, ·) <$> kgather K .pos (K.toNat + 1).toUSize e
  else .error s!"where: {m} rows, not below {B}: m + 1 cells fit a USize and the counts 0 … m are i64 words below it"

/-- A `whereCol` answer is a plain `i64` column: a gather (`kgather_closed`) of a scatter of `pos`, which holds no null. -/
theorem whereCol_closed {m K : USize} {b o : Enc} (h : whereCol m b = .ok (K, o)) :
    Enc.WF .i64 K o ∧ hasNul o = false := by
  unfold whereCol at h
  by_cases hB : m.toNat < min (USize.size - 1) (2 ^ 63)
  · simp only [hB, if_true, bind, Except.bind, Functor.map, Except.map] at h
    repeat (split at h; · cases h)
    rename_i _ e he _ o' ho'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨(kgather_closed ho').2.2 (by decide) (by decide), kgather_noNul ho' (kscatter_plain he rfl)⟩
  · simp only [hB, if_false] at h; cases h

/-- `whereCol`'s positions as an `Arr` (`whereCol_closed`). -/
def whereArr (m : USize) (b : Enc) : Except String ((K : USize) × Arr .i64 K) :=
  match h : whereCol m b with
  | .ok (K, o) => .ok ⟨K, Arr.mk o (whereCol_closed h).1 (whereCol_closed h).2⟩
  | .error s => .error s

/-- **`whereArr` is `whereCol`** with the positions' column. -/
theorem whereArr_ok {m : USize} {b : Enc} {r : (K : USize) × Arr .i64 K} (h : whereArr m b = .ok r) :
    whereCol m b = .ok (r.1, r.2.enc) := by
  unfold whereArr at h; split at h
  · cases h; rename_i hc; exact hc
  · cases h

/-- `min`'s step lands on the word `2^63`, the least `Int64`, exactly where one of its operands is that word. -/
theorem min_eq_minWord (a x : UInt64) :
    (if x.toInt64 < a.toInt64 then x else a) = 0x8000000000000000 ↔
      x = 0x8000000000000000 ∨ a = 0x8000000000000000 := by
  have hM : (0x8000000000000000 : UInt64).toInt64 = Int64.minValue := by decide
  have key (y : UInt64) : y = 0x8000000000000000 ↔ y.toInt64 = Int64.minValue := by
    rw [← hM]; exact ⟨fun h => h ▸ rfl, fun h => by rw [← UInt64.toUInt64_toInt64 y, h, UInt64.toUInt64_toInt64]⟩
  split <;> rename_i hlt
  · refine ⟨.inl, fun h => h.elim id fun ha => ?_⟩
    rw [(key a).1 ha] at hlt
    exact absurd hlt (Int64.not_lt.2 (Int64.minValue_le _))
  · refine ⟨.inr, fun h => h.elim (fun hx => (key a).2 ?_) id⟩
    rw [(key x).1 hx] at hlt
    exact Int64.le_antisymm (Int64.not_lt.1 hlt) (Int64.minValue_le _)

/-- Translate the forbidden word to the signed minimum before reducing.
The signed order needs no translation. -/
def minPre (z : UInt64) : List (Op × UInt64) :=
  if z == 0x8000000000000000 then [] else [(.add, 0x8000000000000000 - z)]

theorem minPre_eq (z x y : UInt64) (h : chain (minPre z) x = .ok y) :
    y = 0x8000000000000000 ↔ x = z := by
  unfold minPre at h
  split at h
  · rename_i he
    rw [beq_iff_eq] at he
    cases h; rw [he]
  · change Except.ok (0x8000000000000000 - z + x) = _ at h
    cases h
    rw [UInt64.sub_eq_add_neg, UInt64.add_assoc, ← UInt64.add_zero 0x8000000000000000]
    simp
    constructor
    · intro he
      have := congrArg (z + ·) he
      simpa [← UInt64.add_assoc, ← UInt64.sub_eq_add_neg, UInt64.sub_self] using this
    · rintro rfl; rw [UInt64.add_comm, ← UInt64.sub_eq_add_neg, UInt64.sub_self]

/-- The signed minimum is reached exactly at a non-null occurrence of the forbidden word.
The pre-chain runs before nulls are replaced by the identity of minimum. -/
theorem kscan_min_total {t : QAtomicType} {n : USize} {e z : Enc} {r : Enc × Option UInt64} (hW : Enc.WF t n e)
    (hz : ∀ i < n.toNat, (Enc.raw .u1 n z)[i]?.getD 0 = 0)
    (h : kscan .min false .i64 .i64 n (some z) [(n, e), (n, e)] (minPre t.forbidden.toUInt64) [] true = .ok r) :
    r.2 = some 0x8000000000000000 ↔
      ∃ i < n.toNat, rdNul n e i = 0 ∧ (Enc.raw .i64 n e)[i]?.getD 0 = t.forbidden.toUInt64 := by
  unfold kscan at h
  by_cases hd : kscanRefuses .min n [(n, e), (n, e)] (minPre t.forbidden.toUInt64) [] = true
  · simp [hd, bind, Except.bind] at h
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  simp only [bind, Except.bind, segAll, pure, Except.pure] at h
  split at h; · cases h
  rename_i g hg
  obtain ⟨rfl, hgs⟩ := rawAll_ok hg
  split at h; · cases h
  rename_i cs hc
  obtain ⟨c, hc1, hfill, ns, rfl⟩ : ∃ c : Array UInt64, c.size = n.toNat ∧
      (∀ i < n.toNat, c[i]?.getD 0 = 0x8000000000000000 ↔
        rdNul n e i = 0 ∧ (Enc.raw .i64 n e)[i]?.getD 0 = t.forbidden.toUInt64) ∧ ∃ ns, cs = ([c, c], ns) := by
    simp only [kscanCols, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at hc
    cases ha : rawAll .i64 n e with
    | error m => simp [ha] at hc
    | ok a =>
    obtain ⟨rfl, hs⟩ := rawAll_ok ha
    rw [ha] at hc
    cases hw : chainAll (minPre t.forbidden.toUInt64) (Enc.raw .i64 n e) with
    | error m => simp [hw] at hc
    | ok w =>
    simp only [hw] at hc
    obtain ⟨hsw, he⟩ := chainAll_ok hw
    by_cases hN : hasNul e = true
    · simp [kscanStream, nulFillOf, Op.nulFold, hN, Option.filter, bind, Except.bind, pure, Except.pure] at hc
      subst cs
      refine ⟨_, by simp [fillNul, hsw, hs], fun i hi => ?_, _, rfl⟩
      rw [fillNul_get (by omega)]
      by_cases hf : (foRNuls n e)[i]?.getD 0 = 0 <;> simp [rdNul, hf, minPre_eq _ _ _ (he i (by omega))]
    · simp [kscanStream, nulFillOf, Op.nulFold, hN, Option.filter, noNul, bind, Except.bind, pure, Except.pure] at hc
      subst cs
      refine ⟨_, hsw.trans hs, fun i hi => ?_, _, rfl⟩
      simp [rdNul, foRNuls_plain hW (Bool.eq_false_iff.2 hN) hi, minPre_eq _ _ _ (he i (by omega))]
  simp only [Bool.false_eq_true, if_false, chainAll_nil, pure, Except.pure] at h
  split at h; · cases h
  rename_i out' hf
  simp only [QAtomicType.width] at h
  simp only [List.map_id'] at hf
  split at h; · cases h
  have hr := congrArg (·.2) (Except.ok.inj h)
  simp only [reduceCtorEq, if_false, Nat.reduceMul] at hr
  rw [← hr]
  obtain ⟨hsz, hrow⟩ := foldlM_kscanRow _ _ _ _ _ _ hf
  have key : ∀ i < n.toNat, (out'[i]?.getD 0 = 0x8000000000000000 ↔ ∃ j ≤ i, c[j]?.getD 0 = 0x8000000000000000) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := hrow 0 (by omega)
      simp [hz 0 hi, Op.eval, Op.i] at this
      rw [Array.getElem?_eq_getElem (by omega : 0 < out'.size), Option.getD_some, ← this]
      simp
    | succ i ih =>
      intro hi
      have := hrow (i + 1) (by omega)
      simp [hz (i + 1) hi, Op.eval, Op.i] at this
      rw [Array.getElem?_eq_getElem (by omega : i + 1 < out'.size), Option.getD_some, ← this]
      -- `simp at this` leaves the `<` instance in another (defeq) form, which `rw` cannot match
      refine (min_eq_minWord _ _).trans ?_
      rw [ih (by omega)]
      constructor
      · rintro (h1 | ⟨j, hj, h1⟩)
        · exact ⟨i + 1, Nat.le_refl _, h1⟩
        · exact ⟨j, by omega, h1⟩
      · rintro ⟨j, hj, h1⟩
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact .inr ⟨j, by omega, h1⟩
        · exact .inl h1
  have hback : out'.back?.map (fun v => UInt64.ofNat (v.toNat % 2 ^ 64)) = out'[n.toNat - 1]? := by
    rw [Array.back?_eq_getElem?, hsz]
    cases out'[n.toNat - 1]? <;> simp [Verify.ofNat_toNat_mod64]
  rw [hback]
  constructor
  · intro hm
    have hn : n.toNat - 1 < out'.size := (Array.getElem?_eq_some_iff.1 hm).1
    obtain ⟨j, hj, h1⟩ := (key (n.toNat - 1) (by omega)).1 (by rw [hm]; rfl)
    exact ⟨j, by omega, (hfill j (by omega)).1 h1⟩
  · rintro ⟨i, hi, h1⟩
    have hn : n.toNat - 1 < out'.size := by omega
    have := (key (n.toNat - 1) (by omega)).2 ⟨i, by omega, (hfill i hi).2 h1⟩
    rw [Array.getElem?_eq_getElem hn] at this ⊢
    exact congrArg some this

/-- The error of `Opt.ofEnc`: the first non-null row holding the forbidden word, searched only once the total says one does. -/
def minRowError (t : QAtomicType) (what : String) (n : USize) (e : Enc) : String :=
  let word := QAtomicType.forbiddenText t.unsigned
  match (do
      let nl ← kscan .null false .i64 .u1 n none [(n, e)]
      -- Signed minimum is the identity of max. Compare the unchanged words and mask nulls.
      let b ← colMap .max n e (← colConst n 0x8000000000000000) .u1 .i64 [] [(.eq, t.forbidden.toUInt64)]
      let p ← whereArr n (← colMap .gt n b nl.1)
      if h : 0 < p.1.toNat then
        pure s!"{what}: row {← p.2.read ⟨0, h⟩} holds the word {word}, which a nullable column reads as null"
      else throw "no row holds the word its min total is" : Except String String) with
  | .ok s => s
  | .error s => s!"{what}: a row holds the word {word}, and the search for it failed: {s}"

/-- `e` as a nullable column. `knoMin` answers from the block metadata alone (`knoMin_sound`); where it is unknown, one
`kscan .min` pass is an error where its translated total is `2^63` (`kscan_min_total`). `seg`
is a zero column, because `seg = none` starts a segment at every row. -/
def Opt.ofEnc {t : QAtomicType} {n : USize} (e : Enc) (h : Enc.WF t n e) (what : String) : Except String (Opt t n) :=
  if hk : knoMin t n e = true then .ok (Opt.mk e h (knoMin_sound hk)) else
  match hz : colConst n 0 with
  | .error s => .error s
  | .ok z =>
    match hr : kscan .min false .i64 .i64 n (some z) [(n, e), (n, e)] (minPre t.forbidden.toUInt64) [] true with
    | .error s => .error s
    | .ok r =>
      if hm : r.2 = some 0x8000000000000000 then .error (minRowError t what n e)
      else .ok (Opt.mk e h fun i hi h0 hw => hm ((kscan_min_total h (colConst_zero hz) hr).2
        ⟨i, hi, by simp [rdNul, h0], by simp [hw]⟩))

/-- `ofEnc` keeps the encoding. -/
theorem Opt.ofEnc_enc {t : QAtomicType} {n : USize} {e : Enc} {h : Enc.WF t n e} {what : String} {x : Opt t n}
    (hx : Opt.ofEnc e h what = .ok x) : x.enc = e := by
  unfold Opt.ofEnc at hx
  split at hx; · cases hx; rfl
  split at hx; · cases hx
  split at hx; · cases hx
  split at hx; · cases hx
  cases hx; rfl

/-- A column with no null as a nullable one: `inl`, which leaves the storage as it is (`Opt.ofEnc`). -/
def Opt.ofArr {t : QAtomicType} {n : USize} (x : Arr t n) (what : String := "ofArr") : Except String (Opt t n) :=
  Opt.ofEnc x.enc x.wf what

/-- A column `toArr` took the null out of goes back to itself. -/
theorem Opt.ofArr_toArr {t : QAtomicType} {n : USize} {x z : Opt t n} {w w' : String} {y : Arr t n}
    (h : x.toArr w = .ok y) (hz : Opt.ofArr y w' = .ok z) : z = x :=
  Subtype.ext ((Opt.ofEnc_enc hz).trans (Opt.toArr_enc h))

-- `2^63` in a non-null row is the error, naming the row; every other word, `2^63 - 1` included, passes
#guard match Opt.ofArr (Arr.ofFn .i64 3 fun i => if i.1 == 1 then 0x8000000000000000 else 5) "t" with
  | .error s => s == "t: row 1 holds the word 2^63, which a nullable column reads as null"
  | .ok _ => false
#guard (Opt.ofArr (Arr.ofFn .i64 3 fun i => if i.1 == 1 then 0x7fffffffffffffff else 5)).toBool
#guard (Opt.ofArr (Arr.ofFn .i64 0 fun _ => 0)).toBool

-- `1 0 1 1 0`: the destinations `0 1 1 2 3` send the dropped row 1 to row 2's cell and row 4 to the spare cell `3`
#guard (whereCol 5 (Kernel.Coc.encode 8 (Column.packIds 64 5 fun i => [1, 0, 1, 1, 0][i]?.getD 0))).toOption.map
  (fun r => (r.1.toNat, (Enc.raw .i64 r.1 r.2).toList)) = some (3, [0, 2, 3])
-- no kept row, and no row at all: `K = 0`
#guard (whereCol 3 (Kernel.Coc.encode 8 (Column.packIds 64 3 fun _ => 0))).toOption.map
  (fun r => (r.1.toNat, (Enc.raw .i64 r.1 r.2).toList)) = some (0, [])
#guard (whereCol 0 .pos).toOption.map (fun r => (r.1.toNat, (Enc.raw .i64 r.1 r.2).toList)) = some (0, [])

/-- The set bits of the `g · w` bits `o`, bit `a·w + c` the row `(x[ra[a]], y[rc[c]])`: `whereCol`, then `a` and `c` by
the post steps `(.rdiv, w)`, `(.rmod, w)`, each side `kgather`ed. Ascending by `(a, c)`, so canonical where the numbers are `kasc` ranks. -/
def Tab.ofBits {A C : Obj} {n m : USize} (g w : USize) (o : Enc) (x : Vals A n) (ra : Enc) (y : Vals C m) (rc : Enc) :
    Except String (Tab A C) := do
  let (M, sel) ← whereCol (g * w) o
  expandNote s!"a {g}×{w} bit matrix read back as rows (Tab.ofBits)" M.toNat fun _ => do
    let ix ← kgather M (← colMap .first M sel sel .i64 .i64 [] [(.rdiv, w.toUInt64)]) g ra
    let iy ← kgather M (← colMap .first M sel sel .i64 .i64 [] [(.rmod, w.toUInt64)]) w rc
    pure ⟨M, ← ValsB.gather M ix x, ← ValsB.gather M iy y⟩

end Rel
