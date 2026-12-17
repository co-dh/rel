module

public import Rel.KernelSpec.Alp
public import Rel.KernelSpec.Scan
public import Rel.KernelSpec.Gather
public import Rel.KernelSpec.Scatter
public import Rel.KernelSpec.KGather
public import Rel.KernelSpec.KSeen

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The closure law (PLAN 6.14): a column a kernel answers is a column, `Enc.WF` at the type and length its body
determines, and a column every kernel reads, `Enc.Valid`. Every one of the five answers `wordsFoR` of its words
(`kscan` and `kscatter` spell it `Coc.encode` at 8 bytes, the same term), so `wordsFoR_closed` carries the law and each
kernel's theorem only names its words and their count. A composition's success is then a chain of these laws. -/

namespace Rel.Kernel
open Enc

/-- The arguments `foRWords` reads at `n` rows, its test stated as a proposition: a `foR` column in the writers' layout
(`Coc.foRStd`) with a stored `lg` the layout admits, or `pos`. `foRWords_valid` is its reading, `Enc.Valid.wf` what it
gives `Enc.WF`. -/
def Enc.Valid (n : USize) : Enc → Prop
  | .foR md pk => Column.lgOk md = true ∧ Coc.foRStd n md pk = true
  | .pos => True

end Rel.Kernel

namespace Rel.Verify
open Rel.Kernel Enc

/-- `foROk`, the test a kernel and `Db.ownMap` make, is `Enc.Valid`. -/
theorem foROk_iff {m : USize} {e : Enc} : foROk m e = true ↔ Enc.Valid m e := by cases e <;> simp [Enc.Valid]

/-- **The reader accepts exactly a valid column**: `foRWords` answers the raw words of what `Enc.Valid` admits, and
an error at everything else. -/
theorem foRWords_valid (what : String) (m : USize) (e : Enc) :
    (Enc.Valid m e → foRWords what m e = .ok (raw .i64 m e)) ∧ ∀ ws, foRWords what m e = .ok ws → Enc.Valid m e := by
  have hv : foROk m e = true ↔ Enc.Valid m e := foROk_iff
  unfold foRWords
  refine ⟨fun h => by rw [if_pos (hv.2 h)], fun ws h => ?_⟩
  split at h
  · exact hv.1 ‹_›
  · cases h

/-- A valid `foR` column is `Enc.WF` at every fixed-width type, a boolean one where every element but a null is `0` or `1`:
`Coc.foRStd`'s block count covers the `n` elements, the layout part of `Enc.WF`. -/
theorem _root_.Rel.Kernel.Enc.Valid.wf {t : QAtomicType} {n : USize} {md pk : ByteArray} (h : Enc.Valid n (.foR md pk))
    (ht : t.width.isSome) (hu : t = .u1 → ∀ i < n.toNat, ∀ v, Column.foROpt md pk (Column.blockStarts md) i = some v → v.toNat < 2)
    (hN : ∀ b < Column.nblk md, Column.nulAt md b = true → ∃ j < Column.blk md, b * Column.blk md + j < n.toNat ∧
      Column.foRNul md pk (Column.blockStarts md) (b * Column.blk md + j) = true) (hS : Column.stepOk md = true) :
    Enc.WF t n (.foR md pk : Enc) := by
  obtain ⟨hlg, hs⟩ := h
  have hF := (foRStd_iff.1 hs).nblk
  have hb := blk_pos md
  have hle : n.toNat ≤ Column.blk md * Column.nblk md := by
    rw [hF]
    have := Nat.div_add_mod (n.toNat + Column.blk md - 1) (Column.blk md)
    have := Nat.mod_lt (n.toNat + Column.blk md - 1) hb
    omega
  cases t <;> simp only [Enc.WF] <;>
    first | exact ⟨ht, hu, hle, hlg, hN, hS⟩ | exact ⟨ht, fun _ => hu rfl, hle, hlg, hN, hS⟩ |
      exact ⟨ht, hle, hlg, hN, hS⟩ | (simp [QAtomicType.width] at ht)

/-- **A kernel's answer is a column, null flags or not**: `wordsFoR ws nul`, at the `ws.size` rows it holds, is valid
(every kernel reads it), holds that many words, reads back through `Column.foROpt` as `none` at a null
(`Column.bitAt nul`) and `ws` elsewhere (`foROpt_encode`), and is `Enc.WF` at every fixed-width type, a boolean one
where every word but a null's is `0` or `1`. A flagged block writes the forbidden word as the null, so such a
word reads back only where the column has no null. -/
theorem wordsFoR_nul (ws : Array UInt64) (nul : ByteArray) {n : USize} (hn : n.toNat = ws.size) (step : UInt64 := 1)
    (a : QAtomicType := .i64)
    (hS : StepFits ws nul step a.unsigned := by exact .inl rfl) (wd : Array Nat := #[]) :
    Enc.Valid n (wordsFoR ws nul step a.unsigned a.forbidden wd) ∧ (raw .i64 n (wordsFoR ws nul step a.unsigned a.forbidden wd)).size = n.toNat ∧
      (∀ md pk, wordsFoR ws nul step a.unsigned a.forbidden wd = .foR md pk → ∀ i (hi : i < ws.size),
        (Column.bitAt nul i = false → ws[i] ≠ a.forbidden.toUInt64 ∨ ∀ j < ws.size, Column.bitAt nul j = false) →
        Column.foROpt md pk (Column.blockStarts md) i = if Column.bitAt nul i then none else some ws[i]) ∧
      ∀ {t : QAtomicType}, t.width.isSome → (t = .u1 → ∀ i (h : i < ws.size), Column.bitAt nul i = false → ws[i] < 2) →
        Enc.WF t n (wordsFoR ws nul step a.unsigned a.forbidden wd) := by
  have h8 : USize.ofNat32 8 (by decide) = (8 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp [h])
  have hlg : 6 ≤ Column.lgEnc ∧ Column.lgEnc ≤ 16 := ⟨by decide, by decide⟩
  obtain ⟨hxs, -, hxg⟩ := foldl_pushBits (fun v => v) 8 (by decide) ws.toList ByteArray.empty
  rw [Array.foldl_toList] at hxs hxg
  simp only [show ByteArray.empty.size = 0 from rfl, Nat.zero_add, Array.length_toList] at hxs hxg
  simp only [wordsFoR, Coc.encode, h8]
  generalize ws.foldl (init := ByteArray.empty) (fun acc w => Column.pushBits acc w 8) = X at hxs hxg
  have hnX : n.toNat = X.size / 8 := by rw [hxs, hn]; omega
  -- key `i` of `X` is word `i`
  have hkey : ∀ i (hi : i < ws.size), (Coc.keyAt 8 X i).toUInt64 = ws[i] := fun i hi => by
    have h1 : (Coc.keyAt 8 X i).toUInt64.toNat % 2 ^ (8 * 8) = (Column.bitsAt X (i * 8) 8).toNat :=
      sext_bits 8 (by decide) (by decide) _ (bitsAt_lt _ _ _ (by decide))
    rw [Nat.mod_eq_of_lt (UInt64.toNat_lt _), Nat.mul_comm, hxg i (by simpa using hi), ofNat_toNat_mod64,
      Array.getElem_toList] at h1
    exact UInt64.toNat_inj.mp h1
  have hopt : ∀ i (hi : i < ws.size),
      (Column.bitAt nul i = false → ws[i] ≠ a.forbidden.toUInt64 ∨ ∀ j < ws.size, Column.bitAt nul j = false) →
      Column.foROpt (Coc.encodeAt Column.lgEnc step (8 : Nat).toUSize X nul a.unsigned a.forbidden wd).1
        (Coc.encodeAt Column.lgEnc step (8 : Nat).toUSize X nul a.unsigned a.forbidden wd).2
        (Column.blockStarts (Coc.encodeAt Column.lgEnc step (8 : Nat).toUSize X nul a.unsigned a.forbidden wd).1) i =
        if Column.bitAt nul i then none else some ws[i] := fun i hi hm => by
    rw [foROpt_encode (wd := wd) Column.lgEnc hlg step 8 (by decide) (by decide) X nul a.unsigned a.forbidden rfl i (by omega) (fun h => (hm h).imp
        (fun hne hk => hne (by rw [← hkey i hi, hk])) (fun h j _ _ hj => h j (by omega)))
      (hS.imp_right fun h j hj => h.2.1 j (by omega)) (fun j hj hji => by
        rcases hS with rfl | ⟨-, -, hd⟩
        · exact Int.one_dvd _
        · have hj' : j < ws.size := by omega
          simpa [rank, ordBot, ← hkey i hi, ← hkey j hj'] using hd i j hi hj' hji.symm), hkey i hi]
  have hV : Enc.Valid n (.foR (Coc.encodeAt Column.lgEnc step (8 : Nat).toUSize X nul a.unsigned a.forbidden wd).1
      (Coc.encodeAt Column.lgEnc step (8 : Nat).toUSize X nul a.unsigned a.forbidden wd).2) := by
    have hl := (nblk_encode Column.lgEnc hlg 8 (by decide) (by decide) X (nul := nul) step a.unsigned a.forbidden wd).2.2.1
    refine ⟨by unfold Column.lgOk; rw [hl]; decide,
      foRStd_iff.2 (hnX ▸ foRWF_encodeAt Column.lgEnc hlg 8 (by omega) X (nul := nul) step a.unsigned a.forbidden wd)⟩
  refine ⟨hV, by rw [raw_foR .i64 8 rfl (by decide)]; simp, fun md pk he i hi hm => ?_,
    fun ht hu => Enc.Valid.wf hV ht (fun h1 i hi v hv => ?_) (fun b hb hf => ?_)
      (by
        unfold Column.stepOk; rw [(nblk_encode Column.lgEnc hlg 8 (by decide) (by decide) X (nul := nul) step a.unsigned a.forbidden wd).2.2.2]
        rcases hS with rfl | ⟨⟨h1, h2⟩, -⟩
        · decide
        · simp [h1, h2])⟩
  · injection he with h1 h2; subst h1 h2; exact hopt i hi hm
  rotate_left
  · -- a flagged block holds a row null in `nul` (`nulAt_encodeAt`), which reads back as the null
    obtain ⟨hnb, hbk, -⟩ := nblk_encode Column.lgEnc hlg 8 (by decide) (by decide) X (nul := nul) step a.unsigned a.forbidden wd
    rw [hnb] at hb; rw [hbk]
    obtain ⟨j, hj, hjn, hjb⟩ := nulAt_encodeAt Column.lgEnc hlg step 8 (by decide) (by decide) X nul a.unsigned a.forbidden b
      (mul_lt_of_lt_cdiv (Nat.two_pow_pos _) hb) hf
    refine ⟨j, hj, by omega, ?_⟩
    have h := hopt (b * 2 ^ Column.lgEnc + j) (by omega) fun h => absurd (h.symm.trans hjb) Bool.false_ne_true
    rw [if_pos hjb] at h
    unfold Column.foROpt at h; split at h
    · assumption
    · cases h
  · have hi' : i < ws.size := by omega
    have hbig : ¬ a.forbidden.toUInt64 < 2 := by
      rw [UInt64.lt_iff_toNat_lt]
      exact Nat.not_lt_of_ge (Nat.le_trans (by decide) a.forbidden_ge)
    rw [hopt i hi' fun h => .inl fun e => absurd (e ▸ hu h1 i hi' h) hbig] at hv
    split at hv; · cases hv
    rename_i hni
    obtain rfl := Option.some.inj hv
    exact UInt64.lt_iff_toNat_lt.1 (hu h1 i hi' (by simpa using hni))

/-- **A kernel's answer is a column**: `wordsFoR ws`, at the `ws.size` rows it holds, is valid (every kernel reads
it), reads back as `ws` (so the next kernel reads the words this one wrote), and is `Enc.WF` at every fixed-width type,
a boolean one where every word is `0` or `1`. -/
theorem wordsFoR_closed (ws : Array UInt64) {n : USize} (hn : n.toNat = ws.size) (step : UInt64 := 1)
    (a : QAtomicType := .i64)
    (hS : StepFits ws .empty step a.unsigned := by exact .inl rfl) (wd : Array Nat := #[]) :
    Enc.Valid n (wordsFoR ws .empty step a.unsigned a.forbidden wd) ∧ raw .i64 n (wordsFoR ws .empty step a.unsigned a.forbidden wd) = ws ∧
      ∀ {t : QAtomicType}, t.width.isSome → (t = .u1 → ∀ i (h : i < ws.size), ws[i] < 2) →
        Enc.WF t n (wordsFoR ws .empty step a.unsigned a.forbidden wd) := by
  obtain ⟨hV, -, hopt, hwf⟩ := wordsFoR_nul (a := a) ws .empty hn step hS wd
  have h0 := bitAt_empty
  refine ⟨hV, ?_, fun ht hu => hwf ht fun h1 i hi _ => hu h1 i hi⟩
  obtain ⟨md, pk, hE⟩ : ∃ md pk, wordsFoR ws .empty step a.unsigned a.forbidden wd = .foR md pk := ⟨_, _, rfl⟩
  rw [hE, raw_foR .i64 8 rfl (by decide)]
  refine Array.ext (by simp [hn]) fun i h1 h2 => ?_
  have h := hopt md pk hE i h2 fun _ => .inr fun j _ => h0 j
  rw [h0, if_neg Bool.false_ne_true] at h
  unfold Column.foROpt at h; split at h; · cases h
  simp only [Array.getElem_map, Array.getElem_range]
  rw [Option.some.inj h, ofNat_toNat_mod64]

/-- **A column holds a null exactly where a row's flag is set**: `hasNul` reads the blocks' flags, and under
`Enc.WF` a flagged block holds a null row (owner decision F) while a null row's block is flagged (`foRNul`). So two
columns whose rows' flags agree up to a permutation agree on `hasNul`. -/
theorem hasNul_flags {t : QAtomicType} {n : USize} {e : Enc} (hw : Enc.WF t n e) :
    hasNul e = (foRNuls n e).any (· != 0) := by
  cases e with
  | foR md pk =>
    have hw' : n.toNat ≤ Column.blk md * Column.nblk md ∧ ∀ b < Column.nblk md, Column.nulAt md b = true →
        ∃ j < Column.blk md, b * Column.blk md + j < n.toNat ∧
          Column.foRNul md pk (Column.blockStarts md) (b * Column.blk md + j) = true := by
      cases t <;> simp only [Enc.WF] at hw <;> exact ⟨hw.2.2.1, hw.2.2.2.2.1⟩
    obtain ⟨hle, hN⟩ := hw'
    rw [Bool.eq_iff_iff, hasNul, foRNuls, Array.any_eq_true, Array.any_eq_true]
    simp only [List.mem_range, Array.size_map, Array.size_range, Array.getElem_map, Array.getElem_range]
    constructor
    · rintro ⟨b, hb, hf⟩
      obtain ⟨j, -, hjn, hjf⟩ := hN b hb hf
      exact ⟨_, hjn, by rw [hjf]; decide⟩
    · rintro ⟨i, hi, hf⟩
      have hf' : Column.foRNul md pk (Column.blockStarts md) i = true := by
        cases h : Column.foRNul md pk (Column.blockStarts md) i <;> simp_all
      refine ⟨i / Column.blk md, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hi hle), ?_⟩
      unfold Column.foRNul at hf'; simp only [Bool.and_eq_true] at hf'; exact hf'.1
  | _ =>
    simp only [hasNul, foRNuls]
    exact (Bool.eq_false_iff.2 fun h => by obtain ⟨i, hi, h⟩ := Array.any_eq_true.1 h; simp at h).symm

/-- A column holding no null flags none of its rows (`hasNul_flags`). -/
theorem foRNuls_plain {t : QAtomicType} {n : USize} {e : Enc} (hw : Enc.WF t n e) (hN : hasNul e = false)
    {i : Nat} (hi : i < n.toNat) : (foRNuls n e)[i]? = some 0 := by
  have hs : i < (foRNuls n e).size := by cases e <;> simp [foRNuls, hi]
  rw [hasNul_flags hw, Array.any_eq_false] at hN
  rw [Array.getElem?_eq_getElem hs]
  simpa using hN i hs

/-- **A kernel's answer reads back its null flags**: row `i` of `wordsFoR ws nul` is flagged exactly where
`Column.bitAt nul i`, but the forbidden word beside a null may read as one (`wordsFoR_nul`). -/
theorem foRNuls_wordsFoR (a : QAtomicType) (ws : Array UInt64) (nul : ByteArray) {n : USize} (hn : n.toNat = ws.size) (i : Nat)
    (hi : i < ws.size)
    (hm : Column.bitAt nul i = false → ws[i] ≠ a.forbidden.toUInt64 ∨ ∀ j < ws.size, Column.bitAt nul j = false)
    (step : UInt64 := 1) (hS : StepFits ws nul step a.unsigned := by exact .inl rfl) (wd : Array Nat := #[]) :
    (foRNuls n (wordsFoR ws nul step a.unsigned a.forbidden wd))[i]? = some (if Column.bitAt nul i then 1 else 0) := by
  obtain ⟨md, pk, hE⟩ : ∃ md pk, wordsFoR ws nul step a.unsigned a.forbidden wd = .foR md pk := ⟨_, _, rfl⟩
  have h := (wordsFoR_nul (a := a) ws nul hn step hS wd).2.2.1 md pk hE i hi hm
  rw [hE]; unfold Column.foROpt at h
  simp only [foRNuls, Array.getElem?_map, Array.getElem?_range, show i < n.toNat by omega, if_true, Option.map_some]
  cases hb : Column.bitAt nul i <;> cases hf : Column.foRNul md pk (Column.blockStarts md) i <;> simp_all

/-- A column with no flagged block has no null row: `foRNul` needs the row's block flagged. -/
theorem foRNul_of_plain {md pk : ByteArray} (h : hasNul (.foR md pk) = false) {i : Nat}
    (hi : i < Column.blk md * Column.nblk md) : Column.foRNul md pk (Column.blockStarts md) i = false := by
  rw [hasNul_foR_false] at h
  simp only [Column.foRNul, h _ (Nat.div_lt_of_lt_mul hi), Bool.false_and]

/-- A kernel's answer written with no null bitmap holds no null (`nulAt_encodeAt_empty`). -/
theorem hasNul_wordsFoR (ws : Array UInt64) (step : UInt64 := 1) (a : QAtomicType := .i64) (wd : Array Nat := #[]) :
    hasNul (wordsFoR ws .empty step a.unsigned a.forbidden wd) = false := by
  have h8 : USize.ofNat32 8 (by decide) = (8 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp [h])
  simp only [wordsFoR, Coc.encode]
  rw [hasNul_foR_false]
  simp only [h8]
  intro b hb
  rw [nulAt_encodeAt_empty Column.lgEnc ⟨by decide, by decide⟩ 8 (by decide) (by decide) _ b hb]

/-- `raw_kgather` where the source holds no null: the answer is `wordsFoR` of the gathered words alone, so it reads
back as them (`wordsFoR_closed`). -/
theorem kgather_plain {m n : USize} {ix e o : Enc} (h : kgather m ix n e = .ok o) (hN : hasNul e = false) :
    o = wordsFoR ((raw .i64 m ix).map fun i => (raw .i64 n e)[i.toNat]?.getD 0) := by
  obtain ⟨-, -, -, rfl⟩ := raw_kgather m ix n e o h
  simp only [hN, Bool.false_eq_true, ↓reduceIte]

/-- A gather of a column with no null holds none (`kgather_plain`), as `kscatter_plain` for a scatter. -/
theorem kgather_noNul {m n : USize} {ix e o : Enc} (h : kgather m ix n e = .ok o) (hN : hasNul e = false) :
    hasNul o = false := by
  rw [kgather_plain h hN]; exact hasNul_wordsFoR _

/-- `scatterWords` answers its `n` cells. -/
theorem scatterWords_size {op : Op} {is es : Array UInt64} {n : Nat} {fill : UInt64} {o : Array UInt64}
    (h : scatterWords op is es n fill = .ok o) : o.size = n := by
  unfold scatterWords at h
  generalize List.range is.size = l at h
  have ha : (Array.replicate n fill).size = n := by simp
  generalize Array.replicate n fill = a at h ha
  induction l generalizing a with
  | nil => cases h; exact ha
  | cons k t ih =>
    rw [List.foldlM_cons] at h
    dsimp only at h
    split at h
    · split at h
      · exact ih _ h (by simp [ha])
      · cases h
    · cases h

/-- Discharges `kscanStream op es pre post = false` for an `op` that is a concrete constructor, or a conditional of two,
and for a chain with a step: the autoParam of every caller that maps or scans in lock-step. -/
macro "lockstep" : tactic => `(tactic| first | decide | (simp [kscanStream]; done) | (simp only [kscanStream]; split <;> (try (rename_i h; split at h)) <;> simp_all))

/-- Discharges `op.nulFold = none ∨ …` for an `op` that is a concrete constructor other than `min`/`max`: the autoParam `hF` of every caller that scans in lock-step (`kscan_closed`). -/
macro "nulfree" : tactic => `(tactic| first | exact Or.inl rfl | (left; split <;> rfl))

/-- Only `first` reads its sources as a stream, so any other op closes with no hypothesis on its sources. -/
theorem kscanStream_ne {op : Op} (h : op ≠ .first) (es : List (USize × Enc)) (pre post : List (Op × UInt64)) :
    kscanStream op es pre post = false := by
  unfold kscanStream; split <;> simp_all

/-- **`kscanCols` flags no null row** where every source holds none: a lock-step call carries no flags, and a stream's are
the sources' `foRNuls`, all `0` (`hasNul_flags`). -/
theorem kscanCols_nul {op : Op} {s : QAtomicType} {n : USize} {es : List (USize × Enc)} {pre post : List (Op × UInt64)}
    {ws : List (Array UInt64)} {ns : List (Array UInt64)}
    (hS : kscanStream op es pre post = true → (∀ p ∈ es, hasNul p.2 = false) ∧ ∀ p ∈ es, Enc.WF s p.1 p.2)
    (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscanCols op s n es pre post = .ok (ws, ns)) : ns.any (·.any (· != 0)) = false := by
  by_cases hs : kscanStream op es pre post = true
  · obtain ⟨hN, hW⟩ := hS hs
    unfold kscanCols at h
    simp only [hs, if_true] at h
    cases hm : es.mapM (fun p => rawAll s p.1 p.2 >>= chainAll pre) with
    | error m => rw [hm] at h; simp [bind, Except.bind] at h
    | ok ws' =>
      rw [hm] at h; simp only [bind, Except.bind] at h
      by_cases hsum : ((es.map (·.1.toNat)).sum != n.toNat) = true
      · simp [hsum] at h
      · simp only [hsum, Bool.false_eq_true, if_false, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2, List.any_cons, List.any_nil, Bool.or_false]
        have key : ∀ (l : List (USize × Enc)) (a : Array UInt64), (∀ p ∈ l, hasNul p.2 = false) →
            (∀ p ∈ l, Enc.WF s p.1 p.2) → a.any (· != 0) = false →
            (l.foldl (fun a p => a ++ foRNuls p.1 p.2) a).any (· != 0) = false := by
          intro l
          induction l with
          | nil => intro a _ _ ha; exact ha
          | cons q l ih =>
            intro a hn hw ha
            refine ih _ (fun p hp => hn p (by simp [hp])) (fun p hp => hw p (by simp [hp])) ?_
            have hq := hn q (by simp)
            rw [hasNul_flags (hw q (by simp)), ← Bool.not_eq_true, Bool.not_eq_true] at hq
            rw [Array.any_append, ha, hq]; rfl
        exact key es #[] hN hW (by simp)
  · rw [Bool.not_eq_true] at hs
    obtain ⟨-, rfl, -⟩ := kscanCols_lock hs hF h
    simp

/-- **`kscan` closes**: its answer is valid at its `n` rows, `Enc.WF` at its answer type `t`, and holds no null
(written with no null bitmap). Only a stream (`kscanStream`) reads its sources' null flags, so only there must they hold
no null and be `Enc.WF` at `s`. -/
theorem kscan_closed {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (hS : kscanStream op es pre post = true → (∀ p ∈ es, hasNul p.2 = false) ∧ ∀ p ∈ es, Enc.WF s p.1 p.2)
    (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscan op rev s t n seg es pre post = .ok r) :
    Enc.Valid n r.1 ∧ Enc.WF t n r.1 ∧ hasNul r.1 = false := by
  unfold kscan at h
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  rename_i cs hc
  split at h; · cases h
  rename_i c cs' ns
  have hns := kscanCols_nul hS hF hc
  split at h; · cases h
  rename_i out₀ hf
  split at h; · cases h
  rename_i out hp
  have hos := (chainAll_ok hp).1.trans (foldlM_kscanRow _ _ _ _ _ _ hf).1
  split at h; · cases h
  rename_i w' ht
  split at h; · cases h
  rename_i nl hnl
  simp only [Except.ok.injEq] at h
  subst h
  dsimp only
  simp only [hns, Bool.false_eq_true, if_false]
  have hW : (Array.map (fun v => if t = .u1 then v % 2 else v) (if rev = true then out.reverse else out)).size =
      n.toNat := by rw [Array.size_map]; split <;> simp [hos]
  have hfit := fun ws => kscanStep_fits (t := t) (seg := seg) hc ws .empty
  simp only [ite_self] at hfit
  generalize kscanFloor op s n seg es pre post _ _ = wd
  have hk := wordsFoR_closed (a := t) _ hW.symm _ (hfit _) wd
  refine ⟨hk.1, hk.2.2 (by simp [ht]) fun hu i hi => ?_, hasNul_wordsFoR (a := t) _ _ wd⟩
  simp only [Array.getElem_map, hu, ↓reduceIte]
  exact UInt64.lt_iff_toNat_lt.2 (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide))

/-- **`kscan` with `ends` holds no null** where it is no stream (`kscanStream`): its sources carry no flags
(`kscanCols_nul`), so the cut answer is written with no null bitmap, as in `kscan_closed`. -/
theorem kscan_ends_plain {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (hs : kscanStream op es pre post = false) (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscan op rev s t n seg es pre post true = .ok r) : hasNul r.1 = false := by
  unfold kscan at h
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  rename_i cs hc
  split at h; · cases h
  rename_i c cs' ns
  have hns := kscanCols_nul (fun h => absurd h (by rw [hs]; decide)) hF hc
  repeat (split at h; · cases h)
  simp only [Except.ok.injEq] at h
  subst h
  simp only [hns, Bool.false_eq_true, if_false]
  generalize kscanFloor op s n seg es pre post _ _ = wd
  exact hasNul_wordsFoR (a := t) _ _ wd

/-- **`kscan`'s answer is a column whatever its sources hold**: valid at its `n` rows and `Enc.WF` at `t`, null flags or
not (`wordsFoR_nul`), so a caller whose sources may hold a null needs no runtime check of the answer. -/
theorem kscan_wf {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (h : kscan op rev s t n seg es pre post = .ok r) : Enc.Valid n r.1 ∧ Enc.WF t n r.1 := by
  unfold kscan at h
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  rename_i cs hc
  split at h; · cases h
  split at h; · cases h
  rename_i out₀ hf
  split at h; · cases h
  rename_i out hp
  have hos := (chainAll_ok hp).1.trans (foldlM_kscanRow _ _ _ _ _ _ hf).1
  split at h; · cases h
  rename_i w' ht
  split at h; · cases h
  simp only [Except.ok.injEq] at h
  subst h
  have hW : (Array.map (fun v => if t = .u1 then v % 2 else v) (if rev = true then out.reverse else out)).size =
      n.toNat := by rw [Array.size_map]; split <;> simp [hos]
  generalize kscanFloor op s n seg es pre post _ _ = wd
  have key : ∀ nul S, StepFits (Array.map (fun v => if t = .u1 then v % 2 else v)
      (if rev = true then out.reverse else out)) nul S t.unsigned → Enc.Valid n (wordsFoR (Array.map
      (fun v => if t = .u1 then v % 2 else v) (if rev = true then out.reverse else out)) nul S t.unsigned t.forbidden wd) ∧ Enc.WF t n
      (wordsFoR (Array.map (fun v => if t = .u1 then v % 2 else v) (if rev = true then out.reverse else out)) nul S t.unsigned t.forbidden wd) :=
      fun nul S hS => by
    obtain ⟨hV, -, -, hwf⟩ := wordsFoR_nul (a := t) _ nul hW.symm S hS wd
    refine ⟨hV, hwf (by simp [ht]) fun hu i hi _ => ?_⟩
    simp only [Array.getElem_map, hu, ↓reduceIte]
    exact UInt64.lt_iff_toNat_lt.2 (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide))
  exact key _ _ (kscanStep_fits hc _ _)

/-! A stream (`kscanStream`, no segment marks) over sources that may hold nulls: the answer is the sources' words joined
and their flags joined (`streamEnc`), and reads back each source's rows, null included. -/

/-- `e`'s `n` raw words at a fixed-width `s` are `n` of them where `Enc.WF` holds. -/
theorem raw_size_wf {s : QAtomicType} {n : USize} {e : Enc} (hs : s.width.isSome) (h : Enc.WF s n e) :
    (e.raw s n).size = n.toNat := by
  cases e with
  | foR md pk => cases s <;> simp_all [Enc.raw, QAtomicType.width]
  | pos => cases s <;> simp_all [Enc.WF, Enc.raw]

/-- A source list of `Enc.WF` columns, read one after the other: each source's raw words, `chainAll []` being `pure`. -/
theorem mapM_raw_pairs {s : QAtomicType} (hs : s.width.isSome) :
    ∀ {es : List (USize × Enc)}, (∀ p ∈ es, Enc.WF s p.1 p.2) →
      es.mapM (fun p => rawAll s p.1 p.2 >>= chainAll []) = .ok (es.map fun p => p.2.raw s p.1)
  | [], _ => rfl
  | p :: es, h => by
    rw [List.mapM_cons, mapM_raw_pairs hs fun q hq => h q (by simp [hq])]
    have hr : rawAll s p.1 p.2 = .ok (p.2.raw s p.1) := by
      unfold rawAll; rw [if_pos (raw_size_wf hs (h p (by simp)))]
    simp [hr, chainAll_nil, bind, Except.bind, pure, Except.pure]

/-- `kscanRow .first` with no other column never fails. -/
theorem foldlM_first_ok (g seed : Array UInt64) (m : Nat) :
    ∃ out, (List.range m).foldlM (kscanRow .first g seed []) #[] = .ok out := by
  induction m with
  | zero => exact ⟨#[], rfl⟩
  | succ m ih =>
    obtain ⟨o, ho⟩ := ih
    refine ⟨o.push (if 0 < m ∧ g[m]?.getD 0 = 0 then o[m - 1]?.getD 0 else seed[m]?.getD 0), ?_⟩
    rw [List.range_succ, List.foldlM_append, ho]
    simp [kscanRow, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

/-- Where every row starts a segment (`g` nonzero) and no column is folded in, `kscan`'s row fold is the seed itself. -/
theorem foldlM_first {g seed : Array UInt64} {m : Nat} (hg : ∀ i < m, g[i]?.getD 0 ≠ 0) (hs : seed.size = m) :
    (List.range m).foldlM (kscanRow .first g seed []) #[] = .ok seed := by
  obtain ⟨o, ho⟩ := foldlM_first_ok g seed m
  obtain ⟨hos, hr⟩ := foldlM_kscanRow .first g seed [] m o ho
  rw [ho]; congr 1
  refine Array.ext (by omega) fun i h1 h2 => ?_
  have h := hr i h1
  simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
  rw [if_neg (fun h' => hg i (by omega) h'.2)] at h
  rw [← h]; simp [Array.getElem?_eq_getElem h2]

theorem foldl_append_start {α : Type} (L : List (Array α)) (a : Array α) :
    L.foldl (· ++ ·) a = a ++ L.foldl (· ++ ·) #[] := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp only [List.foldl_cons, Array.empty_append]; rw [ih (a ++ x), ih x, Array.append_assoc]

theorem foldl_append_size {α : Type} (L : List (Array α)) : (L.foldl (· ++ ·) #[]).size = (L.map (·.size)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.foldl_cons, Array.empty_append, List.map_cons, List.sum_cons]; rw [foldl_append_start]; simp [ih]

/-- Row `k` of source `j` is row `(sizes before j) + k` of the sources joined. -/
theorem foldl_append_get {α : Type} : ∀ (L : List (Array α)) (j k : Nat) (hj : j < L.length), k < L[j].size →
    (L.foldl (· ++ ·) #[])[((L.take j).map (·.size)).sum + k]? = L[j][k]?
  | x :: L, 0, k, _, hk => by
    simp only [List.foldl_cons, Array.empty_append]; rw [foldl_append_start]
    simp [Array.getElem?_append_left (show k < x.size from hk)]
  | x :: L, j+1, k, hj, hk => by
    simp only [List.foldl_cons, Array.empty_append]; rw [foldl_append_start]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    rw [Nat.add_assoc, Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact foldl_append_get L j k (by simpa using hj) hk

/-- A stream's sources' raw words, one after the other. -/
def streamRaw (s : QAtomicType) (es : List (USize × Enc)) : Array UInt64 :=
  (es.map fun p => p.2.raw s p.1).foldl (· ++ ·) #[]

/-- A stream's sources' null flags, one after the other (`kscanCols`' second component). -/
def streamNul (es : List (USize × Enc)) : Array UInt64 := es.foldl (fun a p => a ++ foRNuls p.1 p.2) #[]

/-- A stream's answer type's reading of a word: a boolean's low bit. -/
def cutBit (t : QAtomicType) (v : UInt64) : UInt64 := if t = .u1 then v % 2 else v

/-- The column `kscan` writes for a stream: the words cut to `t`, the flags as `nulMap` where any is set. -/
def streamEnc (s t : QAtomicType) (es : List (USize × Enc)) : Enc :=
  wordsFoR ((streamRaw s es).map (cutBit t)) (if (streamNul es).any (· != 0) then nulMap (streamNul es) else .empty)
    1 t.unsigned t.forbidden

theorem streamRaw_size {s : QAtomicType} (hs : s.width.isSome) {es : List (USize × Enc)}
    (hW : ∀ p ∈ es, Enc.WF s p.1 p.2) : (streamRaw s es).size = (es.map (·.1.toNat)).sum := by
  unfold streamRaw
  rw [foldl_append_size, List.map_map]
  congr 1
  exact List.map_congr_left fun p hp => raw_size_wf hs (hW p hp)

theorem streamNul_eq (es : List (USize × Enc)) :
    streamNul es = (es.map fun p => foRNuls p.1 p.2).foldl (· ++ ·) #[] := by
  unfold streamNul; rw [List.foldl_map]

theorem streamNul_size (es : List (USize × Enc)) : (streamNul es).size = (es.map (·.1.toNat)).sum := by
  rw [streamNul_eq, foldl_append_size, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => foRNuls_size p.1 p.2

/-- **`kscan` of a stream** (`kscanStream`, no segment marks) is `streamEnc`: the sources' words joined and cut to `t`,
their flags joined. Its fold result is the last joined word. -/
theorem kscan_stream {s t : QAtomicType} {w : Nat} (ht : t.width = some w) (hs : s.width.isSome) {n : USize}
    {es : List (USize × Enc)} (hW : ∀ p ∈ es, Enc.WF s p.1 p.2) (hl : 1 < es.length)
    (hn : (es.map (·.1.toNat)).sum = n.toNat) :
    kscan .first false s t n none es = .ok (streamEnc s t es,
      (streamRaw s es).back?.map fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) := by
  have hst : kscanStream .first es [] [] = true := by simp [kscanStream, hl]
  have hrf : kscanRefuses .first n es [] [] = false := by simp [kscanRefuses, Op.readsDivisor]
  have hcols : kscanCols .first s n es [] [] = .ok ([streamRaw s es], [streamNul es]) := by
    unfold kscanCols
    rw [mapM_raw_pairs hs hW]
    simp [hst, hn, streamRaw, streamNul, bind, Except.bind, pure, Except.pure]
  have hg : segAll n none = .ok (Array.replicate n.toNat 1) := rfl
  have hRs := streamRaw_size hs hW
  have hNs := streamNul_size es
  have hgg : ∀ i < n.toNat, (Array.replicate n.toNat (1 : UInt64))[i]?.getD 0 ≠ 0 := fun i hi => by simp [hi]
  unfold kscan
  simp only [hrf, Bool.false_eq_true, bind, Except.bind, hg, hcols, ↓reduceIte,
    foldlM_first (seed := streamRaw s es) hgg (hRs.trans hn), foldlM_first (seed := streamNul es) hgg (hNs.trans hn),
    chainAll_nil, pure, Except.pure, ht, List.map_nil, Op.nulFold, Option.elim, List.headD_cons, List.drop_succ_cons,
    List.drop_zero, List.any_cons, List.any_nil, Bool.or_false]
  rw [kscanStep_one (.inl hst)]
  rfl

/-- Row `k` of source `j` of a stream, one array per source (`f`) of `p.1` rows, is row `(rows before j) + k` of the
sources joined. -/
theorem joined_get {β : Type} (f : USize × Enc → Array β) {es : List (USize × Enc)}
    (hf : ∀ p ∈ es, (f p).size = p.1.toNat) {j k : Nat} (hj : j < es.length) (hk : k < es[j].1.toNat) :
    ((es.map f).foldl (· ++ ·) #[])[((es.take j).map (·.1.toNat)).sum + k]? = (f es[j])[k]? := by
  have h := foldl_append_get (es.map f) j k (by simpa using hj) (by simpa [hf _ (List.getElem_mem hj)] using hk)
  rw [List.map_take, List.map_map] at h
  rw [show ((es.take j).map (·.1.toNat)) = (List.map ((·.size) ∘ f) (List.take j es)) from
    List.map_congr_left fun p hp => (hf p (List.mem_of_mem_take hp)).symm]
  simpa using h

/-- A stream's null map reads the flag it was built from: row `i` is null in `nulMap`, or in none at all, exactly where
the flag word is set. -/
theorem bitAt_stream {ns : Array UInt64} {i : Nat} (hi : i < ns.size) :
    Column.bitAt (if ns.any (· != 0) then nulMap ns else .empty) i = (ns[i]?.getD 0 != 0) := by
  split
  · rw [nulMap, bitAt_packOf _ _ _ hi]
  · rename_i h
    rw [Bool.not_eq_true] at h
    rw [Array.any_eq_false] at h
    simp [bitAt_empty, Array.getElem?_eq_getElem hi, h i hi]

/-- **`kscan` of a stream closes**, nulls and all: its answer is `streamEnc`, valid and `Enc.WF` at `t`, wherever every
source is `Enc.WF` at `s` and their rows sum to `n`. -/
theorem kscan_stream_closed {s t : QAtomicType} {w : Nat} (ht : t.width = some w) (hs : s.width.isSome) {n : USize}
    {es : List (USize × Enc)} (hW : ∀ p ∈ es, Enc.WF s p.1 p.2) (hl : 1 < es.length)
    (hn : (es.map (·.1.toNat)).sum = n.toNat) :
    kscan .first false s t n none es = .ok (streamEnc s t es,
      (streamRaw s es).back?.map fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) ∧
    Enc.Valid n (streamEnc s t es) ∧ Enc.WF t n (streamEnc s t es) := by
  have hsz : n.toNat = ((streamRaw s es).map (cutBit t)).size := by
    rw [Array.size_map, streamRaw_size hs hW, hn]
  obtain ⟨hV, -, -, hwf⟩ := wordsFoR_nul (a := t) ((streamRaw s es).map (cutBit t)) (if (streamNul es).any (· != 0) then
    nulMap (streamNul es) else .empty) hsz
  refine ⟨kscan_stream ht hs hW hl hn, hV, hwf (by simp [ht]) fun hu i hi _ => ?_⟩
  simp only [Array.getElem_map, cutBit, hu, ↓reduceIte]
  exact UInt64.lt_iff_toNat_lt.2 (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide))

/-- A fold of `op` over the row `i` of columns `F q` is the fold over `r q`, where each column reads `r q` there. -/
theorem foldlM_row {α : Type} (op : Op) {i : Nat} {F : α → Array UInt64} {r : α → UInt64} (ps : List α)
    (hr : ∀ q ∈ ps, (F q)[i]?.getD 0 = r q) (c : UInt64) :
    (ps.map F).foldlM (fun a x => op.eval a (x[i]?.getD 0)) c = ps.foldlM (fun a q => op.eval a (r q)) c := by
  induction ps generalizing c with
  | nil => rfl
  | cons q ps ih =>
    simp only [List.map_cons, List.foldlM_cons, hr q (by simp)]
    cases op.eval c (r q) with
    | error m => rfl
    | ok c' => exact ih (fun q' hq' => hr q' (by simp [hq'])) c'

/-- A `wordsOpt` that answers is `wordsFoR`, and every non-null word differs from `z`. -/
theorem _root_.Rel.wordsOpt_ok {u : Bool} {z : Int64} {what : String} {ws : Array UInt64} {nul : ByteArray} {step : UInt64} {e : Enc}
    {wd : Array Nat} (h : wordsOpt what ws nul step u z wd = .ok e) : e = wordsFoR ws nul step u z wd ∧
      ∀ i (hi : i < ws.size), Column.bitAt nul i = false → ws[i] ≠ z.toUInt64 := by
  unfold wordsOpt at h
  split at h
  · cases h
  rename_i hf
  cases h
  refine ⟨rfl, fun i hi hb hm => ?_⟩
  have := Array.find?_eq_none.1 hf i (Array.mem_range.2 hi)
  simp [hb, hm, hi] at this

/-- **`kscan` of a map whose op orders null** (`Op.nulFold = some (b, fill)`) over sources one of which holds a null: the
answer is `wordsFoR` of the words `out` cut to `t` under the flag words `nl`, valid and `Enc.WF` at `t` (an `Opt t n`),
and row `i` is, with `p :: ps` the sources,
- word: `op` folded over the sources' words with a null read as `fill` (`rdFill`), then through `chain post`, `out[i]`;
- flag: `b` (`and`/`or`) folded over the sources' flags (`rdNul`), `nl[i]`, the answer's own flag (`foRNuls`) being
  whether it is set, but the forbidden word beside a null may read as one (`foRNuls_wordsFoR`); under `noMin` no
  row not null holds that word (the writer refuses it, `wordsOpt_ok`). -/
theorem kscan_nul_row {op b : Op} {fill : UInt64} (hnf : op.nulFold = some (b, fill)) {s t : QAtomicType} {w : Nat}
    (ht : t.width = some w) (hs : s.width.isSome) {n : USize} {es : List (USize × Enc)} {post : List (Op × UInt64)}
    {r : Enc × Option UInt64} {noMin : Bool} (hst : kscanStream op es [] post = false)
    (hW : ∀ p ∈ es, Enc.WF s p.1 p.2) (hn : ∃ p ∈ es, hasNul p.2 = true)
    (h : kscan op false s t n none es [] post false noMin = .ok r) :
    ∃ out nl : Array UInt64, out.size = n.toNat ∧ nl.size = n.toNat ∧ r.1 = wordsFoR (out.map (cutBit t)) (nulMap nl) 1 t.unsigned t.forbidden ∧
      Enc.Valid n r.1 ∧ Enc.WF t n r.1 ∧ ∃ p ps, es = p :: ps ∧ ∀ i < n.toNat,
        ((ps.map (·.2)).foldlM (fun a e => op.eval a (rdFill fill s n e i)) (rdFill fill s n p.2 i) >>= chain post) =
          .ok (out[i]?.getD 0) ∧
        (ps.map (·.2)).foldlM (fun a e => b.eval a (rdNul n e i)) (rdNul n p.2 i) = .ok (nl[i]?.getD 0) ∧
        ((nl[i]?.getD 0 = 0 → cutBit t (out[i]?.getD 0) ≠ t.forbidden.toUInt64 ∨ ∀ j < n.toNat, nl[j]?.getD 0 = 0) →
          (foRNuls n r.1)[i]? = some (if nl[i]?.getD 0 != 0 then 1 else 0)) ∧
        (noMin = true → nl[i]?.getD 0 = 0 → cutBit t (out[i]?.getD 0) ≠ t.forbidden.toUInt64) := by
  obtain ⟨e, v⟩ := r
  dsimp only
  unfold kscan at h
  by_cases hd : kscanRefuses op n es [] post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  have hg : segAll n none = .ok (Array.replicate n.toNat 1) := rfl
  have hgg : ∀ i < n.toNat, (Array.replicate n.toNat (1 : UInt64))[i]?.getD 0 ≠ 0 := fun i hi => by simp [hi]
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure, hg] at h
  split at h; · cases h
  rename_i cs hc
  obtain ⟨ws, ns⟩ := cs
  obtain ⟨hl, hsz, hcs, hns⟩ := kscanCols_fill hst hnf hn hc
  subst hcs hns
  cases es with
  | nil => simp at hn
  | cons p ps =>
  simp only [List.map_cons] at h
  split at h; · cases h
  rename_i out₀ hf
  split at h; · cases h
  rename_i out hp
  split at h; · cases h
  rename_i w' hw
  rw [ht] at hw; cases hw
  split at h; · cases h
  rename_i nl hnl
  obtain ⟨hpsz, hpc⟩ := chainAll_ok hp
  have hany : ((p :: ps).map fun p => foRNuls n p.2).any (fun x => x.any fun x => x != 0) = true := by
    obtain ⟨q, hq, hq'⟩ := hn
    have hqn := hl q hq
    have := hasNul_flags (hW q hq)
    rw [hqn, hq'] at this
    rw [List.any_eq_true]
    exact ⟨foRNuls n q.2, List.mem_map.2 ⟨q, hq, rfl⟩, by simpa [hqn] using this.symm⟩
  simp only [List.map_cons] at hany
  simp only [hany, if_true, List.map_id'] at h
  have h1 : ∀ cs ws, kscanStep op t none (p :: ps) [] post cs ws = 1 := fun _ _ =>
    kscanStep_one (.inr (by
      obtain ⟨q, hq, hq'⟩ := hn
      have ha : ((p :: ps).any fun p => hasNul p.2) = true := List.any_eq_true.2 ⟨q, hq, hq'⟩
      simp only [List.any_cons] at ha
      simp [nulFillOf, hnf, Option.filter, ha]))
  have h0 : ∀ k S, kscanFloor op s n none (p :: ps) [] post k S = #[] := fun _ _ => by
    have : op ≠ .mul := by rintro rfl; simp [Op.nulFold] at hnf
    unfold kscanFloor; split <;> simp_all
  simp only [h1, h0] at h
  have key : e = wordsFoR (out.map (cutBit t)) (nulMap nl) 1 t.unsigned t.forbidden ∧ (noMin = true → ∀ i (hi : i < (out.map (cutBit t)).size),
      Column.bitAt (nulMap nl) i = false → (out.map (cutBit t))[i] ≠ t.forbidden.toUInt64) := by
    cases noMin
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, nofun⟩
    · simp only [Functor.map, Except.map] at h
      split at h; · cases h
      rename_i e' he
      cases h
      obtain ⟨rfl, hm⟩ := wordsOpt_ok he
      exact ⟨rfl, fun _ => hm⟩
  obtain ⟨rfl, hm0⟩ := key
  simp only [hnf, Option.elim, List.headD_cons, List.drop_succ_cons, List.drop_zero, List.map_id'] at hnl
  simp only [List.map_id'] at hf
  obtain ⟨hos₀, hrow⟩ := foldlM_kscanRow _ _ _ _ _ _ hf
  have hos : out.size = n.toNat := hpsz.trans hos₀
  obtain ⟨hns, hnrow⟩ := foldlM_kscanRow _ _ _ _ _ _ hnl
  have hsz' : n.toNat = (out.map (cutBit t)).size := by simp [hos]
  obtain ⟨hV, -, -, hwf⟩ := wordsFoR_nul (a := t) (out.map (cutBit t)) (nulMap nl) hsz'
  refine ⟨out, nl, hos, hns, rfl, hV, hwf (by simp [ht]) fun hu i hi _ => ?_, p, ps, rfl, fun i hi => ?_⟩
  · simp only [Array.getElem_map, cutBit, hu, ↓reduceIte]
    exact UInt64.lt_iff_toNat_lt.2 (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide))
  have hgi : ¬(0 < i ∧ (Array.replicate n.toNat (1 : UInt64))[i]?.getD 0 = 0) := fun h => hgg i hi h.2
  have hpo : (p.2.raw s n).size = n.toNat := hsz p (by simp)
  have hrd : ∀ q ∈ p :: ps, (fillNul fill (foRNuls n q.2) (q.2.raw s n))[i]?.getD 0 = rdFill fill s n q.2 i := fun q hq => by
    rw [fillNul_get (by rw [hsz q hq]; exact hi)]; rfl
  have hbit : ∀ j < n.toNat, Column.bitAt (nulMap nl) j = (nl[j]?.getD 0 != 0) := fun j hj => by
    rw [nulMap, bitAt_packOf _ _ _ (by omega)]
  refine ⟨?_, ?_, ?_, fun hc h0 => ?_⟩
  rotate_right
  · have := hm0 hc i (by simpa [hos] using hi) (by rw [hbit i hi, h0]; rfl)
    simpa [Array.getElem?_eq_getElem (show i < out.size by omega)] using this
  · have := hrow i (by omega)
    simp only [hgi, if_false, Array.getElem?_eq_getElem (show i < out₀.size by omega), Option.getD_some] at this
    rw [hrd p (by simp), foldlM_row op (F := fun q => fillNul fill (foRNuls n q.2) (q.2.raw s n))
      (r := fun q => rdFill fill s n q.2 i) ps (fun q hq => hrd q (by simp [hq]))] at this
    rw [List.foldlM_map, this]
    simpa [bind, Except.bind, Array.getElem?_eq_getElem (show i < out₀.size by omega)] using hpc i (by omega)
  · have := hnrow i (by omega)
    simp only [hgi, if_false, Array.getElem?_eq_getElem (show i < nl.size by omega), Option.getD_some] at this ⊢
    rw [foldlM_row b (r := fun q => rdNul n q.2 i) ps (fun q _ => rfl)] at this
    rw [List.foldlM_map]; exact this
  · intro hm
    have hi' : i < nl.size := by omega
    rw [foRNuls_wordsFoR (a := t) _ _ hsz' i (by simpa [hos] using hi) fun hb => ?_, hbit i hi]
    refine (hm (by simpa [hbit i hi] using hb)).imp (fun hne => ?_) fun h0 j hj => ?_
    · simpa [Array.getElem?_eq_getElem (show i < out.size by omega)] using hne
    · rw [← hsz'] at hj; rw [hbit j hj, h0 j hj]; rfl

/-- **`kscan` of a map whose null flags fold with `and` (`max`) holds no null where one source holds none**: its row
is null only where every source's is (`kscan_nul_row`), so `max` against a plain column fills every null. -/
theorem kscan_and_plain {op : Op} {fill : UInt64} (hnf : op.nulFold = some (.and, fill)) {s t : QAtomicType}
    {w : Nat} (ht : t.width = some w) (hs : s.width.isSome) {n : USize} {es : List (USize × Enc)}
    {post : List (Op × UInt64)} {r : Enc × Option UInt64} (hst : kscanStream op es [] post = false)
    (hW : ∀ p ∈ es, Enc.WF s p.1 p.2) (hq : ∃ q ∈ es, q.1 = n ∧ hasNul q.2 = false)
    (h : kscan op false s t n none es [] post = .ok r) : hasNul r.1 = false := by
  by_cases hn : ∃ p ∈ es, hasNul p.2 = true
  case neg =>
    simp only [not_exists, not_and, Bool.not_eq_true] at hn
    exact (kscan_closed (fun h => absurd h (by rw [hst]; decide)) (.inr hn) h).2.2
  obtain ⟨out, nl, -, hns, -, -, hwf, p, ps, rfl, hrow⟩ := kscan_nul_row hnf ht hs hst hW hn h
  obtain ⟨q, hqm, hqn, hq0⟩ := hq
  -- an `and` fold from a `0` seed, or over a `0` anywhere, ends at `0`
  have key : ∀ (g : Enc → UInt64) (l : List Enc) (c : UInt64), (c = 0 ∨ ∃ e ∈ l, g e = 0) →
      l.foldlM (fun a e => Op.and.eval a (g e)) c = .ok 0 := fun g l => by
    induction l with
    | nil => rintro c (rfl | ⟨_, h, _⟩); · rfl
             · cases h
    | cons e l ih =>
      rintro c hc
      rw [List.foldlM_cons]
      refine ih _ ?_
      rcases hc with rfl | ⟨e', he', h0⟩
      · left; simp
      rcases List.mem_cons.1 he' with rfl | he'
      · left; simp [h0]
      · exact .inr ⟨e', he', h0⟩
  have hz : ∀ i < n.toNat, nl[i]?.getD 0 = 0 := fun i hi' => by
    have hq0' : rdNul n q.2 i = 0 := by simp [rdNul, foRNuls_plain (hqn ▸ hW q hqm) hq0 hi']
    refine Except.ok.inj ((hrow i hi').2.1.symm.trans (key (rdNul n · i) _ _ ?_))
    rcases List.mem_cons.1 hqm with rfl | hqm
    · exact .inl hq0'
    · exact .inr ⟨q.2, List.mem_map_of_mem hqm, hq0'⟩
  rw [hasNul_flags hwf, Array.any_eq_false]
  intro i hi
  have hi' : i < n.toNat := by simpa [foRNuls_size] using hi
  -- no row is flagged, so every word reads back, `Int64.minValue` included
  have h3 := (hrow i hi').2.2.1 fun _ => .inr hz
  rw [hz i hi', Array.getElem?_eq_getElem hi] at h3
  simp at h3
  simp [h3]

/-- **A stream's answer reads each source's rows, null included**: row `k` of source `j` is row `(rows before j) + k` of the
answer, read through `foROpt` as `none` where the source's flag (`foRNuls`) is set and as its raw word cut to `t` else;
the forbidden word reads so only where no source flags a row (`wordsFoR_nul`). -/
theorem kscan_stream_get {s t : QAtomicType} (hs : s.width.isSome) {n : USize}
    {es : List (USize × Enc)} (hW : ∀ p ∈ es, Enc.WF s p.1 p.2)
    (hn : (es.map (·.1.toNat)).sum = n.toNat) {j k : Nat} (hj : j < es.length) (hk : k < es[j].1.toNat)
    {md pk : ByteArray} (he : streamEnc s t es = .foR md pk)
    (hm : (foRNuls es[j].1 es[j].2)[k]?.getD 0 = 0 →
      cutBit t ((es[j].2.raw s es[j].1)[k]?.getD 0) ≠ t.forbidden.toUInt64 ∨ (streamNul es).any (· != 0) = false) :
    Column.foROpt md pk (Column.blockStarts md) (((es.take j).map (·.1.toNat)).sum + k) =
      if (foRNuls es[j].1 es[j].2)[k]?.getD 0 != 0 then none
      else some (cutBit t ((es[j].2.raw s es[j].1)[k]?.getD 0)) := by
  have hsz : n.toNat = ((streamRaw s es).map (cutBit t)).size := by
    rw [Array.size_map, streamRaw_size hs hW, hn]
  have hi : ((es.take j).map (·.1.toNat)).sum + k < n.toNat := by
    have h1 : ((es.map (·.1.toNat)).take j).sum + ((es.map (·.1.toNat)).drop j).sum = (es.map (·.1.toNat)).sum := by
      rw [← List.sum_append_nat, List.take_append_drop]
    rw [List.drop_eq_getElem_cons (by simpa using hj), List.sum_cons, List.getElem_map, ← List.map_take] at h1
    omega
  have hi' : ((es.take j).map (·.1.toNat)).sum + k < ((streamRaw s es).map (cutBit t)).size := hsz ▸ hi
  have e1: (streamNul es)[((es.take j).map (·.1.toNat)).sum + k]? = (foRNuls es[j].1 es[j].2)[k]? := by
    rw [streamNul_eq]; exact joined_get (fun p => foRNuls p.1 p.2) (fun p _ => foRNuls_size _ _) hj hk
  have e2 : (streamRaw s es)[((es.take j).map (·.1.toNat)).sum + k]? = (es[j].2.raw s es[j].1)[k]? :=
    joined_get (fun p => p.2.raw s p.1) (fun p hp => raw_size_wf hs (hW p hp)) hj hk
  have hr : ((es.take j).map (·.1.toNat)).sum + k < (streamRaw s es).size := by simpa using hi'
  have hnn : ((es.take j).map (·.1.toNat)).sum + k < (streamNul es).size := by rw [streamNul_size, hn]; exact hi
  have e3 : (streamRaw s es)[((es.take j).map (·.1.toNat)).sum + k] = (es[j].2.raw s es[j].1)[k]?.getD 0 := by
    rw [← e2, Array.getElem?_eq_getElem hr]; rfl
  have h := (wordsFoR_nul (a := t) ((streamRaw s es).map (cutBit t)) (if (streamNul es).any (· != 0) then
    nulMap (streamNul es) else .empty) hsz).2.2.1 md pk he _ hi' fun hb => by
      rw [bitAt_stream hnn, e1] at hb
      refine (hm (by simpa using hb)).imp (fun hne => by rwa [Array.getElem_map, e3]) fun h0 _ _ => ?_
      rw [if_neg (by rw [h0]; decide), bitAt_empty]
  rw [h, bitAt_stream hnn, e1]
  simp only [Array.getElem_map, e3]

/-- **`kscatter` closes**: its answer holds `n` words, read back by `raw .i64`, valid and `Enc.WF` at every fixed-width
type but the boolean. -/
theorem kscatter_closed {a : QAtomicType} {op : Op} {m n : USize} {ix e o : Enc} {fill : UInt64}
    (h : kscatter op m ix e n fill a = .ok o) :
    Enc.Valid n o ∧ (raw .i64 n o).size = n.toNat ∧ ∀ {t : QAtomicType}, t.width.isSome → t ≠ .u1 → Enc.WF t n o := by
  unfold kscatter at h
  split at h; · cases h
  simp only [bind, Except.bind] at h
  -- every `split` either refutes an error branch or cases the `op` match, whose branches both go on
  repeat' (split at h <;> try (cases h; done))
  all_goals
    change Except.ok (wordsFoR _ _ 1 a.unsigned a.forbidden) = _ at h
    simp only [Except.ok.injEq] at h
    subst h
    have hs := (scatterWords_size ‹scatterWords _ _ _ _ _ = .ok _›).symm
    exact ⟨(wordsFoR_nul (a := a) _ _ hs).1, (wordsFoR_nul (a := a) _ _ hs).2.1,
      fun ht hu => (wordsFoR_nul (a := a) _ _ hs).2.2.2 ht fun h1 => absurd h1 hu⟩

/-- **`kscatter` answers a `foR` column**, whatever it is called with: its last line is `wordsFoR` of the cells. -/
theorem kscatter_foR {a : QAtomicType} {op : Op} {m n : USize} {ix e o : Enc} {fill : UInt64}
    (h : kscatter op m ix e n fill a = .ok o) : ∃ md pk, o = .foR md pk := by
  unfold kscatter at h
  split at h; · cases h
  simp only [bind, Except.bind] at h
  repeat' (split at h <;> try (cases h; done))
  all_goals
    change Except.ok (wordsFoR _ _ 1 a.unsigned a.forbidden) = _ at h
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨_, _, rfl⟩

/-- **`kgather` answers a `foR` column**, whatever it is called with: its last line is `wordsFoR` of the gathered words. -/
theorem kgather_foR {a : QAtomicType} {m n : USize} {ix e o : Enc} (h : kgather m ix n e a = .ok o) : ∃ md pk, o = .foR md pk := by
  unfold kgather at h
  simp only [bind, Except.bind] at h
  repeat' (split at h <;> try (cases h; done))
  all_goals
    change Except.ok (wordsFoR _ _ 1 a.unsigned a.forbidden) = _ at h
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨_, _, rfl⟩

/-- A `kscatter` answer holds a null only where `e` does: with no null in `e` it is `wordsFoR` of its words alone. -/
theorem kscatter_plain {a : QAtomicType} {op : Op} {m n : USize} {ix e o : Enc} {fill : UInt64}
    (h : kscatter op m ix e n fill a = .ok o) (hN : hasNul e = false) : hasNul o = false := by
  unfold kscatter at h
  split at h; · cases h
  simp only [hN, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try (cases h; done))
  all_goals
    change Except.ok (wordsFoR _ _ 1 a.unsigned a.forbidden) = _ at h
    simp only [Except.ok.injEq] at h
    subst h
    exact hasNul_wordsFoR (a := a) _

/-- **`kgather` closes**: its answer holds `m` words, valid and `Enc.WF` at every fixed-width type but the boolean. -/
theorem kgather_closed {a : QAtomicType} {m n : USize} {ix e o : Enc} (h : kgather m ix n e a = .ok o) :
    Enc.Valid m o ∧ (raw .i64 m o).size = m.toNat ∧ ∀ {t : QAtomicType}, t.width.isSome → t ≠ .u1 → Enc.WF t m o := by
  obtain ⟨hs, -, -, rfl⟩ := raw_kgather m ix n e o h
  have hm : m.toNat = (Array.map (fun i => (raw .i64 n e)[i.toNat]?.getD 0) (raw .i64 m ix)).size := by
    rw [Array.size_map, hs]
  exact ⟨(wordsFoR_nul (a := a) _ _ hm).1, (wordsFoR_nul (a := a) _ _ hm).2.1,
    fun ht hu => (wordsFoR_nul (a := a) _ _ hm).2.2.2 ht fun h1 => absurd h1 hu⟩

end Rel.Verify

/-! The columns the dense and boolean builders write are well formed and hold no null. -/

namespace Rel

/-- `encodeAt lg` records `lg` in its metadata: `foRMeta_reads` at the block widths `planBlock_bounds` caps
    at 64, the step `Verify.foRWF_encode` takes inside its proof. -/
theorem lgAt_encodeAt (lg : Nat) (hlg : lg < 2 ^ 64) (width : USize) (hw : width.toNat ≤ 8) (x : ByteArray) :
    Column.lgAt (Kernel.Coc.encodeAt lg 1 width x).1 = lg := by
  have hKp : 0 < 2 ^ lg := Nat.two_pow_pos lg
  simp only [Kernel.Coc.encodeAt, Nat.one_shiftLeft]
  generalize width.toNat = w at hw ⊢
  generalize x.size / w = n
  refine (Verify.foRMeta_reads lg hlg _ n _ _ fun b h => ?_).2.1
  simp only [Array.size_map, Array.size_range] at h
  simp only [Array.getElem_map, Array.getElem_range]
  exact Nat.lt_of_le_of_lt (Verify.planBlock_bounds lg 1 w n x b false Int64.minValue (Verify.mul_lt_of_lt_cdiv hKp h)).2.1 (by decide)

/-- `encode`'s metadata passes `Enc.WF`'s `lgOk`: it is `encodeAt` at `Column.lgEnc`. -/
theorem lgOk_encode (width : USize) (hw : width.toNat ≤ 8) (x : ByteArray) :
    Column.lgOk (Kernel.Coc.encodeAt Column.lgEnc 1 width x).1 = true := by
  rw [Column.lgOk, lgAt_encodeAt _ (by decide) _ hw]; rfl

/-- A dense payload `b` of `n` elements of a fixed-width type `t` other than `u1`, `w` bytes each, Frame-of-Reference
    encoded at `w` is well formed at `n`: every such column the runtime builds (`Arr.ofBytes`), which `decide` cannot
    evaluate through `Coc.encode`. -/
theorem foRBytes_wf (t : QAtomicType) (hu : t ≠ .u1 ∧ t.width.isSome) (b : ByteArray) {n : USize}
    (hn : b.size = t.width.getD 0 * n.toNat) : Enc.WF t n (Kernel.Coc.encode (t.width.getD 0).toUSize b) := by
  have hw : 0 < t.width.getD 0 ∧ t.width.getD 0 ≤ 8 := by cases t <;> simp [QAtomicType.width] at hu ⊢
  simp only [Kernel.Coc.encode]
  have h := Verify.nblk_encode Column.lgEnc (by decide) _ hw.1 hw.2 b (nul := .empty)
  rw [hn, Nat.mul_div_cancel_left _ hw.1] at h
  have hk : n.toNat ≤ Column.blk (Kernel.Coc.encodeAt Column.lgEnc 1 (t.width.getD 0).toUSize b).1 *
      Column.nblk (Kernel.Coc.encodeAt Column.lgEnc 1 (t.width.getD 0).toUSize b).1 := by
    rw [h.1, h.2.1]; simp only [Column.lgEnc, Nat.reducePow]; omega
  have hl := lgOk_encode (t.width.getD 0).toUSize (by
    rw [USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hw.2 (Nat.lt_of_lt_of_le (by decide) USize.le_size))]; exact hw.2) b
  have hN : ∀ c < Column.nblk (Kernel.Coc.encodeAt Column.lgEnc 1 (t.width.getD 0).toUSize b).1,
      Column.nulAt (Kernel.Coc.encodeAt Column.lgEnc 1 (t.width.getD 0).toUSize b).1 c = false :=
    Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) _ hw.1 hw.2 b
  have hS : Column.stepOk (Kernel.Coc.encodeAt Column.lgEnc 1 (t.width.getD 0).toUSize b).1 = true := by
    unfold Column.stepOk; rw [h.2.2.2]; decide
  cases t <;> simp only [Enc.WF] <;> first
    | exact absurd rfl hu.1 | exact absurd hu.2 (by decide)
    | exact ⟨rfl, fun h => absurd h (by decide), hk, hl, fun c hc h => absurd ((hN c hc).symm.trans h) Bool.false_ne_true, hS⟩

/-- A dense payload encoded at `w` bytes holds no null: the encoder flags no block without a null bitmap. Stated on
    `encode` itself, so a caller at a literal width unifies it without evaluating the encoder. -/
theorem encode_plain (w : Nat) (hw : 0 < w ∧ w ≤ 8) (b : ByteArray) :
    Kernel.hasNul (Kernel.Coc.encode w.toUSize b) = false :=
  Kernel.hasNul_foR_false.2 (Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) w hw.1 hw.2 b)

/-- The `n` booleans `p` as 0/1 bytes encoded at width 1 are a well formed boolean column of `n` rows: each element
    `0` or `1` (`foRBits_bools`), its blocks covering `n`, its `lg` the encoder's. -/
theorem wf_bools {n : USize} (p : Nat → Bool) :
    Enc.WF .u1 n (Kernel.Coc.encode (USize.ofNat32 1 (by decide)) (Column.packIds 8 n.toNat fun i => (p i).toNat)) := by
  show Enc.WF .u1 n (.foR (Kernel.Coc.bools n.toNat p).1 (Kernel.Coc.bools n.toNat p).2)
  have h1 : USize.ofNat32 1 (by decide) = (1 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp)
  obtain ⟨hs, -⟩ := Verify.packIds_bytes 1 n.toNat (fun i => (p i).toNat) (by decide) (by decide)
  simp only [Nat.mul_one] at hs
  obtain ⟨hn, hk, -, hst⟩ := Verify.nblk_encode Column.lgEnc (by decide) 1 (by decide) (by decide)
    (Column.packIds 8 n.toNat fun i => (p i).toNat)
  refine ⟨rfl, fun _ i hi v hv => ?_, ?_, ?_, ?_, ?_⟩
  · rw [(foRBits_bools (md := (Kernel.Coc.bools n.toNat p).1) (pk := (Kernel.Coc.bools n.toNat p).2) _ _ rfl hi).1] at hv; obtain rfl := Option.some.inj hv; cases p i <;> decide
  · rw [show Kernel.Coc.bools n.toNat p = _ from congrArg (fun w => Kernel.Coc.encodeAt Column.lgEnc 1 w _) h1, hn, hk, hs]
    simp only [Nat.div_one, Nat.one_mul, Column.lgEnc, Nat.reducePow]; omega
  · rw [Kernel.Coc.bools, Column.lgOk, lgAt_encodeAt Column.lgEnc (by decide) (USize.ofNat32 1 (by decide)) (by simp)]; rfl
  · rw [show Kernel.Coc.bools n.toNat p = _ from congrArg (fun w => Kernel.Coc.encodeAt Column.lgEnc 1 w _) h1]
    exact fun b hb h => absurd ((Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) 1 (by decide) (by decide) _ b
      hb).symm.trans h) Bool.false_ne_true
  · rw [show Kernel.Coc.bools n.toNat p = _ from congrArg (fun w => Kernel.Coc.encodeAt Column.lgEnc 1 w _) h1,
      Column.stepOk, hst]; decide

/-- `wf_bools`'s column holds no null: it passes the encoder no null bitmap. -/
theorem bools_plain (n : USize) (p : Nat → Bool) :
    Kernel.hasNul (Kernel.Coc.encode (USize.ofNat32 1 (by decide)) (Column.packIds 8 n.toNat fun i => (p i).toNat)) =
      false := by
  show Kernel.hasNul (.foR (Kernel.Coc.bools n.toNat p).1 (Kernel.Coc.bools n.toNat p).2) = false
  have h1 : USize.ofNat32 1 (by decide) = (1 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp)
  rw [show Kernel.Coc.bools n.toNat p = _ from congrArg (fun w => Kernel.Coc.encodeAt Column.lgEnc 1 w _) h1]
  exact Kernel.hasNul_foR_false.2 (Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) 1 (by decide) (by decide) _)

/-- `foRBits` with no hoisted table reads the start `blockStarts` holds (`blockStarts_get`), so
    `Column.get`'s `#[]` and the kernels' table are one decode. -/
theorem foRBits_starts (md pk : ByteArray) (i : Nat) :
    Column.foRBits md pk #[] i = Column.foRBits md pk (Column.blockStarts md) i := by
  have hs : (Column.blockStarts md).size = Column.nblk md + 1 := (Verify.blockStarts_fold md (Column.nblk md)).2.1
  unfold Column.foRBits
  by_cases h : i / Column.blk md ≤ Column.nblk md
  · simp [Verify.blockStarts_get md h]
  · simp [Array.getElem?_eq_none (show (Column.blockStarts md).size ≤ i / Column.blk md by omega)]

/-- Under `Enc.WF`, a boolean payload's element `j` that is no null is bit `j` of the bitmap `boolBits` reads: such a
    `u1` `foR` element is `0` or `1`, so its low bit, which `bitsOfFoR` keeps, is whether it is nonzero. -/
theorem get_boolBits {n : USize} {e : Enc} (hw : Enc.WF .u1 n e) {b : ByteArray}
    (ht : Kernel.boolBits .u1 n e = some b) {j : Nat} (hj : j < n.toNat)
    (hnn : ∀ md pk, e = .foR md pk → Column.foRNul md pk (Column.blockStarts md) j = false) :
    Enc.get .u1 n e j = some (.u1 (Column.bitAt b j)) := by
  revert ht hw hnn
  cases e <;> simp only [Kernel.boolBits, Enc.WF, reduceCtorEq, false_implies, true_implies, implies_true, Option.some.injEq]
  · rename_i md pk
    rintro ⟨-, hl, hn, -⟩ rfl hnn
    have h2 := hl j hj (Column.foRBits md pk (Column.blockStarts md) j) (by simp [Column.foROpt, hnn md pk rfl])
    have hb : j < Column.blk md * Column.nblk md := Nat.lt_of_lt_of_le hj hn
    simp only [Enc.get, if_pos hj, QAtomicType.width, Kernel.bitsOfFoR, Verify.bitAt_packOf _ _ _ hj,
      foRBits_starts, decide_eq_true hb, Bool.true_and]
    generalize Column.foRBits md pk (Column.blockStarts md) j = v at h2
    rcases (show v.toNat = 0 ∨ v.toNat = 1 by omega) with h | h
    · obtain rfl : v = 0 := UInt64.toNat_inj.1 h; rfl
    · obtain rfl : v = 1 := UInt64.toNat_inj.1 h; rfl

/-- **A boolean writer's column reads as its bitmap**: `boolBits` of `wf_bools`' column of a `packOf n f`'s bits is
    that `packOf`. Every writer's bitmap body (`member*Bitmap`) is a `packOf`, so this one read serves them all, and
    `get_boolBits` then reads the column's elements off the bitmap's `*_bitAt` lemma. -/
theorem boolBits_bools {n : USize} (f : Nat → Bool) :
    Kernel.boolBits .u1 n (Kernel.Coc.encode (USize.ofNat32 1 (by decide))
      (Column.packIds 8 n.toNat fun i => (Column.bitAt (Kernel.packOf n.toNat f) i).toNat)) =
      some (Kernel.packOf n.toNat f) := by
  show Kernel.boolBits .u1 n (.foR (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).1
    (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).2) = _
  have hb : n.toNat ≤ Column.blk (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).1 *
      Column.nblk (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).1 :=
    (wf_bools (n := n) (Column.bitAt (Kernel.packOf n.toNat f))).2.2.1
  have hf : ∀ i < n.toNat, Column.bitAt (Kernel.packOf n.toNat f) i = f i := fun i hi => Verify.bitAt_packOf _ _ _ hi
  have hr := fun i (hi : i < n.toNat) => foRBits_bools _ (Column.bitAt (Kernel.packOf n.toNat f))
    (md := (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).1)
    (pk := (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).2) rfl hi
  generalize Column.bitAt (Kernel.packOf n.toNat f) = P at hb hf hr ⊢
  simp only [Kernel.boolBits, Kernel.bitsOfFoR, Option.some.injEq]
  -- `packOf` reads `f` only below `n`, where the column's element is `f`'s bit
  have e : ∀ g : Nat → Bool, Kernel.packOf n.toNat g = Kernel.packOf n.toNat fun i => decide (i < n.toNat) && g i :=
    fun g => by simp only [Kernel.packOf, Bool.and_self_left]
  rw [e, e f]; congr 1; funext i
  by_cases hi : i < n.toNat
  · simp only [hi, decide_true, Bool.true_and, (hr i hi).2, hf i hi, decide_eq_true (Nat.lt_of_lt_of_le hi hb)]
    cases f i <;> decide
  · simp [hi]

/-- **A boolean writer's column, bit by bit**: below `n`, the bitmap `boolBits` reads off `wf_bools`' column of `n`
    rows is the predicate it encodes (`foRBits_bools`). Every writer's `*_bitAt` lemma states its predicate; this
    composes. -/
theorem bitAt_bools {n : USize} (p : Nat → Bool) {b : ByteArray}
    (ht : Kernel.boolBits .u1 n (Kernel.Coc.encode (USize.ofNat32 1 (by decide))
      (Column.packIds 8 n.toNat fun i => (p i).toNat)) = some b) {i : Nat} (hi : i < n.toNat) :
    Column.bitAt b i = p i := by
  have hb : n.toNat ≤ Column.blk (Kernel.Coc.bools n.toNat p).1 * Column.nblk (Kernel.Coc.bools n.toNat p).1 :=
    (wf_bools (n := n) p).2.2.1
  obtain rfl : Kernel.bitsOfFoR (Kernel.Coc.bools n.toNat p).1 (Kernel.Coc.bools n.toNat p).2 n = b :=
    Option.some.inj ht
  simp only [Kernel.bitsOfFoR, Verify.bitAt_packOf _ _ _ hi,
    (foRBits_bools (md := (Kernel.Coc.bools n.toNat p).1) (pk := (Kernel.Coc.bools n.toNat p).2) _ _ rfl hi).2,
    Nat.lt_of_lt_of_le hi hb, decide_true, Bool.true_and]
  cases p i <;> decide

/-- **A boolean column, read back**: element `j < n` of `wf_bools`' column of `p` is `p j` (`get_boolBits`,
    `bitAt_bools`). -/
theorem get_bools {n : USize} (p : Nat → Bool) {j : Nat} (hj : j < n.toNat) :
    Enc.get .u1 n (Kernel.Coc.encode (USize.ofNat32 1 (by decide)) (Column.packIds 8 n.toNat fun i => (p i).toNat)) j =
      some (.u1 (p j)) := by
  refine (get_boolBits (wf_bools p) rfl hj fun md pk he => ?_).trans (by rw [bitAt_bools p rfl hj])
  have ho := (foRBits_bools _ p he hj).1
  unfold Column.foROpt at ho; split at ho; · cases ho
  rename_i hf; simpa using hf

theorem Enc.blank_WF (t : QAtomicType) (n : USize) (h : t.width.isSome = true := by first | decide | assumption) :
    Enc.WF t n (Enc.blank t n) := by
  cases t
  case u1 => exact wf_bools fun _ => false
  case general => simp [QAtomicType.width] at h
  -- every fixed-width type: `blank` is `ofBytes` of `n` zero elements
  all_goals exact foRBytes_wf _ (by decide) _ ((Array.size_replicate).trans (Nat.mul_comm _ _))

theorem Enc.blank_plain (t : QAtomicType) (n : USize) (h : t.width.isSome = true := by first | decide | assumption) :
    Kernel.hasNul (Enc.blank t n) = false := by
  cases t
  case u1 => exact bools_plain n fun _ => false
  case general => simp [QAtomicType.width] at h
  all_goals (simp only [Enc.blank, QAtomicType.width]; exact encode_plain _ (by decide) _)

section
open Kernel Verify

/-- `foRNul` with no hoisted table reads the starts `blockStarts` holds, as `foRBits_starts`. -/
theorem foRNul_starts (md pk : ByteArray) (i : Nat) :
    Column.foRNul md pk #[] i = Column.foRNul md pk (Column.blockStarts md) i := by
  have hs : (Column.blockStarts md).size = Column.nblk md + 1 := (Verify.blockStarts_fold md (Column.nblk md)).2.1
  unfold Column.foRNul
  by_cases h : i / Column.blk md ≤ Column.nblk md
  · simp [Verify.blockStarts_get md h]
  · simp [Array.getElem?_eq_none (show (Column.blockStarts md).size ≤ i / Column.blk md by omega)]

/-- Word `k` of a column decoded at 8 bytes is its raw 64-bit word, in either form. -/
theorem bitsAt_decode {e : Enc} {m : USize} {k : Nat} (hk : k < m.toNat) :
    Column.bitsAt (Coc.decode (USize.ofNat32 8 (by decide)) e m) (8 * k) 8 = (Enc.raw .i64 m e)[k]?.getD 0 := by
  have h8 : (USize.ofNat32 8 (by decide)).toNat = 8 := rfl
  cases e with
  | foR md pk =>
    simp only [Coc.decode, Coc.elems, h8]
    obtain ⟨-, -, hg⟩ := foldl_pushBits (fun v => v) 8 (by decide)
      ((List.range m.toNat).map (Column.foRBits md pk (Column.blockStarts md))) .empty
    have := hg k (by simp [hk])
    simp only [ByteArray.size_empty, Nat.zero_add] at this
    rw [this, raw_foR .i64 8 rfl (by decide)]
    simp [hk]
  | pos =>
    simp only [Coc.decode, h8]
    obtain ⟨-, -, hg⟩ := foldl_pushBits (fun v => v) 8 (by decide) ((List.range m.toNat).map Nat.toUInt64) .empty
    have := hg k (by simp [hk])
    simp only [ByteArray.size_empty, Nat.zero_add] at this
    have h64 : k < 2 ^ 64 := by
      have := USize.toNat_lt_two_pow_numBits m
      rcases System.Platform.numBits_eq with h | h <;> rw [h] at this <;> omega
    rw [this]
    simp [Enc.raw, hk, Nat.mod_eq_of_lt h64]

/-- A flag word of `foRNuls` is `0` or `1`. -/
theorem foRNuls_bit (m : USize) (e : Enc) {i : Nat} (hi : i < m.toNat) :
    (foRNuls m e)[i]? = some (if (foRNuls m e)[i]?.getD 0 != 0 then 1 else 0) := by
  cases e <;> simp only [foRNuls, Array.getElem?_map, Array.getElem?_range, Array.getElem?_replicate, hi, if_true,
    Option.map_some, Option.getD_some] <;> (try split) <;> simp_all

/-- A kernel's answer reads back its word at each row its null bitmap leaves unflagged, but the forbidden word
beside a null may read as one (`wordsFoR_nul`); a flagged row's raw word is its block's base, not `ws[k]`. -/
theorem raw_wordsFoR_of_bit (a : QAtomicType) (ws : Array UInt64) (nul : ByteArray) {m : USize} (hws : ws.size = m.toNat) (k : Nat)
    (hk : k < ws.size) (hnk : Column.bitAt nul k = false)
    (hm : ws[k] ≠ a.forbidden.toUInt64 ∨ ∀ j < ws.size, Column.bitAt nul j = false) (step : UInt64 := 1)
    (hS : StepFits ws nul step a.unsigned := by exact .inl rfl) (wd : Array Nat := #[]) :
    (Enc.raw .i64 m (wordsFoR ws nul step a.unsigned a.forbidden wd))[k]? = some ws[k] := by
  obtain ⟨md, pk, hE⟩ : ∃ md pk, wordsFoR ws nul step a.unsigned a.forbidden wd = .foR md pk := ⟨_, _, rfl⟩
  have h := (wordsFoR_nul (a := a) ws nul hws.symm step hS wd).2.2.1 md pk hE k hk fun _ => hm
  rw [hnk, if_neg Bool.false_ne_true] at h
  unfold Column.foROpt at h; split at h; · cases h
  rw [hE, raw_foR .i64 8 rfl (by decide)]
  simp only [Array.getElem?_map, Array.getElem?_range, show k < m.toNat by omega, if_true, Option.map_some,
    Nat.reduceMul, Option.some.inj h, ofNat_toNat_mod64]

/-- Encoding words that avoid the forbidden word off null rows preserves `Enc.NoMin`. -/
theorem wordsFoR_noMin {t : QAtomicType} (ws : Array UInt64) (nul : ByteArray) {n : USize} (hn : n.toNat = ws.size)
    (h : ∀ i (hi : i < ws.size), Column.bitAt nul i = false → ws[i] ≠ t.forbidden.toUInt64) (step : UInt64 := 1)
    (hS : StepFits ws nul step t.unsigned := by exact .inl rfl) (wd : Array Nat := #[]) :
    Enc.NoMin t n (wordsFoR ws nul step t.unsigned t.forbidden wd) := by
  intro i hi h0 hr
  have hi' : i < ws.size := by omega
  have hf := foRNuls_wordsFoR (a := t) ws nul hn i hi' (fun hb => .inl (h i hi' hb)) step hS wd
  rw [h0] at hf
  have hb : Column.bitAt nul i = false := by cases hb : Column.bitAt nul i <;> simp_all
  rw [raw_wordsFoR_of_bit (a := t) ws nul hn.symm i hi' hb (.inl (h i hi' hb)) step hS wd] at hr
  exact h i hi' hb (Option.some.inj hr)

/-- **A checked `kscan`** (`noMin`) answers what the unchecked call answers, and holds `Enc.NoMin`. -/
theorem kscan_noMin {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (h : kscan op rev s t n seg es pre post false true = .ok r) :
    kscan op rev s t n seg es pre post = .ok r ∧ Enc.NoMin t n r.1 := by
  unfold kscan at h ⊢
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h ⊢
  split at h; · cases h
  split at h; · cases h
  rename_i cs hc
  split at h; · cases h
  split at h; · cases h
  rename_i out₀ hf
  split at h; · cases h
  rename_i out hp
  have hos := (chainAll_ok hp).1.trans (foldlM_kscanRow _ _ _ _ _ _ hf).1
  split at h; · cases h
  split at h; · cases h
  have hW : n.toNat = (Array.map (fun v => if t = .u1 then v % 2 else v) (if rev = true then out.reverse else out)).size := by
    rw [Array.size_map]; split <;> simp [hos]
  simp only [Functor.map, Except.map] at h
  split at h; · cases h
  rename_i e he
  cases h
  obtain ⟨rfl, hm⟩ := wordsOpt_ok he
  exact ⟨rfl, wordsFoR_noMin _ _ hW hm _ (kscanStep_fits hc _ _) _⟩

/-- `kscan .null` with no segment writes each row's null flag: its boolean answer is `foRNuls`. -/
theorem kscan_null_raw {s : QAtomicType} {n : USize} {e : Enc} {r : Enc × Option UInt64}
    (h : kscan .null false s .u1 n none [(n, e)] = .ok r) : r.1.raw .u1 n = foRNuls n e := by
  obtain ⟨g, hg, -, c', cs', ⟨e₀, es₀, ws', he, hm, hc⟩, out₀, out, hos₀, hp, hv, -, hrow⟩ :=
    raw_kscanChain .null false s .u1 1 rfl n none [(n, e)] [] [] r (by simp [kscanStream]) (.inl rfl) h
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨w', rfl⟩ : ∃ w', ws' = [w'] := by
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at hm
    repeat' split at hm
    all_goals simp_all
    all_goals exact ⟨_, hm.symm⟩
  simp only [if_true, List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [segAll, Except.ok.injEq] at hg
  subst hg
  have hout : out = out₀ := by
    rw [chainAll_nil] at hp
    exact (Except.ok.inj hp).symm
  subst hout
  simp only [Bool.false_eq_true, if_false, if_true, List.map_nil, List.foldlM_nil, pure, Except.pure] at hv hrow
  rw [hv]
  apply Array.ext (by simp [hos₀, foRNuls_size])
  intro i hi hi₂
  simp only [Array.size_map] at hi
  have hr := Except.ok.inj (hrow i hi)
  have hb := foRNuls_bit n e (show i < n.toNat by omega)
  simp only [Array.getElem?_replicate, show i < n.toNat by omega, if_true, Option.getD_some,
    show (1 : UInt64) ≠ 0 by decide, and_false, if_false, Array.getElem?_eq_getElem hi₂] at hr hb
  simp only [Array.getElem_map, ← hr]
  rw [Option.some.inj hb]; split <;> decide

/-- `kscan .null` of one column with no segment never refuses: no column is folded in, so each row reads only the carry
or the seed (the column's flags), and every form holds `n` raw words at `i64`. -/
theorem kscan_null_ok (n : USize) (e : Enc) : ∃ r, kscan .null false .i64 .u1 n none [(n, e)] = .ok r := by
  have hraw : rawAll .i64 n e = .ok (e.raw .i64 n) := by
    unfold rawAll; rw [if_pos]; cases e <;> simp [Enc.raw, QAtomicType.width]
  have hf : ∀ (op : Op) (g s : Array UInt64) (l : List Nat) (o : Array UInt64),
      ∃ r, l.foldlM (kscanRow op g s []) o = .ok r := by
    intro op g s l
    induction l with
    | nil => exact fun o => ⟨o, rfl⟩
    | cons i l ih => intro o; simpa [kscanRow, List.foldlM_cons, bind, Except.bind, pure, Except.pure, Functor.map,
        Except.map] using ih _
  obtain ⟨a, ha⟩ := hf .null (Array.replicate n.toNat 1) (foRNuls n e) (List.range n.toNat) #[]
  obtain ⟨b, hb⟩ := hf .first (Array.replicate n.toNat 1) #[] (List.range n.toNat) #[]
  simp [kscan, kscanRefuses, kscanCols, kscanStream, nulFillOf, hraw, chainAll_nil, segAll, Op.readsDivisor,
    Op.nulFold, bind, Except.bind, pure, Except.pure, ha, hb, QAtomicType.width]

/-- **The fill of a boolean column from its own `1`s is `0` only where the column is**: `kscan .first` with `seg := m`
and `es := [(n, m)]` carries the previous row where `m` is `0` and reads `m`'s `1` elsewhere, so a last row of `0`, or
no row, leaves every row of `m` at `0`. The one-kernel test that a boolean column is all `0`. -/
theorem kscan_fill_zero {n : USize} {m : Enc} {r : Enc × Option UInt64}
    (h : kscan .first false .u1 .u1 n (some m) [(n, m)] = .ok r) (h0 : r.2 = none ∨ r.2 = some 0) (i : Nat) :
    (m.raw .u1 n)[i]?.getD 0 = 0 := by
  obtain ⟨g, hg, -, c', cs', ⟨e₀, es₀, ws', he, hm, hc⟩, out₀, out, hos₀, hp, -, hr2, hrow⟩ :=
    raw_kscanChain .first false .u1 .u1 _ rfl n (some m) [(n, m)] [] [] r (by simp [kscanStream]) (.inl rfl) h
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [segAll, rawAll] at hg
  split at hg
  · rename_i hgs
    cases hg
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, rawAll, hgs, if_true, chainAll_nil,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    simp only [if_neg (by decide : Op.first ≠ .null), List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [chainAll_nil] at hp
    cases hp
    simp only [Bool.false_eq_true, if_false, List.map_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq]
      at hrow
    have hb : ∀ j : Nat, (m.raw .u1 n)[j]?.getD 0 < 2 := by
      intro j
      cases m <;> simp only [Enc.raw] <;> try simp
      simp only [Array.getElem?_range]
      split <;> simp [UInt64.lt_iff_toNat_lt] <;> omega
    have key : ∀ k (hk : k < out₀.size), out₀[k] < 2 ∧ (out₀[k] = 0 → ∀ j ≤ k, (m.raw .u1 n)[j]?.getD 0 = 0) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hr := hrow 0 hk
        simp only [Nat.lt_irrefl, false_and, if_false] at hr
        rw [← hr]
        exact ⟨hb 0, fun h0 j hj => by rw [Nat.le_zero.1 hj]; exact h0⟩
      | succ k ih =>
        intro hk
        have hr := hrow (k + 1) hk
        obtain ⟨ihb, ihz⟩ := ih (by omega)
        simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel,
          Array.getElem?_eq_getElem (show k < out₀.size by omega), Option.getD_some] at hr
        split at hr
        · rename_i hz
          rw [← hr]
          refine ⟨ihb, fun h0 j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · exact ihz h0 j (by omega)
          · exact hz
        · rename_i hz
          rw [← hr]
          exact ⟨hb (k + 1), fun h0 => absurd h0 hz⟩
    rcases Nat.lt_or_ge i n.toNat with hi | hi
    · have hpos : 0 < out₀.size := by omega
      have hl := key (out₀.size - 1) (by omega)
      have hlast : out₀[out₀.size - 1] = 0 := by
        rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at hr2
        rcases h0 with h0 | h0 <;> rw [h0] at hr2
        · cases hr2
        · simp only [Option.map_some, if_true, Option.some.injEq] at hr2
          have := congrArg UInt64.toNat hr2
          have h2 := UInt64.lt_iff_toNat_lt.1 hl.1
          simp at this h2
          apply UInt64.toNat_inj.1
          simp only [UInt64.toNat_zero]
          omega
      exact hl.2 hlast i (by omega)
    · have : (m.raw .u1 n).size ≤ i := by omega
      simp [Array.getElem?_eq_none this]
  · cases hg

end

end Rel
