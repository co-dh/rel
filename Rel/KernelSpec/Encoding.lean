module

public import Rel.Kernel.Coc
public import Rel.Kernel.Value

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Verify.Encoding` the Rel kernels reach; `Rel.Verify.Encoding` imports it. -/



namespace Rel.Verify

open Rel

/-- What an eight-byte read keeps of a value is all of it. -/
theorem ofNat_toNat_mod64 (v : UInt64) : UInt64.ofNat (v.toNat % 2 ^ 64) = v := by
  rw [Nat.mod_eq_of_lt v.toNat_lt, UInt64.ofNat_toNat]

/-- A run of `w` bytes written and read back is the low `w` bytes of what was written
(`Column.bitsAt_pushBits`), which at `w = 8` is the whole of it. -/
theorem bitsAt_pushBits8 (out : ByteArray) (v : UInt64) :
    Column.bitsAt (Column.pushBits out v 8) out.size 8 = v := by
  -- `Column.bitsAt_pushBits` at full width rather than `bv_decide`, which brings `Lean.ofReduceBool`
  rw [Column.bitsAt_pushBits out v 8 (Nat.le_refl 8), show 8 * 8 = 64 from rfl, ofNat_toNat_mod64]

/-- The fold behind `blockStarts` carries `blockStart` at the block it has reached, one entry per
block reached and `0` before any, which is the invariant all three parts of the statement are. -/
theorem blockStarts_fold (metadata : ByteArray) (n : Nat) :
    letI s := Nat.fold n (init := ((#[0] : Array Nat), 0)) fun b _ s =>
      let pos := s.2 + Column.blk metadata * Column.widthAt metadata b / 8
      (s.1.push pos, pos)
    s.2 = Column.blockStart metadata n ∧ s.1.size = n + 1 ∧
      ∀ b ≤ n, s.1[b]? = some (Column.blockStart metadata b) := by
  induction n with
  | zero => simp [Column.blockStart]
  | succ n ih =>
    obtain ⟨h2, hsz, hget⟩ := ih
    refine ⟨by simp [Column.blockStart, h2], by simp [hsz], ?_⟩
    intro b hb
    simp only [Nat.fold_succ, Array.getElem?_push, hsz, h2]
    by_cases hbn : b = n + 1
    · subst hbn; simp [Column.blockStart]
    · simp [hbn, hget b (by omega)]

/-- Entry `b` of the table is the sum over the blocks before `b`. Stated at `b ≤ nblk` because the
table has one more entry than there are blocks: the last is where the pack ends. -/
theorem blockStarts_get (metadata : ByteArray) {b : Nat} (h : b ≤ Column.nblk metadata) :
    (Column.blockStarts metadata)[b]? = some (Column.blockStart metadata b) :=
  (blockStarts_fold metadata (Column.nblk metadata)).2.2 b h

/-- One step of `blockStart`: block `c + 1` starts where block `c`'s `blk * width / 8` bytes end. -/
theorem blockStart_succ (M : ByteArray) (c : Nat) :
    Column.blockStart M (c + 1) = Column.blockStart M c + Column.blk M * Column.widthAt M c / 8 := by
  unfold Column.blockStart; rw [Nat.fold_succ]

/-- A block holds at least one element, at any stored `lg`. -/
theorem blk_pos (M : ByteArray) : 0 < Column.blk M := by unfold Column.blk; exact Nat.two_pow_pos _

/-- A block of any width is whole bytes and starts 8-aligned: `blk` is a multiple of 8 at any stored `lg`. -/
theorem blk_dvd8 (M : ByteArray) : 8 ∣ Column.blk M := by
  unfold Column.blk; exact Nat.pow_dvd_pow 2 (show 3 ≤ Column.lgOf M by unfold Column.lgOf; omega)

/-- Where the stored `lg` is one the layout admits, the block size is `2 ^ lg` with no clamping. -/
theorem blk_of_lgAt (M : ByteArray) (h : 6 ≤ Column.lgAt M ∧ Column.lgAt M ≤ 16) :
    Column.blk M = 2 ^ Column.lgAt M := by
  unfold Column.blk Column.lgOf; congr 1; omega

/-- An element below the count lies in a block below the block count `(n + B - 1) / B`. -/
theorem lt_cdiv {B i n : Nat} (hB : 0 < B) (hi : i < n) : i / B < (n + B - 1) / B :=
  Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hB).2 (by have := Nat.div_mul_le_self i B; rw [Nat.succ_mul]; omega))

/-- A block below the block count starts below the count. -/
theorem mul_lt_of_lt_cdiv {B b n : Nat} (hB : 0 < B) (h : b < (n + B - 1) / B) : b * B < n := by
  have := (Nat.le_div_iff_mul_le hB).1 h; rw [Nat.succ_mul] at this; omega

theorem foldl_or_testBit (l : List Nat) (g : Nat → Nat) (a t : Nat) :
    (l.foldl (fun a j => a ||| g j) a).testBit t = (a.testBit t || l.any fun j => (g j).testBit t) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [List.foldl, ih, Nat.testBit_or, Bool.or_assoc]

theorem ba_push_getElem? (b : ByteArray) (v : UInt8) (i : Nat) :
    (b.push v)[i]? = if i = b.size then some v else b[i]? := by
  show (b.data.push v)[i]? = _
  rw [Array.getElem?_push]; rfl



theorem field_of (w p j : Nat) (h1 : j * w ≤ p) (h2 : p < j * w + w) :
    p / w = j ∧ p % w = p - j * w := by
  have hq : p / w = j := Nat.div_eq_of_lt_le h1
    (by rw [Nat.succ_mul]; omega)
  refine ⟨hq, ?_⟩
  have := Nat.mod_add_div p w
  rw [hq, Nat.mul_comm] at this; omega

theorem packRes_byte (B w : Nat) (res : Nat → UInt64) (hw : 0 < w) (k : Nat)
    (hk : k < B * w / 8) :
    ∃ V : UInt8, (Kernel.Coc.packRes B w res)[k]? = some V ∧ ∀ s, V.toNat.testBit s = true ↔
      s < 8 ∧ ((res ((8 * k + s) / w)).toNat % 2 ^ w).testBit ((8 * k + s) % w) = true := by
  unfold Kernel.Coc.packRes
  rw [if_neg (by omega)]
  have hg : ∀ (L : Nat) (f : Nat → UInt8), k < L → (⟨((List.range L).map f).toArray⟩ : ByteArray)[k]? = some (f k) :=
    fun L f h => show (((List.range L).map f).toArray)[k]? = _ by simp [h]
  refine ⟨_, hg _ _ hk, fun s => ?_⟩
  rw [← List.foldl_hom UInt8.toNat (g₂ := fun a j => a ||| (res j).toNat % 2 ^ w * 2 ^ (j * w) / 2 ^ (8 * k) % 2 ^ 8)
    fun x y => by simp [UInt8.toNat_or], foldl_or_testBit]
  simp only [UInt8.toNat_zero, Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range'_1,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, -, hs, hle, hlt, hb⟩
    obtain ⟨hq, hr⟩ := field_of w (8 * k + s) j (by omega) (by omega)
    refine ⟨hs, Nat.mod_lt _ hw, ?_⟩
    rw [hq, hr, show 8 * k + s - j * w = s + 8 * k - j * w by omega]; exact hb
  · rintro ⟨hs, hlt, hb⟩
    refine ⟨(8 * k + s) / w, ⟨Nat.div_le_div_right (by omega), ?_⟩, hs, ?_⟩
    · have := Nat.div_le_div_right (c := w) (show 8 * k + s ≤ 8 * k + 7 by omega)
      have := Nat.div_le_div_right (c := w) (show 8 * k ≤ 8 * k + 7 by omega)
      omega
    · have hm := Nat.mod_add_div' (8 * k + s) w
      have hl := Nat.mod_lt (8 * k + s) hw
      refine ⟨by omega, by omega, ?_⟩
      rw [show s + 8 * k - (8 * k + s) / w * w = (8 * k + s) % w by omega]; exact hb

theorem resAt_packRes (B w : Nat) (hB : 8 ∣ B) (hw : w ≤ 64) (res : Nat → UInt64) (P : ByteArray) (s : Nat)
    (hP : ∀ k < B * w / 8, P[s + k]? = (Kernel.Coc.packRes B w res)[k]?)
    (j : Nat) (hj : j < B) :
    Column.resAt P s w j = ((res j).toNat % 2 ^ w).toUInt64 := by
  by_cases w0 : w = 0
  · subst w0; simp [Column.resAt, Nat.mod_one]
  have hjw : j * w + w ≤ B * w := by
    have := Nat.mul_le_mul_right w (show j + 1 ≤ B from hj); rwa [Nat.succ_mul] at this
  have hb8 : B * w = 8 * (B / 8 * w) := by obtain ⟨q, rfl⟩ := hB; rw [Nat.mul_div_cancel_left q (by decide), Nat.mul_assoc]
  apply UInt64.toNat_inj.1
  unfold Column.resAt
  rw [← List.foldl_hom UInt64.toNat (g₂ := fun a k => a ||| (P[s + k]?.getD 0).toNat * 2 ^ (8 * k) / 2 ^ (j * w) % 2 ^ w % 2 ^ 64)
    fun x y => by simp [UInt64.toNat_or]]
  apply Nat.eq_of_testBit_eq; intro u
  rw [foldl_or_testBit]
  apply Bool.eq_iff_iff.2
  simp only [UInt64.toNat_zero, Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range'_1,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, Bool.and_eq_true,
    decide_eq_true_eq, UInt64.toNat_ofNat', Nat.toUInt64_eq]
  constructor
  · rintro ⟨k, hk, h64, hu, hle, hb⟩
    obtain ⟨V, hV, hbit⟩ := packRes_byte B w res (by omega) k (by omega)
    rw [hP k (by omega), hV, Option.getD_some, hbit,
      show 8 * k + (u + j * w - 8 * k) = u + j * w by omega] at hb
    obtain ⟨hq, hr⟩ := field_of w (u + j * w) j (by omega) (by omega)
    rw [hq, hr, Nat.testBit_mod_two_pow, show u + j * w - j * w = u by omega] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨h64, hu, hb.2.2⟩
  · rintro ⟨h64, hu, hb⟩
    refine ⟨(u + j * w) / 8, ⟨by omega, by omega⟩, h64, hu, by omega, ?_⟩
    obtain ⟨V, hV, hbit⟩ := packRes_byte B w res (by omega) ((u + j * w) / 8) (by omega)
    rw [hP _ (by omega), hV, Option.getD_some, hbit,
      show 8 * ((u + j * w) / 8) + (u + j * w - 8 * ((u + j * w) / 8)) = u + j * w by omega]
    obtain ⟨hq, hr⟩ := field_of w (u + j * w) j (by omega) (by omega)
    rw [hq, hr, Nat.testBit_mod_two_pow, show u + j * w - j * w = u by omega]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hu, hb⟩

theorem ba_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]? = a[i]? := by
  show (a ++ b).data[i]? = a.data[i]?
  rw [ByteArray.data_append, Array.getElem?_append_left h]

theorem ba_append_right (a b : ByteArray) (k : Nat) : (a ++ b)[a.size + k]? = b[k]? := by
  show (a ++ b).data[a.size + k]? = b.data[k]?
  rw [ByteArray.data_append, show a.size = a.data.size from rfl,
    Array.getElem?_append_right (by omega)]
  simp

/-- `w` bytes read at `o` from `A` are the `w` bytes at `o'` from `S` when those bytes agree. -/
theorem bitsAt_shift (A S : ByteArray) (o o' w : Nat) (h : ∀ k < w, A[o + k]? = S[o' + k]?) :
    Column.bitsAt A o w = Column.bitsAt S o' w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [Column.bitsAt_succ, Column.bitsAt_succ, ih (fun k hk => h k (by omega)), h w (by omega)]

/-- The `w`-byte elements of a payload, as `Column.bitsAt` reads them. -/
def elemsW (w : Nat) (d : ByteArray) : List UInt64 := (List.range (d.size / w)).map fun i => Column.bitsAt d (i * w) w



/-- A fold of `w`-byte writes: its size, the bytes before it untouched, and element `i` read back
where it was written, modulo `2 ^ (8 * w)`. `Coc.decode` and `Coc.foRMeta`'s sections are
each one. -/
theorem foldl_pushBits {E : Type} (g : E → UInt64) (w : Nat) (hw : w ≤ 8) (l : List E) (a : ByteArray) :
    (l.foldl (fun acc e => Column.pushBits acc (g e) w) a).size = a.size + w * l.length ∧
    (∀ i < a.size, (l.foldl (fun acc e => Column.pushBits acc (g e) w) a)[i]? = a[i]?) ∧
    ∀ i (h : i < l.length), Column.bitsAt (l.foldl (fun acc e => Column.pushBits acc (g e) w) a) (a.size + w * i) w =
      UInt64.ofNat ((g l[i]).toNat % 2 ^ (8 * w)) := by
  induction l generalizing a with
  | nil => exact ⟨by simp, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons e l ih =>
    obtain ⟨hs, hp, hb⟩ := ih (Column.pushBits a (g e) w)
    have hsz := Column.pushBits_size a (g e) w
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [hs, hsz, Nat.mul_succ]; omega,
      fun i hi => by rw [hp i (by omega), Column.pushBits_getElem?_lt _ _ _ _ hi], ?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero, Column.bitsAt_congr (Column.pushBits a (g e) w) _ a.size w
        (fun k hk => hp _ (by omega)), Column.bitsAt_pushBits _ _ _ hw]
    | succ i =>
      rw [List.getElem_cons_succ, ← hb i (by simp at hi; omega), hsz,
        show a.size + w * (i + 1) = a.size + w + w * i by rw [Nat.mul_succ]; omega]


theorem foldl_push8 {E : Type} (g : E → UInt8) (l : List E) (a : ByteArray) :
    (l.foldl (fun acc e => acc.push (g e)) a).size = a.size + l.length ∧
    (∀ i < a.size, (l.foldl (fun acc e => acc.push (g e)) a)[i]? = a[i]?) ∧
    ∀ i (h : i < l.length), (l.foldl (fun acc e => acc.push (g e)) a)[a.size + i]? = some (g l[i]) := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    obtain ⟨hs, hp, hb⟩ := ih (a.push (g e))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [hs, ByteArray.size_push]; omega,
      fun i hi => by rw [hp i (by rw [ByteArray.size_push]; omega), ba_push_getElem?, if_neg (by omega)], fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [Nat.add_zero, hp _ (by rw [ByteArray.size_push]; omega), ba_push_getElem?, if_pos rfl, List.getElem_cons_zero]
    | succ i =>
      rw [List.getElem_cons_succ, ← hb i (by simp at hi; omega), ByteArray.size_push, show a.size + (i + 1) = a.size + 1 + i by omega]

theorem ba_append_right' (a b : ByteArray) (i : Nat) (h : a.size ≤ i) : (a ++ b)[i]? = b[i - a.size]? := by
  rw [show i = a.size + (i - a.size) by omega, ba_append_right]; congr 1; omega

theorem foldl_pair_size {E : Type} (f : ByteArray × Nat → E → ByteArray × Nat)
    (hf : ∀ p e, (f p e).1.size = p.1.size + 8) (l : List E) (p : ByteArray × Nat) :
    (l.foldl f p).1.size = p.1.size + 8 * l.length := by
  induction l generalizing p with
  | nil => simp
  | cons e l ih => simp only [List.foldl_cons, ih, hf, List.length_cons]; omega

/-- `Coc.foRMeta`'s size: 33 bytes a block, the 24-byte trailer and the 8-byte step. -/
theorem foRMeta_size (lg : Nat) (nul : UInt64) (sumn : Nat) (bs : Array (UInt64 × UInt64 × UInt64 × Nat))
    (step : UInt64) : (Kernel.Coc.foRMeta lg nul sumn bs step).size = 33 * bs.size + 32 := by
  have e0 : ByteArray.empty.size = 0 := rfl
  obtain ⟨s1, -, -⟩ := foldl_pushBits (fun b : UInt64 × UInt64 × UInt64 × Nat => b.1) 8 (by decide) bs.toList ByteArray.empty
  obtain ⟨s2, -, -⟩ := foldl_pushBits (fun b : UInt64 × UInt64 × UInt64 × Nat => b.2.1) 8 (by decide) bs.toList ByteArray.empty
  obtain ⟨s4, -, -⟩ := foldl_pushBits (fun b : UInt64 × UInt64 × UInt64 × Nat => b.2.2.1) 8 (by decide) bs.toList ByteArray.empty
  obtain ⟨s6, -, -⟩ := foldl_push8 (fun b : UInt64 × UInt64 × UInt64 × Nat => b.2.2.2.toUInt8) bs.toList ByteArray.empty
  have sT : (Column.pushBits (Column.pushBits (Column.pushBits ByteArray.empty nul 8) sumn.toUInt64 8)
      lg.toUInt64 8).size = 24 := by
    simp only [Column.pushBits_size, e0]
  have s3 := foldl_pair_size (fun (x : ByteArray × Nat) (b : UInt64 × UInt64 × UInt64 × Nat) =>
    (Column.pushBits x.fst x.snd.toUInt64 8, x.snd + 2 ^ lg * (b.snd.snd.snd % 128) / 8))
    (fun _ _ => by simp only [Column.pushBits_size]) bs.toList (ByteArray.empty, 0)
  have sS : (Column.pushBits ByteArray.empty step 8).size = 8 := by simp only [Column.pushBits_size, e0]
  simp only [e0, Nat.zero_add, Array.length_toList] at s1 s2 s3 s4 s6
  unfold Kernel.Coc.foRMeta
  simp only [← Array.foldl_toList, ByteArray.size_append, s1, s2, s3, s4, s6, sT, sS]; omega

theorem foRMeta_reads (lg : Nat) (hlg : lg < 2 ^ 64) (nul : UInt64) (sumn : Nat)
    (bs : Array (UInt64 × UInt64 × UInt64 × Nat)) (step : UInt64) (hw : ∀ b (h : b < bs.size), bs[b].2.2.2 < 256) :
    Column.nblk (Kernel.Coc.foRMeta lg nul sumn bs step) = bs.size ∧
    Column.lgAt (Kernel.Coc.foRMeta lg nul sumn bs step) = lg ∧
    Column.stepAt (Kernel.Coc.foRMeta lg nul sumn bs step) = step ∧
    ∀ b (h : b < bs.size), Column.baseAt (Kernel.Coc.foRMeta lg nul sumn bs step) b = bs[b].1 ∧
      Column.widthByte (Kernel.Coc.foRMeta lg nul sumn bs step) b = bs[b].2.2.2 := by
  have e0 : ByteArray.empty.size = 0 := rfl
  obtain ⟨s1, -, g1⟩ := foldl_pushBits (fun b : UInt64 × UInt64 × UInt64 × Nat => b.1) 8 (by decide) bs.toList ByteArray.empty
  obtain ⟨s2, -, -⟩ := foldl_pushBits (fun b : UInt64 × UInt64 × UInt64 × Nat => b.2.1) 8 (by decide) bs.toList ByteArray.empty
  obtain ⟨s4, -, -⟩ := foldl_pushBits (fun b : UInt64 × UInt64 × UInt64 × Nat => b.2.2.1) 8 (by decide) bs.toList ByteArray.empty
  obtain ⟨s6, -, g6⟩ := foldl_push8 (fun b : UInt64 × UInt64 × UInt64 × Nat => b.2.2.2.toUInt8) bs.toList ByteArray.empty
  have sT2 : (Column.pushBits (Column.pushBits ByteArray.empty nul 8) sumn.toUInt64 8).size = 16 := by
    simp only [Column.pushBits_size, e0]
  have sT : (Column.pushBits (Column.pushBits (Column.pushBits ByteArray.empty nul 8) sumn.toUInt64 8)
      lg.toUInt64 8).size = 24 := by
    simp only [Column.pushBits_size, e0]
  simp only [e0, Nat.zero_add, Array.length_toList] at s1 s2 s4 s6 g1 g6
  have s3 := foldl_pair_size (fun (x : ByteArray × Nat) (b : UInt64 × UInt64 × UInt64 × Nat) =>
    (Column.pushBits x.fst x.snd.toUInt64 8, x.snd + 2 ^ lg * (b.snd.snd.snd % 128) / 8))
    (fun _ _ => by simp only [Column.pushBits_size]) bs.toList (ByteArray.empty, 0)
  simp only [e0, Array.length_toList, Nat.zero_add] at s3
  have hn : Column.nblk (Kernel.Coc.foRMeta lg nul sumn bs step) = bs.size := by
    rw [Column.nblk, foRMeta_size]; omega
  refine ⟨hn, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · unfold Column.lgAt
    rw [hn]
    unfold Kernel.Coc.foRMeta
    simp only [← Array.foldl_toList]
    rw [bitsAt_shift _ (Column.pushBits (Column.pushBits (Column.pushBits ByteArray.empty nul 8) sumn.toUInt64 8)
      lg.toUInt64 8) _ 16 8 (fun k hk => ?_)]
    · have := bitsAt_pushBits8 (Column.pushBits (Column.pushBits ByteArray.empty nul 8) sumn.toUInt64 8) lg.toUInt64
      rw [sT2] at this; rw [this, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlg]
    rw [ba_append_left _ _ _ (by simp only [ByteArray.size_append, s1, s2, s3, s4, s6, sT]; omega),
      ba_append_left _ _ _ (by simp only [ByteArray.size_append, s1, s2, s3, s4, sT]; omega),
      ba_append_right' _ _ _ (by simp only [ByteArray.size_append, s1, s2, s3, s4]; omega)]
    simp only [ByteArray.size_append, s1, s2, s3, s4]
    have e : ∀ m, m = 16 + k → (Column.pushBits (Column.pushBits (Column.pushBits ByteArray.empty nul 8)
        sumn.toUInt64 8) lg.toUInt64 8)[m]? = (Column.pushBits (Column.pushBits (Column.pushBits ByteArray.empty nul 8)
        sumn.toUInt64 8) lg.toUInt64 8)[16 + k]? := fun m hm => hm ▸ rfl
    exact e _ (by omega)
  · unfold Column.stepAt
    rw [hn]
    unfold Kernel.Coc.foRMeta
    simp only [← Array.foldl_toList]
    rw [bitsAt_shift _ (Column.pushBits ByteArray.empty step 8) _ 0 8 (fun k hk => ?_)]
    · exact bitsAt_pushBits8 ByteArray.empty step
    rw [ba_append_right' _ _ _ (by simp only [ByteArray.size_append, s1, s2, s3, s4, s6, sT]; omega)]
    simp only [ByteArray.size_append, s1, s2, s3, s4, s6, sT]
    have e : ∀ m, m = 0 + k → (Column.pushBits ByteArray.empty step 8)[m]? =
        (Column.pushBits ByteArray.empty step 8)[0 + k]? := fun m hm => hm ▸ rfl
    exact e _ (by omega)
  · unfold Column.baseAt Kernel.Coc.foRMeta
    simp only [← Array.foldl_toList]
    rw [Nat.mul_comm b 8, Column.bitsAt_congr _ _ (8 * b) 8 (fun k hk => ?_), g1 b hb]
    · simp only [Nat.reduceMul, ofNat_toNat_mod64]; simp
    repeat rw [ba_append_left _ _ _ (by simp only [ByteArray.size_append, s1, s2, s3, s4, s6, sT]; omega)]
  · unfold Column.widthByte
    rw [hn]
    unfold Kernel.Coc.foRMeta
    simp only [← Array.foldl_toList]
    rw [ba_append_left _ _ _ (by simp only [ByteArray.size_append, s1, s2, s3, s4, s6, sT]; omega),
      ba_append_right' _ _ _ (by simp only [ByteArray.size_append, s1, s2, s3, s4, sT]; omega)]
    simp only [ByteArray.size_append, s1, s2, s3, s4, sT]
    have e : ∀ m, m = b → (List.foldl (fun acc (e : UInt64 × UInt64 × UInt64 × Nat) => acc.push e.snd.snd.snd.toUInt8)
        ByteArray.empty bs.toList)[m]? = some bs.toList[b].snd.snd.snd.toUInt8 := fun m hm => hm ▸ g6 b hb
    rw [e _ (by omega)]
    have := hw b hb
    simp; omega

theorem packRes_size (B w : Nat) (res : Nat → UInt64) :
    (Kernel.Coc.packRes B w res).size = B * w / 8 := by
  unfold Kernel.Coc.packRes
  split
  · subst_vars; simp
  · show (List.toArray _).size = _; simp

theorem pack_fold {E : Type} (f : ByteArray × Nat → E → ByteArray × Nat) (Q : Nat → E → ByteArray)
    (hf : ∀ a m e, f (a, m) e = (a ++ Q m e, m + 1)) (off : Nat → Nat) (l : List E) (a : ByteArray)
    (m : Nat) (h0 : off m = a.size)
    (hs : ∀ i (h : i < l.length), off (m + i + 1) = off (m + i) + (Q (m + i) l[i]).size) :
    (l.foldl f (a, m)).1.size = off (m + l.length) ∧
    (∀ i < a.size, (l.foldl f (a, m)).1[i]? = a[i]?) ∧
    ∀ i (h : i < l.length), ∀ k < (Q (m + i) l[i]).size,
      (l.foldl f (a, m)).1[off (m + i) + k]? = (Q (m + i) l[i])[k]? := by
  induction l generalizing a m with
  | nil => simp [h0]
  | cons e l ih =>
    have hs0 := hs 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hs0
    obtain ⟨is, ip, ie⟩ := ih (a ++ Q m e) (m + 1) (by rw [hs0, h0, ByteArray.size_append])
      (fun i h => by
        have := hs (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [show m + 1 + i = m + (i + 1) by omega]; exact this)
    rw [List.foldl_cons, hf]
    refine ⟨by rw [is]; congr 1; simp; omega,
      fun i hi => by rw [ip i (by rw [ByteArray.size_append]; omega), ba_append_left _ _ _ hi], ?_⟩
    intro i hi k hk
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hk ⊢
      rw [h0, ip _ (by rw [ByteArray.size_append]; omega), ba_append_right]
    | succ i =>
      simp only [List.getElem_cons_succ] at hk ⊢
      have := ie i (by simp at hi; omega) k (by rw [show m + 1 + i = m + (i + 1) by omega]; exact hk)
      rw [show m + 1 + i = m + (i + 1) by omega] at this; exact this

theorem pack_fold0 {E : Type} (f : ByteArray × Nat → E → ByteArray × Nat) (Q : Nat → E → ByteArray)
    (hf : ∀ a m e, f (a, m) e = (a ++ Q m e, m + 1)) (off : Nat → Nat) (l : List E) (h0 : off 0 = 0)
    (hs : ∀ i (h : i < l.length), off (i + 1) = off i + (Q i l[i]).size) :
    (l.foldl f (ByteArray.empty, 0)).1.size = off l.length ∧
    ∀ i (h : i < l.length), ∀ k < (Q i l[i]).size,
      (l.foldl f (ByteArray.empty, 0)).1[off i + k]? = (Q i l[i])[k]? := by
  obtain ⟨a, -, c⟩ := pack_fold f Q hf off l ByteArray.empty 0 h0 (fun i h => by simpa using hs i h)
  simp only [Nat.zero_add] at a c
  exact ⟨a, c⟩

theorem toInt_min (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = _
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega

theorem toInt_max (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  show (if a ≤ b then b else a).toInt = _
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega

theorem foldl_min_le (l : List Int64) (a : Int64) :
    (l.foldl min a).toInt ≤ a.toInt ∧ ∀ y ∈ l, (l.foldl min a).toInt ≤ y.toInt := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := ih (min a e)
    have := toInt_min a e
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, h2⟩

theorem le_foldl_max (l : List Int64) (a : Int64) :
    a.toInt ≤ (l.foldl max a).toInt ∧ ∀ y ∈ l, y.toInt ≤ (l.foldl max a).toInt := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := ih (max a e)
    have := toInt_max a e
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, h2⟩

/-- `b - a` read unsigned is the distance from `a` up to `b`: the true difference, which is below `2 ^ 64`. -/
theorem sub_toNat (a b : Int64) (h : a.toInt ≤ b.toInt) : (b - a).toUInt64.toNat = (b.toInt - a.toInt).toNat := by
  have ha := BitVec.toInt_eq_toNat_cond a.toBitVec
  have hb := BitVec.toInt_eq_toNat_cond b.toBitVec
  have hal := a.toBitVec.isLt
  have hbl := b.toBitVec.isLt
  rw [UInt64.toNat, Int64.toBitVec_toUInt64, Int64.toBitVec_sub, BitVec.toNat_sub]
  simp only [Int64.toInt] at h ⊢
  split at ha <;> split at hb <;> omega

-- `rank`, `ordBot` live in `Kernel.Coc` beside `least`/`most`, where the kernels' step check reads them.
export Rel.Kernel.Coc (rank ordBot)

/-- Between two keys ranked from one `c`, `k - m` read unsigned is the difference of their ranks. -/
theorem rank_sub (c m k : Int64) (h : rank c m ≤ rank c k) : (k - m).toUInt64.toNat = rank c k - rank c m := by
  unfold rank at *
  have := UInt64.toNat_lt k.toUInt64; have := UInt64.toNat_lt m.toUInt64; have := UInt64.toNat_lt c.toUInt64
  simp only [Int64.toUInt64_sub, UInt64.toNat_sub] at h ⊢
  omega

theorem rank_min (k : Int64) : (rank Int64.minValue k : Int) = k.toInt + 2 ^ 63 := by
  unfold rank
  have := Int64.le_toInt k
  rw [sub_toNat _ _ (by rw [Int64.toInt_minValue]; exact this)]
  simp only [Int64.toInt_minValue]; omega

/-- Off `2^64 - 1`, the rank from that word is one more than the unsigned rank. -/
theorem rank_neg_one (a : Int64) (ha : a ≠ -1) : rank (-1) a = rank 0 a + 1 := by
  unfold rank
  have h1 : a.toUInt64.toNat ≠ 2 ^ 64 - 1 := fun h => ha (by
    apply Int64.toBitVec_inj.1; rw [← Int64.toBitVec_toUInt64, ← Int64.toBitVec_toUInt64]
    exact congrArg UInt64.toBitVec (UInt64.toNat_inj.1 (by rw [h]; rfl)))
  have := UInt64.toNat_lt a.toUInt64
  simp only [Int64.sub_zero, Int64.toUInt64_sub]
  rw [show (-1 : Int64).toUInt64 = 0xffffffffffffffff from rfl, UInt64.toNat_sub,
    show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl]
  omega

/-- A fold that keeps one of each two elements, the one `R` puts first (`g` need only do so on `a :: l`), ends
on an element of `a :: l` that `R` puts before each of them: the minimum and maximum folds of `least` and `most`. -/
theorem foldl_pick {α} (R : α → α → Prop) (hR : ∀ x y z, R x y → R y z → R x z) (g : α → α → α) (l : List α) (a : α)
    (hg : ∀ x ∈ a :: l, ∀ y ∈ a :: l, g x y = x ∧ R x y ∨ g x y = y ∧ R y x) :
    l.foldl g a ∈ a :: l ∧ ∀ y ∈ a :: l, R (l.foldl g a) y := by
  induction l generalizing a with
  | nil =>
    refine ⟨List.mem_cons_self, fun y hy => ?_⟩
    obtain rfl : y = a := by simpa using hy
    rcases hg y (by simp) y (by simp) with h | h <;> exact h.2
  | cons e l ih =>
    have hsub : ∀ x ∈ g a e :: l, x ∈ a :: e :: l := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hg a (by simp) e (by simp) with h | h <;> rw [h.1] <;> simp
      · simp [hx]
    obtain ⟨h1, h2⟩ := ih (g a e) fun x hx y hy => hg x (hsub x hx) y (hsub y hy)
    have hrefl : ∀ x ∈ a :: e :: l, R x x := fun x hx => by rcases hg x hx x hx with h | h <;> exact h.2
    rw [List.foldl_cons]
    refine ⟨hsub _ h1, fun y hy => ?_⟩
    have hm := h2 _ List.mem_cons_self
    rcases List.mem_cons.1 hy with rfl | hy
    · rcases hg y (by simp) e (by simp) with h | h <;> rw [h.1] at hm ⊢
      · exact hm
      · exact hR _ _ _ hm h.2
    rcases List.mem_cons.1 hy with rfl | hy
    · rcases hg a (by simp) y (by simp) with h | h <;> rw [h.1] at hm ⊢
      · exact hR _ _ _ hm h.2
      · exact hm
    · exact h2 y (List.mem_cons_of_mem _ hy)

/-- `least u` keeps the key of lesser rank from `u`'s bottom. -/
theorem least_pick (u : Bool) (a b : Int64) :
    Kernel.Coc.least u a b = a ∧ rank (ordBot u) a ≤ rank (ordBot u) b ∨
      Kernel.Coc.least u a b = b ∧ rank (ordBot u) b ≤ rank (ordBot u) a := by
  cases u
  · have ha := rank_min a; have hb := rank_min b
    show (if a ≤ b then a else b) = a ∧ rank Int64.minValue a ≤ rank Int64.minValue b ∨
      (if a ≤ b then a else b) = b ∧ rank Int64.minValue b ≤ rank Int64.minValue a
    split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h
    · exact .inl ⟨rfl, by omega⟩
    · exact .inr ⟨rfl, by omega⟩
  · show (if a.toUInt64 ≤ b.toUInt64 then a else b) = a ∧ rank 0 a ≤ rank 0 b ∨
      (if a.toUInt64 ≤ b.toUInt64 then a else b) = b ∧ rank 0 b ≤ rank 0 a
    simp only [rank, Int64.sub_zero, UInt64.le_iff_toNat_le]
    split
    · exact .inl ⟨rfl, by omega⟩
    · exact .inr ⟨rfl, by omega⟩

theorem most_pick (u : Bool) (a b : Int64) :
    Kernel.Coc.most u a b = a ∧ rank (ordBot u) b ≤ rank (ordBot u) a ∨
      Kernel.Coc.most u a b = b ∧ rank (ordBot u) a ≤ rank (ordBot u) b := by
  cases u
  · have ha := rank_min a; have hb := rank_min b
    show (if a ≤ b then b else a) = a ∧ rank Int64.minValue b ≤ rank Int64.minValue a ∨
      (if a ≤ b then b else a) = b ∧ rank Int64.minValue a ≤ rank Int64.minValue b
    split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h
    · exact .inr ⟨rfl, by omega⟩
    · exact .inl ⟨rfl, by omega⟩
  · show (if a.toUInt64 ≤ b.toUInt64 then b else a) = a ∧ rank 0 b ≤ rank 0 a ∨
      (if a.toUInt64 ≤ b.toUInt64 then b else a) = b ∧ rank 0 a ≤ rank 0 b
    simp only [rank, Int64.sub_zero, UInt64.le_iff_toNat_le]
    split
    · exact .inr ⟨rfl, by omega⟩
    · exact .inl ⟨rfl, by omega⟩

/-- Off the forbidden word `z` (`Int64.minValue` signed, `2^64 - 1` unsigned), `least u` keeps the key of lesser
rank from `z`: the order a flagged block's base `least - 1` is taken in. -/
theorem least_pick_z (u : Bool) (z : Int64) (hz : z = if u then -1 else Int64.minValue) (a b : Int64) (ha : a ≠ z)
    (hb : b ≠ z) : Kernel.Coc.least u a b = a ∧ rank z a ≤ rank z b ∨ Kernel.Coc.least u a b = b ∧ rank z b ≤ rank z a := by
  cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> subst hz
  · exact least_pick false a b
  · have := rank_neg_one a ha; have := rank_neg_one b hb
    rcases least_pick true a b with h | h <;> simp only [ordBot, ↓reduceIte] at h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr ⟨h.1, by omega⟩

theorem most_pick_z (u : Bool) (z : Int64) (hz : z = if u then -1 else Int64.minValue) (a b : Int64) (ha : a ≠ z)
    (hb : b ≠ z) : Kernel.Coc.most u a b = a ∧ rank z b ≤ rank z a ∨ Kernel.Coc.most u a b = b ∧ rank z a ≤ rank z b := by
  cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> subst hz
  · exact most_pick false a b
  · have := rank_neg_one a ha; have := rank_neg_one b hb
    rcases most_pick true a b with h | h <;> simp only [ordBot, ↓reduceIte] at h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr ⟨h.1, by omega⟩

theorem rank_pos (c k : Int64) (h : k ≠ c) : 0 < rank c k := by
  unfold rank
  refine Nat.pos_of_ne_zero fun h0 => h ?_
  have := UInt64.toNat_lt k.toUInt64; have := UInt64.toNat_lt c.toUInt64
  simp only [Int64.toUInt64_sub, UInt64.toNat_sub] at h0
  have e : k.toUInt64 = c.toUInt64 := UInt64.toNat_inj.1 (by omega)
  apply Int64.toBitVec_inj.1; rw [← Int64.toBitVec_toUInt64, ← Int64.toBitVec_toUInt64, e]

theorem rank_pred (c k : Int64) (h : 0 < rank c k) : rank c (k - 1) = rank c k - 1 := by
  unfold rank at *
  have := UInt64.toNat_lt k.toUInt64; have := UInt64.toNat_lt c.toUInt64
  simp only [Int64.toUInt64_sub, UInt64.toNat_sub, show (1 : Int64).toUInt64.toNat = 1 from rfl] at h ⊢
  omega

/-- A key at or above `a` whose distance from `a` reads as 0 is `a`: a residual 0 is the base itself. -/
theorem eq_of_sub_zero (a b : Int64) (h : a.toInt ≤ b.toInt) (h0 : (b - a).toUInt64 = 0) : b = a := by
  have := sub_toNat a b h
  rw [h0] at this
  exact Int64.toInt_inj.1 (by simp at this; omega)

/-- `Column.sext` keeps a `w`-byte element's own `8 * w` bits: the stored form agrees with the dense bits there.
Through `toInt` and `Int` division: `BitVec.toNat_sshiftRight` carries `Classical.choice`. -/
theorem sext_bits (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8) (v : UInt64) (hv : v.toNat < 2 ^ (8 * w)) :
    (Column.sext w v).toUInt64.toNat % 2 ^ (8 * w) = v.toNat := by
  unfold Column.sext
  by_cases h1 : w = 1
  · subst h1; exact Nat.mod_eq_of_lt hv
  rw [if_neg (by simpa using h1)]
  rw [UInt64.toNat, Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64,
    UInt64.toBitVec_shiftLeft, BitVec.sshiftRight_eq']
  unfold BitVec.sshiftRight
  rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  rcases (by omega : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Int.shiftRight_eq_div_pow] at hv ⊢
    simp [Nat.shiftLeft_eq]
    split <;> omega

theorem lt_widthFor (r : Nat) : r < 2 ^ Column.widthFor r := by
  unfold Column.widthFor; split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem widthFor_le (r : Nat) (h : r < 2 ^ 64) : Column.widthFor r ≤ 64 := by
  unfold Column.widthFor; split
  · omega
  · have := (Nat.log2_lt (by assumption)).2 h; omega

/-- **A residual over the step reads back**: `step` dividing the key's distance up from its frame, is the frame
plus `step` times the quotient the writer stores, wrapping at 64 bits. -/
theorem frame_add_residual (f k : Int64) (step : UInt64) (hd' : step.toNat ∣ (k - f).toUInt64.toNat) :
    f.toUInt64 + step * ((k - f).toUInt64 / step) = k.toUInt64 := by
  have e : step * ((k - f).toUInt64 / step) = (k - f).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, UInt64.toNat_div, Nat.mul_div_cancel' hd', Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  rw [e, Int64.toUInt64_sub, UInt64.add_comm, UInt64.sub_add_cancel]

/-- `least` in the signed order is `min`: the order every non-`nat` column is written in. -/
@[simp] theorem least_false : Kernel.Coc.least false = min := rfl

/-- `most` in the signed order is `max`. -/
@[simp] theorem most_false : Kernel.Coc.most false = max := rfl

/-- Element `i` of a block, against that block's extremes and residual width: ranked from the bottom of `u`'s order
(`ordBot`), the minimum is at most the key, and the key's distance from it over `step` fits the width. -/
theorem blockOf_bounds (B : Nat) (step : UInt64) (w n b : Nat) (x : ByteArray) (u : Bool) (i : Nat)
    (h1 : b * B ≤ i) (h2 : i < b * B + B) (h3 : i < n) :
    rank (ordBot u) (Kernel.Coc.blockOf B step w n b x u).1 ≤ rank (ordBot u) (Kernel.Coc.keyAt w x i) ∧
    (Kernel.Coc.keyAt w x i - (Kernel.Coc.blockOf B step w n b x u).1).toUInt64.toNat / step.toNat <
      2 ^ (Kernel.Coc.blockOf B step w n b x u).2.2.2 ∧
    (Kernel.Coc.blockOf B step w n b x u).2.2.2 ≤ 64 := by
  unfold Kernel.Coc.blockOf
  simp only [← Array.foldl_toList]
  have hm : Kernel.Coc.keyAt w x i ∈ ((Array.range (min (b * B + B) n - b * B)).map
      fun j => Kernel.Coc.keyAt w x (b * B + j)).toList := by
    simp only [Array.toList_map, Array.toList_range, List.mem_map, List.mem_range]
    exact ⟨i - b * B, by omega, by congr 1; omega⟩
  generalize ((Array.range (min (b * B + B) n - b * B)).map fun j => Kernel.Coc.keyAt w x (b * B + j)).toList = l
    at *
  have a : rank (ordBot u) (l.foldl (Kernel.Coc.least u) (Kernel.Coc.keyAt w x (b * B))) ≤
      rank (ordBot u) (Kernel.Coc.keyAt w x i) :=
    (foldl_pick (fun p q => rank (ordBot u) p ≤ rank (ordBot u) q) (fun _ _ _ => Nat.le_trans) (Kernel.Coc.least u) l
      _ fun p _ q _ => least_pick u p q).2 _ (List.mem_cons_of_mem _ hm)
  have c : rank (ordBot u) (Kernel.Coc.keyAt w x i) ≤
      rank (ordBot u) (l.foldl (Kernel.Coc.most u) (Kernel.Coc.keyAt w x (b * B))) :=
    (foldl_pick (fun p q => rank (ordBot u) q ≤ rank (ordBot u) p) (fun _ _ _ h h' => Nat.le_trans h' h)
      (Kernel.Coc.most u) l _ fun p _ q _ => most_pick u p q).2 _ (List.mem_cons_of_mem _ hm)
  generalize l.foldl (Kernel.Coc.least u) (Kernel.Coc.keyAt w x (b * B)) = mn at *
  generalize l.foldl (Kernel.Coc.most u) (Kernel.Coc.keyAt w x (b * B)) = mx at *
  have hr := lt_widthFor ((mx - mn).toUInt64.toNat / step.toNat)
  refine ⟨a, ?_, widthFor_le _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (UInt64.toNat_lt _))⟩
  generalize Column.widthFor ((mx - mn).toUInt64.toNat / step.toNat) = W at hr ⊢
  refine Nat.lt_of_le_of_lt (Nat.div_le_div_right ?_) hr
  rw [rank_sub _ _ _ a, rank_sub _ _ _ (Nat.le_trans a c)]; omega

/-- An element of a block written by `packRes`: its block's base plus its residual. -/
theorem foRBits_of (M P : ByteArray) (i : Nat) (B : Nat) (hB : Column.blk M = B) (base : UInt64) (wd : Nat)
    (R : Nat → UInt64)
    (hb : i / B ≤ Column.nblk M) (hwd : wd ≤ 64) (h2 : Column.baseAt M (i / B) = base)
    (h3 : Column.widthAt M (i / B) = wd)
    (h4 : ∀ k < B * wd / 8, P[Column.blockStart M (i / B) + k]? = (Kernel.Coc.packRes B wd R)[k]?) :
    Column.foRBits M P (Column.blockStarts M) i = base + Column.stepAt M * ((R (i % B)).toNat % 2 ^ wd).toUInt64 := by
  subst hB
  unfold Column.foRBits
  simp only [blockStarts_get M hb, h2, h3]
  rw [resAt_packRes (Column.blk M) wd (blk_dvd8 M) hwd R P _ h4 _ (Nat.mod_lt _ (blk_pos M))]

/-- An unflagged block reads as before: every element of a block `nulAt` does not flag is `some` of its `foRBits`, so a
column with no flagged block keeps its denotation. -/
theorem foROpt_plain (M P : ByteArray) (st : Array Nat) (i : Nat) (hf : Column.nulAt M (i / Column.blk M) = false) :
    Column.foROpt M P st i = some (Column.foRBits M P st i) := by
  simp [Column.foROpt, Column.foRNul, hf]

/-- A residual is at most `ones w`: `w` bits, all ones from `w = 64` up. -/
theorem resAt_le_ones (P : ByteArray) (s w j : Nat) : (Column.resAt P s w j).toNat ≤ (Column.ones w).toNat := by
  rcases Nat.lt_or_ge w 64 with hw | hw
  · have h2 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have hp := Nat.two_pow_pos w
    rw [Column.ones_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have fold : ∀ (f : UInt64 → Nat → UInt64), (∀ a k, a.toNat < 2 ^ w → (f a k).toNat < 2 ^ w) →
        ∀ (l : List Nat) (a : UInt64), a.toNat < 2 ^ w → (l.foldl f a).toNat < 2 ^ w := by
      intro f hf l
      induction l with
      | nil => exact fun _ h => h
      | cons k l ih => exact fun a h => ih _ (hf a k h)
    have : (Column.resAt P s w j).toNat < 2 ^ w := by
      unfold Column.resAt
      refine fold _ (fun a k h => ?_) _ 0 hp
      rw [UInt64.toNat_or]
      refine Nat.or_lt_two_pow h ?_
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hp)
    omega
  · have h1 : (Column.ones w).toNat = 2 ^ 64 - 1 := by
      unfold Column.ones Column.pow2; rw [if_neg (by omega)]; rfl
    have := UInt64.toNat_lt (Column.resAt P s w j)
    omega

/-- `Column.u1Ok`, a check per block, bounds every value of the column below 2: the element-wise clause `Enc.WF` states
at `u1`, for each element of a block the metadata has. -/
theorem u1Ok_bound (M P : ByteArray) (h : Column.u1Ok M P = true) (i : Nat)
    (hi : i / Column.blk M < Column.nblk M) (v : UInt64)
    (hv : Column.foROpt M P (Column.blockStarts M) i = some v) : v.toNat < 2 := by
  unfold Column.u1Ok at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hst, h⟩ := h
  simp only [Nat.all_eq_finRange_all, List.all_eq_true] at h
  have hr := h ⟨i / Column.blk M, hi⟩ (List.mem_finRange _)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  unfold Column.foROpt Column.foRNul Column.foRBits at hv
  simp only [blockStarts_get M (Nat.le_of_lt hi), hst, UInt64.one_mul] at hv
  have hr1 := resAt_le_ones P (Column.blockStart M (i / Column.blk M)) (Column.widthAt M (i / Column.blk M))
    (i % Column.blk M)
  split at hv
  · cases hv
  rename_i hn
  cases hv
  generalize hres : Column.resAt P (Column.blockStart M (i / Column.blk M)) (Column.widthAt M (i / Column.blk M))
    (i % Column.blk M) = r at hn hr1 ⊢
  generalize Column.ones (Column.widthAt M (i / Column.blk M)) = o at hr1 hr
  have hrn : r.toNat ≤ o.toNat := hr1
  rcases hr with hr | ⟨⟨hnul, hbase⟩, hall⟩
  · rw [UInt64.toNat_add]
    have := Nat.mod_le ((Column.baseAt M (i / Column.blk M)).toNat + r.toNat) (2 ^ 64)
    omega
  · -- the flagged `-1` block: the row is no null, so its residual is 1 or 2
    have h3 : r.toNat < 3 := hres ▸
      UInt64.lt_iff_toNat_lt.1 (hall ⟨i % Column.blk M, Nat.mod_lt _ (blk_pos M)⟩ (List.mem_finRange _))
    rw [hnul, Bool.true_and, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at hn
    rw [beq_iff_eq] at hbase
    rw [hbase, UInt64.toNat_add, show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl]
    omega

theorem raw_foR (t : QAtomicType) (w : Nat) (ht : t.width = some w) (hb : t ≠ .u1)
    (n : USize) (M P : ByteArray) :
    Enc.raw t n (.foR M P) = (Array.range n.toNat).map fun i =>
      UInt64.ofNat ((Column.foRBits M P (Column.blockStarts M) i).toNat % 2 ^ (8 * w)) := by
  cases t <;> simp_all [Enc.raw]
theorem bitsAt_lt (b : ByteArray) (o w : Nat) (hw : w ≤ 8) : (Column.bitsAt b o w).toNat < 2 ^ (8 * w) := by
  induction w with
  | zero => simp [Column.bitsAt]
  | succ w ih =>
    rw [Column.bitsAt_succ, UInt64.toNat_or]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [UInt64.toNat_shiftLeft]
      have hs : (8 * w).toUInt64.toNat % 64 = 8 * w := by
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [hs, Nat.shiftLeft_eq]
      have hb := UInt8.toNat_lt ((b[o + w]?.getD 0))
      simp only [UInt8.toNat_toUInt64]
      refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      rw [show 8 * (w + 1) = 8 * w + 8 by omega, Nat.pow_add, Nat.mul_comm (2 ^ (8 * w))]
      exact Nat.mul_lt_mul_of_pos_right (by simpa using hb) (Nat.two_pow_pos _)


/-- Flipping the top bit of an `m + 1`-bit number adds `2^m` below it and takes it away above. Bit by
bit rather than `bv_decide`, which brings `Lean.ofReduceBool`. -/
theorem xor_top (m n : Nat) (h : n < 2 ^ (m + 1)) :
    n ^^^ 2 ^ m = if n < 2 ^ m then n + 2 ^ m else n - 2 ^ m := by
  have hs := Nat.pow_succ 2 m
  have lo : ∀ a, a < 2 ^ m → a ^^^ 2 ^ m = a + 2 ^ m := fun a ha => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.add_comm a, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy i m with hi | rfl | hi
    · rw [Nat.testBit_two_pow_add_gt hi]; simp [show m ≠ i by omega]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]; simp
    · have h1 : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
      rw [Nat.add_comm, Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
      simp [show m ≠ i by omega]
  split
  · exact lo _ ‹_›
  · have e : n = (n - 2 ^ m) + 2 ^ m := by omega
    rw [e, Nat.add_sub_cancel, ← lo _ (by omega), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- The empty bitmap marks no row: the writer's `nul` for a column with no null. -/
@[simp] theorem bitAt_empty (i : Nat) : Column.bitAt ByteArray.empty i = false := by
  unfold Column.bitAt; rw [getElem?_neg _ _ (by simp)]; simp

/-- Block `b`'s plan against its keys, ranked from the bottom of `u`'s order (`ordBot`): the minimum is one of them and
at most each, the frame lies at or above the minimum, the width is at most 64, and every key's difference from the minimum,
over `step`, is below `2 ^ width`. -/
theorem planBlock_bounds (lg : Nat) (step : UInt64) (w n : Nat) (x : ByteArray) (b : Nat) (u : Bool) (z : Int64)
    (hb : b * 2 ^ lg < n) (wd : Nat := 0) :
    rank (ordBot u) (Kernel.Coc.planBlock lg step w n x .empty b u z wd).1 ≤ rank (ordBot u) (Kernel.Coc.planBlock lg step w n x .empty b u z wd).2.2.2.1 ∧
    (Kernel.Coc.planBlock lg step w n x .empty b u z wd).2.2.2.2 ≤ 64 ∧
    (∃ j, b * 2 ^ lg ≤ j ∧ j < b * 2 ^ lg + 2 ^ lg ∧ j < n ∧
      Kernel.Coc.keyAt w x j = (Kernel.Coc.planBlock lg step w n x .empty b u z wd).1) ∧
    ∀ i, b * 2 ^ lg ≤ i → i < b * 2 ^ lg + 2 ^ lg → i < n →
      rank (ordBot u) (Kernel.Coc.planBlock lg step w n x .empty b u z wd).1 ≤ rank (ordBot u) (Kernel.Coc.keyAt w x i) ∧
      (Kernel.Coc.keyAt w x i - (Kernel.Coc.planBlock lg step w n x .empty b u z wd).2.2.2.1).toUInt64.toNat / step.toNat <
        2 ^ (Kernel.Coc.planBlock lg step w n x .empty b u z wd).2.2.2.2 := by
  have hBp : 0 < 2 ^ lg := Nat.two_pow_pos _
  have hbo := fun i => blockOf_bounds (2 ^ lg) step w n b x u i
  have hK : ∀ k ∈ ((Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).map
      fun j => Kernel.Coc.keyAt w x (b * 2 ^ lg + j)).toList,
      ∃ j, b * 2 ^ lg ≤ j ∧ j < b * 2 ^ lg + 2 ^ lg ∧ j < n ∧ Kernel.Coc.keyAt w x j = k := by
    intro k hk
    simp only [Array.toList_map, Array.toList_range, List.mem_map, List.mem_range] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    exact ⟨b * 2 ^ lg + j, by omega, by omega, by omega, rfl⟩
  have hmn : (Kernel.Coc.blockOf (2 ^ lg) step w n b x u).1 ∈ ((Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).map
      fun j => Kernel.Coc.keyAt w x (b * 2 ^ lg + j)).toList := by
    show Array.foldl (Kernel.Coc.least u) _ _ ∈ _
    rw [← Array.foldl_toList]
    have h0 : Kernel.Coc.keyAt w x (b * 2 ^ lg) ∈ ((Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).map
        fun j => Kernel.Coc.keyAt w x (b * 2 ^ lg + j)).toList := by
      simp only [Array.toList_map, Array.toList_range, List.mem_map, List.mem_range]
      exact ⟨0, by omega, rfl⟩
    rcases List.mem_cons.1 (foldl_pick (fun p q => rank (ordBot u) p ≤ rank (ordBot u) q) (fun _ _ _ => Nat.le_trans)
      (Kernel.Coc.least u) _ (Kernel.Coc.keyAt w x (b * 2 ^ lg)) fun p _ q _ => least_pick u p q).1 with h | h
    · rw [h]; exact h0
    · exact h
  obtain ⟨j0, h0a, h0b, h0c, h0k⟩ := hK _ hmn
  have e : Kernel.Coc.planBlock lg step w n x .empty b u z wd = ((Kernel.Coc.blockOf (2 ^ lg) step w n b x u).1,
      (Kernel.Coc.blockOf (2 ^ lg) step w n b x u).2.1, (Kernel.Coc.blockOf (2 ^ lg) step w n b x u).2.2.1,
      (Kernel.Coc.blockOf (2 ^ lg) step w n b x u).1, max (Kernel.Coc.blockOf (2 ^ lg) step w n b x u).2.2.2 (min wd 64)) := by
    unfold Kernel.Coc.planBlock; simp only [bitAt_empty]; exact if_neg (by rw [Array.any_eq_true]; simp)
  rw [e]; dsimp only
  exact ⟨Nat.le_refl _, Nat.max_le.2 ⟨(hbo j0 h0a h0b h0c).2.2, Nat.min_le_right _ _⟩, ⟨j0, h0a, h0b, h0c, h0k⟩,
    fun i h1 h2 h3 => ⟨(hbo i h1 h2 h3).1,
      Nat.lt_of_lt_of_le (hbo i h1 h2 h3).2.1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))⟩⟩

/-- A row of block `b` that is null makes the block's null test (`planBlock`'s condition) true. -/
theorem any_nul_of (lg n : Nat) (nul : ByteArray) (b j : Nat) (h1 : b * 2 ^ lg ≤ j) (h2 : j < b * 2 ^ lg + 2 ^ lg)
    (h3 : j < n) (hj : Column.bitAt nul j = true) :
    (Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).any (fun j => Column.bitAt nul (b * 2 ^ lg + j)) = true :=
  Array.any_eq_true.2 ⟨j - b * 2 ^ lg, by simp only [Array.size_range]; omega, by
    simp only [Array.getElem_range]; rw [Nat.add_sub_cancel' h1]; exact hj⟩

/-- A block holding no null is planned as in a column with none: `planBlock`'s null branch is its one reader of
`nul`. -/
theorem planBlock_plain (lg : Nat) (step : UInt64) (w n : Nat) (x nul : ByteArray) (b : Nat) (u : Bool) (z : Int64)
    (h : (Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).any
      (fun j => Column.bitAt nul (b * 2 ^ lg + j)) = false) (wd : Nat := 0) :
    Kernel.Coc.planBlock lg step w n x nul b u z wd = Kernel.Coc.planBlock lg step w n x .empty b u z wd := by
  simp only [Kernel.Coc.planBlock, h, bitAt_empty, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg]
  rw [Array.any_eq_true]; simp

/-- Block `b`'s plan where it holds a null (`nulBlock`): its frame is its base, its width byte carries `nulAt`'s bit
over a residual width of at most 64, and, `z` being the column's forbidden word (`Int64.minValue` signed, `2^64 - 1`
unsigned), a row that is neither null nor `z` (which a flagged block holds as the null) lies at or above the base in the
rank from `z`, fits the width, and is never at residual 0, the null's code. -/
theorem planBlock_nul (lg : Nat) (step : UInt64) (w n : Nat) (x nul : ByteArray) (b : Nat) (u : Bool) (z : Int64)
    (h : (Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).any
      (fun j => Column.bitAt nul (b * 2 ^ lg + j)) = true) (wd : Nat := 0) :
    (Kernel.Coc.planBlock lg step w n x nul b u z wd).2.2.2.1 = (Kernel.Coc.planBlock lg step w n x nul b u z wd).1 ∧
    128 ≤ (Kernel.Coc.planBlock lg step w n x nul b u z wd).2.2.2.2 ∧
    (Kernel.Coc.planBlock lg step w n x nul b u z wd).2.2.2.2 ≤ 192 ∧
    (z = (if u then -1 else Int64.minValue) →
    ∀ i, b * 2 ^ lg ≤ i → i < b * 2 ^ lg + 2 ^ lg → i < n → Column.bitAt nul i = false →
      Kernel.Coc.keyAt w x i ≠ z →
      rank z (Kernel.Coc.planBlock lg step w n x nul b u z wd).1 ≤ rank z (Kernel.Coc.keyAt w x i) ∧
      (Kernel.Coc.keyAt w x i - (Kernel.Coc.planBlock lg step w n x nul b u z wd).1).toUInt64.toNat / step.toNat <
        2 ^ ((Kernel.Coc.planBlock lg step w n x nul b u z wd).2.2.2.2 % 128) ∧
      (Kernel.Coc.keyAt w x i - (Kernel.Coc.planBlock lg step w n x nul b u z wd).1).toUInt64 ≠ 0) := by
  have e : Kernel.Coc.planBlock lg step w n x nul b u z wd = ((Kernel.Coc.nulBlock (2 ^ lg) step w n b x nul u z).1,
      (Kernel.Coc.nulBlock (2 ^ lg) step w n b x nul u z).2.1, (Kernel.Coc.nulBlock (2 ^ lg) step w n b x nul u z).2.2.1,
      (Kernel.Coc.nulBlock (2 ^ lg) step w n b x nul u z).1, (Kernel.Coc.nulBlock (2 ^ lg) step w n b x nul u z).2.2.2) := by
    simp only [Kernel.Coc.planBlock, h, ↓reduceIte]
  rw [e]; dsimp only
  refine ⟨rfl, ?_⟩
  simp only [Kernel.Coc.nulBlock]
  generalize hks : (((Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).filter fun j =>
      !Column.bitAt nul (b * 2 ^ lg + j)).map (fun j => Kernel.Coc.keyAt w x (b * 2 ^ lg + j))).filter
      (· != z) = ks
  have hmem : ∀ i, b * 2 ^ lg ≤ i → i < b * 2 ^ lg + 2 ^ lg → i < n → Column.bitAt nul i = false →
      Kernel.Coc.keyAt w x i ≠ z → Kernel.Coc.keyAt w x i ∈ ks.toList := fun i h1 h2 h3 h4 h5 => by
    subst hks
    rw [Array.toList_filter, List.mem_filter]
    refine ⟨?_, bne_iff_ne.2 h5⟩
    simp only [Array.toList_map, Array.toList_filter, Array.toList_range, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨i - b * 2 ^ lg, ⟨by omega, by simp [Nat.add_sub_cancel' h1, h4]⟩, by rw [Nat.add_sub_cancel' h1]⟩
  have hnm : ∀ y ∈ ks.toList, y ≠ z := fun y hy => by
    subst hks
    rw [Array.toList_filter, List.mem_filter] at hy
    exact bne_iff_ne.1 hy.2
  have ha0 : ks.isEmpty = false → ks.getD 0 0 ∈ ks.toList := fun hne => by
    have h0 : 0 < ks.size := Nat.pos_of_ne_zero fun h => by simp [Array.isEmpty, h] at hne
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0]
    exact List.getElem_mem (by simpa using h0)
  generalize ks.getD 0 0 = a0 at ha0 ⊢
  simp only [← Array.foldl_toList]
  generalize hmn : List.foldl (Kernel.Coc.least u) a0 ks.toList = mn
  generalize hmx : List.foldl (Kernel.Coc.most u) a0 ks.toList = mx
  generalize hf : (if ks.isEmpty then mn else mn - 1) = f
  have hR := lt_widthFor ((mx - f).toUInt64.toNat / step.toNat)
  have hd64 := widthFor_le ((mx - f).toUInt64.toNat / step.toNat)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (UInt64.toNat_lt _))
  generalize Column.widthFor ((mx - f).toUInt64.toNat / step.toNat) = d at hR hd64 ⊢
  refine ⟨by omega, by omega, fun hz i h1 h2 h3 h4 h5 => ?_⟩
  have hk := hmem i h1 h2 h3 h4 h5
  have hne : ks.isEmpty = false := by
    cases hl : ks.toList with
    | nil => rw [hl] at hk; cases hk
    | cons _ _ => simp [Array.isEmpty, ← Array.length_toList, hl]
  have hall : ∀ y ∈ a0 :: ks.toList, y ≠ z := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hnm _ (ha0 hne)
    · exact hnm _ hy
  have pm := foldl_pick (fun p q => rank z p ≤ rank z q) (fun _ _ _ => Nat.le_trans) (Kernel.Coc.least u) ks.toList a0
    fun p hp q hq => least_pick_z u z hz p q (hall p hp) (hall q hq)
  have px := foldl_pick (fun p q => rank z q ≤ rank z p) (fun _ _ _ h h' => Nat.le_trans h' h) (Kernel.Coc.most u)
    ks.toList a0 fun p hp q hq => most_pick_z u z hz p q (hall p hp) (hall q hq)
  rw [hmn] at pm; rw [hmx] at px
  have a : rank z mn ≤ rank z (Kernel.Coc.keyAt w x i) := pm.2 _ (List.mem_cons_of_mem _ hk)
  have c : rank z (Kernel.Coc.keyAt w x i) ≤ rank z mx := px.2 _ (List.mem_cons_of_mem _ hk)
  -- the least value is no `z`, so the base `mn - 1` is one rank below it and every value is above the base
  have hf1 : rank z f = rank z mn - 1 := by
    rw [← hf, hne, if_neg Bool.false_ne_true]; exact rank_pred z mn (rank_pos z mn (hall _ pm.1))
  have hm0 := rank_pos z mn (hall _ pm.1)
  have hr := rank_sub z f (Kernel.Coc.keyAt w x i) (by omega)
  have hRm := rank_sub z f mx (by omega)
  refine ⟨by omega, ?_, fun h0 => ?_⟩
  · rw [show (128 + d) % 128 = d by omega]
    exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hR
  · have := congrArg UInt64.toNat h0; rw [hr] at this; simp at this; omega

/-- A pack laid block by block, block `b`'s residuals at the width the metadata `M` declares for it, ends where `M`'s
block starts say the last block does, and holds each block's residuals at that block's start. -/
theorem pack_blockStart {E : Type} (M : ByteArray) (B : Nat) (hB : Column.blk M = B) (bs : Array E) (d : E → Nat)
    (hnb : Column.nblk M = bs.size) (hd : ∀ b (h : b < bs.size), Column.widthAt M b = d bs[b])
    (f : ByteArray × Nat → E → ByteArray × Nat) (Q : Nat → E → Nat → UInt64)
    (hf : ∀ a m e, f (a, m) e = (a ++ Kernel.Coc.packRes B (d e) (Q m e), m + 1)) :
    (bs.foldl f (ByteArray.empty, 0)).1.size = Column.blockStart M (Column.nblk M) ∧
    ∀ i (h : i < bs.size), ∀ k < (Kernel.Coc.packRes B (d bs[i]) (Q i bs[i])).size,
      (bs.foldl f (ByteArray.empty, 0)).1[Column.blockStart M i + k]? = (Kernel.Coc.packRes B (d bs[i]) (Q i bs[i]))[k]? := by
  have h := pack_fold0 f (fun m e => Kernel.Coc.packRes B (d e) (Q m e)) hf (Column.blockStart M) bs.toList
    (by rw [Column.blockStart, Nat.fold_zero])
    (fun c h => by rw [packRes_size, blockStart_succ, hB, hd c (by simpa using h)]; simp)
  rw [Array.foldl_toList] at h
  simp only [Array.length_toList, Array.getElem_toList] at h
  exact ⟨by rw [h.1, hnb], h.2⟩

/-- A block's width byte, null or not: below 193, its residual width (`% 128`) at most 64. -/
theorem planBlock_byte (lg : Nat) (step : UInt64) (w n : Nat) (x nul : ByteArray) (b : Nat) (u : Bool) (z : Int64)
    (hb : b * 2 ^ lg < n) (wd : Nat := 0) :
    (Kernel.Coc.planBlock lg step w n x nul b u z wd).2.2.2.2 ≤ 192 ∧
      (Kernel.Coc.planBlock lg step w n x nul b u z wd).2.2.2.2 % 128 ≤ 64 := by
  cases hA : (Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).any (fun j => Column.bitAt nul (b * 2 ^ lg + j))
  · rw [planBlock_plain lg step w n x nul b u z hA wd]; have := (planBlock_bounds lg step w n x b u z hb wd).2.1; omega
  · obtain ⟨-, h1, h2, -⟩ := planBlock_nul lg step w n x nul b u z hA wd; omega

/-- **The encoder model reads back element by element**, at any block size `2 ^ lg` the layout admits: a null row reads
`none`, any other `some` of its key. `u`, `z`: the column's order and forbidden word (`hz`). `hm`: a flagged block writes `z` as the null, so such a key
reads so.
`hstep`, `hdvd`: a step other than 1 takes no null and divides the differences of the ranks of the keys of `i`'s block. -/
theorem foROpt_encode (lg : Nat) (hlg : 6 ≤ lg ∧ lg ≤ 16) (step : UInt64) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8)
    (x nul : ByteArray) (u : Bool) (z : Int64) (hz : z = if u then -1 else Int64.minValue) (i : Nat) (hi : i < x.size / w)
    (hm : Column.bitAt nul i = false → Kernel.Coc.keyAt w x i ≠ z ∨
      ∀ j, i / 2 ^ lg * 2 ^ lg ≤ j → j < i / 2 ^ lg * 2 ^ lg + 2 ^ lg → j < x.size / w → Column.bitAt nul j = false)
    (hstep : step = 1 ∨ ∀ j < x.size / w, Column.bitAt nul j = false)
    (hdvd : ∀ j < x.size / w, j / 2 ^ lg = i / 2 ^ lg →
      (step.toNat : Int) ∣ (rank (ordBot u) (Kernel.Coc.keyAt w x j) : Int) - rank (ordBot u) (Kernel.Coc.keyAt w x i))
    (wd : Array Nat := #[]) :
    Column.foROpt (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1 (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).2
      (Column.blockStarts (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1) i =
      if Column.bitAt nul i then none else some (Kernel.Coc.keyAt w x i).toUInt64 := by
  have hwt : w.toUSize.toNat = w := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Nat.toUSize, h] <;> omega
  have hBp : 0 < 2 ^ lg := Nat.two_pow_pos _
  unfold Kernel.Coc.encodeAt
  simp only [hwt, Nat.one_shiftLeft]
  generalize hn : x.size / w = n at *
  have hpb := fun b hb => planBlock_bounds lg step w n x b u z hb (wd.getD b 0)
  have hpp := fun b h => planBlock_plain lg step w n x nul b u z h (wd.getD b 0)
  have hpn := fun b h => planBlock_nul lg step w n x nul b u z h (wd.getD b 0)
  have hpy := fun b hb => planBlock_byte lg step w n x nul b u z hb (wd.getD b 0)
  -- every frame is its block's base
  have hfb : ∀ c, (Kernel.Coc.planBlock lg step w n x nul c u z (wd.getD c 0)).2.2.2.1 =
      (Kernel.Coc.planBlock lg step w n x nul c u z (wd.getD c 0)).1 :=
    fun c => by unfold Kernel.Coc.planBlock; dsimp only; split <;> rfl
  generalize hblk : (fun b => Kernel.Coc.planBlock lg step w n x nul b u z (wd.getD b 0)) = blk
  have e : ∀ c, Kernel.Coc.planBlock lg step w n x nul c u z (wd.getD c 0) = blk c := fun c => hblk ▸ rfl
  simp only [e] at hpp hpn hpy hfb
  generalize hbs : Array.map blk (Array.range ((n + 2 ^ lg - 1) / 2 ^ lg)) = bs
  have hbsz : bs.size = (n + 2 ^ lg - 1) / 2 ^ lg := by rw [← hbs]; simp
  have hbget : ∀ b (h : b < bs.size), bs[b] = blk b := by
    intro b h; subst hbs; simp only [Array.getElem_map, Array.getElem_range]
  have hib : i / 2 ^ lg < bs.size := hbsz ▸ lt_cdiv hBp hi
  -- the metadata
  have hMr := foRMeta_reads lg (Nat.lt_of_le_of_lt hlg.2 (by decide)) (Kernel.Coc.sumNul w) n
    (bs.map fun x => (x.1.toUInt64, x.2.1.toUInt64, x.2.2.1, x.2.2.2.2)) step (fun b h => by
      simp only [Array.size_map] at h; simp only [Array.getElem_map]; rw [hbget b h]
      exact Nat.lt_of_le_of_lt (hpy b (mul_lt_of_lt_cdiv hBp (hbsz ▸ h))).1 (by decide))
  generalize Kernel.Coc.foRMeta lg (Kernel.Coc.sumNul w) n _ step = M at hMr ⊢
  obtain ⟨hnb, hlgM, hstM, hMb⟩ := hMr
  -- the pair, not `by omega`: omega's proof of this `∧` goal depends on `Classical.choice`
  have hBM : Column.blk M = 2 ^ lg := by rw [blk_of_lgAt M ⟨hlgM ▸ hlg.1, hlgM ▸ hlg.2⟩, hlgM]
  simp only [Array.size_map] at hnb hMb
  -- the residuals, at each block's width `% 128`
  have hQ := pack_blockStart M (2 ^ lg) hBM bs (·.2.2.2.2 % 128) hnb
    (fun c h => by rw [Column.widthAt, (hMb c h).2]; simp)
    (fun (a : ByteArray × Nat) (e : Int64 × Int64 × UInt64 × Int64 × Nat) =>
      (a.1 ++ Kernel.Coc.packRes (2 ^ lg) (e.2.2.2.2 % 128) fun j =>
        if (decide (a.2 * 2 ^ lg + j < n) && (Column.bitAt nul (a.2 * 2 ^ lg + j) ||
            decide (128 ≤ e.2.2.2.2) && Kernel.Coc.keyAt w x (a.2 * 2 ^ lg + j) == z)) = true then
          0 else
        (if a.2 * 2 ^ lg + j < n then Kernel.Coc.keyAt w x (a.2 * 2 ^ lg + j) - e.2.2.2.1 else 0).toUInt64 / step,
        a.2 + 1))
    (fun m (e : Int64 × Int64 × UInt64 × Int64 × Nat) j =>
      if (decide (m * 2 ^ lg + j < n) && (Column.bitAt nul (m * 2 ^ lg + j) ||
          decide (128 ≤ e.2.2.2.2) && Kernel.Coc.keyAt w x (m * 2 ^ lg + j) == z)) = true then
        0 else
      (if m * 2 ^ lg + j < n then Kernel.Coc.keyAt w x (m * 2 ^ lg + j) - e.2.2.2.1 else 0).toUInt64 / step)
    (fun a m e => rfl)
  generalize (Array.foldl _ (ByteArray.empty, 0) bs).1 = pack at hQ ⊢
  -- element `i`'s block
  have hi1 : i / 2 ^ lg * 2 ^ lg ≤ i := Nat.div_mul_le_self _ _
  have hi2 : i < i / 2 ^ lg * 2 ^ lg + 2 ^ lg := by
    have := Nat.mod_add_div' i (2 ^ lg); have := Nat.mod_lt i hBp; omega
  have hic : i / 2 ^ lg * 2 ^ lg < n := Nat.lt_of_le_of_lt hi1 hi
  have hd64 := (hpy _ hic).2
  have h2 : Column.baseAt M (i / 2 ^ lg) = (blk (i / 2 ^ lg)).1.toUInt64 := by
    rw [(hMb _ hib).1]; simp [hbget _ hib]
  have h3 : Column.widthByte M (i / 2 ^ lg) = (blk (i / 2 ^ lg)).2.2.2.2 := by
    rw [(hMb _ hib).2]; simp [hbget _ hib]
  have hibM : i / 2 ^ lg < Column.nblk M := by rw [hnb]; exact hib
  have hP : ∀ k < 2 ^ lg * ((blk (i / 2 ^ lg)).2.2.2.2 % 128) / 8,
      pack[Column.blockStart M (i / 2 ^ lg) + k]? =
      (Kernel.Coc.packRes (2 ^ lg) ((blk (i / 2 ^ lg)).2.2.2.2 % 128) fun j =>
        if (decide (i / 2 ^ lg * 2 ^ lg + j < n) && (Column.bitAt nul (i / 2 ^ lg * 2 ^ lg + j) ||
            decide (128 ≤ (blk (i / 2 ^ lg)).2.2.2.2) &&
              Kernel.Coc.keyAt w x (i / 2 ^ lg * 2 ^ lg + j) == z)) = true then
          0 else
        (if i / 2 ^ lg * 2 ^ lg + j < n then
          Kernel.Coc.keyAt w x (i / 2 ^ lg * 2 ^ lg + j) - (blk (i / 2 ^ lg)).2.2.2.1 else 0).toUInt64 / step)[k]? := by
    intro k hk
    have hq := hQ.2 (i / 2 ^ lg) hib k (by rw [packRes_size, hbget _ hib]; exact hk)
    rwa [hbget _ hib] at hq
  have hres := resAt_packRes (2 ^ lg) _ (hBM ▸ blk_dvd8 M) hd64 _ pack _ hP (i % 2 ^ lg) (Nat.mod_lt _ hBp)
  simp only [Nat.div_add_mod'] at hres
  unfold Column.foROpt Column.foRNul
  simp only [hBM, blockStarts_get M (Nat.le_of_lt hibM), Column.nulAt, Column.widthAt, h3, hres]
  rw [foRBits_of M pack i (2 ^ lg) hBM _ _ _ (Nat.le_of_lt hibM) hd64 h2 (by rw [Column.widthAt, h3]) hP]
  simp only [Nat.div_add_mod', hstM]
  cases hA : (Array.range (min (i / 2 ^ lg * 2 ^ lg + 2 ^ lg) n - i / 2 ^ lg * 2 ^ lg)).any
      (fun k => Column.bitAt nul (i / 2 ^ lg * 2 ^ lg + k))
  · -- no null in the block: unflagged, and every key is inside the frame
    have hni : Column.bitAt nul i = false := by
      cases h : Column.bitAt nul i
      · rfl
      · rw [any_nul_of lg n nul _ i hi1 hi2 hi h] at hA; cases hA
    have hb := (hpb _ hic).2.2.2 i hi1 hi2 hi
    rw [← hpp _ hA] at hb
    have h64 := (hpb _ hic).2.1
    rw [← hpp _ hA] at h64
    have h128 : ¬ 128 ≤ (blk (i / 2 ^ lg)).2.2.2.2 := by omega
    have hlt : ((Kernel.Coc.keyAt w x i - (blk (i / 2 ^ lg)).2.2.2.1).toUInt64 / step).toNat <
        2 ^ ((blk (i / 2 ^ lg)).2.2.2.2 % 128) := by
      rw [UInt64.toNat_div, Nat.mod_eq_of_lt (a := (blk (i / 2 ^ lg)).2.2.2.2) (by omega)]; exact hb.2
    rw [decide_eq_false h128]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hni, Bool.or_false, Bool.and_false]
    -- the block's minimum is one of its keys, so `step` divides each key's difference from it
    obtain ⟨j, hj1, hj2, hj3, hjk⟩ := (hpb _ hic).2.2.1
    rw [← hpp _ hA] at hjk
    have hdm := hdvd j hj3 (Nat.div_eq_of_lt_le hj1 (by rw [Nat.succ_mul]; exact hj2))
    rw [hjk, ← Int.dvd_neg, Int.neg_sub, ← Int.natCast_sub hb.1] at hdm
    rw [if_pos hi, Nat.mod_eq_of_lt hlt, Nat.toUInt64_eq, UInt64.ofNat_toNat, hfb,
      frame_add_residual _ _ _ (by rw [rank_sub _ _ _ hb.1]; exact Int.ofNat_dvd.mp hdm)]
  · obtain ⟨hf, h128, -, hk⟩ := hpn _ hA
    -- a flagged block holds a null, so the step is 1
    obtain rfl : step = 1 := hstep.resolve_right fun h => by
      obtain ⟨k, hk1, hb1⟩ := Array.any_eq_true.1 hA
      simp only [Array.size_range, Array.getElem_range] at hk1 hb1
      rw [h (i / 2 ^ lg * 2 ^ lg + k) (by omega)] at hb1
      cases hb1
    simp only [UInt64.div_one, UInt64.toNat_one, Nat.div_one, UInt64.one_mul] at hk hP hres ⊢
    rw [decide_eq_true h128]
    cases hni : Column.bitAt nul i
    · have hmin : Kernel.Coc.keyAt w x i ≠ z := (hm hni).resolve_right fun h => by
        obtain ⟨k, hk1, hb1⟩ := Array.any_eq_true.1 hA
        simp only [Array.size_range, Array.getElem_range] at hk1 hb1
        rw [h (i / 2 ^ lg * 2 ^ lg + k) (by omega) (by omega) (by omega)] at hb1
        cases hb1
      obtain ⟨hle, hlt, hne⟩ := hk hz i hi1 hi2 hi hni hmin
      rw [← hf] at hlt hne
      have hR : (if (decide (i < n) && (false || true && Kernel.Coc.keyAt w x i == z)) = true then 0 else
          (if i < n then Kernel.Coc.keyAt w x i - (blk (i / 2 ^ lg)).2.2.2.1 else 0).toUInt64) =
          (Kernel.Coc.keyAt w x i - (blk (i / 2 ^ lg)).2.2.2.1).toUInt64 := by
        rw [if_neg (by simp [hmin]), if_pos hi]
      rw [hR, Nat.mod_eq_of_lt hlt, Nat.toUInt64_eq, UInt64.ofNat_toNat, beq_false_of_ne hne, Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfb, Int64.toUInt64_sub, UInt64.add_comm, UInt64.sub_add_cancel]
    · simp [hi]

/-- **The encoder flags a block only where it holds a null** (owner decision F): block `b`'s `nulAt` bit names a row
`b * 2 ^ lg + j` of the block that is null in `nul`. At every step: no key is read back here. -/
theorem nulAt_encodeAt (lg : Nat) (hlg : 6 ≤ lg ∧ lg ≤ 16) (step : UInt64) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8)
    (x nul : ByteArray) (u : Bool) (z : Int64) (b : Nat) (hb : b * 2 ^ lg < x.size / w) {wd : Array Nat}
    (h : Column.nulAt (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1 b = true) :
    ∃ j < 2 ^ lg, b * 2 ^ lg + j < x.size / w ∧ Column.bitAt nul (b * 2 ^ lg + j) = true := by
  have hwt : w.toUSize.toNat = w := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Nat.toUSize, h] <;> omega
  have hBp : 0 < 2 ^ lg := Nat.two_pow_pos _
  unfold Kernel.Coc.encodeAt at h
  simp only [hwt, Nat.one_shiftLeft] at h
  generalize x.size / w = n at *
  cases hA : (Array.range (min (b * 2 ^ lg + 2 ^ lg) n - b * 2 ^ lg)).any (fun j => Column.bitAt nul (b * 2 ^ lg + j))
  · exfalso
    have hpb := fun c hc => planBlock_bounds lg step w n x c u z hc (wd.getD c 0)
    have hpp := fun c hc => planBlock_plain lg step w n x nul c u z hc (wd.getD c 0)
    have hpy := fun c hc => planBlock_byte lg step w n x nul c u z hc (wd.getD c 0)
    generalize hblk : (fun b => Kernel.Coc.planBlock lg step w n x nul b u z (wd.getD b 0)) = blk at h
    have e : ∀ c, Kernel.Coc.planBlock lg step w n x nul c u z (wd.getD c 0) = blk c := fun c => hblk ▸ rfl
    simp only [e] at hpp hpy
    generalize hbs : Array.map blk (Array.range ((n + 2 ^ lg - 1) / 2 ^ lg)) = bs at h
    have hbsz : bs.size = (n + 2 ^ lg - 1) / 2 ^ lg := by rw [← hbs]; simp
    have hbget : ∀ c (h : c < bs.size), bs[c] = blk c := by
      intro c h; subst hbs; simp only [Array.getElem_map, Array.getElem_range]
    have hib : b < bs.size := hbsz ▸ (Nat.le_div_iff_mul_le hBp).2 (by rw [Nat.succ_mul]; omega)
    have hMr := foRMeta_reads lg (Nat.lt_of_le_of_lt hlg.2 (by decide)) (Kernel.Coc.sumNul w) n
      (bs.map fun x => (x.1.toUInt64, x.2.1.toUInt64, x.2.2.1, x.2.2.2.2)) step (fun c h => by
        simp only [Array.size_map] at h; simp only [Array.getElem_map]; rw [hbget c h]
        exact Nat.lt_of_le_of_lt (hpy c (mul_lt_of_lt_cdiv hBp (hbsz ▸ h))).1 (by decide))
    generalize Kernel.Coc.foRMeta lg (Kernel.Coc.sumNul w) n _ step = M at hMr h
    obtain ⟨-, -, -, hMb⟩ := hMr
    have h3 : Column.widthByte M b = (blk b).2.2.2.2 := by
      rw [(hMb b (by simpa using hib)).2]; simp [hbget _ hib]
    rw [Column.nulAt, h3, hpp b hA] at h
    have := (hpb b hb).2.1
    simp only [decide_eq_true_eq] at h; omega
  · obtain ⟨j, hj, hj'⟩ := Array.any_eq_true.1 hA
    simp only [Array.size_range, Array.getElem_range] at hj hj'
    exact ⟨j, by omega, by omega, hj'⟩

/-- `foROpt_encode` without a null: every element reads back as its key. -/
theorem foRBits_encode (lg : Nat) (hlg : 6 ≤ lg ∧ lg ≤ 16) (step : UInt64) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8)
    (x : ByteArray) (i : Nat) (hi : i < x.size / w)
    (hdvd : ∀ j < x.size / w, j / 2 ^ lg = i / 2 ^ lg →
      (step.toNat : Int) ∣ (Kernel.Coc.keyAt w x j).toInt - (Kernel.Coc.keyAt w x i).toInt) :
    Column.foRBits (Kernel.Coc.encodeAt lg step w.toUSize x).1 (Kernel.Coc.encodeAt lg step w.toUSize x).2
      (Column.blockStarts (Kernel.Coc.encodeAt lg step w.toUSize x).1) i =
      (Kernel.Coc.keyAt w x i).toUInt64 := by
  have h := foROpt_encode lg hlg step w hw0 hw x .empty false Int64.minValue rfl i hi
    (fun _ => Or.inr fun j _ _ _ => bitAt_empty j) (Or.inr fun j _ => bitAt_empty j) fun j hj hb => by
      simpa only [ordBot, Bool.false_eq_true, ↓reduceIte, rank_min, Int.add_sub_add_right] using hdvd j hj hb
  simp only [Column.foROpt, bitAt_empty, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · exact Option.some.inj h

/-- **The Frame-of-Reference round trip, element by element**, over `foRBits` and the dense bits: element `i` of
the encoded `x` agrees with `x`'s on the low `8 * w` bits. -/
theorem foRBits_encode_bits (lg : Nat) (hlg : 6 ≤ lg ∧ lg ≤ 16) (step : UInt64) (w : Nat) (hw1 : 1 < w) (hw : w ≤ 8)
    (x : ByteArray) (i : Nat) (hi : i < x.size / w)
    (hdvd : ∀ j < x.size / w, j / 2 ^ lg = i / 2 ^ lg →
      (step.toNat : Int) ∣ (Kernel.Coc.keyAt w x j).toInt - (Kernel.Coc.keyAt w x i).toInt) :
    (Column.foRBits (Kernel.Coc.encodeAt lg step w.toUSize x).1 (Kernel.Coc.encodeAt lg step w.toUSize x).2
      (Column.blockStarts (Kernel.Coc.encodeAt lg step w.toUSize x).1) i).toNat % 2 ^ (8 * w) =
      (Column.bitsAt x (i * w) w).toNat := by
  rw [foRBits_encode lg hlg step w (by omega) hw x i hi hdvd]
  exact sext_bits w (by omega) hw _ (bitsAt_lt _ _ _ hw)

/-- At a whole-byte lane `8c`, `Column.resAt` at element `j` is the `c` bytes from `c·j`, as
`Column.bitsAt` reads them: each byte's term is that byte shifted into place, nothing cut off. -/
theorem resAt_lane (P : ByteArray) (c j : Nat) (hc : c ≤ 8) :
    Column.resAt P 0 (8 * c) j = Column.bitsAt P (c * j) c := by
  have hm : j * (8 * c) = 8 * (c * j) := by rw [Nat.mul_left_comm, Nat.mul_comm j c]
  unfold Column.resAt
  generalize hq : c * j = q
  rw [hm, hq, show (8 * q + 8 * c + 7) / 8 - 8 * q / 8 = c by omega, show 8 * q / 8 = q by omega]
  suffices h : ∀ t ≤ c, (List.range' q t).foldl (fun acc k =>
      acc ||| ((P[0 + k]?.getD 0).toNat * 2 ^ (8 * k) / 2 ^ (8 * q) % 2 ^ (8 * c)).toUInt64) 0 =
      Column.bitsAt P q t from h c (Nat.le_refl c)
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range'_concat, List.foldl_append, ih (by omega), Column.bitsAt_succ]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
    congr 1
    generalize (P[q + t]?.getD 0) = b
    have hb := b.toNat_lt
    rw [show 8 * (q + t) = 8 * q + 8 * t by omega, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_comm b.toNat, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    have h1 : b.toNat * 2 ^ (8 * t) < 2 ^ (8 * c) :=
      Nat.lt_of_lt_of_le (by rw [show 8 * (t + 1) = 8 + 8 * t by omega, Nat.pow_add]; exact
        Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ (8 * (t + 1)) ≤ 2 ^ (8 * c))
    rw [Nat.mod_eq_of_lt h1, ← UInt64.toNat_inj]
    have h64 : 2 ^ (8 * c) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.shiftLeft_eq, show 8 * t % 64 = 8 * t by omega, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h64)]

/-- `Nat.fold` of a step that ignores the bound is the `List.foldl` over `List.range`. -/
theorem fold_eq_foldl_range {α : Type} (n : Nat) (g : Nat → α → α) (a : α) :
    Nat.fold n (fun i _ acc => g i acc) a = (List.range n).foldl (fun acc i => g i acc) a := by
  induction n with
  | zero => rw [Nat.fold_zero, List.range_zero, List.foldl_nil]
  | succ n ih => simp only [Nat.fold_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **`idAt` inverts `packIds` at a whole-byte lane** `8c`, for an id the lane holds. -/
theorem idAt_packIds_lane (c n : Nat) (f : Nat → Nat) (hc : 1 ≤ c) (hc8 : c ≤ 8) {i : Nat} (hi : i < n)
    (hf : f i < 2 ^ (8 * c)) : Column.idAt (Column.packIds (8 * c) n f) (8 * c) i = f i := by
  unfold Column.idAt Column.packIds
  rw [if_pos (by omega : 8 ≤ 8 * c), show 8 * c / 8 = c by omega,
    fold_eq_foldl_range (g := fun i acc => Column.pushBits acc (f i).toUInt64 c), resAt_lane _ _ _ hc8]
  have := (foldl_pushBits (fun i => (f i).toUInt64) c hc8 (List.range n)
    (ByteArray.emptyWithCapacity (n * c))).2.2 i (by simpa using hi)
  have he : (ByteArray.emptyWithCapacity (n * c)).size = 0 := rfl
  simp only [List.getElem_range, he, Nat.zero_add] at this
  rw [this]
  have hf64 := Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ (8 * c) ≤ 2 ^ 64)
  simp [Nat.mod_eq_of_lt hf64, Nat.mod_eq_of_lt hf]

/-- A fold that pushes one byte per element lays those bytes after the seed's, in order. -/
theorem foldl_push_data (B : Nat → UInt8) : ∀ (l : List Nat) (a : ByteArray),
    (l.foldl (fun acc k => acc.push (B k)) a).data.toList = a.data.toList ++ l.map B
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_push_data B l]
    simp only [ByteArray.push, Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]

/-- At a sub-byte lane `w` of `per = 8 / w` fields to a byte, `Column.resAt` at field `r` of byte `q` is
that byte's bits `[r·w, r·w + w)`: the residual's one-byte range is exactly byte `q`. -/
theorem resAt_sub (B : Nat → UInt8) (M w per q r : Nat)
    (hw : w = 1 ∧ per = 8 ∨ w = 2 ∧ per = 4 ∨ w = 4 ∧ per = 2) (hr : r < per) (hq : q < M) :
    (Column.resAt (Nat.fold M (fun k _ acc => acc.push (B k)) (ByteArray.emptyWithCapacity M)) 0 w
      (q * per + r)).toNat = (B q).toNat / 2 ^ (r * w) % 2 ^ w := by
  rw [show Nat.fold M (fun k _ acc => acc.push (B k)) (ByteArray.emptyWithCapacity M) =
    (List.range M).foldl (fun acc k => acc.push (B k)) (ByteArray.emptyWithCapacity M) from fold_eq_foldl_range M _ _]
  have hd := foldl_push_data B (List.range M) (ByteArray.emptyWithCapacity M)
  generalize (List.range M).foldl (fun acc k => acc.push (B k)) (ByteArray.emptyWithCapacity M) = P at hd
  have h3 : (q * per + r) * w = 8 * q + r * w := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hw1 : 1 ≤ w := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hrw : r * w + w ≤ 8 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h1 : (q * per + r) * w / 8 = q := Nat.div_eq_of_lt_le (by rw [h3]; omega) (by rw [h3]; omega)
  have h2 : ((q * per + r) * w + w + 7) / 8 = q + 1 := Nat.div_eq_of_lt_le (by rw [h3]; omega) (by rw [h3]; omega)
  have hget : P[0 + q]? = some (B q) := by
    have he : (ByteArray.emptyWithCapacity M).data.toList = [] := rfl
    rw [he, List.nil_append] at hd
    have hs : P.size = M := by rw [ByteArray.size, ← Array.length_toList, hd, List.length_map, List.length_range]
    rw [Nat.zero_add, getElem?_pos P _ (by omega), ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList]
    simp only [hd, List.getElem_map, List.getElem_range]
  unfold Column.resAt
  rw [h2, h1, Nat.add_sub_cancel_left, List.range'_one]
  simp only [List.foldl_cons, List.foldl_nil, hget, Option.getD_some]
  rw [h3, Nat.pow_add, Nat.mul_comm, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  have hlt : (B q).toNat / 2 ^ (r * w) % 2 ^ w < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [UInt64.zero_or, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

/-- Field `j` of a byte ORed from `per` fields `u j` of `w` bits each, field `j` at bit `j·w`, is `u j`.
By `decide` over every field value: `per` fields of `w` bits are 256 bytes at each width. -/
theorem byte_field (w per : Nat) (hw : w = 1 ∧ per = 8 ∨ w = 2 ∧ per = 4 ∨ w = 4 ∧ per = 2) (u : Nat → Nat)
    (hu : ∀ j < per, u j < 2 ^ w) {j : Nat} (hj : j < per) :
    (Nat.fold per (fun j _ b => b ||| (u j).toUInt8 <<< (j * w).toUInt8) (0 : UInt8)).toNat / 2 ^ (j * w) %
      2 ^ w = u j := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 := List.mem_range.2 (hu 0 (by decide)); have h1 := List.mem_range.2 (hu 1 (by decide)); have h2 := List.mem_range.2 (hu 2 (by decide))
    have h3 := List.mem_range.2 (hu 3 (by decide)); have h4 := List.mem_range.2 (hu 4 (by decide)); have h5 := List.mem_range.2 (hu 5 (by decide))
    have h6 := List.mem_range.2 (hu 6 (by decide)); have h7 := List.mem_range.2 (hu 7 (by decide))
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.reduceMul]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    all_goals
      generalize u 0 = a0 at *; generalize u 1 = a1 at *; generalize u 2 = a2 at *; generalize u 3 = a3 at *
      generalize u 4 = a4 at *; generalize u 5 = a5 at *; generalize u 6 = a6 at *; generalize u 7 = a7 at *
      revert a7 h7; revert a6 h6; revert a5 h5; revert a4 h4; revert a3 h3; revert a2 h2; revert a1 h1; revert a0 h0
      decide +kernel
  · have h0 := List.mem_range.2 (hu 0 (by decide)); have h1 := List.mem_range.2 (hu 1 (by decide)); have h2 := List.mem_range.2 (hu 2 (by decide))
    have h3 := List.mem_range.2 (hu 3 (by decide))
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.reduceMul]
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals
      generalize u 0 = a0 at *; generalize u 1 = a1 at *; generalize u 2 = a2 at *; generalize u 3 = a3 at *
      revert a3 h3; revert a2 h2; revert a1 h1; revert a0 h0
      decide +kernel
  · have h0 := List.mem_range.2 (hu 0 (by decide)); have h1 := List.mem_range.2 (hu 1 (by decide))
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.reduceMul]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals
      generalize u 0 = a0 at *; generalize u 1 = a1 at *
      revert a1 h1; revert a0 h0
      decide +kernel

/-- `packIds`' guard on the last byte's tail fields, moved inside the shift so `byte_field` applies. -/
theorem ite_shift (c : Prop) [Decidable c] (a : Nat) (s : UInt8) :
    (if c then a.toUInt8 <<< s else 0) = (if c then a else 0).toUInt8 <<< s := by
  split <;> simp

/-- **`idAt` inverts `packIds` at a sub-byte lane** 1, 2 or 4, for an id the lane holds. -/
theorem idAt_packIds_sub {w n i : Nat} {f : Nat → Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (hi : i < n) (hf : f i < 2 ^ w) : Column.idAt (Column.packIds w n f) w i = f i := by
  simp only [Column.idAt, Column.packIds, if_neg (show ¬ 8 ≤ w by omega), if_neg (show w ≠ 0 by omega), ite_shift]
  obtain ⟨per, hper, hwp⟩ : ∃ per, 8 / w = per ∧ (w = 1 ∧ per = 8 ∨ w = 2 ∧ per = 4 ∨ w = 4 ∧ per = 2) := by
    rcases hw with rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩
  rw [hper]
  have hp : 0 < per := by rcases hwp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < per ∧ i = q * per + r := ⟨i / per, i % per, Nat.mod_lt _ hp, (Nat.div_add_mod' _ _).symm⟩
  have hq : q < (n + per - 1) / per :=
    (Nat.le_div_iff_mul_le hp).2 (by rcases hwp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
  rw [resAt_sub _ _ w per q r hwp hr hq,
    byte_field w per hwp _ (fun j _ => by split <;> first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _) hr,
    if_pos hi, Nat.mod_eq_of_lt hf]

/-- **`idAt` inverts `packIds`** at every lane width `Column.laneWidth` answers: `0`, the sub-byte
lanes and every whole-byte lane. -/
theorem idAt_packIds {w n i : Nat} {f : Nat → Nat}
    (hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hi : i < n) (hf : f i < 2 ^ w) : Column.idAt (Column.packIds w n f) w i = f i := by
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show f i = 0 by simpa using hf]; simp [Column.idAt, Column.resAt]
  · exact idAt_packIds_sub (by decide) hi hf
  · exact idAt_packIds_sub (by decide) hi hf
  · exact idAt_packIds_sub (by decide) hi hf
  · exact idAt_packIds_lane 1 n f (by decide) (by decide) hi hf
  · exact idAt_packIds_lane 2 n f (by decide) (by decide) hi hf
  · exact idAt_packIds_lane 4 n f (by decide) (by decide) hi hf
  · exact idAt_packIds_lane 8 n f (by decide) (by decide) hi hf


theorem sum_res (c : UInt64) (l : List UInt64) : ∀ a r : UInt64,
    l.foldl (· + ·) (c * r + a) = c * (r + UInt64.ofNat l.length) + l.foldl (fun s k => s + (k - c)) a := by
  induction l with
  | nil => intro a r; simp
  | cons x tl ih =>
    intro a r
    simp only [List.foldl_cons, List.length_cons]
    have e : c * r + a + x = c * (r + 1) + (a + (x - c)) := by grind
    rw [e, ih, UInt64.ofNat_add]
    congr 1
    grind

/-- The sum of a column's rows folded as `sum ≜ inr° ≫ ⦇0,+⦈` reads them (`Column.foROpt`'s values added, a null
skipped) is `c·k + Σg`: where each value of rows `l` is `c + g i`, `k` the rows that are values, `Σg` their `g`.
`step` is the fold's step, `agg` the count and the sum of `g` beside it. -/
theorem sum_opt_fold (f : Nat → Option UInt64) (g : Nat → UInt64) (c : UInt64) (l : List Nat)
    (hv : ∀ i ∈ l, ∀ v, f i = some v → v = c + g i) : ∀ r a : UInt64,
    l.foldl (fun acc i => match f i with | none => acc | some v => acc + v) (c * r + a) =
      c * (l.foldl (fun p i => match f i with | none => p | some _ => (p.1 + 1, p.2 + g i)) (r, a)).1 +
        (l.foldl (fun p i => match f i with | none => p | some _ => (p.1 + 1, p.2 + g i)) (r, a)).2 := by
  induction l with
  | nil => intro r a; rfl
  | cons i tl ih =>
    intro r a
    have ih := ih fun j hj => hv j (List.mem_cons_of_mem _ hj)
    simp only [List.foldl_cons]
    cases hf : f i with
    | none => exact ih r a
    | some v =>
      have e : c * r + a + v = c * (r + 1) + (a + g i) := by rw [hv i List.mem_cons_self v hf]; grind
      simp only
      rw [e]; exact ih (r + 1) (a + g i)

/-- A sum of values `step` divides is `step` times the sum of the quotients, wrapping at 64 bits. -/
theorem sum_step (step : UInt64) (f : UInt64 → UInt64) (l : List UInt64) (h : ∀ k ∈ l, step * (f k / step) = f k) :
    ∀ a, l.foldl (fun s k => s + f k) (step * a) = step * l.foldl (fun s k => s + f k / step) a := by
  induction l with
  | nil => intro a; rfl
  | cons k tl ih =>
    intro a
    have e : step * a + f k = step * (a + f k / step) := by rw [UInt64.mul_add, h k List.mem_cons_self]
    simp only [List.foldl_cons, e]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

/-- The sum of the keys a flagged block's writer adds, `Coc.nulBlock`'s `bsum`: the base times the count of the rows that
are not null plus `step` times the sum of their residuals, the keys less the base over `step`. `hm`: the writer takes
`Int64.minValue` for the null. `hd`: `step` divides each key less the base. -/
theorem nulBlock_sum (B : Nat) (step : UInt64) (w n b : Nat) (x nul : ByteArray)
    (hm : ∀ j, b * B ≤ j → j < b * B + B → j < n → Column.bitAt nul j = false → Kernel.Coc.keyAt w x j ≠ Int64.minValue)
    (hd : ∀ j, b * B ≤ j → j < b * B + B → j < n → Column.bitAt nul j = false →
      step.toNat ∣ ((Kernel.Coc.keyAt w x j).toUInt64 - (Kernel.Coc.nulBlock B step w n b x nul).1.toUInt64).toNat) :
    (Kernel.Coc.nulBlock B step w n b x nul).2.2.1 =
      (Kernel.Coc.nulBlock B step w n b x nul).1.toUInt64 *
        UInt64.ofNat (((Array.range (min (b * B + B) n - b * B)).filter fun j => !Column.bitAt nul (b * B + j)).size) +
      step * ((((Array.range (min (b * B + B) n - b * B)).filter fun j => !Column.bitAt nul (b * B + j)).map
        fun j => (Kernel.Coc.keyAt w x (b * B + j)).toUInt64).toList.foldl
          (fun s k => s + (k - (Kernel.Coc.nulBlock B step w n b x nul).1.toUInt64) / step) 0) := by
  have h := sum_res (Kernel.Coc.nulBlock B step w n b x nul).1.toUInt64
    (((Array.range (min (b * B + B) n - b * B)).filter fun j => !Column.bitAt nul (b * B + j)).map
      fun j => (Kernel.Coc.keyAt w x (b * B + j)).toUInt64).toList 0 0
  simp only [UInt64.mul_zero, UInt64.zero_add, UInt64.add_zero, Array.length_toList, Array.size_map] at h
  have hs := sum_step step (fun k => k - (Kernel.Coc.nulBlock B step w n b x nul).1.toUInt64)
    (((Array.range (min (b * B + B) n - b * B)).filter fun j => !Column.bitAt nul (b * B + j)).map
      fun j => (Kernel.Coc.keyAt w x (b * B + j)).toUInt64).toList (fun k hk => by
        rw [Array.toList_map, List.mem_map] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        rw [Array.mem_toList_iff, Array.mem_filter, Array.mem_range] at hj
        have := hd (b * B + j) (by omega) (by omega) (by omega) (by simpa using hj.2)
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_mul, UInt64.toNat_div, Nat.mul_div_cancel' this, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]) 0
  rw [UInt64.mul_zero] at hs
  rw [← hs]
  refine Eq.trans ?_ h
  -- the writer's filter of `Int64.minValue` keeps every key
  have hf : (((Array.range (min (b * B + B) n - b * B)).filter fun j => !Column.bitAt nul (b * B + j)).map
      fun j => Kernel.Coc.keyAt w x (b * B + j)).filter (· != Int64.minValue) =
      ((Array.range (min (b * B + B) n - b * B)).filter fun j => !Column.bitAt nul (b * B + j)).map
      fun j => Kernel.Coc.keyAt w x (b * B + j) := by
    rw [Array.filter_eq_self]
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Array.mem_map.1 hk
    rw [Array.mem_filter, Array.mem_range] at hj
    exact bne_iff_ne.2 (hm _ (by omega) (by omega) (by omega) (by simpa using hj.2))
  rw [Array.toList_map, List.foldl_map, Array.foldl_toList]
  unfold Kernel.Coc.nulBlock
  dsimp only
  rw [hf, Array.foldl_map]

end Rel.Verify

