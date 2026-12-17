module

public import Rel.KernelSpec.Encoding
public import Rel.Kernel.Coc
public import Rel.Kernel.Value

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Verify.Alp` the Rel kernels reach; `Rel.Verify.Alp` imports it. -/


namespace Rel.Verify

open Rel









/-- `Coc.encode`'s block count, the one `Column.alpSects` is laid out by. -/
theorem nblk_encode (lg : Nat) (hlg : 6 ≤ lg ∧ lg ≤ 16) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8) (x : ByteArray)
    {nul : ByteArray} (step : UInt64 := 1) (u : Bool := false) (z : Int64 := Int64.minValue) (wd : Array Nat := #[]) :
    Column.nblk (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1 = (x.size / w + 2 ^ lg - 1) / 2 ^ lg ∧
      Column.blk (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1 = 2 ^ lg ∧
      Column.lgAt (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1 = lg ∧
      Column.stepAt (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1 = step := by
  have hwt : w.toUSize.toNat = w := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Nat.toUSize, h] <;> omega
  unfold Kernel.Coc.encodeAt
  simp only [hwt, Nat.one_shiftLeft]
  generalize x.size / w = n
  have hd := fun b hb => planBlock_byte lg step w n x nul b u z hb (wd.getD b 0)
  generalize hblk : (fun b => Kernel.Coc.planBlock lg step w n x nul b u z (wd.getD b 0)) = blk
  have e : ∀ c, Kernel.Coc.planBlock lg step w n x nul c u z (wd.getD c 0) = blk c := fun c => hblk ▸ rfl
  simp only [e] at hd
  have hMr := foRMeta_reads lg (Nat.lt_of_le_of_lt hlg.2 (by decide)) (Kernel.Coc.sumNul w) n
    ((Array.map blk (Array.range ((n + 2 ^ lg - 1) / 2 ^ lg))).map fun x =>
      (x.1.toUInt64, x.2.1.toUInt64, x.2.2.1, x.2.2.2.2)) step (fun b h => by
      simp only [Array.size_map, Array.size_range] at h
      simp only [Array.getElem_map, Array.getElem_range]
      exact Nat.lt_of_le_of_lt (hd b (mul_lt_of_lt_cdiv (Nat.two_pow_pos lg) h)).1 (by decide))
  exact ⟨by rw [hMr.1]; simp, by rw [blk_of_lgAt _ (by rw [hMr.2.1]; exact hlg), hMr.2.1], hMr.2.1, hMr.2.2.1⟩

/-- A column encoded with no null bitmap flags no block (`nulAt_encodeAt`). -/
theorem nulAt_encodeAt_empty (lg : Nat) (hlg : 6 ≤ lg ∧ lg ≤ 16) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8) (x : ByteArray)
    {step : UInt64} {u : Bool} {z : Int64} {wd : Array Nat} (b : Nat)
    (hb : b < Column.nblk (Kernel.Coc.encodeAt lg step w.toUSize x .empty u z wd).1) :
    Column.nulAt (Kernel.Coc.encodeAt lg step w.toUSize x .empty u z wd).1 b = false := by
  rw [(nblk_encode lg hlg w hw0 hw x (nul := .empty) step u z wd).1] at hb
  cases h : Column.nulAt (Kernel.Coc.encodeAt lg step w.toUSize x .empty u z wd).1 b
  · rfl
  · obtain ⟨j, -, -, hj⟩ := nulAt_encodeAt lg hlg step w hw0 hw x .empty u z b (mul_lt_of_lt_cdiv (Nat.two_pow_pos _) hb) h
    rw [bitAt_empty] at hj; cases hj

/-- What the writers guarantee of a Frame-of-Reference column of `n` elements: one block per started
`blk` elements, a pack ending where its last block's residuals do, and no width past 64. -/
structure FoRWF (n : Nat) (md pk : ByteArray) : Prop where
  nblk : Column.nblk md = (n + Column.blk md - 1) / Column.blk md
  size : pk.size = Column.blockStart md (Column.nblk md)
  width : ∀ b < Column.nblk md, Column.widthAt md b ≤ 64

end Rel.Verify


namespace Rel.Verify

open Rel

/-- **The runtime test is the writer's form**: `Kernel.Coc.foRStd` is `FoRWF`. -/
theorem foRStd_iff {n : USize} {md pk : ByteArray} : Kernel.Coc.foRStd n md pk = true ↔ FoRWF n.toNat md pk := by
  simp only [Kernel.Coc.foRStd, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- **What the encoder writes is the writers' form**, at every element width a kernel is instantiated at and every
block size the layout admits: the codec's half of the closure law, a column the codec answers is one every kernel that
reads `foR` through `Coc.foRStd` accepts. -/
theorem foRWF_encodeAt (lg : Nat) (hlg : 6 ≤ lg ∧ lg ≤ 16) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8)
    (x : ByteArray) {nul : ByteArray} (step : UInt64 := 1) (u : Bool := false) (z : Int64 := Int64.minValue)
    (wd : Array Nat := #[]) :
    FoRWF (x.size / w) (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).1 (Kernel.Coc.encodeAt lg step w.toUSize x nul u z wd).2 := by
  have hwt : w.toUSize.toNat = w := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Nat.toUSize, h] <;> omega
  have hBp : 0 < 2 ^ lg := Nat.two_pow_pos _
  unfold Kernel.Coc.encodeAt
  simp only [hwt, Nat.one_shiftLeft]
  generalize x.size / w = n
  have hd := fun b hb => planBlock_byte lg step w n x nul b u z hb (wd.getD b 0)
  generalize hblk : (fun b => Kernel.Coc.planBlock lg step w n x nul b u z (wd.getD b 0)) = blk
  have e : ∀ c, Kernel.Coc.planBlock lg step w n x nul c u z (wd.getD c 0) = blk c := fun c => hblk ▸ rfl
  simp only [e] at hd
  generalize hbs : Array.map blk (Array.range ((n + 2 ^ lg - 1) / 2 ^ lg)) = bs
  have hbsz : bs.size = (n + 2 ^ lg - 1) / 2 ^ lg := by rw [← hbs]; simp
  have hbget : ∀ b (h : b < bs.size), bs[b] = blk b := by
    intro b h; subst hbs; simp only [Array.getElem_map, Array.getElem_range]
  have hMr := foRMeta_reads lg (Nat.lt_of_le_of_lt hlg.2 (by decide)) (Kernel.Coc.sumNul w) n
    (bs.map fun x => (x.1.toUInt64, x.2.1.toUInt64, x.2.2.1, x.2.2.2.2)) step (fun b h => by
      simp only [Array.size_map] at h; simp only [Array.getElem_map]; rw [hbget b h]
      exact Nat.lt_of_le_of_lt (hd b (mul_lt_of_lt_cdiv hBp (hbsz ▸ h))).1 (by decide))
  generalize Kernel.Coc.foRMeta lg (Kernel.Coc.sumNul w) n _ step = M at hMr ⊢
  obtain ⟨hnb, hlgM, -, hMb⟩ := hMr
  have hBM : Column.blk M = 2 ^ lg := by rw [blk_of_lgAt M ⟨hlgM ▸ hlg.1, hlgM ▸ hlg.2⟩, hlgM]
  simp only [Array.size_map] at hnb hMb
  have hQ := pack_blockStart M (2 ^ lg) hBM bs (·.2.2.2.2 % 128) hnb (fun c h => by rw [Column.widthAt, (hMb c h).2]; simp)
    (fun (a : ByteArray × Nat) (e : Int64 × Int64 × UInt64 × Int64 × Nat) =>
      (a.1 ++ Kernel.Coc.packRes (2 ^ lg) (e.2.2.2.2 % 128) fun j =>
        if (decide (a.2 * 2 ^ lg + j < n) && (Column.bitAt nul (a.2 * 2 ^ lg + j) ||
            decide (128 ≤ e.2.2.2.2) && Kernel.Coc.keyAt w x (a.2 * 2 ^ lg + j) == z)) = true then
          0 else
        (if a.2 * 2 ^ lg + j < n then Kernel.Coc.keyAt w x (a.2 * 2 ^ lg + j) - e.2.2.2.1 else 0).toUInt64 / step, a.2 + 1))
    (fun m (e : Int64 × Int64 × UInt64 × Int64 × Nat) j =>
      if (decide (m * 2 ^ lg + j < n) && (Column.bitAt nul (m * 2 ^ lg + j) ||
          decide (128 ≤ e.2.2.2.2) && Kernel.Coc.keyAt w x (m * 2 ^ lg + j) == z)) = true then
        0 else
      (if m * 2 ^ lg + j < n then Kernel.Coc.keyAt w x (m * 2 ^ lg + j) - e.2.2.2.1 else 0).toUInt64 / step)
    (fun a m e => rfl)
  generalize (Array.foldl _ (ByteArray.empty, 0) bs).1 = pack at hQ ⊢
  refine ⟨by rw [hnb, hbsz, hBM], hQ.1, fun b hb => ?_⟩
  rw [Column.widthAt, (hMb b (hnb ▸ hb)).2]; simp only [Array.getElem_map]; rw [hbget b (hnb ▸ hb)]
  exact (hd b (mul_lt_of_lt_cdiv hBp (hbsz ▸ hnb ▸ hb))).2

end Rel.Verify
