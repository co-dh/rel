module

public import Rel.Lang.RowB.MapFoldB
public import Rel.Lang.PlanSpecCross
public import Rel.Lang.PlanSpecCompSel
public import Rel.Lang.PlanSpecLdivSel
public import Rel.Lang.PlanSpecCorefl
public import Rel.Lang.PlanSpecExpand
public import Rel.Lang.PlanSpecPrefix
public import Rel.Lang.PlanSpecPackSplit
public import Rel.Lang.PlanSpecLam

@[expose] public section

namespace Rel
open Rel.Kernel Rel.Verify

/-- The positions through a `post` chain with no failing step answer at every type with a width. -/
theorem posCol_ok {t : QAtomicType} {n : USize} (ht : t.width.isSome) {post : List (Op × UInt64)}
    (hpost : ∀ p ∈ post, p.1.stepFails p.2 = false)
    (hs : kscanStream .first [(n, .pos), (n, .pos)] [] post = false)
    (hF : Op.first.nulFold = none ∨ ∀ p ∈ [(n, Enc.pos), (n, Enc.pos)], hasNul p.2 = false) :
    ∃ y, colArr .first n .pos .pos t .i64 [] post hs hF = .ok y := by
  obtain ⟨r, hr⟩ := kscan_post_ok (op := .first) (rev := false) (s := .i64) (t := t) (n := n) (seg := none)
    (post := post) (c := .pos) (cs := [.pos]) (fun _ h => by cases h) (by simp [Enc.raw]) (by simp [hasNul]) hs ht
    (fun _ _ _ _ a => ⟨_, rfl⟩) (fun _ => hpost) (by decide)
  have hr' : kscan .first false .i64 t n none [(n, .pos), (n, .pos)] [] post = .ok r := hr
  have hm : colMap .first n .pos .pos t .i64 [] post = .ok r.1 := by
    unfold colMap; simp only [hr', bind, Except.bind, pure, Except.pure]
  unfold colArr; split
  · exact ⟨_, rfl⟩
  · rename_i h; rw [hm] at h; cases h

theorem Arr.zeros_ok {t : QAtomicType} {n : USize} (ht : t.width.isSome) : ∃ y, Arr.zeros t n = .ok y :=
  posCol_ok ht (by simp [Op.stepFails, Op.readsDivisor]) _ _

theorem tagCol_ok (n : USize) (s : Bool) : ∃ y, tagCol n s = .ok y :=
  posCol_ok rfl (by cases s <;> simp [Op.stepFails, Op.readsDivisor]) _ _

-- By rewriting, not `decide`: kernel reduction gets stuck at `Column.packIds`.
theorem u1Ok_bools_false (p : Nat → Bool) (hp : p 0 = false) :
    Column.u1Ok (Coc.bools 1 p).1 (Coc.bools 1 p).2 = true := by
  have h1 : USize.ofNat32 1 (by decide) = (1 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp)
  have hw : ((1 : Nat).toUSize).toNat = 1 := by rcases System.Platform.numBits_eq with h | h <;> simp [h]
  obtain ⟨hs, hb⟩ := Verify.packIds_bytes 1 1 (fun i => (p i).toNat) (by decide) (by decide)
  simp only [Nat.mul_one] at hs hb
  have hk : Coc.keyAt 1 (Column.packIds 8 1 fun i => (p i).toNat) 0 = 0 := by
    have := hb 0 (by decide) (by simp [hp])
    simp only [Coc.keyAt, Nat.zero_mul] at this ⊢
    rw [this, hp]; rfl
  have hr : (Array.range 1) = #[0] := Array.toList_inj.1 (by simp [List.range_succ])
  have hpl : Coc.planBlock Int64.minValue Column.lgEnc 1 1 false (Column.packIds 8 1 fun i => (p i).toNat) .empty 0 =
      (0, 0, 0, 0, 0) := by
    simp [Coc.planBlock, Coc.blockOf, Coc.planOf, Column.lgEnc, bitAt_empty, hr, hk, Column.widthFor, Coc.sumNul]
    decide
  unfold Coc.bools Coc.encodeAt
  rw [h1]
  simp only [hw, hs, Nat.div_one]
  have hn : (1 + 1 <<< Column.lgEnc - 1) / 1 <<< Column.lgEnc = 1 := by decide
  simp only [hn, hr, List.map_toArray, List.map_cons, List.map_nil, hpl, Bool.false_and]
  have hP : ∀ (a b : ByteArray), a = .empty → b = .empty → a ++ b = .empty := fun a b ha hb => by
    subst ha hb; rfl
  rw [hP]
  rotate_left
  · simp [Coc.packRes]
  · rw [if_pos (by simp [Array.getD, hk, bitAt_empty, Column.lgEnc]; decide)]
  have hM := Verify.foRMeta_reads Column.lgEnc (by decide) (Coc.sumNul 1) 1
    #[(Int64.toUInt64 0, Int64.toUInt64 0, 0, 0)] (fun b h => by
      obtain rfl : b = 0 := by simp at h; omega
      simp)
  generalize Coc.foRMeta Column.lgEnc (Coc.sumNul 1) 1 #[(Int64.toUInt64 0, Int64.toUInt64 0, 0, 0)] = M at hM ⊢
  obtain ⟨hn1, -, hM⟩ := hM
  obtain ⟨hbase, hwid⟩ := hM 0 (by simp)
  simp at hn1 hbase hwid
  unfold Column.u1Ok
  simp [Nat.all_eq_finRange_all, Column.foRFrame, Column.widthAt, Column.ones_eq,
    show ByteArray.empty.size = 0 from rfl]
  intro x
  have hx : x.val = 0 := by have := x.isLt; omega
  rw [hx, hbase, hwid]; decide

theorem Arr.defaultRow_ok {t : QAtomicType} (hg : t ≠ .general) : ∃ y, Arr.defaultRow t = .ok y := by
  by_cases hu : t = .u1
  · subst hu
    let p : Nat → Bool := fun i => (#[Eval.nullAtom .u1 hg][i]?.map Column.boolOf).getD false
    have he : Enc.ofAtoms .u1 #[Eval.nullAtom .u1 hg] hg = some (.foR (Coc.bools 1 p).1 (Coc.bools 1 p).2) := by
      simp [Enc.ofAtoms, Eval.nullAtom, QAtom.type, p]
    have h1 : (1 : USize).toNat = 1 := USize.toNat_one
    have hwf := wf_bools (n := 1) p
    have hplain := bools_plain 1 p
    rw [h1] at hwf hplain
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (Enc.wf?_isSome hwf (fun _ _ h _ => by
      cases h; exact u1Ok_bools_false p rfl))
    unfold Arr.defaultRow
    simp only [dif_pos hg, he, Arr.of, hc, dif_pos hplain]
    exact ⟨_, rfl⟩
  have ht : t.width.isSome := by cases t <;> first | rfl | exact absurd rfl hg
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ht
  have hw' : 0 < w ∧ w ≤ 8 := by cases t <;> simp [QAtomicType.width] at hw <;> omega
  obtain ⟨b, hb, he⟩ : ∃ b : ByteArray, b.size = w * 1 ∧
      Enc.ofAtoms t #[Eval.nullAtom t hg] hg = some (Enc.ofBytes w b) := by
    refine ⟨[Eval.nullAtom t hg].foldl (fun acc a => Column.pushBits acc (Column.bitsOf a) w)
      (ByteArray.emptyWithCapacity (1 * w)), ?_, ?_⟩
    · rw [(Verify.foldl_pushBits Column.bitsOf w hw'.2 _ _).1]; simp [ByteArray.emptyWithCapacity, ByteArray.empty]
    · cases t
      case general => exact absurd rfl hg
      case u1 => exact absurd rfl hu
      all_goals (cases hw; simp [Enc.ofAtoms, Eval.nullAtom, QAtom.type, QAtomicType.width])
  have hwf : Enc.WF t 1 (Enc.ofBytes w b) := by
    have := foRBytes_wf t ⟨hu, ht⟩ b (n := 1) (by simp [hw, hb])
    simpa [hw, Enc.ofBytes] using this
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (Enc.wf?_isSome hwf (fun _ _ _ h => absurd h hu))
  unfold Arr.defaultRow
  simp only [dif_pos hg, he, Arr.of, hp, dif_pos (ofBytes_plain w hw' b)]
  exact ⟨_, rfl⟩

end Rel

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

/-- A check over the rows of a side of none holds. -/
private theorem all_rows0 (p : Fin (0 : USize).toNat → Bool) : (List.finRange (0 : USize).toNat).all p = true :=
  List.all_eq_true.2 fun i _ => absurd i.2 (by simp)

private theorem cellsBoundsOk_rows0 {o : Bool} (m : USize) (lo hi : ColB o .i64 0) (P : Fin (0 : USize).toNat → Bool) :
    cellsBoundsOk m lo hi P = true := by
  cases o <;> simp only [cellsBoundsOk, ColB.ownedOk, all_rows0, Bool.and_self]

/-- Owned bounds `0 ≤ lo ≤ hi ≤ m` pass the cell clause, as they are and as a summand's (`Opt.ofArr`). -/
private theorem cellsBoundsOk_arr {n : USize} (m : USize) (lo hi : Arr .i64 n)
    (h : ∀ i, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧ (hi.get i).toInt ≤ (m.toNat : Int)) :
    cellsBoundsOk (o := false) m lo hi (fun _ => true) = true ∧
      cellsBoundsOk (o := true) m (Opt.ofArr lo) (Opt.ofArr hi) (fun _ => true) = true := by
  refine ⟨?_, ?_⟩
  · simp only [cellsBoundsOk, ColB.ownedOk, Bool.true_and, List.all_eq_true]
    intro i _
    simpa [ColB.get] using h i
  · simp only [cellsBoundsOk, ColB.ownedOk, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨fun i _ => by simp [Opt.get_ofArr], fun i _ => by simp [Opt.get_ofArr]⟩, fun i _ => ?_⟩
    simpa [ColB.get, Opt.get_ofArr] using h i

/-- Null bounds pass the cell clause where no row is owned (`Vals.zeros`). -/
private theorem cellsBoundsOk_nuls {n : USize} (m : USize) {lo hi : Opt .i64 n} (hlo : Opt.nuls .i64 n = .ok lo)
    (hhi : Opt.nuls .i64 n = .ok hi) : cellsBoundsOk (o := true) m lo hi (fun _ => false) = true := by
  simp [cellsBoundsOk, ColB.ownedOk, Opt.nuls_get hlo, Opt.nuls_get hhi, Opt.fillerOk]

/-- **The fillers of a side that has a value answer**: `Vals.none`, `Vals.zeros · 1` and `Vals.defaultRow`, with the
    cell clauses `nonEmpty` checks at run time. The value rules out `.atom .general`, `ColsOf` a `fix F` side. -/
theorem Vals.fillers_ok : (A : Obj) → {cs : Cols} → ColsOf A cs → {o : Bool} → {n : USize} → ValsB o A n →
    (∃ y, Vals.none A = .ok y ∧ (∀ P, ValsB.cellsOkOn y P = true) ∧ ∀ P, ValsB.cellsOkOn (Vals.lift y) P = true) ∧
    (∃ z, Vals.zeros A 1 = .ok z ∧ ValsB.cellsOkOn z (fun _ => false) = true) ∧
    (∃ d, Vals.defaultRow A = .ok d ∧ ValsB.cellsOkOn d (fun _ => true) = true ∧
      ValsB.cellsOkOn (Vals.lift d) (fun _ => true) = true)
  | .atom t, _, _, o, n, v => by
    have key : ∀ e, Enc.WF t n e → t.width.isSome := fun e h => by
      cases t <;> first | rfl | (cases e <;> simp [Enc.WF, QAtomicType.width] at h)
    have ht : t.width.isSome := by
      cases o
      · exact key _ (Arr.wf v)
      · exact key _ (Opt.wf v)
    have hg : t ≠ .general := fun h => by subst h; cases ht
    obtain ⟨y, hy⟩ := Arr.zeros_ok (n := 0) ht
    obtain ⟨z, hz⟩ : ∃ z, Opt.nuls t 1 = .ok z := ⟨_, dif_pos ht⟩
    obtain ⟨d, hd⟩ := Arr.defaultRow_ok hg
    refine ⟨⟨y, by rw [Vals.none]; exact hy, fun _ => rfl, fun P => ?_⟩, ⟨z, by rw [Vals.zeros]; exact hz, ?_⟩,
      ⟨d, by rw [Vals.defaultRow]; exact hd, rfl, ?_⟩⟩
    · change ColB.ownedOk (o := true) (Opt.ofArr y) P = true
      simp only [ColB.ownedOk, all_rows0]
    · change ColB.ownedOk (o := true) z (fun _ => false) = true
      simp only [ColB.ownedOk, Opt.nuls_get hz, Bool.false_eq_true, if_false, List.all_eq_true]
      intro _ _; cases t <;> first | rfl | exact absurd rfl hg
    · change ColB.ownedOk (o := true) (Opt.ofArr d) (fun _ => true) = true
      simp [ColB.ownedOk, Opt.get_ofArr]
  | .one, _, _, _, _, _ =>
    ⟨⟨(), by rw [Vals.none]; rfl, fun _ => rfl, fun _ => rfl⟩, ⟨(), by rw [Vals.zeros]; rfl, rfl⟩,
      ⟨(), by rw [Vals.defaultRow]; rfl, rfl, rfl⟩⟩
  | .fix _, _, hc, _, _, _ => hc.elim
  | .prod a b, _, hc, _, _, v => by
    obtain ⟨c1, c2, -, h1, h2⟩ := hc
    obtain ⟨⟨y1, e1, k1, l1⟩, ⟨z1, f1, m1⟩, ⟨d1, g1, p1, q1⟩⟩ := Vals.fillers_ok a h1 v.1
    obtain ⟨⟨y2, e2, k2, l2⟩, ⟨z2, f2, m2⟩, ⟨d2, g2, p2, q2⟩⟩ := Vals.fillers_ok b h2 v.2
    refine ⟨⟨(y1, y2), by rw [Vals.none, e1, e2]; rfl, fun P => ?_, fun P => ?_⟩,
      ⟨(z1, z2), by rw [Vals.zeros, f1, f2]; rfl, ?_⟩, ⟨(d1, d2), by rw [Vals.defaultRow, g1, g2]; rfl, ?_, ?_⟩⟩
    · exact Bool.and_eq_true_iff.2 ⟨k1 P, k2 P⟩
    · exact Bool.and_eq_true_iff.2 ⟨l1 P, l2 P⟩
    · exact Bool.and_eq_true_iff.2 ⟨m1, m2⟩
    · exact Bool.and_eq_true_iff.2 ⟨p1, p2⟩
    · exact Bool.and_eq_true_iff.2 ⟨q1, q2⟩
  | .arr b, _, hc, _, _, v => by
    obtain ⟨_, _, _, _, fc, -, hfc⟩ := hc
    obtain ⟨⟨y, e, k, -⟩, -, -⟩ := Vals.fillers_ok b hfc v.2.2.2
    obtain ⟨z0, h0⟩ := Arr.zeros_ok (t := .i64) (n := 0) rfl
    obtain ⟨z1, h1⟩ := Arr.zeros_ok (t := .i64) (n := 1) rfl
    obtain ⟨w, hw⟩ : ∃ w, Opt.nuls .i64 1 = .ok w := ⟨_, dif_pos rfl⟩
    have hb := cellsBoundsOk_arr 0 z1 z1 fun i => by simp [Arr.zeros_get h1]
    refine ⟨⟨⟨0, z0, z0, y⟩, by rw [Vals.none, h0, e]; rfl, fun P => ?_, fun P => ?_⟩,
      ⟨⟨0, w, w, y⟩, by rw [Vals.zeros, Opt.fill, hw, e]; rfl, ?_⟩,
      ⟨⟨0, z1, z1, y⟩, by rw [Vals.defaultRow, h1, e]; rfl, ?_, ?_⟩⟩
    · exact Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_rows0 (o := false) _ _ _ _, k _⟩
    · exact Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_rows0 (o := true) _ _ _ _, k _⟩
    · exact Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_nuls _ hw hw, k _⟩
    · exact Bool.and_eq_true_iff.2 ⟨hb.1, k _⟩
    · exact Bool.and_eq_true_iff.2 ⟨hb.2, k _⟩
  | .set b, _, hc, _, _, v => by
    obtain ⟨_, _, _, _, fc, -, hfc⟩ := hc
    obtain ⟨⟨y, e, k, -⟩, -, -⟩ := Vals.fillers_ok b hfc v.2.2.2
    obtain ⟨z0, h0⟩ := Arr.zeros_ok (t := .i64) (n := 0) rfl
    obtain ⟨z1, h1⟩ := Arr.zeros_ok (t := .i64) (n := 1) rfl
    obtain ⟨w, hw⟩ : ∃ w, Opt.nuls .i64 1 = .ok w := ⟨_, dif_pos rfl⟩
    have hb := cellsBoundsOk_arr 0 z1 z1 fun i => by simp [Arr.zeros_get h1]
    -- every cell is `[0, 0)`, so ascending
    have hs : ∀ i : Fin (1 : USize).toNat,
        (sliceRows (o := false) z1 z1 i (ValsB.row y)).Pairwise b.lt := fun i => by
      have : sliceRows (o := false) z1 z1 i (ValsB.row y) = [] :=
        List.filterMap_eq_nil_iff.2 fun j _ => if_neg (by simp [ColB.get, Arr.zeros_get h1])
      rw [this]; exact List.Pairwise.nil
    refine ⟨⟨⟨0, z0, z0, y⟩, by rw [Vals.none, h0, e]; rfl, fun P => ?_, fun P => ?_⟩,
      ⟨⟨0, w, w, y⟩, by rw [Vals.zeros, Opt.fill, hw, e]; rfl, ?_⟩,
      ⟨⟨0, z1, z1, y⟩, by rw [Vals.defaultRow, h1, e]; rfl, ?_, ?_⟩⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_rows0 (o := false) _ _ _ _, k _⟩,
        all_rows0 _⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_rows0 (o := true) _ _ _ _, k _⟩,
        all_rows0 _⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_nuls _ hw hw, k _⟩,
        List.all_eq_true.2 fun _ _ => rfl⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨hb.1, k _⟩,
        List.all_eq_true.2 fun i _ => by simpa using hs i⟩
    · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨hb.2, k _⟩, List.all_eq_true.2 fun i _ => ?_⟩
      have : sliceRows (o := true) (Opt.ofArr z1) (Opt.ofArr z1) i (ValsB.row y) =
          sliceRows (o := false) z1 z1 i (ValsB.row y) := by simp [sliceRows, ColB.get, Opt.get_ofArr]
      simpa [Vals.lift, this] using hs i
  | .nonEmpty b, _, hc, _, _, v => by
    obtain ⟨_, _, _, _, fc, -, hfc⟩ := hc
    obtain ⟨-, -, ⟨d, hd, k, -⟩⟩ := Vals.fillers_ok b hfc v.2.2.2
    have kd : ValsB.cellsOk d = true := k
    obtain ⟨z0, h0⟩ := Arr.zeros_ok (t := .i64) (n := 0) rfl
    obtain ⟨z1, h1⟩ := Arr.zeros_ok (t := .i64) (n := 1) rfl
    obtain ⟨w, hw⟩ : ∃ w, Opt.nuls .i64 1 = .ok w := ⟨_, dif_pos rfl⟩
    have hone : ∀ i, (Arr.ofFn .i64 1 (fun _ => 1)).get i = 1 := fun i => by
      rw [Arr.get_i64, Arr.raw_ofFn (w := 8) rfl]; rfl
    have h1n : (1 : USize).toNat = 1 := USize.toNat_one
    have hb := cellsBoundsOk_arr 1 z1 (Arr.ofFn .i64 1 (fun _ => 1)) fun i => by
      simp [Arr.zeros_get h1, hone, h1n]
    -- the one cell is `[0, 1)` of one payload row
    have hs : ∀ i : Fin (1 : USize).toNat,
        sliceRows (o := false) z1 (Arr.ofFn .i64 1 (fun _ => 1)) i (ValsB.row d) ≠ [] := fun i h => by
      have := List.filterMap_eq_nil_iff.1 h ⟨0, by omega⟩ (List.mem_finRange _)
      simp [ColB.get, Arr.zeros_get h1, hone] at this
    refine ⟨⟨⟨1, z0, z0, d⟩, by rw [Vals.none, hd]; change (if ValsB.cellsOk d = true then _ else _) = _; rw [if_pos kd, h0]; rfl,
        fun P => ?_, fun P => ?_⟩,
      ⟨⟨1, w, w, d⟩, by rw [Vals.zeros, hd]; change (if ValsB.cellsOk d = true then _ else _) = _; rw [if_pos kd, Opt.fill, hw]; rfl, ?_⟩,
      ⟨⟨1, z1, Arr.ofFn .i64 1 (fun _ => 1), d⟩, by rw [Vals.defaultRow, h1, hd]; rfl, ?_, ?_⟩⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_rows0 (o := false) _ _ _ _, k⟩,
        all_rows0 _⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_rows0 (o := true) _ _ _ _, k⟩,
        all_rows0 _⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨cellsBoundsOk_nuls _ hw hw, k⟩,
        List.all_eq_true.2 fun _ _ => rfl⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨hb.1, k⟩,
        List.all_eq_true.2 fun i _ => by simpa using hs i⟩
    · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨hb.2, k⟩, List.all_eq_true.2 fun i _ => ?_⟩
      have : sliceRows (o := true) (Opt.ofArr z1) (Opt.ofArr (Arr.ofFn .i64 1 (fun _ => 1))) i (ValsB.row d) =
          sliceRows (o := false) z1 (Arr.ofFn .i64 1 (fun _ => 1)) i (ValsB.row d) := by
        simp [sliceRows, ColB.get, Opt.get_ofArr]
      simpa [Vals.lift, this] using hs i
  | .sum a b, _, hc, _, _, v => by
    cases hband : Obj.band a b with
    | some t =>
      have ht : t.width.isSome := by
        obtain ⟨rfl, rfl⟩ := Obj.band_some hband
        cases hw : t.width <;> simp [Obj.band, hw] at hband ⊢
      obtain ⟨y, hy⟩ : ∃ y, Opt.nuls t 0 = .ok y := ⟨_, dif_pos ht⟩
      obtain ⟨z, hz⟩ : ∃ z, Opt.nuls t 1 = .ok z := ⟨_, dif_pos ht⟩
      have ok : ∀ {o : Bool} {k : USize} {x : Opt t k}, Opt.nuls t k = .ok x → ∀ P,
          ValsB.cellsOkOn (ValsB.ofOpt (o := o) hband x) P = true := fun hx P => by
        simp [ValsB.cellsOkOn, ValsB.view_ofOpt, sumCellsOk, Opt.nuls_get hx]
      have en : Vals.none (.sum a b) = .ok (ValsB.ofOpt hband y) := by
        rw [Vals.none]; split
        · rename_i t' h'; obtain rfl : t = t' := Option.some.inj (hband.symm.trans h'); rw [hy]; rfl
        · rename_i h'; rw [hband] at h'; cases h'
      have ez : Vals.zeros (.sum a b) 1 = .ok (ValsB.ofOpt hband z) := by
        rw [Vals.zeros]; split
        · rename_i t' h'; obtain rfl : t = t' := Option.some.inj (hband.symm.trans h'); rw [hz]; rfl
        · rename_i h'; rw [hband] at h'; cases h'
      have ed : Vals.defaultRow (.sum a b) = .ok (ValsB.ofOpt hband z) := by
        rw [Vals.defaultRow]; split
        · rename_i t' h'; obtain rfl : t = t' := Option.some.inj (hband.symm.trans h'); rw [hz]; rfl
        · rename_i h'; rw [hband] at h'; cases h'
      exact ⟨⟨_, en, ok hy, fun P => ok (o := false) hy P⟩, ⟨_, ez, ok hz _⟩,
        ⟨_, ed, ok hz _, ok (o := false) hz _⟩⟩
    | none =>
      simp only [ColsOf, hband] at hc
      obtain ⟨_, _, ca, cb, -, hca, hcb⟩ := hc
      cases hv : ValsB.view v with
      | opt h _ => rw [hband] at h; cases h
      | gen _ _ x y =>
        obtain ⟨⟨ya, ea, -, la⟩, ⟨za, fa, ma⟩, ⟨da, ga, -, qa⟩⟩ := Vals.fillers_ok a hca x
        obtain ⟨⟨yb, eb, -, lb⟩, ⟨zb, fb, mb⟩, -⟩ := Vals.fillers_ok b hcb y
        obtain ⟨t0, h0⟩ := tagCol_ok 0 false
        obtain ⟨t1, h1⟩ := tagCol_ok 1 false
        have en : Vals.none (.sum a b) = .ok (ValsB.ofGen hband t0 (Vals.lift ya) (Vals.lift yb)) := by
          rw [Vals.none]; split
          · rename_i h'; rw [hband] at h'; cases h'
          · rw [h0, ea, eb]; rfl
        have ez : Vals.zeros (.sum a b) 1 = .ok (ValsB.ofGen hband t1 za zb) := by
          rw [Vals.zeros]; split
          · rename_i h'; rw [hband] at h'; cases h'
          · rw [h1, fa, fb]; rfl
        have ed : Vals.defaultRow (.sum a b) = .ok (ValsB.ofGen hband t1 (Vals.lift da) zb) := by
          rw [Vals.defaultRow]; split
          · rename_i h'; rw [hband] at h'; cases h'
          · rw [h1, ga, fb]; rfl
        have n0 : ∀ {o : Bool} P, ValsB.cellsOkOn (ValsB.ofGen (o := o) hband t0 (Vals.lift ya) (Vals.lift yb)) P
            = true := fun P => by
          simp only [ValsB.cellsOkOn, ValsB.view_ofGen, sumCellsOk, all_rows0, la, lb, Bool.and_self]
        have z1 : ValsB.cellsOkOn (ValsB.ofGen (o := true) hband t1 za zb) (fun _ => false) = true := by
          simp [ValsB.cellsOkOn, ValsB.view_ofGen, sumCellsOk, tagCol_get h1, ma, mb]
        have d1 : ∀ {o : Bool}, ValsB.cellsOkOn (ValsB.ofGen (o := o) hband t1 (Vals.lift da) zb) (fun _ => true)
            = true := by
          simp [ValsB.cellsOkOn, ValsB.view_ofGen, sumCellsOk, tagCol_get h1, qa, mb]
        exact ⟨⟨_, en, n0, fun P => n0 (o := false) P⟩, ⟨_, ez, z1⟩, ⟨_, ed, d1, d1 (o := false)⟩⟩

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- Gathering rows of an array side keeps its payload count: only the widths `lo`, `hi` are gathered. -/
private theorem gather_arr_count {A : Obj} {o : Bool} {n m : USize} {ix : Enc} {x : ValsB o (.arr A) n}
    {y : ValsB o (.arr A) m} (h : ValsB.gather m ix x = .ok y) : y.1 = x.1 := by
  obtain ⟨c, lo, hi, f⟩ := x
  simp only [ValsB.gather] at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  cases h; rfl

/-- `Tab.idU` of cells keeps their payload count (`Vals.nub` gathers rows), so `tabCellsMap`'s fold count
    `m + 2` does not wrap where `m < 2^63`. -/
private theorem idU_rounds {A : Obj} {n : USize} {X : Vals (.arr A) n} {Iv : Tab (.arr A) (.arr A)}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h : Tab.idU X = .ok Iv) (hm : X.1.toNat < 2 ^ 63) :
    (Iv.key.1 + 2).toNat = Iv.key.1.toNat + 2 := by
  have hk : Iv.key.1 = X.1 := by
    unfold Tab.idU Tab.dom at h
    cases hn : Vals.nub X with
    | error e => rw [hn] at h; cases h
    | ok r =>
      rw [hn] at h; cases h
      unfold Vals.nub at hn
      split at hn; · cases hn
      obtain ⟨_, -, hn⟩ := except_bind_ok hn
      obtain ⟨_, -, hn⟩ := except_bind_ok hn
      obtain ⟨⟨_, _⟩, -, hn⟩ := except_bind_ok hn
      dsimp only at hn
      obtain ⟨⟨_, _, _⟩, -, hn⟩ := except_bind_ok hn
      dsimp only at hn
      obtain ⟨_, -, hn⟩ := except_bind_ok hn
      cases hg : ValsB.gather _ _ X with
      | error e => rw [hg] at hn; cases hn
      | ok y => rw [hg] at hn; cases hn; exact gather_arr_count hg
  have hs := USize.toNat_lt_size (2 ^ 63 : USize)
  rw [h63] at hs
  have hs64 : USize.size = 2 ^ 64 := by rcases USize.size_eq with e | e <;> rw [e] at hs ⊢ <;> omega
  have h2 : (2 : USize).toNat = 2 := by
    first | (simp only [USize.toNat_ofNat]; omega) | (rw [USize.toNat_ofNat']; omega) | simp
  rw [USize.toNat_add, h2, Nat.mod_eq_of_lt (by change _ < USize.size; rw [hk, hs64]; omega)]

/-- The `funV` body of `cellsMapB` (`EmitC.lean:1757-1769`), named so `cellsMapB_builds` factors through it. -/
def cellsMapBody (A B : Obj) (n : Nat) (X : Cols) (R : TabB) : Bld TabB := do
  let (m, lo, hi, f) ← arrCol "F" X
  cellsBoundB "map" n m
  let w ← mapB .sub n hi lo
  let (T, G, u) ← expandB n w
  let v ← gatherCols T (← mapB .add T (← gatherB T G n lo) u) m f
  let C ← compB ⟨T, [.atom "" .i64 (← posB)], v⟩ R
  let fn ← andB (← call1 (kernel% USize.decEq) #[C.n, T]) do
    call1 (kernel% USize.decEq) #[(← nubB C.n C.key).1, T]
  iteT fn X [.arr "" T lo hi (← repath B ".e" C.val)] (do
      let (lo', hi') ← cellsLayB n w (← prefixB .add n w).1
      canonT ⟨n, X, [.arr "" T lo' hi' (← repath B ".e" C.val)]⟩)
    (do mapFoldB A B (← coreflB n X) R)

/-- `Tab.map` as the plan computes it: the positions' images in order where each has exactly one, else the left fold
    over `idU X`, `m + 2` rounds (`idU_rounds`: the plan's `USize` count). -/
def tabCellsMap {A B : Obj} {n : USize} (R : Tab A B) (X : Vals (.arr A) n) :
    Except String (Tab (.arr A) (.arr B)) :=
  match X with
  | ⟨m, lo, hi, f⟩ => do
    if 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat then throw s!"map: {n} cells over {m} elements past 2^63"
    let w ← colMap .sub n hi.enc lo.enc
    let (T, G, u) ← expand n w
    let v ← ValsB.gather T (← colMap .add T (← kgather T G n lo.enc) u) f
    let C ← (⟨T, ← Arr.pos T, v⟩ : Tab .long A).comp R
    if C.n == T && (← C.dom).n == T then Tab.canon (⟨n, X, ← Vals.cells n w C.val⟩ : Tab (.arr A) (.arr B))
    else do
      let Iv ← Tab.idU X
      Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp R))) (Iv.key.1.toNat + 2)
        Iv (← Tab.nil Iv.key) (← Tab.zero)

/-- Where `tabCellsMap` answers, its one pass is `Tab.map`'s, so only the fold branch is left to argue. -/
private theorem tabCellsMap_cases {A B : Obj} {n : USize} {R : Tab A B} {X : Vals (.arr A) n}
    {u : Tab (.arr A) (.arr B)} (h : tabCellsMap R X = .ok u) :
    Tab.map R X = .ok u ∨ ∃ (Iv : Tab (.arr A) (.arr A)) (P0 Z : Tab (.arr A) (.arr B)),
      Tab.idU X = .ok Iv ∧ Tab.nil (B := B) Iv.key = .ok P0 ∧ Tab.zero = .ok Z ∧
      Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp R))) (Iv.key.1.toNat + 2)
        Iv P0 Z = .ok u := by
  obtain ⟨m, lo, hi, f⟩ := X
  simp only [tabCellsMap] at h
  split at h; · cases h
  rename_i hb
  simp only [pure_bind] at h
  obtain ⟨w, hw, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨⟨T, G, um⟩, hex, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨sg, hsg, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ix, hix, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨v, hv, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ps, hps, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨C, hC, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨dC, hdC, h⟩ := Except.bind_eq_ok'.1 h
  split at h
  · rename_i hc
    left
    have ok : ∀ {α β : Type} (a : α) (k : α → Except String β), (Except.ok a >>= k) = k a := fun _ _ => rfl
    simp only [Tab.map, if_neg hb, pure_bind, hw, hex, hsg, hix, hv, hps, hC, hdC, ok, if_pos hc]
    exact h
  · obtain ⟨Iv, hI, h⟩ := Except.bind_eq_ok'.1 h
    obtain ⟨P0, hP0, h⟩ := Except.bind_eq_ok'.1 h
    obtain ⟨Z, hz, h⟩ := Except.bind_eq_ok'.1 h
    exact Or.inr ⟨Iv, P0, Z, hI, hP0, hz, h⟩

/-- The keys of `idU X` are `X`'s cells. -/
private theorem idU_key_rows {A : Obj} {n : USize} {X : Vals A n} {Iv : Tab A A} (h : Tab.idU X = .ok Iv)
    (wX : Vals.WF X) (a : A.El) : (∃ i, Iv.key.row i = a) ↔ ∃ i, X.row i = a := by
  constructor
  · rintro ⟨i, hi⟩
    exact ((Tab.idU_holds h wX a (Iv.val.row i)).1 ⟨i, hi, rfl⟩).2
  · intro hx
    obtain ⟨i, hi, -⟩ := (Tab.idU_holds h wX a a).2 ⟨rfl, hx⟩
    exact ⟨i, hi⟩

/-- **`tabCellsMap` is `F(R)` on the cells `X`**: each array `xs` of `X` to every `ys` of its length with
    `xs[t] R ys[t]`. -/
theorem tabCellsMap_holds {A B : Obj} {n : USize} {R : Tab A B} {X : Vals (.arr A) n} {res : Tab (.arr A) (.arr B)}
    (h : tabCellsMap R X = .ok res) (wR : R.WF) (wX : Vals.WF X) (xs : List A.El) (ys : List B.El) :
    res.Holds xs ys ↔ (∃ i, X.row i = xs) ∧ ys.length = xs.length ∧
      ∀ t (ht : t < xs.length) (ht' : t < ys.length), R.Holds (xs[t]'ht) (ys[t]'ht') := by
  rcases tabCellsMap_cases h with h | ⟨Iv, P0, Z, hI, hP0, hz, h⟩
  · exact Tab.map_holds h wR wX xs ys
  · exact Tab.mapFold_holds hI hP0 (Tab.idU_wf hI wX).1 (idU_key_rows hI wX) hz h wR wX xs ys

/-- **`tabCellsMap` keeps `Tab.WF`**. -/
theorem tabCellsMap_wf {A B : Obj} {n : USize} {R : Tab A B} {X : Vals (.arr A) n} {t : Tab (.arr A) (.arr B)}
    (h : tabCellsMap R X = .ok t) (hR : R.WF) (hX : Vals.WF X) : t.WF := by
  rcases tabCellsMap_cases h with h | ⟨Iv, P0, Z, hI, hP0, hz, h⟩
  · exact Tab.map_wf h hR hX
  · refine Tab.foldRounds_wf (fun _ _ => Tab.peelL_wf) (fun acc el t hs wa wel => ?_) h (Tab.idU_wf hI hX)
      (Tab.nil_wf hP0 (Tab.idU_wf hI hX).1) (Tab.zero_wf hz)
    obtain ⟨c, hc, hs⟩ := Except.bind_eq_ok'.1 hs
    obtain ⟨p, hp, hs⟩ := Except.bind_eq_ok'.1 hs
    exact Tab.snoc_wf hs (Tab.pair_wf hp wa (Tab.comp_wf hc wel hR))

/-- `cellsMapBody` only appends plan functions. -/
theorem Grows.cellsMapBody (A B : Obj) (n : Nat) (X : Cols) (R : TabB) : Grows I (Plan.cellsMapBody A B n X R) := by
  unfold Plan.cellsMapBody
  refine Grows.bind (by unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _) fun ⟨_, _, _, _⟩ => ?_
  refine (Grows.cellsBoundB _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.expandB _ _).bind fun ⟨_, _, _⟩ => ?_
  refine (Grows.gatherB _ _ _ _).bind fun _ => ?_
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
  refine (Grows.gatherCols _ _ _ _).bind fun _ => ?_
  refine Grows.posB.bind fun _ => ?_
  refine (show Grows I (compB _ _) by
    rw [compB, compWithB_eq]; exact Grows.funT fun Us => Grows.compWithBody _ Us).bind fun _ => ?_
  refine (Grows.call1 _ _).bind fun _ => ?_
  refine (Grows.andB ((Grows.nubB _ _).bind fun _ => Grows.call1 _ _)).bind fun _ => ?_
  refine (Grows.repath _ _ _).bind fun _ => ?_
  refine Grows.iteT ?_ ((Grows.coreflB _ _).bind fun _ => Grows.mapFoldB _ _ _ _)
  refine (Grows.prefixB _ _ _).bind fun _ => ?_
  refine (Grows.cellsLayB _ _ _).bind fun ⟨_, _⟩ => ?_
  exact (Grows.repath _ _ _).bind fun _ => Grows.canonT _

/-- `cellsMapBody` reads and writes registers at or above `m` when `n`, `X` and `R` are there; the fold branch reads
    whatever `coreflB` answers (`Typed.mapFoldBAny`). -/
theorem Typed.cellsMapBody {m : Nat} (A B : Obj) {n : Nat} {X : Cols} {R : TabB} (hn : m ≤ n)
    (hX : AllGe m (Cols.regs X)) (hR : AllGe m R.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.cellsMapBody A B n X R) := by
  unfold Plan.cellsMapBody
  refine (Typed.arrCol "F" _ hX).bind fun ⟨mm, lo, hi, f⟩ hx => ?_
  dsimp only at hx ⊢
  refine (Typed.cellsBoundB hn hx.1).bind fun _ _ => ?_
  refine (Typed.mapB hn hx.2.2.1 hx.2.1).bind fun w hw => ?_
  refine (Typed.expandB hn hw).bind fun ⟨T, G, u⟩ ht => ?_
  dsimp only at ht ⊢
  refine Typed.gatherB.bind fun _ hg => ?_
  refine (Typed.mapB ht.1 hg ht.2.2).bind fun ix _ => ?_
  refine (Typed.gatherCols (ix := ix) ht.1 mm f hx.1 hx.2.2.2).bind fun v hv => ?_
  refine Typed.posB.bind fun p hp => ?_
  have hpk : AllGe m (Cols.regs [.atom "" .i64 p]) := fun a ha => by
    simp [Cols.regs, Col.regs] at ha; subst ha; exact hp
  have hD : AllGe m ([(⟨T, [.atom "" .i64 p], v⟩ : TabB), R].flatMap TabB.regs) := fun a ha => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ha
    exact ha.elim (AllGe.mkTab (T := ⟨T, [.atom "" .i64 p], v⟩) ht.1 hpk hv a) (hR a)
  refine (show Typed m (fun U => AllGe m U.regs) (compB _ _) by
    rw [compB, compWithB_eq]; exact Typed.funT hD fun _ hU => Typed.compWithBody hU).bind fun C hC => ?_
  refine (Typed.call1 (k := kernel% USize.decEq) (args := #[C.n, T]) (by
    intro r hr; simp at hr; rcases hr with rfl | rfl
    · exact hC.tabN
    · exact ht.1)).bind fun c hc => ?_
  refine (Typed.andB hc ((Typed.nubB C.key hC.tabN hC.tabK).bind fun k hk => Typed.call1 (by
    intro r hr; simp at hr; rcases hr with rfl | rfl
    · exact hk.1
    · exact ht.1))).bind fun fn hfn => ?_
  refine (Typed.repath B ".e" _ hC.tabV).bind fun _ _ => ?_
  refine Typed.iteT hfn ?_ ((Typed.coreflBAny _ _).bind fun _ _ => Typed.mapFoldBAny A B _ _)
  refine (Typed.prefixB hn hw).bind fun pl hpl => ?_
  refine (Typed.cellsLayB hn hw hpl.1).bind fun ⟨_, _⟩ _ => ?_
  exact (Typed.repath B ".e" _ hC.tabV).bind fun _ _ => Typed.canonTAny _

private theorem kgather_pos_eq (m : USize) (ix : Enc) {T : USize} {p : Arr .i64 T} (hp : Arr.pos T = .ok p) :
    kgather m ix T p.enc = kgather m ix T .pos := by
  have hsh : shiftCol T 0 = .ok p.enc := by
    unfold Arr.pos at hp
    split at hp
    · next h => injection hp with h'; subst h'; exact h
    · cases hp
  obtain ⟨hv, -, hnul⟩ := colMap_closed (by simp [kscanStream]) hsh (Or.inl rfl)
  obtain ⟨-, -, -, hsz, hget⟩ := colMap_enc hsh (by simp [kscanStream]) (by decide) (Or.inl rfl)
  have hok1 : foROk T p.enc = true := by
    cases hpe : p.enc with
    | pos => rfl
    | foR md pk => simp only [hpe, Enc.Valid] at hv; simp [foROk, hv]
  have hraw : Enc.raw .i64 T p.enc = Enc.raw .i64 T .pos := by
    refine Array.ext_getElem? fun i => ?_
    by_cases hi : i < T.toNat
    · obtain ⟨x, y, v, w, hx, _, hv', hw', ho⟩ := hget i hi
      simp only [chain, List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Op.eval, Rel.Enc.raw, Array.getElem?_map, Array.getElem?_range, hi] at hx hv' hw' ho ⊢
      subst hx hv' hw'
      simpa using ho
    · have h1 : ¬ i < (Enc.raw .i64 T p.enc).size := by omega
      have h2 : ¬ i < (Enc.raw .i64 T .pos).size := by simp [Rel.Enc.raw]; omega
      simp [Array.getElem?_eq_none (Nat.le_of_not_lt h1), Array.getElem?_eq_none (Nat.le_of_not_lt h2)]
  simp only [kgather, foRWords, hok1, ↓reduceIte, if_pos (by rfl : foROk T .pos = true),
    hraw, hnul, Bool.false_eq_true, show hasNul .pos = false from rfl]

private theorem arrGather_pos_eq (m : USize) (ix : Enc) {T : USize} {p : Arr .i64 T} (hp : Arr.pos T = .ok p) :
    Arr.gather m ix p = Arr.gather m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) := by
  have he : kgather m ix T p.enc = kgather m ix T (Arr.enc (⟨.pos, trivial, rfl⟩ : Arr .i64 T)) :=
    kgather_pos_eq m ix hp
  unfold Arr.gather
  split <;> split
  · next o1 h1 o2 h2 => rw [h1, h2] at he; injection he with h; subst h; rfl
  · next o1 h1 s2 h2 => rw [h1, h2] at he; cases he
  · next s1 h1 o2 h2 => rw [h1, h2] at he; cases he
  · next s1 h1 s2 h2 => rw [h1, h2] at he; exact congrArg Except.error (Except.error.inj he)

private theorem except_bind_congr {α β : Type} (m : Except String α) {f g : α → Except String β}
    (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) :=
  match m with | .error _ => rfl | .ok x => h x

-- Each `Tab.comp*` step gets its own lemma: proved together they time out (the earlier attempt).
private theorem compExpand_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (x) :
    Tab.compExpand (⟨T, p, v⟩ : Tab .long A) R x =
      Tab.compExpand (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R x := by
  have heq : ∀ (m : USize) (ix : Enc), ValsB.gather (o := false) (A := .long) m ix p =
      ValsB.gather (o := false) (A := .long) m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) :=
    fun m ix => arrGather_pos_eq m ix hp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := x
  unfold Tab.compExpand
  exact except_bind_congr _ fun (T0, G0, u0) => except_bind_congr _ fun ft => except_bind_congr _ fun ct =>
    except_bind_congr _ fun iR => except_bind_congr _ fun qS => except_bind_congr _ fun pq =>
    except_bind_congr _ fun iS => by simp only [heq]

private theorem keep_pos_eq {A : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (hp : Arr.pos T = .ok p) (b) :
    Tab.keep (⟨T, p, v⟩ : Tab .long A) b = Tab.keep (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) b := by
  have heq : ∀ (m : USize) (ix : Enc), ValsB.gather (o := false) (A := .long) m ix p =
      ValsB.gather (o := false) (A := .long) m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) :=
    fun m ix => arrGather_pos_eq m ix hp
  unfold Tab.keep
  exact except_bind_congr _ fun (M, sel) => by simp only [heq]

private theorem compBlock_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (c j) :
    Tab.compBlock (⟨T, p, v⟩ : Tab .long A) R c j =
      Tab.compBlock (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R c j := by
  simp only [Tab.compBlock, keep_pos_eq hp]

private theorem compBlocks_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (nb bid) :
    Tab.compBlocks (⟨T, p, v⟩ : Tab .long A) R nb bid =
      Tab.compBlocks (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R nb bid := by
  -- rewrite only the `compBlock` calls: `split` on `2 ^ 63 ≤ nb` timed out in the kernel
  simp only [Tab.compBlocks, compBlock_pos_eq R hp]

private theorem compWith_pos_eq {A B : Obj} (bound : Nat) {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) :
    Tab.compWith bound (⟨T, p, v⟩ : Tab .long A) R =
      Tab.compWith bound (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R := by
  unfold Tab.compWith
  split
  · unfold Tab.compOne; exact except_bind_congr _ (compExpand_pos_eq R hp)
  · refine except_bind_congr _ fun x => ?_
    unfold Tab.compFrom
    exact except_bind_congr _ fun opt => match opt with
      | none => compExpand_pos_eq R hp x | some (nb, bid) => compBlocks_pos_eq R hp nb bid

/-- **The `mapFoldB` branch of `cellsMapBody`'s `iteT`** builds the fold `Y` where the bit in `wn` is clear: the `then`
    branch `t` only runs (`BranchRuns`); `coreflB` builds `Tab.idU X`, `mapFoldB_builds` the fold over it. -/
private theorem cellsMap_else_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {Iv : Tab (.arr A) (.arr A)} {P0 Z Y : Tab (.arr A) (.arr B)}
    {n wn : Nat} {cs vs : Cols} {R' : TabB} {t : Bld TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hB : ∃ c, ColsOf B c) (hcs : ColsOf (.arr A) cs) (hvs : ColsOf (.arr B) vs)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hR : TabHolds R' Rv rs)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (wR : Rv.WF) (wX : Vals.WF X) (hI : Tab.idU X = .ok Iv) (hP0 : Tab.nil (B := B) Iv.key = .ok P0)
    (hZ : Tab.zero = .ok Z)
    (hY : Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (Iv.key.1 + 2).toNat Iv P0 Z = .ok Y)
    (hwn : rs[wn]? = some (.bit false)) (ht : BranchRuns I cs vs t) (htg : Grows I t) (hfo : Ordered fg.1)
    (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (iteT wn cs vs t (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  have wI := Tab.idU_wf hI wX
  simp only [Tab.idU, Tab.dom, Functor.map, Except.map] at hI
  split at hI; · cases hI
  rename_i dv hdv
  obtain ⟨mD, vD⟩ := dv
  cases hI
  obtain ⟨re, je, n', fg1, hr, h11, h12⟩ := ht wn rs.size fg (fun _ => Pure.pure none)
  have ho1 : Ordered fg1.1 :=
    ((Grows.iteFlat (I := I) (Grows.funT fun _ => htg)) _ _ _ hr hfo (by simp [Instr.callsB])).1
  refine iteT_false_builds (T := Y) hcs hvs hwn hr ⟨h11, h12⟩ (fun kt ot hc' => ?_)
    fun fg4 U ys e4 g4 u1 u2 hu => hkk fg4 U ys e4 g4 (ColsOf.shape _ hcs u1) (ColsOf.shape _ hvs u2) hu
  refine funTab0_builds (Y := Y) ho1 (fun _ => (Grows.coreflB n cs).bind fun _ => Grows.mapFoldB A B _ R')
    ((Typed.coreflBAny n cs).bind fun I' _ => (Typed.mapFoldBAny A B I' R').mono fun _ _ => trivial)
    (fun kt' ot' h' => ?_)
    fun fg5 W ys5 _ _ _ u1 u2 hu => ⟨fg5, hc' fg5 W (rs ++ ys5) (fun h => get_app h) u1 u2 hu⟩
  rw [bind_assoc]
  obtain ⟨z, hz, hzs⟩ := zMax_ok nv
  refine coreflB_builds (.arr A) h63 hcs hx hn hdv hz
    (fun _ _ _ _ g _ _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) ho1 ?_
  intro fg3 Ib ys3 _ hf3 ho3 s1 s2 hrI
  exact mapFoldB_builds hc h63 (Iv := ⟨mD, vD, vD⟩) hB (ColsOf.shape _ hcs s1) (ColsOf.shape _ hcs s2) hrI hRk hRv hR.app wI wR hP0 hZ
    hY ho3 (hf3.2.2 (h12.2.2 hIg))
    fun fg4 W ys4 _ _ _ k4 v4 h4 => ⟨fg4, h' fg4 W ((rs ++ ys3) ++ ys4) (fun h => get_app (get_app h)) k4 v4 h4⟩

/-- **The `then` branch of `cellsMapBody`'s `iteT` runs** from any registers (what `cellsMap_else_builds` asks):
    `prefixB` reads only `n`, `w` (`TypedE`), so it is typed above any level. -/
private theorem cellsMap_then_runs {A B : Obj} {n w T lo hi : Nat} {X Cv Cv' : Cols} (hX : ColsOf (.arr A) X)
    (hC : ColsOf B Cv) (hC' : ColsOf B Cv') :
    BranchRuns I X [.arr "" T lo hi Cv'] (do
      let (lo', hi') ← cellsLayB n w (← prefixB .add n w).1
      canonT ⟨n, X, [.arr "" T lo' hi' (← repath B ".e" Cv)]⟩) := by
  obtain ⟨r, hr, hrC, -⟩ := repath_eq B (pre := ".e") hC
  simp only [hr, pure_bind]
  have hv : ColsOf (.arr B) [.arr "" T lo hi Cv'] := ⟨"", T, lo, hi, Cv', rfl, hC'⟩
  have hv' : ∀ lo' hi', ColsOf (.arr B) [.arr "" T lo' hi' r] := fun lo' hi' => ⟨"", T, lo', hi', r, rfl, hrC⟩
  refine BranchRuns.of ((Runs.prefixB _ _ _).bind fun p _ => (Runs.cellsLayB _ _ _).bind fun ⟨lo', hi'⟩ _ =>
    (Runs.canonT _).mono fun U ⟨h1, h2⟩ => IteFits.of_colsOf hX hv
      (ColsOf.shape _ hX h1) (ColsOf.shape _ (hv' lo' hi') h2)) fun m => ?_
  exact ((TypedE.prefixB (D := fun d => d = n ∨ d = w) (fun _ h => h)).bindT fun p hp =>
    (TypedE.cellsLayB (.inr (.inl rfl)) (.inr (.inr rfl)) hp.1).bind fun ⟨lo', hi'⟩ _ =>
      ((Typed.canonTAny _).mono fun _ _ => trivial).toE).typed

/-- **A clear first bit** (`C.n ≠ T`): `andB` only builds the duplicate test, and `iteT` builds the fold. -/
private theorem cellsMap_ne_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {Iv : Tab (.arr A) (.arr A)} {P0 Z Y : Tab (.arr A) (.arr B)}
    {n c0 cn T : Nat} {cs vs ck : Cols} {R' : TabB} {t : Bld TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hB : ∃ c, ColsOf B c) (hcs : ColsOf (.arr A) cs) (hvs : ColsOf (.arr B) vs)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hR : TabHolds R' Rv rs)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (wR : Rv.WF) (wX : Vals.WF X) (hI : Tab.idU X = .ok Iv) (hP0 : Tab.nil (B := B) Iv.key = .ok P0)
    (hZ : Tab.zero = .ok Z)
    (hY : Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (Iv.key.1 + 2).toNat Iv P0 Z = .ok Y)
    (hb : rs[c0]? = some (.bit false)) (ht : BranchRuns I cs vs t) (htg : Grows I t) (hfo : Ordered fg.1)
    (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W Y Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (andB c0 (do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) >>= fun fn =>
      iteT fn cs vs t (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  obtain ⟨fg1, he1, hf1, ho1, hB1⟩ := andB_false_builds (I := I) (rs := rs)
    (d := do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) hb
    ((Runs.nubB _ _).bind fun _ _ => Runs.call1 _ (by rfl)) ((Grows.nubB _ _).bind fun _ => Grows.call1 _ _) hfo
  refine Builds.bind1F (Free.andB _ _) hB1 fun fn Q hfn m => ?_
  exact cellsMap_else_builds hc h63 hB hcs hvs hRk hRv (mapM_extends m hR) (mapM_extends m hx) (m hn) wR wX hI hP0 hZ
    hY hfn ht htg ho1 (hf1.2.2 hIg)
    fun fg2 W ys e g k v h => hkk fg2 W (Q ++ ys) (fun h' => get_app (m h')) (FExt.trans he1 e) (hf1.trans g) k v h

/-- **A duplicate key** (`C.n = T`, the keys' `nub` shorter): `andB` runs the duplicate test, and `iteT` builds the
    fold. -/
private theorem cellsMap_dup_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv Cnv Tv mv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {Iv : Tab (.arr A) (.arr A)}
    {P0 Z Y : Tab (.arr A) (.arr B)} {ckv : Vals .long Cnv} {y : Vals .long mv}
    {n c0 cn T : Nat} {cs vs ck : Cols} {R' : TabB} {t : Bld TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hB : ∃ c, ColsOf B c) (hcs : ColsOf (.arr A) cs) (hvs : ColsOf (.arr B) vs)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hR : TabHolds R' Rv rs)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (hck : ColsOf .long ck) (hckv : (Cols.regs ck).mapM (fun i => rs[i]?) = some ckv.regVals)
    (hcn : rs[cn]? = some (.size Cnv)) (hT : rs[T]? = some (.size Tv)) (hnub : Vals.nub ckv = .ok ⟨mv, y⟩)
    (hne : mv ≠ Tv)
    (wR : Rv.WF) (wX : Vals.WF X) (hI : Tab.idU X = .ok Iv) (hP0 : Tab.nil (B := B) Iv.key = .ok P0)
    (hZ : Tab.zero = .ok Z)
    (hY : Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
      (Iv.key.1 + 2).toNat Iv P0 Z = .ok Y)
    (hb : rs[c0]? = some (.bit true)) (ht : BranchRuns I cs vs t) (htg : Grows I t) (hfo : Ordered fg.1)
    (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W Y Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (andB c0 (do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) >>= fun fn =>
      iteT fn cs vs t (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  obtain ⟨z, hz, hzs⟩ := zMax_ok Cnv
  have hD : ∃ fg1, Builds abiOf I fg fg1 ((do call1 (kernel% USize.decEq) #[(← nubB cn ck).1, T]) >>= fun r =>
      Pure.pure #[r]) rs #[.bit false] := by
    simp only [bind_assoc]
    refine nubB_builds .long h63 hck hckv hcn hnub hz
      (fun _ _ _ _ g _ _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) hfo ?_
    intro fg2 k cs' ys _ _ _ _ hr
    obtain ⟨hk, -⟩ := mapM_get_cons hr
    dsimp only
    refine decEq_buildsE hk (get_app hT) fun r R h _ => ⟨fg2, Builds.pure fun who => ?_⟩
    simp [reg, h, hne]; rfl
  obtain ⟨fg1, hD⟩ := hD
  have ho1 : Ordered fg1.1 :=
    Builds.ordered hD (((Grows.nubB _ _).bind fun _ => Grows.call1 _ _).bind fun _ => Grows.pure _) hfo
  refine Builds.bind1F (Free.andB _ _) (andB_buildsG hb hD) fun fn Q hfn m => ?_
  exact cellsMap_else_builds hc h63 hB hcs hvs hRk hRv (mapM_extends m hR) (mapM_extends m hx) (m hn) wR wX hI hP0 hZ
    hY hfn ht htg ho1 (hD.2.1.2.2 hIg)
    fun fg2 W ys e g k v h => hkk fg2 W (Q ++ ys) (fun h' => get_app (m h')) (FExt.trans hD.1 e) (hD.2.1.trans g) k v h

/-- **Both bits set** (`C` has one row per position): `iteT` builds the `then` table, the canonical form of `X` paired
    with the images laid out by the widths (`prefixB`, `cellsLayB`); the fold branch only runs. -/
private theorem cellsMap_then_builds (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj} {nv Tv : USize}
    {X : Vals (.arr A) nv} {wc : Enc} {pay : Vals B Tv} {Y : Vals (.arr B) nv} {u : Tab (.arr A) (.arr B)}
    {n w T lo hi c : Nat} {cs Cv p : Cols} {R' : TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hY : Vals.cells nv wc pay = .ok Y)
    (hu : Tab.canon (⟨nv, X, Y⟩ : Tab (.arr A) (.arr B)) = .ok u)
    (hcs : ColsOf (.arr A) cs) (hC : ColsOf B Cv) (hp : ColsOf B p) (hr : repath B ".e" Cv = pure p)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hB : ∃ c, ColsOf B c)
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hn : rs[n]? = some (.size nv))
    (hw : rs[w]? = some (Reg.put wc)) (hT : rs[T]? = some (.size Tv))
    (hv : (Cols.regs p).mapM (fun i => rs[i]?) = some pay.regVals) (hc : rs[c]? = some (.bit true))
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val →
      TabHolds W u Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (iteT c cs [.arr "" T lo hi p] (do
        let (lo', hi') ← cellsLayB n w (← prefixB .add n w).1
        canonT ⟨n, cs, [.arr "" T lo' hi' (← repath B ".e" Cv)]⟩)
      (do mapFoldB A B (← coreflB n cs) R') >>= kk) rs out := by
  -- `Tab.zero` answers: the payload of `X` is a value of `A`, the images one of `B` (`Vals.fillers_ok`)
  have hZ : ∃ Z : Tab (.arr A) (.arr B), Tab.zero = .ok Z := by
    obtain ⟨_, _, _, _, _, -, hfc⟩ := id hcs
    obtain ⟨⟨a, ea, -⟩, -⟩ := Vals.fillers_ok A hfc X.2.2.2
    obtain ⟨⟨b, eb, -⟩, -⟩ := Vals.fillers_ok B hC pay
    obtain ⟨z, hz⟩ := Arr.zeros_ok (t := .i64) (n := 0) rfl
    exact ⟨⟨0, ⟨0, z, z, a⟩, ⟨0, z, z, b⟩⟩, by unfold Tab.zero; rw [Vals.none, Vals.none, hz, ea, eb]; rfl⟩
  have htr := cellsMap_then_runs (I := I) (n := n) (w := w) (T := T) (lo := lo) (hi := hi) (Cv' := p) hcs hC hp
  simp only [hr, pure_bind] at htr ⊢
  have hvs : ColsOf (.arr B) [.arr "" T lo hi p] := ⟨"", T, lo, hi, p, rfl, hp⟩
  have hvs' : ∀ lo' hi', ColsOf (.arr B) [.arr "" T lo' hi' p] := fun lo' hi' => ⟨"", T, lo', hi', p, rfl, hp⟩
  -- the fold branch only runs
  have her : BranchRuns I cs [.arr "" T lo hi p] (do mapFoldB A B (← coreflB n cs) R') := by
    refine BranchRuns.of ((Runs.coreflB _ _).bind fun U ⟨h1, h2⟩ =>
      (Runs.mapFoldB (ColsOf.shape _ hcs h1) (ColsOf.shape _ hcs h2) hRk hRv hB hZ).mono fun V ⟨k1, k2⟩ =>
        IteFits.of_colsOf hcs hvs k1 k2) fun m => ?_
    exact (Typed.coreflBAny _ _).bind fun _ _ => (Typed.mapFoldBAny A B _ _).mono fun _ _ => trivial
  obtain ⟨P, lo1, hi1, f7, f6, rfl, hP, hlo, hhi⟩ := cells_kernels hY
  obtain ⟨z0, r0, hz0, hk0, hr0e⟩ := colPrefix_kscan hP
  have hr0 : nv ≠ 0 → r0.2.isSome :=
    kscan_last_isSome (w := 8) rfl (Rel.Verify.kscanStream_ne (by decide) _ _ _) (colPrefix_hF hz0 (Or.inl rfl)) hk0
  subst hr0e
  refine iteT_true_builds (T := u) hcs hvs hc (fun kt ot hc' => ?_)
    (fun fg1 _ _ => her c rs.size fg1 _)
    (fun fg2 U ys e g u1 u2 hu' => hkk fg2 U (rs ++ ys) (fun h => get_app h) e g (ColsOf.shape _ hcs u1)
      (ColsOf.shape _ hvs u2) hu')
  refine funTab0_builds (Y := u) hfo
    (fun _ => (Grows.prefixB _ _ _).bind fun _ => (Grows.cellsLayB _ _ _).bind fun ⟨_, _⟩ => Grows.canonT _)
    (((TypedE.prefixB (D := fun d => d = n ∨ d = w) (fun _ h => h)).bindT fun q hq =>
      (TypedE.cellsLayB (.inr (.inl rfl)) (.inr (.inr rfl)) hq.1).bind fun ⟨_, _⟩ _ =>
        ((Typed.canonTAny _).mono fun _ _ => trivial).toE).typed)
    (fun kt' ot' h' => ?_)
    fun fg5 W ys5 _ _ _ u1 u2 hu' => ⟨fg5, hc' fg5 W (rs ++ ys5) (fun h => get_app h) u1 u2 hu'⟩
  simp only [bind_assoc]
  refine prefixB_builds (by rop) hn hw hz0 hk0 hr0 hfo fun fg2 q l ys _ _ ho2 hq _ => ?_
  dsimp only
  refine Builds.bind2F (Free.cellsLayB _ _ _)
    (cellsLayB_builds (get_app hn) (get_app hw) hq hlo hhi) fun lo' hi' Q hlo' hhi' m => ?_
  have m' : Extends rs Q := fun h => m (get_app h)
  obtain ⟨zc, hzc, hzs⟩ := zMax_ok nv
  have hreg : (TabB.mk n cs [.arr "" T lo' hi' p]).regs.mapM (fun i => Q[i]?) =
      some (.size nv :: (X.regVals ++ ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨Tv, lo1, hi1, pay⟩)) := by
    have e : (TabB.mk n cs [.arr "" T lo' hi' p]).regs = n :: (Cols.regs cs ++ T :: lo' :: hi' :: Cols.regs p) := by
      simp [TabB.regs, Cols.regs_append, Cols.regs, Col.regs]
    rw [e, List.mapM_cons, List.mapM_append]
    simp only [List.mapM_cons, mapM_extends m' hx, mapM_extends m' hv, m' hn, m' hT, hlo', hhi']
    rfl
  refine canonT_builds (R := (⟨nv, X, ⟨Tv, lo1, hi1, pay⟩⟩ : Tab (.arr A) (.arr B))) h63 hcs (hvs' _ _) hreg hu hzc
    (fun _ _ _ _ g _ _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) ho2 ?_
  intro fg3 U ys3 _ _ _ s1 s2 hrU
  exact ⟨fg3, h' fg3 U (Q ++ ys3) (fun h => get_app (m' h)) (ColsOf.shape _ hcs s1)
    (ColsOf.shape _ (hvs' _ _) s2) hrU⟩

/-- **`cellsMapBody` builds `tabCellsMap`**: the EXPAND of `X`'s widths, the images gathered, composed with `R` at the
    positions; then the laid-out images (`cellsMap_then_builds`) or the left fold (`cellsMap_ne/dup_builds`). -/
theorem cellsMapBody_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {u : Tab (.arr A) (.arr B)}
    {cs : Cols} {n : Nat} {R' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hmap : tabCellsMap Rv X = .ok u) (wR : Rv.WF) (wX : Vals.WF X)
    (hcs : ColsOf (.arr A) cs) (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val)
    (hB : ∃ c, ColsOf B c)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hR : TabHolds R' Rv rs) (hfo : Ordered fg.1) (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → ColsOf (.arr A) U.key → ColsOf (.arr B) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (cellsMapBody A B n cs R' >>= kk) rs out := by
  obtain ⟨m, lo, hi, f⟩ := X
  have hcs0 := hcs
  obtain ⟨px, mr, lr, hr, fc, rfl, hfc⟩ := hcs
  have hx' := hx
  simp only [Cols.regs, Col.regs, List.append_nil, ValsB.regVals] at hx'
  obtain ⟨hmr, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hlr, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hhr, hfr⟩ := mapM_get_cons hx'
  simp only [tabCellsMap] at hmap
  split at hmap; · cases hmap
  rename_i hBound
  simp only [pure_bind] at hmap
  obtain ⟨w, hw, h⟩ := Except.bind_eq_ok'.1 hmap
  obtain ⟨⟨T, G, um⟩, hExpand, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨sg, hsg, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ix, hix, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨v, hv, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ps, hps, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨⟨CN, Ck, Cv⟩, hC, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨dC, hdC, h⟩ := Except.bind_eq_ok'.1 h
  have hbf := cellsBound_facts h63 (n := nv) (m := m) hBound
  have hm63 : m.toNat < 2 ^ 63 := by have := USize.lt_iff_toNat_lt.1 hbf.2.1; omega
  have hPrefixBound : ∀ P, colPrefix .add nv w = .ok P → 0 < nv.toNat →
      ((P.raw .i64 nv)[nv.toNat - 1]?.getD 0).toNat < 2 ^ 63 := by
    obtain ⟨SN, EN, hse, hb, -⟩ := cellSpan_spec (fun i => wX.2.2.1 i trivial) hm63 f
    have wb (i : Nat) : EN i - SN i ≤ m.toNat := by have := hb i; omega
    have sBound (j : Nat) : ((List.range j).map fun i => EN i - SN i).sum ≤ j * m.toNat := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ', Nat.succ_mul]
        have := wb j
        omega
    intro P hP hPos
    rw [colPrefix_add_sum hP (fun i => EN i - SN i) (fun i h => (cellSpan_width hse hb hw i h).1) _ (by omega),
      Nat.sub_add_cancel (by omega : 1 ≤ nv.toNat)]
    change ((List.range nv.toNat).map fun i => EN i - SN i).sum % 2 ^ 64 < 2 ^ 63
    have := sBound nv.toNat
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hnul : hasNul w = false := (colMap_closed (by lockstep) hw).2.2
  have boundBuild {S : Array Val} {next : Bld (Array Nat)} (hn : S[n]? = some (.size nv))
      (hm : S[mr]? = some (.size m)) (hNext : ∀ S', Extends S S' → ∃ fg', Builds abiOf I fg fg' next S' out) :
      ∃ fg', Builds abiOf I fg fg' (cellsBoundB "map" n mr >>= fun _ => next) S out := by
    have hb : Builds abiOf I fg fg (cellsBoundB "map" n mr >>= fun _ => pure #[]) S #[] :=
      cellsBoundB_builds hn hm hbf.1 hbf.2.1 hbf.2.2 (fun _ _ => Builds.pure fun _ => by simp <;> rfl)
    have h := Builds.bindF (k := fun _ => next)
      (Free.bind (Free.cellsBoundB "map" n mr) (fun _ => Free.pure #[])) hb
      (fun _ xs _ => hNext (S ++ xs) (fun h => get_app h))
    simpa only [bind_assoc, pure_bind] using h
  unfold Plan.cellsMapBody
  simp only [arrCol, pure_bind, bind_assoc]
  refine boundBuild hn hmr fun S0 E0 => ?_
  obtain ⟨wf, hscanw⟩ := colMap_kscan hw
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds (E0 hn) (E0 hhr) (enc_get_put _) (E0 hlr) (enc_get_put _) (by rop)
      (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hscanw) fun wr S1 hwr m1 => ?_
  have E1 : Extends rs S1 := fun h => m1 (E0 h)
  refine expandB_spec (E1 hn) hwr hnul hPrefixBound hExpand hfo ?_
  intro fg2 zs rt rg ru hF2 hG2 hOrd2 hEx
  obtain ⟨htr, hEx⟩ := mapM_get_cons hEx
  obtain ⟨hgr, hEx⟩ := mapM_get_cons hEx
  obtain ⟨hur, -⟩ := mapM_get_cons hEx
  have E2 : Extends rs (S1 ++ zs) := fun h => get_app (E1 h)
  have hwr2 : (S1 ++ zs)[wr]? = some (Reg.put w) := get_app hwr
  dsimp only
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 htr hgr (E2 hn) (E2 hlr) hsg)
    fun sgr S3 hsgr m3 => ?_
  have E3 : Extends rs S3 := fun h => m3 (E2 h)
  obtain ⟨af, hscana⟩ := colMap_kscan hix
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds (m3 htr) hsgr (enc_get_put _) (m3 hur) (enc_get_put _) (by rop)
      (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hscana) fun ixr S4 hixr m4 => ?_
  have E4 : Extends rs S4 := fun h => m4 (E3 h)
  refine gatherCols_builds A hfc (mapM_extends E4 hfr) (m4 (m3 htr)) hixr (E4 hmr) hv hOrd2 ?_
  intro fg3 vc xs hF3 hG3 hOrd3 hvs_s hvr
  have hvc : ColsOf A vc := ColsOf.shape _ hfc hvs_s
  have m5 : Extends S4 (S4 ++ xs) := fun h => get_app h
  refine Builds.bind1F Free.posB posB_builds fun pa S6 hpa m6 => ?_
  have E6 : Extends rs S6 := fun h => m6 (m5 (E4 h))
  have htr6 : S6[rt]? = some (.size T) := m6 (m5 (m4 (m3 htr)))
  have hwr6 : S6[wr]? = some (Reg.put w) := m6 (m5 (m4 (m3 hwr2)))
  have wv : (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A).WF :=
    ⟨trivial, Vals.gather_wf hv wX.2.2.2⟩
  have hC' : Tab.compWith Tab.blockRows (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) Rv =
      .ok ⟨CN, Ck, Cv⟩ := by rw [← compWith_pos_eq _ Rv hps]; exact hC
  have hPos : TabHolds (⟨rt, [.atom "" .i64 pa], vc⟩ : TabB)
      (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) S6 := by
    have e : (TabB.mk rt [.atom "" .i64 pa] vc).regs = rt :: pa :: Cols.regs vc := by
      simp [TabB.regs, Cols.regs, Col.regs]
    unfold TabHolds
    rw [e, List.mapM_cons, List.mapM_cons]
    simp only [htr6, hpa, mapM_extends m6 hvr]
    rfl
  refine compWithB_builds hc h63 .long A B (bound := Tab.blockRows) (R' := ⟨rt, [.atom "" .i64 pa], vc⟩)
    (packT_tabSpecWF h63) wv wR ⟨"", pa, rfl⟩ hvc hRk hRv hPos (mapM_extends E6 hR)
    (Tab.compWith_eq_from (bound := Tab.blockRows) hC' wv wR) hOrd3 ?_
  intro fg4 C1 ys4 hF4 hG4 hOrd4 hCk_s hCv_s hC1
  have hCk : ColsOf .long C1.key := ColsOf.shape _ (⟨"", pa, rfl⟩ : ColsOf .long [.atom "" .i64 pa]) hCk_s
  have hCv : ColsOf B C1.val := ColsOf.shape _ hRv hCv_s
  obtain ⟨hCn, hCkr, hCvr⟩ := TabHolds.parts hCk hC1
  have m7 : Extends S6 (S6 ++ ys4) := fun h => get_app h
  have E7 : Extends rs (S6 ++ ys4) := fun h => m7 (E6 h)
  refine decEq_buildsE hCn (m7 htr6) fun c0 S8 hc0 m8 => ?_
  have E8 : Extends rs S8 := fun h => m8 (E7 h)
  have htr8 : S8[rt]? = some (.size T) := m8 (m7 htr6)
  have hn8 := E8 hn
  have hx8 := mapM_extends E8 hx
  have hR8 : TabHolds R' Rv S8 := mapM_extends E8 hR
  have hCn8 := m8 hCn
  have hCkr8 := mapM_extends m8 hCkr
  obtain ⟨p, hp, hpc, hpR⟩ := repath_eq B (pre := ".e") hCv
  have hCvr8 : (Cols.regs p).mapM (fun i => S8[i]?) = some Cv.regVals := by rw [hpR]; exact mapM_extends m8 hCvr
  have htr_then := cellsMap_then_runs (I := I) (n := n) (w := wr) (T := rt) (lo := lr) (hi := hr) (Cv' := p) hcs0 hCv hpc
  simp only [hp, pure_bind] at htr_then ⊢
  have hvs : ColsOf (.arr B) [.arr "" rt lr hr p] := ⟨"", rt, lr, hr, p, rfl, hpc⟩
  have htg : Grows I (do
      let (lo', hi') ← cellsLayB n wr (← prefixB .add n wr).1
      canonT ⟨n, [.arr px mr lr hr fc], [.arr "" rt lo' hi' p]⟩) :=
    (Grows.prefixB _ _ _).bind fun _ => (Grows.cellsLayB _ _ _).bind fun ⟨_, _⟩ => Grows.canonT _
  have hF14 : ∃ e, fg4.1 = fg.1 ++ e := FExt.trans hF2 (FExt.trans hF3 hF4)
  have hG14 : GExt I fg fg4 := hG2.trans (hG3.trans hG4)
  -- the continuation from any registers past `S8`
  have done : ∀ (fg5 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends S8 Rn → (∃ e, fg5.1 = fg4.1 ++ e) →
      GExt I fg4 fg5 → ColsOf (.arr A) W.key → ColsOf (.arr B) W.val → TabHolds W u Rn →
      ∃ fg', Builds abiOf I fg5 fg' (kk W) Rn out := by
    intro fg5 W Rn mR e g k vk hW
    obtain ⟨ys, rfl⟩ := Extends.exists_app (rs := rs) (R := Rn) fun h => mR (E8 h)
    exact hkk fg5 W ys (FExt.trans hF14 e) (hG14.trans g) k vk hW
  -- the fold branch of the model
  have hfold : (do
        let Iv : Tab (.arr A) (.arr A) ← Tab.idU (⟨m, lo, hi, f⟩ : Vals (.arr A) nv)
        Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv))) (Iv.key.1.toNat + 2)
          Iv (← Tab.nil Iv.key) (← (Tab.zero : Except String (Tab (.arr A) (.arr B))))) = .ok u →
      ∃ (Iv : Tab (.arr A) (.arr A)) (P0 Z : Tab (.arr A) (.arr B)),
        Tab.idU (⟨m, lo, hi, f⟩ : Vals (.arr A) nv) = .ok Iv ∧ Tab.nil (B := B) Iv.key = .ok P0 ∧ Tab.zero = .ok Z ∧
        Tab.foldRounds Tab.peelL (fun acc el => do Tab.snoc (← acc.pair (← el.comp Rv)))
          (Iv.key.1 + 2).toNat Iv P0 Z = .ok u := by
    intro h
    obtain ⟨Iv, hI, h⟩ := Except.bind_eq_ok'.1 h
    obtain ⟨P0, hP0, h⟩ := Except.bind_eq_ok'.1 h
    obtain ⟨Z, hZ0, h⟩ := Except.bind_eq_ok'.1 h
    exact ⟨Iv, P0, Z, hI, hP0, hZ0, by rw [idU_rounds h63 hI hm63]; exact h⟩
  by_cases hCT : CN ≠ T
  · have hcond : (CN == T && dC.n == T) = false := by simp [hCT]
    simp only [hcond, Bool.false_eq_true, if_false] at h
    obtain ⟨Iv, P0, Z, hI, hP0, hZ0, hY⟩ := hfold h
    have hb : S8[c0]? = some (.bit false) := by simpa [hCT] using hc0
    exact cellsMap_ne_builds hc h63 hB hcs0 hvs hRk hRv hR8 hx8 hn8 wR wX hI hP0 hZ0 hY hb htr_then htg hOrd4
      (hG14.2.2 hIg) done
  replace hCT : CN = T := Decidable.not_not.1 hCT
  have hb : S8[c0]? = some (.bit true) := by simpa [hCT] using hc0
  unfold Tab.dom at hdC
  cases hnub : Vals.nub Ck with
  | error e => rw [hnub] at hdC; cases hdC
  | ok r =>
    rw [hnub] at hdC
    cases hdC
    obtain ⟨mv, y⟩ := r
    by_cases hmv : mv ≠ T
    · have hcond : (CN == T && mv == T) = false := by simp [hmv]
      simp only [hcond, Bool.false_eq_true, if_false] at h
      obtain ⟨Iv, P0, Z, hI, hP0, hZ0, hY⟩ := hfold h
      exact cellsMap_dup_builds hc h63 hB hcs0 hvs hRk hRv hR8 hx8 hn8 hCk hCkr8 hCn8 htr8 hnub hmv wR wX hI hP0 hZ0 hY
        hb htr_then htg hOrd4 (hG14.2.2 hIg) done
    replace hmv : mv = T := Decidable.not_not.1 hmv
    have hcond : (CN == T && mv == T) = true := by simp [hCT, hmv]
    simp only [hcond, if_true] at h
    subst CN
    obtain ⟨Y, hY, hCanon⟩ := Except.bind_eq_ok'.1 h
    obtain ⟨z, hz, hzs⟩ := zMax_ok T
    have hD : ∃ fg5, Builds abiOf I fg4 fg5 ((do call1 (kernel% USize.decEq) #[(← nubB C1.n C1.key).1, rt]) >>= fun r =>
        Pure.pure #[r]) S8 #[.bit true] := by
      simp only [bind_assoc]
      refine nubB_builds .long h63 hCk hCkr8 hCn8 hnub hz
        (fun _ _ _ _ g _ _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) hOrd4 ?_
      intro fg5 k cs' ys _ _ _ _ hr'
      obtain ⟨hk, -⟩ := mapM_get_cons hr'
      dsimp only
      refine decEq_buildsE hk (get_app htr8) fun r R h _ => ⟨fg5, Builds.pure fun who => ?_⟩
      simp [reg, h, hmv]; rfl
    obtain ⟨fg5, hD⟩ := hD
    have ho5 : Ordered fg5.1 :=
      Builds.ordered hD (((Grows.nubB _ _).bind fun _ => Grows.call1 _ _).bind fun _ => Grows.pure _) hOrd4
    refine Builds.bind1F (Free.andB _ _) (andB_buildsG hb hD) fun fn S9 hfn m9 => ?_
    have key := cellsMap_then_builds (I := I) (n := n) (w := wr) (T := rt) (lo := lr) (hi := hr) (c := fn)
      (cs := [.arr px mr lr hr fc]) (Cv := C1.val) (p := p) (R' := R') (fg := fg5) (rs := S9) (kk := kk) (out := out)
      (X := ⟨m, lo, hi, f⟩) (u := u) h63 (wc := w) (pay := Cv) (Y := Y) hY hCanon hcs0 hCv hpc hp hRk hRv hB
      (mapM_extends m9 hx8) (m9 hn8) (m9 (m8 (m7 hwr6))) (m9 htr8) (mapM_extends m9 hCvr8) hfn ho5
      (fun fg6 W Rn mR e g k vk hW => done fg6 W Rn (fun h => mR (m9 h)) (FExt.trans hD.1 e) (hD.2.1.trans g) k vk hW)
    simp only [hp, pure_bind] at key
    exact key

/-- **`cellsMapB` builds `tabCellsMap`**: `cellsMapBody_builds` inside the function `funVR_builds` calls. -/
theorem cellsMapB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj}
    {nv : USize} {X : Vals (.arr A) nv} {Rv : Tab A B} {u : Tab (.arr A) (.arr B)}
    {cs : Cols} {n : Nat} {R' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hmap : tabCellsMap Rv X = .ok u) (wR : Rv.WF) (wX : Vals.WF X)
    (hcs : ColsOf (.arr A) cs) (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val)
    (hB : ∃ c, ColsOf B c)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hR : TabHolds R' Rv rs) (hfo : Ordered fg.1) (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr A) U.key → ColsOf (.arr B) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (cellsMapB A B n cs R' >>= kk) rs out := by
  change ∃ fg', Builds abiOf I fg fg'
    (funV n cs [R'] (fun n X Rs => match Rs with | [R] => cellsMapBody A B n X R | _ => throw "F: not one table") >>= kk)
    rs out
  have hlx : (Cols.regs cs).length = X.regVals.length := ColsOf.regs_length hcs X
  have hlR := omapM_length hR
  refine funVR_builds (P := fun U => ColsOf (.arr A) U.key ∧ ColsOf (.arr B) U.val)
    (o := (tabVals u).toArray) hx hn hR hfo
    (fun n X Ts => by
      rcases Ts with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> first | exact Grows.throw _ | exact Grows.cellsMapBody (I := I) A B n X v)
    ?_ ?_ ?_ ?_ ?_
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk u.key
    have h2 := ColsOf.regs_length hv u.val
    simp [tabVals, TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' R'' _ _ _ hrX hrR
    exact (Typed.cellsMapBody A B (Nat.le_refl _) (fun a h => by rw [hrX, List.mem_range'_1] at h; omega)
      fun a h => by rw [hrR, List.mem_range'_1] at h; omega).mono fun _ _ => trivial
  · intro cs' R'' hsX hsK hsV hrX hrR
    obtain ⟨hnr, hxr, hRr⟩ := lamV_reads rs (.size nv) X.regVals (tabVals Rv)
    rw [hlx] at hrX
    rw [hlx, hlR] at hrR
    rw [← hrX] at hxr
    rw [← hrR] at hRr
    show ∃ fg1, Builds abiOf I fg fg1 (cellsMapBody A B rs.size cs' R'' >>= answerRegs _) _ _
    refine cellsMapBody_builds hc h63 hmap wR wX (ColsOf.shape _ hcs hsX) (ColsOf.shape _ hRk hsK)
      (ColsOf.shape _ hRv hsV) hB hnr hxr hRr hfo hIg fun fg2 U ys _ _ k v hW => ?_
    exact ⟨fg2, Builds.answerRegs ⟨k, v⟩ (by rw [tabsRegs_eq]) (fun who => by simpa using reads_of (who := who) hW)⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by simpa [TabHolds] using hr)

end Rel.Lang.Plan
