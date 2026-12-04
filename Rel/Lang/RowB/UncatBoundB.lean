module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`uncatBoundB` passes where `Tab.uncat`'s `2^63` check does**: `nv < 2^63`, `mv < 2^63`, and
    `¬ 2^63 / (mv + 2) < nv + 1`. -/
theorem uncatBoundB_builds {fg fg' : Array Fun × Array Fun} {rs : Array Val} {n m : Nat}
    {nv mv : USize} {k : Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hn : rs[n]? = some (.size nv)) (hm : rs[m]? = some (.size mv))
    (hb : ¬ 2 ^ 63 ≤ nv.toNat * (mv.toNat + 1) + nv.toNat + mv.toNat + 1)
    (hk : ∀ R, Extends rs R → Builds abiOf I fg fg' k R out) :
    Builds abiOf I fg fg' (uncatBoundB n m >>= fun _ => k) rs out := by
  have hnv : nv.toNat < 2 ^ 63 := by have := Nat.zero_le (nv.toNat * (mv.toNat + 1)); omega
  have hmv : mv.toNat < 2 ^ 63 := by have := Nat.zero_le (nv.toNat * (mv.toNat + 1)); omega
  have hsz : 2 ^ 63 < USize.size := h63 ▸ USize.toNat_lt_size (2 ^ 63)
  have h2_nat : (2 : USize).toNat = 2 := by
    show (USize.ofNat 2).toNat = 2
    exact USize.toNat_ofNat_of_lt' (by omega)
  have e1 : (mv + 2).toNat = mv.toNat + 2 := by
    rw [USize.toNat_add, h2_nat]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  have e2 : (nv + 1).toNat = nv.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  have h1 : nv < 2 ^ 63 := USize.lt_iff_toNat_lt.2 (by rw [h63]; exact hnv)
  have h2 : mv < 2 ^ 63 := USize.lt_iff_toNat_lt.2 (by rw [h63]; exact hmv)
  have h3 : ¬ 2 ^ 63 / (mv + 2) < nv + 1 := by
    rw [USize.lt_iff_toNat_lt, USize.toNat_div, e1, e2, h63]
    intro h
    have := (Nat.div_lt_iff_lt_mul (by omega)).1 h
    have e : (nv.toNat + 1) * (mv.toNat + 2) = nv.toNat * (mv.toNat + 1) + nv.toNat + mv.toNat + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  unfold uncatBoundB
  simp only [bind_assoc]
  refine Builds.litG fun c R1 hc1 m1 => ?_
  up m1 [hn hm]
  refine Builds.call1G (vs := #[.size nv, .size (2 ^ 63)]) (v := .bit true) (by abiK) (by rop) ?_ ?_ rfl
    fun a R2 ha2 m2 => ?_
  · rw [List.mapM_toArray]
    simp [reg, hn, hc1]
    rfl
  · simp [arg]
    exact out_decLt h1
  up m2 [hn hm hc1]
  refine Builds.bind1G (o := Val.bit true) (andB_builds ha2 ?_) fun ok R3 hok3 m3 => ?_
  · simp only [bind_assoc]
    refine Builds.call1G (vs := #[.size mv, .size (2 ^ 63)]) (v := .bit true) (by abiK) (by rop) ?_ ?_ rfl
      fun b R4 hb4 m4 => ?_
    · rw [List.mapM_toArray]
      simp [reg, hm, hc1]
      rfl
    · simp [arg]
      exact out_decLt h2
    up m4 [hn hm hc1]
    refine andB_builds hb4 ?_
    simp only [bind_assoc]
    refine Builds.litG fun two R5 htwo5 m5 => ?_
    up m5 [hn hm hc1]
    refine Builds.call1G (vs := #[.size mv, .size 2]) (v := .size (mv + 2)) (by abiK) (by rop) ?_ ?_ rfl
      fun t1 R6 ht6 m6 => ?_
    · rw [List.mapM_toArray]
      simp [reg, hm, htwo5]
      rfl
    · simp [arg]
      rfl
    up m6 [hn hc1]
    refine Builds.call1G (vs := #[.size (2 ^ 63), .size (mv + 2)]) (v := .size (2 ^ 63 / (mv + 2))) (by abiK)
      (by rop) ?_ ?_ rfl fun q R7 hq7 m7 => ?_
    · rw [List.mapM_toArray]
      simp [reg, hc1, ht6]
      rfl
    · simp [arg]
      rfl
    up m7 [hn]
    refine Builds.litG fun one R8 ho8 m8 => ?_
    up m8 [hn hq7]
    refine Builds.call1G (vs := #[.size nv, .size 1]) (v := .size (nv + 1)) (by abiK) (by rop) ?_ ?_ rfl
      fun t2 R9 ht9 m9 => ?_
    · rw [List.mapM_toArray]
      simp [reg, hn, ho8]
      rfl
    · simp [arg]
      rfl
    up m9 [hq7]
    refine Builds.call1G (vs := #[.size (2 ^ 63 / (mv + 2)), .size (nv + 1)]) (v := .bit false) (by abiK)
      (by rop) ?_ ?_ rfl fun t3 R10 ht10 m10 => ?_
    · rw [List.mapM_toArray]
      simp [reg, hq7, ht9]
      rfl
    · simp [arg]
      exact out_decLt_not h3
    exact ite1_builds (bt := false) (vt := .bit false) (ve := .bit true) ht10
      (Builds.litG fun r R hr m => Builds.pure fun who => by simp [reg, hr]; rfl)
      (Builds.litG fun r R hr m => Builds.pure fun who => by simp [reg, hr]; rfl)
  · exact Builds.guard hok3 (hk R3 fun h => m3 (m2 (m1 h)))

/-- **`uncat`'s cell-widths in kernels**: `colMap .sub nv hi.enc lo.enc .i64 .i64 [] [(.add, 1)] = .ok w`
    equals `kscan .sub` of `(hi, lo)` then `kscan .add` with `colConst nv 1` (`constOp_total`, `colMap_const_eq`). -/
theorem uncatWidths_kernels {nv : USize} (lo hi : Arr .i64 nv) {w : Enc}
    (hw : colMap .sub nv hi.enc lo.enc .i64 .i64 [] [(.add, 1)] = .ok w) :
    ∃ s1 f1 k1 f2,
      kscan .sub false .i64 .i64 nv none [(nv, hi.enc), (nv, lo.enc)] [] [] = .ok (s1, f1) ∧
      kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 1 = .ok k1 ∧
      kscan .add false .i64 .i64 nv none [(nv, s1), (nv, k1)] [] [] = .ok (w, f2) := by
  obtain ⟨-, hshi, hslo, -, -⟩ := colMap_enc hw (by simp [kscanStream]) (by decide) (.inl rfl)
  obtain ⟨o1, ho1⟩ := colMap_ok (op := .sub) (t := .i64) rfl hshi hslo hi.plain lo.plain (fun i hi' c => ⟨_, rfl⟩)
  obtain ⟨f1, hs1⟩ := colMap_kscan ho1
  obtain ⟨md, pk, hk1⟩ := colConst_ok nv 1
  have hk1' := hk1
  rw [Rel.colConst_eq] at hk1'
  obtain ⟨hkw, hkn⟩ := colConst_plain hk1
  obtain ⟨hg1, -⟩ := colMap_get ho1
  have hn1 := (colMap_closed (op := .sub) (by lockstep) ho1).2.2
  obtain ⟨o2, ho2⟩ := colMap_ok (op := .add) (t := .i64) rfl hg1 (by rw [colConst_raw hk1]; simp)
    hn1 hkn (fun i hi' c => ⟨_, rfl⟩)
  obtain ⟨f2, hs2⟩ := colMap_kscan ho2
  have hoi : o2 = w := by
    obtain ⟨e2, -, -, hsz2, hr2⟩ := colMap_enc ho2 (by lockstep) (by decide) (.inr (by simp [hn1, hkn]))
    obtain ⟨e1, -, -, hsz1, hr1⟩ := colMap_enc hw (by simp [kscanStream]) (by decide) (.inl rfl)
    obtain ⟨-, -, -, -, hr0⟩ := colMap_enc ho1 (by lockstep) (by decide) (.inl rfl)
    rw [e2, e1]
    refine congrArg (wordsFoR ·) (Array.ext (by rw [hsz2, hsz1]) fun i h1 h2 => ?_)
    obtain ⟨x, y, v, w2, hx, hy, hv, hw2, hoi⟩ := hr2 i (by omega)
    obtain ⟨x', y', v', w1, hx', hy', hv', hw1, hei⟩ := hr1 i (by omega)
    obtain ⟨x0, y0, v0, w0, hx0, hy0, hv0, hw0, hoi0⟩ := hr0 i (by omega)
    simp only [chain, List.foldlM_nil, List.foldlM_cons, pure, Except.pure, Except.ok.injEq] at hx hy hw2 hx' hy' hw1 hx0 hy0 hw0
    subst hx hy hw2 hx' hy' hx0 hy0 hw0
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv' hv0
    subst hv' hv0
    have hne : (QAtomicType.i64 = QAtomicType.u1) = False := by decide
    have hiN : i < nv.toNat := by omega
    rw [Array.getElem?_eq_getElem h1] at hoi
    rw [Array.getElem?_eq_getElem h2] at hei
    simp only [hne, if_false] at hei hoi hoi0
    rw [hoi0, Option.getD_some, colConst_raw hk1, Array.getElem?_replicate, if_pos hiN, Option.getD_some] at hv
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv
    simp only [Rel.Kernel.Op.eval, Bind.bind, Except.bind, Except.ok.injEq] at hw1
    rw [Option.some.inj hoi, Option.some.inj hei]
    subst hv hw1
    exact UInt64.add_comm _ _
  exact ⟨o1, f1, _, f2, hs1, hk1', hoi ▸ hs2⟩

end Rel.Lang.Plan
