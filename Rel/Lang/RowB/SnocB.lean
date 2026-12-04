module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF
public import Rel.Lang.RowB.CellCatB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

private theorem grows_cellCatB (B : Obj) (n : Nat) (x y : Nat × Nat × Nat × Cols) :
    Grows I (cellCatB B n x y) := by
  unfold cellCatB
  refine (Grows.catB _ _).bind fun ⟨N, off⟩ => (Grows.cellsBoundB _ _ _).bind fun _ =>
    (Grows.concatB (Col.sizes x.2.2.2 + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.expandB _ _).bind fun ⟨T, G, u⟩ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.u64B _).bind fun _ => (Grows.constB _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
    (Grows.prefixB _ _ _).bind fun _ => (Grows.cellsLayB _ _ _).bind fun ⟨lo', hi'⟩ =>
    (Grows.repath _ _ _).bind fun _ => Grows.pure _

private theorem typed_cellCatB {lv : Nat} (B : Obj) {n : Nat} {x y : Nat × Nat × Nat × Cols}
    (hn : lv ≤ n)
    (hx : lv ≤ x.1 ∧ lv ≤ x.2.1 ∧ lv ≤ x.2.2.1 ∧ AllGe lv (Cols.regs x.2.2.2))
    (hy : lv ≤ y.1 ∧ lv ≤ y.2.1 ∧ lv ≤ y.2.2.1 ∧ AllGe lv (Cols.regs y.2.2.2)) :
    Typed lv (fun c => AllGe lv (Col.regs c)) (cellCatB B n x y) := by
  unfold cellCatB
  refine (Typed.catB hx.1 hy.1).bind fun ⟨N, off⟩ ⟨hN, hoff⟩ => ?_
  refine (Typed.cellsBoundB hn hN).bind fun _ _ => ?_
  refine (Typed.concatBOf (S := []) (Col.sizes x.2.2.2 + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)
    (Or.inl hN) hx.1 hy.1 hx.2.2.2 hy.2.2.2).bind fun F hF => ?_
  have hF' : AllGe lv (Cols.regs F) := fun a ha => by
    rcases hF a ha with h | h
    · exact h
    · cases h
  refine (Typed.mapB hn hx.2.2.1 hx.2.1).bind fun w1 hw1 => ?_
  refine (Typed.mapB hn hy.2.2.1 hy.2.1).bind fun w2 hw2 => ?_
  refine (Typed.mapB hn hw1 hw2).bind fun w hw => ?_
  refine (Typed.expandB hn hw).bind fun ⟨T, G, u⟩ ⟨hT, hG, hu⟩ => ?_
  dsimp only at hT hG hu
  refine Typed.gatherB.bind fun g1 hg1 => ?_
  refine (Typed.mapB hT hg1 hu).bind fun a ha => ?_
  refine Typed.u64B.bind fun u64 hu64 => ?_
  refine Typed.constB.bind fun c1 hc1 => ?_
  refine (Typed.mapB hn hy.2.1 hc1).bind fun m1 hm1 => ?_
  refine (Typed.mapB hn hm1 hw1).bind fun m2 hm2 => ?_
  refine Typed.gatherB.bind fun g2 hg2 => ?_
  refine (Typed.mapB hT hg2 hu).bind fun b hb => ?_
  refine Typed.gatherB.bind fun g3 hg3 => ?_
  refine (Typed.mapB hT hu hg3).bind fun c hc => ?_
  refine (Typed.mapB hT ha hb).bind fun ab hab => ?_
  refine (Typed.mapB hT hc hab).bind fun cm hcm => ?_
  refine (Typed.mapB hT hb hcm).bind fun idx hidx => ?_
  refine (Typed.gatherCols hT _ _ hN hF').bind fun pay hpay => ?_
  refine (Typed.prefixB hn hw).bind fun pr hpr => ?_
  refine (Typed.cellsLayB hn hw hpr.1).bind fun ⟨lo', hi'⟩ ⟨hlo', hhi'⟩ => ?_
  refine (Typed.repath _ _ _ hpay).bind fun r hr => ?_
  refine Typed.pure fun a ha => ?_
  simp only [Col.regs, List.mem_cons, List.mem_append, List.not_mem_nil, false_or, or_assoc] at ha
  rcases ha with rfl | rfl | rfl | ha
  · exact hT
  · exact hlo'
  · exact hhi'
  · exact hr a ha

private theorem pos_raw_eq {n : USize} {pos : Arr .i64 n} (hpos : Arr.pos n = .ok pos)
    {k : Nat} (hk : k < n.toNat) :
    (Enc.raw .i64 n pos.enc)[k]?.getD 0 = (Enc.raw .i64 n (.pos : Enc))[k]?.getD 0 := by
  have hsh : shiftCol n 0 = .ok pos.enc := by
    unfold Arr.pos at hpos
    split at hpos
    · cases hpos; assumption
    · cases hpos
  rw [shiftCol_raw hsh k hk, k.toUInt64.add_zero]
  simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, hk, ↓reduceIte, Option.map_some,
    Option.getD_some]

private theorem colMap_sub_pos {n : USize} {hi1 pos : Arr .i64 n} (hpos : Arr.pos n = .ok pos)
    {w2 : Enc} (hw2 : colMap .sub n hi1.enc pos.enc = .ok w2) :
    colMap .sub n hi1.enc (.pos : Enc) = .ok w2 := by
  have hsz_pos : (Enc.raw .i64 n (.pos : Enc)).size = n.toNat := by
    have : Enc.raw .i64 n (.pos : Enc) = (Array.range n.toNat).map UInt64.ofNat := rfl
    simp [this]
  obtain ⟨o, ho⟩ := colMap_ok (op := .sub) (t := .i64) rfl (Rel.Verify.raw_size_wf rfl hi1.wf) hsz_pos
    hi1.plain rfl (fun _ _ _ => ⟨_, rfl⟩)
  have heq : o = w2 := by
    obtain ⟨e1, -, -, hsz1, hr1⟩ := colMap_enc ho (by lockstep) (by decide) (.inl rfl)
    obtain ⟨e2, -, -, hsz2, hr2⟩ := colMap_enc hw2 (by lockstep) (by decide) (.inl rfl)
    rw [e1, e2]
    refine congrArg (wordsFoR ·) (Array.ext (by rw [hsz1, hsz2]) fun i h1 h2 => ?_)
    obtain ⟨x1, y1, v1, w1', hx1, hy1, hv1, hw1', hoi1⟩ := hr1 i (by omega)
    obtain ⟨x2, y2, v2, w2', hx2, hy2, hv2, hw2', hoi2⟩ := hr2 i (by omega)
    simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hx1 hy1 hw1' hx2 hy2 hw2'
    subst hx1 hy1 hw1' hx2 hy2 hw2'
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv1 hv2
    subst hv1 hv2
    have hne : (QAtomicType.i64 = QAtomicType.u1) = False := by decide
    have hiN : i < n.toNat := by omega
    rw [Array.getElem?_eq_getElem h1] at hoi1
    rw [Array.getElem?_eq_getElem h2] at hoi2
    simp only [hne, if_false] at hoi1 hoi2
    rw [Option.some.inj hoi1, Option.some.inj hoi2, pos_raw_eq hpos hiN]
  exact heq ▸ ho

private theorem colMap_shift_pos {n : USize} {pos : Arr .i64 n} (hpos : Arr.pos n = .ok pos)
    {s : UInt64} {d0 : Enc} (hd0 : colMap .first n pos.enc pos.enc .i64 .i64 [] [(.add, s)] = .ok d0) :
    colMap .first n (.pos : Enc) (.pos : Enc) .i64 .i64 [] [(.add, s)] = .ok d0 := by
  have hsz_pos : (Enc.raw .i64 n (.pos : Enc)).size = n.toNat := by
    have : Enc.raw .i64 n (.pos : Enc) = (Array.range n.toNat).map UInt64.ofNat := rfl
    simp [this]
  obtain ⟨r, hr⟩ := kscan_post_ok (op := .first) (rev := false) (s := .i64) (t := .i64)
    (n := n) (seg := none) (c := (.pos : Enc)) (cs := [(.pos : Enc)])
    (post := [(.add, s)]) (fun _ h => by cases h)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact hsz_pos)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl)
    (by simp [kscanStream]) rfl (fun _ _ _ _ _ => ⟨_, rfl⟩)
    (fun _ p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl)
  have ho : colMap .first n (.pos : Enc) (.pos : Enc) .i64 .i64 [] [(.add, s)] = .ok r.1 := by
    unfold colMap
    rw [show [(n, (.pos : Enc)), (n, (.pos : Enc))] = List.map (fun x => (n, x)) [(.pos : Enc), (.pos : Enc)] from rfl,
      hr]
    rfl
  have heq : r.1 = d0 := by
    obtain ⟨e1, -, -, hsz1, hr1⟩ := colMap_enc ho (by simp [kscanStream]) (by decide) (.inl rfl)
    obtain ⟨e2, -, -, hsz2, hr2⟩ := colMap_enc hd0 (by simp [kscanStream]) (by decide) (.inl rfl)
    rw [e1, e2]
    refine congrArg (wordsFoR ·) (Array.ext (by rw [hsz1, hsz2]) fun i h1 h2 => ?_)
    obtain ⟨x1, y1, v1, w1', hx1, hy1, hv1, hw1', hoi1⟩ := hr1 i (by omega)
    obtain ⟨x2, y2, v2, w2', hx2, hy2, hv2, hw2', hoi2⟩ := hr2 i (by omega)
    simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hx1 hy1 hx2 hy2
    subst hx1 hy1 hx2 hy2
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv1 hv2
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, Rel.Kernel.Op.eval,
      pure, Except.pure, Except.ok.injEq] at hw1' hw2'
    subst hv1 hv2 hw1' hw2'
    have hne : (QAtomicType.i64 = QAtomicType.u1) = False := by decide
    have hiN : i < n.toNat := by omega
    rw [Array.getElem?_eq_getElem h1] at hoi1
    rw [Array.getElem?_eq_getElem h2] at hoi2
    simp only [hne, if_false] at hoi1 hoi2
    rw [Option.some.inj hoi1, Option.some.inj hoi2, pos_raw_eq hpos hiN]
  exact heq ▸ ho

/-- **`snocB` builds `Tab.snoc`**: `funT_builds` over `[P]`, `arrCol (P.val.take 1)`,
    `Vals.tau` on `P.val.drop 1` (`posB`, `wordsB 1`, `mapB .add`, `repath`), `cellCatB_builds`, and `canonT_builds`. -/
theorem snocB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {K B : Obj}
    {Pv : Tab K (.prod (.arr B) B)} {Pu : Tab K (.arr B)} {P : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hsnoc : Tab.snoc Pv = .ok Pu) (hw : Pv.WF)
    (hPk : ColsOf K P.key) (hPv : ColsOf (.prod (.arr B) B) P.val) (hP : TabHolds P Pv rs)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf K U.key → ColsOf (.arr B) U.val →
      TabHolds U Pu (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (snocB B P >>= kk) rs out := by
  obtain ⟨k1, k2, hk_eq, hk1_c, hk2_c⟩ := hPv
  obtain ⟨p1, mR, loR, hiR, fcs1, hk1_eq, hfc1⟩ := hk1_c
  have hX1 : ColsOf (.arr B) [Col.arr p1 mR loR hiR fcs1] := ⟨p1, mR, loR, hiR, fcs1, rfl, hfc1⟩
  have hPv_full : ColsOf (.prod (.arr B) B) ([Col.arr p1 mR loR hiR fcs1] ++ k2) :=
    ⟨[Col.arr p1 mR loR hiR fcs1], k2, rfl, hX1, hk2_c⟩
  have hP_eq : P.val = [Col.arr p1 mR loR hiR fcs1] ++ k2 := by rw [hk_eq, hk1_eq]
  simp only [Tab.snoc, Bind.bind, Except.bind] at hsnoc
  split at hsnoc; · cases hsnoc
  rename_i tau htau
  split at hsnoc; · cases hsnoc
  rename_i Z hZ
  have hRc : Tab.canon ⟨Pv.n, Pv.key, Z⟩ = .ok Pu := hsnoc
  have htau' := htau
  dsimp only [Vals.tau, Bind.bind, Except.bind, Pure.pure, Except.pure] at htau'
  split at htau'; · cases htau'
  rename_i pos hpos
  split at htau'; · cases htau'
  rename_i hi1 hhi1
  obtain rfl := (Except.ok.inj htau').symm
  rcases hval1 : Pv.val.1 with ⟨m1, lo1, hi1', f1⟩
  have hn63 : Pv.n.toNat < 2 ^ 63 := by
    have hZ' := hZ
    rw [hval1] at hZ'
    dsimp only [Vals.cat] at hZ'
    split at hZ'; · cases hZ'
    have := Nat.zero_le (Pv.n.toNat * (m1.toNat + Pv.n.toNat))
    omega
  have htau_wf : Vals.WF (A := .arr B) ⟨Pv.n, pos, hi1, Pv.val.2⟩ :=
    Vals.tau_wf htau hn63 hw.2.2
  let posA : Arr .i64 Pv.n := ⟨.pos, trivial, rfl⟩
  have hposA_wf : Vals.WF (A := .arr B) ⟨Pv.n, posA, hi1, Pv.val.2⟩ := by
    obtain ⟨hlo, hhi, hbounds, hfw⟩ := htau_wf
    refine ⟨trivial, hhi, fun i hi => ?_, hfw⟩
    have hget : posA.get i = pos.get i := by
      rw [Arr.get_i64, Arr.get_i64]
      exact congrArg UInt64.toInt64 (pos_raw_eq hpos i.isLt).symm
    simpa [ColB.get, hget] using hbounds i hi
  have hZ_pos : Vals.cat ⟨m1, lo1, hi1', f1⟩ ⟨Pv.n, posA, hi1, Pv.val.2⟩ = .ok Z := by
    have hZ' := hZ
    rw [hval1] at hZ'
    dsimp only [Vals.cat] at hZ' ⊢
    split at hZ'; · cases hZ'
    rename_i hbd
    rw [if_neg hbd]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hZ' ⊢
    split at hZ'; · cases hZ'
    rename_i N hN
    split at hZ'; · cases hZ'
    rename_i F hF
    split at hZ'; · cases hZ'
    rename_i w1 hw1
    split at hZ'; · cases hZ'
    rename_i w2 hw2
    split at hZ'; · cases hZ'
    rename_i w_cat hw_cat
    split at hZ'; · cases hZ'
    rename_i ex hex
    obtain ⟨T, G, u⟩ := ex
    dsimp only at hZ'
    split at hZ'; · cases hZ'
    rename_i g1 hg1
    split at hZ'; · cases hZ'
    rename_i a ha
    split at hZ'; · cases hZ'
    rename_i d0 hd0
    split at hZ'; · cases hZ'
    rename_i d hd
    have hc1 := colMap_sub_pos hpos hw2
    have hc2 := colMap_shift_pos hpos hd0
    have hposA_enc : ColB.enc (o := false) posA = (.pos : Enc) := rfl
    have hhi1_enc : ColB.enc (o := false) hi1 = hi1.enc := rfl
    simp only [hposA_enc, hhi1_enc, hN, hF, hw1, hc1, hw_cat, hex, hg1, ha, hc2, hd]
    exact hZ'
  obtain ⟨md, pk, hk1⟩ := colConst_ok Pv.n 1
  have hk1' := hk1; rw [Rel.colConst_eq] at hk1'
  obtain ⟨hkw, hkn⟩ := colConst_plain hk1
  have hsz_pos : (Enc.raw .i64 Pv.n (.pos : Enc)).size = Pv.n.toNat := by
    have : Enc.raw .i64 Pv.n (.pos : Enc) = (Array.range Pv.n.toNat).map UInt64.ofNat := rfl
    simp [this]
  obtain ⟨o1, ho1⟩ := colMap_ok (op := .add) (t := .i64) rfl hsz_pos (by rw [colConst_raw hk1]; simp)
    rfl hkn (fun _ _ _ => ⟨_, rfl⟩)
  obtain ⟨fo1, hfo1⟩ := colMap_kscan ho1
  have ho1_eq : o1 = hi1.enc := colMap_const_eq hk1 ho1 (colArr_ok hhi1) (fun w v h => by
    simp only [Op.eval, Except.ok.injEq] at h ⊢; rw [← h, UInt64.add_comm])
  subst ho1_eq
  obtain ⟨zc, hzc, hsc⟩ := canOK_total (⟨Pv.n, Pv.key, Z⟩ : Tab K (.arr B))
  have hpv_regs : ([P].flatMap TabB.regs).mapM (fun i => rs[i]?) = some (tabVals Pv) := by
    simpa [TabHolds] using hP
  obtain ⟨Us, hUs, hsh, hreg⟩ := tabsAt_range [P] rs.size []
  rw [List.append_nil] at hUs
  have hall := mapM_range_append rs (tabVals Pv)
  rw [← mapM_get_length hpv_regs, ← hreg] at hall
  have hge : AllGe rs.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hreg] at ha; exact (List.mem_range'_1.1 ha).1
  obtain ⟨U, rfl⟩ : ∃ U, Us = [U] := by
    have hl : Us.length = 1 := by simpa using congrArg List.length hsh
    rcases Us with _ | ⟨U, _ | ⟨U2, Us⟩⟩ <;> simp at hl
    exact ⟨U, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hsh
  obtain ⟨hsk, hsv⟩ := hsh
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hall hge
  have hUk : ColsOf K U.key := ColsOf.shape K hPk hsk
  have hUv : ColsOf (.prod (.arr B) B) U.val := ColsOf.shape (.prod (.arr B) B) hPv_full (by rw [← hP_eq]; exact hsv)
  obtain ⟨u1, u2, hu_eq, hu1, hu2⟩ := hUv
  obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := hu1
  have hA : tabsRegs [P] = Pure.pure ([P].flatMap TabB.regs) := tabsRegs_eq [P]
  have hb_grows : ∀ Ts' : List TabB, Grows I ((fun Ps : List TabB => match Ps with
      | [P] => do
        let x ← arrCol "snoc" (P.val.take 1)
        let tau := (P.n, ← posB, ← mapB .add P.n (← posB) (← wordsB P.n 1), ← repath B ".e" (P.val.drop 1))
        canonT ⟨P.n, P.key, [← cellCatB B P.n x tau]⟩
      | _ => throw "snoc: not one table") Ts') := by
    intro Ts'
    rcases Ts' with _ | ⟨T1, _ | ⟨T2, Ts'⟩⟩ <;> try exact Grows.throw _
    dsimp only
    refine Grows.bind (?_ : Grows I (arrCol "snoc" (T1.val.take 1))) fun a => ?_
    · unfold arrCol; split
      · exact Grows.pure _
      · exact Grows.throw _
    · exact (Grows.posB).bind fun _ => (Grows.posB).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ =>
        (grows_cellCatB _ _ _ _).bind fun _ => Grows.canonT _
  have hb_typed : Typed rs.size (fun _ => True) (match [U] with
      | [P] => do
        let x ← arrCol "snoc" (P.val.take 1)
        let tau := (P.n, ← posB, ← mapB .add P.n (← posB) (← wordsB P.n 1), ← repath B ".e" (P.val.drop 1))
        canonT ⟨P.n, P.key, [← cellCatB B P.n x tau]⟩
      | _ => throw "snoc: not one table") := by
    dsimp only
    rw [hu_eq]
    simp only [List.take_left' (by simp : [Col.arr p' m' lo' hi' f'].length = 1),
      List.drop_left' (by simp : [Col.arr p' m' lo' hi' f'].length = 1), arrCol, pure_bind]
    have hUn : rs.size ≤ U.n := hge _ (by rw [TabB.regs_eq]; simp)
    have hUval : AllGe rs.size (Cols.regs ([Col.arr p' m' lo' hi' f'] ++ u2)) := fun a ha =>
      hge a (by rw [TabB.regs_eq, hu_eq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ ha))
    have hUkey : AllGe rs.size (Cols.regs U.key) := fun a ha =>
      hge a (by rw [TabB.regs_eq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ ha))
    have gm' : rs.size ≤ m' := hUval _ (by simp [Cols.regs, Col.regs])
    have glo' : rs.size ≤ lo' := hUval _ (by simp [Cols.regs, Col.regs])
    have ghi' : rs.size ≤ hi' := hUval _ (by simp [Cols.regs, Col.regs])
    have gf' : AllGe rs.size (Cols.regs f') := fun a ha =>
      hUval a (by simp [Cols.regs, Col.regs, ha])
    have gu2 : AllGe rs.size (Cols.regs u2) := fun a ha =>
      hUval a (by rw [Cols.regs_append]; exact List.mem_append_right _ ha)
    refine Typed.posB.bind fun p_lo hp_lo => ?_
    refine Typed.posB.bind fun p_pos hp_pos => ?_
    refine Typed.wordsB.bind fun w1 hw1 => ?_
    refine (Typed.mapB hUn hp_pos hw1).bind fun hi_r hhi_r => ?_
    refine (Typed.repath _ _ _ gu2).bind fun fu2 hfu2 => ?_
    refine (typed_cellCatB B hUn ⟨gm', glo', ghi', gf'⟩ ⟨hUn, hp_lo, hhi_r, hfu2⟩).bind fun cc hcc => ?_
    refine (Typed.canonT _ (fun a ha => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, Cols.regs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | ha | ha
    · exact hUn
    · exact hUkey a ha
    · exact hcc a ha
  have hb_builds : ∃ fg1, Builds abiOf I fg fg1 ((match [U] with
      | [P] => do
        let x ← arrCol "snoc" (P.val.take 1)
        let tau := (P.n, ← posB, ← mapB .add P.n (← posB) (← wordsB P.n 1), ← repath B ".e" (P.val.drop 1))
        canonT ⟨P.n, P.key, [← cellCatB B P.n x tau]⟩
      | _ => throw "snoc: not one table") >>= answerRegs (fun W => ColsOf K W.key ∧ ColsOf (.arr B) W.val))
      (rs ++ (tabVals Pv).toArray) (tabVals Pu).toArray := by
    dsimp only
    rw [hu_eq]
    simp only [List.take_left' (by simp : [Col.arr p' m' lo' hi' f'].length = 1),
      List.drop_left' (by simp : [Col.arr p' m' lo' hi' f'].length = 1), arrCol, pure_bind, bind_assoc]
    have hall' : U.regs.mapM (fun i => (rs ++ (tabVals Pv).toArray)[i]?) = some (tabVals Pv) := hall
    obtain ⟨hnU, hxU⟩ := mapM_get_cons hall'
    simp only [Cols.regs_append] at hxU
    obtain ⟨hxU_k, hxU_v⟩ := mapM_split (ColsOf.regs_length hUk Pv.key) hxU
    have hxU_v' : (Cols.regs [Col.arr p' m' lo' hi' f'] ++ Cols.regs u2).mapM
        (fun i => (rs ++ (tabVals Pv).toArray)[i]?) =
        some (ValsB.regVals (o := false) (A := .arr B) (n := Pv.n) ⟨m1, (lo1, hi1', f1)⟩ ++
              ValsB.regVals Pv.val.2) := by
      rw [← Cols.regs_append, ← hu_eq]
      have hpv_pair : Pv.val = (⟨m1, (lo1, hi1', f1)⟩, Pv.val.2) := Prod.ext hval1 rfl
      have hreg_eq : ValsB.regVals Pv.val =
          ValsB.regVals (o := false) (A := .arr B) (n := Pv.n) ⟨m1, (lo1, hi1', f1)⟩ ++
            ValsB.regVals Pv.val.2 := by
        rw [hpv_pair]; rfl
      rw [← hreg_eq]
      exact hxU_v
    have hX1' : ColsOf (.arr B) [Col.arr p' m' lo' hi' f'] := ⟨p', m', lo', hi', f', rfl, hf'⟩
    obtain ⟨hx_arr, hx_u2⟩ := mapM_split (ColsOf.regs_length hX1' ⟨m1, (lo1, hi1', f1)⟩) hxU_v'
    have hxc : (m' :: lo' :: hi' :: Cols.regs f').mapM (fun i => (rs ++ (tabVals Pv).toArray)[i]?) =
        some (Val.size m1 :: Reg.put lo1.enc :: Reg.put hi1'.enc :: f1.regVals) := by
      simpa [Cols.regs, Col.regs, ValsB.regVals] using hx_arr
    obtain ⟨hm1, hr1⟩ := mapM_get_cons hxc
    obtain ⟨hlo1, hr2⟩ := mapM_get_cons hr1
    obtain ⟨hhi1_r, hfx1⟩ := mapM_get_cons hr2
    refine Builds.bind1E (Free.posB) (posB_builds) fun r_lo2 xs0 hr_lo2 => ?_
    have hE0 : Extends (rs ++ (tabVals Pv).toArray) (rs ++ (tabVals Pv).toArray ++ xs0) := fun h => get_app h
    up hE0 [hnU hm1 hlo1 hhi1_r]
    have hx_u2_0 := mapM_extends hE0 hx_u2
    have hfx1_0 := mapM_extends hE0 hfx1
    have hxU_k_0 := mapM_extends hE0 hxU_k
    refine Builds.bind1E (Free.posB) (posB_builds) fun r_pos xs1 hr_pos => ?_
    have hE1 : Extends (rs ++ (tabVals Pv).toArray ++ xs0) (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1) :=
      fun h => get_app h
    up hE1 [hnU hm1 hlo1 hhi1_r hr_lo2]
    have hx_u2_1 := mapM_extends hE1 hx_u2_0
    have hfx1_1 := mapM_extends hE1 hfx1_0
    have hxU_k_1 := mapM_extends hE1 hxU_k_0
    refine Builds.bind1E (Free.wordsB _ _) (wordsB_builds hnU hk1') fun r_w1 xs2 hr_w1 => ?_
    have hE2 : Extends (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1)
        (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1 ++ xs2) := fun h => get_app h
    up hE2 [hnU hm1 hlo1 hhi1_r hr_lo2 hr_pos]
    have hx_u2_2 := mapM_extends hE2 hx_u2_1
    have hfx1_2 := mapM_extends hE2 hfx1_1
    have hxU_k_2 := mapM_extends hE2 hxU_k_1
    refine Builds.bind1E (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hnU hr_pos (enc_get_put _) hr_w1 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfo1) fun r_hi2 xs3 hr_hi2 => ?_
    have hE3 : Extends (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1 ++ xs2)
        (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1 ++ xs2 ++ xs3) := fun h => get_app h
    up hE3 [hnU hm1 hlo1 hhi1_r hr_lo2]
    have hx_u2_3 := mapM_extends hE3 hx_u2_2
    have hfx1_3 := mapM_extends hE3 hfx1_2
    have hxU_k_3 := mapM_extends hE3 hxU_k_2
    obtain ⟨cs_e, hrp, hc_e, hr_e⟩ := repath_eq B (pre := ".e") hu2
    rw [hrp, pure_bind]
    have hx_e : (Cols.regs cs_e).mapM (fun i => (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1 ++ xs2 ++ xs3)[i]?) =
        some Pv.val.2.regVals := by
      rw [hr_e]; exact hx_u2_3
    have hw1' : Vals.WF (A := .arr B) ⟨m1, (lo1, hi1', f1)⟩ := by rw [← hval1]; exact hw.2.1
    refine cellCatB_builds (px := "") (py := "") hc h63 hZ_pos hw1' hposA_wf hf' hc_e hnU hm1 hlo1 hhi1_r hfx1_3
      hnU hr_lo2 hr_hi2 hx_e hfo ?_
    intro fg2 c' ys4 he4 hf4 ho4 hc' hr_c'
    have hE4 : Extends (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1 ++ xs2 ++ xs3)
        (rs ++ (tabVals Pv).toArray ++ xs0 ++ xs1 ++ xs2 ++ xs3 ++ ys4) := fun h => get_app h
    have hnU4 := hE4 hnU
    have hxU_k_4 := mapM_extends hE4 hxU_k_3
    refine canonT_builds (a := K) (b := .arr B) (R := ⟨Pv.n, Pv.key, Z⟩) (R' := Pu)
      (T := ⟨U.n, U.key, [c']⟩) h63 hUk hc' ?_ hRc hzc hsc ho4 ?_
    · simp only [TabB.regs, Cols.regs_append, Cols.regs, List.append_nil]
      refine omapM_cons.mpr ⟨_, _, hnU4, ?_, rfl⟩
      rw [List.mapM_append, hxU_k_4, hr_c']
      rfl
    · intro fg3 W ys5 he5 hf5 ho5 hs1 hs2 hrW
      refine ⟨fg3, Builds.answerRegs ⟨ColsOf.shape _ hUk hs1, ColsOf.shape _ hc' hs2⟩ (tabsRegs_eq _) fun _ =>
        reads_of (by simpa using hrW)⟩
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hb_builds
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := ([P].flatMap TabB.regs).length) (rs := rs)
    (by simpa [← hreg] using hb_typed)
  unfold snocB
  refine funT_builds (P := fun W => ColsOf K W.key ∧ ColsOf (.arr B) W.val) (fg1 := fg1)
    (Us := [U]) (A := [P].flatMap TabB.regs) (pv := (tabVals Pv).toArray) (o := (tabVals Pu).toArray) (ctys := ctys)
    hA (fun _ => reads_of (by simpa using hpv_regs)) hUs (hB1 #[]) hfo hb_grows
    (fun U' body xs R rtys h _ hR hy is => hcl U' body _ R rtys (by simpa [← hreg] using h) hR hy is) ?_
  intro U' ⟨hU'k, hU'v⟩ fg2 R' V ys he hf ho' hR' hV'
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U'
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : R'.toList.length = U'.regs.length := by
    have h1 := mapM_ok_size (hR' "")
    have h2 := ColsOf.regs_length hU'k Pu.key
    have h3 := ColsOf.regs_length hU'v Pu.val
    simp only [TabB.regs, Cols.regs_append, List.length_cons, List.length_append]
    simp only [tabVals] at h1
    simp at h1 ⊢
    omega
  obtain ⟨V', f1, f2, -, f4, f5⟩ := u4 R'.toList [] (by simpa using hl)
  rw [List.append_nil] at f1
  obtain rfl : V = V' := by
    have := pure_inj (hV'.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hR' "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e2, he2⟩ := he
  exact hkk fg2 V ys ⟨a1 ++ e2, by rw [he2, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e2, he2⟩ hf)) ho'
    (ColsOf.shape _ hU'k f4) (ColsOf.shape _ hU'v f5) (by unfold TabHolds tabVals; simpa using hread)

end Rel.Lang.Plan
