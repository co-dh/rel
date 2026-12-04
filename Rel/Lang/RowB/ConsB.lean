module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF
public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.CellCatB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`consB` builds `Tab.cons`**: `funT_builds` over `[P]`, splitting `P.val` by `objWidth B`,
    building `Vals.tau` (`posB`, `wordsB 1`, `mapB .add`, `repath`), `arrCol`, `cellCatB_builds`, and `canonT_builds`. -/
theorem consB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {K B : Obj}
    {Pv : Tab K (.prod B (.arr B))} {Pu : Tab K (.arr B)} {P : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hcons : Tab.cons Pv = .ok Pu) (hw : Pv.WF)
    (hPk : ColsOf K P.key) (hPv : ColsOf (.prod B (.arr B)) P.val) (hP : TabHolds P Pv rs)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf K U.key → ColsOf (.arr B) U.val →
      TabHolds U Pu (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (consB B P >>= kk) rs out := by
  unfold Tab.cons at hcons
  obtain ⟨tau, hTau, h⟩ := Except.bind_eq_ok'.1 hcons
  obtain ⟨cat, hCat, hCanon⟩ := Except.bind_eq_ok'.1 h
  have hnBound : Pv.n.toNat < 2 ^ 63 := by
    rcases tau with ⟨m, lo, hi, f⟩
    rcases Pv.val.2 with ⟨m', lo', hi', f'⟩
    simp only [Vals.cat] at hCat
    split at hCat
    · cases hCat
    · omega
  have hTauW := Vals.tau_wf hTau hnBound hw.2.1
  have hArrW : Vals.WF (A := .arr B) Pv.val.2 := hw.2.2
  -- The builder uses the implicit positions encoding for the lower bound of tau.
  unfold Vals.tau at hTau
  obtain ⟨lo, hLo, h⟩ := Except.bind_eq_ok'.1 hTau
  obtain ⟨hi, hHi, ht⟩ := Except.bind_eq_ok'.1 h
  cases ht
  let loPos : Arr .i64 Pv.n := Arr.mk .pos trivial rfl
  have hShift : shiftCol Pv.n 0 = .ok lo.enc := by
    unfold Arr.pos at hLo
    split at hLo
    · cases hLo
      assumption
    · cases hLo
  have hRaw : lo.enc.raw .i64 Pv.n = (Enc.pos : Enc).raw .i64 Pv.n := by
    have hsz := (colMap_chain hShift).2.2.1
    have hpos := Rel.Verify.raw_size_wf (s := .i64) (n := Pv.n) (e := .pos) (by decide) trivial
    apply Array.ext (hsz.trans hpos.symm)
    intro i h1 h2
    have hi' : i < Pv.n.toNat := hsz ▸ h1
    have h := shiftCol_raw hShift i hi'
    rw [UInt64.add_zero] at h
    simpa only [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.getD_some]
      using h.trans (raw_pos_word hi').symm
  have hPosW : Vals.WF (A := .arr B) ⟨Pv.n, loPos, hi, Pv.val.1⟩ := by
    refine ⟨trivial, trivial, fun i _ => ?_, hTauW.2.2.2⟩
    have h := hTauW.2.2.1 i trivial
    have hEq : loPos.get i = lo.get i := by
      rw [Arr.pos_get hLo]
      simp [loPos, Arr.get, Arr.getWith, Arr.enc, Enc.get, i.isLt]
      rfl
    change 0 ≤ (loPos.get i).toInt ∧ (loPos.get i).toInt ≤ (hi.get i).toInt ∧ _
    rw [hEq]
    exact h
  have hnLo : hasNul lo.enc = false := lo.plain
  have hnHi : hasNul hi.enc = false := hi.plain
  have hnPos : hasNul (.pos : Enc) = false := rfl
  have hGatherEq (T : USize) (G : Enc) :
      kgather T G Pv.n lo.enc = kgather T G Pv.n .pos := by
    have hv := (colMap_closed (by lockstep) hShift).1
    unfold kgather
    rw [(Rel.Verify.foRWords_valid "gather: e" Pv.n lo.enc).1 hv,
      (Rel.Verify.foRWords_valid "gather: e" Pv.n .pos).1 trivial, hRaw]
    simp only [hnLo, hnPos, Bool.false_eq_true, ↓reduceIte]
  have hSubEq : colMap .sub Pv.n hi.enc lo.enc = colMap .sub Pv.n hi.enc .pos := by
    have hCols : kscanCols .sub .i64 Pv.n [(Pv.n, hi.enc), (Pv.n, lo.enc)] [] [] =
        kscanCols .sub .i64 Pv.n [(Pv.n, hi.enc), (Pv.n, .pos)] [] [] := by
      simp [kscanCols, List.mapM_cons, rawAll, hRaw, kscanStream, nulFillOf, Kernel.Op.nulFold,
        noNul, hnLo, hnHi, hnPos, Bind.bind, Except.bind, Pure.pure, Except.pure]
    unfold colMap kscan
    rw [hCols]
    rfl
  have hCatPos : Vals.cat (B := B) ⟨Pv.n, loPos, hi, Pv.val.1⟩ Pv.val.2 = .ok cat := by
    simpa only [Vals.cat, ColB.enc, show loPos.enc = .pos from rfl, hSubEq, hGatherEq] using hCat
  obtain ⟨k, d, hk, hd⟩ := constOp_total (op := .add) (fun _ _ => ⟨_, rfl⟩)
    (by decide) (by decide) loPos 1
  obtain rfl : d = hi.enc := colMap_const_eq hk hd (colArr_ok hHi) (by
    intro x y h
    simpa only [Kernel.Op.eval, UInt64.add_comm] using h)
  obtain ⟨fHi, hScanHi⟩ := colMap_kscan hd
  rw [Rel.colConst_eq] at hk
  let body : List TabB → Bld TabB := fun Ps => do
    let [U] := Ps | throw "cons: not one table"
    let w := objWidth B
    let tau := (U.n, ← posB, ← mapB .add U.n (← posB) (← wordsB U.n 1), ← repath B ".e" (U.val.take w))
    canonT ⟨U.n, U.key, [← cellCatB B U.n tau (← arrCol "cons" (U.val.drop w))]⟩
  have growCat (n : Nat) (x y : Nat × Nat × Nat × Cols) : Grows I (cellCatB B n x y) := by
    rcases x with ⟨m1, l1, h1, f1⟩
    rcases y with ⟨m2, l2, h2, f2⟩
    unfold cellCatB
    dsimp only
    refine (Grows.catB _ _).bind fun no => ?_
    refine (Grows.cellsBoundB _ _ _).bind fun _ => ?_
    refine (Grows.concatB (Col.sizes f1 + 1) no.1 m1 m2 no.2 f1 f2 (Nat.lt_succ_self _)).bind fun F => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.expandB _ _).bind fun _ => ?_
    refine (Grows.gatherB _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.u64B _).bind fun _ => ?_
    refine (Grows.constB _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.gatherB _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.gatherB _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
    refine (Grows.gatherCols _ _ _ _).bind fun _ => ?_
    refine (Grows.prefixB _ _ _).bind fun _ => ?_
    refine (Grows.cellsLayB _ _ _).bind fun _ => ?_
    refine (Grows.repath _ _ _).bind fun _ => ?_
    exact Grows.pure _
  have growArr (cs : Cols) : Grows I (arrCol "cons" cs) := by
    rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩ <;> try exact Grows.throw _
    all_goals cases c <;> first | exact Grows.throw _ | exact Grows.pure _
  have hGrow (Ts : List TabB) : Grows I (body Ts) := by
    rcases Ts with _ | ⟨U, _ | ⟨V, Ts⟩⟩ <;> try exact Grows.throw _
    dsimp only [body]
    exact Grows.posB.bind fun _ => Grows.posB.bind fun _ => (Grows.wordsB _ _).bind fun _ =>
      (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ =>
      (growArr _).bind fun _ => (growCat _ _ _).bind fun _ => Grows.canonT _
  have typedCat {m n : Nat} {x y : Nat × Nat × Nat × Cols} (hn : m ≤ n)
      (hx : m ≤ x.1 ∧ m ≤ x.2.1 ∧ m ≤ x.2.2.1 ∧ AllGe m (Cols.regs x.2.2.2))
      (hy : m ≤ y.1 ∧ m ≤ y.2.1 ∧ m ≤ y.2.2.1 ∧ AllGe m (Cols.regs y.2.2.2)) :
      Typed m (fun _ => True) (cellCatB B n x y) := by
    rcases x with ⟨m1, l1, h1, f1⟩
    rcases y with ⟨m2, l2, h2, f2⟩
    rcases hx with ⟨hm1, hl1, hh1, hf1⟩
    rcases hy with ⟨hm2, hl2, hh2, hf2⟩
    unfold cellCatB
    dsimp only
    refine (Typed.catB hm1 hm2).bind fun no hno => ?_
    refine (Typed.cellsBoundB hn hno.1).bind fun _ _ => ?_
    have hConcat : Typed m (fun F => AllGe m (Cols.regs F)) (concatB no.1 m1 m2 no.2 f1 f2) :=
      (Typed.concatBOf (S := []) (Col.sizes f1 + 1) _ _ _ _ _ _
        (Nat.lt_succ_self _) (Or.inl hno.1) hm1 hm2 hf1 hf2).mono
          (fun _ h a ha => (h a ha).resolve_right (by simp))
    refine hConcat.bind fun F hF => ?_
    refine (Typed.mapB hn hh1 hl1).bind fun _ hw1 => ?_
    refine (Typed.mapB hn hh2 hl2).bind fun _ hw2 => ?_
    refine (Typed.mapB hn hw1 hw2).bind fun _ hw => ?_
    refine (Typed.expandB hn hw).bind fun tu ht => ?_
    refine Typed.gatherB.bind fun _ hga => ?_
    refine (Typed.mapB ht.1 hga ht.2.2).bind fun _ ha => ?_
    refine Typed.u64B.bind fun _ _ => ?_
    refine Typed.constB.bind fun _ hk => ?_
    refine (Typed.mapB hn hl2 hk).bind fun _ hd => ?_
    refine (Typed.mapB hn hd hw1).bind fun _ _ => ?_
    refine Typed.gatherB.bind fun _ hgb => ?_
    refine (Typed.mapB ht.1 hgb ht.2.2).bind fun _ hb => ?_
    refine Typed.gatherB.bind fun _ hgc => ?_
    refine (Typed.mapB ht.1 ht.2.2 hgc).bind fun _ hc => ?_
    refine (Typed.mapB ht.1 ha hb).bind fun _ hab => ?_
    refine (Typed.mapB ht.1 hc hab).bind fun _ hcab => ?_
    refine (Typed.mapB ht.1 hb hcab).bind fun ix _ => ?_
    refine (Typed.gatherCols (ix := ix) ht.1 no.1 F hno.1 hF).bind fun pay hPay => ?_
    refine (Typed.prefixB hn hw).bind fun pl hpl => ?_
    refine (Typed.cellsLayB hn hw hpl.1).bind fun _ _ => ?_
    exact (Typed.repath B ".e" pay hPay).bind fun _ _ => Typed.pure trivial
  have hInput : ([P].flatMap TabB.regs).mapM (fun i => rs[i]?) = some (tabVals Pv) := by
    simpa [TabHolds] using hP
  obtain ⟨Us, hUs, hShape, hRegs⟩ := tabsAt_range [P] rs.size []
  rw [List.append_nil] at hUs
  have hRead := mapM_range_append rs (tabVals Pv)
  rw [← mapM_get_length hInput, ← hRegs] at hRead
  have hGe : AllGe rs.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hRegs] at ha
    exact (List.mem_range'_1.1 ha).1
  obtain ⟨U, rfl⟩ : ∃ U, Us = [U] := by
    have hl : Us.length = 1 := by simpa using congrArg List.length hShape
    rcases Us with _ | ⟨U, _ | ⟨V, Us⟩⟩ <;> simp at hl
    exact ⟨U, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hShape
  obtain ⟨hUk, hUv⟩ := hShape
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hRead hGe
  have hUk' := ColsOf.shape _ hPk hUk
  have hUv' := ColsOf.shape _ hPv hUv
  have hTyped : Typed rs.size (fun _ => True) (body [U]) := by
    dsimp only [body]
    have hN := hGe.tabN
    have hTake := hGe.tabV.sub (ds := U.val.take (objWidth B)) (fun _ h => List.mem_of_mem_take h)
    have hDrop := hGe.tabV.sub (ds := U.val.drop (objWidth B)) (fun _ h => List.mem_of_mem_drop h)
    refine Typed.posB.bind fun _ hl => Typed.posB.bind fun _ hp => Typed.wordsB.bind fun _ hw => ?_
    refine (Typed.mapB hN hp hw).bind fun _ hh => ?_
    refine (Typed.repath B ".e" _ hTake).bind fun _ hf => ?_
    refine (Typed.arrCol "cons" _ hDrop).bind fun y hy => ?_
    refine (typedCat hN ⟨hN, hl, hh, hf⟩ hy).bind fun _ _ => ?_
    exact (Typed.canonTAny _).mono fun _ _ => trivial
  let Q : TabB → Prop := fun W => ColsOf K W.key ∧ ColsOf (.arr B) W.val
  let o := (tabVals Pu).toArray
  have hBuild : ∃ fg', Builds abiOf I fg fg' (body [U] >>= answerRegs Q) (rs ++ (tabVals Pv).toArray) o := by
    obtain ⟨X, Y, hV, hX, hY⟩ := hUv'
    have hTake : U.val.take (objWidth B) = X := by rw [hV, ← hX.length_eq]; simp
    have hDrop : U.val.drop (objWidth B) = Y := by rw [hV, ← hX.length_eq]; simp
    obtain ⟨p, m, rl, rh, fc, rfl, hFC⟩ := hY
    have hBodyRead : TabHolds U Pv (rs ++ (tabVals Pv).toArray) := hRead
    obtain ⟨hn, hKey, hVal⟩ := TabHolds.parts hUk' hBodyRead
    rw [hV, Cols.regs_append] at hVal
    have hVal' : (Cols.regs X ++ (Cols.regs [.arr p m rl rh fc])).mapM
        (fun i => (rs ++ (tabVals Pv).toArray)[i]?) = some (Pv.val.1.regVals ++ Pv.val.2.regVals) := hVal
    obtain ⟨hXr, hYr⟩ := mapM_split (ColsOf.regs_length hX Pv.val.1) hVal'
    rcases hYv : Pv.val.2 with ⟨m₂, lo₂, hi₂, f₂⟩
    rw [hYv] at hYr hCatPos hArrW
    simp only [Cols.regs, Col.regs, List.append_nil, ValsB.regVals] at hYr
    change (m :: rl :: rh :: Cols.regs fc).mapM (fun i => (rs ++ (tabVals Pv).toArray)[i]?) =
      some (.size m₂ :: Reg.put lo₂.enc :: Reg.put hi₂.enc :: f₂.regVals) at hYr
    obtain ⟨hm, hYr⟩ := mapM_get_cons hYr
    obtain ⟨hl, hYr⟩ := mapM_get_cons hYr
    obtain ⟨hh, hf⟩ := mapM_get_cons hYr
    obtain ⟨fc₀, hRepath, hFc₀, hRepathRegs⟩ := repath_eq B (pre := ".e") hX
    dsimp only [body]
    simp only [hTake, hDrop, hRepath, arrCol, bind_assoc, pure_bind]
    refine Builds.bind1F Free.posB posB_builds fun rp S hp E1 => ?_
    refine Builds.bind1F Free.posB posB_builds fun rp' S hp' E2 => ?_
    refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds (E2 (E1 hn)) hk) fun rk S hkr E3 => ?_
    have E : Extends (rs ++ (tabVals Pv).toArray) S := fun h => E3 (E2 (E1 h))
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds (E hn)
      (E3 hp') (enc_get_put _) hkr (enc_get_put _) (by rop) (qtype_get_put _) (qtype_get_put _)
      reg_nil reg_nil hScanHi) fun rhi R hhir E4 => ?_
    have E' : Extends (rs ++ (tabVals Pv).toArray) R := fun h => E4 (E h)
    have hXr' : (Cols.regs fc₀).mapM (fun i => R[i]?) = some Pv.val.1.regVals := by
      rw [hRepathRegs]
      exact mapM_extends E' hXr
    refine cellCatB_builds (px := "") (py := "") hc h63 hCatPos hPosW hArrW hFc₀ hFC (E' hn) (E' hn)
      (E4 (E3 (E2 hp))) hhir hXr' (E' hm) (E' hl) (E' hh) (mapM_extends E' hf) hfo ?_
    intro fg2 c ys hF2 hG2 hOrd2 hCol hReg
    have En : Extends (rs ++ (tabVals Pv).toArray) (R ++ ys) := fun h => get_app (E' h)
    have hTab : TabHolds ⟨U.n, U.key, [c]⟩ (⟨Pv.n, Pv.key, cat⟩ : Tab K (.arr B)) (R ++ ys) := by
      simp only [TabHolds, TabB.regs, Cols.regs_append, Cols.regs, List.append_nil,
        tabVals, List.mapM_cons, List.mapM_append, En hn, mapM_extends En hKey, hReg]
      rfl
    obtain ⟨z, hz, hscan⟩ := canOK_total (⟨Pv.n, Pv.key, cat⟩ : Tab K (.arr B))
    refine canonT_builds h63 hUk' hCol hTab hCanon hz hscan hOrd2 ?_
    intro fg3 W zs _ _ _ hWk hWv hW
    exact ⟨fg3, Builds.answerRegs (P := Q) ⟨ColsOf.shape _ hUk' hWk, ColsOf.shape _ hCol hWv⟩
      (tabsRegs_eq _) (fun _ => by simpa [o] using reads_of hW)⟩
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hBuild
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := ([P].flatMap TabB.regs).length) hTyped
  change ∃ fg', Builds abiOf I fg fg' (funT [P] body >>= kk) rs out
  refine funT_builds (P := Q) (Us := [U]) (ctys := ctys) (o := o) (pv := (tabVals Pv).toArray)
    (tabsRegs_eq [P]) (fun _ => reads_of hInput) hUs (hB1 #[]) hfo hGrow
    (fun W b xs R rtys h _ hR hy is => hcl W b _ R rtys h hR hy is) ?_
  intro W ⟨hWk, hWv⟩ fg2 rr V ys he hf ho hRR hV
  obtain ⟨A, Y, hA, _, _, hSpec⟩ := tab_spec W
  rw [tabsRegs_eq] at hA
  obtain rfl := (pure_inj hA).symm
  have hLen : rr.toList.length = ([W].flatMap TabB.regs).length := by
    have hSize := mapM_ok_size (hRR "")
    simp only [o, List.size_toArray] at hSize
    simp [hSize, TabB.regs_length hWk hWv Pu]
  obtain ⟨V', hV', hRegs', _, hSk, hSv⟩ := hSpec rr.toList [] hLen
  rw [List.append_nil] at hV'
  have heq := pure_inj (hV.symm.trans hV')
  obtain rfl : V = V' := by simpa only [Prod.mk.injEq, List.cons.injEq, and_true] using heq
  rw [tabsRegs_eq] at hRegs'
  have hRegEq := pure_inj hRegs'
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hRegEq
  have hRead' := holds_of_reg (hRR "")
  rw [← hRegEq] at hRead'
  exact hkk fg2 V ys (FExt.trans ⟨a1, ha1⟩ he) (hb1.trans (GExt.funs he hf)) ho
    (ColsOf.shape _ hWk hSk) (ColsOf.shape _ hWv hSv) (by simpa [o] using hRead')

end Rel.Lang.Plan
