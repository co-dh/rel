module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`nilB` builds `Tab.nil`**: `funV1_builds` over `X`, `wordsB 0` + `mapB .add` matching `Arr.zeros .i64`,
    `lit (.size 0)`, `noneB_builds`, and `canonT_builds`. -/
theorem nilB_builds (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj} {nv : USize}
    {X : Vals A nv} {u : Tab A (.arr B)} {cs : Cols} {n : Nat}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hnil : Tab.nil (B := B) X = .ok u) (hcs : ColsOf A cs) (hB : ∃ c, ColsOf B c)
    (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A U.key → ColsOf (.arr B) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (nilB B n cs >>= kk) rs out := by
  simp only [Tab.nil, Bind.bind, Except.bind] at hnil
  split at hnil; · cases hnil
  rename_i z hz
  split at hnil; · cases hnil
  rename_i nb hnb
  have hRc : Tab.canon (⟨nv, X, ⟨0, z, z, nb⟩⟩ : Tab A (.arr B)) = .ok u := hnil
  obtain ⟨zc, hzc, hsc⟩ := canOK_total (⟨nv, X, ⟨0, z, z, nb⟩⟩ : Tab A (.arr B))
  obtain ⟨c0, hc0⟩ := hB
  obtain ⟨md, pk, hk0⟩ := colConst_ok nv 0
  have hk0' := hk0
  rw [Rel.colConst_eq] at hk0'
  obtain ⟨hkw, hkn⟩ := colConst_plain hk0
  obtain ⟨o0, ho0⟩ := colMap_ok (op := .add) (t := .i64) rfl
    (by rw [colConst_raw hk0]; simp) (by rw [colConst_raw hk0]; simp) hkn hkn (fun _ _ _ => ⟨_, rfl⟩)
  obtain ⟨f0, hf0⟩ := colMap_kscan ho0
  have hoz : o0 = z.enc := by
    have hz_cm : colMap .first nv .pos .pos .i64 .i64 [] [(.and, 0)] = .ok z.enc := colArr_ok hz
    obtain ⟨e1, -, -, hsz1, hr1⟩ := colMap_enc ho0 (by lockstep) (by decide) (.inr (by simp [hkn]))
    obtain ⟨e2, -, -, hsz2, hr2⟩ := colMap_enc hz_cm (by simp [kscanStream]) (by decide) (.inl rfl)
    rw [e1, e2]
    refine congrArg (wordsFoR ·) (Array.ext (by rw [hsz1, hsz2]) fun i h1 h2 => ?_)
    obtain ⟨x1, y1, v1, w1, hx1, hy1, hv1, hw1, hoi1⟩ := hr1 i (by omega)
    obtain ⟨x2, y2, v2, w2, hx2, hy2, hv2, hw2, hoi2⟩ := hr2 i (by omega)
    simp only [chain, List.foldlM_nil, List.foldlM_cons, pure, Except.pure, Except.ok.injEq] at hx1 hy1 hw1 hx2 hy2
    subst hx1 hy1 hw1 hx2 hy2
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv1 hv2
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, Rel.Kernel.Op.eval,
      pure, Except.pure, Except.ok.injEq] at hw2
    subst hv1 hv2 hw2
    have hne : (QAtomicType.i64 = QAtomicType.u1) = False := by decide
    have hiN : i < nv.toNat := by omega
    rw [Array.getElem?_eq_getElem h1] at hoi1
    rw [Array.getElem?_eq_getElem h2] at hoi2
    simp only [hne, if_false] at hoi1 hoi2
    rw [Option.some.inj hoi1, Option.some.inj hoi2, colConst_raw hk0, Array.getElem?_replicate, if_pos hiN,
      Option.getD_some]
    simp
  subst hoz
  unfold nilB
  refine funV1_builds (P := fun U => ColsOf A U.key ∧ ColsOf (.arr B) U.val)
    (o := (tabVals u).toArray) hx hn hfo ?_ ?_ ?_ ?_ ?_ ?_
  · intro n X Ts
    exact (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.lit _).bind fun _ => (Grows.noneB _ _ _).bind fun _ => Grows.canonT _
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk u.key
    have h2 := ColsOf.regs_length hv u.val
    simp [TabB.regs, Cols.regs_append, tabVals] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' hs hr
    have hge : AllGe rs.size (Cols.regs cs') := fun a h => by
      rw [hr, List.mem_range'_1] at h; omega
    refine Typed.wordsB.bind fun c hc => ?_
    refine (Typed.mapB (Nat.le_refl _) hc hc).bind fun zr hzr => ?_
    refine (Typed.lit _).bind fun z0 hz0 => ?_
    refine (Typed.noneB hz0 B ".e").bind fun nbc hnbc => ?_
    refine (Typed.canonT _ (fun a h => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, Cols.regs, Col.regs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, or_assoc] at h
    rcases h with rfl | h | rfl | rfl | rfl | h
    · exact Nat.le_refl _
    · exact hge a h
    · exact hz0
    · exact hzr
    · exact hzr
    · exact hnbc a h
  · intro cs' hs hr
    simp only [bind_assoc]
    have hX' : ColsOf A cs' := ColsOf.shape _ hcs hs
    have hlx := ColsOf.regs_length hcs X
    let pv : Array Val := (Val.size nv :: ValsB.regVals X).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs cs').mapM (fun i => (rs ++ pv)[i]?) = some X.regVals := by
      have := mapM_range_append (rs.push (.size nv)) X.regVals
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++ X.regVals.toArray = rs ++ pv by simp [pv]] at this
    refine Builds.bind1E (Free.wordsB _ _) (wordsB_builds hn' hk0') fun cr xs0 hcr => ?_
    have hE0 : Extends (rs ++ pv) (rs ++ pv ++ xs0) := fun h => get_app h
    have hn0 := hE0 hn'
    have hx0 := mapM_extends hE0 hxr
    refine Builds.bind1E (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn0 hcr (enc_get_put _) hcr (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hf0) fun zr xs1 hzr => ?_
    have hE1 : Extends (rs ++ pv ++ xs0) (rs ++ pv ++ xs0 ++ xs1) := fun h => get_app h
    have hx1 := mapM_extends hE1 hx0
    refine Builds.litF fun z0 R2 hz0 mR2 => ?_
    up mR2 [hzr]
    have hx2 := mapM_extends mR2 hx1
    refine noneB_builds B hc0 hz0 hnb ?_
    intro U ys3 hU hUr
    have hE3 : Extends R2 (R2 ++ ys3) := fun h => get_app h
    have hx3 := mapM_extends hE3 hx2
    have hz0' := hE3 hz0
    have hzr' := hE3 hzr
    have hvT : ColsOf (.arr B) [Col.arr "" z0 zr zr U] := ⟨"", z0, zr, zr, U, rfl, hU⟩
    refine canonT_builds (a := A) (b := .arr B) (R := ⟨nv, X, ⟨0, z, z, nb⟩⟩) (R' := u)
      (T := ⟨rs.size, cs', [Col.arr "" z0 zr zr U]⟩) h63 hX' hvT ?_ hRc hzc hsc hfo ?_
    · simp only [TabB.regs, Cols.regs_append]
      have hvv : (Cols.regs [Col.arr "" z0 zr zr U]).mapM (fun i => (R2 ++ ys3)[i]?) =
          some (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨0, (z, z, nb)⟩) := by
        simp only [Cols.regs, Col.regs, ValsB.regVals, List.nil_append, List.append_nil]
        exact omapM_cons.mpr ⟨_, _, hz0', omapM_cons.mpr ⟨_, _, hzr', omapM_cons.mpr ⟨_, _, hzr', hUr, rfl⟩, rfl⟩, rfl⟩
      refine omapM_cons.mpr ⟨_, _, hE3 (mR2 (hE1 hn0)), ?_, rfl⟩
      rw [List.mapM_append, hx3, hvv]
      rfl
    · intro fg2 V ys4 he hf ho hs1 hs2 hrV
      refine ⟨fg2, Builds.answerRegs ⟨ColsOf.shape _ hX' hs1, ColsOf.shape _ hvT hs2⟩ (tabsRegs_eq _) fun _ =>
        reads_of (by simpa using hrV)⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by unfold TabHolds tabVals; simpa using hr)

end Rel.Lang.Plan
