module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.Lang.RowB.UncatBoundB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

-- Upstream theorems from piece 16-uncatBoundB
/-- The lambda body of `uncatB` (`EmitC.lean:1568-1573`), exposed so `uncatB_builds` factors cleanly. -/
def uncatBody (B : Obj) (n : Nat) (X : Cols) : Bld TabB := do
  let (m, lo, hi, f) ← arrCol "uncat" X
  uncatBoundB n m
  let (T, G, u) ← expandB n (← mapB .add n (← mapB .sub n hi lo) (← wordsB n 1))
  let sG ← gatherB T G n lo
  let mid ← mapB .add T sG u
  canonT ⟨T, ← gatherCols T G n X, [.arr ".1" m sG mid (← repath B ".1.e" f), .arr ".2" m mid (← gatherB T G n hi) (← repath B ".2.e" f)]⟩

private theorem free_uncatBoundB (n m : Nat) : Free (uncatBoundB n m) := by
  unfold uncatBoundB Plan.andB Plan.ite1 Plan.guard
  free''

private theorem uncatB_hlt {nv m : USize} (hb : ¬ 2 ^ 63 ≤ nv.toNat * (m.toNat + 1) + nv.toNat + m.toNat + 1)
    (lo hi : Arr .i64 nv)
    (hw : ∀ i : Fin nv.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧
      (hi.get i).toInt ≤ (m.toNat : Int))
    (wv P : Enc) (hwd : colMap .sub nv hi.enc lo.enc .i64 .i64 [] [(.add, 1)] = .ok wv)
    (hP : colPrefix .add nv wv = .ok P)
    (hpos : 0 < nv.toNat) : ((P.raw .i64 nv)[nv.toNat - 1]?.getD 0).toNat < 2 ^ 63 := by
  obtain ⟨-, -, -, -, hr⟩ := colMap_enc hwd (by simp [kscanStream]) (by decide) (.inl rfl)
  have hm : m.toNat < 2 ^ 63 := by have := Nat.zero_le (nv.toNat * (m.toNat + 1)); omega
  let wN : Nat → Nat := fun G => ((hi.enc.raw .i64 nv)[G]?.getD 0).toNat - ((lo.enc.raw .i64 nv)[G]?.getD 0).toNat + 1
  have hG : ∀ G, G < nv.toNat → wN G ≤ m.toNat + 1 ∧ (wv.raw .i64 nv)[G]?.getD 0 = (wN G).toUInt64 := fun G hG => by
    obtain ⟨h1, h2, h3⟩ := hw ⟨G, hG⟩
    simp only [Arr.get_i64] at h1 h2 h3
    obtain ⟨x, y, v, w0, hx, hy, hv, hw0, hoi⟩ := hr G hG
    simp only [chain, List.foldlM_nil, List.foldlM_cons, pure, Except.pure, Except.ok.injEq] at hx hy
    subst hx hy
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, Rel.Kernel.Op.eval,
      pure, Except.pure, Except.ok.injEq] at hw0
    subst hw0
    have hne : (QAtomicType.i64 = QAtomicType.u1) = False := by decide
    simp only [hne, if_false] at hoi
    obtain ⟨hle, hev⟩ := sub_width h1 h2 h3 hv.symm
    refine ⟨by dsimp [wN]; omega, ?_⟩
    rw [hoi, Option.getD_some, hev]
    apply UInt64.toNat_inj.1
    dsimp only [wN]
    rw [UInt64.toNat_add, UInt64.toNat_one, toNat_toUInt64 (by omega), toNat_toUInt64 (by omega)]
    rw [Nat.mod_eq_of_lt (by have := USize.toNat_lt_size (2 ^ 63); omega)]
    omega
  have hs := colPrefix_add_sum hP wN (fun G hG' => (hG G hG').2) (nv.toNat - 1) (by omega)
  have hsum : ∀ k, k ≤ nv.toNat → ((List.range k).map wN).sum ≤ k * (m.toNat + 1) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, sum_append_nat]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have := ih (by omega); have := (hG k (by omega)).1; rw [Nat.succ_mul]; omega
  have hk := hsum (nv.toNat - 1 + 1) (by omega)
  have e : nv.toNat - 1 + 1 = nv.toNat := by omega
  rw [e] at hk hs
  rw [hs, toNat_toUInt64 (by omega)]
  omega

/-- **`uncatBody` builds `Tab.uncat`**: `arrCol`, `uncatBoundB_builds`, `uncatWidths_kernels` + `mapB` +
    `wordsB` + `mapB`, `expandB_spec`, `gatherB` (`sG`), `mapB .add` (`mid`), `gatherCols` (key),
    `repath`, `gatherB` (`hi`), `repath`, `canonT_builds`. -/
theorem uncatBody_builds {B : Obj} {nv : USize} {X : Vals (.arr B) nv}
    {u : Tab (.arr B) (.prod (.arr B) (.arr B))} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun}
    {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hu : Tab.uncat X = .ok u)
    (hwf : Vals.WF X) (hcs : ColsOf (.arr B) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) U.key → ColsOf (.prod (.arr B) (.arr B)) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (uncatBody B n cs >>= kk) rs out := by
  obtain ⟨m, lo, hi, f⟩ := X
  dsimp only [Tab.uncat] at hu
  split at hu; · cases hu
  rename_i hb
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu; · cases hu
  rename_i wd hwd
  split at hu; · cases hu
  rename_i ex hex
  obtain ⟨T, G, u0⟩ := ex
  dsimp only at hu
  split at hu; · cases hu
  rename_i sG hsG
  split at hu; · cases hu
  rename_i mid hmid
  split at hu; · cases hu
  rename_i gx hgx
  split at hu; · cases hu
  rename_i hiG hhiG
  have hRc : Tab.canon ⟨T, gx, (⟨m, sG, mid, f⟩, ⟨m, mid, hiG, f⟩)⟩ = .ok u := hu
  obtain ⟨z, hz, hsc⟩ := canOK_total (⟨T, gx, (⟨m, sG, mid, f⟩, ⟨m, mid, hiG, f⟩)⟩ :
    Tab (.arr B) (.prod (.arr B) (.arr B)))
  obtain ⟨s1, f1, k1, f2, hs1, hk1, hs2⟩ := uncatWidths_kernels lo hi hwd
  have hws : hasNul wd = false :=
    (colMap_closed (op := .sub) (by simp [kscanStream]) hwd (Or.inr (nulFree₂ hi.plain lo.plain))).2.2
  have hlt' := fun P (hP : colPrefix .add nv wd = .ok P) hpos =>
    uncatB_hlt hb lo hi (fun i => hwf.2.2.1 i trivial) wd P hwd hP hpos
  obtain ⟨fmid, hfmid⟩ := colMap_kscan (colArr_ok hmid)
  obtain ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ := id hcs
  have hX' : ColsOf (.arr B) [Col.arr p mR loR hiR fcs] := ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩
  have hxc : (mR :: loR :: hiR :: Cols.regs fcs).mapM (fun i => rs[i]?) =
      some (Val.size m :: Reg.put lo.enc :: Reg.put hi.enc :: f.regVals) := by
    simpa [Cols.regs, Col.regs, ValsB.regVals] using hx
  obtain ⟨ha, hr1⟩ := mapM_get_cons hxc
  obtain ⟨hlo0, hr2⟩ := mapM_get_cons hr1
  obtain ⟨hhi0, hfx⟩ := mapM_get_cons hr2
  unfold uncatBody
  simp only [arrCol, pure_bind, bind_assoc]
  have key2 : ∀ Y : Unit → Bld (Array Nat), (uncatBoundB n mR >>= Y) =
      ((uncatBoundB n mR >>= fun _ => Pure.pure (#[] : Array Nat)) >>= fun _ => Y ()) := fun Y => by simp
  rw [key2]
  refine Builds.bindF (Free.bind (free_uncatBoundB _ _) fun _ => Free.pure _)
    (uncatBoundB_builds (out := (#[] : Array Val)) h63 hn ha hb fun R _ => Builds.pure fun who => by simp; rfl)
    fun r xs0 hr0 => ?_
  have hE0 : Extends rs (rs ++ xs0) := fun h => get_app h
  up hE0 [hn ha hlo0 hhi0]
  have hx0 := mapM_extends hE0 hx
  have hfx0 := mapM_extends hE0 hfx
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn hhi0 (enc_get_put _) hlo0 (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hs1) fun s1r R1 hs1r hE1 => ?_
  up hE1 [hn ha hlo0 hhi0]
  replace hx0 := mapM_extends hE1 hx0
  replace hfx0 := mapM_extends hE1 hfx0
  refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds hn hk1) fun k1r R2 hk1r hE2 => ?_
  up hE2 [hn ha hlo0 hhi0 hs1r]
  replace hx0 := mapM_extends hE2 hx0
  replace hfx0 := mapM_extends hE2 hfx0
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn hs1r (enc_get_put _) hk1r (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hs2) fun wr R3 hwr hE3 => ?_
  up hE3 [hn ha hlo0 hhi0]
  replace hx0 := mapM_extends hE3 hx0
  replace hfx0 := mapM_extends hE3 hfx0
  refine expandB_spec hn hwr hws hlt' hex hfo ?_
  intro fg2 ys2 Tr Gr ur he2 hf2 ho2 hread
  obtain ⟨hTr, hread⟩ := mapM_get_cons hread
  obtain ⟨hGr, hread⟩ := mapM_get_cons hread
  obtain ⟨hur, -⟩ := mapM_get_cons hread
  have hE4 : Extends R3 (R3 ++ ys2) := fun h => get_app h
  up hE4 [hn ha hlo0 hhi0]
  replace hx0 := mapM_extends hE4 hx0
  replace hfx0 := mapM_extends hE4 hfx0
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hTr hGr hn hlo0 (ColB.gather_kgather hsG))
    fun sGr R4 hsGr hE5 => ?_
  up hE5 [hn ha hlo0 hhi0 hTr hGr hur]
  replace hx0 := mapM_extends hE5 hx0
  replace hfx0 := mapM_extends hE5 hfx0
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hTr hsGr (enc_get_put _) hur (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfmid) fun midr R5 hmidr hE6 => ?_
  up hE6 [hn ha hlo0 hhi0 hTr hGr hsGr]
  replace hx0 := mapM_extends hE6 hx0
  replace hfx0 := mapM_extends hE6 hfx0
  refine gatherCols_builds (.arr B) hX' hx0 hTr hGr hn hgx ho2 ?_
  intro fg3 kc ys3 he3 hf3 ho3 hsh3 hreg3
  have hE7 : Extends R5 (R5 ++ ys3) := fun h => get_app h
  up hE7 [hn ha hlo0 hhi0 hTr hGr hsGr hmidr]
  replace hfx0 := mapM_extends hE7 hfx0
  obtain ⟨cs1, hrp1, hc1, hr1⟩ := repath_eq B (pre := ".1.e") hfc
  rw [hrp1, pure_bind]
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hTr hGr hn hhi0 (ColB.gather_kgather hhiG))
    fun hiGr R6 hhiGr hE8 => ?_
  up hE8 [ha hTr hsGr hmidr]
  have hfx1 := mapM_extends hE8 hfx0
  have hreg3' := mapM_extends hE8 hreg3
  obtain ⟨cs2, hrp2, hc2, hr2⟩ := repath_eq B (pre := ".2.e") hfc
  rw [hrp2, pure_bind]
  dsimp only
  have hk' : ColsOf (.arr B) kc := ColsOf.shape _ hX' hsh3
  have hvT : ColsOf (.prod (.arr B) (.arr B)) [Col.arr ".1" mR sGr midr cs1, Col.arr ".2" mR midr hiGr cs2] :=
    ⟨[Col.arr ".1" mR sGr midr cs1], [Col.arr ".2" mR midr hiGr cs2], rfl,
      ⟨".1", mR, sGr, midr, cs1, rfl, hc1⟩, ".2", mR, midr, hiGr, cs2, rfl, hc2⟩
  refine canonT_builds (a := .arr B) (b := .prod (.arr B) (.arr B))
    (R := ⟨T, gx, (⟨m, sG, mid, f⟩, ⟨m, mid, hiG, f⟩)⟩) (R' := u)
    (T := ⟨Tr, kc, [Col.arr ".1" mR sGr midr cs1, Col.arr ".2" mR midr hiGr cs2]⟩)
    h63 hk' hvT ?_ hRc hz hsc ho3 ?_
  · simp only [TabB.regs, Cols.regs_append]
    have hv1 : (Cols.regs [Col.arr ".1" mR sGr midr cs1, Col.arr ".2" mR midr hiGr cs2]).mapM (fun i => R6[i]?) =
        some (ValsB.regVals (o := false) (A := .arr B) (n := T) ⟨m, (sG, mid, f)⟩ ++
              ValsB.regVals (o := false) (A := .arr B) (n := T) ⟨m, (mid, hiG, f)⟩) := by
      have hr1' : (Cols.regs cs1).mapM (fun i => R6[i]?) = some f.regVals := by rw [hr1]; exact hfx1
      have hr2' : (Cols.regs cs2).mapM (fun i => R6[i]?) = some f.regVals := by rw [hr2]; exact hfx1
      have h1 : (Cols.regs [Col.arr ".1" mR sGr midr cs1]).mapM (fun i => R6[i]?) =
          some (ValsB.regVals (o := false) (A := .arr B) (n := T) ⟨m, (sG, mid, f)⟩) := by
        simp only [Cols.regs, Col.regs, ValsB.regVals, List.nil_append, List.append_nil]
        exact omapM_cons.mpr ⟨_, _, ha, omapM_cons.mpr ⟨_, _, hsGr, omapM_cons.mpr ⟨_, _, hmidr, hr1', rfl⟩, rfl⟩, rfl⟩
      have h2 : (Cols.regs [Col.arr ".2" mR midr hiGr cs2]).mapM (fun i => R6[i]?) =
          some (ValsB.regVals (o := false) (A := .arr B) (n := T) ⟨m, (mid, hiG, f)⟩) := by
        simp only [Cols.regs, Col.regs, ValsB.regVals, List.nil_append, List.append_nil]
        exact omapM_cons.mpr ⟨_, _, ha, omapM_cons.mpr ⟨_, _, hmidr, omapM_cons.mpr ⟨_, _, hhiGr, hr2', rfl⟩, rfl⟩, rfl⟩
      rw [show [Col.arr ".1" mR sGr midr cs1, Col.arr ".2" mR midr hiGr cs2] =
          [Col.arr ".1" mR sGr midr cs1] ++ [Col.arr ".2" mR midr hiGr cs2] from rfl,
        Cols.regs_append, List.mapM_append, h1, h2]
      rfl
    refine omapM_cons.mpr ⟨_, _, hTr, ?_, rfl⟩
    rw [List.mapM_append, hreg3', hv1]
    rfl
  · intro fg4 U ys4 he4 hf4 ho4 hs1' hs2' hrU
    have hE_all : Extends rs (R6 ++ ys4) := fun h =>
      get_app (hE8 (hE7 (hE6 (hE5 (hE4 (hE3 (hE2 (hE1 (hE0 h)))))))))
    obtain ⟨ys_all, heq⟩ := hE_all.exists_app
    rw [heq] at hrU ⊢
    exact hkk fg4 U ys_all (FExt.trans he2 (FExt.trans he3 he4)) (hf2.trans (hf3.trans hf4)) ho4
      (ColsOf.shape _ hk' hs1') (ColsOf.shape _ hvT hs2') (by unfold TabHolds tabVals; simpa using hrU)

end Rel.Lang.Plan
