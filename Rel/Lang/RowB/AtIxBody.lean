module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- The lambda body of `atIxB` (`EmitC.lean:1974-1980`), exposed so `atIxB_builds` factors cleanly. -/
def atIxBody (B : Obj) (n : Nat) (X : Cols) : Bld TabB := do
  let (m, lo, hi, f) ← arrCol "at" (X.take 1)
  let k ← col1 (X.drop 1)
  guard (← call1 (kernel% USize.decLt) #[m, ← lit (.size (2 ^ 63))]) s!"at: a payload of m rows, past 2^63" #[m]
  let c ← mapB .and n (← mapB .lt n k (← mapB .sub n hi lo)) (← mapB .first n k k .i64 .i64 [] [(.le, 0)])
  let (M, sel) ← whereB n c
  let ix ← gatherB M sel n (← mapB .add n lo k)
  canonT ⟨M, ← gatherCols M sel n X, ← repath B "" (← gatherCols M ix m f)⟩

/-- A `colMap .and` of two `0`/`1` columns (or arbitrary `i64` columns? Wait: `and` of `0`/`1` masks)
    holds `0`/`1` words and no null: `whereCol_agree` applies. -/
theorem andMask_agree {n K : USize} {a b c sel : Enc}
    (ha : ∀ i < n.toNat, (Enc.raw .i64 n a)[i]?.getD 0 < 2)
    (hb : ∀ i < n.toNat, (Enc.raw .i64 n b)[i]?.getD 0 < 2)
    (hc : colMap .and n a b = .ok c) (hw : whereCol n c = .ok (K, sel)) : WhereAgree n K c sel := by
  have _ := hb
  obtain ⟨hs, hv⟩ := colMap_get hc
  refine whereCol_agree hs (colMap_closed (op := .and) (by lockstep) hc).2.2 (fun i hi => ?_) hw
  obtain ⟨v, hv, hi'⟩ := hv i hi
  simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv
  subst hv
  simp only [show (QAtomicType.i64 = QAtomicType.u1) = False by decide, ↓reduceIte] at hi'
  rw [hi', Option.getD_some]
  have h1 := ha i hi
  change ((Enc.raw .i64 n a)[i]?.getD 0 &&& (Enc.raw .i64 n b)[i]?.getD 0).toNat < 2
  change ((Enc.raw .i64 n a)[i]?.getD 0).toNat < 2 at h1
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_left h1

/-- **`atIxBody` builds `Tab.atIx`**: `arrCol`, `col1`, `m < 2^63` guard, 4× `mapB`, `whereB` (`andMask_agree`),
    `mapB .add` + `gatherB`, two `gatherCols`, `repath`, and `canonT`. -/
theorem atIxBody_builds {B : Obj} {nv : USize} {X : Vals (.prod (.arr B) .long) nv}
    {u : Tab (.prod (.arr B) .long) B} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun}
    {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hu : Tab.atIx X = .ok u)
    (hcs : ColsOf (.prod (.arr B) .long) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.prod (.arr B) .long) U.key → ColsOf B U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (atIxBody B n cs >>= kk) rs out := by
  obtain ⟨⟨m, lo, hi, f⟩, k⟩ := X
  dsimp only [Tab.atIx] at hu
  split at hu; · cases hu
  rename_i hm
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu; · cases hu
  rename_i w hw
  split at hu; · cases hu
  rename_i lt hlt
  split at hu; · cases hu
  rename_i le0 hle0
  split at hu; · cases hu
  rename_i c hc
  split at hu; · cases hu
  rename_i ex hwh
  obtain ⟨M, sel⟩ := ex
  dsimp only at hu
  split at hu; · cases hu
  rename_i add hadd
  split at hu; · cases hu
  rename_i ix hix
  split at hu; · cases hu
  rename_i gk hgk
  split at hu; · cases hu
  rename_i gv hgv
  have hRc : Tab.canon ⟨M, gk, gv⟩ = .ok u := hu
  obtain ⟨z, hz, hsc⟩ := canOK_total (⟨M, gk, gv⟩ : Tab (.prod (.arr B) .long) B)
  obtain ⟨fw, hfw⟩ := colMap_kscan hw
  obtain ⟨flt, hflt⟩ := colMap_kscan hlt
  obtain ⟨fle0, hfle0⟩ := colMap_kscan hle0
  obtain ⟨fc, hfc_k⟩ := colMap_kscan hc
  obtain ⟨fadd, hfadd⟩ := colMap_kscan hadd
  have hlt_lt : ∀ i < nv.toNat, (Enc.raw .i64 nv lt)[i]?.getD 0 < 2 := fun i hi' => by
    obtain ⟨-, hv⟩ := colMap_get hlt
    obtain ⟨v, hv, hi''⟩ := hv i hi'
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv
    subst hv
    simp only [hi'', Option.getD_some, show (QAtomicType.i64 = QAtomicType.u1) = False by decide, ↓reduceIte]
    cases decide (Rel.Kernel.Op.i ((Enc.raw .i64 nv k.enc)[i]?.getD 0) <
      Rel.Kernel.Op.i ((Enc.raw .i64 nv w)[i]?.getD 0)) <;> simp [Rel.Kernel.Op.w]
  have hle0_lt : ∀ i < nv.toNat, (Enc.raw .i64 nv le0)[i]?.getD 0 < 2 := fun i hi' => by
    obtain ⟨-, hv⟩ := colMap_post hle0
    have := hv i hi'
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at this
    rw [← this]
    cases decide (Rel.Kernel.Op.i 0 ≤ Rel.Kernel.Op.i ((Enc.raw .i64 nv k.enc)[i]?.getD 0)) <;> simp [Rel.Kernel.Op.w]
  obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f1, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
    hrt⟩ := andMask_agree hlt_lt hle0_lt hc hwh
  have hm63 : m < (2 ^ 63 : USize) := by
    change m.toNat < (2 ^ 63 : USize).toNat
    rw [h63]; omega
  obtain ⟨c1, c2, rfl, hc1, hc2⟩ := hcs
  obtain ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ := hc1
  obtain ⟨pk, kR, rfl⟩ := hc2
  have hX_arr : ColsOf (.arr B) [Col.arr p mR loR hiR fcs] := ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩
  have hcs_full : ColsOf (.prod (.arr B) .long) ([Col.arr p mR loR hiR fcs] ++ [Col.atom pk .i64 kR]) :=
    ⟨_, _, rfl, hX_arr, pk, kR, rfl⟩
  have hx' : (Cols.regs [Col.arr p mR loR hiR fcs] ++ Cols.regs [Col.atom pk .i64 kR]).mapM (fun i => rs[i]?) =
      some (ValsB.regVals (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩ ++ ValsB.regVals k) := by
    rw [← Cols.regs_append]
    exact hx
  obtain ⟨hx1, hx2⟩ := mapM_split (ColsOf.regs_length hX_arr (⟨m, (lo, hi, f)⟩ : Vals (.arr B) nv)) hx'
  have hxc : (mR :: loR :: hiR :: Cols.regs fcs).mapM (fun i => rs[i]?) =
      some (Val.size m :: Reg.put lo.enc :: Reg.put hi.enc :: f.regVals) := by
    simpa [Cols.regs, Col.regs, ValsB.regVals] using hx1
  obtain ⟨ha, hr1⟩ := mapM_get_cons hxc
  obtain ⟨hlo0, hr2⟩ := mapM_get_cons hr1
  obtain ⟨hhi0, hfx⟩ := mapM_get_cons hr2
  change ([kR] : List Nat).mapM (fun i => rs[i]?) = some [Reg.put k.enc] at hx2
  have hkR : rs[kR]? = some (Reg.put k.enc) := (mapM_get_cons hx2).1
  unfold atIxBody
  simp only [List.take_left' (by simp : [Col.arr p mR loR hiR fcs].length = 1),
    List.drop_left' (by simp : [Col.arr p mR loR hiR fcs].length = 1), arrCol, col1, pure_bind, bind_assoc]
  refine Builds.litF fun cR R1 hcR1 mR1 => ?_
  up mR1 [hn ha hlo0 hhi0 hkR]
  have hx_m1 := mapM_extends mR1 hx
  have hfx_m1 := mapM_extends mR1 hfx
  refine Builds.bind1F (Free.call1 _ _) (Builds.call1 (vs := #[.size m, .size (2 ^ 63)]) (v := .bit true)
    (by abiK) (by rop) (by rw [List.mapM_toArray]; simp [reg, ha, hcR1]; rfl)
    (by simp [arg]; exact out_decLt hm63) rfl
    (Builds.pure (out := #[.bit true]) fun who => by simp [reg]; rfl)) fun gc R2 hgc mR2 => ?_
  up mR2 [hn ha hlo0 hhi0 hkR]
  replace hx_m1 := mapM_extends mR2 hx_m1
  replace hfx_m1 := mapM_extends mR2 hfx_m1
  refine Builds.guardE hgc ?_
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn hhi0 (enc_get_put _) hlo0 (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfw) fun wr R3 hwr mR3 => ?_
  up mR3 [hn ha hlo0 hhi0 hkR]
  replace hx_m1 := mapM_extends mR3 hx_m1
  replace hfx_m1 := mapM_extends mR3 hfx_m1
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn hkR (enc_get_put _) hwr (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hflt) fun ltr R4 hltr mR4 => ?_
  up mR4 [hn ha hlo0 hhi0 hkR]
  replace hx_m1 := mapM_extends mR4 hx_m1
  replace hfx_m1 := mapM_extends mR4 hfx_m1
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn hkR (enc_get_put _) hkR (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfle0) fun le0r R5 hle0r mR5 => ?_
  up mR5 [hn ha hlo0 hhi0 hkR hltr]
  replace hx_m1 := mapM_extends mR5 hx_m1
  replace hfx_m1 := mapM_extends mR5 hfx_m1
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn hltr (enc_get_put _) hle0r (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfc_k) fun cr R6 hcr mR6 => ?_
  up mR6 [hn ha hlo0 hhi0 hkR]
  replace hx_m1 := mapM_extends mR6 hx_m1
  replace hfx_m1 := mapM_extends mR6 hfx_m1
  refine Builds.bind2F (Free.whereB _ _) (whereB_builds hn (by simp [hcr, enc_get_put]) hz2 hp2 hf2 hK2 hix2 hs2
    hzr hone2 hcut hg2 hrt) fun kr sr R7 hk7 hsr7 mR7 => ?_
  up mR7 [hn ha hlo0 hhi0 hkR]
  replace hx_m1 := mapM_extends mR7 hx_m1
  replace hfx_m1 := mapM_extends mR7 hfx_m1
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn hlo0 (enc_get_put _) hkR (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfadd) fun addr R8 haddr mR8 => ?_
  up mR8 [hn ha hlo0 hhi0 hk7 hsr7]
  replace hx_m1 := mapM_extends mR8 hx_m1
  replace hfx_m1 := mapM_extends mR8 hfx_m1
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hk7 hsr7 hn haddr hix) fun ixr R9 hixr mR9 => ?_
  up mR9 [hn ha hk7 hsr7]
  replace hx_m1 := mapM_extends mR9 hx_m1
  replace hfx_m1 := mapM_extends mR9 hfx_m1
  refine gatherCols_builds (.prod (.arr B) .long) hcs_full hx_m1 hk7 hsr7 hn hgk hfo ?_
  intro fg2 gkc ys2 he2 hf2 ho2 hsh2 hreg2
  have hE2 : Extends R9 (R9 ++ ys2) := fun h => get_app h
  up hE2 [hk7 hixr ha]
  replace hfx_m1 := mapM_extends hE2 hfx_m1
  refine gatherCols_builds B hfc hfx_m1 hk7 hixr ha hgv ho2 ?_
  intro fg3 gvc ys3 he3 hf3 ho3 hsh3 hreg3
  have hE3 : Extends (R9 ++ ys2) (R9 ++ ys2 ++ ys3) := fun h => get_app h
  up hE3 [hk7]
  have hreg2' := mapM_extends hE3 hreg2
  obtain ⟨cs_val, hrp, hc_val, hr_val⟩ := repath_eq B (pre := "") (ColsOf.shape B hfc hsh3)
  rw [hrp, pure_bind]
  have hk' : ColsOf (.prod (.arr B) .long) gkc := ColsOf.shape _ hcs_full hsh2
  refine canonT_builds (R := ⟨M, gk, gv⟩) (R' := u) (T := ⟨kr, gkc, cs_val⟩) h63 hk' hc_val ?_ hRc hz hsc ho3 ?_
  · simp only [TabB.regs, Cols.regs_append]
    have hv_val : (Cols.regs cs_val).mapM (fun i => (R9 ++ ys2 ++ ys3)[i]?) = some gv.regVals := by
      rw [hr_val]; exact hreg3
    have hcat : (Cols.regs gkc ++ Cols.regs cs_val).mapM (fun i => (R9 ++ ys2 ++ ys3)[i]?) =
        some (gk.regVals ++ gv.regVals) := by
      rw [List.mapM_append, hreg2', hv_val]
      rfl
    exact omapM_cons.mpr ⟨_, _, hk7, hcat, rfl⟩
  · intro fg4 U ys4 he4 hf4 ho4 hs1 hs2 hrU
    have hE_all : Extends rs (R9 ++ ys2 ++ ys3 ++ ys4) := fun h =>
      get_app (hE3 (hE2 (mR9 (mR8 (mR7 (mR6 (mR5 (mR4 (mR3 (mR2 (mR1 h)))))))))))
    obtain ⟨ys_all, heq⟩ := hE_all.exists_app
    rw [heq] at hrU ⊢
    exact hkk fg4 U ys_all (FExt.trans he2 (FExt.trans he3 he4)) (hf2.trans (hf3.trans hf4)) ho4
      (ColsOf.shape _ hk' hs1) (ColsOf.shape _ hc_val hs2) (by unfold TabHolds tabVals; simpa using hrU)

end Rel.Lang.Plan
