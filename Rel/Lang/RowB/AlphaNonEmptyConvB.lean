module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF
public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.ToNonEmptyB
public import Rel.Lang.RowB.ThenB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

-- Upstream theorems from pieces 12-toNonEmptyB and 26-thenB
/-- Model twin of `alphaNonEmptyConvB` (`EmitC.lean:2087-2095`), omitting the identity `nonEmptyToList` step
    because `Vals (.nonEmpty a) n` and `Vals (.arr a) n` have identical representation. -/
def tabAlphaNonEmptyConv {a : Obj} {n : USize} (X : Vals (.nonEmpty a) n) :
    Except String (Tab (.nonEmpty a) (.sum a (.prod a (.nonEmpty a)))) := do
  let U0 ← Tab.uncons (B := a) X
  let U : Tab (.nonEmpty a) (.prod a (.arr a)) := ⟨U0.n, U0.key, U0.val⟩
  let ⟨_, V⟩ ← Vals.nub U.val
  let hd ← Tab.outl V
  let tr ← Tab.outr V
  let ⟨_, Vtr⟩ ← Vals.nub tr.val
  let tl ← tr.comp (← Tab.toNonEmpty Vtr)
  let kd ← tl.dom
  let d1 ← hd.diff (← kd.comp hd)
  let ⟨_, V1⟩ ← Vals.nub d1.val
  let one ← d1.comp (← Tab.inl V1)
  let p ← hd.pair tl
  let ⟨_, V2⟩ ← Vals.nub p.val
  let more ← p.comp (← Tab.inr V2)
  U.comp (← one.union more)

/-- **`alphaNonEmptyConvB` builds `tabAlphaNonEmptyConv`**: `unconsB_builds`, `nubB_builds`,
    `piB_left_builds`, `thenB_builds` (`piB_right_builds` + `toNonEmptyB_builds`),
    `coreflB_dom_builds` + `compWithB_builds` + `diffB_builds` + `thenB_builds` (`injB_inl_dense_builds`),
    `pairB_builds` + `thenB_builds` (`injB_inr_dense_builds`), `unionB_builds`, `compWithB_builds`. -/
theorem alphaNonEmptyConvB_builds (hT : TagOff) (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {a : Obj} {nv : USize} {X : Vals (.nonEmpty a) nv}
    {res : Tab (.nonEmpty a) (.sum a (.prod a (.nonEmpty a)))}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hres : tabAlphaNonEmptyConv X = .ok res) (hwf : Vals.WF X)
    (hcs : ColsOf (.nonEmpty a) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.nonEmpty a) U.key →
      ColsOf (.sum a (.prod a (.nonEmpty a))) U.val → TabHolds U res (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (alphaNonEmptyConvB a n cs >>= kk) rs out := by
  have hb : Obj.band a (.prod a (.nonEmpty a)) = none := by cases a <;> rfl
  unfold tabAlphaNonEmptyConv at hres
  obtain ⟨U0, hU0, hres⟩ := Except.bind_eq_ok'.1 hres
  let U : Tab (.nonEmpty a) (.prod a (.arr a)) := ⟨U0.n, U0.key, U0.val⟩
  obtain ⟨⟨m, V⟩, hmV, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨hd, hhd, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨tr, htr, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨⟨mtr, Vtr⟩, hmVtr, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨Tne, hTne, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨tl, htl, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨kd, hkd, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨kd_hd, hkd_hd, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨d1, hd1, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨⟨m1, V1⟩, hmV1, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨Tinl, hTinl, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨one, hone, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨p, hp, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨⟨m2, V2⟩, hmV2, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨Tinr, hTinr, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨more, hmore, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨un, hun, hres⟩ := Except.bind_eq_ok'.1 hres
  have hwf_arr : Vals.WF (A := .arr a) X := ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩
  have hcs_arr : ColsOf (.arr a) cs := hcs
  have wU0 : U0.WF := Tab.uncons_wf hU0 hwf_arr
  have wU : U.WF :=
    ⟨⟨wU0.1.1, wU0.1.2.1, wU0.1.2.2.1, wU0.1.2.2.2, fun i _ => by
      obtain ⟨_, hp_eq⟩ := (Tab.uncons_holds hU0 hwf_arr (U0.key.row i) (U0.val.row i)).1 ⟨i, rfl, rfl⟩
      change ValsB.row U0.key i ≠ []
      rw [hp_eq]
      exact List.cons_ne_nil _ _⟩, wU0.2⟩
  have wV : Vals.WF V := Vals.nub_wf hmV wU.2
  have whd : hd.WF := Tab.outl_wf hhd wV
  have wtr : tr.WF := Tab.outr_wf htr wV
  have wVtr : Vals.WF Vtr := Vals.nub_wf hmVtr wtr.2
  have wTne : Tne.WF := Tab.toNonEmpty_wf hTne wVtr
  have wtl : tl.WF := Tab.comp_wf htl wtr wTne
  have wkd : kd.WF := Tab.dom_wf hkd wtl
  have wkd_hd : kd_hd.WF := Tab.comp_wf hkd_hd wkd whd
  have wd1 : d1.WF := Tab.diff_wf hd1 whd wkd_hd
  have wV1 : Vals.WF V1 := Vals.nub_wf hmV1 wd1.2
  have wTinl : Tinl.WF := Tab.inl_wf hTinl wV1
  have wone : one.WF := Tab.comp_wf hone wd1 wTinl
  have wp : p.WF := Tab.pair_wf hp whd wtl
  have wV2 : Vals.WF V2 := Vals.nub_wf hmV2 wp.2
  have wTinr : Tinr.WF := Tab.inr_wf hTinr wV2
  have wmore : more.WF := Tab.comp_wf hmore wp wTinr
  have wun : un.WF := Tab.union_wf hun wone wmore
  unfold alphaNonEmptyConvB
  dsimp only
  simp only [bind_assoc]
  refine unconsB_builds h63 hU0 hcs_arr hn hx hfo fun fg1 U_B ys1 he1 hf1 ho1 hUk_ne hUv hU_h => ?_
  have hUk : ColsOf (.nonEmpty a) U_B.key := hUk_ne
  obtain ⟨hnU, hUkv⟩ := mapM_get_cons hU_h
  have hUkv' : (Cols.regs U_B.key ++ Cols.regs U_B.val).mapM (fun i => (rs ++ ys1)[i]?) =
      some (U.key.regVals ++ U.val.regVals) := by
    simpa only [Cols.regs_append] using hUkv
  obtain ⟨hUk_r, hUv_r⟩ := mapM_split (ColsOf.regs_length hUk U.key) hUkv'
  obtain ⟨zV, hzV, hscV⟩ := zMax_ok U0.n
  refine nubB_builds (.prod a (.arr a)) h63 hUv hUv_r hnU hmV hzV
    (fun _ _ _ _ g _ _ _ h => hscV g (kseen_g h).1 (kseen_g h).2) ho1
    fun fg2 mB V_B ys2 he2 hf2 ho2 hVs hV_r => ?_
  have hVc : ColsOf (.prod a (.arr a)) V_B := ColsOf.shape _ hUv hVs
  obtain ⟨hm2, hV2⟩ := mapM_get_cons hV_r
  obtain ⟨zhd, hzhd, hschd⟩ := zMax_ok m
  refine piB_left_builds h63 hVc hm2 hV2 hhd hzhd
    (fun _ _ _ _ g _ _ _ h => hschd g (kseen_g h).1 (kseen_g h).2) ho2
    fun fg3 hdB ys3 he3 hf3 ho3 hhdk hhdv hhd_h => ?_
  obtain ⟨ztr, hztr, hsctr⟩ := zMax_ok m
  refine piB_right_builds h63 hVc (get_app hm2) (mapM_get_app hV2) htr hztr
    (fun _ _ _ _ g _ _ _ h => hsctr g (kseen_g h).1 (kseen_g h).2) ho3
    fun fg4 trB ys4 he4 hf4 ho4 htrk htrv htr_h => ?_
  refine thenB_builds hc h63 htrk htrv htr_h wtr hmVtr hTne wTne htl
    (fun {m0 V0 fg0 rs0 k0 o0} hV0 hn0 hx0 ho0 hk0 =>
      toNonEmptyB_builds h63 hTne hV0 hn0 hx0 ho0 fun fgA W ysA heA hfA hoA hWk hWv hW =>
        hk0 fgA W ysA heA hfA hoA hWk hWv hW)
    ho4 fun fg5 tlB ys5 he5 hf5 ho5 htlk htlv htl_h => ?_
  obtain ⟨hntl, htlkv⟩ := mapM_get_cons htl_h
  have htlkv' : (Cols.regs tlB.key ++ Cols.regs tlB.val).mapM
      (fun i => (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5)[i]?) =
      some (tl.key.regVals ++ tl.val.regVals) := by
    simpa only [Cols.regs_append] using htlkv
  obtain ⟨htlk_r, _⟩ := mapM_split (ColsOf.regs_length htlk tl.key) htlkv'
  obtain ⟨zkd, hzkd, hsckd⟩ := zMax_ok tl.n
  refine coreflB_dom_builds h63 htlk htlk_r hntl hkd hzkd
    (fun _ _ _ _ g _ _ _ h => hsckd g (kseen_g h).1 (kseen_g h).2) ho5
    fun fg6 kdB ys6 he6 hf6 ho6 hkdk_s hkdv_s hkd_h => ?_
  have hkdk : ColsOf (.prod a (.arr a)) kdB.key := ColsOf.shape _ htlk hkdk_s
  have hkdv : ColsOf (.prod a (.arr a)) kdB.val := ColsOf.shape _ htlk hkdv_s
  have hhdk6 : ColsOf (.prod a (.arr a)) hdB.key := hhdk
  have hhd_h6 : TabHolds hdB hd (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6) :=
    hhd_h.app.app.app
  refine compWithB_builds hc h63 (.prod a (.arr a)) (.prod a (.arr a)) a (bound := Tab.blockRows)
    (packT_tabSpecWF h63) wkd whd hkdk hkdv hhdk6 hhdv hkd_h hhd_h6
    (Tab.compWith_eq_from (bound := Tab.blockRows) hkd_hd wkd whd) ho6
    fun fg7 kcB ys7 he7 hf7 ho7 hkc_ks hkc_vs hkc_h => ?_
  have hkck : ColsOf (.prod a (.arr a)) kcB.key := ColsOf.shape _ hkdk hkc_ks
  have hkcv : ColsOf a kcB.val := ColsOf.shape _ hhdv hkc_vs
  have hhd_h7 : TabHolds hdB hd (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7) := hhd_h6.app
  refine diffB_builds hT h63 (.prod a (.arr a)) a hhdk hhdv hkck hkcv hhd_h7 hkc_h hd1
    (selPre_total hd kd_hd).1 (selPre_total hd kd_hd).2.1 (selPre_total hd kd_hd).2.2 ho7
    fun fg8 d1B ys8 he8 hf8 ho8 hd1_ks hd1_vs hd1_h => ?_
  have hd1k : ColsOf (.prod a (.arr a)) d1B.key := ColsOf.shape _ hhdk hd1_ks
  have hd1v : ColsOf a d1B.val := ColsOf.shape _ hhdv hd1_vs
  obtain ⟨Cp, hCp⟩ := ColsOf.prod_mk (a := a) (b := .nonEmpty a) ⟨hdB.val, hhdv⟩ ⟨cs, hcs⟩
  refine thenB_builds hc h63 hd1k hd1v hd1_h wd1 hmV1 hTinl wTinl hone
    (fun {m0 V0 fg0 rs0 k0 o0} hV0 hn0 hx0 ho0 hk0 =>
      injB_inl_dense_builds hb h63 hTinl hV0 hCp hn0 hx0 (fun P => CanPre.total P) ho0 hk0)
    ho8 fun fg9 oneB ys9 he9 hf9 ho9 honek honev hone_h => ?_
  have hhd_h9 : TabHolds hdB hd (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9) :=
    hhd_h7.app.app
  have htl_h9 : TabHolds tlB tl (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9) :=
    htl_h.app.app.app.app
  refine pairB_builds hc h63 whd wtl hhdk hhdv htlk htlv hhd_h9 htl_h9 hp ho9
    fun fg10 pB ys10 he10 hf10 ho10 hpk hpv hp_h => ?_
  refine thenB_builds hc h63 hpk hpv hp_h wp hmV2 hTinr wTinr hmore
    (fun {m0 V0 fg0 rs0 k0 o0} hV0 hn0 hx0 ho0 hk0 =>
      injB_inr_dense_builds hb h63 hTinr hV0 hhdv hn0 hx0 (fun P => CanPre.total P) ho0 hk0)
    ho10 fun fg11 moreB ys11 he11 hf11 ho11 hmorek hmorev hmore_h => ?_
  have hone_h11 : TabHolds oneB one
      (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11) :=
    hone_h.app.app
  refine unionB_builds hc h63 (.prod a (.arr a)) (.sum a (.prod a (.nonEmpty a)))
    honek honev hmorek hmorev hone_h11 hmore_h hun (fun C _ => canOK_total C) ho11
    fun fg12 unB ys12 he12 hf12 ho12 hunk_s hunv_s hun_h => ?_
  have hunk : ColsOf (.prod a (.arr a)) unB.key := ColsOf.shape _ honek hunk_s
  have hunv : ColsOf (.sum a (.prod a (.nonEmpty a))) unB.val := ColsOf.shape _ honev hunv_s
  have hU_h12 : TabHolds U_B U
      (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12) :=
    hU_h.app.app.app.app.app.app.app.app.app.app.app
  refine compWithB_builds hc h63 (.nonEmpty a) (.prod a (.arr a)) (.sum a (.prod a (.nonEmpty a)))
    (bound := Tab.blockRows) (packT_tabSpecWF h63) wU wun hUk hUv hunk hunv hU_h12 hun_h
    (Tab.compWith_eq_from (bound := Tab.blockRows) hres wU wun) ho12
    fun fg13 resB ys13 he13 hf13 ho13 hresk_s hresv_s hres_h => ?_
  have hresk : ColsOf (.nonEmpty a) resB.key := ColsOf.shape _ hUk hresk_s
  have hresv : ColsOf (.sum a (.prod a (.nonEmpty a))) resB.val := ColsOf.shape _ hunv hresv_s
  obtain ⟨e1, he1'⟩ := he1
  obtain ⟨e2, he2'⟩ := he2
  obtain ⟨e3, he3'⟩ := he3
  obtain ⟨e4, he4'⟩ := he4
  obtain ⟨e5, he5'⟩ := he5
  obtain ⟨e6, he6'⟩ := he6
  obtain ⟨e7, he7'⟩ := he7
  obtain ⟨e8, he8'⟩ := he8
  obtain ⟨e9, he9'⟩ := he9
  obtain ⟨e10, he10'⟩ := he10
  obtain ⟨e11, he11'⟩ := he11
  obtain ⟨e12, he12'⟩ := he12
  obtain ⟨e13, he13'⟩ := he13
  simpa only [Array.append_assoc] using hkk fg13 resB
    (ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8 ++ ys9 ++ ys10 ++ ys11 ++ ys12 ++ ys13)
    ⟨e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 ++ e11 ++ e12 ++ e13, by
      rw [he13', he12', he11', he10', he9', he8', he7', he6', he5', he4', he3', he2', he1']
      simp only [Array.append_assoc]⟩
    (hf1.trans (hf2.trans (hf3.trans (hf4.trans (hf5.trans (hf6.trans (hf7.trans (hf8.trans (hf9.trans (hf10.trans (hf11.trans (hf12.trans hf13))))))))))))
    ho13 hresk hresv (by simpa only [Array.append_assoc] using hres_h)

end Rel.Lang.Plan
