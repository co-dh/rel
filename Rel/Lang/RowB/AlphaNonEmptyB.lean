module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF
public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.ToNonEmptyB
public import Rel.Lang.RowB.ConsB
public import Rel.Lang.RowB.ThenB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

-- Upstream theorems from pieces 12-toNonEmptyB, 20-consB, 26-thenB
/-- Model twin of `alphaNonEmptyB` (`EmitC.lean:2079-2083`), omitting the identity `nonEmptyToList` step
    because `Vals (.nonEmpty a) n` and `Vals (.arr a) n` have identical representation. -/
def tabAlphaNonEmpty {a : Obj} {n : USize} (X : Vals (.sum a (.prod a (.nonEmpty a))) n) :
    Except String (Tab (.sum a (.prod a (.nonEmpty a))) (.nonEmpty a)) := do
  let I1 ← Tab.inlConv (A := a) (B := .prod a (.nonEmpty a)) X
  let ⟨_, V1⟩ ← Vals.nub I1.val
  let T1 ← Tab.tau V1
  let one ← I1.comp (⟨T1.n, T1.key, T1.val⟩ : Tab a (.nonEmpty a))
  let I2 ← Tab.inrConv (A := a) (B := .prod a (.nonEmpty a)) X
  let ⟨_, V2⟩ ← Vals.nub I2.val
  let D2 ← Tab.idU V2
  let C2 ← Tab.cons (⟨D2.n, D2.key, D2.val⟩ : Tab (.prod a (.nonEmpty a)) (.prod a (.arr a)))
  let more ← I2.comp (⟨C2.n, C2.key, C2.val⟩ : Tab (.prod a (.nonEmpty a)) (.nonEmpty a))
  let J ← one.union more
  let ⟨_, Vj⟩ ← Vals.nub J.val
  let Tne ← Tab.toNonEmpty Vj
  J.comp (⟨Tne.n, Tne.key, Tne.val⟩ : Tab (.nonEmpty a) (.nonEmpty a))

/-- **`alphaNonEmptyB` builds `tabAlphaNonEmpty`**: `injConvB_inl_builds`, `thenB_builds`
    (`coreflB_builds` + `lamB_builds_of`), `injConvB_inr_builds`, `thenB_builds`
    (`coreflB_builds` + `consB_builds`), `unionB_builds`, `thenB_builds` (`toNonEmptyB_builds`). -/
theorem alphaNonEmptyB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {a : Obj}
    {nv : USize} {X : Vals (.sum a (.prod a (.nonEmpty a))) nv}
    {res : Tab (.sum a (.prod a (.nonEmpty a))) (.nonEmpty a)}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hres : tabAlphaNonEmpty X = .ok res) (hwf : Vals.WF X)
    (hcs : ColsOf (.sum a (.prod a (.nonEmpty a))) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.sum a (.prod a (.nonEmpty a))) U.key →
      ColsOf (.nonEmpty a) U.val → TabHolds U res (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (alphaNonEmptyB a n cs >>= kk) rs out := by
  have hb : Obj.band a (.prod a (.nonEmpty a)) = none := by cases a <;> rfl
  unfold tabAlphaNonEmpty at hres
  obtain ⟨I1, hI1, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨⟨m1, V1⟩, hmV1, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨T1, hT1, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨one, hone, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨I2, hI2, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨⟨m2, V2⟩, hmV2, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨D2, hD2, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨C2, hC2, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨more, hmore, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨J, hJ, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨⟨mj, Vj⟩, hmVj, hres⟩ := Except.bind_eq_ok'.1 hres
  obtain ⟨Tne, hTne, hres⟩ := Except.bind_eq_ok'.1 hres
  have wI1 : I1.WF := Tab.inlConv_wf hI1 hwf
  have wV1 : Vals.WF V1 := Vals.nub_wf hmV1 wI1.2
  have wT1_arr : T1.WF := Tab.tau_wf hT1 wV1
  have wT1 : (⟨T1.n, T1.key, T1.val⟩ : Tab a (.nonEmpty a)).WF :=
    ⟨wT1_arr.1, wT1_arr.2.1, wT1_arr.2.2.1, wT1_arr.2.2.2.1, wT1_arr.2.2.2.2, fun i _ => by
      have hhd := (Tab.tau_den hT1 wV1 (T1.key.row i) (T1.val.row i)).1 ⟨i, rfl, rfl⟩
      change ValsB.row T1.val i ≠ []
      rw [hhd.2]
      exact List.cons_ne_nil _ _⟩
  have hT1_ne : (Tab.tau V1 >>= fun t =>
      pure (⟨t.n, t.key, t.val⟩ : Tab a (.nonEmpty a))) = .ok ⟨T1.n, T1.key, T1.val⟩ := by
    simp only [Bind.bind, Except.bind, hT1]; rfl
  have wone : one.WF := Tab.comp_wf hone wI1 wT1
  have wI2 : I2.WF := Tab.inrConv_wf hI2 hwf
  have wV2 : Vals.WF V2 := Vals.nub_wf hmV2 wI2.2
  have wD2_ne : D2.WF := Tab.idU_wf hD2 wV2
  have wD2 : (⟨D2.n, D2.key, D2.val⟩ : Tab (.prod a (.nonEmpty a)) (.prod a (.arr a))).WF :=
    ⟨wD2_ne.1, wD2_ne.2.1, wD2_ne.2.2.1, wD2_ne.2.2.2.1, wD2_ne.2.2.2.2.1, wD2_ne.2.2.2.2.2.1⟩
  have wC2_arr : C2.WF := Tab.cons_wf hC2 wD2
  have wC2 : (⟨C2.n, C2.key, C2.val⟩ : Tab (.prod a (.nonEmpty a)) (.nonEmpty a)).WF :=
    ⟨wC2_arr.1, wC2_arr.2.1, wC2_arr.2.2.1, wC2_arr.2.2.2.1, wC2_arr.2.2.2.2, fun i _ => by
      obtain ⟨p, _, hp⟩ := (Tab.cons_holds hC2 wD2 (C2.key.row i) (C2.val.row i)).1 ⟨i, rfl, rfl⟩
      change ValsB.row C2.val i ≠ []
      rw [hp]
      exact List.cons_ne_nil _ _⟩
  have hC2_ne : (Tab.idU V2 >>= fun D =>
      Tab.cons (⟨D.n, D.key, D.val⟩ : Tab (.prod a (.nonEmpty a)) (.prod a (.arr a))) >>= fun C =>
      pure (⟨C.n, C.key, C.val⟩ : Tab (.prod a (.nonEmpty a)) (.nonEmpty a))) = .ok ⟨C2.n, C2.key, C2.val⟩ := by
    simp only [Bind.bind, Except.bind, hD2, hC2]; rfl
  have wmore : more.WF := Tab.comp_wf hmore wI2 wC2
  have wJ : J.WF := Tab.union_wf hJ wone wmore
  have wVj : Vals.WF Vj := Vals.nub_wf hmVj wJ.2
  have wVj_arr : Vals.WF (A := .arr a) Vj := ⟨wVj.1, wVj.2.1, wVj.2.2.1, wVj.2.2.2.1⟩
  have wTne_arr : Tne.WF := Tab.toNonEmpty_wf hTne wVj_arr
  have wTne : (⟨Tne.n, Tne.key, Tne.val⟩ : Tab (.nonEmpty a) (.nonEmpty a)).WF :=
    ⟨⟨wTne_arr.1.1, wTne_arr.1.2.1, wTne_arr.1.2.2.1, wTne_arr.1.2.2.2, fun i _ => by
      obtain ⟨_, hq⟩ := (Tab.toNonEmpty_holds hTne wVj_arr _ _).1 ⟨i, rfl, rfl⟩
      change ValsB.row Tne.key i ≠ []
      rw [hq]
      exact (ValsB.row Tne.val i).property⟩, wTne_arr.2⟩
  have hTne_ne : (Tab.toNonEmpty Vj >>= fun t =>
      pure (⟨t.n, t.key, t.val⟩ : Tab (.nonEmpty a) (.nonEmpty a))) = .ok ⟨Tne.n, Tne.key, Tne.val⟩ := by
    simp only [Bind.bind, Except.bind, hTne]; rfl
  unfold alphaNonEmptyB
  dsimp only
  simp only [bind_assoc]
  refine injConvB_inl_builds hb h63 hI1 hcs hn hx
    (fun tag _ _ bits K sel _ hbits hw => notKeep_total _ tag.enc tag.enc bits K sel hbits
      (fun G hG => ⟨(u1_raw tag).2 G hG, (u1_raw tag).2 G hG⟩) hw)
    (fun P _ => CanPre.total P) hfo fun fg1 T_I1 ys1 he1 hf1 ho1 hI1k hI1v hI1_h => ?_
  refine thenB_builds hc h63 (C := .nonEmpty a)
    (um := fun V => Tab.tau V >>= fun t => pure (⟨t.n, t.key, t.val⟩ : Tab a (.nonEmpty a)))
    hI1k hI1v hI1_h wI1 hmV1 hT1_ne wT1 hone
    (fun {m V fg0 rs0 k0 o0} hV hn0 hx0 ho0 hk0 => ?_)
    ho1 fun fg2 T_one ys2 he2 hf2 ho2 honek honev hone_h => ?_
  · dsimp only
    simp only [bind_assoc]
    have hT1' := hT1
    unfold Tab.tau Tab.lam at hT1'
    obtain ⟨D1, hD1, hT1'⟩ := Except.bind_eq_ok'.1 hT1'
    obtain ⟨rc1, hrc1, hT1'⟩ := Except.bind_eq_ok'.1 hT1'
    have hdom1 : Tab.dom ⟨m1, V1, V1⟩ = .ok D1 := hD1
    obtain ⟨z1, hz1, hsc1⟩ := zMax_ok m1
    refine coreflB_dom_builds (a := a) (b := a) (R := ⟨m1, V1, V1⟩) (R' := D1) h63 hV hx0 hn0 hdom1 hz1
      (fun _ _ _ _ g _ _ _ h => hsc1 g (kseen_g h).1 (kseen_g h).2) ho0
      fun fgA W ysA heA hfA hoA hWk hWv hW => ?_
    have hWk' : ColsOf a W.key := ColsOf.shape _ hV hWk
    have hWv' : ColsOf a W.val := ColsOf.shape _ hV hWv
    refine lamB_builds_of hc h63 hV hWk' hWv' hT1' (get_app hn0) (mapM_get_app hx0) hW hrc1 hoA
      fun fgB U ysB heB hfB hoB hUk hUv hU => ?_
    obtain ⟨eA, heA'⟩ := heA
    obtain ⟨eB, heB'⟩ := heB
    have hUv_ne : ColsOf (.nonEmpty a) U.val := hUv
    simpa only [Array.append_assoc] using hk0 fgB U (ysA ++ ysB) ⟨eA ++ eB, by rw [heB', heA', Array.append_assoc]⟩
      (hfA.trans hfB) hoB hUk hUv_ne (by simpa only [Array.append_assoc] using hU)
  · refine injConvB_inr_builds hb h63 hI2 hcs (get_app (get_app hn))
      (mapM_get_app (mapM_get_app hx))
      (fun tag _ _ K sel _ hw => whereCol_agree (u1_raw tag).1 tag.plain
        (fun i hi => by rcases (u1_raw tag).2 i hi with h | h <;> simp [h]) hw)
      (fun P _ => CanPre.total P) ho2 fun fg3 T_I2 ys3 he3 hf3 ho3 hI2k hI2v hI2_h => ?_
    refine thenB_builds hc h63 (C := .nonEmpty a)
      (um := fun V => Tab.idU V >>= fun D => Tab.cons (⟨D.n, D.key, D.val⟩ : Tab (.prod a (.nonEmpty a)) (.prod a (.arr a))) >>= fun C => pure (⟨C.n, C.key, C.val⟩ : Tab (.prod a (.nonEmpty a)) (.nonEmpty a)))
      hI2k hI2v hI2_h wI2 hmV2 hC2_ne wC2 hmore
      (fun {m V fg0 rs0 k0 o0} hV hn0 hx0 ho0 hk0 => ?_)
      ho3 fun fg4 T_more ys4 he4 hf4 ho4 hmorek hmorev hmore_h => ?_
    · dsimp only
      simp only [bind_assoc]
      have hdom2 : Tab.dom ⟨m2, V2, V2⟩ = .ok D2 := hD2
      obtain ⟨z2, hz2, hsc2⟩ := zMax_ok m2
      refine coreflB_dom_builds (a := .prod a (.nonEmpty a)) (b := .prod a (.nonEmpty a))
        (R := ⟨m2, V2, V2⟩) (R' := D2) h63 hV hx0 hn0 hdom2 hz2
        (fun _ _ _ _ g _ _ _ h => hsc2 g (kseen_g h).1 (kseen_g h).2) ho0
        fun fgA W ysA heA hfA hoA hWk hWv hW => ?_
      have hWk' : ColsOf (.prod a (.nonEmpty a)) W.key := ColsOf.shape _ hV hWk
      have hWv' : ColsOf (.prod a (.arr a)) W.val := by
        have h' : ColsOf (.prod a (.nonEmpty a)) W.val := ColsOf.shape _ hV hWv
        exact h'
      refine consB_builds hc h63 hC2 wD2 hWk' hWv' hW hoA
        fun fgB U ysB heB hfB hoB hUk hUv hU => ?_
      obtain ⟨eA, heA'⟩ := heA
      obtain ⟨eB, heB'⟩ := heB
      have hUv_ne : ColsOf (.nonEmpty a) U.val := hUv
      simpa only [Array.append_assoc] using hk0 fgB U (ysA ++ ysB) ⟨eA ++ eB, by rw [heB', heA', Array.append_assoc]⟩
        (hfA.trans hfB) hoB hUk hUv_ne (by simpa only [Array.append_assoc] using hU)
    · have hone_h' : TabHolds T_one one ((rs ++ ys1 ++ ys2) ++ ys3 ++ ys4) := hone_h.app.app
      refine unionB_builds hc h63 (.sum a (.prod a (.nonEmpty a))) (.nonEmpty a)
        honek honev hmorek hmorev hone_h' hmore_h hJ (fun C _ => canOK_total C) ho4
        fun fg5 T_J ys5 he5 hf5 ho5 hJk_s hJv_s hJ_h => ?_
      have hJk : ColsOf (.sum a (.prod a (.nonEmpty a))) T_J.key := ColsOf.shape _ honek hJk_s
      have hJv : ColsOf (.nonEmpty a) T_J.val := ColsOf.shape _ honev hJv_s
      refine thenB_builds hc h63 (B := .nonEmpty a) (C := .nonEmpty a)
        (um := fun (V : Vals (.nonEmpty a) mj) => (Tab.toNonEmpty (B := a) V >>= fun t =>
          pure (⟨t.n, t.key, t.val⟩ : Tab (.nonEmpty a) (.nonEmpty a)) : Except String (Tab (.nonEmpty a) (.nonEmpty a))))
        hJk hJv hJ_h wJ hmVj hTne_ne wTne hres
        (fun {m V fg0 rs0 k0 o0} hV hn0 hx0 ho0 hk0 => ?_)
        ho5 fun fg6 T_res ys6 he6 hf6 ho6 hresk hresv hres_h => ?_
      · refine toNonEmptyB_builds h63 hTne hV hn0 hx0 ho0 fun fgA W ysA heA hfA hoA hWk hWv hW => ?_
        exact hk0 fgA W ysA heA hfA hoA hWk hWv hW
      · obtain ⟨e1, he1'⟩ := he1
        obtain ⟨e2, he2'⟩ := he2
        obtain ⟨e3, he3'⟩ := he3
        obtain ⟨e4, he4'⟩ := he4
        obtain ⟨e5, he5'⟩ := he5
        obtain ⟨e6, he6'⟩ := he6
        simpa only [Array.append_assoc] using hkk fg6 T_res (ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6)
          ⟨e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6, by
            rw [he6', he5', he4', he3', he2', he1']
            simp only [Array.append_assoc]⟩
          (hf1.trans (hf2.trans (hf3.trans (hf4.trans (hf5.trans hf6))))) ho6 hresk hresv
          (by simpa only [Array.append_assoc] using hres_h)

end Rel.Lang.Plan
