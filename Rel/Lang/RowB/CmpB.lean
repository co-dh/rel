module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.Lang.GenKSpec
public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.CmpPairsB
public import Rel.Lang.RowB.CmpSideB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

-- Upstream theorems from pieces 23-cmpPairsB and 24-cmpSideB
/-- **`cmpB` builds `GenK.cmp`**: `ofExc`, `cmpSideB_builds` on `D.dom` and `D.ran`, then either
    `coreflB` + `compB` cuts on `D.pairs = some p` or `crossB` + `canonT` on `none`, then `cmpPairsB_builds`. -/
theorem cmpB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {strict : Bool}
    {t : QAtomicType} {op : Kernel.Op} {U : Rel (.atom t) (.atom t)} {u : Dom → Bld TabB}
    {D : Dom} {K : Known (.atom t) (.atom t)} {res : Tab (.atom t) (.atom t)}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (ho : Tab.ordOp strict t = .ok op)
    (hcmp : (GenK.cmp (ordSym strict) (Tab.ordOp strict t) U).runE K = .ok res)
    (hU_wf : ∀ {K' : Known (.atom t) (.atom t)} {uT : Tab (.atom t) (.atom t)},
      U.runE K' = .ok uT → uT.WF)
    (hU : ∀ {D' : Dom} {K' : Known (.atom t) (.atom t)} {uT : Tab (.atom t) (.atom t)}
      {fg0 : Array Fun × Array Fun} {rs0 : Array Val} {k0 : TabB → Bld (Array Nat)} {o0 : Array Val},
      U.runE K' = .ok uT → DomHolds D' K' rs0 → Ordered fg0.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg0.1 ++ e) →
        GExt I fg0 fg2 → Ordered fg2.1 → ColsOf (.atom t) W.key → ColsOf (.atom t) W.val →
        TabHolds W uT (rs0 ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (k0 W) (rs0 ++ ys) o0) →
      ∃ fg', Builds abiOf I fg0 fg' (u D' >>= k0) rs0 o0)
    (hK : DomHolds D K rs) (hKw : ∀ p, K.pairs = some p → p.WF) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.atom t) W.key → ColsOf (.atom t) W.val →
      TabHolds W res (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (cmpB u (ordSym strict) (Tab.ordOp strict t) t D >>= kk) rs out := by
  let filter (T : TabB) : Bld TabB := do
    keepB T (← mapB op T.n (← wideB t T.n (← col1 T.key)) (← wideB t T.n (← col1 T.val)))
  have finish {fg0 : Array Fun × Array Fun} {R : Array Val} {T : TabB} {Tv : Tab (.atom t) (.atom t)}
      (hF : ∃ e, fg0.1 = fg.1 ++ e) (hG : GExt I fg fg0) (E : Extends rs R) (hOrd : Ordered fg0.1)
      (hTk : ColsOf (.atom t) T.key) (hTv : ColsOf (.atom t) T.val) (hT : TabHolds T Tv R)
      (h : Tab.cmpPairs op Tv = .ok res) :
      ∃ fg', Builds abiOf I fg0 fg' (filter T >>= kk) R out := by
    refine cmpPairsB_builds ho h hTk hTv hT hOrd ?_
    intro fg2 W ys hF2 hG2 hOrd2 hWk hWv hW
    have E' : Extends rs (R ++ ys) := fun h => get_app (E h)
    obtain ⟨zs, hz⟩ := E'.exists_app
    rw [hz] at hW ⊢
    exact hkk fg2 W zs (FExt.trans hF hF2) (hG.trans hG2) hOrd2 hWk hWv hW
  have idBuild {fg0 : Array Fun × Array Fun} {R : Array Val} {nr : Nat} {cs : Cols} {nv : USize}
      {x : Vals (.atom t) nv} {X : Tab (.atom t) (.atom t)} {next : TabB → Bld (Array Nat)}
      (hs : SideHolds (.atom t) R (some (nr, cs)) (some ⟨nv, x⟩)) (hi : Tab.idU x = .ok X)
      (hOrd : Ordered fg0.1)
      (hk : ∀ fg2 T ys, (∃ e, fg2.1 = fg0.1 ++ e) → GExt I fg0 fg2 → Ordered fg2.1 →
        ColsOf (.atom t) T.key → ColsOf (.atom t) T.val → TabHolds T X (R ++ ys) →
        ∃ fg', Builds abiOf I fg2 fg' (next T) (R ++ ys) out) :
      ∃ fg', Builds abiOf I fg0 fg' (coreflB nr cs >>= next) R out := by
    obtain ⟨hn, hcs, hx⟩ := hs
    obtain ⟨z, hz, hscan⟩ := zMax_ok nv
    refine coreflB_dom_builds (R := (⟨nv, x, x⟩ : Tab (.atom t) (.atom t))) h63 hcs hx hn hi hz
      (fun _ _ _ _ g _ _ _ hg => hscan g (kseen_g hg).1 (kseen_g hg).2) hOrd ?_
    intro fg2 T ys hF hG hOrd2 hTk hTv hT
    exact hk fg2 T ys hF hG hOrd2 (ColsOf.shape _ hcs hTk) (ColsOf.shape _ hcs hTv) hT
  have compose {fg0 : Array Fun × Array Fun} {R : Array Val} {L M N : Tab (.atom t) (.atom t)}
      {Lb Mb : TabB} {next : TabB → Bld (Array Nat)}
      (hLk : ColsOf (.atom t) Lb.key) (hLv : ColsOf (.atom t) Lb.val)
      (hMk : ColsOf (.atom t) Mb.key) (hMv : ColsOf (.atom t) Mb.val)
      (hL : TabHolds Lb L R) (hM : TabHolds Mb M R) (hC : L.comp M = .ok N) (hOrd : Ordered fg0.1)
      (hk : ∀ fg2 T ys, (∃ e, fg2.1 = fg0.1 ++ e) → GExt I fg0 fg2 → Ordered fg2.1 →
        ColsOf (.atom t) T.key → ColsOf (.atom t) T.val → TabHolds T N (R ++ ys) →
        ∃ fg', Builds abiOf I fg2 fg' (next T) (R ++ ys) out) :
      ∃ fg', Builds abiOf I fg0 fg' (compB Lb Mb >>= next) R out := by
    have hLW := Lang.Table.atom_wf L
    have hMW := Lang.Table.atom_wf M
    refine compWithB_builds hc h63 (.atom t) (.atom t) (.atom t) (packT_tabSpecWF h63)
      hLW hMW hLk hLv hMk hMv hL hM (Tab.compWith_eq_from (bound := Tab.blockRows) hC hLW hMW) hOrd ?_
    intro fg2 T ys hF hG hOrd2 hTk hTv hT
    exact hk fg2 T ys hF hG hOrd2 (ColsOf.shape _ hLk hTk) (ColsOf.shape _ hMv hTv) hT
  simp only [GenK.cmp, Rel.Rel.runE, ho, Bind.bind, Except.bind] at hcmp
  obtain ⟨⟨kv, x⟩, hl, hcmp⟩ := Except.bind_eq_ok'.1 hcmp
  obtain ⟨⟨lv, y⟩, hr, hcmp⟩ := Except.bind_eq_ok'.1 hcmp
  unfold cmpB
  simp only [ho, ofExc, pure_bind]
  change ∃ fg', Builds abiOf I fg fg' ((do
    let k ← cmpSideB u (ordSym strict) "left" D.dom
    let l ← cmpSideB u (ordSym strict) "right" D.ran
    let T ← match D.pairs with
      | some p => do compB (← compB (← coreflB k.1 k.2) p) (← coreflB l.1 l.2)
      | none => do let (nr, xs, ys) ← crossB k.1 l.1 k.2 l.2; canonT ⟨nr, xs, ys⟩
    filter T) >>= kk) rs out
  simp only [bind_assoc]
  refine cmpSideB_builds hc h63 hl hU_wf hU hK.1 hfo ?_
  intro fg2 kn kcs ys hF2 hG2 hOrd2 hLeft
  dsimp only
  refine cmpSideB_builds hc h63 hr hU_wf hU (SideHolds.mono (fun h => get_app h) hK.2.1) hOrd2 ?_
  intro fg3 ln lcs zs hF3 hG3 hOrd3 hRight
  dsimp only
  have E3 : Extends rs ((rs ++ ys) ++ zs) := fun h => get_app (get_app h)
  have hLeft := SideHolds.mono (fun h => get_app (xs := zs) h) hLeft
  have hF := FExt.trans hF2 hF3
  have hG := hG2.trans hG3
  have hPairs := hK.2.2
  cases hdp : D.pairs <;> cases hkp : K.pairs <;> simp only [hdp, hkp] at hPairs
  · simp only [hkp, Tab.cmpOn, Tab.cross, bind_assoc] at hcmp
    obtain ⟨⟨nv, xv, yv⟩, hCross, h⟩ := Except.bind_eq_ok'.1 hcmp
    obtain ⟨T, hCanon, hCmp⟩ := Except.bind_eq_ok'.1 h
    obtain ⟨k, d, r, f1, f2, hk, hd, hr⟩ := cross_kscan_ok hCross
    obtain ⟨hkn, hkc, hkr⟩ := hLeft
    obtain ⟨hln, hlc, hlr⟩ := hRight
    obtain ⟨zero, hzero, hscan⟩ := canOK_total (⟨nv, xv, yv⟩ : Tab (.atom t) (.atom t))
    simp only [bind_assoc]
    refine crossB_cross_builds hCross h63 hkn hln hk hd hr hkc hlc hkr hlr hOrd3 ?_
    intro fg4 nr cs ds R hF4 hG4 hOrd4 hcs hds E4 hT
    dsimp only
    refine canonT_builds (R := (⟨nv, xv, yv⟩ : Tab (.atom t) (.atom t))) (T := ⟨nr, cs, ds⟩) h63 (ColsOf.shape _ hkc hcs) (ColsOf.shape _ hlc hds)
      (by simpa only [TabB.regs, Cols.regs_append] using hT) hCanon hzero hscan hOrd4 ?_
    intro fg5 V vs hF5 hG5 hOrd5 hVk hVv hV
    exact finish (FExt.trans hF (FExt.trans hF4 hF5)) (hG.trans (hG4.trans hG5))
      (fun h => get_app (E4 (E3 h))) hOrd5 (ColsOf.shape _ (ColsOf.shape _ hkc hcs) hVk)
      (ColsOf.shape _ (ColsOf.shape _ hlc hds) hVv) hV hCmp
  · rename_i P Pv
    simp only [hkp] at hcmp
    obtain ⟨T, hCut, hCmp⟩ := Except.bind_eq_ok'.1 hcmp
    simp only [GenK.cut, bind_assoc] at hCut
    obtain ⟨L, hL, hCut⟩ := Except.bind_eq_ok'.1 hCut
    obtain ⟨M, hM, hCut⟩ := Except.bind_eq_ok'.1 hCut
    obtain ⟨N, hN, hT⟩ := Except.bind_eq_ok'.1 hCut
    obtain ⟨hPk, hPv, hP⟩ := hPairs
    simp only [bind_assoc]
    refine idBuild hLeft hL hOrd3 ?_
    intro fg4 Lb ws hF4 hG4 hOrd4 hLk hLv hLb
    refine compose hLk hLv hPk hPv hLb (mapM_extends (fun h => get_app (E3 h)) hP) hM hOrd4 ?_
    intro fg5 Mb vs hF5 hG5 hOrd5 hMk hMv hMb
    refine idBuild (SideHolds.mono (fun h => get_app (get_app h)) hRight) hN hOrd5 ?_
    intro fg6 Nb us hF6 hG6 hOrd6 hNk hNv hNb
    refine compose hMk hMv hNk hNv (mapM_extends (fun h => get_app h) hMb) hNb hT hOrd6 ?_
    intro fg7 Tb ts hF7 hG7 hOrd7 hTk hTv hTb
    exact finish (FExt.trans hF (FExt.trans hF4 (FExt.trans hF5 (FExt.trans hF6 hF7))))
      (hG.trans (hG4.trans (hG5.trans (hG6.trans hG7))))
      (fun h => get_app (get_app (get_app (get_app (E3 h))))) hOrd7 hTk hTv hTb hCmp

end Rel.Lang.Plan
