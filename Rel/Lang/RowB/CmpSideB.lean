module

public import Rel.Lang.PlanSpecLam
public import Rel.Lang.GenKSpec
public import Rel.Lang.PlanSound

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- The side helper inside `cmpB` (`EmitC.lean:1211-1217`), exposed so `cmpB_builds` factors cleanly. -/
def cmpSideB (u : Dom → Bld TabB) (op w : String) (s : Option (Nat × Cols)) : Bld (Nat × Cols) := do
  let U ← tryCatchThe BErr (u { dom := s }) fun e => throwThe BErr (if s.isSome then e else
    { e with msg := s!"{op} on an unbounded object: nothing bounds its {w} side; compose it with a table on that side ({e.msg})" })
  let d ← coreflB U.n U.key
  match s with
  | none => pure (d.n, d.key)
  | some (n, X) => do let c ← compB (← coreflB n X) d; pure (c.n, c.key)

/-- **`cmpSideB` builds `GenK.cmpSide`**: `tryCatch_ok`, `u { dom := s }`, `coreflB_dom_builds`, and
    (when `s = some (n, X)`) `coreflB_builds` + `compWithB_builds`. -/
theorem cmpSideB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {t : QAtomicType} {U : Rel (.atom t) (.atom t)} {u : Dom → Bld TabB} {op w : String}
    {s : Option (Nat × Cols)} {ks : Option ((n : USize) × Vals (.atom t) n)}
    {kv : USize} {kvV : Vals (.atom t) kv} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : Nat × Cols → Bld (Array Nat)} {out : Array Val}
    (hside : GenK.cmpSide op w U ks = .ok ⟨kv, kvV⟩)
    (hU_wf : ∀ {K' : Known (.atom t) (.atom t)} {uT : Tab (.atom t) (.atom t)},
      U.runE K' = .ok uT → uT.WF)
    (hU : ∀ {D' : Dom} {K' : Known (.atom t) (.atom t)} {uT : Tab (.atom t) (.atom t)}
      {fg0 : Array Fun × Array Fun} {rs0 : Array Val} {k0 : TabB → Bld (Array Nat)} {o0 : Array Val},
      U.runE K' = .ok uT → DomHolds D' K' rs0 → Ordered fg0.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg0.1 ++ e) →
        GExt I fg0 fg2 → Ordered fg2.1 → ColsOf (.atom t) W.key → ColsOf (.atom t) W.val →
        TabHolds W uT (rs0 ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (k0 W) (rs0 ++ ys) o0) →
      ∃ fg', Builds abiOf I fg0 fg' (u D' >>= k0) rs0 o0)
    (hs : SideHolds (.atom t) rs s ks) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (k : Nat) (cs : Cols) (ys : Array Val),
      (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 → Ordered fg2.1 →
      SideHolds (.atom t) (rs ++ ys) (some (k, cs)) (some ⟨kv, kvV⟩) →
      ∃ fg', Builds abiOf I fg2 fg' (kk (k, cs)) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (cmpSideB u op w s >>= kk) rs out := by
  unfold GenK.cmpSide at hside
  cases hRun : U.runE ⟨ks, none, none⟩ with
  | error e => simp [hRun, Except.mapError, Bind.bind, Except.bind] at hside
  | ok Ut =>
    simp only [hRun, Except.mapError, Bind.bind, Except.bind] at hside
    obtain ⟨d, hd, hs'⟩ := Except.bind_eq_ok'.1 hside
    unfold cmpSideB
    rw [bind_assoc]
    refine Exists.imp (fun _ => Builds.tryCatch_ok) ?_
    refine hU hRun ⟨hs, trivial, trivial⟩ hfo ?_
    intro fg2 T ys hF2 hG2 hOrd2 hTk hTv hT
    obtain ⟨hn, hx, _⟩ := TabHolds.parts hTk hT
    obtain ⟨z, hz, hscan⟩ := zMax_ok Ut.n
    simp only [bind_assoc]
    refine coreflB_dom_builds h63 hTk hx hn hd hz
      (fun _ _ _ _ g _ _ _ hg => hscan g (kseen_g hg).1 (kseen_g hg).2) hOrd2 ?_
    intro fg3 D zs hF3 hG3 hOrd3 hDk hDv hD
    have hDk' := ColsOf.shape _ hTk hDk
    have hDv' := ColsOf.shape _ hTk hDv
    have hD' : TabHolds D d ((rs ++ ys) ++ zs) := hD
    cases s with
    | none =>
      cases ks with
      | some ks => cases hs
      | none =>
        cases hs'
        obtain ⟨hdn, hdx, _⟩ := TabHolds.parts hDk' hD'
        simp only [pure_bind]
        simpa only [Array.append_assoc] using hkk fg3 D.n D.key (ys ++ zs) (FExt.trans hF2 hF3) (hG2.trans hG3) hOrd3
          (by simpa only [Array.append_assoc] using
            (show SideHolds (.atom t) ((rs ++ ys) ++ zs) (some (D.n, D.key)) (some ⟨d.n, d.key⟩) from
              ⟨hdn, hDk', hdx⟩))
    | some sc =>
      obtain ⟨sn, X⟩ := sc
      cases ks with
      | none => cases hs
      | some kc =>
        obtain ⟨sk, x⟩ := kc
        obtain ⟨hsn, hX, hsx⟩ := hs
        dsimp only [Option.elim] at hs'
        obtain ⟨L, hL, hs'⟩ := Except.bind_eq_ok'.1 hs'
        obtain ⟨C, hC, hpair⟩ := Except.bind_eq_ok'.1 hs'
        cases hpair
        have hDW := Tab.dom_wf hd (hU_wf hRun)
        have hLW := Tab.idU_wf hL (show Vals.WF x from by
          exact (Lang.Table.atom_wf (⟨sk, x, x⟩ : Tab (.atom t) (.atom t))).1)
        have hComp := Tab.compWith_eq_from (bound := Tab.blockRows) hC hLW hDW
        obtain ⟨z', hz', hscan'⟩ := zMax_ok sk
        simp only [bind_assoc, pure_bind]
        refine coreflB_dom_builds (R := (⟨sk, x, x⟩ : Tab (.atom t) (.atom t))) h63 hX
          (mapM_extends (fun h => get_app (get_app h)) hsx) (get_app (get_app hsn)) hL hz'
          (fun _ _ _ _ g _ _ _ hg => hscan' g (kseen_g hg).1 (kseen_g hg).2) hOrd3 ?_
        intro fg4 S ws hF4 hG4 hOrd4 hSk hSv hS
        have hSk' := ColsOf.shape _ hX hSk
        have hSv' := ColsOf.shape _ hX hSv
        unfold compB
        refine compWithB_builds hc h63 (.atom t) (.atom t) (.atom t) (packT_tabSpecWF h63)
          hLW hDW hSk' hSv' hDk' hDv' hS (mapM_extends (fun h => get_app h) hD') hComp hOrd4 ?_
        intro fg5 V vs hF5 hG5 hOrd5 hVk _ hV
        have hVk' := ColsOf.shape _ hSk' hVk
        obtain ⟨hvn, hvx, _⟩ := TabHolds.parts hVk' hV
        have hSide : SideHolds (.atom t) ((((rs ++ ys) ++ zs) ++ ws) ++ vs)
            (some (V.n, V.key)) (some ⟨C.n, C.key⟩) := ⟨hvn, hVk', hvx⟩
        have h := hkk fg5 V.n V.key (ys ++ zs ++ ws ++ vs)
          (FExt.trans hF2 (FExt.trans hF3 (FExt.trans hF4 hF5)))
          (hG2.trans (hG3.trans (hG4.trans hG5))) hOrd5
          (by simpa only [Array.append_assoc] using hSide)
        simpa only [Array.append_assoc] using h

end Rel.Lang.Plan
