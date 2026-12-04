module

public import Rel.Lang.PlanSpecLam
public import Rel.RepWF

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- Model twin of the `unelems` arm (`EmitC.lean:2222`), using `Tab.lam X M` (matching `lamB`'s `canonT`
    before `lamOf`) instead of `Tab.setify X` (`Tab.lamOf X M`); identical `WF` and `Holds`. -/
def tabUnelems {B : Obj} {n : USize} (X : Vals (.arr B) n) : Except String (Tab (.arr B) (.set B)) := do
  let M ← Tab.mem X
  let L ← Tab.lam X M
  let D ← Tab.idU X
  match ← L.inter D with
  | ⟨n, k, ⟨m, lo, hi, f⟩⟩ => pure ⟨n, k, ⟨m, lo, hi, f⟩⟩

/-- **`unelems` arm builds `tabUnelems`**: `memB_builds`, `lamB_builds_of`, `coreflB_builds`,
    and `interB_builds` (`SelectSpec`). -/
theorem unelems_builds (hT : TagOff) (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {B : Obj} {nv : USize} {X : Vals (.arr B) nv} {u : Tab (.arr B) (.set B)}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hu : tabUnelems X = .ok u) (hwf : Vals.WF X)
    (hcs : ColsOf (.arr B) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) U.key → ColsOf (.set B) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg'
      ((do interB (← lamB B n cs (← memB B n cs)) (← coreflB n cs)) >>= kk) rs out := by
  simp only [tabUnelems, Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu; · cases hu
  rename_i M hM
  split at hu; · cases hu
  rename_i L hL
  split at hu; · cases hu
  rename_i D hD
  split at hu; · cases hu
  rename_i I0 hI0
  obtain ⟨ni, ki, vi⟩ := I0
  obtain ⟨mi, loi, hii, fi⟩ := vi
  cases hu
  obtain ⟨rc, hrc, hlam⟩ := Except.bind_eq_ok'.1 hL
  simp only [bind_assoc]
  refine memB_builds h63 hM hcs hn hx hwf (fun _ _ => canOK_total _) hfo ?_
  intro fg1 Mb ys1 he1 hf1 ho1 hMk hMv hrM
  have hE1 : Extends rs (rs ++ ys1) := fun h => get_app h
  refine lamB_builds_of hc h63 hcs hMk hMv hlam (hE1 hn) (mapM_extends hE1 hx) hrM hrc ho1 ?_
  intro fg2 Lb ys2 he2 hf2 ho2 hLk hLv hrL
  have hE2 : Extends (rs ++ ys1) ((rs ++ ys1) ++ ys2) := fun h => get_app h
  simp only [Tab.idU, Tab.dom, Functor.map, Except.map] at hD
  split at hD; · cases hD
  rename_i dv hdv
  obtain ⟨mD, vD⟩ := dv
  cases hD
  obtain ⟨z, hz, hzs⟩ := zMax_ok nv
  refine coreflB_builds (.arr B) h63 hcs (mapM_extends (fun h => hE2 (hE1 h)) hx) (hE2 (hE1 hn)) hdv hz
    (fun es vs p k g f _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) ho2 ?_
  intro fg3 Db ys3 he3 hf3 ho3 hDbk hDbv hrD
  have hE3 : Extends ((rs ++ ys1) ++ ys2) (((rs ++ ys1) ++ ys2) ++ ys3) := fun h => get_app h
  have hDk : ColsOf (.arr B) Db.key := ColsOf.shape _ hcs hDbk
  have hDv : ColsOf (.arr B) Db.val := ColsOf.shape _ hcs hDbv
  refine interB_builds hT h63 (.arr B) (.arr B) hLk hLv hDk hDv (mapM_extends hE3 hrL) hrD hI0
    (fun C _ _ => (zMax_ok C.n).imp fun _ h => h.1)
    (fun C _ es vs p k g f z _ hz _ _ hks => by
      obtain ⟨z', hz', hr⟩ := zMax_ok C.n
      obtain rfl := Except.ok.inj (hz.symm.trans hz')
      exact hr g (kseen_g hks).1 (kseen_g hks).2)
    (fun m mn mx bits K sel hk hf hw => by
      obtain ⟨hs, hv⟩ := colMap_get hk
      refine whereCol_agree hs (colMap_closed (op := .lt) (by lockstep) hk).2.2 (fun i hi => ?_) hw
      obtain ⟨v, hv, hi'⟩ := hv i hi
      rcases (hf i hi).1 with h1 | h1 <;> rcases (hf i hi).2 with h | h <;>
        simp only [Rel.Kernel.Op.eval, h1, h, Except.ok.injEq] at hv <;> subst hv <;> simp [hi'] <;> decide) ho3 ?_
  intro fg4 W ys4 he4 hf4 ho4 hWks hWvs hrW
  have hWk : ColsOf (.arr B) W.key := ColsOf.shape _ hLk hWks
  have hWv_arr : ColsOf (.arr B) W.val := ColsOf.shape _ hLv hWvs
  have hWv : ColsOf (.set B) W.val := by
    obtain ⟨p, mR, loR, hiR, fcs, h, hfc⟩ := hWv_arr
    exact ⟨p, mR, loR, hiR, fcs, h, hfc⟩
  have htot := hkk fg4 W (ys1 ++ ys2 ++ ys3 ++ ys4)
    (FExt.trans he1 (FExt.trans he2 (FExt.trans he3 he4)))
    (hf1.trans (hf2.trans (hf3.trans hf4))) ho4 hWk hWv
    (by unfold TabHolds tabVals; simpa [Array.append_assoc] using hrW)
  simpa [Array.append_assoc] using htot

end Rel.Lang.Plan
