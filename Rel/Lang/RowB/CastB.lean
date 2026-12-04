module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast
public import Rel.RepWFOps

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`castB` builds `Tab.cast`** on atom values: `mapB (.cast s t)`, `wordsB n nulWord`, `mapB .ne`,
    and `keepB`. -/
theorem castB_builds {s t : QAtomicType} {nv : USize} {X : Vals (.atom s) nv}
    {u : Tab (.atom s) (.atom t)} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hu : Tab.cast (A := .atom s) (B := .atom t) X = .ok u)
    (hcs : ColsOf (.atom s) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.atom s) U.key → ColsOf (.atom t) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (castB (.atom s) (.atom t) n cs >>= kk) rs out := by
  simp only [Tab.cast, Bind.bind, Except.bind] at hu
  split at hu
  · rename_i hok
    split at hu; · cases hu
    rename_i w hw
    split at hu; · cases hu
    rename_i fl hfl
    have hk : Tab.keep (k := .atom s) (v := .atom t) ⟨nv, X, w⟩ fl = .ok u := hu
    obtain ⟨p, e, rfl⟩ := hcs
    have he : rs[e]? = some (Reg.put X.enc) := by
      simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons hx).1
    obtain ⟨md, pk, hc⟩ := colConst_ok nv nulWord
    obtain ⟨fs, hs⟩ := colMap_kscan (colArr_ok hw)
    obtain ⟨o, ho⟩ := colMap_ok (op := .ne) (t := .i64) (by decide)
      (colMap_chain hfl).1 (colConst_get hc).1 (colMap_closed (by lockstep) (colArr_ok hw)).2.2
      (colConst_plain hc).2 (fun _ _ _ => ⟨_, rfl⟩)
    have hEq : o = fl := colMap_const_eq hc ho hfl (by
      intro x y h
      simpa only [Kernel.Op.eval, bne_comm] using h)
    subst o
    obtain ⟨ff, kf⟩ := colMap_kscan ho
    have hW : ∀ K sel, whereCol nv fl = .ok (K, sel) → WhereAgree nv K fl sel := by
      intro K sel hwhere
      obtain ⟨hsz, hv⟩ := colMap_post hfl
      refine whereCol_agree hsz (colMap_closed (by lockstep) hfl).2.2 (fun i hi => ?_) hwhere
      have h := hv i hi
      simp only [Kernel.Op.eval, Except.ok.injEq] at h
      rw [← h]
      cases (nulWord != (w.enc.raw .i64 nv)[i]?.getD 0) <;> simp [Kernel.Op.w]
    unfold castB
    simp only [hok, ↓reduceIte, col1, pure_bind, bind_assoc]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
      (mapB_builds hn he (enc_get_put _) he (enc_get_put _) (by cases s <;> cases t <;> with_unfolding_all rfl)
        (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hs) fun rw R1 hrw hE1 => ?_
    have hc' := hc
    rw [Rel.colConst_eq] at hc'
    refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds (hE1 hn) hc') fun rc R2 hrc hE2 => ?_
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
      (mapB_builds (hE2 (hE1 hn)) (hE2 hrw) (enc_get_put _) hrc (enc_get_put _) (by rop)
        (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil kf) fun rf R3 hrf hE3 => ?_
    refine keepB_builds (a := .atom s) (b := .atom t) (R := ⟨n, [.atom p s e], [.atom "" t rw]⟩)
      ⟨p, e, rfl⟩ ⟨"", rw, rfl⟩ ?_ hrf hk hW hfo ?_
    · simp [TabB.regs, Cols.regs, Col.regs, ValsB.regVals, ColB.enc,
        hE3 (hE2 (hE1 hn)), hE3 (hE2 (hE1 he)), hE3 (hE2 hrw)]
    · intro fg2 U R hE4 hfg hG hOrd hks hvs hholds
      have hE : Extends rs R := fun h => hE4 (hE3 (hE2 (hE1 h)))
      obtain ⟨ys, rfl⟩ := hE.exists_app
      exact hkk fg2 U ys hfg hG hOrd (ColsOf.shape _ ⟨p, e, rfl⟩ hks)
        (ColsOf.shape _ ⟨"", rw, rfl⟩ hvs) hholds
  · cases hu

end Rel.Lang.Plan
