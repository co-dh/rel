module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast
public import Rel.Lang.RowB.FailAtB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`succOpB` builds `Tab.succOp`** on `i64` values: overflow check via `failAtB`, then `Tab.succCol`
    (`colMap .first ... [(.ne, nulWord)]` then `mapB .add`). -/
theorem succOpB_builds {nv : USize} {X : Vals (.atom .i64) nv} {u : Tab (.atom .i64) (.atom .i64)}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hu : Tab.succOp (A := .atom .i64) (B := .atom .i64) X = .ok u)
    (hcs : ColsOf (.atom .i64) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.atom .i64) U.key → ColsOf (.atom .i64) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (succOpB (.atom .i64) (.atom .i64) n cs >>= kk) rs out := by
  simp only [Tab.succOp, Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu; · cases hu
  rename_i s hs
  split at hu; · cases hu
  rename_i fl hfl
  split at hu; · cases hu
  rename_i hfail
  cases hu
  obtain ⟨p, e, rfl⟩ := hcs
  have he : rs[e]? = some (Reg.put X.enc) := by
    simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
    exact (mapM_get_cons hx).1
  unfold succOpB
  simp only [col1, pure_bind, bind_assoc]
  have ⟨fk0, hfk0⟩ := colMap_kscan hfl
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds hn he (enc_get_put _) he (enc_get_put _) (by rop) (qtype_get_put _) (qtype_get_put _)
      (by rop) (by rop) hfk0) fun rfl1 R1 hrfl1 hE1 => ?_
  obtain ⟨sel, hwhere⟩ : ∃ sel, whereCol nv fl = .ok (0, sel) := by
    dsimp only [Tab.failAt] at hfail
    unfold Tab.keep at hfail
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hfail
    split at hfail; · cases hfail
    rename_i T0 hT0
    have hT0n : T0.n.toNat = 0 := by
      have hnot : ¬(0 < T0.n.toNat) := by
        intro hpos
        simp [hpos] at hfail
      exact Nat.eq_zero_of_not_pos hnot
    split at hT0; · cases hT0
    rename_i M0 hM0
    split at hT0; · cases hT0
    rename_i x0 hx0
    split at hT0; · cases hT0
    rename_i y0 hy0
    cases hT0
    have hM0f : M0.fst = 0 := by
      apply USize.toNat_inj.1
      simpa using hT0n
    have hPair : M0 = (0, M0.snd) := Prod.ext (by exact hM0f) rfl
    exact ⟨M0.snd, hM0.trans (congrArg Except.ok hPair)⟩
  have hW : WhereAgree nv 0 fl sel := by
    obtain ⟨hsz, hv⟩ := colMap_post hfl
    refine whereCol_agree hsz (colMap_closed (op := .first) (by lockstep) hfl).2.2 (fun i hi => ?_) hwhere
    have h := hv i hi
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at h
    rw [← h]
    cases (9223372036854775807 : UInt64) == ((X.enc.raw .i64 nv)[i]?.getD 0) <;>
      simp [Rel.Kernel.Op.w]
  refine failAtB_builds (hE1 hn) hrfl1 hwhere hW fun R2 hE2 => ?_
  have hE : Extends rs R2 := fun h => hE2 (hE1 h)
  unfold Tab.succCol at hs
  obtain ⟨ne, hne, hadd⟩ := Except.bind_eq_ok'.1 hs
  obtain ⟨fne, kNe⟩ := colMap_kscan hne
  obtain ⟨fadd, kAdd⟩ := colMap_kscan (colArr_ok hadd)
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds (hE hn) (hE he) (enc_get_put _) (hE he) (enc_get_put _) (by rop)
      (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) kNe) fun rne R3 hrne hE3 => ?_
  refine Builds.bind1E (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds (hE3 (hE hn)) (hE3 (hE he)) (enc_get_put _) hrne (enc_get_put _) (by rop)
      (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) kAdd) fun r ys hr => ?_
  obtain ⟨ys0, rfl⟩ := hE1.exists_app
  obtain ⟨ys1, rfl⟩ := hE2.exists_app
  obtain ⟨ys2, rfl⟩ := hE3.exists_app
  simp only [Array.append_assoc] at hr ⊢
  refine hkk fg _ _ ⟨#[], rfl⟩ (GExt.refl fg) hfo ⟨p, e, rfl⟩ ⟨"", r, rfl⟩ ?_
  have hn' := get_app (xs := ys0 ++ (ys1 ++ (ys2 ++ ys))) hn
  have he' := get_app (xs := ys0 ++ (ys1 ++ (ys2 ++ ys))) he
  simp [TabHolds, tabVals, TabB.regs, Cols.regs, Col.regs, ValsB.regVals, ColB.enc, hn', he', hr]

end Rel.Lang.Plan
