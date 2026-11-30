module

public import Rel.Lang.PlanSpecSelect
public import Rel.Lang.PlanSpecDiv

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `injB` builds `Tab.inl`/`Tab.inr` (PLAN-THM-E14-b)

`injB A B s n X` is `canonT` of the table `⟨n, X, V⟩`, `V` the sum column; `Tab.inl`/`Tab.inr` are `canon` of the same
table. The pre-canon table `P` is not named by the statement, so the kernel facts `canonT_builds` asks of it are one
premise on every `P` whose `canon` is the model's answer (`CanPre P`). -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel

/-- **`injB … true` in a band sum builds `Tab.inr`**: the `inr` side of `1 + t` is `Y` as it is (`Vals.optInr`), so the
    value columns are `X`'s, renamed (`repath`); `kk` continues with a table of the answer's shape holding `R`. -/
theorem injB_inr_band_builds {A B : Obj} {t : QAtomicType} (hb : Obj.band A B = some t) {n : Nat} {nv : USize}
    {Y : Vals B nv} {R : Tab B (.sum A B)} {X : Cols} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hR : Tab.inr (A := A) Y = .ok R) (hX : ColsOf B X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Y.regVals)
    (hcan : ∀ P : Tab B (.sum A B), Tab.inr (A := A) Y = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → ColsOf B U.key → ColsOf (.sum A B) U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (injB A B true n X >>= kk) rs out := by
  obtain ⟨rfl, rfl⟩ := Obj.band_some hb
  have hinr : Tab.inr (A := .one) Y = Tab.canon ⟨nv, Y, ValsB.ofOpt hb (Vals.optInr hb Y)⟩ := by
    unfold Tab.inr
    split
    · rename_i t' h'
      have : t' = t := by rw [hb] at h'; cases h'; rfl
      subst this
      rfl
    · rename_i h'; rw [hb] at h'; cases h'
  have hc : Tab.canon (⟨nv, Y, ValsB.ofOpt hb (Vals.optInr hb Y)⟩ : Tab (.atom t) (.sum .one (.atom t))) = .ok R := by
    rw [← hinr]; exact hR
  obtain ⟨z, hz, hsc⟩ := hcan _ hinr
  obtain ⟨X', hrp, hX', hreg⟩ := repath_eq (.atom t) (pre := "") hX
  unfold injB
  simp only [hb, hrp, pure_bind, if_true]
  have hX2 : ColsOf (.sum .one (.atom t)) X' := by simp only [ColsOf, hb]; exact hX'
  have hv : (ValsB.ofOpt (o := false) hb (Vals.optInr hb Y)).regVals = Y.regVals := by
    have he : (Vals.optInr hb Y).enc = ColB.enc (o := false) (t := t) (n := nv) Y := by
      unfold Vals.optInr
      generalize Obj.band_some hb = hh
      obtain ⟨h1, h2⟩ := hh
      rfl
    simp [ValsB.regVals, ValsB.view_ofOpt, he]
  refine canonT_builds (R := (⟨nv, Y, ValsB.ofOpt hb (Vals.optInr hb Y)⟩ : Tab (.atom t) (.sum .one (.atom t))))
    (R' := R) (T := ⟨n, X, X'⟩) h63 hX hX2 ?_ hc hz hsc hfo ?_
  · simp only [TabB.regs, Cols.regs_append, hreg, List.mapM_cons, hn, List.mapM_append, hx, hv]
    rfl
  · intro fg2 U ys he hf ho hsk hsv hr
    exact hkk fg2 U ys he hf ho (ColsOf.shape _ hX hsk) (ColsOf.shape _ hX2 hsv) hr

end Rel.Lang.Plan
