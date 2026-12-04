module

public import Rel.Lang.PlanSpecLam
public import Rel.Lang.PlanSound

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`thenB` builds `Tv.comp Uv`** where `u` builds `um` on the nubbed value side `Vals.nub Tv.val = .ok ⟨mv, Vv⟩`:
    `nubB_builds`, `huB`, and `compWithB_builds` (`packT_tabSpecWF`). -/
theorem thenB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B C : Obj}
    {Tv : Tab A B} {mv : USize} {Vv : Vals B mv} {Uv : Tab B C} {res : Tab A C}
    {T : TabB} {u : Nat → Cols → Bld TabB} {um : Vals B mv → Except String (Tab B C)}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hTk : ColsOf A T.key) (hTv : ColsOf B T.val) (hT : TabHolds T Tv rs) (wT : Tv.WF)
    (hnub : Vals.nub Tv.val = .ok ⟨mv, Vv⟩) (hu : um Vv = .ok Uv) (wU : Uv.WF)
    (hcomp : Tv.comp Uv = .ok res)
    (huB : ∀ {m : Nat} {V : Cols} {fg0 : Array Fun × Array Fun} {rs0 : Array Val}
      {k0 : TabB → Bld (Array Nat)} {o0 : Array Val},
      ColsOf B V → rs0[m]? = some (.size mv) →
      (Cols.regs V).mapM (fun i => rs0[i]?) = some Vv.regVals → Ordered fg0.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg0.1 ++ e) →
        GExt I fg0 fg2 → Ordered fg2.1 → ColsOf B W.key → ColsOf C W.val →
        TabHolds W Uv (rs0 ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (k0 W) (rs0 ++ ys) o0) →
      ∃ fg', Builds abiOf I fg0 fg' (u m V >>= k0) rs0 o0)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val →
      TabHolds W res (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (thenB T u >>= kk) rs out := by
  unfold thenB compB
  simp only [bind_assoc]
  obtain ⟨hn, -, hTv_regs⟩ := TabHolds.parts hTk hT
  obtain ⟨z, hz, hzs⟩ := zMax_ok Tv.n
  refine nubB_builds B h63 hTv hTv_regs hn hnub hz
    (fun es vs p k g f _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) hfo ?_
  intro fg1 m1 V1 ys1 he1 hf1 ho1 hsh1 hV1
  obtain ⟨hm1, hV1'⟩ := mapM_get_cons hV1
  refine huB (ColsOf.shape B hTv hsh1) hm1 hV1' ho1 ?_
  intro fg2 W ys2 he2 hf2 ho2 hWk hWv hW
  have hT_ext : TabHolds T Tv ((rs ++ ys1) ++ ys2) := mapM_extends (fun h => get_app (get_app h)) hT
  refine compWithB_builds hc h63 A B C (bound := Tab.blockRows) (packT_tabSpecWF h63) wT wU
    hTk hTv hWk hWv hT_ext hW (Tab.compWith_eq_from hcomp wT wU) ho2 ?_
  intro fg3 W3 ys3 he3 hf3 ho3 hW3k hW3v hW3
  have htot := hkk fg3 W3 (ys1 ++ ys2 ++ ys3)
    (FExt.trans he1 (FExt.trans he2 he3)) (hf1.trans (hf2.trans hf3)) ho3
    (ColsOf.shape A hTk hW3k) (ColsOf.shape C hWv hW3v)
    (by simpa [Array.append_assoc] using hW3)
  simpa [Array.append_assoc] using htot

end Rel.Lang.Plan
