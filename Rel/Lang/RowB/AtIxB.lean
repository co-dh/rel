module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF
public import Rel.Lang.RowB.AtIxBody

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

-- Upstream definitions & theorem from piece 14-atIxBody

/-- **`atIxB` builds `Tab.atIx`**: wraps `atIxBody_builds` in `funV1_builds` with `Grows` and `Typed`. -/
theorem atIxB_builds {B : Obj} {nv : USize} {X : Vals (.prod (.arr B) .long) nv}
    {u : Tab (.prod (.arr B) .long) B} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun}
    {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hu : Tab.atIx X = .ok u)
    (hcs : ColsOf (.prod (.arr B) .long) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.prod (.arr B) .long) U.key → ColsOf B U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (atIxB B n cs >>= kk) rs out := by
  change ∃ fg', Builds abiOf I fg fg' (funV n cs [] (fun n X _ => atIxBody B n X) >>= kk) rs out
  refine funV1_builds (P := fun U => ColsOf (.prod (.arr B) .long) U.key ∧ ColsOf B U.val)
    (o := (Val.size u.n :: (u.key.regVals ++ u.val.regVals)).toArray) hx hn hfo ?_ ?_ ?_ ?_ ?_ ?_
  · intro n X Ts
    unfold atIxBody
    refine Grows.bind (?_ : Grows I (arrCol "at" (X.take 1))) fun a => ?_
    · unfold arrCol; split
      · exact Grows.pure _
      · exact Grows.throw _
    · obtain ⟨m, lo, hi, f⟩ := a
      dsimp only
      refine (Grows.col1 _).bind fun k => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
        (Grows.guard _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.whereB _ _).bind fun ⟨M, sel⟩ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ =>
        (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
        (Grows.repath _ _ _).bind fun _ => Grows.canonT _
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk u.key
    have h2 := ColsOf.regs_length hv u.val
    simp [TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' hs hr
    have hcs' := ColsOf.shape _ hcs hs
    obtain ⟨c1, c2, hcs'_eq, hc1, hc2⟩ := hcs'
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := hc1
    obtain ⟨pk', k', rfl⟩ := hc2
    rw [hcs'_eq] at hr ⊢
    have hge : AllGe rs.size (Cols.regs ([Col.arr p' m' lo' hi' f'] ++ [Col.atom pk' .i64 k'])) := fun a h => by
      rw [hr, List.mem_range'_1] at h; omega
    have gm : rs.size ≤ m' := hge _ (by simp [Cols.regs, Col.regs])
    have glo : rs.size ≤ lo' := hge _ (by simp [Cols.regs, Col.regs])
    have ghi : rs.size ≤ hi' := hge _ (by simp [Cols.regs, Col.regs])
    have gf : AllGe rs.size (Cols.regs f') := fun a h => hge a (by simp [Cols.regs, Col.regs, h])
    have gk : AllGe rs.size (Cols.regs [Col.atom pk' .i64 k']) := fun a h => by
      simp only [Cols.regs, Col.regs, List.append_nil, List.mem_singleton] at h
      subst h
      exact hge _ (by simp [Cols.regs_append, Cols.regs, Col.regs])
    unfold atIxBody
    simp only [List.take_left' (by simp : [Col.arr p' m' lo' hi' f'].length = 1),
      List.drop_left' (by simp : [Col.arr p' m' lo' hi' f'].length = 1), arrCol, pure_bind]
    refine (Typed.col1 gk).bind fun kr hkr => ?_
    refine (Typed.lit _).bind fun _ _ => ?_
    refine (Typed.call1 (fun a ha => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact gm
      · assumption)).bind fun _ _ => ?_
    refine (Typed.guard ‹_› (fun a ha => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; exact gm)).bind fun _ _ => ?_
    refine (Typed.mapB (Nat.le_refl _) ghi glo).bind fun w hw => ?_
    refine (Typed.mapB (Nat.le_refl _) hkr hw).bind fun lt hlt => ?_
    refine (Typed.mapB (Nat.le_refl _) hkr hkr).bind fun le0 hle0 => ?_
    refine (Typed.mapB (Nat.le_refl _) hlt hle0).bind fun c hc => ?_
    refine (Typed.whereB (Nat.le_refl _) hc).bind fun ⟨M, sel⟩ ⟨hM, hsel⟩ => ?_
    dsimp only
    refine (Typed.mapB (Nat.le_refl _) glo hkr).bind fun add hadd => ?_
    refine Typed.gatherB.bind fun ix hix => ?_
    refine (Typed.gatherCols hM _ _ (Nat.le_refl _) hge).bind fun kc hkc => ?_
    refine (Typed.gatherCols hM _ _ gm gf).bind fun vc hvc => ?_
    refine (Typed.repath _ _ _ hvc).bind fun vc' hvc' => ?_
    refine (Typed.canonT _ (fun a h => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hM
    · exact hkc a h
    · exact hvc' a h
  · intro cs' hs hr
    have hcs' := ColsOf.shape _ hcs hs
    have hlx := ColsOf.regs_length hcs X
    let pv : Array Val := (Val.size nv :: ValsB.regVals X).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs cs').mapM (fun i => (rs ++ pv)[i]?) = some X.regVals := by
      have := mapM_range_append (rs.push (.size nv)) X.regVals
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++ X.regVals.toArray = rs ++ pv by simp [pv]] at this
    refine atIxBody_builds h63 hu hcs' hn' hxr hfo ?_
    intro fg2 U ys he hf ho hk hv hrU
    refine ⟨fg2, Builds.answerRegs ⟨hk, hv⟩ (tabsRegs_eq _) fun _ => reads_of ?_⟩
    simpa [TabHolds, tabVals, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hrU
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by unfold TabHolds tabVals; simpa using hr)

end Rel.Lang.Plan
