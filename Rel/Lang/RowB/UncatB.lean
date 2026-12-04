module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.Lang.RowB.UncatBody

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

-- Upstream definition & theorem from piece 17-uncatBody

private theorem grows_uncatBoundB (n m : Nat) : Grows I (Plan.uncatBoundB n m) := by
  unfold Plan.uncatBoundB
  repeat' first
    | with_reducible exact Grows.pure _ | with_reducible exact Grows.lit _ | with_reducible exact Grows.call1 _ _
    | with_reducible exact Grows.guard _ _ _ | (with_reducible refine Grows.bind ?_ (fun _ => ?_))
    | refine Grows.andB ?_ | refine Grows.ite1 ?_ ?_ | dsimp only

private theorem typed_uncatBoundB {lv n m : Nat} (hn : lv ≤ n) (hm : lv ≤ m) :
    Typed lv (fun _ => True) (Plan.uncatBoundB n m) := by
  unfold Plan.uncatBoundB
  repeat' first
    | exact Typed.lit _ | refine Typed.call1 ?_ | refine Typed.pure ?_ | (with_reducible apply Typed.bind (hf := fun _ _ => ?_))
    | refine Typed.andB ?_ ?_ | refine Typed.ite1 ?_ ?_ ?_ | dsimp only
  all_goals first
    | assumption
    | (intro a ha; simp at ha; omega)
    | exact Typed.guard (by assumption) (by intro a ha; simp at ha; omega)

/-- **`uncatB` builds `Tab.uncat`**: wraps `uncatBody_builds` in `funV1_builds` with `Grows` and `Typed`. -/
theorem uncatB_builds {B : Obj} {nv : USize} {X : Vals (.arr B) nv}
    {u : Tab (.arr B) (.prod (.arr B) (.arr B))} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun}
    {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hu : Tab.uncat X = .ok u)
    (hwf : Vals.WF X) (hcs : ColsOf (.arr B) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) U.key → ColsOf (.prod (.arr B) (.arr B)) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (uncatB B n cs >>= kk) rs out := by
  obtain ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ := id hcs
  have key : ∀ cs', Cols.shape cs' = Cols.shape [Col.arr p mR loR hiR fcs] →
      ∃ p' m' lo' hi' f', cs' = [.arr p' m' lo' hi' f'] ∧ ColsOf B f' := fun cs' hs => by
    obtain ⟨p', m', lo', hi', f', h, hf'⟩ := ColsOf.shape (.arr B) ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ hs
    exact ⟨p', m', lo', hi', f', h, hf'⟩
  change ∃ fg', Builds abiOf I fg fg' (funV n [Col.arr p mR loR hiR fcs] [] (fun n X _ => uncatBody B n X) >>= kk) rs out
  refine funV1_builds (P := fun U => ColsOf (.arr B) U.key ∧ ColsOf (.prod (.arr B) (.arr B)) U.val)
    (o := (Val.size u.n :: (u.key.regVals ++ u.val.regVals)).toArray) hx hn hfo ?_ ?_ ?_ ?_ ?_ ?_
  · intro n X Ts
    unfold uncatBody
    refine Grows.bind (?_ : Grows I (arrCol "uncat" X)) fun a => ?_
    · unfold arrCol; split
      · exact Grows.pure _
      · exact Grows.throw _
    · obtain ⟨m, lo, hi, f⟩ := a
      dsimp only
      refine (grows_uncatBoundB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.expandB _ _).bind fun ⟨T, G, u⟩ => (Grows.gatherB _ _ _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
        (Grows.repath _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ =>
        (Grows.repath _ _ _).bind fun _ => Grows.canonT _
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk u.key
    have h2 := ColsOf.regs_length hv u.val
    simp [TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' hs hr
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := key cs' hs
    have hge : AllGe rs.size (Cols.regs [Col.arr p' m' lo' hi' f']) := fun a h => by
      rw [hr, List.mem_range'_1] at h; omega
    have gm : rs.size ≤ m' := hge _ (by simp [Cols.regs, Col.regs])
    have glo : rs.size ≤ lo' := hge _ (by simp [Cols.regs, Col.regs])
    have ghi : rs.size ≤ hi' := hge _ (by simp [Cols.regs, Col.regs])
    have gf : AllGe rs.size (Cols.regs f') := fun a h => hge a (by simp [Cols.regs, Col.regs, h])
    unfold uncatBody
    simp only [arrCol, pure_bind]
    refine (typed_uncatBoundB (Nat.le_refl _) gm).bind fun _ _ => ?_
    refine (Typed.mapB (Nat.le_refl _) ghi glo).bind fun w1 hw1 => ?_
    refine Typed.wordsB.bind fun w2 hw2 => ?_
    refine (Typed.mapB (Nat.le_refl _) hw1 hw2).bind fun w3 hw3 => ?_
    refine (Typed.expandB (Nat.le_refl _) hw3).bind fun ⟨T, G, u0⟩ ⟨hT, hG, hu0⟩ => ?_
    dsimp only
    refine Typed.gatherB.bind fun sG hsG => ?_
    refine (Typed.mapB hT hsG hu0).bind fun mid hmid => ?_
    refine (Typed.gatherCols hT _ _ (Nat.le_refl _) hge).bind fun kc hkc => ?_
    refine (Typed.repath _ _ _ gf).bind fun r1 hr1 => ?_
    refine Typed.gatherB.bind fun hiG hhiG => ?_
    refine (Typed.repath _ _ _ gf).bind fun r2 hr2 => ?_
    refine (Typed.canonT _ (fun a h => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, Cols.regs, Col.regs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, or_assoc] at h
    rcases h with rfl | h | rfl | rfl | rfl | h | rfl | rfl | rfl | h
    · exact hT
    · exact hkc a h
    · exact gm
    · exact hsG
    · exact hmid
    · exact hr1 a h
    · exact gm
    · exact hmid
    · exact hhiG
    · exact hr2 a h
  · intro cs' hs hr
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := key cs' hs
    have hX' : ColsOf (.arr B) [Col.arr p' m' lo' hi' f'] := ⟨p', m', lo', hi', f', rfl, hf'⟩
    have hlx := ColsOf.regs_length (A := .arr B) hcs X
    let pv : Array Val := (Val.size nv :: ValsB.regVals X).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs [Col.arr p' m' lo' hi' f']).mapM (fun i => (rs ++ pv)[i]?) = some X.regVals := by
      have := mapM_range_append (rs.push (.size nv)) X.regVals
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++ X.regVals.toArray = rs ++ pv by simp [pv]] at this
    refine uncatBody_builds h63 hu hwf hX' hn' hxr hfo ?_
    intro fg2 U ys he hf ho hk hv hrU
    refine ⟨fg2, Builds.answerRegs ⟨hk, hv⟩ (tabsRegs_eq _) fun _ => reads_of ?_⟩
    simpa [TabHolds, tabVals, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hrU
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by unfold TabHolds tabVals; simpa using hr)

end Rel.Lang.Plan
