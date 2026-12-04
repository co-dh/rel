module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`toNonEmptyB` builds `Tab.toNonEmpty`**: `funV1_builds` over the one array column `cs`,
    guard `m < 2^63`, `mapB .lt n lo hi`, `whereB`, `gatherCols`, answered as both key (`.arr B`) and
    value (`.nonEmpty B`). -/
theorem toNonEmptyB_builds {B : Obj} {nv : USize} {X : Vals (.arr B) nv}
    {u : Tab (.arr B) (.nonEmpty B)} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun}
    {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hu : Tab.toNonEmpty X = .ok u)
    (hcs : ColsOf (.arr B) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) U.key → ColsOf (.nonEmpty B) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (toNonEmptyB n cs >>= kk) rs out := by
  obtain ⟨m, lo, hi, f⟩ := X
  dsimp only [Tab.toNonEmpty] at hu
  split at hu; · cases hu
  rename_i hb
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu; · cases hu
  rename_i lt hlt
  split at hu; · cases hu
  rename_i ex hwh
  obtain ⟨k, sel⟩ := ex
  dsimp only at hu
  split at hu; · cases hu
  rename_i yg hyg
  obtain ⟨m', lo', hi', f'⟩ := yg
  obtain ⟨fk, hfk⟩ := colMap_kscan hlt
  have hW := ltMask_agree lo hi hlt hwh
  obtain ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ := id hcs
  have heq : u = ⟨k, ⟨m', lo', hi', f'⟩, ⟨m', lo', hi', f'⟩⟩ := (Except.ok.inj hu).symm
  subst heq
  have key : ∀ cs', Cols.shape cs' = Cols.shape [Col.arr p mR loR hiR fcs] →
      ∃ p' m' lo' hi' f', cs' = [.arr p' m' lo' hi' f'] ∧ ColsOf B f' := fun cs' hs => by
    obtain ⟨p', m', lo', hi', f', h, hf'⟩ := ColsOf.shape (.arr B) ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ hs
    exact ⟨p', m', lo', hi', f', h, hf'⟩
  have hm63 : m < (2 ^ 63 : USize) := by
    change m.toNat < (2 ^ 63 : USize).toNat
    rw [h63]; omega
  unfold toNonEmptyB
  refine funV1_builds (P := fun U => ColsOf (.arr B) U.key ∧ ColsOf (.nonEmpty B) U.val)
    (o := (tabVals (⟨k, ⟨m', lo', hi', f'⟩, ⟨m', lo', hi', f'⟩⟩ : Tab (.arr B) (.nonEmpty B))).toArray) hx hn hfo ?_ ?_ ?_ ?_ ?_ ?_
  · intro n X Ts
    refine Grows.bind (?_ : Grows I (arrCol "toNonEmpty" X)) fun a => ?_
    · unfold arrCol; split
      · exact Grows.pure _
      · exact Grows.throw _
    · obtain ⟨m, lo, hi, f⟩ := a
      dsimp only
      refine (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.guard _ _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.whereB _ _).bind fun ⟨k, sel⟩ =>
        (Grows.gatherCols _ _ _ _).bind fun _ => Grows.pure _
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk ⟨m', lo', hi', f'⟩
    have h2 := ColsOf.regs_length hv (⟨m', lo', hi', f'⟩ : Vals (.nonEmpty B) k)
    simp [TabB.regs, Cols.regs_append, tabVals] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' hs hr
    obtain ⟨p', m1, lo1, hi1, f1, rfl, hf1⟩ := key cs' hs
    have hge : AllGe rs.size (Cols.regs [Col.arr p' m1 lo1 hi1 f1]) := fun a h => by
      rw [hr, List.mem_range'_1] at h; omega
    have gm : rs.size ≤ m1 := hge _ (by simp [Cols.regs, Col.regs])
    have glo : rs.size ≤ lo1 := hge _ (by simp [Cols.regs, Col.regs])
    have ghi : rs.size ≤ hi1 := hge _ (by simp [Cols.regs, Col.regs])
    simp only [arrCol, pure_bind]
    refine (Typed.lit _).bind fun _ _ => ?_
    refine (Typed.call1 (fun a ha => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact gm
      · assumption)).bind fun _ _ => ?_
    refine (Typed.guard ‹_› (fun a ha => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; exact gm)).bind fun _ _ => ?_
    refine (Typed.mapB (Nat.le_refl _) glo ghi).bind fun mk hmk => ?_
    refine (Typed.whereB (Nat.le_refl _) hmk).bind fun ⟨kr, selr⟩ ⟨hkr, hselr⟩ => ?_
    dsimp only
    refine (Typed.gatherCols hkr _ _ (Nat.le_refl _) hge).bind fun Y hY => ?_
    exact Typed.pure trivial
  · intro cs' hs hr
    obtain ⟨p', m1, lo1, hi1, f1, rfl, hf1⟩ := key cs' hs
    have hX' : ColsOf (.arr B) [Col.arr p' m1 lo1 hi1 f1] := ⟨p', m1, lo1, hi1, f1, rfl, hf1⟩
    have hlx := ColsOf.regs_length (A := .arr B) hcs (o := false) (n := nv) ⟨m, (lo, hi, f)⟩
    let pv : Array Val := (Val.size nv :: ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs [Col.arr p' m1 lo1 hi1 f1]).mapM (fun i => (rs ++ pv)[i]?) =
        some (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩) := by
      have := mapM_range_append (rs.push (.size nv)) (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩)
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++
        (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray = rs ++ pv by simp [pv]] at this
    have hxc : (m1 :: lo1 :: hi1 :: Cols.regs f1).mapM (fun i => (rs ++ pv)[i]?) =
        some (Val.size m :: Reg.put lo.enc :: Reg.put hi.enc :: ValsB.regVals f) := by
      simpa [Cols.regs, Col.regs, ValsB.regVals] using hxr
    obtain ⟨ha, hr1⟩ := mapM_get_cons hxc
    obtain ⟨hlo0, hr2⟩ := mapM_get_cons hr1
    obtain ⟨hhi0, _⟩ := mapM_get_cons hr2
    simp only [arrCol, pure_bind, bind_assoc]
    refine Builds.litF fun cR R1 hc1 mR1 => ?_
    up mR1 [hn' ha hlo0 hhi0]
    have hx1 := mapM_extends mR1 hxr
    refine Builds.bind1F (Free.call1 _ _) (Builds.call1 (vs := #[.size m, .size (2 ^ 63)]) (v := .bit true)
      (by abiK) (by rop) (by rw [List.mapM_toArray]; simp [reg, ha, hc1]; rfl)
      (by simp [arg]; exact out_decLt hm63) rfl
      (Builds.pure (out := #[.bit true]) fun who => by simp [reg]; rfl)) fun gc R2 hgc mR2 => ?_
    up mR2 [hn' ha hlo0 hhi0]
    replace hx1 := mapM_extends mR2 hx1
    refine Builds.guardE hgc ?_
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn' hlo0 (enc_get_put _) hhi0 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfk) fun mk R3 hmk mR3 => ?_
    up mR3 [hn' ha hlo0 hhi0]
    replace hx1 := mapM_extends mR3 hx1
    obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f1, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
      hrt⟩ := hW
    refine Builds.bind2F (Free.whereB _ _) (whereB_builds hn' (by simp [hmk, enc_get_put]) hz2 hp2 hf2 hK2 hix2 hs2
      hzr hone2 hcut hg2 hrt) fun kr sr R4 hk4 hsr4 mR4 => ?_
    up mR4 [hn' ha hlo0 hhi0]
    replace hx1 := mapM_extends mR4 hx1
    refine gatherCols_builds (.arr B) hX' hx1 hk4 hsr4 hn' hyg hfo ?_
    intro fg2 Y ys he hf ho hsh hreg
    have hE : Extends R4 (R4 ++ ys) := fun h => get_app h
    have hk4' := hE hk4
    have hY_arr : ColsOf (.arr B) Y := ColsOf.shape _ hX' hsh
    have hY_ne : ColsOf (.nonEmpty B) Y := by
      obtain ⟨pY, mY, loY, hiY, fY, rfl, hfY⟩ := hY_arr
      exact ⟨pY, mY, loY, hiY, fY, rfl, hfY⟩
    refine ⟨fg2, Builds.answerRegs ⟨hY_arr, hY_ne⟩ (tabsRegs_eq _) fun _ => reads_of ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TabB.regs, Cols.regs_append]
    exact omapM_cons.mpr ⟨_, _, hk4', by rw [List.mapM_append, hreg]; rfl, rfl⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by unfold TabHolds tabVals; simpa using hr)

end Rel.Lang.Plan
