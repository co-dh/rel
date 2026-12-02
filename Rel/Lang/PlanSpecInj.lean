module

public import Rel.Lang.PlanSpecSelect
public import Rel.Lang.PlanSpecDiv
public import Rel.Lang.PlanSpecPackSplit

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `injB` builds `Tab.inl`/`Tab.inr` (PLAN-THM-E14-b)

`injB A B s n X` is `canonT` of the table `⟨n, X, V⟩`, `V` the sum column; `Tab.inl`/`Tab.inr` are `canon` of the same
table. The pre-canon table `P` is not named by the statement, so the kernel facts `canonT_builds` asks of it are one
premise on every `P` whose `canon` is the model's answer (`CanPre P`). -/

namespace Rel.Lang.Plan

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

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
      GExt I fg fg2 → Ordered fg2.1 → ColsOf B U.key → ColsOf (.sum A B) U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (injB A B true n X >>= kk) rs out := by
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

/-- The left band injection as the plan runs it, gathering the single null at every row. -/
def inlBandTable {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t) {n : USize}
    (X : Vals .one n) : Except String (Tab .one (.sum .one (.atom t))) := do
  let seed ← Opt.nuls t 1
  let ix ← colConst n 0
  let z ← Opt.gather n ix seed
  Tab.canon ⟨n, X, ValsB.ofOpt hb z⟩

theorem inlBandTable_wf {t : QAtomicType} {hb : Obj.band .one (.atom t) = some t} {n : USize} {X : Vals .one n}
    {U : Tab .one (.sum .one (.atom t))} (h : inlBandTable hb X = .ok U) : U.WF := by
  unfold inlBandTable at h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  obtain ⟨z, _, h⟩ := except_bind_ok h
  exact Tab.canon_wf h ⟨trivial, by
    simp only [Vals.WF, ValsB.WFOn, ValsB.view_ofOpt, sumWFOf, not_true_eq_false, false_implies, implies_true]⟩

theorem inlBandTable_holds {t : QAtomicType} {hb : Obj.band .one (.atom t) = some t} {n : USize} {X : Vals .one n}
    {U : Tab .one (.sum .one (.atom t))} (h : inlBandTable hb X = .ok U) (a : Obj.one.El)
    (s : (Obj.sum .one (.atom t)).El) : U.Holds a s ↔ (∃ i, X.row i = a) ∧ Core.Rel.inl a s := by
  unfold inlBandTable at h
  obtain ⟨seed, hseed, h⟩ := except_bind_ok h
  obtain ⟨ix, hix, h⟩ := except_bind_ok h
  obtain ⟨z, hz, h⟩ := except_bind_ok h
  rw [Tab.canon_holds h ⟨trivial, by
    simp only [Vals.WF, ValsB.WFOn, ValsB.view_ofOpt, sumWFOf, not_true_eq_false, false_implies, implies_true]⟩]
  have hrow (i : Fin n.toNat) : (ValsB.ofOpt (o := false) hb z).row i = Sum.inl (X.row i) := by
    obtain ⟨j, _, hj⟩ := Opt.gather_row seed hz i
    simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf, hj, Opt.nuls_get hseed j]
    unfold Obj.optEl
    generalize Obj.band_some hb = p
    obtain ⟨p1, p2⟩ := p
    rfl
  simp only [Tab.Holds, Core.Rel.inl, Core.Rel.graph]
  exact ⟨fun ⟨i, hi, hs⟩ => ⟨⟨i, hi⟩, by rw [← hs, hrow]⟩,
    fun ⟨⟨i, hi⟩, hs⟩ => ⟨i, hi, by rw [hrow, ← hs]⟩⟩

private theorem nuls_one_enc {t : QAtomicType} {seed : Opt t 1} (h : Opt.nuls t 1 = .ok seed) :
    seed.enc = wordsFoR #[0] (nulMap #[1]) := by
  have hn : (1 : USize).toNat = 1 := by simp
  have hz : Array.replicate (1 : USize).toNat (0 : UInt64) = #[0] := congrArg (Array.replicate · 0) hn
  have ho : Array.replicate (1 : USize).toNat (1 : UInt64) = #[1] := congrArg (Array.replicate · 1) hn
  unfold Opt.nuls at h
  split at h
  · have he := congrArg Opt.enc (Except.ok.inj h).symm
    change seed.enc = wordsFoR (Array.replicate (1 : USize).toNat 0) (nulMap (Array.replicate (1 : USize).toNat 1)) at he
    simpa only [hz, ho] using he
  · cases h

/-- The left injection into a band sum uses one flagged null per source row. -/
theorem injB_inl_band_builds {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t)
    {n : Nat} {nv : USize} {X : Cols} {x : Vals .one nv} {U : Tab .one (.sum .one (.atom t))}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hU : inlBandTable hb x = .ok U) (hX : ColsOf .one X)
    (hn : rs[n]? = some (.size nv))
    (hcan : ∀ P : Tab .one (.sum .one (.atom t)), CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val),
      (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 → Ordered fg2.1 → ColsOf .one W.key →
      ColsOf (.sum .one (.atom t)) W.val →
      W.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size U.n :: (U.key.regVals ++ U.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (injB .one (.atom t) false n X >>= kk) rs out := by
  obtain rfl : X = [] := hX
  cases x
  unfold inlBandTable at hU
  obtain ⟨seed, hseed, hU⟩ := except_bind_ok hU
  obtain ⟨ix, hx, hU⟩ := except_bind_ok hU
  obtain ⟨z, hz, hU⟩ := except_bind_ok hU
  have henc := nuls_one_enc hseed
  have hg : kgather nv ix 1 seed.enc = .ok z.enc := by
    unfold Opt.gather at hz
    split at hz
    · rename_i o ho
      cases hz
      exact ho
    · cases hz
  rw [henc] at hg
  unfold injB nulsB
  simp only [hb, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds hn ((Rel.colConst_eq _ _).symm ▸ hx)) fun a R1 h1 hE1 => ?_
  refine litE fun j R2 h2 hE2 => litE fun e R3 h3 hE3 => ?_
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 (hE3 (hE2 (hE1 hn))) (hE3 (hE2 h1)) (hE3 h2) h3 hg)
    fun r R4 hr hE4 => ?_
  have ext : Extends rs R4 := fun h => hE4 (hE3 (hE2 (hE1 h)))
  have cv : ColsOf (.sum .one (.atom t)) [.atom "" t r] := by simp [ColsOf, hb]
  let P : Tab .one (.sum .one (.atom t)) := ⟨nv, (), ValsB.ofOpt hb z⟩
  obtain ⟨w, hw, hs⟩ := hcan P
  refine canonT_builds (R := P) (T := ⟨n, [], [.atom "" t r]⟩) h63 rfl cv ?_ hU hw hs hfo ?_
  · simp [P, TabB.regs, Cols.regs, Col.regs, ext hn, hr, ValsB.regVals, ValsB.view_ofOpt]
  · intro fg2 W ys he hf ho hwk hwv hW
    obtain ⟨pre, rfl⟩ := ext.exists_app
    simpa only [Array.append_assoc] using
      hkk fg2 W (pre ++ ys) he hf ho (ColsOf.shape _ rfl hwk) (ColsOf.shape _ cv hwv)
        (by simpa only [← Array.append_assoc] using hW)

/-- The one block of the one-null seed: no value, so base, maximum and sum are `0` and its width byte is the null flag.
    Computed after rewriting `Array.range`/`map`/`filter` to `List`, whose bodies a module's `decide +kernel` can see. -/
private theorem seed_planBlock (pl : Bool) : Coc.planBlock Int64.minValue Column.lgEnc 8 1 pl
    (Array.foldl (fun acc w => Column.pushBits acc w 8) ByteArray.empty #[(0 : UInt64)]) (nulMap #[1]) 0 =
      (0, 0, 0, 0, 128) := by
  have hm : min (2 ^ Column.lgEnc) 1 = 1 := by decide +kernel
  simp only [Coc.planBlock, Coc.nulBlock, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, hm, ← List.toArray_range,
    List.range_one, List.map_toArray, List.filter_toArray, List.any_toArray']
  cases pl <;> decide +kernel

/-- The seed gather in `nulsB` writes the same flagged zeros as `Opt.nuls`. -/
private theorem nuls_gather {t : QAtomicType} {n : USize} {x : Opt t n} (h : Opt.nuls t n = .ok x) :
    ∃ ix, colConst n 0 = .ok ix ∧ kgather n ix 1 (wordsFoR #[0] (nulMap #[1])) = .ok x.enc := by
  obtain ⟨md, pk, hix⟩ := colConst_ok n 0
  have hraw := colConst_raw hix
  have hn : (1 : USize).toNat = 1 := by simp
  let seed : Enc := wordsFoR #[0] (nulMap #[1])
  have hseed := Verify.wordsFoR_nul #[0] (nulMap #[1]) hn
  have hvalid : Enc.Valid 1 seed := hseed.1
  obtain ⟨z, hz⟩ := kgather_ok (Verify.kscatter_closed hix).1 hvalid (colConst_plain hix).2
    (fun j hj => by simp [hraw, hj, hn])
  have hflag : (foRNuls 1 seed)[0]? = some 1 := by
    have hf := Verify.foRNuls_wordsFoR #[0] (nulMap #[1]) hn 0 (by decide)
    simpa [seed, show Rel.Column.bitAt (nulMap #[1]) 0 = true by decide] using hf
  have hhas : hasNul seed = true := by
    cases e : hasNul seed
    · have h0 := Verify.foRNuls_plain (t := .i64) (hseed.2.2.2 rfl (by decide)) e (i := 0) (by simp [hn])
      rw [hflag] at h0
      cases h0
    · rfl
  obtain ⟨_, _, _, he⟩ := Verify.raw_kgather n (.foR md pk) 1 seed z hz
  have hx : x.enc = wordsFoR (Array.replicate n.toNat 0) (nulMap (Array.replicate n.toNat 1)) := by
    unfold Opt.nuls at h
    split at h <;> cases h
    rfl
  have hword : (Enc.raw .i64 1 seed)[0]?.getD 0 = 0 := by
    unfold seed wordsFoR
    rw [Verify.raw_foR .i64 8 rfl (by decide), hn]
    simp only [Array.getElem?_map, Array.getElem?_range, Nat.zero_lt_succ, if_true, Option.map_some, Option.getD_some]
    have h8 : (USize.ofNat32 8 (by decide)).toNat = 8 := by decide
    have hs : (Array.foldl (fun acc w => Column.pushBits acc w 8) ByteArray.empty #[(0 : UInt64)]).size / 8 = 1 := by
      decide +kernel
    have hr : ((1 : Nat) + 1 <<< Column.lgEnc - 1) / 1 <<< Column.lgEnc = 1 := by decide +kernel
    simp only [Coc.encode, Coc.encodeAt, h8, hs, hr, ← List.toArray_range, List.map_toArray, List.range_one,
      List.map_cons, List.map_nil, seed_planBlock]
    decide +kernel
  have e : z = x.enc := by rw [he, hx, hraw, hhas]; simp [hflag, hword]
  exact ⟨_, hix, e ▸ hz⟩

private theorem nulsB_builds {t : QAtomicType} {nv : USize} {x : Opt t nv} {n : Nat} {rs out : Array Val}
    {fg : Array Fun × Array Fun} {k : Nat → Bld (Array Nat)}
    (hn : rs[n]? = some (.size nv)) (hx : Opt.nuls t nv = .ok x)
    (hk : ∀ r ys, (rs ++ ys)[r]? = some (Reg.put x.enc) → ∃ fg', Builds abiOf I fg fg' (k r) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (nulsB n >>= k) rs out := by
  obtain ⟨ix, hi, hg⟩ := nuls_gather hx
  unfold nulsB
  simp only [bind_assoc]
  refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds hn ((Rel.colConst_eq _ _).symm ▸ hi)) fun a R1 h1 e1 => ?_
  refine litE fun j R2 h2 e2 => litE fun e R3 h3 e3 => ?_
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 (e3 (e2 (e1 hn))) (e3 (e2 h1)) (e3 h2) h3 hg)
    fun r R4 hr e4 => ?_
  have ext : Extends rs R4 := fun h => e4 (e3 (e2 (e1 h)))
  obtain ⟨ys, rfl⟩ := ext.exists_app
  exact hk r ys hr

private theorem tagB_builds {nv : USize} {tag : Arr .u1 nv} {s : Bool} {n : Nat} {rs out : Array Val}
    {fg : Array Fun × Array Fun} {k : Nat → Bld (Array Nat)}
    (hn : rs[n]? = some (.size nv)) (ht : tagCol nv s = .ok tag)
    (hk : ∀ r ys, (rs ++ ys)[r]? = some (Reg.put tag.enc) → ∃ fg', Builds abiOf I fg fg' (k r) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let a ← posB
      let b ← posB
      let r ← mapB .first n a b .u1 .i64 [] [(.and, 0), (.or, if s then 1 else 0)]
      k r) rs out := by
  unfold tagCol colArr at ht
  split at ht
  · rename_i c hc
    cases ht
    unfold colMap at hc
    obtain ⟨r, hs, hr⟩ := except_bind_ok hc
    have he := Except.ok.inj hr
    change r.1 = c at he
    obtain ⟨e, f⟩ := r
    dsimp only at he
    subst e
    unfold posB
    refine litE fun a R1 ha h1 => litE fun b R2 hb h2 => ?_
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds (op := .first) (s := .i64) (t := .u1)
      (pre := []) (post := [(.and, 0), (.or, if s then 1 else 0)])
      (h2 (h1 hn)) (h2 ha) (enc_get_put _) hb (enc_get_put _) (by with_unfolding_all rfl)
      (reg_ty _) (reg_ty _) reg_nil (by cases s <;> with_unfolding_all rfl) hs) fun q R3 hq h3 => ?_
    have ext : Extends rs R3 := fun h => h3 (h2 (h1 h))
    obtain ⟨ys, rfl⟩ := ext.exists_app
    exact hk q ys hq
  · cases ht

/-- The inactive summand's native columns hold `Vals.zeros` at every object with a plan layout. -/
theorem zerosB_builds {fg : Array Fun × Array Fun} {n : Nat} {nv : USize} (A : Obj) :
    ∀ {c : Cols} {p : String} {rs out : Array Val} {x : ValsB true A nv} {k : Cols → Bld (Array Nat)},
    ColsOf A c → rs[n]? = some (.size nv) → Vals.zeros A nv = .ok x →
    (∀ U ys, ColsOf A U → (Cols.regs U).mapM (fun i => (rs ++ ys)[i]?) = some x.regVals →
      ∃ fg', Builds abiOf I fg fg' (k U) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (zerosB n A p >>= k) rs out := by
  match A with
  | .fix _ =>
    intro c p rs out x k hA
    exact hA.elim
  | .nonEmpty a =>
    intro c p rs out x k ⟨_, _, _, _, _, _, ha⟩ hn hx hk
    unfold Vals.zeros at hx
    obtain ⟨f, hf, hx⟩ := except_bind_ok hx
    obtain ⟨z0, hz0, rfl⟩ : ∃ z0, Opt.fill .i64 nv = .ok z0 ∧ x = ⟨1, z0, z0, f⟩ := by
      split at hx
      · simp only [pure_bind] at hx
        obtain ⟨z0, hz0, hx⟩ := except_bind_ok hx
        cases hx
        exact ⟨z0, hz0, rfl⟩
      · cases hx
    unfold zerosB
    simp only [hf, bind_assoc, pure_bind]
    refine litE fun z R hz he =>
      nulsB_builds (he hn) hz0 fun l ys hl =>
      nulsB_builds (get_app (he hn)) hz0 fun h zs hh => ?_
    refine defaultColsB_builds a f _ ha fun U us hU hr => ?_
    obtain ⟨pre, rfl⟩ := he.exists_app
    simp only [Array.append_assoc] at hr ⊢
    refine hk [.arr p z l h U] (pre ++ (ys ++ (zs ++ us))) ⟨p, z, l, h, U, rfl, hU⟩ ?_
    have ez := get_app (xs := ys ++ zs ++ us) hz
    have el := get_app (xs := zs ++ us) hl
    have eh := get_app (xs := us) hh
    simp only [Array.append_assoc] at ez el eh ⊢
    simp [Cols.regs, Col.regs, ValsB.regVals, ColB.enc, ez, el, eh, hr]
  | .one =>
    intro c p rs out x k _ _ _ hk
    unfold zerosB
    rw [pure_bind]
    cases x
    simpa only [Array.append_empty] using hk [] #[] rfl rfl
  | .atom t =>
    intro c p rs out x k _ hn hx hk
    change Opt.nuls t nv = .ok x at hx
    by_cases h : t = .general
    · subst t
      simp [Opt.nuls, QAtomicType.width] at hx
    · have e : zerosB n (.atom t) p = (do return [.atom p t (← nulsB n)]) := by
        cases t <;> first | rfl | exact (h rfl).elim
      rw [e, bind_assoc]
      exact nulsB_builds hn hx fun r ys hr => by
        rw [pure_bind]
        exact hk _ ys ⟨p, r, rfl⟩ (by simp [Cols.regs, Col.regs, ValsB.regVals, ColB.enc, hr])
  | .prod a b =>
    intro c p rs out x k ⟨_, _, _, ha, hb⟩ hn hx hk
    unfold Vals.zeros at hx
    obtain ⟨xa, exa, hx⟩ := except_bind_ok hx
    obtain ⟨xb, exb, hx⟩ := except_bind_ok hx
    cases hx
    unfold zerosB
    simp only [bind_assoc, pure_bind]
    refine zerosB_builds a ha hn exa fun U ys hU hr =>
      zerosB_builds b hb (get_app hn) exb fun V zs hV hs => ?_
    rw [Array.append_assoc] at hs ⊢
    refine hk (U ++ V) (ys ++ zs) ⟨U, V, rfl, hU, hV⟩ ?_
    rw [Cols.regs_append, List.mapM_append, ← Array.append_assoc, mapM_get_app hr, Array.append_assoc, hs]
    rfl
  | .arr a | .set a =>
    intro c p rs out x k ⟨_, _, _, _, _, _, ha⟩ hn hx hk
    unfold Vals.zeros at hx
    obtain ⟨lo, hlo, hx⟩ := except_bind_ok hx
    obtain ⟨hi, hhi, hx⟩ := except_bind_ok hx
    obtain ⟨f, hf, hx⟩ := except_bind_ok hx
    cases hx
    unfold zerosB
    simp only [bind_assoc, pure_bind]
    refine litE fun z R hz he =>
      nulsB_builds (he hn) hlo fun l ys hl =>
      nulsB_builds (get_app (he hn)) hhi fun h zs hh => ?_
    refine noneB_builds a ha (get_app (get_app hz)) hf fun U us hU hr => ?_
    obtain ⟨pre, rfl⟩ := he.exists_app
    simp only [Array.append_assoc] at hr ⊢
    refine hk [.arr p z l h U] (pre ++ (ys ++ (zs ++ us))) ⟨p, z, l, h, U, rfl, hU⟩ ?_
    have ez := get_app (xs := ys ++ zs ++ us) hz
    have el := get_app (xs := zs ++ us) hl
    have eh := get_app (xs := us) hh
    simp only [Array.append_assoc] at ez el eh ⊢
    simp [Cols.regs, Col.regs, ValsB.regVals, ColB.enc, ez, el, eh, hr]
  | .sum a b =>
    intro c p rs out x k hc hn hx hk
    unfold Vals.zeros at hx
    split at hx
    · rename_i t hb
      obtain ⟨o, ho, hx⟩ := except_bind_ok hx
      cases hx
      unfold zerosB
      simp only [hb, bind_assoc, pure_bind]
      refine nulsB_builds hn ho fun r ys hr => hk _ ys ?_ ?_
      · simp only [ColsOf, hb]; exact ⟨p, r, rfl⟩
      · simp [Cols.regs, Col.regs, ValsB.regVals, ValsB.view_ofOpt, hr]
    · rename_i hb
      obtain ⟨tag, ht, hx⟩ := except_bind_ok hx
      obtain ⟨xa, ha, hx⟩ := except_bind_ok hx
      obtain ⟨xb, hb', hx⟩ := except_bind_ok hx
      cases hx
      simp only [ColsOf, hb] at hc
      obtain ⟨_, _, _, _, _, hca, hcb⟩ := hc
      unfold zerosB
      simp only [hb, bind_assoc, pure_bind]
      refine tagB_builds (s := false) hn ht fun r ys hr =>
        zerosB_builds a hca (get_app hn) ha fun U us hU hu =>
        zerosB_builds b hcb (get_app (get_app hn)) hb' fun V vs hV hv => ?_
      simp only [Array.append_assoc] at hv ⊢
      refine hk [.sum p r U V] (ys ++ (us ++ vs)) (by simp only [ColsOf, hb]; exact ⟨p, r, U, V, rfl, hU, hV⟩) ?_
      have er := get_app (xs := us ++ vs) hr
      have eu := mapM_get_app (xs := vs) hu
      simp only [Array.append_assoc] at er eu ⊢
      simp [Cols.regs, Col.regs, ValsB.regVals, ValsB.view_ofGen, er, eu, hv]

private theorem injBDense_canon_builds {A B C : Obj} (hb : Obj.band A B = none)
    {nv : USize} {n r : Nat} {x : Vals C nv} {tag : Arr .u1 nv} {a : ValsB true A nv} {b : ValsB true B nv}
    {X L R : Cols} {U : Tab C (.sum A B)} {rs out : Array Val} {fg : Array Fun × Array Fun}
    {kk : TabB → Bld (Array Nat)} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hX : ColsOf C X) (hL : ColsOf A L) (hR : ColsOf B R) (hn : rs[n]? = some (.size nv))
    (hr : rs[r]? = some (Reg.put tag.enc))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some x.regVals)
    (hl : (Cols.regs L).mapM (fun i => rs[i]?) = some a.regVals)
    (hv : (Cols.regs R).mapM (fun i => rs[i]?) = some b.regVals)
    (hU : Tab.canon (⟨nv, x, ValsB.ofGen hb tag a b⟩ : Tab C (.sum A B)) = .ok U)
    (hcan : CanPre (⟨nv, x, ValsB.ofGen hb tag a b⟩ : Tab C (.sum A B))) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf C W.key → ColsOf (.sum A B) W.val →
      TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (canonT ⟨n, X, [.sum "" r L R]⟩ >>= kk) rs out := by
  have hV : ColsOf (.sum A B) [.sum "" r L R] := by
    simp only [ColsOf, hb]
    exact ⟨"", r, L, R, rfl, hL, hR⟩
  let P : Tab C (.sum A B) := ⟨nv, x, ValsB.ofGen hb tag a b⟩
  obtain ⟨z, hz, hs⟩ := hcan
  refine canonT_builds (R := P) (T := ⟨n, X, [.sum "" r L R]⟩) h63 hX hV ?_ hU hz hs hfo
    fun fg2 W ys he hf ho hsk hsv hW => hkk fg2 W ys he hf ho (ColsOf.shape _ hX hsk) (ColsOf.shape _ hV hsv) hW
  simp [P, TabB.regs, Cols.regs_append, Cols.regs, Col.regs, ValsB.regVals, ValsB.view_ofGen, hn, hr, hx, hl, hv]

/-- The dense left injection reuses the left payload and fills the right payload with `Vals.zeros`. -/
theorem injB_inl_dense_builds {A B : Obj} (hb : Obj.band A B = none) {n : Nat} {nv : USize}
    {x : Vals A nv} {U : Tab A (.sum A B)} {X C : Cols} {fg : Array Fun × Array Fun}
    {rs out : Array Val} {kk : TabB → Bld (Array Nat)} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hU : Tab.inl x = .ok U) (hX : ColsOf A X) (hC : ColsOf B C) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some x.regVals) (hcan : ∀ P : Tab A (.sum A B), CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf (.sum A B) W.val →
      TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (injB A B false n X >>= kk) rs out := by
  unfold Tab.inl at hU
  split at hU
  · rename_i t ht
    rw [hb] at ht
    cases ht
  · obtain ⟨tag, ht, hU⟩ := except_bind_ok hU
    obtain ⟨v, hv, hU⟩ := except_bind_ok hU
    obtain ⟨L, eL, hL, rL⟩ := repath_eq A (pre := ".l") hX
    unfold injB
    simp only [hb, Bool.false_eq_true, if_false, eL, bind_assoc, pure_bind]
    refine tagB_builds (s := false) hn ht fun r ys hr => ?_
    refine zerosB_builds B hC (get_app hn) hv fun R zs hR hRv => ?_
    have hXv := mapM_get_app (xs := zs) (mapM_get_app (xs := ys) hx)
    refine injBDense_canon_builds hb h63 hX hL hR (get_app (get_app hn)) (get_app hr) hXv
      (by rw [rL, Vals.regVals_lift]; exact hXv) hRv hU (hcan _) hfo fun fg2 W ws he hf ho hwk hwv hW => ?_
    simpa only [Array.append_assoc] using
      hkk fg2 W (ys ++ zs ++ ws) he hf ho hwk hwv (by simpa only [← Array.append_assoc] using hW)

/-- The dense right injection reuses the right payload and fills the left payload with `Vals.zeros`. -/
theorem injB_inr_dense_builds {A B : Obj} (hb : Obj.band A B = none) {n : Nat} {nv : USize}
    {x : Vals B nv} {U : Tab B (.sum A B)} {X C : Cols} {fg : Array Fun × Array Fun}
    {rs out : Array Val} {kk : TabB → Bld (Array Nat)} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hU : Tab.inr x = .ok U) (hX : ColsOf B X) (hC : ColsOf A C) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some x.regVals) (hcan : ∀ P : Tab B (.sum A B), CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf B W.key → ColsOf (.sum A B) W.val →
      TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (injB A B true n X >>= kk) rs out := by
  unfold Tab.inr at hU
  split at hU
  · rename_i t ht
    rw [hb] at ht
    cases ht
  · obtain ⟨tag, ht, hU⟩ := except_bind_ok hU
    obtain ⟨v, hv, hU⟩ := except_bind_ok hU
    obtain ⟨R, eR, hR, rR⟩ := repath_eq B (pre := ".r") hX
    unfold injB
    simp only [hb, if_true, eR, bind_assoc, pure_bind]
    refine tagB_builds (s := true) hn ht fun r ys hr => ?_
    refine zerosB_builds A hC (get_app hn) hv fun L zs hL hLv => ?_
    have hXv := mapM_get_app (xs := zs) (mapM_get_app (xs := ys) hx)
    refine injBDense_canon_builds hb h63 hX hL hR (get_app (get_app hn)) (get_app hr) hXv hLv
      (by rw [rR, Vals.regVals_lift]; exact hXv) hU (hcan _) hfo fun fg2 W ws he hf ho hwk hwv hW => ?_
    simpa only [Array.append_assoc] using
      hkk fg2 W (ys ++ zs ++ ws) he hf ho hwk hwv (by simpa only [← Array.append_assoc] using hW)

/-! ### `injConvB` -/

theorem Grows.injConvBody (A B : Obj) (s : Bool) (n : Nat) (X : Cols) : Grows I (Plan.injConvBody A B s n X) := by
  unfold Plan.injConvBody
  split
  · refine (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.lit _).bind
      fun _ => (Grows.ctorB _ _ _).bind fun _ => (Grows.srcB _ _).bind fun _ => (Grows.listB _).bind fun _ =>
      (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.callK _ _).bind fun _ =>
      (Grows.nth _ _ _).bind fun _ => (Grows.whereB _ _).bind fun r => ?_
    obtain ⟨M, sel⟩ := r
    refine (Grows.gatherCols _ _ _ _).bind fun _ => Grows.bind ?_ fun _ => Grows.canonT _
    split
    · exact Grows.repath _ _ _
    · exact Grows.pure _
  · exact Grows.throw _
  · refine Grows.bind ?_ fun _ => (Grows.whereB _ _).bind fun r => ?_
    · split
      · exact Grows.pure _
      · exact Grows.mapB _ _ _ _ _ _ _ _
    obtain ⟨M, sel⟩ := r
    exact (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
      (Grows.repath _ _ _).bind fun _ => Grows.canonT _
  · exact Grows.throw _

theorem Grows.injConvB (A B : Obj) (s : Bool) (n : Nat) (X : Cols) : Grows I (Plan.injConvB A B s n X) :=
  Grows.funV fun n X _ => Grows.injConvBody A B s n X

/-- `injConvBody` on its parameters `n`, `X` (all `≥ m`): every emitted register is `≥ m`. -/
theorem Typed.injConvBody {m : Nat} (A B : Obj) (s : Bool) {n : Nat} {X : Cols} (hn : m ≤ n)
    (hX : AllGe m (Cols.regs X)) : Typed m (fun U => AllGe m U.regs) (Plan.injConvBody A B s n X) := by
  unfold Plan.injConvBody
  split
  · rename_i e _
    have he : m ≤ e := hX e (by simp [Cols.regs, Col.regs])
    refine (Typed.lit _).bind fun a1 h1 => (Typed.lit _).bind fun a2 h2 => (Typed.lit _).bind fun a3 h3 =>
      (Typed.lit _).bind fun a4 h4 => (Typed.ctorB (m := m) (by simp) (by simp) 0).bind fun a5 h5 =>
      (Typed.srcB hn he).bind fun a6 h6 => (Typed.listB (by simpa [AllGe] using h6)).bind fun a7 h7 =>
      (Typed.lit _).bind fun a8 h8 => (Typed.lit _).bind fun a9 h9 =>
      (Typed.callK (by simp; omega)).bind fun z hz => (Typed.nth hz 0 _).bind fun z hz' =>
      (Typed.whereB hn hz').bind fun r hr => ?_
    obtain ⟨M, sel⟩ := r
    obtain ⟨hM, -⟩ := hr
    refine (Typed.gatherCols hM n _ hn hX).bind fun K hK => ?_
    refine (show Typed m (fun r => AllGe m (Cols.regs r)) (if s then Plan.repath B "" K else Pure.pure []) by
      split
      · exact Typed.repath B "" K hK
      · exact Typed.pure (by simp [AllGe, Cols.regs])).bind fun V hV => ?_
    exact Typed.canonT _ fun a ha => by
      simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
      rcases ha with rfl | ha | ha
      · exact hM
      · exact hK a ha
      · exact hV a ha
  · exact Typed.throw _
  · rename_i tag x y _
    have hX' : ∀ a, a ∈ tag :: (Cols.regs x ++ Cols.regs y) → m ≤ a := fun a ha =>
      hX a (by simpa [Cols.regs, Col.regs] using ha)
    have ht : m ≤ tag := hX' tag (by simp)
    refine (show Typed m (fun r => m ≤ r)
        (if s then Pure.pure tag else Plan.mapB .first n tag tag .u1 .i64 [] [(.not, 0)]) by
      split
      · exact Typed.pure ht
      · exact Typed.mapB hn ht ht).bind fun k hk => (Typed.whereB hn hk).bind fun r hr => ?_
    obtain ⟨M, sel⟩ := r
    obtain ⟨hM, -⟩ := hr
    have hxy : AllGe m (Cols.regs (if s then y else x)) := by
      split <;> exact fun a ha => hX' a (by simp [ha])
    refine (Typed.gatherCols hM n _ hn hxy).bind fun V hV => (Typed.gatherCols hM n _ hn hX).bind fun K hK =>
      (Typed.repath _ "" V hV).bind fun V' hV' => Typed.canonT _ fun a ha => ?_
    simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact hM
    · exact hK a ha
    · exact hV' a ha
  · exact Typed.throw _

/-- **The non-band `inl°`/`inr°` chain builds the model's** (`Tab.inlConv`, `Tab.inrConv` after unfolding): the register
    `kr` holds the mask `bits`, `whereB` agrees with `whereCol` on it (`WhereAgree`, as `keepB_builds`), the columns `X`
    of the sum and `yc` of the picked summand are gathered at the kept positions, the summand renamed (`repath`), and
    `canonT` of the result is `canon ⟨K, Kv, u⟩`. `kk` continues with a table of the answer's shape holding `R`. -/
theorem injConvB_builds_gen {D C : Obj} {nv K : USize} {w : String} {Xv : ValsB false D nv} {xc : ValsB true C nv}
    {Kv : ValsB false D K} {yv : ValsB true C K} {u : Vals C K} {R : Tab D C} {bits sel : Enc} {X yc : Cols}
    {n kr : Nat} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hX : ColsOf D X) (hY : ColsOf C yc) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hy : (Cols.regs yc).mapM (fun i => rs[i]?) = some xc.regVals) (hkr : rs[kr]?.bind Reg.get? = some bits)
    (hW : WhereAgree nv K bits sel)
    (hKv : ValsB.gather K sel Xv = .ok Kv) (hyv : ValsB.gather K sel xc = .ok yv) (hu : Vals.unlift w yv = .ok u)
    (hR : Tab.canon (⟨K, Kv, u⟩ : Tab D C) = .ok R) (hcan : CanPre (⟨K, Kv, u⟩ : Tab D C)) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf D U.key → ColsOf C U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf I fg fg' ((whereB n kr >>= fun (m, sel) => gatherCols m sel n yc >>= fun V =>
      gatherCols m sel n X >>= fun K => repath C "" V >>= fun V' => canonT ⟨m, K, V'⟩) >>= kk) rs out := by
  obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f1, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
    hrt⟩ := hW
  obtain ⟨z, hz, hsc⟩ := hcan
  simp only [bind_assoc]
  refine Builds.bind2F (Free.whereB _ _) (whereB_builds hn hkr hz2 hp2 hf2 hK2 hix2 hs2 hzr hone2 hcut hg2 hrt)
    fun kr' sr R9 hk9 hsr9 hE9 => ?_
  dsimp only
  refine gatherCols_builds C (x := xc) (y := yv) hY (mapM_extends hE9 hy) hk9 hsr9 (hE9 hn) hyv hfo ?_
  intro fg2 V ys he hf ho hsV hrV
  refine gatherCols_builds D (x := Xv) (y := Kv) hX (mapM_get_app (mapM_extends hE9 hx)) (get_app hk9) (get_app hsr9)
    (get_app (hE9 hn)) hKv ho ?_
  intro fg3 K' ys3 he3 hf3 ho3 hsK hrK
  obtain ⟨V', hrp, hV', hreg⟩ := repath_eq C (pre := "") (ColsOf.shape C hY hsV)
  rw [hrp]
  simp only [pure_bind]
  have hK' : ColsOf D K' := ColsOf.shape D hX hsK
  have hur : u.regVals = yv.regVals := by rw [← Vals.regVals_lift, Vals.unlift_lift yv u hu]
  refine canonT_builds (R := (⟨K, Kv, u⟩ : Tab D C)) (R' := R) (T := ⟨kr', K', V'⟩) h63 hK' hV' ?_ hR hz hsc ho3 ?_
  · simp only [TabB.regs, Cols.regs_append, hreg]
    refine omapM_cons.mpr ⟨_, _, get_app (get_app hk9), ?_, rfl⟩
    rw [List.mapM_append, hrK, mapM_get_app hrV, hur]
    rfl
  · intro fg4 U ys4 he4 hf4 ho4 hsk hsv hr
    refine hkk fg4 U (((R9 ++ ys) ++ ys3) ++ ys4) (fun h => get_app (get_app (get_app (hE9 h))))
      (FExt.trans (FExt.trans he he3) he4) ((hf.trans hf3).trans hf4) ho4 (ColsOf.shape D hK' hsk)
      (ColsOf.shape C hV' hsv) hr

/-- **`injConvBody … true` in a non-band sum builds `Tab.inrConv`**: the mask is the tag register, so `whereB` on it is
    `whereCol` on the tag column (`hW`, the one kernel fact the two answer by different calls). -/
theorem injConvBody_inr_builds {A B : Obj} (hb : Obj.band A B = none) {nv : USize} {Xv : Vals (.sum A B) nv}
    {R : Tab (.sum A B) B} {X : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hR : Tab.inrConv Xv = .ok R) (hX : ColsOf (.sum A B) X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hW : ∀ tag xa xb K sel, Xv.view = .gen hb tag xa xb → whereCol nv tag.enc = .ok (K, sel) →
      WhereAgree nv K tag.enc sel)
    (hcan : ∀ P : Tab (.sum A B) B, Tab.inrConv Xv = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf B U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (injConvBody A B true n X >>= kk) rs out := by
  cases hv : ValsB.view Xv with
  | opt h _ => rw [hb] at h; cases h
  | gen h tag xa xb =>
    have hwhole := hR
    unfold Tab.inrConv at hR
    simp only [hv] at hR
    obtain ⟨⟨K, sel⟩, hwh, hR⟩ := except_bind_ok hR
    obtain ⟨Kv, hKv, hR⟩ := except_bind_ok hR
    obtain ⟨yv, hyv, hR⟩ := except_bind_ok hR
    obtain ⟨u, hu, hR⟩ := except_bind_ok hR
    have hinr : Tab.inrConv Xv = Tab.canon (⟨K, Kv, u⟩ : Tab (.sum A B) B) := by
      unfold Tab.inrConv
      simp only [hv, hwh]
      simp only [Bind.bind, Except.bind]
      simp only [hKv, hyv, hu]
    have hX' := hX
    simp only [ColsOf, hb] at hX'
    obtain ⟨p, tg, xs, ys, rfl, hxs, hys⟩ := hX'
    have hxv : Xv.regVals = Reg.put tag.enc :: (xa.regVals ++ xb.regVals) := by simp [ValsB.regVals, hv]
    have hx0 := hx
    simp only [Cols.regs, Col.regs, List.cons_append, List.nil_append, List.append_nil, hxv] at hx
    obtain ⟨htg, hx2⟩ := mapM_get_cons hx
    obtain ⟨-, hxb⟩ := mapM_split (ColsOf.regs_length hxs xa) hx2
    unfold injConvBody
    simp only [hb, if_true, pure_bind]
    exact injConvB_builds_gen (Xv := Xv) (xc := xb) h63 hX hys hn hx0
      hxb (by simp [htg, enc_get_put]) (hW tag xa xb K sel hv hwh) hKv hyv hu hR (hcan _ hinr) hfo hkk

/-- **The builder's `inl°` mask is the model's**: `colMap .not` (`x ^^^ 1` at `i64`) and `kscan .first` with the post step
    `(.not, 0)` cut at `u1` (`(x ^^^ 1) % 2`) answer the same words, because every word of a `u1` tag read at `i64` is `0`
    or `1` (`Arr.get_u1`). -/
theorem inlMask_kscan {nv : USize} (tag : Arr .u1 nv) {bits : Enc} (h : colMap .not nv tag.enc tag.enc = .ok bits) :
    ∃ f, kscan .first false .i64 .u1 nv none [(nv, tag.enc), (nv, tag.enc)] [] [(.not, 0)] = .ok (bits, f) := by
  have hpl := tag.plain
  have hF := nulFree₂ (n := nv) hpl hpl
  obtain ⟨he, hsa, -, hsb, hi⟩ := colMap_enc (hs := Rel.Verify.kscanStream_ne (by decide) _ _ _) (hF := .inr hF) h
  obtain ⟨⟨o, f⟩, hk⟩ := kscan_post_ok (op := .first) (rev := false) (s := .i64) (t := .u1) (n := nv) (seg := none)
    (c := tag.enc) (cs := [tag.enc]) (post := [(.not, 0)]) (fun e he => by cases he)
    (by simp [hsa]) (by simp [hpl]) (by simp [kscanStream]) (by decide) (by simp [Op.eval])
    (fun _ p hp => by simp only [List.mem_singleton] at hp; subst hp; decide)
  have hk' : kscan .first false .i64 .u1 nv none [(nv, tag.enc), (nv, tag.enc)] [] [(.not, 0)] = .ok (o, f) := hk
  have ho : colMap .first nv tag.enc tag.enc .u1 .i64 [] [(.not, 0)] = .ok o := by
    unfold colMap; simp only [hk', Bind.bind, Except.bind, Pure.pure, Except.pure]
  obtain ⟨he', -, -, hso, hi'⟩ := colMap_enc (hs := by simp [kscanStream]) (hn := by decide) (hF := .inr hF) ho
  have hbo : bits = o := by
    rw [he, he']
    congr 1
    refine Array.ext (by omega) fun i h1 h2 => ?_
    have hi1 : i < nv.toNat := by omega
    obtain ⟨x, y, v, w, hx, hy, hv, hw, hr⟩ := hi i hi1
    obtain ⟨x', y', v', w', hx', hy', hv', hw', hr'⟩ := hi' i hi1
    obtain ⟨a, ha, hab⟩ := Arr.get_u1 tag ⟨i, hi1⟩
    rw [Array.getElem?_eq_getElem h1] at hr
    rw [Array.getElem?_eq_getElem h2] at hr'
    clear hi hi' hk hk' ho h he he'
    simp [chain, List.foldlM, Op.eval, pure, Except.pure] at hy hw hv hx' hw' hv'
    simp only [Bind.bind, Except.bind, Except.ok.injEq] at hw'
    simp only [ha, Option.getD_some] at hy hx'
    simp only [Option.some.injEq, if_neg (by decide : ¬(QAtomicType.i64 = QAtomicType.u1)), if_true] at hr hr'
    rw [hr, hr', ← hw, ← hv, ← hw', ← hv', ← hx', ← hy]
    split at hab <;> subst hab <;> decide
  exact ⟨f, hbo ▸ hk'⟩

/-- **`injConvBody … false` in a non-band sum builds `Tab.inlConv`**: the mask is `colMap .not` of the tag column in the
    model and one `kscan .first` with the post step `(.not, 0)` at `u1` in the builder (`inlMask_kscan`). -/
theorem injConvBody_inl_builds {A B : Obj} (hb : Obj.band A B = none) {nv : USize} {Xv : Vals (.sum A B) nv}
    {R : Tab (.sum A B) A} {X : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hR : Tab.inlConv Xv = .ok R) (hX : ColsOf (.sum A B) X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hW : ∀ tag xa xb bits K sel, Xv.view = .gen hb tag xa xb → colMap .not nv tag.enc tag.enc = .ok bits →
      whereCol nv bits = .ok (K, sel) → WhereAgree nv K bits sel)
    (hcan : ∀ P : Tab (.sum A B) A, Tab.inlConv Xv = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf A U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (injConvBody A B false n X >>= kk) rs out := by
  cases hv : ValsB.view Xv with
  | opt h _ => rw [hb] at h; cases h
  | gen h tag xa xb =>
    unfold Tab.inlConv at hR
    simp only [hv] at hR
    obtain ⟨bits, hbits, hR⟩ := except_bind_ok hR
    obtain ⟨⟨K, sel⟩, hwh, hR⟩ := except_bind_ok hR
    obtain ⟨Kv, hKv, hR⟩ := except_bind_ok hR
    obtain ⟨yv, hyv, hR⟩ := except_bind_ok hR
    obtain ⟨u, hu, hR⟩ := except_bind_ok hR
    have hinl : Tab.inlConv Xv = Tab.canon (⟨K, Kv, u⟩ : Tab (.sum A B) A) := by
      unfold Tab.inlConv
      simp only [hv, hbits, Bind.bind, Except.bind, hwh]
      simp only [hKv, hyv, hu]
    have hX' := hX
    simp only [ColsOf, hb] at hX'
    obtain ⟨p, tg, xs, ys, rfl, hxs, hys⟩ := hX'
    have hxv : Xv.regVals = Reg.put tag.enc :: (xa.regVals ++ xb.regVals) := by simp [ValsB.regVals, hv]
    have hx0 := hx
    simp only [Cols.regs, Col.regs, List.cons_append, List.nil_append, List.append_nil, hxv] at hx
    obtain ⟨htg, hx2⟩ := mapM_get_cons hx
    obtain ⟨hxa, -⟩ := mapM_split (ColsOf.regs_length hxs xa) hx2
    obtain ⟨f, hf⟩ := inlMask_kscan tag hbits
    unfold injConvBody
    simp only [hb, Bool.false_eq_true, if_false, bind_assoc]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds (op := .first) (s := .i64) (t := .u1)
      (pre := []) (post := [(.not, 0)]) hn htg (enc_get_put _) htg (enc_get_put _) (by with_unfolding_all rfl)
      (reg_ty _) (reg_ty _) reg_nil (by with_unfolding_all rfl) hf) fun r R hr hE => ?_
    simpa only [bind_assoc] using injConvB_builds_gen (Xv := Xv) (xc := xa) (rs := R) h63 hX hxs (hE hn)
      (mapM_extends hE hx0) (mapM_extends hE hxa) (by simp [hr, enc_get_put]) (hW tag xa xb bits K sel hv hbits hwh)
      hKv hyv hu hR (hcan _ hinl) hfo fun fg2 U Rn he' => hkk fg2 U Rn (fun h => he' (hE h))
-- memB

/-- **`funV` of one parameter table `⟨n, cs, []⟩` and no other** (`funV_builds`, `Us = []`): the registers `cs` hold the
    values `xv`, `n` the count `nv`; the body `b` on the registers after them answers a table `U` with `P U` whose
    registers (`o.size` of them) hold `o`; `kk` continues with a table with `P` holding `o`. -/
theorem funV1_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {cs : Cols} {xv : List Val}
    {nv : USize} {P : TabB → Prop} {b : Nat → Cols → List TabB → Bld TabB} {kk : TabB → Bld (Array Nat)}
    {o out : Array Val}
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some xv) (hn : rs[n]? = some (.size nv)) (hfo : Ordered fg.1)
    (hb : ∀ n X Ts, Grows I (b n X Ts)) (hlen : ∀ U, P U → U.regs.length = o.size)
    (hPs : ∀ U V : TabB, Cols.shape V.key = Cols.shape U.key → Cols.shape V.val = Cols.shape U.val → P U → P V)
    (hT : ∀ cs', Cols.shape cs' = Cols.shape cs → Cols.regs cs' = List.range' (rs.size + 1) (Cols.regs cs).length →
      Typed rs.size (fun _ => True) (b rs.size cs' []))
    (hB : ∀ cs', Cols.shape cs' = Cols.shape cs → Cols.regs cs' = List.range' (rs.size + 1) (Cols.regs cs).length →
      ∃ fg1, Builds abiOf I fg fg1 (b rs.size cs' [] >>= answerRegs P) (rs ++ (Val.size nv :: xv).toArray) o)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (V : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → P V → V.regs.mapM (fun i => (rs ++ ys)[i]?) = some o.toList →
      ∃ fg', Builds abiOf I fg2 fg' (kk V) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (funV n cs [] b >>= kk) rs out := by
  have hA : tabsRegs [(⟨n, cs, []⟩ : TabB)] = Pure.pure (n :: Cols.regs cs) := by
    rw [tabsRegs_eq]; simp [TabB.regs]
  obtain ⟨A', Y, t1, -, -, t4⟩ := tab_spec (⟨n, cs, []⟩ : TabB)
  obtain rfl := pure_inj (t1.symm.trans hA)
  obtain ⟨V0', v1, v2, -, v4, v5⟩ := t4 (List.range' rs.size (n :: Cols.regs cs).length) [] (by simp)
  rw [List.append_nil] at v1
  obtain ⟨n0, cs', val⟩ := V0'
  dsimp only at v4 v5
  obtain rfl : val = [] := by rw [Cols.shape_eq_map, Cols.shape_eq_map] at v5; simpa using v5
  rw [tabsRegs_eq] at v2
  have v2' := pure_inj v2
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TabB.regs, List.length_cons, List.range'_succ,
    List.cons.injEq] at v2'
  obtain ⟨rfl, hr'⟩ := v2'
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hB cs' v4 hr'
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := (n :: Cols.regs cs).length) (rs := rs)
    (hT cs' v4 hr')
  refine funV_builds (P := P) (fg1 := fg1) (Us := []) (T := ⟨rs.size, cs', []⟩)
    (pv := (Val.size nv :: xv).toArray) (o := o) (ctys := ctys) hA
    (fun _ => reads_of (by rw [List.mapM_cons, hn, hx]; rfl)) v1 (hB1 #[]) hfo hb
    (fun U body xs R rtys h _ hR hy is => hcl U body _ R rtys h hR hy is) ?_
  intro U hP fg2 R' V ys he hf ho' hR hV
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : R'.toList.length = (U.regs).length := by
    have h1 := mapM_ok_size (hR "")
    rw [hlen U hP]
    simpa using h1.symm
  obtain ⟨V', f1, f2, -, f4, f5⟩ := u4 R'.toList [] (by simpa using hl)
  rw [List.append_nil] at f1
  obtain rfl : V = V' := by
    have := pure_inj (hV.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hR "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e2, he2⟩ := he
  exact hkk fg2 V ys ⟨a1 ++ e2, by rw [he2, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e2, he2⟩ hf)) ho'
    (hPs U V f4 f5 hP) hread

/-- **`injConvB` builds what its body builds on its parameters**: `funV1_builds` with the answer `ColsOf` the sum and
    the summand `C`; `hB` is the body on any registers `rs'` holding the count at `n'` and the values `Xv` at `X'`. -/
theorem injConvB_builds_of {A B C : Obj} {s : Bool} {nv : USize} {Xv : Vals (.sum A B) nv} {R : Tab (.sum A B) C}
    {X : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hX : ColsOf (.sum A B) X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals) (hfo : Ordered fg.1)
    (hB : ∀ (X' : Cols) (rs' : Array Val) (n' : Nat) (kk' : TabB → Bld (Array Nat)) (out' : Array Val),
      ColsOf (.sum A B) X' → rs'[n']? = some (.size nv) → (Cols.regs X').mapM (fun i => rs'[i]?) = some Xv.regVals →
      (∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs' Rn → (∃ e, fg2.1 = fg.1 ++ e) →
        GExt I fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf C U.val →
        U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
        ∃ fg', Builds abiOf I fg2 fg' (kk' U) Rn out') →
      ∃ fg', Builds abiOf I fg fg' (injConvBody A B s n' X' >>= kk') rs' out')
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf C U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (injConvB A B s n X >>= kk) rs out := by
  unfold injConvB
  refine funV1_builds (P := fun U => ColsOf (.sum A B) U.key ∧ ColsOf C U.val)
    (o := (Val.size R.n :: (R.key.regVals ++ R.val.regVals)).toArray) hx hn hfo
    (fun n X _ => Grows.injConvBody A B s n X) ?_ ?_ ?_ ?_ ?_
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk R.key
    have h2 := ColsOf.regs_length hv R.val
    simp [TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' _ hr
    exact (Typed.injConvBody A B s (Nat.le_refl _) fun a h => by
      rw [hr, List.mem_range'_1] at h; omega).mono fun _ _ => trivial
  · intro cs' hs hr
    have hlx := ColsOf.regs_length hX Xv
    have hxr : (Cols.regs cs').mapM (fun i => (rs ++ (Val.size nv :: Xv.regVals).toArray)[i]?) = some Xv.regVals := by
      have := mapM_range_append (rs.push (.size nv)) Xv.regVals
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++ Xv.regVals.toArray =
        rs ++ (Val.size nv :: Xv.regVals).toArray by simp] at this
    exact hB cs' _ rs.size _ _ (ColsOf.shape _ hX hs) (by simp) hxr
      fun fg2 U Rn _ _ _ _ hk hv hr => ⟨fg2, Builds.answerRegs ⟨hk, hv⟩ (tabsRegs_eq _) fun _ =>
        reads_of (by simpa using hr)⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by simpa using hr)

/-- **`injConvB … true` in a non-band sum builds `Tab.inrConv`**: `injConvBody_inr_builds` inside the plan function. -/
theorem injConvB_inr_builds {A B : Obj} (hb : Obj.band A B = none) {nv : USize} {Xv : Vals (.sum A B) nv}
    {R : Tab (.sum A B) B} {X : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hR : Tab.inrConv Xv = .ok R) (hX : ColsOf (.sum A B) X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hW : ∀ tag xa xb K sel, Xv.view = .gen hb tag xa xb → whereCol nv tag.enc = .ok (K, sel) →
      WhereAgree nv K tag.enc sel)
    (hcan : ∀ P : Tab (.sum A B) B, Tab.inrConv Xv = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf B U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (injConvB A B true n X >>= kk) rs out :=
  injConvB_builds_of hX hn hx hfo (fun _ _ _ _ _ hX' hn' hx' hkk' =>
    injConvBody_inr_builds hb h63 hR hX' hn' hx' hW hcan hfo hkk') hkk

/-- **`injConvB … false` in a non-band sum builds `Tab.inlConv`**: `injConvBody_inl_builds` inside the plan function. -/
theorem injConvB_inl_builds {A B : Obj} (hb : Obj.band A B = none) {nv : USize} {Xv : Vals (.sum A B) nv}
    {R : Tab (.sum A B) A} {X : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hR : Tab.inlConv Xv = .ok R) (hX : ColsOf (.sum A B) X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hW : ∀ tag xa xb bits K sel, Xv.view = .gen hb tag xa xb → colMap .not nv tag.enc tag.enc = .ok bits →
      whereCol nv bits = .ok (K, sel) → WhereAgree nv K bits sel)
    (hcan : ∀ P : Tab (.sum A B) A, Tab.inlConv Xv = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf A U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (injConvB A B false n X >>= kk) rs out :=
  injConvB_builds_of hX hn hx hfo (fun _ _ _ _ _ hX' hn' hx' hkk' =>
    injConvBody_inl_builds hb h63 hR hX' hn' hx' hW hcan hfo hkk') hkk

/-- **`inl°` on a band column as the plan runs it**: `Tab.inlConv`'s dense chain with the mask `kscan .null` of the band
    column (`1` at a null row) and the summand `1`, which has no column. `Tab.inlConv` itself is `idU X ≫ (inl ())°`, a
    `comp` whose kernels are not the plan's. -/
def inlConvBandTable {t : QAtomicType} {n : USize} (X : Vals (.sum .one (.atom t)) n) :
    Except String (Tab (.sum .one (.atom t)) .one) :=
  match X.view with
  | .opt (t := t') _ x => do
    let Fb ← kscan .null false t' .u1 n none [(n, x.enc)] [] []
    let (m, sel) ← whereCol n Fb.1
    let G ← ValsB.gather m sel X
    let g ← ValsB.gather (n := n) m sel (() : ValsB true .one n)
    Tab.canon ⟨m, G, ← Vals.unlift "inl°" g⟩
  | .gen .. => throw "inl°: a band sum is one band column"

/-- **`inlConvBandTable X` denotes `inl°` on the values `X`**: `selConv_holds` with the mask `1` exactly at the null
    rows (`kscan_null_chain`), each `inl ()`. -/
theorem inlConvBandTable_holds {t : QAtomicType} {n : USize} {X : Vals (.sum .one (.atom t)) n}
    {U : Tab (.sum .one (.atom t)) .one} (h : inlConvBandTable X = .ok U) (hX : Vals.WF X) :
    U.WF ∧ ∀ s a, U.Holds s a ↔ (∃ i, X.row i = s) ∧ Core.Rel.inl a s := by
  cases hv : ValsB.view X with
  | gen hb _ _ _ => unfold inlConvBandTable at h; simp [hv, throw, throwThe, MonadExceptOf.throw] at h
  | opt hb x =>
    cases (Obj.band_some hb).2
    unfold inlConvBandTable at h
    simp only [hv] at h
    obtain ⟨⟨bits, f⟩, hFb, h⟩ := except_bind_ok h
    obtain ⟨⟨M, sel⟩, hwh, h⟩ := except_bind_ok h
    obtain ⟨G, hG, h⟩ := except_bind_ok h
    obtain ⟨g, hg, h⟩ := except_bind_ok h
    obtain ⟨u, hu, h⟩ := except_bind_ok h
    obtain ⟨-, hFw⟩ := kscan_null_chain (by simp [kscanStream]) hFb
    have hmask : ∀ i : Fin n.toNat, (Enc.raw .i64 n bits)[i.1]?.getD 0 = if x.isNul i then 1 else 0 := fun i => by
      obtain ⟨w, hw, hr⟩ := hFw i.1 i.2
      have e := foRNuls_bit n x.enc i.2
      have hnul := Opt.isNul_eq_false x i
      simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hw
      subst hw
      simp only [hr, if_true, Option.getD_some]
      rcases hq : (foRNuls n x.enc)[i.1]? with _ | v
      · rw [hq] at e; cases e
      · rw [hq] at e hnul
        simp only [Option.some.injEq, Option.getD_some] at e ⊢
        by_cases h0 : v = 0
        · subst h0; rw [hnul.2 rfl]; decide
        · have h1 : v = 1 := by simpa [h0] using e
          subst h1
          cases hc : x.isNul i
          · exact absurd (hnul.1 hc) (by decide)
          · decide
    obtain ⟨wT, hT⟩ := Tab.selConv_holds (p := fun i => x.isNul i) hmask hwh hG hg hu h hX (by simp only [ValsB.WFOn])
    refine ⟨Tab.canon_wf h wT, fun s a => (hT s a).trans ?_⟩
    have hXr : ∀ i, X.row i = Obj.optEl hb (x.get i) := fun i => by simp only [ValsB.row, hv, sumRowOf]
    have optInl : Obj.optEl hb none = Sum.inl () := by
      unfold Obj.optEl; generalize Obj.band_some hb = p; obtain ⟨p1, p2⟩ := p; rfl
    have optInr : ∀ v, Obj.optEl hb (some v) = Sum.inr v := fun v => by
      unfold Obj.optEl; generalize Obj.band_some hb = p; obtain ⟨p1, p2⟩ := p; rfl
    simp only [Core.Rel.inl, Core.Rel.graph]
    constructor
    · rintro ⟨i, hn, rfl, -⟩
      have hg0 : x.get i = none := by simp [Opt.get_eq, hn]
      exact ⟨⟨i, rfl⟩, by rw [hXr, hg0, optInl]⟩
    · rintro ⟨⟨i, rfl⟩, hs⟩
      refine ⟨i, ?_, rfl, trivial⟩
      cases hc : x.isNul i
      · have hg1 : x.get i ≠ none := by simp [Opt.get_eq, hc]
        obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hg1
        rw [hXr, hv', optInr] at hs
        cases hs
      · rfl

/-- **The band `inl°`/`inr°` chain up to the gathered key**: `kscan .null` of the band column (`post` the step `not`
    for `inr°`), `whereB` agreeing with `whereCol` on its answer (`WhereAgree`), and `X` gathered there; `htl` continues
    on the count register and the gathered columns, which hold `Kv`. -/
theorem injConvBand_builds {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t) {s : Bool} {nv M : USize}
    {Xv : Vals (.sum .one (.atom t)) nv} {x : Opt t nv} {Kv : Vals (.sum .one (.atom t)) M} {bits sel : Enc}
    {f : Option UInt64} {p : String} {n e : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (hn : rs[n]? = some (.size nv))
    (hx : rs[e]? = some (Reg.put x.enc)) (hxv : Xv.regVals = [Reg.put x.enc])
    (hk : kscan .null false t .u1 nv none [(nv, x.enc)] [] (if s then [(.not, 0)] else []) = .ok (bits, f))
    (hW : WhereAgree nv M bits sel) (hKv : ValsB.gather M sel Xv = .ok Kv) (hfo : Ordered fg.1)
    (htl : ∀ (fg2 : Array Fun × Array Fun) (m : Nat) (K : Cols) (Rn : Array Val), Extends rs Rn →
      (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg.2 fg2.2 → Ordered fg2.1 → Rn[m]? = some (.size M) →
      ColsOf (.sum .one (.atom t)) K → (Cols.regs K).mapM (fun i => Rn[i]?) = some Kv.regVals →
      ∃ fg', Builds abiOf I fg2 fg' ((if s then repath (.atom t) "" K else Pure.pure []) >>= fun V =>
        canonT ⟨m, K, V⟩ >>= kk) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (injConvBody .one (.atom t) s n [.atom p t e] >>= kk) rs out := by
  obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f1, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
    hrt⟩ := hW
  have hX : ColsOf (.sum .one (.atom t)) [.atom p t e] := by simp only [ColsOf, hb]; exact ⟨p, e, rfl⟩
  unfold injConvBody
  simp only [hb, bind_assoc]
  refine kscan1_builds hn hn hx (enc_get_put _) (by rop) (qtype_get_put t) (qtype_get_put _) (by rop)
    (by cases s <;> rop) hk fun z R1 hz hE1 => ?_
  refine Builds.bind2F (Free.whereB _ _) (whereB_builds (hE1 hn) (by simp [hz, enc_get_put]) hz2 hp2 hf2 hK2 hix2
    hs2 hzr hone2 hcut hg2 hrt) fun kr sr R9 hk9 hsr9 hE9 => ?_
  dsimp only
  refine gatherCols_builds _ (x := Xv) (y := Kv) hX (by simp [Cols.regs, Col.regs, hxv, hE9 (hE1 hx)]) hk9 hsr9
    (hE9 (hE1 hn)) hKv hfo fun fg2 K ys he hf ho hsK hrK => ?_
  exact htl fg2 kr K (R9 ++ ys) (fun h => get_app (hE9 (hE1 h))) he hf ho (get_app hk9) (ColsOf.shape _ hX hsK) hrK

/-- **`injConvBody … false` in a band sum builds `inlConvBandTable`**: `injConvBand_builds` with no post step, whose
    mask holds `0`/`1` words (`kscan_null_chain`), then `canonT` of the key beside no value column. -/
theorem injConvBody_inlBand_builds {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t) {nv : USize}
    {Xv : Vals (.sum .one (.atom t)) nv} {R : Tab (.sum .one (.atom t)) .one} {X : Cols} {n : Nat}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hR : inlConvBandTable Xv = .ok R) (hX : ColsOf (.sum .one (.atom t)) X)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hcan : ∀ P : Tab (.sum .one (.atom t)) .one, CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum .one (.atom t)) U.key → ColsOf .one U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (injConvBody .one (.atom t) false n X >>= kk) rs out := by
  have hX' := hX
  simp only [ColsOf, hb] at hX'
  obtain ⟨p, e, rfl⟩ := hX'
  cases hv : ValsB.view Xv with
  | gen h _ _ _ => rw [hb] at h; cases h
  | opt h x =>
    obtain rfl := Option.some.inj (hb.symm.trans h)
    unfold inlConvBandTable at hR
    simp only [hv] at hR
    obtain ⟨⟨bits, f⟩, hFb, hR⟩ := except_bind_ok hR
    obtain ⟨⟨M, sel⟩, hwh, hR⟩ := except_bind_ok hR
    obtain ⟨G, hG, hR⟩ := except_bind_ok hR
    obtain ⟨g, -, hR⟩ := except_bind_ok hR
    obtain ⟨u, -, hR⟩ := except_bind_ok hR
    have hxv : Xv.regVals = [Reg.put x.enc] := by simp [ValsB.regVals, hv]
    have hxe : rs[e]? = some (Reg.put x.enc) := by
      simp only [Cols.regs, Col.regs, List.append_nil, hxv] at hx
      exact (mapM_get_cons hx).1
    obtain ⟨sm, hFw⟩ := kscan_null_chain (by simp [kscanStream]) hFb
    have hW : WhereAgree nv M bits sel := whereCol_agree sm
      (Rel.Verify.kscan_lock_closed (by simp [kscanStream]) (Or.inl rfl) hFb).2.2
      (fun i hi => by obtain ⟨w, -, hr⟩ := hFw i hi; simp only [hr, if_true, Option.getD_some]; exact UInt64.mod_lt _ (by decide))
      hwh
    refine injConvBand_builds (s := false) hb hn hxe hxv (by simpa using hFb) hW hG hfo
      fun fg2 m K Rn hE he hf ho hm hK hrK => ?_
    simp only [Bool.false_eq_true, if_false, pure_bind]
    obtain ⟨z, hz, hsc⟩ := hcan ⟨M, G, u⟩
    refine canonT_builds (R := (⟨M, G, u⟩ : Tab (.sum .one (.atom t)) .one)) (R' := R) (T := ⟨m, K, []⟩) h63 hK rfl ?_
      hR hz hsc ho ?_
    · simp only [TabB.regs, Cols.regs_append, List.mapM_cons, hm, List.mapM_append, hrK]
      rfl
    · intro fg4 U ys4 he4 hf4 ho4 hsk hsv hr
      exact hkk fg4 U (Rn ++ ys4) (fun h => get_app (hE h)) (FExt.trans he he4) (hf.trans hf4) ho4
        (ColsOf.shape _ hK hsk) (ColsOf.shape .one rfl hsv) hr

/-- **`injConvBody … true` in a band sum builds `Tab.inrConv`**: `injConvBand_builds` with the post step `not`; the
    value is the gathered key repathed (`repath_eq`), whose one register holds `Arr.of`'s words (`Arr.of_ofArr`). -/
theorem injConvBody_inrBand_builds {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t) {nv : USize}
    {Xv : Vals (.sum .one (.atom t)) nv} {R : Tab (.sum .one (.atom t)) (.atom t)} {X : Cols} {n : Nat}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hR : Tab.inrConv Xv = .ok R) (hX : ColsOf (.sum .one (.atom t)) X)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hcan : ∀ P : Tab (.sum .one (.atom t)) (.atom t), CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum .one (.atom t)) U.key → ColsOf (.atom t) U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (injConvBody .one (.atom t) true n X >>= kk) rs out := by
  have hX' := hX
  simp only [ColsOf, hb] at hX'
  obtain ⟨p, e, rfl⟩ := hX'
  cases hv : ValsB.view Xv with
  | gen h _ _ _ => rw [hb] at h; cases h
  | opt h x =>
    obtain rfl := Option.some.inj (hb.symm.trans h)
    unfold Tab.inrConv at hR
    simp only [hv] at hR
    -- `inrConvBand`'s casts are by `rfl` proofs at `.one`, `.atom t`: its body, by `rfl`
    replace hR : (do
        let Fb ← kscan .null false t .u1 nv none [(nv, x.enc)] [] [(.not, 0)]
        let Ms ← whereCol nv Fb.1
        let G ← ValsB.gather Ms.1 Ms.2 (ValsB.ofOpt h x)
        let yo ← Opt.gather Ms.1 Ms.2 x
        let Y ← Arr.of t Ms.1 yo.enc "inr°"
        Tab.canon (⟨Ms.1, G, Y⟩ : Tab (.sum .one (.atom t)) (.atom t))) = .ok R := hR
    obtain ⟨⟨bits, f⟩, hFb, hR⟩ := except_bind_ok hR
    obtain ⟨⟨M, sel⟩, hwh, hR⟩ := except_bind_ok hR
    obtain ⟨G, hG, hR⟩ := except_bind_ok hR
    obtain ⟨yo, hyo, hR⟩ := except_bind_ok hR
    obtain ⟨Y, hY, hR⟩ := except_bind_ok hR
    have hG' : ValsB.gather M sel (ValsB.ofOpt h x : Vals (.sum .one (.atom t)) nv) =
        .ok (ValsB.ofOpt h yo : Vals (.sum .one (.atom t)) M) := by
      simp only [ValsB.gather, ValsB.view_ofOpt, hyo]; rfl
    obtain rfl := Except.ok.inj (hG.symm.trans hG')
    have hKv : ValsB.gather M sel Xv = .ok (ValsB.ofOpt h yo) := by simp only [ValsB.gather, hv, hyo]; rfl
    have hxv : Xv.regVals = [Reg.put x.enc] := by simp [ValsB.regVals, hv]
    have hxe : rs[e]? = some (Reg.put x.enc) := by
      simp only [Cols.regs, Col.regs, List.append_nil, hxv] at hx
      exact (mapM_get_cons hx).1
    obtain ⟨sm, hFw⟩ := kscan_null_chain (by simp [kscanStream]) hFb
    have hW : WhereAgree nv M bits sel := whereCol_agree sm
      (Rel.Verify.kscan_lock_closed (by simp [kscanStream]) (Or.inl rfl) hFb).2.2
      (fun i hi => by
        obtain ⟨w, -, hr⟩ := hFw i hi; simp only [hr, if_true, Option.getD_some]; exact UInt64.mod_lt _ (by decide))
      hwh
    refine injConvBand_builds (s := true) hb hn hxe hxv (by simpa using hFb) hW hKv hfo
      fun fg2 m K Rn hE he hf ho hm hK hrK => ?_
    have hKa : ColsOf (.atom t) K := by simp only [ColsOf, hb] at hK; exact hK
    obtain ⟨V, hrp, hV, hreg⟩ := repath_eq (.atom t) (pre := "") hKa
    simp only [if_true, hrp, pure_bind]
    obtain ⟨z, hz, hsc⟩ := hcan ⟨M, ValsB.ofOpt h yo, Y⟩
    have hYe : Y.enc = yo.enc := by rw [← Arr.of_ofArr yo hY]; rfl
    refine canonT_builds (R := (⟨M, ValsB.ofOpt h yo, Y⟩ : Tab (.sum .one (.atom t)) (.atom t))) (R' := R)
      (T := ⟨m, K, V⟩) h63 hK hV ?_ hR hz hsc ho ?_
    · simp only [ValsB.regVals, ValsB.view_ofOpt] at hrK
      simp only [TabB.regs, Cols.regs_append, List.mapM_cons, hm, List.mapM_append, hreg, hrK, ValsB.regVals,
        ValsB.view_ofOpt, ColB.enc, hYe]
      rfl
    · intro fg4 U ys4 he4 hf4 ho4 hsk hsv hr
      exact hkk fg4 U (Rn ++ ys4) (fun h => get_app (hE h)) (FExt.trans he he4) (hf.trans hf4) ho4
        (ColsOf.shape _ hK hsk) (ColsOf.shape (.atom t) hV hsv) hr

/-- One width of `Vals.WF` cells: words `a ≥ b` (`0 ≤ b ≤ a ≤ m` read signed) subtract to the `Nat` `a - b ≤ m`. -/
theorem sub_width {a b w : UInt64} {m : Nat} (h1 : 0 ≤ b.toInt64.toInt)
    (h2 : b.toInt64.toInt ≤ a.toInt64.toInt) (h3 : a.toInt64.toInt ≤ m) (hw : w = a - b) :
    a.toNat - b.toNat ≤ m ∧ w = (a.toNat - b.toNat).toUInt64 := by
  simp only [toInt64_toInt_cond] at h1 h2 h3
  have ha : a.toNat < 2 ^ 63 ∧ b.toNat < 2 ^ 63 := by
    have := a.toNat_lt; have := b.toNat_lt
    by_cases ha : a.toNat < 2 ^ 63 <;> by_cases hb : b.toNat < 2 ^ 63 <;>
      simp only [ha, hb, ↓reduceIte] at h1 h2 h3 <;> omega
  rw [if_pos ha.1] at h3
  rw [if_pos ha.1, if_pos ha.2] at h2
  have hle : b.toNat ≤ a.toNat := by omega
  refine ⟨by omega, ?_⟩
  apply UInt64.toNat_inj.1
  rw [hw, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hle), toNat_toUInt64 (by omega)]

/-- **The widths `hi - lo` of `Vals.WF` cells sum below `2^63`**: `0 ≤ lo ≤ hi ≤ m` makes each width at most `m`, so the
    last prefix word is at most `nv * m`, below `2^63` by the `Tab.mem` guard `hb`. -/
theorem memB_hlt {nv m : USize} (hb : ¬ 2 ^ 63 ≤ nv.toNat * m.toNat + nv.toNat + m.toNat) (lo hi : Arr .i64 nv)
    (hw : ∀ i : Fin nv.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧
      (hi.get i).toInt ≤ (m.toNat : Int))
    (wv P : Enc) (hwd : colMap .sub nv hi.enc lo.enc = .ok wv) (hP : colPrefix .add nv wv = .ok P)
    (hpos : 0 < nv.toNat) : ((P.raw .i64 nv)[nv.toNat - 1]?.getD 0).toNat < 2 ^ 63 := by
  obtain ⟨-, -, -, hr⟩ := colMap_raw hwd (by lockstep) (by decide) (Or.inr (nulFree₂ hi.plain lo.plain))
  have hws : hasNul wv = false := (colMap_closed (by lockstep) hwd (Or.inr (nulFree₂ hi.plain lo.plain))).2.2
  have hm : m.toNat < 2 ^ 63 := by omega
  let wN : Nat → Nat := fun G => ((hi.enc.raw .i64 nv)[G]?.getD 0).toNat - ((lo.enc.raw .i64 nv)[G]?.getD 0).toNat
  have hG : ∀ G, G < nv.toNat → wN G ≤ m.toNat ∧ (wv.raw .i64 nv)[G]?.getD 0 = (wN G).toUInt64 := fun G hG => by
    obtain ⟨h1, h2, h3⟩ := hw ⟨G, hG⟩
    simp only [Arr.get_i64] at h1 h2 h3
    have hev := hr G hG
    simp only [Op.eval, Except.ok.injEq] at hev
    exact sub_width h1 h2 h3 hev.symm
  have hs := colPrefix_add_sum hP wN (fun G hG' => (hG G hG').2) (nv.toNat - 1) (by omega)
  have hsum : ∀ k, k ≤ nv.toNat → ((List.range k).map wN).sum ≤ k * m.toNat := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, sum_append_nat]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have := ih (by omega); have := (hG k (by omega)).1; rw [Nat.succ_mul]; omega
  have hk := hsum (nv.toNat - 1 + 1) (by omega)
  have e : nv.toNat - 1 + 1 = nv.toNat := by omega
  rw [e] at hk hs
  rw [hs, toNat_toUInt64 (by omega)]
  omega

/-- **`memB` builds `Tab.mem`**: the registers `Xc` (an array column over `B`'s columns) hold the cells `X` (`n` their
    count `nv`), `Vals.WF`; `Tab.mem X = R`. `hcan` is the kernel fact `canonT_builds` asks of the table `canon`
    receives. `kk` continues with a table of `R`'s shape holding `R`. -/
theorem memB_builds {B : Obj} {nv : USize} {X : Vals (.arr B) nv} {R : Tab (.arr B) B} {Xc : Cols} {n : Nat}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hR : Tab.mem X = .ok R) (hX : ColsOf (.arr B) Xc)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs Xc).mapM (fun i => rs[i]?) = some X.regVals)
    (hwf : Vals.WF X)
    (hcan : ∀ P : Tab (.arr B) B, Tab.mem X = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) U.key → ColsOf B U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (memB B n Xc >>= kk) rs out := by
  obtain ⟨m, lo, hi, f⟩ := X
  have hmem := hR
  dsimp only [Tab.mem] at hR
  split at hR; · cases hR
  rename_i hb
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hR
  split at hR; · cases hR
  rename_i wd hwd
  split at hR; · cases hR
  rename_i ex hex
  obtain ⟨Tn, G, u⟩ := ex
  dsimp only at hR
  split at hR; · cases hR
  rename_i sg hsg
  split at hR; · cases hR
  rename_i ix hix
  split at hR; · cases hR
  rename_i x hx'
  split at hR; · cases hR
  rename_i y hy
  have hmemP : Tab.mem ⟨m, (lo, hi, f)⟩ = Tab.canon ⟨Tn, x, y⟩ := by
    dsimp only [Tab.mem]; rw [if_neg hb]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hwd, hex, hsg, hix, hx', hy]
  obtain ⟨z, hz, hsc⟩ := hcan _ hmemP
  have hRc : Tab.canon ⟨Tn, x, y⟩ = .ok R := hmemP.symm.trans hmem
  obtain ⟨hn1, hm1, hm2⟩ := cellsBound_facts h63 hb
  obtain ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ := id hX
  have hws : hasNul wd = false :=
    (colMap_closed (by lockstep) hwd (Or.inr (nulFree₂ hi.plain lo.plain))).2.2
  have hlt' := fun P (hP : colPrefix .add nv wd = .ok P) hpos =>
    memB_hlt hb lo hi (fun i => (hwf.2.2.1 i trivial)) wd P hwd hP hpos
  obtain ⟨fk, hfk⟩ := colMap_kscan hwd
  obtain ⟨fa, hfa⟩ := colMap_kscan hix
  have key : ∀ cs', Cols.shape cs' = Cols.shape [Col.arr p mR loR hiR fcs] →
      ∃ p' m' lo' hi' f', cs' = [.arr p' m' lo' hi' f'] ∧ ColsOf B f' := fun cs' hs => by
    obtain ⟨p', m', lo', hi', f', h, hf'⟩ := ColsOf.shape (.arr B) ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ hs
    exact ⟨p', m', lo', hi', f', h, hf'⟩
  unfold memB
  refine funV1_builds (P := fun U => ColsOf (.arr B) U.key ∧ ColsOf B U.val)
    (o := (Val.size R.n :: (R.key.regVals ++ R.val.regVals)).toArray) hx hn hfo ?_ ?_ ?_ ?_ ?_ ?_
  · intro n X Ts
    refine Grows.bind (?_ : Grows I (arrCol "∋" X)) fun a => ?_
    · unfold arrCol; split
      · exact Grows.pure _
      · exact Grows.throw _
    · obtain ⟨m, lo, hi, f⟩ := a
      dsimp only
      refine (Grows.cellsBoundB _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.expandB _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind
        fun _ => Grows.canonT _
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk R.key
    have h2 := ColsOf.regs_length hv R.val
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
    simp only [arrCol, pure_bind]
    refine (Typed.cellsBoundB (Nat.le_refl _) gm).bind fun _ _ => ?_
    refine (Typed.mapB (Nat.le_refl _) ghi glo).bind fun w hw => ?_
    refine (Typed.expandB (Nat.le_refl _) hw).bind fun e he => ?_
    obtain ⟨hT, hG, hu⟩ := he
    refine (Typed.gatherCols hT _ _ (Nat.le_refl _) hge).bind fun x hx => ?_
    refine Typed.gatherB.bind fun g hg => ?_
    refine (Typed.mapB hT hg hu).bind fun ix hix => ?_
    refine (Typed.gatherCols hT _ _ gm gf).bind fun y hy => ?_
    refine (Typed.repath _ _ _ hy).bind fun y' hy' => ?_
    refine (Typed.canonT _ (fun a h => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hT
    · exact hx a h
    · exact hy' a h
  · intro cs' hs hr
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := key cs' hs
    have hX' : ColsOf (.arr B) [Col.arr p' m' lo' hi' f'] := ⟨p', m', lo', hi', f', rfl, hf'⟩
    have hlx := ColsOf.regs_length (A := .arr B) hX (o := false) (n := nv) ⟨m, (lo, hi, f)⟩
    let pv : Array Val := (Val.size nv :: ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs [Col.arr p' m' lo' hi' f']).mapM (fun i => (rs ++ pv)[i]?) =
        some (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩) := by
      have := mapM_range_append (rs.push (.size nv)) (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩)
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++
        (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray = rs ++ pv by simp [pv]] at this
    have hxc : (m' :: lo' :: hi' :: Cols.regs f').mapM (fun i => (rs ++ pv)[i]?) =
        some (Val.size m :: Reg.put lo.enc :: Reg.put hi.enc :: ValsB.regVals f) := by
      simpa [Cols.regs, Col.regs, ValsB.regVals] using hxr
    obtain ⟨ha, hr1⟩ := mapM_get_cons hxc
    obtain ⟨hlo0, hr2⟩ := mapM_get_cons hr1
    obtain ⟨hhi0, hfx⟩ := mapM_get_cons hr2
    simp only [arrCol, pure_bind, bind_assoc]
    have key2 : ∀ Y : Unit → Bld (Array Nat), (cellsBoundB "mem" rs.size m' >>= Y) =
        ((cellsBoundB "mem" rs.size m' >>= fun _ => Pure.pure (#[] : Array Nat)) >>= fun _ => Y ()) := fun Y => by simp
    rw [key2]
    refine Builds.bindF (Free.bind (Free.cellsBoundB _ _ _) fun _ => Free.pure _)
      (cellsBoundB_builds (out := (#[] : Array Val)) hn' ha hn1 hm1 hm2 fun R _ => Builds.pure fun who => by simp; rfl)
      fun r xs hr0 => ?_
    have hE0 : Extends (rs ++ pv) (rs ++ pv ++ xs) := fun h => get_app h
    up hE0 [hn' ha hlo0 hhi0]
    have hx0 := mapM_extends hE0 hxr
    have hfx0 := mapM_extends hE0 hfx
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn' hhi0 (enc_get_put _) hlo0 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfk) fun w R1 hw hE1 => ?_
    up hE1 [hn' ha hlo0 hhi0]
    replace hx0 := mapM_extends hE1 hx0
    replace hfx0 := mapM_extends hE1 hfx0
    refine expandB_spec hn' hw hws hlt' hex hfo ?_
    intro fg2 ys a b c he hf hfo2 hread
    obtain ⟨ha1, hread⟩ := mapM_get_cons hread
    obtain ⟨hb1, hread⟩ := mapM_get_cons hread
    obtain ⟨hc1, -⟩ := mapM_get_cons hread
    have hE2 : Extends R1 (R1 ++ ys) := fun h => get_app h
    up hE2 [hn' ha hlo0 hhi0]
    replace hx0 := mapM_extends hE2 hx0
    replace hfx0 := mapM_extends hE2 hfx0
    refine gatherCols_builds (.arr B) hX' hx0 ha1 hb1 hn' hx' hfo2 ?_
    intro fg3 cs'' ys3 he3 hf3 hfo3 hsh hreg
    have hE3 : Extends (R1 ++ ys) (R1 ++ ys ++ ys3) := fun h => get_app h
    up hE3 [hn' ha hlo0 hhi0 ha1 hb1 hc1]
    replace hfx0 := mapM_extends hE3 hfx0
    refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 ha1 hb1 hn' hlo0 hsg) fun gi R2 hgi hE4 => ?_
    up hE4 [hn' ha hlo0 hhi0 ha1 hb1 hc1]
    replace hfx0 := mapM_extends hE4 hfx0
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds ha1 hgi (enc_get_put _) hc1 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfa) fun ixr R3 hixr hE5 => ?_
    up hE5 [hn' ha hlo0 hhi0 ha1 hb1 hc1]
    replace hfx0 := mapM_extends hE5 hfx0
    have hreg' := mapM_extends (fun h => hE5 (hE4 h)) hreg
    refine gatherCols_builds B hf' hfx0 ha1 hixr ha hy hfo3 ?_
    intro fg4 cs4 ys4 he4 hf4 hfo4 hsh4 hreg4
    have hE6 : Extends R3 (R3 ++ ys4) := fun h => get_app h
    up hE6 [ha1 hn']
    have hreg'' := mapM_extends hE6 hreg'
    obtain ⟨cs5, hrp, hc5, hr5⟩ := repath_eq B (pre := "") (ColsOf.shape B hf' hsh4)
    rw [hrp, pure_bind]
    have hk' : ColsOf (.arr B) cs'' := ColsOf.shape _ hX' hsh
    refine canonT_builds (R := ⟨Tn, x, y⟩) (R' := R) (T := ⟨a, cs'', cs5⟩) h63 hk' hc5 ?_ hRc hz hsc hfo4 ?_
    · simp only [TabB.regs, Cols.regs_append]
      have hv5 : (Cols.regs cs5).mapM (fun i => (R3 ++ ys4)[i]?) = some y.regVals := by rw [hr5]; exact hreg4
      have hcat : (Cols.regs cs'' ++ Cols.regs cs5).mapM (fun i => (R3 ++ ys4)[i]?) =
          some (ValsB.regVals x ++ ValsB.regVals y) := by simp [List.mapM_append, hreg'', hv5]
      exact omapM_cons.mpr ⟨_, _, ha1, hcat, rfl⟩
    · intro fg5 U ys5 he5 hf5 hfo5 hs1 hs2 hrU
      refine ⟨fg5, Builds.answerRegs ⟨ColsOf.shape _ hk' hs1, ColsOf.shape _ hc5 hs2⟩ (tabsRegs_eq _) fun _ =>
        reads_of (by simpa using hrU)⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by simpa using hr)

end Rel.Lang.Plan
