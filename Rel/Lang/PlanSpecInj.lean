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

/-! ### `injConvB` -/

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
      GExt fg.2 fg2.2 → Ordered fg2.1 → ColsOf D U.key → ColsOf C U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf fg fg' ((whereB n kr >>= fun (m, sel) => gatherCols m sel n yc >>= fun V =>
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

/-- **`injConvB … true` in a non-band sum builds `Tab.inrConv`**: the mask is the tag register, so `whereB` on it is
    `whereCol` on the tag column (`hW`, the one kernel fact the two answer by different calls). -/
theorem injConvB_inr_builds {A B : Obj} (hb : Obj.band A B = none) {nv : USize} {Xv : Vals (.sum A B) nv}
    {R : Tab (.sum A B) B} {X : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hR : Tab.inrConv Xv = .ok R) (hX : ColsOf (.sum A B) X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hW : ∀ tag xa xb K sel, Xv.view = .gen hb tag xa xb → whereCol nv tag.enc = .ok (K, sel) →
      WhereAgree nv K tag.enc sel)
    (hcan : ∀ P : Tab (.sum A B) B, Tab.inrConv Xv = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf B U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf fg fg' (injConvB A B true n X >>= kk) rs out := by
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
    unfold injConvB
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

/-- **`injConvB … false` in a non-band sum builds `Tab.inlConv`**: the mask is `colMap .not` of the tag column in the
    model and one `kscan .first` with the post step `(.not, 0)` at `u1` in the builder (`inlMask_kscan`). -/
theorem injConvB_inl_builds {A B : Obj} (hb : Obj.band A B = none) {nv : USize} {Xv : Vals (.sum A B) nv}
    {R : Tab (.sum A B) A} {X : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hR : Tab.inlConv Xv = .ok R) (hX : ColsOf (.sum A B) X) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some Xv.regVals)
    (hW : ∀ tag xa xb bits K sel, Xv.view = .gen hb tag xa xb → colMap .not nv tag.enc tag.enc = .ok bits →
      whereCol nv bits = .ok (K, sel) → WhereAgree nv K bits sel)
    (hcan : ∀ P : Tab (.sum A B) A, Tab.inlConv Xv = P.canon → CanPre P) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → ColsOf (.sum A B) U.key → ColsOf A U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf fg fg' (injConvB A B false n X >>= kk) rs out := by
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
    unfold injConvB
    simp only [hb, Bool.false_eq_true, if_false, bind_assoc]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds (op := .first) (s := .i64) (t := .u1)
      (pre := []) (post := [(.not, 0)]) hn htg (enc_get_put _) htg (enc_get_put _) (by with_unfolding_all rfl)
      (reg_ty _) (reg_ty _) reg_nil (by with_unfolding_all rfl) hf) fun r R hr hE => ?_
    simpa only [bind_assoc] using injConvB_builds_gen (Xv := Xv) (xc := xa) (rs := R) h63 hX hxs (hE hn)
      (mapM_extends hE hx0) (mapM_extends hE hxa) (by simp [hr, enc_get_put]) (hW tag xa xb bits K sel hv hbits hwh)
      hKv hyv hu hR (hcan _ hinl) hfo fun fg2 U Rn he' => hkk fg2 U Rn (fun h => he' (hE h))

end Rel.Lang.Plan
