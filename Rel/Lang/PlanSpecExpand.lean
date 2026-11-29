module

public import Rel.Lang.PlanSpecConcat
public import Rel.Lang.PlanSpecPrefix

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `expandB` builds the kernel chain of `expand`

`expandB` is `expand`'s chain of kernels inside one `funW`: `prefixB` twice (`colPrefix`), `mapB` (`colMap .sub`),
`scatterB`, `gatherB`. Every kernel answer is a premise, as in `prefixB_builds`, and each is the answer `expand` binds:
`hz0 hk0` its first `colPrefix .add`, `ho` its `colMap .sub K P w`, `hsc` its `kscatter .max`, `hz1 hk1` its
`colPrefix .max`, `hG` its first `kgather`, `hg1 hu` the `kgather` and `colMap .sub` of the offset `u`.
`expand` reads its count `T` as `lastCount`, the last word clamped at `2^63`, where `expandB` reads the word itself
(`hT`), so the two agree where the word is below `2^63`. `expandB_spec` (`ExpandSpec`) derives the premises from
`expand K w = .ok (T, G, u)`. `groupsW_spec` and `groupsB_builds` (`GroupsSpec`) cover `groupsB`: its body reads the outer registers `R.n` and `K`, which
`funW_builds` takes as they are (see `groupsW`). -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel Rel.Verify

theorem Free.mapB (op : Kernel.Op) (n a b : Nat) (t s : QAtomicType) (pre post : List (Kernel.Op × UInt64)) :
    Free (Plan.mapB op n a b t s pre post) := by
  unfold Plan.mapB Plan.srcB; free

theorem Free.scatterB (op : Kernel.Op) (rows dst x cells : Nat) (fill : UInt64) :
    Free (Plan.scatterB op rows dst x cells fill) := by
  unfold Plan.scatterB; free

theorem Free.gatherB (m ix n x : Nat) : Free (Plan.gatherB m ix n x) := by
  unfold Plan.gatherB; free

theorem Free.posB : Free Plan.posB := by unfold Plan.posB; free

/-- `gatherB` in the shape `Builds.bind1F` reads. -/
theorem gatherB_builds1 {fg : Array Fun × Array Fun} {rs : Array Val} {m ix n e : Nat} {mv nv : USize}
    {iv ev ov : Enc} (hm : rs[m]? = some (.size mv)) (hi : rs[ix]? = some (Reg.put iv)) (hn : rs[n]? = some (.size nv))
    (he : rs[e]? = some (Reg.put ev)) (hk : kgather mv iv nv ev = .ok ov) :
    Builds abiOf fg fg (do let r ← gatherB m ix n e; Pure.pure #[r]) rs #[Reg.put ov] := by
  exact gatherB_builds (c := fun r => Pure.pure #[r]) hm hi hn he hk (Builds.pure fun who => by simp [reg]; rfl)

theorem posB_builds {fg : Array Fun × Array Fun} {rs : Array Val} :
    Builds abiOf fg fg (do let r ← posB; Pure.pure #[r]) rs #[Reg.put (Enc.pos : Enc)] := by
  unfold posB
  exact Builds.lit (Builds.pure fun who => by simp [reg]; rfl)

/-- `call1 USize.add` of a size register and the literal `1`. -/
theorem succB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {T : Nat} {Tv : USize}
    (hT : rs[T]? = some (.size Tv)) :
    Builds abiOf fg fg (do let r ← (do let c ← lit (.size 1); call1 (kernel% USize.add) #[T, c]); Pure.pure #[r]) rs
      #[.size (Tv + 1)] := by
  simp only [bind_assoc]
  refine Builds.litG fun c R hc m => ?_
  refine Builds.call1G (vs := #[.size Tv, .size 1]) (v := .size (Tv + 1)) (by abiK) (by rop) ?_ ?_ rfl
    fun r R1 hr1 m1 => Builds.pure fun who => ?_
  · rw [List.mapM_toArray]; simp [reg, hc, m hT]; rfl
  · simp [arg]; rfl
  · simp [reg, hr1]; rfl

/-- **`expandB` builds `expand`**: `K` holds the group count `Kv`, `w` the widths `wv`. The kernel answers are the
    premises: `colPrefix .add` (`z0`, `r0`; `Tv` its last word, as `prefixB` reads it), `colMap .sub` (`oc`), `kscatter
    .max` (`sc`), `colPrefix .max` over `Tv + 1` (`z1`, `r1`), the two `kgather`s (`G0`, `g1`) and the last `colMap .sub`
    (`uc`); `kk` continues with registers holding `Tv`, `G0`, `uc`. -/
theorem expandB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {K w : Nat} {Kv Tv : USize}
    {wv z0 oc z1 sc G0 g1 uc : Enc} {r0 r1 : Enc × Option UInt64} {of f2 : Option UInt64}
    {kk : Nat × Nat × Nat → Bld (Array Nat)} {out : Array Val}
    (hK : rs[K]? = some (.size Kv)) (hw : rs[w]? = some (Reg.put wv))
    (hz0 : colConst Kv 0 = .ok z0)
    (hk0 : kscan .add false .i64 .i64 Kv (some z0) [(Kv, z0), (Kv, wv)] [] [] = .ok r0) (hr0 : Kv ≠ 0 → r0.2.isSome)
    (hT : Tv = if Kv = 0 then 0 else (r0.2.getD 0).toUSize + 0)
    (ho : kscan .sub false .i64 .i64 Kv none [(Kv, r0.1), (Kv, wv)] [] [] = .ok (oc, of))
    (hsc : kscatter .max Kv oc .pos (Tv + 1) 0 = .ok sc)
    (hz1 : colConst (Tv + 1) 0 = .ok z1)
    (hk1 : kscan .max false .i64 .i64 (Tv + 1) (some z1) [(Tv + 1, z1), (Tv + 1, sc)] [] [] = .ok r1)
    (hr1 : Tv + 1 ≠ 0 → r1.2.isSome) (hG : kgather Tv .pos (Tv + 1) r1.1 = .ok G0)
    (hg1 : kgather Tv G0 Kv oc = .ok g1)
    (hu : kscan .sub false .i64 .i64 Tv none [(Tv, .pos), (Tv, g1)] [] [] = .ok (uc, f2)) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (ys : Array Val) (a b c : Nat), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → [a, b, c].mapM (fun i => (rs ++ ys)[i]?) =
        some [.size Tv, Reg.put G0, Reg.put uc] → ∃ fg', Builds abiOf fg2 fg' (kk (a, b, c)) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (expandB K w >>= kk) rs out := by
  unfold expandB
  rw [bind_assoc]
  refine funW_builds (k := 2) (pv := #[.size Kv, Reg.put wv]) (o := #[.size Tv, Reg.put G0, Reg.put uc])
    (fun _ => reads_of (by simp [hK, hw])) rfl ?_ ?_ (fun n ws => ?_) hfo ?_
  · rw [show List.range' (rs.size + 1) [w].length = [rs.size + 1] from rfl]
    dsimp only
    have hn' : (rs ++ #[Val.size Kv, Reg.put wv])[rs.size]? = some (.size Kv) := by simp
    have hw' : (rs ++ #[Val.size Kv, Reg.put wv])[rs.size + 1]? = some (Reg.put wv) := by simp
    rw [bind_assoc]
    simp only [bind_assoc, pure_bind]
    refine prefixB_builds (nv := Kv) (av := wv) (z := z0) (r := r0) (by rop) hn' hw' hz0 hk0 hr0 hfo ?_
    intro fg2 P Tr ys he hf hfo2 hP hTr
    rw [← hT] at hTr
    have hn1 := get_app (xs := ys) hn'
    have hw1 := get_app (xs := ys) hw'
    refine Builds.bind1F₂ (Free.lit _) (fun _ => Free.call1 _ _) (succB_builds hTr) fun T1 R2 hT1 hE2 => ?_
    up hE2 [hn1 hw1 hP hTr]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn1 hP (enc_get_put _)
      hw1 (enc_get_put _) (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) ho)
      fun o R3 ho3 hE3 => ?_
    up hE3 [hn1 hTr hT1]
    refine Builds.bind1F Free.posB posB_builds fun pa R4 hpa hE4 => ?_
    up hE4 [hn1 hTr hT1 ho3]
    refine Builds.bind1F Free.posB posB_builds fun pb R5 hpb hE5 => ?_
    up hE5 [hn1 hTr hT1 ho3 hpa]
    refine Builds.bind1F (Free.scatterB _ _ _ _ _ _) (scatterB_builds hn1 ho3 hpb hT1 (by rop) hsc)
      fun s R6 hs6 hE6 => ?_
    up hE6 [hn1 hTr hT1 ho3 hpa]
    refine prefixB_builds (nv := Tv + 1) (av := sc) (z := z1) (r := r1) (by rop) hT1 hs6 hz1 hk1 hr1 hfo2 ?_
    intro fg3 P1 l1 ys1 he1 hf1 hfo3 hP1 hl1
    have ga : Extends R6 (R6 ++ ys1) := fun h => get_app h
    up ga [hn1 hTr hT1 ho3 hpa]
    refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hTr hpa hT1 hP1 hG) fun G R8 hG8 hE8 => ?_
    up hE8 [hn1 hTr ho3]
    refine Builds.bind1F Free.posB posB_builds fun pc R9 hpc hE9 => ?_
    up hE9 [hn1 hTr ho3 hG8]
    refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hTr hG8 hn1 ho3 hg1) fun g R10 hg10 hE10 => ?_
    up hE10 [hTr hpc hG8]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hTr hpc (enc_get_put _) hg10
      (enc_get_put _) (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hu) fun u R11 hu11 hE11 => ?_
    up hE11 [hTr hG8]
    exact ⟨fg3, Builds.answerRegs ⟨rfl, [G, u], rfl, rfl⟩ (tabsRegs_eq _) fun _ =>
      reads_of (by simp [TabB.regs, Cols.regs, Col.regs, hTr, hG8, hu11])⟩
  · rw [show List.range' (rs.size + 1) [w].length = [rs.size + 1] from rfl]
    dsimp only
    refine (Typed.prefixB (Nat.le_refl _) (Nat.le_succ _)).bind fun p hp => ?_
    obtain ⟨P, Tr⟩ := p
    obtain ⟨hP, hTr⟩ := hp
    dsimp only at hP hTr ⊢
    refine (Typed.lit _).bind fun c hc => ?_
    refine (Typed.call1 (by intro a ha; simp at ha; omega)).bind fun T1 hT1 => ?_
    refine (Typed.mapB (Nat.le_refl _) hP (Nat.le_succ _)).bind fun o ho => ?_
    refine Typed.posB.bind fun pa hpa => ?_
    refine Typed.posB.bind fun pb hpb => ?_
    refine Typed.scatterB.bind fun s hs => ?_
    refine (Typed.prefixB hT1 hs).bind fun q hq => ?_
    refine Typed.gatherB.bind fun G hG => ?_
    refine Typed.posB.bind fun pc hpc => ?_
    refine Typed.gatherB.bind fun g hg => ?_
    refine (Typed.mapB hTr hpc hg).bind fun u hu => ?_
    exact Typed.pure trivial
  · dsimp only
    split
    · refine (Grows.prefixB _ _ _).bind fun p => ?_
      obtain ⟨P, Tr⟩ := p
      exact (Grows.lit _).bind fun c => (Grows.call1 _ _).bind fun T1 => (Grows.mapB _ _ _ _ _ _ _ _).bind fun o =>
        Grows.posB.bind fun _ => Grows.posB.bind fun _ => (Grows.scatterB _ _ _ _ _ _).bind fun _ =>
        (Grows.prefixB _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ => Grows.posB.bind fun _ =>
        (Grows.gatherB _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.pure _
    · exact Grows.throw _
  · intro fg2 m es ys he hf ho hlen hread
    match es, hlen with
    | [g, u], _ =>
      simp only [pure_bind]
      exact hkk fg2 ys m g u he hf ho hread

theorem colPrefix_kscan {op : Kernel.Op} {n : USize} {a P : Enc} (h : colPrefix op n a = .ok P) :
    ∃ z r, colConst n 0 = .ok z ∧ kscan op false .i64 .i64 n (some z) [(n, z), (n, a)] [] [] = .ok r ∧ r.1 = P := by
  unfold colPrefix at h; simp only [Bind.bind, Except.bind] at h; split at h; · cases h
  rename_i z hz
  split at h; · cases h
  rename_i r hr; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
  exact ⟨z, r, hz, hr, h⟩

theorem colMap_kscan {op : Kernel.Op} {n : USize} {a b o : Enc} {t s : QAtomicType}
    {pre post : List (Kernel.Op × UInt64)} (h : colMap op n a b t s pre post = .ok o) :
    ∃ f, kscan op false s t n none [(n, a), (n, b)] pre post = .ok (o, f) := by
  unfold colMap at h; simp only [Bind.bind, Except.bind] at h; split at h; · cases h
  rename_i r hr; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
  subst h; exact ⟨r.2, hr⟩

/-- `kscan`'s fold word exists where a row does (`kscan_last` reads it, this says it is there). -/
theorem kscan_last_isSome {op : Kernel.Op} {rev : Bool} {s t : QAtomicType} {w : Nat} (ht : t.width = some w)
    {n : USize} {seg : Option Enc} {es : List (USize × Enc)} {pre post : List (Kernel.Op × UInt64)}
    {r : Enc × Option UInt64} (hs : kscanStream op es pre post = false)
    (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscan op rev s t n seg es pre post = .ok r) (hn : n ≠ 0) : r.2.isSome := by
  obtain ⟨-, -, -, -, -, -, out₀, out, hos₀, hp, -, he, -⟩ := raw_kscanChain op rev s t w ht n seg es pre post r hs hF h
  have hos : out.size = n.toNat := (Kernel.chainAll_ok hp).1.trans hos₀
  rw [he]
  have hn' : n.toNat ≠ 0 := fun h0 => hn (USize.toNat_inj.mp (by simpa using h0))
  have hp : out.size - 1 < out.size := by omega
  rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem hp]; rfl

/-- **`expandB` builds `expand`**, from `expand`'s own answer: `K` holds the group count `Kv`, `w` the widths `wv` (no
    null), `expand Kv wv = .ok (Tv, G0, uc)`, and the last prefix word is below `2^63` (`expand` reads it as `lastCount`,
    clamped at `0`; `expandB` reads the word). `kk` continues with registers holding `Tv`, `G0`, `uc`. -/
def ExpandSpec : Prop := ∀ {Kv Tv : USize} {wv G0 uc : Enc} {fg : Array Fun × Array Fun} {rs : Array Val} {K w : Nat}
    {kk : Nat × Nat × Nat → Bld (Array Nat)} {out : Array Val},
    rs[K]? = some (.size Kv) → rs[w]? = some (Reg.put wv) → hasNul wv = false →
    (∀ P, colPrefix .add Kv wv = .ok P → 0 < Kv.toNat → ((P.raw .i64 Kv)[Kv.toNat - 1]?.getD 0).toNat < 2 ^ 63) →
    expand Kv wv = .ok (Tv, G0, uc) → Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (ys : Array Val) (a b c : Nat), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → [a, b, c].mapM (fun i => (rs ++ ys)[i]?) =
        some [.size Tv, Reg.put G0, Reg.put uc] → ∃ fg', Builds abiOf fg2 fg' (kk (a, b, c)) (rs ++ ys) out) →
    ∃ fg', Builds abiOf fg fg' (expandB K w >>= kk) rs out

/-- **`lastCount` of a prefix sum is its `kscan`'s fold word** (`0` at no rows): what a plan reads as the count `T` where
    the model reads `lastCount`, the last prefix word being below `2^63`. -/
theorem lastCount_kscan {Kv : USize} {wv P z0 : Enc} {r0 : Enc × Option UInt64} (hP : colPrefix .add Kv wv = .ok P)
    (hwn : hasNul wv = false) (hlt : 0 < Kv.toNat → ((P.raw .i64 Kv)[Kv.toNat - 1]?.getD 0).toNat < 2 ^ 63)
    (hz0 : colConst Kv 0 = .ok z0) (hk0 : kscan .add false .i64 .i64 Kv (some z0) [(Kv, z0), (Kv, wv)] [] [] = .ok r0) :
    (lastCount Kv P (colPrefix_closed hP (hF := Or.inr hwn)).2.1 (colPrefix_closed hP (hF := Or.inr hwn)).2.2).toUSize =
      if Kv = 0 then 0 else (r0.2.getD 0).toUSize + 0 := by
  obtain ⟨z0', r0', hz0', hk0', hr0e⟩ := colPrefix_kscan hP
  obtain rfl : z0 = z0' := Except.ok.inj (hz0.symm.trans hz0')
  obtain rfl : r0 = r0' := Except.ok.inj (hk0.symm.trans hk0')
  have hf : ∃ md pk, P = .foR md pk := hr0e ▸ kscan_foR hk0
  by_cases h0 : Kv = 0
  · have := lastCount_eq (colPrefix_closed hP (hF := Or.inr hwn)).2.1 (colPrefix_closed hP (hF := Or.inr hwn)).2.2 hf
      (x := 0) (by omega) (fun h => by simp [h0] at h) (fun _ => rfl)
    rw [this]; simp [h0]; rfl
  · have hk : 0 < Kv.toNat := by
      have : Kv.toNat ≠ 0 := fun h => h0 (USize.toNat_inj.mp (by simpa using h))
      omega
    have hl := kscan_last (w := 8) rfl (kscanStream_ne (by decide) _ _ _) (colPrefix_hF hz0 (Or.inr hwn)) hk0
    rw [hr0e] at hl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl
    have := lastCount_eq (colPrefix_closed hP (hF := Or.inr hwn)).2.1 (colPrefix_closed hP (hF := Or.inr hwn)).2.2 hf
      (x := ((P.raw .i64 Kv)[Kv.toNat - 1]?.getD 0).toNat) (hlt hk)
      (fun _ => by simp) (fun h => absurd h (by omega))
    rw [if_neg h0, hl, this]
    rw [USize.add_zero]; exact USize.ofNat_uInt64ToNat _

/-- **`expand`'s kernel answers**: `expand Kv wv = .ok (Tv, G0, uc)` names each kernel call `expandB_builds` asks — the
    prefix sum `r0` (its fold word the count `Tv`), the offsets `oc`, the scatter `scx`, its `max` prefix `r1`, the
    groups `G0`, `g1 = oc[G0]` and `uc = pos - g1`. -/
theorem expand_kernels {Kv Tv : USize} {wv G0 uc : Enc} (hwn : hasNul wv = false)
    (hlt : ∀ P, colPrefix .add Kv wv = .ok P → 0 < Kv.toNat → ((P.raw .i64 Kv)[Kv.toNat - 1]?.getD 0).toNat < 2 ^ 63)
    (h : expand Kv wv = .ok (Tv, G0, uc)) :
    ∃ (z0 oc scx z1 g1 : Enc) (r0 r1 : Enc × Option UInt64) (f0 f2 : Option UInt64),
      colConst Kv 0 = .ok z0 ∧ kscan .add false .i64 .i64 Kv (some z0) [(Kv, z0), (Kv, wv)] [] [] = .ok r0 ∧
      (Kv ≠ 0 → r0.2.isSome) ∧ Tv = (if Kv = 0 then 0 else (r0.2.getD 0).toUSize + 0) ∧
      kscan .sub false .i64 .i64 Kv none [(Kv, r0.1), (Kv, wv)] [] [] = .ok (oc, f0) ∧
      kscatter .max Kv oc .pos (Tv + 1) 0 = .ok scx ∧ colConst (Tv + 1) 0 = .ok z1 ∧
      kscan .max false .i64 .i64 (Tv + 1) (some z1) [(Tv + 1, z1), (Tv + 1, scx)] [] [] = .ok r1 ∧
      (Tv + 1 ≠ 0 → r1.2.isSome) ∧ kgather Tv .pos (Tv + 1) r1.1 = .ok G0 ∧ kgather Tv G0 Kv oc = .ok g1 ∧
      kscan .sub false .i64 .i64 Tv none [(Tv, .pos), (Tv, g1)] [] [] = .ok (uc, f2) := by
  unfold expand at h
  split at h; · cases h
  rename_i P hP
  simp only [expandNote] at h
  split at h; · cases h
  obtain ⟨T, hT⟩ : ∃ T, lastCount Kv P (colPrefix_closed hP (hF := Or.inr hwn)).2.1
      (colPrefix_closed hP (hF := Or.inr hwn)).2.2 = T := ⟨_, rfl⟩
  rw [hT] at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hoe : colMap .sub Kv P wv with
  | error e => rw [hoe] at h; cases h
  | ok o =>
  rw [hoe] at h; simp only [Except.bind] at h
  cases hsce : kscatter .max Kv o .pos (T.toUSize + 1) 0 with
  | error e => rw [hsce] at h; cases h
  | ok sc =>
  rw [hsce] at h; simp only [Except.bind] at h
  cases hP1 : colPrefix .max (T.toUSize + 1) sc with
  | error e => rw [hP1] at h; cases h
  | ok P1 =>
  rw [hP1] at h; simp only [Except.bind] at h
  cases hGe : kgather T.toUSize .pos (T.toUSize + 1) P1 with
  | error e => rw [hGe] at h; cases h
  | ok G =>
  rw [hGe] at h; simp only [Except.bind] at h
  cases hg1 : kgather T.toUSize G Kv o with
  | error e => rw [hg1] at h; cases h
  | ok g1 =>
  rw [hg1] at h; simp only [Except.bind] at h
  cases hue : colMap .sub T.toUSize .pos g1 with
  | error e => rw [hue] at h; cases h
  | ok u =>
  rw [hue] at h; simp only [Except.bind] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨z0, r0, hz0, hk0, hr0e⟩ := colPrefix_kscan hP
  obtain ⟨z1, r1, hz1, hk1, hr1e⟩ := colPrefix_kscan hP1
  obtain ⟨f0, ho⟩ := colMap_kscan hoe
  obtain ⟨f2, hu⟩ := colMap_kscan hue
  have hNsc : hasNul sc = false := Verify.kscatter_plain hsce rfl
  have hr0 : Kv ≠ 0 → r0.2.isSome := kscan_last_isSome (w := 8) rfl (kscanStream_ne (by decide) _ _ _)
    (colPrefix_hF hz0 (Or.inr hwn)) hk0
  have hr1 : T.toUSize + 1 ≠ 0 → r1.2.isSome := kscan_last_isSome (w := 8) rfl (kscanStream_ne (by decide) _ _ _)
    (colPrefix_hF hz1 (Or.inr hNsc)) hk1
  have hT' := lastCount_kscan hP hwn (hlt P hP) hz0 hk0
  rw [hT] at hT'
  rw [← hr0e] at ho; rw [← hr1e] at hGe
  exact ⟨z0, o, sc, z1, g1, r0, r1, f0, f2, hz0, hk0, hr0, hT', ho, hsce, hz1, hk1, hr1, hGe, hg1, hu⟩

theorem expandB_spec : ExpandSpec := by
  intro Kv Tv wv G0 uc fg rs K w kk out hK hw hwn hlt h hfo hkk
  obtain ⟨z0, oc, scx, z1, g1, r0, r1, f0, f2, hz0, hk0, hr0, hT, ho, hsc, hz1, hk1, hr1, hG, hg1, hu⟩ :=
    expand_kernels hwn hlt h
  exact expandB_builds hK hw hz0 hk0 hr0 hT ho hsc hz1 hk1 hr1 hG hg1 hu hfo hkk

/-- **`Vals.cells`'s kernel answers**: its prefix sum `P`, `lo = P - w` and `hi = P` (a `.first` copy), the payload and
    count kept. -/
theorem cells_kernels {B : Obj} {n T : USize} {w : Enc} {pay : Vals B T} {Y : Vals (.arr B) n}
    (hY : Vals.cells n w pay = .ok Y) : ∃ (P : Enc) (lo hi : Arr .i64 n) (f7 f6 : Option UInt64),
      Y = ⟨T, lo, hi, pay⟩ ∧ colPrefix .add n w = .ok P ∧
      kscan .sub false .i64 .i64 n none [(n, P), (n, w)] [] [] = .ok (lo.enc, f7) ∧
      kscan .first false .i64 .i64 n none [(n, P)] [] [] = .ok (hi.enc, f6) := by
  simp only [Vals.cells, Bind.bind] at hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨P, hP, hY⟩ := hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨lo, hlo, hY⟩ := hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨hi, hhi, hY⟩ := hY
  cases hY
  obtain ⟨f7, h7⟩ := colMap_kscan (colArr_ok hlo)
  unfold scanArr at hhi; split at hhi
  · rename_i r hr; cases hhi; exact ⟨P, lo, _, f7, r.2, rfl, hP, h7, hr⟩
  · cases hhi

/-- **`Opt.maskWith big x`'s kernel answer**: the `min` of `big` and `x` in lock step. -/
theorem maskWith_kernel {n : USize} {big : Enc} {x : Arr .i64 n} {y : Opt .i64 n} (h : Opt.maskWith big x = .ok y) :
    ∃ f, kscan .min false .i64 .i64 n none [(n, big), (n, x.enc)] [] [] = .ok (y.enc, f) := by
  unfold Opt.maskWith at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  rename_i e he
  split at h
  case h_2 => cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h; exact colMap_kscan he

/-! ### `groupsB`'s counts (`groupsW`): a plan function reading two enclosing registers

The body reads `R.n` and the group count `K` from the enclosing block, which `funW_builds` takes as it is: `hT` is `Typed
rs.size` of the body at `Q = True`, and `Typed.mapBAny`, `Typed.scatterB`, `Typed.u64B` type a read of a captured count by
the kernel call that declares it. -/

theorem Free.constB (n fill : Nat) : Free (Plan.constB n fill) := by unfold Plan.constB; free

theorem Free.wordsB (n : Nat) (w : UInt64) : Free (Plan.wordsB n w) := by unfold Plan.wordsB; free

theorem Grows.groupsW (nr K n : Nat) (ws : List Nat) : Grows (Plan.groupsW nr K n ws) := by
  unfold Plan.groupsW
  split
  · exact (Grows.call1 _ _).bind fun _ => (Grows.constB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.scatterB _ _ _ _ _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
      (Grows.scatterB _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.pure _
  · exact Grows.throw _

theorem Typed.groupsW {m nr K N g p : Nat} (hN : m ≤ N) (hg : m ≤ g) (hp : m ≤ p) :
    Typed m (fun _ => True) (Plan.groupsW nr K N [g, p]) := by
  unfold Plan.groupsW
  dsimp only
  refine Typed.u64B.bind fun w _ => Typed.constB.bind fun nR hnR => (Typed.mapB hN hp hnR).bind fun o ho =>
    Typed.scatterB.bind fun cR hcR => Typed.wordsB.bind fun one _ => Typed.scatterB.bind fun sc hsc =>
    (Typed.mapBAny hsc hcR).bind fun cS hcS => (Typed.mapBAny hcR hcS).bind fun wv _ => Typed.pure trivial

/-- **`groupsW` builds `compGroups`' counts**: `nr` holds `R`'s row count `nv`, `N` the sorted rows' count `Nv`, `K` the
    group count `Kv`, `g` and `p` the groups and the permutation. Each kernel answer is a premise, as in `expandB_builds`:
    `hk` the constant column of `nv`, `ho` its `kscan .lt` against `p`, `hcR` the per-group sum of it, `h1`, `hsc` the
    group sizes, `hcS` and `hw` the two `kscan`s of the groups. `kk` continues with the count register and the three
    columns, holding `Kv`, `cR`, `cS`, `wc`. -/
theorem groupsW_builds {fg : Array Fun × Array Fun} {rs : Array Val} {nr N g p K : Nat} {nv Nv Kv : USize}
    {gv pe kc oc cR one sc cS wc : Enc} {f1 f2 f3 : Option UInt64} {kk : Nat × List Nat → Bld (Array Nat)}
    {out : Array Val} (hr : rs[nr]? = some (.size nv)) (hN : rs[N]? = some (.size Nv))
    (hg : rs[g]? = some (Reg.put gv)) (hp : rs[p]? = some (Reg.put pe)) (hK : rs[K]? = some (.size Kv))
    (hk : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) Nv nv.toUInt64 = .ok kc)
    (ho : kscan .lt false .i64 .i64 Nv none [(Nv, pe), (Nv, kc)] [] [] = .ok (oc, f1))
    (hcR : kscatter .add Nv gv oc Kv 0 = .ok cR)
    (h1 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) Nv 1 = .ok one)
    (hsc : kscatter .add Nv gv one Kv 0 = .ok sc)
    (hcS : kscan .sub false .i64 .i64 Kv none [(Kv, sc), (Kv, cR)] [] [] = .ok (cS, f2))
    (hw : kscan .mul false .i64 .i64 Kv none [(Kv, cR), (Kv, cS)] [] [] = .ok (wc, f3)) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (m : Nat) (es : List Nat) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → es.length = 3 →
      (m :: es).mapM (fun i => (rs ++ ys)[i]?) = some [.size Kv, Reg.put cR, Reg.put cS, Reg.put wc] →
      ∃ fg', Builds abiOf fg2 fg' (kk (m, es)) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (funW N [g, p] (groupsW nr K) >>= kk) rs out := by
  refine funW_builds (k := 3) (pv := #[.size Nv, Reg.put gv, Reg.put pe])
    (o := #[.size Kv, Reg.put cR, Reg.put cS, Reg.put wc]) (fun _ => reads_of (by simp [hN, hg, hp])) rfl ?_ ?_
    (fun n ws => Grows.groupsW _ _ _ _) hfo ?_
  · rw [show List.range' (rs.size + 1) [g, p].length = [rs.size + 1, rs.size + 2] from rfl]
    unfold Plan.groupsW
    dsimp only
    simp only [bind_assoc]
    have hn1 : (rs ++ #[Val.size Nv, Reg.put gv, Reg.put pe])[rs.size]? = some (.size Nv) := by simp
    have hg1 : (rs ++ #[Val.size Nv, Reg.put gv, Reg.put pe])[rs.size + 1]? = some (Reg.put gv) := by simp
    have hp1 : (rs ++ #[Val.size Nv, Reg.put gv, Reg.put pe])[rs.size + 2]? = some (Reg.put pe) := by simp
    have hr1 := get_app (xs := #[Val.size Nv, Reg.put gv, Reg.put pe]) hr
    have hK1 := get_app (xs := #[Val.size Nv, Reg.put gv, Reg.put pe]) hK
    refine Builds.bind1F (Free.call1 _ _) (u64B_builds hr1) fun w R1 hw1 hE1 => ?_
    up hE1 [hn1 hg1 hp1 hK1]
    refine Builds.bind1F (Free.constB _ _) (constB_builds hn1 hw1 hk) fun nR R2 hnR hE2 => ?_
    up hE2 [hn1 hg1 hp1 hK1]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn1 hp1 (enc_get_put _) hnR (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) ho) fun o R3 ho3 hE3 => ?_
    up hE3 [hn1 hg1 hK1]
    refine Builds.bind1F (Free.scatterB _ _ _ _ _ _) (scatterB_builds hn1 hg1 ho3 hK1 (by rop) hcR)
      fun cr R4 hcr4 hE4 => ?_
    up hE4 [hn1 hg1 hK1]
    refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds hn1 h1) fun on R5 hon hE5 => ?_
    up hE5 [hn1 hg1 hK1 hcr4]
    refine Builds.bind1F (Free.scatterB _ _ _ _ _ _) (scatterB_builds hn1 hg1 hon hK1 (by rop) hsc)
      fun s R6 hs6 hE6 => ?_
    up hE6 [hK1 hcr4]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hK1 hs6 (enc_get_put _) hcr4 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hcS) fun cs R7 hcs7 hE7 => ?_
    up hE7 [hK1 hcr4]
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hK1 hcr4 (enc_get_put _) hcs7 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hw) fun wr R8 hw8 hE8 => ?_
    up hE8 [hK1 hcr4 hcs7]
    simp only [pure_bind]
    exact ⟨fg, Builds.answerRegs ⟨rfl, [cr, cs, wr], rfl, rfl⟩ (tabsRegs_eq _) fun _ =>
      reads_of (by simp [TabB.regs, Cols.regs, Col.regs, hK1, hcr4, hcs7, hw8])⟩
  · rw [show List.range' (rs.size + 1) [g, p].length = [rs.size + 1, rs.size + 2] from rfl]
    exact Typed.groupsW (Nat.le_refl _) (Nat.le_succ _) (Nat.le_succ_of_le (Nat.le_succ _))
  · intro fg2 m es ys he hf ho' hlen hread
    exact hkk fg2 m es ys he hf ho' hlen hread

/-- `colConst` is the one `kscatter` of no row `constB` runs (its index and value columns of no row are read as none). -/
theorem _root_.Rel.colConst_eq (n : USize) (w : UInt64) :
    colConst n w = kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) n w := by
  have hv := wordsFoR_closed #[] (n := 0) rfl
  have hp : Enc.Valid 0 (.pos : Enc) := by simp [Enc.Valid]
  have hnp : hasNul (.pos : Enc) = false := by simp [hasNul]
  have hnw := hasNul_wordsFoR #[]
  obtain ⟨o1, h1⟩ : ∃ o, colConst n w = .ok o := by
    unfold colConst
    exact Rel.kscatter_ok hp hp hnp hnp (fun k hk => by simp at hk) (fun k hk => by simp at hk)
  obtain ⟨o2, h2⟩ : ∃ o, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) n w = .ok o :=
    Rel.kscatter_ok hv.1 hv.1 hnw hnw (fun k hk => by simp at hk) (fun k hk => by simp at hk)
  rw [h1, h2]
  unfold colConst at h1
  obtain ⟨ws1, fl1, e1, -, -, s1, -, -, c1, -⟩ := Rel.Verify.kscatter_ok _ _ _ _ _ _ h1
  obtain ⟨ws2, fl2, e2, -, -, s2, -, -, c2, -⟩ := Rel.Verify.kscatter_ok _ _ _ _ _ _ h2
  have : ws1 = ws2 := Array.ext (by rw [s1, s2]) fun j j1 j2 => by
    have a := (c1 j (by omega) (fun k hk => by simp at hk)).1
    have b := (c2 j (by omega) (fun k hk => by simp at hk)).1
    rw [Array.getElem?_eq_getElem j1] at a
    rw [Array.getElem?_eq_getElem j2] at b
    exact (Option.some.inj a).trans (Option.some.inj b).symm
  subst this
  rw [e1, e2]
  simp [hnp, hnw]

/-- **`groupsW` builds `compGroups`' counts**, from `compGroups`' own kernel calls. -/
theorem groupsW_spec {fg : Array Fun × Array Fun} {rs : Array Val} {nr N g p K : Nat} {nv Nv Kv : USize}
    {gv pe e one sc cR cS wc : Enc} {kk : Nat × List Nat → Bld (Array Nat)}
    {out : Array Val} (hr : rs[nr]? = some (.size nv)) (hN : rs[N]? = some (.size Nv))
    (hg : rs[g]? = some (Reg.put gv)) (hp : rs[p]? = some (Reg.put pe)) (hK : rs[K]? = some (.size Kv))
    (hn : ∃ k, colConst Nv nv.toUInt64 = .ok k ∧ ∃ o, colMap .lt Nv pe k = .ok o)
    (he : colMap .first Nv pe pe .i64 .i64 [] [(.gt, nv.toUInt64)] = .ok e) (hcR : kscatter .add Nv gv e Kv 0 = .ok cR)
    (h1 : colConst Nv 1 = .ok one) (hsc : kscatter .add Nv gv one Kv 0 = .ok sc)
    (hcS : colMap .sub Kv sc cR = .ok cS) (hw : colMap .mul Kv cR cS = .ok wc) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (m : Nat) (es : List Nat) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → es.length = 3 →
      (m :: es).mapM (fun i => (rs ++ ys)[i]?) = some [.size Kv, Reg.put cR, Reg.put cS, Reg.put wc] →
      ∃ fg', Builds abiOf fg2 fg' (kk (m, es)) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (funW N [g, p] (groupsW nr K) >>= kk) rs out := by
  obtain ⟨kc, hkc, o, ho⟩ := hn
  obtain ⟨f1, ho'⟩ := colMap_kscan ho
  obtain rfl : o = e := colMap_const_eq hkc ho he (fun w v h => by simpa [Op.eval] using h)
  obtain ⟨f2, hcS'⟩ := colMap_kscan hcS
  obtain ⟨f3, hw'⟩ := colMap_kscan hw
  exact groupsW_builds hr hN hg hp hK (by rw [← _root_.Rel.colConst_eq]; exact hkc) ho' hcR
    (by rw [← _root_.Rel.colConst_eq]; exact h1) hsc hcS' hw' hfo hkk

/-- **`groupsB` builds `Tab.compGroups`**: `R'`, `S'` hold `R`, `S` in `rs`, `R.compGroups S` answers `(N, p, g, f, K, cR,
    cS, wc)`; `kk` continues with registers holding them. The kernel facts `compGroups` leaves open (no totality lemma for
    them exists) are premises: `ascSeenB`'s `hz`, `hsc` over `N` and `g`, and the `.lt` column against `R.n`. -/
def GroupsSpec (A B C : Obj) : Prop := ∀ {R : Tab A B} {S : Tab B C} {R' S' : TabB} {fg : Array Fun × Array Fun}
    {rs : Array Val} {N K : USize} {p g f cR cS wc : Enc}
    {kk : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld (Array Nat)} {out : Array Val},
    ColsOf A R'.key → ColsOf B R'.val → ColsOf B S'.key → ColsOf C S'.val →
    R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
    S'.regs.mapM (fun i => rs[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)) →
    R.compGroups S = .ok (N, p, g, f, K, cR, cS, wc) →
    (∃ z, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok z ∧
      ∃ r, kscan .max false .i64 .i64 N (some z) [(N, z), (N, g)] [] [] = .ok r) →
    (∃ k, colConst N R.n.toUInt64 = .ok k ∧ ∃ o, colMap .lt N p k = .ok o) → Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (a b c d e f' g' h : Nat), (∃ x, fg2.1 = fg.1 ++ x) →
      GExt fg.2 fg2.2 → Ordered fg2.1 → Extends rs R → [a, b, c, d, e, f', g', h].mapM (fun i => R[i]?) =
        some [.size N, Reg.put p, Reg.put g, Reg.put f, .size K, Reg.put cR, Reg.put cS, Reg.put wc] →
      ∃ fg', Builds abiOf fg2 fg' (kk (a, b, c, d, e, f', g', h)) R out) →
    ∃ fg', Builds abiOf fg fg' (groupsB R' S' >>= kk) rs out

theorem groupsB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A B C : Obj) : GroupsSpec A B C := by
  intro R S R' S' fg rs N K p g f cR cS wc kk out hRk hRv hSk hSv hR hS hG hz hn hfo hkk
  unfold Tab.compGroups at hG
  dsimp only at hG
  split at hG
  · cases hG
  rename_i hov
  obtain ⟨-, -, hG⟩ := except_bind_ok hG
  obtain ⟨N0, hN0, hG⟩ := except_bind_ok hG
  obtain ⟨Z, hZ, hG⟩ := except_bind_ok hG
  obtain ⟨es, hes, hG⟩ := except_bind_ok hG
  obtain ⟨⟨vs, p0⟩, hka, hG⟩ := except_bind_ok hG
  obtain ⟨⟨k0, g0, f0⟩, hks, hG⟩ := except_bind_ok hG
  obtain ⟨e, he, hG⟩ := except_bind_ok hG
  obtain ⟨cR0, hcR, hG⟩ := except_bind_ok hG
  obtain ⟨one, h1, hG⟩ := except_bind_ok hG
  obtain ⟨sc, hsc, hG⟩ := except_bind_ok hG
  obtain ⟨cS0, hcS, hG⟩ := except_bind_ok hG
  obtain ⟨w0, hw, hG⟩ := except_bind_ok hG
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hG
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hG
  have hnm : R.n.toNat + S.n.toNat < 2 ^ 63 := by
    have := Nat.zero_le (R.n.toNat * S.n.toNat); omega
  have hNn : N0.toNat ≤ 2 ^ 63 := by rw [catRows_ok hN0]; omega
  have e1 : R'.regs = R'.n :: (Cols.regs R'.key ++ Cols.regs R'.val) := by simp [TabB.regs, Cols.regs_append]
  have e2 : S'.regs = S'.n :: (Cols.regs S'.key ++ Cols.regs S'.val) := by simp [TabB.regs, Cols.regs_append]
  rw [e1] at hR
  rw [e2] at hS
  obtain ⟨hn1, gR⟩ := mapM_get_cons hR
  obtain ⟨hn2, gS⟩ := mapM_get_cons hS
  obtain ⟨-, gRv⟩ := mapM_split (ColsOf.regs_length hRk R.key) gR
  obtain ⟨gSk, -⟩ := mapM_split (ColsOf.regs_length hSk S.key) gS
  obtain ⟨zc, oc, f', hzc, hoc⟩ := hc R.n S.n hnm
  unfold groupsB
  simp only [bind_assoc]
  refine Builds.bind2F (Free.catB _ _) (catB_builds hn1 hn2 hN0 hzc hoc) fun r1 r2 R2 hr1' hr2' hE => ?_
  dsimp only
  refine concatB_builds hc h63 B (x := R.val) (y := S.key) (z := Z) hRv hSk (mapM_extends hE gRv)
    (mapM_extends hE gSk) hr1' (hE hn1) (hE hn2) hZ hfo ?_
  intro fg2 cs' ys heC hfC hoC hs hr
  obtain ⟨zq, hzq, rr, hrr⟩ := hz
  refine ascSeenB_builds B (x := Z) (cs := cs') (L := Cols.regs cs') (n := r1) (ColsOf.shape B hRv hs) (regsOf_eq _) hr
    (get_app hr1') hes hNn hka hks hzq hrr hoC ?_
  intro fg3 ys2 a b c d he3 hf3 ho3 hread3
  obtain ⟨ha, hread3⟩ := mapM_get_cons hread3
  obtain ⟨hb, hread3⟩ := mapM_get_cons hread3
  obtain ⟨hc', hread3⟩ := mapM_get_cons hread3
  obtain ⟨hd, -⟩ := mapM_get_cons hread3
  refine groupsW_spec (nr := R'.n) (N := r1) (g := b) (p := d) (K := a) (get_app (get_app (hE hn1)))
    (get_app (get_app hr1')) hb hd ha hn he hcR h1 hsc hcS hw ho3 ?_
  intro fg4 m es' ys3 he4 hf4 ho4 hlen hread4
  match es', hlen with
  | [cr, cs, wr], _ =>
    simp only [pure_bind]
    obtain ⟨hm, hread4⟩ := mapM_get_cons hread4
    obtain ⟨hcr, hread4⟩ := mapM_get_cons hread4
    obtain ⟨hcs, hread4⟩ := mapM_get_cons hread4
    obtain ⟨hwr, -⟩ := mapM_get_cons hread4
    obtain ⟨e1, h1'⟩ := heC
    obtain ⟨e2, h2'⟩ := he3
    obtain ⟨e3, h3'⟩ := he4
    refine hkk fg4 _ r1 d b c a cr cs wr ⟨e1 ++ (e2 ++ e3), by rw [h3', h2', h1', Array.append_assoc, Array.append_assoc]⟩
      (by rw [hf3] at hf4; exact hfC.trans hf4) ho4 (fun h => get_app (get_app (get_app (hE h)))) ?_
    simp only [List.mapM_cons, List.mapM_nil, get_app (get_app (get_app hr1')), get_app hd, get_app hb, get_app hc',
      get_app ha, hcr, hcs, hwr]
    rfl

end Rel.Lang.Plan
