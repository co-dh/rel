module

public import Rel.Lang.PlanSpecCompSel
public import Rel.Lang.PlanSpecDiv
public import Rel.RepCataStep

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `ldivSelB` builds `Tab.ldivSel Tab.ldivOf` (PLAN-THM-E12, `LdivSelSpec`)

`ldivSelB d bits` is `funT4` of a body that chooses, as `compSelB` does, between two plan functions of the four
tables: `funT4 ldivBitsB` where `bitsWinB` holds, else `funT4 d`. `funT4_builds` is the step all three share. -/

namespace Rel.Lang.Plan

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

open Rel Rel.Kernel Rel.Verify

/-- **`funT4 nm b R' S' B' C'` builds what `b` builds** at the four tables renamed to fresh registers
    (`tabsAt_range`), when `b` grows and is typed: `funTab_builds` at four tables, each renamed table holding what its
    original holds. -/
theorem funT4_builds {A C : Obj} {Y : Tab A C} {K V : Cols} {nm : String}
    {b : TabB → TabB → TabB → TabB → Bld TabB} {R' S' B' C' : TabB} {v1 v2 v3 v4 : List Val}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hK : ColsOf A K) (hV : ColsOf C V) (hfo : Ordered fg.1) (hG : ∀ R S B C, Grows I (b R S B C))
    (hTy : ∀ {m : Nat} {R S B C : TabB}, AllGe m R.regs → AllGe m S.regs → AllGe m B.regs → AllGe m C.regs →
      Typed m (fun _ => True) (b R S B C))
    (h1 : R'.regs.mapM (fun i => rs[i]?) = some v1) (h2 : S'.regs.mapM (fun i => rs[i]?) = some v2)
    (h3 : B'.regs.mapM (fun i => rs[i]?) = some v3) (h4 : C'.regs.mapM (fun i => rs[i]?) = some v4)
    (hB : ∀ {R1 S1 B1 C1 : TabB} {rs' : Array Val} (kt : TabB → Bld (Array Nat)) (ot : Array Val),
      Cols.shape R1.key = Cols.shape R'.key → Cols.shape R1.val = Cols.shape R'.val →
      Cols.shape S1.key = Cols.shape S'.key → Cols.shape S1.val = Cols.shape S'.val →
      Cols.shape B1.key = Cols.shape B'.key → Cols.shape B1.val = Cols.shape B'.val →
      Cols.shape C1.key = Cols.shape C'.key → Cols.shape C1.val = Cols.shape C'.val →
      R1.regs.mapM (fun i => rs'[i]?) = some v1 → S1.regs.mapM (fun i => rs'[i]?) = some v2 →
      B1.regs.mapM (fun i => rs'[i]?) = some v3 → C1.regs.mapM (fun i => rs'[i]?) = some v4 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs' Rn →
        Cols.shape W.key = Cols.shape K → Cols.shape W.val = Cols.shape V → TabHolds W Y Rn →
        Builds abiOf I fg2 fg2 (kt W) Rn ot) →
      ∃ fg', Builds abiOf I fg fg' (b R1 S1 B1 C1 >>= kt) rs' ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape K → Cols.shape W.val = Cols.shape V →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (funT4 nm b R' S' B' C' >>= kk) rs out := by
  obtain ⟨Us, hUs, hsh, hrg⟩ := tabsAt_range [R', S', B', C'] rs.size []
  rw [List.append_nil] at hUs
  rcases Us with _ | ⟨U1, _ | ⟨U2, _ | ⟨U3, _ | ⟨U4, _ | ⟨U5, Us⟩⟩⟩⟩⟩ <;> simp at hsh
  obtain ⟨⟨s1k, s1v⟩, ⟨s2k, s2v⟩, ⟨s3k, s3v⟩, s4k, s4v⟩ := hsh
  let pv : List Val := v1 ++ (v2 ++ (v3 ++ v4))
  have hflat : ∀ W X Y Z : TabB, [W, X, Y, Z].flatMap TabB.regs = W.regs ++ (X.regs ++ (Y.regs ++ Z.regs)) := by
    simp
  have hpl : ([R', S', B', C'].flatMap TabB.regs).length = pv.length := by
    simp [pv, mapM_get_length h1, mapM_get_length h2, mapM_get_length h3, mapM_get_length h4]
  have ha : ∀ who, ([R', S', B', C'].flatMap TabB.regs).toArray.mapM (reg rs who) = .ok pv.toArray := fun _ =>
    reads_of (by rw [hflat, List.mapM_append, List.mapM_append, List.mapM_append, h1, h2, h3, h4]; rfl)
  have g : (U1.regs ++ (U2.regs ++ (U3.regs ++ U4.regs))).mapM (fun i => (rs ++ pv.toArray)[i]?) = some pv := by
    rw [← hflat, hrg, hpl]; exact mapM_range_append rs pv
  obtain ⟨g1, g⟩ := mapM_split ((TabB.regs_length_of_shape s1k s1v).trans (mapM_get_length h1)) g
  obtain ⟨g2, g⟩ := mapM_split ((TabB.regs_length_of_shape s2k s2v).trans (mapM_get_length h2)) g
  obtain ⟨g3, g4⟩ := mapM_split ((TabB.regs_length_of_shape s3k s3v).trans (mapM_get_length h3)) g
  have hge : ∀ U ∈ [U1, U2, U3, U4], AllGe rs.size U.regs := fun U hU a ha => by
    have : a ∈ [U1, U2, U3, U4].flatMap TabB.regs := List.mem_flatMap.2 ⟨U, hU, ha⟩
    rw [hrg, List.mem_range'_1] at this; omega
  refine funTab_builds (Us := [U1, U2, U3, U4]) (pv := pv.toArray) (.shape hK) (.shape hV) ha hUs hfo ?_
    (hTy (hge U1 (by simp)) (hge U2 (by simp)) (hge U3 (by simp)) (hge U4 (by simp)))
    (fun kt ot hk => hB kt ot s1k s1v s2k s2v s3k s3v s4k s4v g1 g2 g3 g4 hk) hkk
  intro Ts
  rcases Ts with _ | ⟨T1, _ | ⟨T2, _ | ⟨T3, _ | ⟨T4, _ | ⟨T5, Ts⟩⟩⟩⟩⟩ <;> try exact Grows.throw _
  exact hG T1 T2 T3 T4

/-- **`colCatB` builds `colCat`**: `catB` (its kernel answers from `TagOff`), then `concatB` of the two one-column sides
    (`concatAtom_builds` at `colCat`'s answer read as the one `kscan .first` stream `hk`, which `colCat`'s `kscatter`
    and `.add` do not state), then `col1`. `kk` continues with the registers of the count `N` and the column `c`. -/
theorem colCatB_builds (hT : TagOff) {n₁ n₂ a b : Nat} {n1v n2v N : USize} {av bv c : Enc} {fg : Array Fun × Array Fun}
    {rs out : Array Val} {kk : Nat × Nat → Bld (Array Nat)} (hfo : Ordered fg.1)
    (h1 : rs[n₁]? = some (.size n1v)) (h2 : rs[n₂]? = some (.size n2v))
    (ha : rs[a]? = some (Reg.put av)) (hb : rs[b]? = some (Reg.put bv)) (hlt : n1v.toNat + n2v.toNat < 2 ^ 63)
    (hc : colCat n1v n2v av bv = .ok (N, c))
    (hk : ∃ f, kscan .first false .i64 .i64 N none [(n1v, av), (n2v, bv)] [] [] = .ok (c, f))
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (r1 r2 : Nat), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → Extends rs R → R[r1]? = some (.size N) → R[r2]? = some (Reg.put c) →
      ∃ fg', Builds abiOf I fg2 fg' (kk (r1, r2)) R out) :
    ∃ fg', Builds abiOf I fg fg' (colCatB n₁ n₂ a b >>= kk) rs out := by
  unfold colCat at hc
  obtain ⟨p, hp, hc⟩ := except_bind_ok hc
  obtain ⟨zc, oc, f0, hzc, hoc, -⟩ := hT n1v n2v hlt
  have hNp : p = N := by
    obtain ⟨sh, -, hc⟩ := except_bind_ok hc
    obtain ⟨m, -, hc⟩ := except_bind_ok hc
    obtain ⟨m2, -, hc⟩ := except_bind_ok hc
    obtain ⟨m3, -, hc⟩ := except_bind_ok hc
    have := (Except.ok.inj hc); simp only [Prod.mk.injEq] at this; exact this.1
  subst hNp
  obtain ⟨f, hf⟩ := hk
  unfold colCatB
  simp only [bind_assoc]
  refine Builds.bind2F (Free.catB _ _) (catB_builds h1 h2 hp hzc hoc) fun r1 r2 R2 hr1 hr2 hE => ?_
  refine concatAtom_builds (ev := av) (ev' := bv) (ov := c) (f := f) (by simp [Col.regs, hE ha])
    (by simp [Col.regs, hE hb]) hr1 (hE h1) (hE h2) hf hfo ?_
  intro fg3 cs' ys he hfe ho hs hr
  rcases cs' with _ | ⟨d, _ | ⟨d', cs'⟩⟩ <;> simp [Cols.shape] at hs
  cases d <;> simp [Col.shape] at hs
  simp only [Cols.regs, Col.regs, List.append_nil] at hr
  obtain ⟨hr, -⟩ := mapM_get_cons hr
  simp only [col1, pure_bind]
  exact hkk fg3 _ r1 _ he hfe ho (fun h => get_app (hE h)) (get_app hr1) hr

/-- **`code2B` builds `Vals.code2`'s answer** `hc`: `code2B_builds` with the model's kernel answers read off the
    unfolded `Vals.code2` (as `compBitsBody_builds` does for its one `code2`); `hP` is `CompBitsPre`'s `CodePre` clause. -/
theorem code2B_ok (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A : Obj) {a b : USize}
    {x : Vals A a} {y : Vals A b} {xs ys : Cols} {fg : Array Fun × Array Fun} {rs : Array Val} {n₁ n₂ : Nat}
    {k : USize} {e1 e2 : Enc} {Zs : (N : USize) × Vals A N × Enc}
    {kk : Nat × Nat × Nat × Nat × Cols × Nat → Bld (Array Nat)} {out : Array Val}
    (hxs : ColsOf A xs) (hys : ColsOf A ys) (hx : (Cols.regs xs).mapM (fun i => rs[i]?) = some x.regVals)
    (hy : (Cols.regs ys).mapM (fun i => rs[i]?) = some y.regVals) (h1 : rs[n₁]? = some (.size a))
    (h2 : rs[n₂]? = some (.size b)) (hlt : a.toNat + b.toNat < 2 ^ 63) (hc : Vals.code2 x y = .ok (k, e1, e2, Zs))
    (hP : ∀ N Z, catRows a b = .ok N → ValsB.concat N x y = .ok Z → CodePre Z) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (a' b' c' d' : Nat) (zs : Cols) (e' : Nat),
      (∃ x, fg2.1 = fg.1 ++ x) → GExt I fg fg2 → Ordered fg2.1 → Extends rs R → Cols.shape zs = Cols.shape xs →
      (Cols.regs zs).mapM (fun i => R[i]?) = some Zs.2.1.regVals →
      [a', b', c', d', e'].mapM (fun i => R[i]?) =
        some [.size k, Reg.put e1, Reg.put e2, .size Zs.1, Reg.put Zs.2.2] →
      ∃ fg', Builds abiOf I fg2 fg' (kk (a', b', c', d', zs, e')) R out) :
    ∃ fg', Builds abiOf I fg fg' (code2B n₁ n₂ xs ys >>= kk) rs out := by
  unfold Vals.code2 at hc
  obtain ⟨N, hp, h2a⟩ := except_bind_ok hc
  obtain ⟨sh, hsh, h2b⟩ := except_bind_ok h2a
  obtain ⟨Z, hZ, h2c⟩ := except_bind_ok h2b
  obtain ⟨⟨k2, c2, rep2⟩, hcz, h2d⟩ := except_bind_ok h2c
  obtain ⟨e1', hg1, h2e⟩ := except_bind_ok h2d
  obtain ⟨e2', hg2, h2f⟩ := except_bind_ok h2e
  unfold Vals.code at hcz
  obtain ⟨esZ, hesZ, hcz⟩ := except_bind_ok hcz
  obtain ⟨⟨vsZ, pZ⟩, haZ, hcz⟩ := except_bind_ok hcz
  obtain ⟨⟨kZ, gZ, fZ⟩, hkZ, hcz⟩ := except_bind_ok hcz
  obtain ⟨cZ, hcZ, hcz⟩ := except_bind_ok hcz
  obtain ⟨dZ, hdZ, hcz⟩ := except_bind_ok hcz
  have hi1 := Except.ok.inj hcz
  simp only [Prod.mk.injEq] at hi1
  obtain ⟨rfl, rfl, rfl⟩ := hi1
  have hi2 := Except.ok.inj h2f
  simp only [Prod.mk.injEq] at hi2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hi2
  obtain ⟨zz, hzz, rr, hrr⟩ := hP N Z hp hZ esZ vsZ pZ kZ gZ fZ hesZ haZ hkZ
  exact code2B_builds hT h63 A hxs hys hx hy h1 h2 hlt hp hZ hsh hesZ haZ hkZ hzz hrr hcZ hdZ hg1 hg2 hfo hkk


/-- `kscatter` reads its payload `e` as a valid column. -/
theorem kscatter_valid_e {op : Kernel.Op} {m n : USize} {ix e o : Enc} {fill : UInt64}
    (h : kscatter op m ix e n fill = .ok o) : Enc.Valid m e := by
  unfold kscatter at h
  split at h; · cases h
  cases hi : foRWords "scatter: ix" m ix with
  | error s => rw [hi] at h; cases h
  | ok is' =>
    cases he : foRWords "scatter: e" m e with
    | error s => rw [hi, he] at h; cases h
    | ok es' => exact (foRWords_valid _ _ _).2 _ he

/-- A valid column holding no null is `Enc.WF` at `i64`. -/
theorem wf_of_valid_plain {n : USize} {e : Enc} (hv : Enc.Valid n e) (hN : hasNul e = false) : Enc.WF .i64 n e := by
  cases e with
  | foR md pk =>
    exact hv.wf (by decide) (fun h => absurd h (by decide)) fun b hb hn => by
      rw [hasNul_foR_false.1 hN b hb] at hn; cases hn
  | pos => simp [Enc.WF]

/-- **`colCat` as a `kscan .first` stream** (`colCatB_builds`' `hk`): the `kscatter`/`.add` of the two shifted columns is
    the one concatenation of their words. -/
theorem colCat_scan {n₁ n₂ N : USize} {a b c : Enc} (h : colCat n₁ n₂ a b = .ok (N, c)) (ha : hasNul a = false)
    (hb : hasNul b = false) :
    ∃ f, kscan .first false .i64 .i64 N none [(n₁, a), (n₂, b)] [] [] = .ok (c, f) := by
  have hraw := colCat_raw h ha hb
  unfold colCat at h
  obtain ⟨N', hcat, h⟩ := except_bind_ok h
  obtain ⟨sh, hsh, h⟩ := except_bind_ok h
  obtain ⟨s1, hs1, h⟩ := except_bind_ok h
  obtain ⟨s2, hs2, h⟩ := except_bind_ok h
  obtain ⟨o', ho, h⟩ := except_bind_ok h
  have h' := Except.ok.inj h; simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hWa := wf_of_valid_plain (kscatter_valid_e hs1) ha
  have hWb := wf_of_valid_plain (kscatter_valid_e hs2) hb
  have hNn := catRows_ok hcat
  have hW : ∀ p ∈ [(n₁, a), (n₂, b)], Enc.WF .i64 p.1 p.2 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption
  obtain ⟨hco, -, -, hsz, -⟩ := colMap_enc ho
  refine ⟨_, (kscan_stream (w := 8) rfl (by decide) hW (by simp) (by simpa using hNn.symm)).trans
    (congrArg Except.ok (Prod.ext ?_ rfl))⟩
  refine Eq.trans ?_ hco.symm
  have hn1 := hasNul_flags hWa
  have hn2 := hasNul_flags hWb
  rw [ha] at hn1; rw [hb] at hn2
  have hnul : ((streamNul [(n₁, a), (n₂, b)]).any (· != 0)) = false := by
    simp [streamNul, Array.any_append, ← hn1, ← hn2]
  have hsr : streamRaw .i64 [(n₁, a), (n₂, b)] = Enc.raw .i64 n₁ a ++ Enc.raw .i64 n₂ b := by simp [streamRaw]
  unfold streamEnc
  rw [hnul]
  simp only [Bool.false_eq_true, if_false]
  congr 1
  have hsa := raw_size_wf (s := .i64) (by decide) hWa
  have hsb := raw_size_wf (s := .i64) (by decide) hWb
  refine Array.ext (by simp [hsr, hsz, hsa, hsb, hraw.1]) fun i h1 h2 => ?_
  have e := hraw.2 i (by omega)
  rw [Array.getElem?_eq_getElem h2, Option.getD_some] at e
  simp only [Array.getElem_map, hsr, cutBit, show (QAtomicType.i64 = .u1) = False from by decide, if_false, e]
  by_cases hi : i < n₁.toNat
  · rw [if_pos hi, Array.getElem_append_left (by omega), Array.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [if_neg hi, Array.getElem_append_right (by omega), Array.getElem?_eq_getElem (by omega), Option.getD_some]
    simp [hsa]

/-- The mask `colMap .eq` of a null-free count column against `0` is the plan's `kscan .eq` against the zero column, and
    `whereCol` of it agrees with the plan's `whereB` (its words are `0`/`1`, `whereCol_agree`). -/
theorem eqZero_total {kb : USize} {cnt m : Enc} (hc : hasNul cnt = false)
    (h : colMap .first kb cnt cnt .i64 .i64 [] [(.eq, 0)] = .ok m) :
    (∃ w0 f, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) kb 0 = .ok w0 ∧
      kscan .eq false .i64 .i64 kb none [(kb, cnt), (kb, w0)] [] [] = .ok (m, f)) ∧
    ∀ E eb, whereCol kb m = .ok (E, eb) → WhereAgree kb E m eb := by
  obtain ⟨md, pk, hk⟩ := colConst_ok kb 0
  obtain ⟨hs, hv⟩ := colMap_post h
  have hm := (colMap_closed (by simp [kscanStream]) h (Or.inl rfl)).2.2
  refine ⟨?_, fun E eb hw => whereCol_agree hs hm (fun i hi => ?_) hw⟩
  · obtain ⟨f, hf⟩ := colMap_const_kscan (op := .eq) hk h hc
      (fun w v hv => by
        simp only [Kernel.Op.eval] at hv ⊢; obtain rfl := Except.ok.inj hv
        congr 1
        cases h : (w == 0) <;> cases h' : (0 == w) <;> first | rfl | (exfalso; first
          | (have e := beq_iff_eq.mp h; subst e; simp at h')
          | (have e := beq_iff_eq.mp h'; subst e; simp at h)))
      (fun x y v hv => ⟨_, rfl⟩) (fun _ => by simp [kscanStream]) rfl
    exact ⟨_, f, (colConst_eq _ _).symm.trans hk, hf⟩
  · have hv' := hv i hi
    simp only [Kernel.Op.eval, Except.ok.injEq] at hv'
    rw [← hv']
    cases (0 == (cnt.raw .i64 kb)[i]?.getD 0) <;> simp [Kernel.Op.w]

/-- **The groups of no `R` row are `UB`'s**: `ldivMat`'s `E` (the zero counts of `cnt`, the per-group count of the `n₁`
    codes of `x = R.val`) is at most `n₂`, the rows of `y = UB.val`, because each such group is a code of `y`. -/
theorem ldiv_E_le {n₁ n₂ kb E : USize} {A : Obj} {x : Vals A n₁} {y : Vals A n₂} {bR bU cnt c1 mk eb : Enc}
    {Z : (N : USize) × Vals A N × Enc} (hx : Vals.WF x) (hy : Vals.WF y) (h2 : Vals.code2 x y = .ok (kb, bR, bU, Z))
    (hc1 : colConst n₁ 1 = .ok c1) (hcnt : kscatter .add n₁ bR c1 kb 0 = .ok cnt)
    (hmk : colMap .first kb cnt cnt .i64 .i64 [] [(.eq, 0)] = .ok mk) (hwh : whereCol kb mk = .ok (E, eb)) :
    E.toNat ≤ n₂.toNat := by
  obtain ⟨cx, cy, -, hcx, -, -, -, -, hG⟩ := Vals.code2_spec h2 hx hy
  have hU64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hn1 := n₁.toNat_lt_size
  have hcw : ∀ q < n₁.toNat, (Enc.raw .i64 n₁ c1)[q]?.getD 0 = if (fun _ => true) q then 1 else 0 := fun q hq => by
    rw [colConst_raw hc1]; simp [hq]
  have hcnt' := scatter_add_count hcnt (colConst_plain hc1).2 cx (fun _ => true)
    (fun q hq => (hcx q hq).1) (fun q hq => by have := (hcx q hq).2; have := kb.toNat_lt_size; omega) hcw
  obtain ⟨hs, hv⟩ := colMap_post hmk
  have hmw : ∀ i < kb.toNat, (Enc.raw .i64 kb mk)[i]?.getD 0 ≠ 0 ↔ (Enc.raw .i64 kb cnt)[i]?.getD 0 = 0 := fun i hi => by
    have hv' := hv i hi
    simp only [Kernel.Op.eval, Except.ok.injEq] at hv'
    rw [← hv']
    cases h : (0 == (Enc.raw .i64 kb cnt)[i]?.getD 0)
    · have : (Enc.raw .i64 kb cnt)[i]?.getD 0 ≠ 0 := fun e => by simp [e] at h
      simp [Kernel.Op.w, this]
    · have := beq_iff_eq.mp h
      simp [Kernel.Op.w, ← this]
  have hb : ∀ i < kb.toNat, (Enc.raw .i64 kb mk)[i]?.getD 0 < 2 := fun i hi => by
    have hv' := hv i hi
    simp only [Kernel.Op.eval, Except.ok.injEq] at hv'
    rw [← hv']
    cases (0 == (Enc.raw .i64 kb cnt)[i]?.getD 0) <;> simp [Kernel.Op.w]
  have hlen := congrArg List.length (whereCol_spec hwh hb)
  rw [List.length_map, Array.length_toList, whereCol_size hwh] at hlen
  rw [hlen]
  have hsub : (List.range kb.toNat).filter (fun i => (Enc.raw .i64 kb mk)[i]?.getD 0 ≠ 0) ⊆
      (List.range n₂.toNat).map (fun j => cy j) := fun G hGm => by
    obtain ⟨hGr, hGp⟩ := List.mem_filter.1 hGm
    have hGk := List.mem_range.1 hGr
    rw [decide_eq_true_iff, hmw G hGk, hcnt' G hGk] at hGp
    have hcz : ((List.range n₁.toNat).countP fun q => cx q == G && true) = 0 := by
      have hle := List.countP_le_length (p := fun q => cx q == G && true) (l := List.range n₁.toNat)
      rw [List.length_range] at hle
      have hlt : ((List.range n₁.toNat).countP fun q => cx q == G && true) < 2 ^ 64 := by omega
      have := congrArg UInt64.toNat hGp
      rw [toNat_toUInt64 hlt] at this
      simpa using this
    obtain ⟨t, -, hex, -, -⟩ := hG G hGk
    rcases hex with ⟨i, hi⟩ | ⟨j, hj⟩
    · exfalso
      have := List.countP_eq_zero.1 hcz i (List.mem_range.2 i.2)
      simp [hi] at this
    · exact List.mem_map.2 ⟨j, List.mem_range.2 j.2, hj⟩
  have := Rel.nodup_length_le (List.nodup_range.filter _ : List.Nodup _) hsub
  simpa using this

/-- The kernel facts `ldivBitsB_builds` leaves open for `Tab.ldivBits R S UB UC` (`CodePre` of the joined sides,
    `bitMatrix`'s, `Tab.ofBits`' and the `eq` mask's agreement with the plan are `codePre_total`, `bitMatrixAgree_total`,
    `matAgree_total`, `eqZero_total`; `R.n + S.n < 2^63` is `compGroups`' guard): the `2^63` bounds of the `code2` joins
    over `UB`, `UC` (`colCat`'s stream is `colCat_scan`), and `R`, `UB` `Tab.WF`, from which the count `E` of the groups
    no `R` row holds is at most `UB.n` (`ldiv_E_le`), so `R.n + E` stays below `2^63`. -/
def LdivBitsPre {A B C : Obj} (R : Tab A B) (S : Tab A C) (UB : Tab B B) (UC : Tab C C) : Prop :=
  R.n.toNat + UB.n.toNat < 2 ^ 63 ∧ S.n.toNat + UC.n.toNat < 2 ^ 63 ∧ R.WF ∧ UB.WF

/-- A successful selector supplies both signed row bounds. The operand and universe supply their well-formedness. -/
theorem ldivBitsPre_of_ldivSel {A B C : Obj} {R : Tab A B} {S : Tab A C} {UB : Tab B B} {UC : Tab C C}
    {d : Tab A B → Tab A C → Tab B B → Tab C C → Except String (Tab B C)} {bits : Nat} {U : Tab B C}
    (h : Tab.ldivSel d bits R S UB UC = .ok U) (hR : R.WF) (hUB : UB.WF) : LdivBitsPre R S UB UC :=
  let ⟨hB, hC⟩ := Tab.ldivRowsOk_of_ldivSel h
  ⟨hB, hC, hR, hUB⟩

/-- **`ldivBitsB` builds `Tab.ldivBits`** (as `compBitsBody_builds`): the chain is `ldivMat`'s binds, each by its `_builds`:
    three `code2B`, `USize.add`, `scatterB`, `mapB`, `whereB`, four `colCatB`, `csrB`, `bitMatrixB`, `kbitrows` (`callK`),
    `ofBitsB`; the answers they run are read off `ldivBits = .ok`, the facts that are not (`LdivBitsPre`) are premises. -/
theorem ldivBitsB_builds (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B C : Obj}
    {R : Tab A B} {S : Tab A C} {UB : Tab B B} {UC : Tab C C} {T' : Tab B C} {R' S' UB' UC' : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hSk : ColsOf A S'.key) (hSv : ColsOf C S'.val)
    (hUBk : ColsOf B UB'.key) (hUBv : ColsOf B UB'.val) (hUCk : ColsOf C UC'.key) (hUCv : ColsOf C UC'.val)
    (hR : R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)))
    (hS : S'.regs.mapM (fun i => rs[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)))
    (hUB : UB'.regs.mapM (fun i => rs[i]?) = some (.size UB.n :: (UB.key.regVals ++ UB.val.regVals)))
    (hUC : UC'.regs.mapM (fun i => rs[i]?) = some (.size UC.n :: (UC.key.regVals ++ UC.val.regVals)))
    (hc : Tab.ldivBits R S UB UC = .ok T') (hlt1 : R.n.toNat + S.n.toNat < 2 ^ 63) (hpre : LdivBitsPre R S UB UC)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → Cols.shape U.key = Cols.shape R'.val → Cols.shape U.val = Cols.shape S'.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size T'.n :: (T'.key.regVals ++ T'.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (Plan.ldivBitsB R' S' UB' UC' >>= kk) rs out := by
  obtain ⟨hlt2, hlt3, hRW, hUBW⟩ := hpre
  simp only [Tab.ldivBits] at hc
  obtain ⟨⟨kb, kc, o, ⟨NB, zb, rb⟩, ⟨NC, zc, rc⟩⟩, hm, hof⟩ := except_bind_ok hc
  unfold Tab.ldivMat at hm
  obtain ⟨⟨ka, aR, aS, Z1⟩, h1, hm⟩ := except_bind_ok hm
  obtain ⟨⟨kb', bR, bU, Z2⟩, h2, hm⟩ := except_bind_ok hm
  obtain ⟨⟨kc', cS, cU, Z3⟩, h3, hm⟩ := except_bind_ok hm
  dsimp only at hm
  by_cases hbig : 2 ^ 63 ≤ (ka.toNat + 1 + kb'.toNat) * kc'.toNat + kb'.toNat
  · rw [if_pos hbig] at hm; cases hm
  rw [if_neg hbig] at hm
  simp only [pure_bind] at hm
  obtain ⟨c1, hc1, hm⟩ := except_bind_ok hm
  obtain ⟨cnt, hcnt, hm⟩ := except_bind_ok hm
  obtain ⟨mk, hmk, hm⟩ := except_bind_ok hm
  obtain ⟨⟨E, eb⟩, hwh, hm⟩ := except_bind_ok hm
  obtain ⟨⟨N, gid⟩, hcat1, hm⟩ := except_bind_ok hm
  obtain ⟨ce, hce, hm⟩ := except_bind_ok hm
  obtain ⟨⟨N2, ix⟩, hcat2, hm⟩ := except_bind_ok hm
  obtain ⟨⟨ends, idx⟩, hcsr, hm⟩ := except_bind_ok hm
  obtain ⟨cu, hcu, hm⟩ := except_bind_ok hm
  obtain ⟨⟨NS, r⟩, hcat3, hm⟩ := except_bind_ok hm
  obtain ⟨⟨N4, c⟩, hcat4, hm⟩ := except_bind_ok hm
  obtain ⟨bm, hbm, hm⟩ := except_bind_ok hm
  obtain ⟨ob, hkbr, hm⟩ := except_bind_ok hm
  have hmi := Except.ok.inj hm
  simp only [Prod.mk.injEq] at hmi
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmi
  unfold csr at hcsr
  obtain ⟨one, hone, hcsr⟩ := except_bind_ok hcsr
  obtain ⟨sc, hsc, hcsr⟩ := except_bind_ok hcsr
  obtain ⟨P, hP, hcsr⟩ := except_bind_ok hcsr
  obtain ⟨⟨vsR, pR⟩, haR, hcsr⟩ := except_bind_ok hcsr
  obtain ⟨y, hy, hcsr⟩ := except_bind_ok hcsr
  have hi5 := Except.ok.inj hcsr
  simp only [Prod.mk.injEq] at hi5
  obtain ⟨rfl, rfl⟩ := hi5
  unfold Tab.ofBits at hof
  obtain ⟨⟨M, sel⟩, hwh2, hof⟩ := except_bind_ok hof
  dsimp only [Rel.expandNote] at hof
  obtain ⟨d1, hd1, hof⟩ := except_bind_ok hof
  obtain ⟨ixo, hixo, hof⟩ := except_bind_ok hof
  obtain ⟨d2, hd2, hof⟩ := except_bind_ok hof
  obtain ⟨iyo, hiyo, hof⟩ := except_bind_ok hof
  obtain ⟨X', hgx, hof⟩ := except_bind_ok hof
  obtain ⟨Y', hgy, hof⟩ := except_bind_ok hof
  obtain rfl := (Except.ok.inj hof).symm
  have hRe : R'.regs = R'.n :: (Cols.regs R'.key ++ Cols.regs R'.val) := by simp [TabB.regs, Cols.regs_append]
  have hSe : S'.regs = S'.n :: (Cols.regs S'.key ++ Cols.regs S'.val) := by simp [TabB.regs, Cols.regs_append]
  have hUBe : UB'.regs = UB'.n :: (Cols.regs UB'.key ++ Cols.regs UB'.val) := by simp [TabB.regs, Cols.regs_append]
  have hUCe : UC'.regs = UC'.n :: (Cols.regs UC'.key ++ Cols.regs UC'.val) := by simp [TabB.regs, Cols.regs_append]
  rw [hRe] at hR
  rw [hSe] at hS
  rw [hUBe] at hUB
  rw [hUCe] at hUC
  obtain ⟨hRn, hR⟩ := mapM_get_cons hR
  obtain ⟨hSn, hS⟩ := mapM_get_cons hS
  obtain ⟨hUBn, hUB⟩ := mapM_get_cons hUB
  obtain ⟨hUCn, hUC⟩ := mapM_get_cons hUC
  obtain ⟨hRk', hRv'⟩ := mapM_split (ColsOf.regs_length hRk R.key) hR
  obtain ⟨hSk', hSv'⟩ := mapM_split (ColsOf.regs_length hSk S.key) hS
  obtain ⟨hUBk', hUBv'⟩ := mapM_split (ColsOf.regs_length hUBk UB.key) hUB
  obtain ⟨hUCk', hUCv'⟩ := mapM_split (ColsOf.regs_length hUCk UC.key) hUC
  have hone' : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) R.n 1 = .ok c1 := (Rel.colConst_eq _ _).symm.trans hc1
  have honeN : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 1 = .ok one := (Rel.colConst_eq _ _).symm.trans hone
  have hce' : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) E ka.toUInt64 = .ok ce := (Rel.colConst_eq _ _).symm.trans hce
  have hcu' : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) UC.n ka.toUInt64 = .ok cu := (Rel.colConst_eq _ _).symm.trans hcu
  obtain ⟨wcol, mc, ac, one2, f1, f2, hwc, hmul, hadd, hone2, hsc2⟩ := bitMatrixAgree_total (colCat_plain hcat3).1 hbm
  obtain ⟨hsb, hNb, hbb⟩ := kbitrows_bits hkbr
  obtain ⟨hWA, wcol2, hwc2, hdiv', hmod'⟩ := matAgree_total hsb hNb hbb M sel hwh2
  obtain ⟨fd, hdiv⟩ := hdiv' d1 hd1
  obtain ⟨fm, hmod⟩ := hmod' d2 hd2
  obtain ⟨⟨w0, fe, hw0, hmk'⟩, hEW⟩ := eqZero_total (Rel.Verify.kscatter_plain hcnt (colConst_plain hc1).2) hmk
  have hWE := hEW _ _ hwh
  have hRE : R.n.toNat + E.toNat < 2 ^ 63 := by
    have := ldiv_E_le hRW.2 hUBW.2 h2 hc1 hcnt hmk hwh; omega
  obtain ⟨zE, pE, ixE, ix1E, zrE, oneE, cutE, foE, ixfE, cutfE, fE, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2E, hcut, hg2,
    hrt⟩ := hWE
  unfold Plan.ldivBitsB
  simp only [bind_assoc]
  refine code2B_ok hT h63 A hRk hSk hRk' hSk' hRn hSn hlt1 h1 (fun _ Z _ _ => codePre_total Z) hfo ?_
  intro fg1 R1 a1 b1 c1' d1' zs1 e1' he1 hf1 ho1 hE1 hsh1 hzs1 hr1
  obtain ⟨hka1, hr1⟩ := mapM_get_cons hr1
  obtain ⟨haR1, hr1⟩ := mapM_get_cons hr1
  obtain ⟨haS1, -⟩ := mapM_get_cons hr1
  dsimp only
  refine code2B_ok hT h63 B hRv hUBv (mapM_extends hE1 hRv') (mapM_extends hE1 hUBv') (hE1 hRn) (hE1 hUBn) hlt2 h2 (fun _ Z _ _ => codePre_total Z)
    ho1 ?_
  intro fg2 R2 a2 b2 c2 d2 zs2 e2 he2 hf2' ho2 hE2 hsh2 hzs2 hr2
  obtain ⟨hkb2, hr2⟩ := mapM_get_cons hr2
  obtain ⟨hbR2, hr2⟩ := mapM_get_cons hr2
  obtain ⟨hbU2, hr2⟩ := mapM_get_cons hr2
  obtain ⟨hNB2, hrb2⟩ := mapM_get_cons hr2
  obtain ⟨hrb2', -⟩ := mapM_get_cons hrb2
  have X2 : Extends rs R2 := fun h => hE2 (hE1 h)
  dsimp only
  refine code2B_ok hT h63 C hSv hUCv (mapM_extends X2 hSv') (mapM_extends X2 hUCv') (X2 hSn) (X2 hUCn) hlt3 h3 (fun _ Z _ _ => codePre_total Z)
    ho2 ?_
  intro fg3 R3 a3 b3 c3 d3 zs3 e3 he3 hf3 ho3 hE3 hsh3 hzs3 hr3
  obtain ⟨hkc3, hr3⟩ := mapM_get_cons hr3
  obtain ⟨hcS3, hr3⟩ := mapM_get_cons hr3
  obtain ⟨hcU3, hr3⟩ := mapM_get_cons hr3
  obtain ⟨hNC3, hrc3⟩ := mapM_get_cons hr3
  obtain ⟨hrc3', -⟩ := mapM_get_cons hrc3
  have X3 : Extends rs R3 := fun h => hE3 (X2 h)
  dsimp only
  have hka : R3[a1]? = some (.size ka) := hE3 (hE2 hka1)
  have hkb : R3[a2]? = some (.size kb') := hE3 hkb2
  have hbR : R3[b2]? = some (Reg.put bR) := hE3 hbR2
  have hAr : R3[b1]? = some (Reg.put aR) := hE3 (hE2 haR1)
  have hAs : R3[c1']? = some (Reg.put aS) := hE3 (hE2 haS1)
  have hF3 := FExt.trans (FExt.trans he1 he2) he3
  have hG3 := (hf1.trans hf2').trans hf3
  refine Builds.litF fun l1 R4 hl1 hE4 => ?_
  have E4 : Extends R3 R4 := hE4
  refine Builds.bind1F (Free.call1 _ _) (addB_builds (E4 hka) hl1) fun a4 R5 ha4 hE5 => ?_
  have E5 : Extends R3 R5 := fun h => hE5 (E4 h)
  refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds (E5 (X3 hRn)) hone') fun w1 R6 hw1 hE6 => ?_
  have E6 : Extends R3 R6 := fun h => hE6 (E5 h)
  refine Builds.bind1F (Free.scatterB _ _ _ _ _ _) (scatterB_builds (E6 (X3 hRn)) (E6 hbR) hw1 (E6 hkb) (by rop) hcnt)
    fun cr R7 hcr hE7 => ?_
  have E7 : Extends R3 R7 := fun h => hE7 (E6 h)
  refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds (E7 hkb) hw0) fun z0 R8 hz0 hE8 => ?_
  have E8 : Extends R3 R8 := fun h => hE8 (E7 h)
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds (E8 hkb) (hE8 hcr) (enc_get_put _) hz0 (enc_get_put _)
    (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hmk') fun mr R9 hmr hE9 => ?_
  have E9 : Extends R3 R9 := fun h => hE9 (E8 h)
  refine Builds.bind2F (Free.whereB _ _) (whereB_builds (E9 hkb) (by simp [hmr, enc_get_put]) hz2 hp2 hf2 hK2 hix2 hs2
    hzr hone2E hcut hg2 hrt) fun Er ebr R10 hEr hebr hE10 => ?_
  have E10 : Extends R3 R10 := fun h => hE10 (E9 h)
  dsimp only
  refine colCatB_builds hT ho3 (E10 (X3 hRn)) hEr (E10 hbR) hebr hRE hcat1 (colCat_scan hcat1 (Vals.code2_plain h2).1 (Tab.whereCol_plain hwh)) ?_
  intro fg11 R11 N1 gd1 hF11 hG11 hO11 hE11 hN1 hgd1
  simp only [show wordOf = u64B from rfl]
  have hF11' := FExt.trans hF3 hF11
  have hG11' := hG3.trans hG11
  have E11 : Extends R3 R11 := fun h => hE11 (E10 h)
  have hEr1 := hE11 hEr
  have hRn1 := E11 (X3 hRn)
  have hSn1 := E11 (X3 hSn)
  have hUCn1 := E11 (X3 hUCn)
  have hka1' := E11 hka
  have hkb1' := E11 hkb
  have hbR1' := E11 hbR
  have hAr1 := E11 hAr
  have hAs1 := E11 hAs
  have hkc1 := E11 hkc3
  have hcS1 := E11 hcS3
  have hcU1 := E11 hcU3
  have ha41 : R11[a4]? = some (.size (ka + 1)) := hE11 (hE10 (hE9 (hE8 (hE7 (hE6 ha4)))))
  refine Builds.bind1F (Free.call1 _ _) (u64B_builds hka1') fun wa R12 hwa hE12 => ?_
  have E12 : Extends R11 R12 := hE12
  refine Builds.bind1F (Free.constB _ _) (constB_builds (E12 hEr1) hwa hce') fun cE R13 hcE hE13 => ?_
  have E13 : Extends R11 R13 := fun h => hE13 (E12 h)
  refine colCatB_builds hT hO11 (E13 hRn1) (E13 hEr1) (E13 hAr1) hcE hRE hcat2 (colCat_scan hcat2 (Vals.code2_plain h1).1 (colConst_plain hce).2) ?_
  intro fg14 R14 N2' ix' hF14 hG14 hO14 hE14 hN2 hix
  dsimp only
  have E14 : Extends R11 R14 := fun h => hE14 (E13 h)
  have hF14' := FExt.trans hF11' hF14
  have hG14' := hG11'.trans hG14
  refine csrB_builds (E14 hN1) (E14 hkb1') (E14 hgd1) hix honeN hsc hP haR hy hO14 ?_
  intro fg15 R15 ends' idx' hF15 hG15 hO15 hE15 hr15
  obtain ⟨hends, hr15⟩ := mapM_get_cons hr15
  obtain ⟨hidx, -⟩ := mapM_get_cons hr15
  have E15 : Extends R11 R15 := fun h => hE15 (E14 h)
  have hF15' := FExt.trans hF14' hF15
  have hG15' := hG14'.trans hG15
  refine Builds.bind1F (Free.call1 _ _) (u64B_builds (E15 hka1')) fun wb R16 hwb hE16 => ?_
  have E16 : Extends R11 R16 := fun h => hE16 (E15 h)
  refine Builds.bind1F (Free.constB _ _) (constB_builds (E16 hUCn1) hwb hcu') fun cU' R17 hcU' hE17 => ?_
  have E17 : Extends R11 R17 := fun h => hE17 (E16 h)
  refine colCatB_builds hT hO15 (E17 hSn1) (E17 hUCn1) (E17 hAs1) hcU' hlt3 hcat3 (colCat_scan hcat3 (Vals.code2_plain h1).2.1 (colConst_plain hcu).2) ?_
  intro fg18 R18 NS' r' hF18 hG18 hO18 hE18 hNS hr
  dsimp only
  have E18 : Extends R11 R18 := fun h => hE18 (E17 h)
  have hF18' := FExt.trans hF15' hF18
  have hG18' := hG15'.trans hG18
  refine colCatB_builds hT hO18 (E18 hSn1) (E18 hUCn1) (E18 hcS1) (E18 hcU1) hlt3 hcat4 (colCat_scan hcat4 (Vals.code2_plain h3).1 (Vals.code2_plain h3).2.1) ?_
  intro fg19 R19 N4' c' hF19 hG19 hO19 hE19 hN4 hc
  dsimp only
  have E19 : Extends R11 R19 := fun h => hE19 (E18 h)
  have hF19' := FExt.trans hF18' hF19
  have hG19' := hG18'.trans hG19
  refine Builds.bind1F (Free.bitMatrixB _ _ _ _ _) (bitMatrixB_builds (hE19 hNS) (E19 ha41) (E19 hkc1)
    (hE19 hr) hc hwc hmul hadd hone2 hsc2) fun mr R20 hmr hE20 => ?_
  have E20 : Extends R19 R20 := hE20
  refine Builds.litF fun lb R21 hlb hE21 => ?_
  have E21 : Extends R19 R21 := fun h => hE21 (hE20 h)
  have E22 : Extends R3 R21 := fun h => E21 (E19 (E11 h))
  have hkc21 := E21 (E19 hkc1)
  have ha421 := E21 (E19 ha41)
  have hN121 := E21 (E19 hN1)
  have hkb21 := E21 (E19 hkb1')
  have hends21 := E21 (hE19 (hE18 (hE17 (hE16 hends))))
  have hidx21 := E21 (hE19 (hE18 (hE17 (hE16 hidx))))
  refine Builds.callKF (o := #[Reg.put ob]) (by abiK) rfl
    (reads_of (l := [lb, a3, a4, N1, a2, ends', idx', mr]) (vs := [.bit true, .size kc', .size (ka + 1), .size N,
      .size kb', Reg.put P, Reg.put y, Reg.put bm])
      (by simp [hlb, hkc21, ha421, hN121, hkb21, hends21, hidx21, hE21 hmr])) ?_ rfl fun sp R22 hsp hE22 => ?_
  · have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
    have hbit : (Reg.get? (Val.bit true) : Option Bool) = some true := rfl
    simp [arg, hsz, hbit, enc_get_put, hkbr, Out.out]
    rfl
  have X22 : Extends R3 R22 := fun h => hE22 (E22 h)
  obtain ⟨p1, hp1, hpR1⟩ := holds_at hsp (i := 0) rfl
  rw [nth_of (by simpa using hp1), pure_bind]
  have hNB22 := X22 (hE3 hNB2)
  have hrb22 := X22 (hE3 hrb2')
  have hNC22 := X22 hNC3
  have hrc22 := X22 hrc3'
  have hkb22 := X22 hkb
  have hkc22 := X22 hkc3
  refine ofBitsB_builds B C (X := zb) (Y := zc) (xs := zs2) (ys := zs3) (ColsOf.shape B hRv hsh2)
    (ColsOf.shape C hSv hsh3) (mapM_extends (fun h => X22 (hE3 h)) hzs2) (mapM_extends X22 hzs3) hkb22 hkc22 hpR1 hNB22
    hrb22 hNC22 hrc22 hWA hwc2 hdiv hmod hixo hiyo hgx hgy hO19 ?_
  intro fg8 R8 W he8 hf8 ho8 hE8 hsk hsv hreg
  exact hkk fg8 W R8 (fun h => hE8 (X22 (X3 h))) (FExt.trans hF19' he8) (hG19'.trans hf8) ho8 (hsk.trans hsh2)
    (hsv.trans hsh3) hreg

/-! ### `ldivOfB`'s builders: `Typed`, `Runs` -/

theorem Typed.selectB {m : Nat} {keep : Nat → Nat → Nat → Bld Nat} {R S : TabB}
    (hkeep : ∀ a b c, m ≤ a → m ≤ b → m ≤ c → Typed m (fun r => m ≤ r) (keep a b c))
    (hR : AllGe m R.regs) (hS : AllGe m S.regs) : Typed m (fun U => AllGe m U.regs) (Plan.selectB keep R S) := by
  rw [selectB_eq]
  refine Typed.funT (fun a ha => ?_) fun Us hU => ?_
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ha
    exact ha.elim (hR a) (hS a)
  rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
  exact Typed.selBody hkeep (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))

theorem Typed.crossB {m n k : Nat} {xs ys : Cols} (hn : m ≤ n) (hk : m ≤ k) (hxs : AllGe m (Cols.regs xs))
    (hys : AllGe m (Cols.regs ys)) :
    Typed m (fun r : Nat × Cols × Cols => m ≤ r.1 ∧ AllGe m (Cols.regs r.2.1) ∧ AllGe m (Cols.regs r.2.2))
      (Plan.crossB n k xs ys) := by
  unfold Plan.crossB; simp only [discard_eq]
  refine (Typed.lit _).bind fun z hz => (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind
    fun c hc => ?_
  refine (Typed.ite hc ((Typed.lit _).bind fun l hl => Typed.pure fun a ha => by simp at ha; subst ha; exact hl)
    ((Typed.lit _).bind fun l hl => (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind
      fun d hd => (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind
      fun e he => Typed.pure fun a ha => by simp at ha; subst ha; exact he)).bind fun r hr => ?_
  refine (Typed.nth hr 0 _).bind fun past hpast => ?_
  refine Typed.bind (Q := fun _ : PUnit => True) ((Typed.ite hpast (Typed.bind (Q := fun _ : PUnit => True)
    ((Typed.emitGe (i := .fail _ #[n, k]) (by
      intro a ha; simp [reads] at ha; rcases ha with rfl | rfl <;> assumption) 0).bind fun _ _ => Typed.pure ?_)
    fun _ _ => Typed.pure ?_) (Typed.pure ?_)).bind fun _ _ => Typed.pure ?_) fun _ _ => ?_
  any_goals (first | trivial | (intro a h; simp at h))
  refine (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind fun T hT => ?_
  refine (Typed.lit _).bind fun l2 hl2 => (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind
    fun s hs => (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind fun lt hlt => ?_
  refine (Typed.guard hlt (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind fun _ _ => ?_
  refine (Typed.call1 (by intro a ha; simp at ha; subst ha; assumption)).bind fun w hw => ?_
  refine Typed.constB.bind fun cc hcc => Typed.posB.bind fun p1 hp1 => (Typed.mapB hT hp1 hcc).bind fun i1 hi1 =>
    (Typed.gatherCols hT n xs hn hxs).bind fun c1 hc1 => Typed.posB.bind fun p2 hp2 => (Typed.mapB hT hp2 hcc).bind
    fun i2 hi2 => (Typed.gatherCols hT k ys hk hys).bind fun c2 hc2 => Typed.pure ⟨hT, hc1, hc2⟩

/-- `crossB` pushes: its first `lit`; the rest is `Typed 0` as `Typed.crossB`. -/
theorem Pushes.crossB (n k : Nat) (xs ys : Cols) : Pushes 1 (Plan.crossB n k xs ys) := by
  unfold Plan.crossB; simp only [discard_eq]
  refine (Pushes.bind (l := 0) (Pushes.lit _) fun z => ?_).le (by omega)
  refine Pushes.typed (Q := fun _ => True) ?_
  refine (Typed.call1 (fun a _ => Nat.zero_le a)).bind fun c hc => ?_
  refine (Typed.ite hc ((Typed.lit _).bind fun l hl => Typed.pure fun a ha => by simp at ha; subst ha; exact hl)
    ((Typed.lit _).bind fun l hl => (Typed.call1 (fun a _ => Nat.zero_le a)).bind
      fun d hd => (Typed.call1 (fun a _ => Nat.zero_le a)).bind
      fun e he => Typed.pure fun a ha => by simp at ha; subst ha; exact he)).bind fun r hr => ?_
  refine (Typed.nth hr 0 _).bind fun past hpast => ?_
  refine Typed.bind (Q := fun _ : PUnit => True) ((Typed.ite hpast (Typed.bind (Q := fun _ : PUnit => True)
    ((Typed.emitGe (i := .fail _ #[n, k]) (fun a _ => Nat.zero_le a) 0).bind fun _ _ => Typed.pure ?_)
    fun _ _ => Typed.pure ?_) (Typed.pure ?_)).bind fun _ _ => Typed.pure ?_) fun _ _ => ?_
  any_goals (first | trivial | (intro a h; simp at h))
  refine (Typed.call1 (fun a _ => Nat.zero_le a)).bind fun T hT => ?_
  refine (Typed.lit _).bind fun l2 hl2 => (Typed.call1 (fun a _ => Nat.zero_le a)).bind
    fun s hs => (Typed.call1 (fun a _ => Nat.zero_le a)).bind fun lt hlt => ?_
  refine (Typed.guard hlt (fun a _ => Nat.zero_le a)).bind fun _ _ => ?_
  refine (Typed.call1 (fun a _ => Nat.zero_le a)).bind fun w hw => ?_
  refine Typed.constB.bind fun cc hcc => Typed.posB.bind fun p1 hp1 => (Typed.mapB hT hp1 hcc).bind fun i1 hi1 =>
    (Typed.gatherCols hT n xs (Nat.zero_le _) (fun a _ => Nat.zero_le a)).bind fun c1 hc1 =>
    Typed.posB.bind fun p2 hp2 => (Typed.mapB hT hp2 hcc).bind fun i2 hi2 =>
    (Typed.gatherCols hT k ys (Nat.zero_le _) (fun a _ => Nat.zero_le a)).bind fun c2 hc2 =>
    Typed.pure (Q := fun _ => True) trivial

/-- `groupFoldB` runs: its `funW` body does, and is typed there (as `Typed.groupFoldB`). -/
theorem Runs.groupFoldB (op : Kernel.Op) (n g f m : Nat) (z : UInt64) (x : Nat) :
    Runs I (fun _ => True) (Plan.groupFoldB op n g f m z x) := by
  unfold Plan.groupFoldB
  refine (Runs.funW (k := 1) (P := fun _ _ => True) (fun n' es hl => ?_) fun m' n' es hn hes => ?_).bind fun q hq => ?_
  · match es, hl with
    | [g', x'], _ =>
      exact (Runs.wordsB _ _).bind fun _ _ => (Runs.scatterB _ _ _ _ _ _).bind fun _ _ => (Runs.wordsB _ _).bind
        fun _ _ => (Runs.scanB _ _ _ _ _).bind fun r hr => (Runs.nth _ (by omega)).bind fun _ _ =>
        (Runs.scatterB _ _ _ _ _ _).bind fun _ _ => Runs.pure rfl
    | [], h | [_], h | _ :: _ :: _ :: _, h => exact absurd h (by simp)
  · rcases es with _ | ⟨g', _ | ⟨x', _ | ⟨_, _⟩⟩⟩
    · exact Typed.throw _
    · exact Typed.throw _
    · have hx' : m' ≤ x' := hes x' (by simp)
      exact Typed.wordsB.bind fun _ _ => Typed.scatterB.bind fun s hs => Typed.wordsB.bind
        fun zr hzr => (Typed.scanB hn (fun s' h => by cases h; exact hs)
          (by intro a ha; simp at ha; omega)).bind fun r hr => (Typed.nth hr 0 _).bind fun _ _ =>
        Typed.scatterB.bind fun o ho => Typed.pure trivial
    · exact Typed.throw _
  · obtain ⟨l, es⟩ := q
    match es, hq with
    | [P], _ => exact Runs.pure trivial
    | [], h | _ :: _ :: _, h => exact absurd h (by simp)

theorem Runs.coreflB (n : Nat) (cs : Cols) :
    Runs I (fun U => Cols.shape U.key = Cols.shape cs ∧ Cols.shape U.val = Cols.shape cs) (Plan.coreflB n cs) := by
  unfold Plan.coreflB
  exact (Runs.nubB n cs).bind fun r hr => Runs.pure ⟨hr, hr⟩

theorem Runs.crossB (n k : Nat) (xs ys : Cols) :
    Runs I (fun r : Nat × Cols × Cols => Cols.shape r.2.1 = Cols.shape xs ∧ Cols.shape r.2.2 = Cols.shape ys)
      (Plan.crossB n k xs ys) := by
  unfold Plan.crossB; simp only [discard_eq]
  refine (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun c _ => ?_
  refine (Runs.ite (k := 1) ((Runs.lit _).bind fun _ _ => Runs.pure rfl)
    ((Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
      Runs.pure rfl)).bind fun r hr => ?_
  refine (Runs.nth _ (by omega)).bind fun past _ => ?_
  refine Runs.bind (Q := fun _ : PUnit => True) ((Runs.ite (k := 0) (Runs.bind (Q := fun _ : PUnit => True) ((Runs.emit _ _).bind fun _ _ => Runs.pure (Q := fun _ => True) trivial) fun _ _ => Runs.pure rfl) (Runs.pure rfl)).bind fun _ _ => Runs.pure (Q := fun _ => True) trivial) fun _ _ => ?_
  refine (Runs.call1 _ (by rfl)).bind fun T _ => (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
    (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.guard _ _ _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
    (Runs.constB _ _).bind fun _ _ => Runs.posB.bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.gatherCols _ _ _ _).bind fun _ h1 => Runs.posB.bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.gatherCols _ _ _ _).bind fun _ h2 => Runs.pure ⟨h1, h2⟩

theorem Runs.selectB {A C : Obj} {keep : Nat → Nat → Nat → Bld Nat} {R S : TabB}
    (hkeep : ∀ a b c, Runs I (fun _ => True) (keep a b c))
    (htk : ∀ lv a b c, lv ≤ a → lv ≤ b → lv ≤ c → Typed lv (fun r => lv ≤ r) (keep a b c))
    (hRk : ColsOf A R.key) (hRv : ColsOf C R.val) (hSk : ColsOf A S.key) (hSv : ColsOf C S.val) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape R.val) (Plan.selectB keep R S) := by
  rw [selectB_eq]
  refine (Runs.funT (Q := fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape R.val)
    (fun Us hsh => ?_) fun m Us hU => ?_).mono fun V ⟨U, hU, h1, h2⟩ => ⟨h1.trans hU.1, h2.trans hU.2⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hsh
    try dsimp only
    unfold Plan.selBody
    refine (Runs.catB _ _).bind fun q _ => ?_
    obtain ⟨n, off⟩ := q
    dsimp only
    refine (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.guard _ _ _).bind fun _ _ => ?_
    refine (Runs.wordsB _ _).bind fun _ _ => (Runs.scatterB _ _ _ _ _ _).bind fun _ _ => ?_
    refine (Runs.concatB A (ColsOf.shape A hRk a1) (ColsOf.shape A hSk a3) _ _ _ _).bind fun ks hk => ?_
    refine (Runs.concatB C (ColsOf.shape C hRv a2) (ColsOf.shape C hSv a4) _ _ _ _).bind fun vs hv => ?_
    refine (Runs.ascSeenB _ _).bind fun q _ => ?_
    obtain ⟨M, g, f, p⟩ := q
    refine (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.groupFoldB _ _ _ _ _ _ _).bind fun _ _ =>
      (Runs.groupFoldB _ _ _ _ _ _ _).bind fun _ _ => (hkeep _ _ _).bind fun _ _ => (Runs.whereB _ _).bind fun q _ => ?_
    obtain ⟨k, sel⟩ := q
    exact (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
      (Runs.gatherCols _ _ _ _).bind fun _ h1 => (Runs.gatherCols _ _ _ _).bind fun _ h2 =>
      Runs.pure ⟨h1.trans (hk.trans a1), h2.trans (hv.trans a2)⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
    exact (Typed.selBody (htk m) (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))).mono
      fun _ _ => trivial

/-- `groupFoldB` pushes: its `funW` pushes one instruction (the first `scatterB`'s `lit`), the rest is `Typed 0`. -/
theorem Pushes.groupFoldB (op : Kernel.Op) (n g f m : Nat) (z : UInt64) (x : Nat) :
    Pushes 1 (Plan.groupFoldB op n g f m z x) := by
  unfold Plan.groupFoldB
  refine (Pushes.bind (l := 0) (Pushes.funW fun n ws => ?_) fun p => ?_).le (by omega)
  · rcases ws with _ | ⟨g', _ | ⟨x', _ | ⟨_, _⟩⟩⟩ <;> try exact Pushes.throw _
    refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed Typed.wordsB) fun _ => ?_).le (by omega)
    refine Pushes.le (k := 3 + 0) (Pushes.bind (k := 3) (l := 0) ?_ fun s => ?_) (by omega)
    · unfold Plan.scatterB
      exact Pushes.bind (Pushes.lit _) fun _ => Pushes.bind (Pushes.lit _) fun _ => Pushes.call1 _ _
    exact Pushes.typed (Typed.wordsB.bind fun _ _ => (Typed.scanB (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun a _ => Nat.zero_le _)).bind fun r hr => (Typed.nth hr 0 _).bind fun _ _ =>
        Typed.scatterB.bind fun _ _ => Typed.pure (Q := fun _ => True) trivial)
  · obtain ⟨l, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ := p
    · exact Pushes.throw _
    · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
    · exact Pushes.throw _

/-- `selBody` pushes: its guard's `lit` and its `scatterB` (three `lit`/`call1` instructions), so it is never spliced
    (`Pushes.ns`); the rest is `Typed 0` as `Typed.selBody`. -/
theorem Pushes.selBody {kb : Nat → Nat → Nat → Bld Nat}
    (hkb : ∀ a b c, Typed 0 (fun r => 0 ≤ r) (kb a b c)) (R S : TabB) : Pushes 2 (Plan.selBody kb R S) := by
  have h0 : ∀ l : List Nat, AllGe 0 l := fun l a _ => Nat.zero_le a
  unfold Plan.selBody
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.catB (Nat.zero_le R.n) (Nat.zero_le S.n))) fun p => ?_).le
    (by omega)
  obtain ⟨n, off⟩ := p
  refine (Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun l => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.call1 (m := 0) fun _ _ => Nat.zero_le _)) fun g => ?_).le
    (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.guard (m := 0) (Nat.zero_le g) fun _ _ => Nat.zero_le _))
    fun _ => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed Typed.wordsB) fun w => ?_).le (by omega)
  refine Pushes.le (k := 3 + 0) (Pushes.bind (k := 3) (l := 0) ?_ fun tag => ?_) (by omega)
  · unfold Plan.scatterB
    exact Pushes.bind (Pushes.lit _) fun _ => Pushes.bind (Pushes.lit _) fun _ => Pushes.call1 _ _
  refine Pushes.typed (Q := fun _ => True) ?_
  refine ((Typed.concatBOf (S := []) (Col.sizes R.key + 1) n R.n S.n off R.key S.key (Nat.lt_succ_self _)
    (.inl (Nat.zero_le _)) (Nat.zero_le _) (Nat.zero_le _) (h0 _) (h0 _)).mono
    fun r h a ha => (h a ha).resolve_right (by simp)).bind fun ks hks => ?_
  refine ((Typed.concatBOf (S := []) (Col.sizes R.val + 1) n R.n S.n off R.val S.val (Nat.lt_succ_self _)
    (.inl (Nat.zero_le _)) (Nat.zero_le _) (Nat.zero_le _) (h0 _) (h0 _)).mono
    fun r h a ha => (h a ha).resolve_right (by simp)).bind fun vs hvs => ?_
  refine (Typed.ascSeenB (ks ++ vs) (Nat.zero_le _) (h0 _)).bind fun q hq => ?_
  obtain ⟨mm, g, f, p⟩ := q
  obtain ⟨hm, hg, hf, hp⟩ := hq
  dsimp only at hm hg hf hp ⊢
  refine Typed.gatherB.bind fun ts hts => (Typed.groupFoldB (Nat.zero_le _) hg hm hts).bind fun mn hmn =>
    (Typed.groupFoldB (Nat.zero_le _) hg hm hts).bind fun mx hmx => (hkb _ _ _).bind fun bits hbits =>
    (Typed.whereB hm hbits).bind fun q hq => ?_
  obtain ⟨k, sel⟩ := q
  obtain ⟨hk, hsel⟩ := hq
  dsimp only at hk hsel ⊢
  exact Typed.gatherB.bind fun i0 hi0 => Typed.gatherB.bind fun ix hix =>
    (Typed.gatherCols hk n ks (Nat.zero_le _) hks).bind fun ks' hks' =>
    (Typed.gatherCols hk n vs (Nat.zero_le _) hvs).bind fun vs' hvs' => Typed.pure (Q := fun _ => True) trivial

theorem Pushes.selectB {keep : Nat → Nat → Nat → Bld Nat}
    (hkeep : ∀ a b c, Typed 0 (fun r => 0 ≤ r) (keep a b c)) (R S : TabB) : Pushes 1 (Plan.selectB keep R S) := by
  rw [selectB_eq]
  exact Pushes.funT fun Us => by rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> first
    | exact Pushes.throw _ | exact (Pushes.selBody hkeep _ _).le (by omega)

theorem Pushes.coreflB (n : Nat) (cs : Cols) : Pushes 1 (Plan.coreflB n cs) := by
  unfold Plan.coreflB
  exact (Pushes.bind (l := 0) (Pushes.nubB n cs) fun _ => Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)).le
    (by omega)


/-- The count, key and value registers of a table are each at least `m` when all its registers are, and conversely. -/
theorem AllGe.tabN {m : Nat} {T : TabB} (h : AllGe m T.regs) : m ≤ T.n := h _ (by simp [TabB.regs_eq])

theorem AllGe.tabK {m : Nat} {T : TabB} (h : AllGe m T.regs) : AllGe m (Cols.regs T.key) :=
  fun a ha => h a (by simp [TabB.regs_eq, Cols.regs_append, ha])

theorem AllGe.tabV {m : Nat} {T : TabB} (h : AllGe m T.regs) : AllGe m (Cols.regs T.val) :=
  fun a ha => h a (by simp [TabB.regs_eq, Cols.regs_append, ha])

theorem AllGe.mkTab {m : Nat} {T : TabB} (hn : m ≤ T.n) (hk : AllGe m (Cols.regs T.key))
    (hv : AllGe m (Cols.regs T.val)) : AllGe m T.regs := by
  intro a ha
  simp only [TabB.regs_eq, Cols.regs_append, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha
  all_goals first | exact hn | exact hk a ha | exact hv a ha

/-- `ldivOfB` is typed: every register it reads is one it was given. -/
theorem Typed.ldivOfB {m : Nat} {r s UB UC : TabB} (hr : AllGe m r.regs) (hs : AllGe m s.regs)
    (hUB : AllGe m UB.regs) (hUC : AllGe m UC.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.ldivOfB r s UB UC) := by
  have hsKV : AllGe m (Cols.regs (s.key ++ s.val)) := by
    intro a ha; rw [Cols.regs_append] at ha; rcases List.mem_append.1 ha with ha | ha
    all_goals first | exact hs.tabK a ha | exact hs.tabV a ha
  unfold Plan.ldivOfB
  refine (Typed.compOneB (R := ⟨r.n, r.val, r.key⟩) (S := ⟨s.n, s.key, s.key ++ s.val⟩)
    (AllGe.mkTab hr.tabN hr.tabV hr.tabK) (AllGe.mkTab hs.tabN hs.tabK hsKV)).bind fun Q hQ => ?_
  have hQn := hQ.tabN
  have hQC : AllGe m (Cols.regs (Q.val.drop s.key.length)) := hQ.tabV.sub fun c hc => List.mem_of_mem_drop hc
  have hQKC : AllGe m (Cols.regs (Q.key ++ Q.val.drop s.key.length)) := by
    intro a ha; rw [Cols.regs_append] at ha; rcases List.mem_append.1 ha with ha | ha
    all_goals first | exact hQ.tabK a ha | exact hQC a ha
  refine (Typed.ascSeenB _ hQn hQKC).bind fun q hq => ?_
  obtain ⟨K, g, f, p⟩ := q
  obtain ⟨hK, hg, hf, hp⟩ := hq
  dsimp only at hK hg hf hp ⊢
  refine Typed.wordsB.bind fun w hw => (Typed.groupFoldB hQn hg hK hw).bind fun cnt hcnt => ?_
  refine (Typed.catB hr.tabN hQn).bind fun q hq => ?_
  obtain ⟨N, sh⟩ := q
  obtain ⟨hN, hsh⟩ := hq
  dsimp only at hN hsh ⊢
  refine (Typed.lit _).bind fun l hl => (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind
    fun c hc => (Typed.guard hc (by intro a ha; simp at ha; subst ha; assumption)).bind fun _ _ => ?_
  refine ((Typed.concatBOf (S := []) (Col.sizes r.val + 1) N r.n Q.n sh r.val Q.key (Nat.lt_succ_self _) (.inl hN)
    hr.tabN hQn hr.tabV hQ.tabK).mono fun r h a ha => (h a ha).resolve_right (by simp)).bind fun cs hcs => ?_
  refine (Typed.ascSeenB cs hN hcs).bind fun q hq => ?_
  obtain ⟨bk, bg, bf, bp⟩ := q
  obtain ⟨hbk, hbg, hbf, hbp⟩ := hq
  dsimp only at hbk hbg hbf hbp ⊢
  refine (Typed.call1 (by intro a ha; simp at ha; subst ha; exact hr.tabN)).bind fun wr hwr => Typed.constB.bind fun cr hcr =>
    (Typed.mapB hN hbp hcr).bind fun lt hlt => (Typed.groupFoldB hN hbg hbk hlt).bind fun cR hcR => ?_
  refine Typed.scatterB.bind fun code hcode => Typed.gatherB.bind fun q hq => ?_
  refine (Typed.call1 (by intro a ha; simp at ha; subst ha; exact hr.tabN)).bind fun wr' hwr' => Typed.constB.bind fun cr' hcr' =>
    (Typed.mapB hK hq hcr').bind fun qa hqa => Typed.gatherB.bind fun qc hqc => Typed.gatherB.bind fun d hd => ?_
  refine (Typed.mapB hK hcnt hd).bind fun eq heq => (Typed.whereB hK heq).bind fun q hq' => ?_
  obtain ⟨M, sel⟩ := q
  obtain ⟨hM, hsel⟩ := hq'
  dsimp only at hM hsel ⊢
  refine Typed.gatherB.bind fun ix hix => (Typed.gatherCols hM Q.n Q.key hQn hQ.tabK).bind fun P1 hP1 =>
    (Typed.gatherCols hM Q.n _ hQn hQC).bind fun P2 hP2 => ?_
  refine (Typed.coreflB UB.val hUB.tabN hUB.tabV).bind fun cB hcB => (Typed.coreflB r.val hr.tabN hr.tabV).bind fun cr'' hcr'' => ?_
  refine (Typed.selectB (fun a b c ha hb hc => Typed.mapB ha hc hc) hcB hcr'').bind fun V hV => ?_
  refine (Typed.coreflB UC.val hUC.tabN hUC.tabV).bind fun W hW => ?_
  refine (Typed.crossB hV.tabN hW.tabN hV.tabK hW.tabK).bind fun q hq => ?_
  obtain ⟨T, x, y⟩ := q
  obtain ⟨hT, hx, hy⟩ := hq
  exact (Typed.unionB (AllGe.mkTab hM hP1 hP2) (AllGe.mkTab hT hx hy))


/-- `ldivOfB` runs, answering a key of `r.val`'s shape and a value of `s.val`'s: `Q`'s key is `r.val`'s shape, its value
    `s.key ++ s.val`'s, of which the divided part `C` is the `s.val` tail. -/
theorem Runs.ldivOfB {A B C : Obj} {r s UB UC : TabB} (hrk : ColsOf A r.key) (hrv : ColsOf B r.val)
    (hsk : ColsOf A s.key) (hsv : ColsOf C s.val) (hUB : ColsOf B UB.val) (hUC : ColsOf C UC.val) :
    Runs I (fun U => Cols.shape U.key = Cols.shape r.val ∧ Cols.shape U.val = Cols.shape s.val)
      (Plan.ldivOfB r s UB UC) := by
  unfold Plan.ldivOfB
  refine (Runs.compOneB (R := ⟨r.n, r.val, r.key⟩) (S := ⟨s.n, s.key, s.key ++ s.val⟩) hrk hsk).bind fun Q hQ => ?_
  obtain ⟨hQk, hQv⟩ := hQ
  dsimp only at hQk hQv
  have hQC : Cols.shape (Q.val.drop s.key.length) = Cols.shape s.val := by
    rw [Cols.shape_eq_map] at hQv ⊢
    rw [Cols.shape_eq_map, List.map_append] at hQv
    rw [List.map_drop, hQv, Cols.shape_eq_map s.val]
    refine List.drop_left' ?_
    simp
  refine (Runs.ascSeenB _ _).bind fun q _ => ?_
  obtain ⟨K, g, f, p⟩ := q
  dsimp only
  refine (Runs.wordsB _ _).bind fun _ _ => (Runs.groupFoldB _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.catB _ _).bind fun q _ => ?_
  obtain ⟨N, sh⟩ := q
  dsimp only
  refine (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.guard _ _ _).bind fun _ _ => ?_
  refine (Runs.concatB B hrv (ColsOf.shape B hrv hQk) _ _ _ _).bind fun cs _ =>
    (Runs.ascSeenB _ _).bind fun q _ => ?_
  obtain ⟨bk, bg, bf, bp⟩ := q
  dsimp only
  refine (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.constB _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.groupFoldB _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.scatterB _ _ _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
    (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.constB _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
    (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.whereB _ _).bind fun q _ => ?_
  obtain ⟨M, sel⟩ := q
  dsimp only
  refine (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.gatherCols _ _ _ _).bind fun P1 h1 =>
    (Runs.gatherCols _ _ _ _).bind fun P2 h2 => ?_
  refine (Runs.coreflB _ _).bind fun cB hcB => (Runs.coreflB _ _).bind fun cr hcr => ?_
  refine (Runs.selectB (A := B) (C := B) (fun a b c => Runs.mapB _ _ _ _ _ _ _ _)
    (fun lv a b c ha hb hc => Typed.mapB ha hc hc) (ColsOf.shape B hUB hcB.1) (ColsOf.shape B hUB hcB.2)
    (ColsOf.shape B hrv hcr.1) (ColsOf.shape B hrv hcr.2)).bind fun V hV => ?_
  refine (Runs.coreflB _ _).bind fun W hW => (Runs.crossB _ _ _ _).bind fun q hq => ?_
  obtain ⟨T, x, y⟩ := q
  obtain ⟨hx, hy⟩ := hq
  dsimp only at hx hy
  exact (Runs.unionB (A := B) (C := C) (ColsOf.shape B hrv (h1.trans hQk)) (ColsOf.shape C hsv (h2.trans hQC))
    (ColsOf.shape B hUB (hx.trans (hV.1.trans hcB.1))) (ColsOf.shape C hUC (hy.trans hW.1))).mono
    fun U ⟨u1, u2⟩ => ⟨u1.trans (h1.trans hQk), u2.trans (h2.trans hQC)⟩


/-- `ldivOfB` pushes: its `groupFoldB` (one instruction) and the guard's `lit`; the rest is `Typed 0` as
    `Typed.ldivOfB`. -/
theorem Pushes.ldivOfB (r s UB UC : TabB) : Pushes 2 (Plan.ldivOfB r s UB UC) := by
  have h0 : ∀ l : List Nat, AllGe 0 l := fun l a _ => Nat.zero_le a
  unfold Plan.ldivOfB
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.compOneB (h0 _) (h0 _))) fun Q => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.ascSeenB _ (Nat.zero_le _) (h0 _))) fun q => ?_).le
    (by omega)
  obtain ⟨K, g, f, p⟩ := q
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed Typed.wordsB) fun w => ?_).le (by omega)
  refine Pushes.bind (k := 1) (l := 1) (Pushes.groupFoldB _ _ _ _ _ _ _) fun cnt => ?_
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.catB (Nat.zero_le _) (Nat.zero_le _))) fun q => ?_).le
    (by omega)
  obtain ⟨N, sh⟩ := q
  refine Pushes.bind (k := 1) (l := 0) (Pushes.lit _) fun l => ?_
  refine Pushes.typed (Q := fun _ => True) ?_
  refine (Typed.call1 (fun a _ => Nat.zero_le a)).bind fun c hc =>
    (Typed.guard hc (fun a _ => Nat.zero_le a)).bind fun _ _ => ?_
  refine ((Typed.concatBOf (S := []) (Col.sizes r.val + 1) N r.n Q.n sh r.val Q.key (Nat.lt_succ_self _)
    (.inl (Nat.zero_le _)) (Nat.zero_le _) (Nat.zero_le _) (h0 _) (h0 _)).mono
    fun r h a ha => (h a ha).resolve_right (by simp)).bind fun cs hcs => ?_
  refine (Typed.ascSeenB cs (Nat.zero_le _) (h0 _)).bind fun q hq => ?_
  obtain ⟨bk, bg, bf, bp⟩ := q
  refine (Typed.call1 (fun a _ => Nat.zero_le a)).bind fun wr hwr => Typed.constB.bind fun cr hcr =>
    (Typed.mapB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).bind fun lt hlt =>
    (Typed.groupFoldB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).bind fun cR hcR => ?_
  refine Typed.scatterB.bind fun code hcode => Typed.gatherB.bind fun q hq => ?_
  refine (Typed.call1 (fun a _ => Nat.zero_le a)).bind fun wr' hwr' => Typed.constB.bind fun cr' hcr' =>
    (Typed.mapB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).bind fun qa hqa => Typed.gatherB.bind fun qc hqc =>
    Typed.gatherB.bind fun d hd => (Typed.mapB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).bind fun eq heq =>
    (Typed.whereB (Nat.zero_le _) (Nat.zero_le _)).bind fun q hq' => ?_
  obtain ⟨M, sel⟩ := q
  refine Typed.gatherB.bind fun ix hix => (Typed.gatherCols (Nat.zero_le _) Q.n Q.key (Nat.zero_le _) (h0 _)).bind
    fun P1 hP1 => (Typed.gatherCols (Nat.zero_le _) Q.n _ (Nat.zero_le _) (h0 _)).bind fun P2 hP2 => ?_
  refine (Typed.coreflB UB.val (Nat.zero_le _) (h0 _)).bind fun cB hcB =>
    (Typed.coreflB r.val (Nat.zero_le _) (h0 _)).bind fun cr'' hcr'' => ?_
  refine (Typed.selectB (fun a b c ha hb hc => Typed.mapB ha hc hc) hcB hcr'').bind fun V hV => ?_
  refine (Typed.coreflB UC.val (Nat.zero_le _) (h0 _)).bind fun W hW => ?_
  refine (Typed.crossB (Nat.zero_le _) (Nat.zero_le _) (h0 _) (h0 _)).bind fun q hq => ?_
  obtain ⟨T, x, y⟩ := q
  exact (Typed.unionB (h0 _) (h0 _)).mono fun _ _ => trivial


/-- **`BranchRuns` of `funT4 "ldivSel" d R S UB UC`**: the division `d` (`ldivOfB`, `ldivB`) runs on every four tables
    of `R`'s, `S`'s, `UB`'s, `UC`'s shapes (`hdR`), answering `R.val`'s key and `S.val`'s value shape. -/
theorem BranchRuns.divB {A B C : Obj} {d : TabB → TabB → TabB → TabB → Bld TabB}
    (hdR : ∀ {r s UB UC : TabB}, ColsOf A r.key → ColsOf B r.val → ColsOf A s.key → ColsOf C s.val →
      ColsOf B UB.val → ColsOf C UC.val →
      Runs I (fun U => Cols.shape U.key = Cols.shape r.val ∧ Cols.shape U.val = Cols.shape s.val) (d r s UB UC))
    (hdT : ∀ {m : Nat} {R S B C : TabB}, AllGe m R.regs → AllGe m S.regs → AllGe m B.regs → AllGe m C.regs →
      Typed m (fun _ => True) (d R S B C))
    (hdP : ∀ R S B C, Pushes 2 (d R S B C))
    {R S UB UC : TabB} (hrk : ColsOf A R.key) (hrv : ColsOf B R.val)
    (hsk : ColsOf A S.key) (hsv : ColsOf C S.val) (hUB : ColsOf B UB.val) (hUC : ColsOf C UC.val) :
    BranchRuns I R.val S.val (funT4 "ldivSel" d R S UB UC) := by
  unfold funT4
  refine BranchRuns.funT (fun Us hsh => ?_) (fun m Us hU => ?_) (fun Us n fg U s' h => ?_)
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := hsh
    dsimp only
    exact (hdR (ColsOf.shape A hrk a1) (ColsOf.shape B hrv a2) (ColsOf.shape A hsk a3)
      (ColsOf.shape C hsv a4) (ColsOf.shape B hUB a6) (ColsOf.shape C hUC a8)).mono
      fun U ⟨u1, u2⟩ => ⟨u1.trans a2, u2.trans a4⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨T5, Us⟩⟩⟩⟩⟩ <;> try exact Typed.throw _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, AllGe, List.mem_append] at hU
    exact hdT (fun a ha => hU a (Or.inl ha)) (fun a ha => hU a (Or.inr (Or.inl ha)))
      (fun a ha => hU a (Or.inr (Or.inr (Or.inl ha)))) (fun a ha => hU a (Or.inr (Or.inr (Or.inr ha))))
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨T5, Us⟩⟩⟩⟩⟩ <;> dsimp only at h <;>
      try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (hdP _ _ _ _) h

/-! ### `ldivBitsB`'s builders: `colCatB` -/

theorem Grows.colCatB (n₁ n₂ a b : Nat) : Grows I (Plan.colCatB n₁ n₂ a b) := by
  unfold Plan.colCatB
  refine (Grows.catB _ _).bind fun q => ?_
  obtain ⟨N, off⟩ := q
  exact (Grows.concatB (Col.sizes [Col.atom "" .i64 a] + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)).bind fun _ =>
    (Grows.col1 _).bind fun _ => Grows.pure _

theorem Typed.colCatB {m n₁ n₂ a b : Nat} (h1 : m ≤ n₁) (h2 : m ≤ n₂) (ha : m ≤ a) (hb : m ≤ b) :
    Typed m (fun r : Nat × Nat => m ≤ r.1 ∧ m ≤ r.2) (Plan.colCatB n₁ n₂ a b) := by
  unfold Plan.colCatB
  refine (Typed.catB h1 h2).bind fun q hq => ?_
  obtain ⟨N, off⟩ := q
  obtain ⟨hN, hoff⟩ := hq
  dsimp only at hN hoff ⊢
  refine ((Typed.concatBOf (S := []) (Col.sizes [Col.atom "" .i64 a] + 1) N n₁ n₂ off _ _ (Nat.lt_succ_self _)
    (.inl hN) h1 h2 ?_ ?_).mono fun r h a ha => (h a ha).resolve_right (by simp)).bind fun cs hcs => ?_
  · intro x hx; simp only [Cols.regs, Col.regs, List.append_nil, List.mem_singleton] at hx; subst hx; exact ha
  · intro x hx; simp only [Cols.regs, Col.regs, List.append_nil, List.mem_singleton] at hx; subst hx; exact hb
  exact (Typed.col1 hcs).bind fun c hc => Typed.pure ⟨hN, hc⟩

theorem Runs.colCatB (n₁ n₂ a b : Nat) : Runs I (fun _ => True) (Plan.colCatB n₁ n₂ a b) := by
  unfold Plan.colCatB
  refine (Runs.catB _ _).bind fun q _ => ?_
  obtain ⟨N, off⟩ := q
  refine (Runs.concatB_atom _ _ _ _ "" "" .i64 .i64 a b).bind fun cs hs => ?_
  rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩ <;> simp only [Cols.shape, reduceCtorEq, List.cons.injEq] at hs
  · cases c <;> simp [Col.shape] at hs
    exact (Runs.col1 _ _ _).bind fun _ _ => Runs.pure trivial
  · exact hs.2.elim


/-! ### `ldivBitsB`: `Grows`, `Typed`, `Runs`, `Pushes` -/

theorem Grows.ldivBitsB (R S UB UC : TabB) : Grows I (Plan.ldivBitsB R S UB UC) := by
  unfold Plan.ldivBitsB
  refine (Grows.code2B _ _ _ _).bind fun q => ?_
  obtain ⟨ka, aR, aS, NA, za, ra⟩ := q
  refine (Grows.code2B _ _ _ _).bind fun q => ?_
  obtain ⟨kb, bR, bU, NB, zb, rb⟩ := q
  refine (Grows.code2B _ _ _ _).bind fun q => ?_
  obtain ⟨kc, cS, cU, NC, zc, rc⟩ := q
  refine (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
    (Grows.scatterB _ _ _ _ _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.whereB _ _).bind fun q => ?_
  obtain ⟨E, eb⟩ := q
  refine (Grows.colCatB _ _ _ _).bind fun q => ?_
  obtain ⟨N, gid⟩ := q
  refine (Grows.call1 _ _).bind fun _ => (Grows.constB _ _).bind fun _ => (Grows.colCatB _ _ _ _).bind fun q => ?_
  obtain ⟨N2, ix⟩ := q
  refine (Grows.csrB _ _ _ _).bind fun q => ?_
  obtain ⟨ends, idx⟩ := q
  refine (Grows.call1 _ _).bind fun _ => (Grows.constB _ _).bind fun _ => (Grows.colCatB _ _ _ _).bind fun q => ?_
  obtain ⟨NS, rr⟩ := q
  refine (Grows.colCatB _ _ _ _).bind fun q => ?_
  obtain ⟨N3, cc⟩ := q
  exact (Grows.bitMatrixB _ _ _ _ _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.callK _ _).bind fun _ =>
    (Grows.nth _ _ _).bind fun _ => Grows.ofBitsB _ _ _ _ _ _ _ _ _

/-- `ldivBitsB` is typed: every register it reads is one it was given. -/
theorem Typed.ldivBitsB {m : Nat} {R S UB UC : TabB} (hr : AllGe m R.regs) (hs : AllGe m S.regs)
    (hUB : AllGe m UB.regs) (hUC : AllGe m UC.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.ldivBitsB R S UB UC) := by
  unfold Plan.ldivBitsB
  refine (Typed.code2B R.key S.key hr.tabN hs.tabN hr.tabK hs.tabK).bind fun q hq => ?_
  obtain ⟨ka, aR, aS, NA, za, ra⟩ := q
  obtain ⟨hka, haR, haS, hNA, hza, hra⟩ := hq
  dsimp only at hka haR haS hNA hza hra ⊢
  refine (Typed.code2B R.val UB.val hr.tabN hUB.tabN hr.tabV hUB.tabV).bind fun q hq => ?_
  obtain ⟨kb, bR, bU, NB, zb, rb⟩ := q
  obtain ⟨hkb, hbR, hbU, hNB, hzb, hrb⟩ := hq
  dsimp only at hkb hbR hbU hNB hzb hrb ⊢
  refine (Typed.code2B S.val UC.val hs.tabN hUC.tabN hs.tabV hUC.tabV).bind fun q hq => ?_
  obtain ⟨kc, cS, cU, NC, zc, rc⟩ := q
  obtain ⟨hkc, hcS, hcU, hNC, hzc, hrc⟩ := hq
  dsimp only at hkc hcS hcU hNC hzc hrc ⊢
  refine (Typed.lit _).bind fun l hl => (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind
    fun ka1 hka1 => ?_
  refine Typed.wordsB.bind fun w1 hw1 => Typed.scatterB.bind fun cnt hcnt => Typed.wordsB.bind fun w0 hw0 =>
    (Typed.mapB hkb hcnt hw0).bind fun eq heq => (Typed.whereB hkb heq).bind fun q hq => ?_
  obtain ⟨E, eb⟩ := q
  obtain ⟨hE, heb⟩ := hq
  dsimp only at hE heb ⊢
  refine (Typed.colCatB hr.tabN hE hbR heb).bind fun q hq => ?_
  obtain ⟨N, gid⟩ := q
  obtain ⟨hN, hgid⟩ := hq
  dsimp only at hN hgid ⊢
  refine (Typed.call1 (by intro a ha; simp at ha; subst ha; exact hka)).bind fun wa hwa => Typed.constB.bind fun ca hca =>
    (Typed.colCatB hr.tabN hE haR hca).bind fun q hq => ?_
  obtain ⟨N2, ix⟩ := q
  obtain ⟨hN2, hix⟩ := hq
  dsimp only at hN2 hix ⊢
  refine (Typed.csrB hN hkb hgid).bind fun q hq => ?_
  obtain ⟨ends, idx⟩ := q
  obtain ⟨hends, hidx⟩ := hq
  dsimp only at hends hidx ⊢
  refine (Typed.call1 (by intro a ha; simp at ha; subst ha; exact hka)).bind fun wa' hwa' => Typed.constB.bind fun ca' hca' =>
    (Typed.colCatB hs.tabN hUC.tabN haS hca').bind fun q hq => ?_
  obtain ⟨NS, rr⟩ := q
  obtain ⟨hNS, hrr⟩ := hq
  dsimp only at hNS hrr ⊢
  refine (Typed.colCatB hs.tabN hUC.tabN hcS hcU).bind fun q hq => ?_
  obtain ⟨N3, cc⟩ := q
  obtain ⟨hN3, hcc⟩ := hq
  dsimp only at hN3 hcc ⊢
  refine (Typed.bitMatrixB hNS hka1 hkc hrr hcc).bind fun mm hmm => (Typed.lit _).bind fun lb hlb =>
    (Typed.callK (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)).bind
    fun os hos => (Typed.nth hos _ _).bind fun o ho => Typed.ofBitsB hkb hkc ho hNB hNC hzb hzc


/-- `code2B` runs and its concatenation `z` (the fifth answer) has `xs`' shape: `Runs.code2B` with that fact kept. -/
theorem Runs.code2Bs {A : Obj} {xs ys : Cols} (hx : ColsOf A xs) (hy : ColsOf A ys) (n₁ n₂ : Nat) :
    Runs I (fun r => Cols.shape r.2.2.2.2.1 = Cols.shape xs) (Plan.code2B n₁ n₂ xs ys) := by
  unfold Plan.code2B
  refine (Runs.catB _ _).bind fun q _ => ?_
  obtain ⟨N, off⟩ := q
  refine (Runs.concatB A hx hy _ _ _ _).bind fun z hz => (Runs.codeB _ _).bind fun q _ => ?_
  obtain ⟨k, c, rep⟩ := q
  exact Runs.posB.bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
    Runs.pure hz

/-- `ldivBitsB` runs, answering a key of `R.val`'s shape and a value of `S.val`'s (`ofBitsB` of the two `code2B`
    concatenations, which have the shapes of `R.val` and `S.val`). -/
theorem Runs.ldivBitsB {A B C : Obj} {R S UB UC : TabB} (hrk : ColsOf A R.key) (hrv : ColsOf B R.val)
    (hsk : ColsOf A S.key) (hsv : ColsOf C S.val) (hUB : ColsOf B UB.val) (hUC : ColsOf C UC.val) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.val ∧ Cols.shape U.val = Cols.shape S.val)
      (Plan.ldivBitsB R S UB UC) := by
  unfold Plan.ldivBitsB
  refine (Runs.code2B hrk hsk _ _).bind fun q _ => ?_
  obtain ⟨ka, aR, aS, NA, za, ra⟩ := q
  refine (Runs.code2Bs hrv hUB _ _).bind fun q hzb => ?_
  obtain ⟨kb, bR, bU, NB, zb, rb⟩ := q
  refine (Runs.code2Bs hsv hUC _ _).bind fun q hzc => ?_
  obtain ⟨kc, cS, cU, NC, zc, rc⟩ := q
  dsimp only at hzb hzc
  refine (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.wordsB _ _).bind fun _ _ =>
    (Runs.scatterB _ _ _ _ _ _).bind fun _ _ => (Runs.wordsB _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.whereB _ _).bind fun q _ => ?_
  obtain ⟨E, eb⟩ := q
  refine (Runs.colCatB _ _ _ _).bind fun q _ => ?_
  obtain ⟨N, gid⟩ := q
  refine (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.constB _ _).bind fun _ _ => (Runs.colCatB _ _ _ _).bind fun q _ => ?_
  obtain ⟨N2, ix⟩ := q
  refine (Runs.csrB _ _ _ _).bind fun q _ => ?_
  obtain ⟨ends, idx⟩ := q
  refine (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.constB _ _).bind fun _ _ => (Runs.colCatB _ _ _ _).bind fun q _ => ?_
  obtain ⟨NS, rr⟩ := q
  refine (Runs.colCatB _ _ _ _).bind fun q _ => ?_
  obtain ⟨N3, cc⟩ := q
  exact (Runs.bitMatrixB _ _ _ _ _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.callK _ _).bind fun r hr => (Runs.nth _ (by rw [hr]; decide)).bind fun _ _ =>
    (Runs.ofBitsB _ _ _ _ _ _ _ _ _).mono fun U ⟨u1, u2⟩ => ⟨u1.trans hzb, u2.trans hzc⟩


/-- `ldivBitsB` pushes its `kbitrows` flag and its `bitMatrixB`'s first call, so it is never spliced (`Pushes.ns`). -/
theorem Pushes.ldivBitsB (R S UB UC : TabB) : Pushes 2 (Plan.ldivBitsB R S UB UC) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  unfold Plan.ldivBitsB
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.code2B (m := 0) _ _ (z _) (z _) (fun a _ => z a) fun a _ => z a)) fun q => ?_).le (by omega)
  obtain ⟨ka, aR, aS, NA, za, ra⟩ := q
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.code2B (m := 0) _ _ (z _) (z _) (fun a _ => z a) fun a _ => z a)) fun q => ?_).le (by omega)
  obtain ⟨kb, bR, bU, NB, zb, rb⟩ := q
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.code2B (m := 0) _ _ (z _) (z _) (fun a _ => z a) fun a _ => z a)) fun q => ?_).le (by omega)
  obtain ⟨kc, cS, cU, NC, zc, rc⟩ := q
  refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun l => ?_
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.call1 (m := 0) fun a _ => z a)) fun ka1 => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.wordsB (m := 0))) fun w1 => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.scatterB (m := 0))) fun cnt => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.wordsB (m := 0))) fun w0 => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapB (m := 0) (z _) (z _) (z _))) fun eq => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.whereB (m := 0) (z _) (z _))) fun q => ?_).le (by omega)
  obtain ⟨E, eb⟩ := q
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.colCatB (m := 0) (z _) (z _) (z _) (z _))) fun q => ?_).le (by omega)
  obtain ⟨N, gid⟩ := q
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.call1 (m := 0) fun a _ => z a)) fun wa => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.constB (m := 0))) fun ca => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.colCatB (m := 0) (z _) (z _) (z _) (z _))) fun q => ?_).le (by omega)
  obtain ⟨N2, ix⟩ := q
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.csrB (m := 0) (z _) (z _) (z _))) fun q => ?_).le (by omega)
  obtain ⟨ends, idx⟩ := q
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.call1 (m := 0) fun a _ => z a)) fun wa' => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.constB (m := 0))) fun ca' => ?_).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.colCatB (m := 0) (z _) (z _) (z _) (z _))) fun q => ?_).le (by omega)
  obtain ⟨NS, rr⟩ := q
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.colCatB (m := 0) (z _) (z _) (z _) (z _))) fun q => ?_).le (by omega)
  obtain ⟨N3, cc⟩ := q
  refine Pushes.bind (k := 1) (l := 0) (Pushes.bitMatrixB _ _ _ _ _) fun mm => Pushes.typed (Q := fun _ => True) ?_
  exact (Typed.lit _).bind fun lb _ => (Typed.callK fun a _ => z a).bind fun os hos => (Typed.nth hos _ _).bind fun o _ =>
    (Typed.ofBitsB (z _) (z _) (z _) (z _) (z _) (fun a _ => z a) fun a _ => z a).mono fun _ _ => trivial


/-- **`BranchRuns` of `funT4 "ldivBits" ldivBitsB R S UB UC`**: `ldivBitsB` on every four tables of `R`'s, `S`'s, `UB`'s,
    `UC`'s shapes, answering `R.val`'s key and `S.val`'s value shape. -/
theorem BranchRuns.ldivBitsB {A B C : Obj} {R S UB UC : TabB} (hrk : ColsOf A R.key) (hrv : ColsOf B R.val)
    (hsk : ColsOf A S.key) (hsv : ColsOf C S.val) (hUB : ColsOf B UB.val) (hUC : ColsOf C UC.val) :
    BranchRuns I R.val S.val (funT4 "ldivBits" Plan.ldivBitsB R S UB UC) := by
  unfold funT4
  refine BranchRuns.funT (fun Us hsh => ?_) (fun m Us hU => ?_) (fun Us n fg U s' h => ?_)
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := hsh
    dsimp only
    exact (Runs.ldivBitsB (ColsOf.shape A hrk a1) (ColsOf.shape B hrv a2) (ColsOf.shape A hsk a3)
      (ColsOf.shape C hsv a4) (ColsOf.shape B hUB a6) (ColsOf.shape C hUC a8)).mono
      fun U ⟨u1, u2⟩ => ⟨u1.trans a2, u2.trans a4⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨T5, Us⟩⟩⟩⟩⟩ <;> try exact Typed.throw _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, AllGe, List.mem_append] at hU
    exact (Typed.ldivBitsB (fun a ha => hU a (Or.inl ha)) (fun a ha => hU a (Or.inr (Or.inl ha)))
      (fun a ha => hU a (Or.inr (Or.inr (Or.inl ha)))) (fun a ha => hU a (Or.inr (Or.inr (Or.inr ha))))).mono
      fun _ _ => trivial
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨T5, Us⟩⟩⟩⟩⟩ <;> dsimp only at h <;>
      try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (Pushes.ldivBitsB _ _ _ _) h

/-! ### `Grows` of `ldivOfB` (`funT4_builds` needs it of the division) -/

theorem Grows.crossB (n m : Nat) (xs ys : Cols) : Grows I (Plan.crossB n m xs ys) := by
  unfold Plan.crossB
  simp only [discard_eq, bind_assoc]
  refine (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.ite ((Grows.lit _).bind fun _ => Grows.pure _)
    ((Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.call1 _ _).bind fun _ => Grows.pure _)).bind
    fun _ => (Grows.nth _ _ _).bind fun _ => (Grows.ite ((Grows.emit rfl _).bind fun _ => Grows.pure _) (Grows.pure _)).bind
    fun _ => ?_
  refine (Grows.pure _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
    (Grows.call1 _ _).bind fun _ => (Grows.guard _ _ _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
    (Grows.constB _ _).bind fun _ => Grows.posB.bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.gatherCols _ _ _ _).bind fun _ => Grows.posB.bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.gatherCols _ _ _ _).bind fun _ => Grows.pure _

theorem Grows.selectB {kb : Nat → Nat → Nat → Bld Nat} (hk : ∀ m mn mx, Grows I (kb m mn mx)) (R S : TabB) :
    Grows I (Plan.selectB kb R S) := by
  rw [selectB_eq]
  exact Grows.funT fun Us => by
    rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> first | exact Grows.throw _ | exact Grows.selBody hk _ _

theorem Grows.ldivOfB (r s UB UC : TabB) : Grows I (Plan.ldivOfB r s UB UC) := by
  unfold Plan.ldivOfB
  refine (Grows.compOneB _ _).bind fun Q => (Grows.ascSeenB _ _).bind fun q => ?_
  obtain ⟨K, g, f, p⟩ := q
  refine (Grows.wordsB _ _).bind fun _ => (Grows.groupFoldB _ _ _ _ _ _ _).bind fun _ => (Grows.catB _ _).bind fun q => ?_
  obtain ⟨N, sh⟩ := q
  refine (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.guard _ _ _).bind fun _ =>
    (Grows.concatB (Col.sizes r.val + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)).bind fun _ =>
    (Grows.ascSeenB _ _).bind fun q => ?_
  obtain ⟨bk, bg, bf, bp⟩ := q
  refine (Grows.call1 _ _).bind fun _ => (Grows.constB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.groupFoldB _ _ _ _ _ _ _).bind fun _ => (Grows.scatterB _ _ _ _ _ _).bind fun _ =>
    (Grows.gatherB _ _ _ _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.constB _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.whereB _ _).bind fun q => ?_
  obtain ⟨M, sel⟩ := q
  refine (Grows.gatherB _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
    (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.coreflB _ _).bind fun _ => (Grows.coreflB _ _).bind fun _ =>
    (Grows.selectB (fun _ _ _ => Grows.mapB _ _ _ _ _ _ _ _) _ _).bind fun _ => (Grows.coreflB _ _).bind fun _ =>
    (Grows.crossB _ _ _ _).bind fun q => ?_
  obtain ⟨T, x, y⟩ := q
  exact Grows.unionB _ _

theorem Grows.ldivRowBoundB (n m : Nat) : Grows I (Plan.ldivRowBoundB n m) := by
  unfold Plan.ldivRowBoundB
  exact (Grows.nubBoundB n).bind fun _ => (Grows.nubBoundB m).bind fun _ =>
    (Grows.call1 _ _).bind fun k => Grows.nubBoundB k

theorem Typed.ldivRowBoundB {m n p : Nat} (hn : m ≤ n) (hp : m ≤ p) :
    Typed m (fun _ => True) (Plan.ldivRowBoundB n p) := by
  unfold Plan.ldivRowBoundB
  exact (Typed.nubBoundB hn).bind fun _ _ => (Typed.nubBoundB hp).bind fun _ _ =>
    (Typed.call1 (by simp; omega)).bind fun _ hk => Typed.nubBoundB hk

/-- A sum below the signed row limit passes all three checks, including addition without overflow. -/
theorem ldivRowBoundB_builds {fg : Array Fun × Array Fun} {rs out : Array Val} {n m : Nat} {a b : USize}
    {k : Bld (Array Nat)} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (hn : rs[n]? = some (.size a)) (hm : rs[m]? = some (.size b)) (h : a.toNat + b.toNat < 2 ^ 63)
    (hk : ∀ R, Extends rs R → ∃ fg', Builds abiOf I fg fg' k R out) :
    ∃ fg', Builds abiOf I fg fg' (ldivRowBoundB n m >>= fun _ => k) rs out := by
  have ha : a < (2 ^ 63 : USize) := by rw [USize.lt_iff_toNat_lt, h63]; omega
  have hb : b < (2 ^ 63 : USize) := by rw [USize.lt_iff_toNat_lt, h63]; omega
  have hab : a + b < (2 ^ 63 : USize) := by
    rw [USize.lt_iff_toNat_lt, h63, USize.toNat_add, h64, Nat.mod_eq_of_lt (by omega)]
    exact h
  unfold ldivRowBoundB
  simp only [bind_assoc]
  refine nubBoundB_builds hn ha fun R1 h1 => nubBoundB_builds (h1 hm) hb fun R2 h2 => ?_
  refine Builds.bind1F (Free.call1 _ _) (addB_builds (h2 (h1 hn)) (h2 (h1 hm))) fun r R3 hr h3 => ?_
  exact nubBoundB_builds hr hab fun R4 h4 => hk R4 fun e => h4 (h3 (h2 (h1 e)))

/-! ### `ldivSelB`'s plan function `ldivSelBody`, as `compSelBody` -/

/-- `ldivSelB`'s plan function on the four tables `R`, `S`, `UB`, `UC`, named. -/
def ldivSelBody (d : TabB → TabB → TabB → TabB → Bld TabB) (bits : Nat) (R S UB UC : TabB) : Bld TabB := do
  ldivRowBoundB R.n UB.n
  ldivRowBoundB S.n UC.n
  let (_, _, _, _, ka, _, _, w) ← groupsB ⟨R.n, R.val, R.key⟩ S
  let T := (← prefixB .add ka w).2
  let big ← call1 (kernel% USize.decLt)
    #[← call1 (kernel% USize.div) #[← call1 (kernel% USize.add) #[ka, ← lit (.size 2)], ← lit (.size Tab.rowBits.toUSize)], T]
  let win ← andB big do
    bitsWinB bits T (← call1 (kernel% USize.add) #[ka, ← lit (.size 1)]) (← code2B R.n UB.n R.val UB.val).1
      (← code2B S.n UC.n S.val UC.val).1
  iteT win R.val S.val (funT4 "ldivBits" ldivBitsB R S UB UC) (funT4 "ldivSel" d R S UB UC)

theorem ldivSelB_eq (d : TabB → TabB → TabB → TabB → Bld TabB) (bits : Nat) (R S UB UC : TabB) :
    ldivSelB d bits R S UB UC = funT4 "ldivSel" (ldivSelBody d bits) R S UB UC := rfl

theorem Grows.funT4 {nm : String} {b : TabB → TabB → TabB → TabB → Bld TabB} (hG : ∀ R S B C, Grows I (b R S B C))
    (R S UB UC : TabB) : Grows I (funT4 nm b R S UB UC) := by
  unfold Plan.funT4
  exact Grows.funT fun Us => by
    rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨T5, Us⟩⟩⟩⟩⟩ <;> first | exact Grows.throw _ | exact hG _ _ _ _

theorem Typed.funT4 {m : Nat} {nm : String} {b : TabB → TabB → TabB → TabB → Bld TabB} {R S UB UC : TabB}
    (hb : ∀ {R S B C : TabB}, AllGe m R.regs → AllGe m S.regs → AllGe m B.regs → AllGe m C.regs →
      Typed m (fun _ => True) (b R S B C))
    (hns : ∀ R S B C n (fg : Array Fun × Array Fun) U s',
      (b R S B C).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s') →
      spliceable s'.1 = false) :
    Typed m (fun V => AllGe m V.regs) (funT4 nm b R S UB UC) := by
  unfold Plan.funT4
  refine Typed.funTNS (fun Us hU => ?_) (fun Us n fg U s' h => ?_)
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨T5, Us⟩⟩⟩⟩⟩ <;> try exact Typed.throw _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, AllGe, List.mem_append] at hU
    exact hb (fun a ha => hU a (Or.inl ha)) (fun a ha => hU a (Or.inr (Or.inl ha)))
      (fun a ha => hU a (Or.inr (Or.inr (Or.inl ha)))) (fun a ha => hU a (Or.inr (Or.inr (Or.inr ha))))
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨B1, _ | ⟨C1, _ | ⟨T5, Us⟩⟩⟩⟩⟩ <;> dsimp only at h <;>
      try exact Pushes.ns (Pushes.throw _) h
    exact hns _ _ _ _ _ _ _ _ h

theorem Typed.ldivSelBody {m : Nat} {d : TabB → TabB → TabB → TabB → Bld TabB} (bits : Nat)
    (hd : ∀ {R S B C : TabB}, AllGe m R.regs → AllGe m S.regs → AllGe m B.regs → AllGe m C.regs →
      Typed m (fun _ => True) (d R S B C))
    (hdn : ∀ R S B C n (fg : Array Fun × Array Fun) U s',
      (d R S B C).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s') →
      spliceable s'.1 = false)
    {R S UB UC : TabB} (hR : AllGe m R.regs) (hS : AllGe m S.regs) (hUB : AllGe m UB.regs) (hUC : AllGe m UC.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.ldivSelBody d bits R S UB UC) := by
  have hRs : AllGe m (TabB.regs ⟨R.n, R.val, R.key⟩) := AllGe.mkTab hR.tabN hR.tabV hR.tabK
  unfold Plan.ldivSelBody
  refine (Typed.ldivRowBoundB hR.tabN hUB.tabN).bind fun _ _ => (Typed.ldivRowBoundB hS.tabN hUC.tabN).bind fun _ _ => ?_
  refine (Typed.groupsB hRs hS).bind fun x hx => ?_
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  have hK : m ≤ K := hx K (by simp [reg8])
  have hw : m ≤ w := hx w (by simp [reg8])
  refine (Typed.prefixB (lv := m) hK hw).bind fun ⟨_, T⟩ hT => (Typed.lit _).bind fun l1 h1 => ?_
  refine (Typed.call1 (by simp; omega)).bind fun a1 h2 => (Typed.lit _).bind fun l2 h3 => ?_
  refine (Typed.call1 (by simp; omega)).bind fun a2 h4 => (Typed.call1 (by simp; omega)).bind fun big hbig => ?_
  refine (Typed.andB hbig ?_).bind fun win hwin => Typed.iteT hwin
    (Typed.funT4 (fun hR hS hB hC => (Typed.ldivBitsB hR hS hB hC).mono fun _ _ => trivial)
      fun R S B C n fg U s' h => Pushes.ns (Pushes.ldivBitsB R S B C) h)
    (Typed.funT4 (fun hR hS hB hC => hd hR hS hB hC) hdn)
  refine (Typed.lit _).bind fun l3 h5 => (Typed.call1 (by simp; omega)).bind fun a3 h6 => ?_
  refine (Typed.code2B _ _ hR.tabN hUB.tabN hR.tabV hUB.tabV).bind fun a ha => ?_
  refine (Typed.code2B _ _ hS.tabN hUC.tabN hS.tabV hUC.tabV).bind fun b hb => ?_
  exact Typed.bitsWinB (by simp at hT; omega) h6 ha.1 hb.1

/-- `ldivSelBody` pushes the `lit` and `call1` of its `ka + 2`, so it is never spliced (`Pushes.ns`); the rest is
    `Typed 0` as `Typed.ldivSelBody`, the division `d` too (`hd`). -/
theorem Pushes.ldivSelBody {d : TabB → TabB → TabB → TabB → Bld TabB}
    (hd : ∀ R S B C, Typed 0 (fun _ => True) (d R S B C)) (hdP : ∀ R S B C, Pushes 2 (d R S B C)) (bits : Nat)
    (R S UB UC : TabB) : Pushes 2 (Plan.ldivSelBody d bits R S UB UC) := by
  have h0 : ∀ l : List Nat, AllGe 0 l := fun l a _ => Nat.zero_le a
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  unfold Plan.ldivSelBody
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.ldivRowBoundB (z R.n) (z UB.n))) fun _ => ?_
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.ldivRowBoundB (z S.n) (z UC.n))) fun _ => ?_
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.groupsB (h0 _) (h0 _))) fun x => ?_).le (by omega)
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  refine (Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.prefixB (lv := 0) (z K) (z w))) fun q => ?_).le
    (by omega)
  obtain ⟨_, T⟩ := q
  refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun l1 => ?_
  refine Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _) fun a1 => Pushes.typed (Q := fun _ => True) ?_
  refine (Typed.lit _).bind fun l2 _ => (Typed.call1 fun a _ => z a).bind fun a2 _ =>
    (Typed.call1 fun a _ => z a).bind fun big hbig => ?_
  refine (Typed.andB hbig ?_).bind fun win hwin => (Typed.iteT hwin
    (Typed.funT4 (fun hR hS hB hC => (Typed.ldivBitsB hR hS hB hC).mono fun _ _ => trivial)
      fun R S B C n fg U s' h => Pushes.ns (Pushes.ldivBitsB R S B C) h)
    (Typed.funT4 (fun _ _ _ _ => hd _ _ _ _) fun R S B C n fg U s' h => Pushes.ns (hdP R S B C) h)).mono
    fun _ _ => trivial
  refine (Typed.lit _).bind fun l3 _ => (Typed.call1 fun a _ => z a).bind fun a3 h6 => ?_
  refine (Typed.code2B _ _ (z _) (z _) (h0 _) (h0 _)).bind fun a ha => ?_
  refine (Typed.code2B _ _ (z _) (z _) (h0 _) (h0 _)).bind fun b hb => ?_
  exact Typed.bitsWinB (z _) h6 ha.1 hb.1

theorem Grows.ldivSelBody {d : TabB → TabB → TabB → TabB → Bld TabB} (hd : ∀ R S B C, Grows I (d R S B C)) (bits : Nat)
    (R S UB UC : TabB) : Grows I (Plan.ldivSelBody d bits R S UB UC) := by
  unfold Plan.ldivSelBody
  refine (Grows.ldivRowBoundB _ _).bind fun _ => (Grows.ldivRowBoundB _ _).bind fun _ => ?_
  refine (Grows.groupsB _ _).bind fun x => ?_
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  refine (Grows.prefixB _ _ _).bind fun ⟨_, T⟩ => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
    (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.call1 _ _).bind fun _ => ?_
  refine (Grows.andB ((Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.code2B _ _ _ _).bind fun _ =>
    (Grows.code2B _ _ _ _).bind fun _ => Grows.bitsWinB _ _ _ _ _)).bind fun _ =>
    Grows.iteT (Grows.funT4 (fun _ _ _ _ => Grows.ldivBitsB _ _ _ _) _ _ _ _) (Grows.funT4 hd _ _ _ _)

/-! ### `ldivSelB` builds `Tab.ldivSel Tab.ldivOf` -/

/-- `compGroups`' guard bounds the two row counts: `n * m + n + m < 2^63`. -/
theorem compGroups_lt {A B C : Obj} {R : Tab A B} {S : Tab B C}
    {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc} (h : R.compGroups S = .ok x) :
    R.n.toNat + S.n.toNat < 2 ^ 63 := by
  unfold Tab.compGroups at h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := except_bind_ok h; cases h
  rename_i hlt
  have := Nat.zero_le (R.n.toNat * S.n.toNat)
  omega

/-- **`ldivSelB d bits` builds `Tab.ldivSel f bits`** where the division `d` builds `f` (`hL`: `ldivOfB` builds
    `Tab.ldivOf`, `ldivB` builds `Tab.ldiv`) and grows, is typed, pushes and runs as a plan function's body; `Tot` gives
    `LdivBitsPre` (the `2^63` bounds and `colCat` stream the kernels do not give) and `d`'s own `Td`. The `compGroups`
    facts are `compPre_total`, `compGroups_lt`, and the `ldivBits` kernel answers are `codePre_total`,
    `bitMatrixAgree_total`, `matAgree_total`, `eqZero_total`, as `compSelB_builds`:
    `funT4_builds`, `groupsB_builds`, `prefixB_rows_builds`, the bit `rowBits · T > ka + 2`, `andB` of `bitsWinB` over the two
    `code2B`s, then `iteT` of `ldivBitsB_builds` or of `d` (`hL`); the other branch runs. -/
theorem ldivSelB_builds_of (hT : TagOff) (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h64 : System.Platform.numBits = 64) {bits : Nat} (hbits : bits < 2 ^ 32) (A B C : Obj)
    {Tot Td : Tab A B → Tab A C → Tab B B → Tab C C → Prop}
    {f : Tab A B → Tab A C → Tab B B → Tab C C → Except String (Tab B C)} {d : TabB → TabB → TabB → TabB → Bld TabB}
    (hL : DivSpec I A B C Td f d) (hTot : ∀ r s ub uc, Tot r s ub uc → r.WF ∧ ub.WF ∧ Td r s ub uc)
    (dG : ∀ R S B C, Grows I (d R S B C))
    (dT : ∀ {m : Nat} {R S B C : TabB}, AllGe m R.regs → AllGe m S.regs → AllGe m B.regs → AllGe m C.regs →
      Typed m (fun _ => True) (d R S B C))
    (dP : ∀ R S B C, Pushes 2 (d R S B C))
    (dR : ∀ {r s UB UC : TabB}, ColsOf A r.key → ColsOf B r.val → ColsOf A s.key → ColsOf C s.val →
      ColsOf B UB.val → ColsOf C UC.val →
      Runs I (fun U => Cols.shape U.key = Cols.shape r.val ∧ Cols.shape U.val = Cols.shape s.val) (d r s UB UC)) :
    DivSpec I A B C Tot (Tab.ldivSel f bits) (ldivSelB d bits) := by
  intro R S UB UC U R' S' ub uc fg rs kk out hRk hRv hSk hSv hbk hbv hck hcv hR hS hB hC hsel htot hfo hkk
  have hpre := compPre_total B A C (⟨R.n, R.val, R.key⟩ : Tab B A) S
  have hRows := Tab.ldivRowsOk_of_ldivSel hsel
  have hFacts := hTot _ _ _ _ htot
  have hbp := ldivBitsPre_of_ldivSel hsel hFacts.1 hFacts.2.1
  have hs63 : 2 ^ 63 < USize.size := by have := USize.toNat_lt_size (2 ^ 63 : USize); omega
  have htn : ∀ k, k < 2 ^ 63 → k.toUSize.toNat = k := fun k hk => USize.toNat_ofNat_of_lt' (by omega)
  simp only [Tab.ldivSel, if_pos hRows] at hsel
  obtain ⟨⟨Nv, pv, gv, fv, Kv, cRv, cSv, wv⟩, hG, hsel⟩ := except_bind_ok hsel
  obtain ⟨y, hy, hsel⟩ := except_bind_ok hsel
  obtain ⟨hz, hn, hwn, hlt⟩ := hpre _ _ _ _ _ _ _ _ hG
  have hK := compGroups_K hG
  dsimp only at hsel
  rw [ldivSelB_eq]
  refine funT4_builds (Y := U) (K := R'.val) (V := S'.val) hRv hSv hfo
    (Grows.ldivSelBody dG bits)
    (fun hR hS hB hC => (Typed.ldivSelBody bits dT (fun R S B C n fg U s' h => Pushes.ns (dP R S B C) h)
      hR hS hB hC).mono fun _ _ => trivial)
    hR hS hB hC ?_ hkk
  intro R1 S1 B1 C1 rs' kt ot s1k s1v s2k s2v s3k s3v s4k s4v hR1 hS1 hB1 hC1 hk'
  have hA1k := ColsOf.shape A hRk s1k
  have hB1v := ColsOf.shape B hRv s1v
  have hA2k := ColsOf.shape A hSk s2k
  have hC2v := ColsOf.shape C hSv s2v
  have hbk' := ColsOf.shape B hbk s3k
  have hbv' := ColsOf.shape B hbv s3v
  have hck' := ColsOf.shape C hck s4k
  have hcv' := ColsOf.shape C hcv s4v
  unfold ldivSelBody
  simp only [bind_assoc]
  -- the registers of each table's columns, and the read of `R1` in the order `groupsB` of the converse expects
  have hRe : R1.regs = R1.n :: (Cols.regs R1.key ++ Cols.regs R1.val) := by simp [TabB.regs, Cols.regs_append]
  have hSe : S1.regs = S1.n :: (Cols.regs S1.key ++ Cols.regs S1.val) := by simp [TabB.regs, Cols.regs_append]
  have hBe : B1.regs = B1.n :: (Cols.regs B1.key ++ Cols.regs B1.val) := by simp [TabB.regs, Cols.regs_append]
  have hCe : C1.regs = C1.n :: (Cols.regs C1.key ++ Cols.regs C1.val) := by simp [TabB.regs, Cols.regs_append]
  have hR1' := hR1
  have hS1' := hS1
  have hB1' := hB1
  have hC1' := hC1
  rw [hRe] at hR1'
  rw [hSe] at hS1'
  rw [hBe] at hB1'
  rw [hCe] at hC1'
  obtain ⟨hRn, hR1'⟩ := mapM_get_cons hR1'
  obtain ⟨hSn, hS1'⟩ := mapM_get_cons hS1'
  obtain ⟨hBn, hB1'⟩ := mapM_get_cons hB1'
  obtain ⟨hCn, hC1'⟩ := mapM_get_cons hC1'
  obtain ⟨hRk', hRv'⟩ := mapM_split (ColsOf.regs_length hA1k R.key) hR1'
  obtain ⟨-, hSv'⟩ := mapM_split (ColsOf.regs_length hA2k S.key) hS1'
  obtain ⟨-, hBv'⟩ := mapM_split (ColsOf.regs_length hbk' UB.key) hB1'
  obtain ⟨-, hCv'⟩ := mapM_split (ColsOf.regs_length hck' UC.key) hC1'
  have hRsw : (⟨R1.n, R1.val, R1.key⟩ : TabB).regs.mapM (fun i => rs'[i]?) =
      some (.size R.n :: (R.val.regVals ++ R.key.regVals)) := by
    have e : (⟨R1.n, R1.val, R1.key⟩ : TabB).regs = R1.n :: (Cols.regs R1.val ++ Cols.regs R1.key) := by
      simp [TabB.regs, Cols.regs_append]
    rw [e]; simp [List.mapM_cons, List.mapM_append, hRn, hRv', hRk']
  refine ldivRowBoundB_builds h63 h64 hRn hBn hRows.1 fun Q m1 => ?_
  refine ldivRowBoundB_builds h63 h64 (m1 hSn) (m1 hCn) hRows.2 fun Q' m2 => ?_
  have hExt : Extends rs' Q' := fun h => m2 (m1 h)
  refine groupsB_builds hc h63 B A C hB1v hA1k hA2k hC2v (mapM_extends hExt hRsw)
    (mapM_extends hExt hS1) hG hz hn hfo ?_
  intro fg2 Rn x1 x2 x3 x4 x5 x6 x7 x8 he2 hf2 ho2 hExt'
  intro hread
  have hext : Extends rs' Rn := fun h => hExt' (hExt h)
  obtain ⟨-, hx'⟩ := mapM_get_cons hread
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hx5, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hx8, -⟩ := mapM_get_cons hx'
  dsimp only
  -- the division `d`, taken where either test fails, from any registers past the groups
  have hElse : ∀ (fgw : Array Fun × Array Fun) (Rw : Array Val) (wn : Nat), (∃ x, fgw.1 = fg.1 ++ x) →
      GExt I fg fgw → Ordered fgw.1 → Extends Rn Rw → Rw[wn]? = some (.bit false) →
      f R S UB UC = .ok U →
      ∃ fg', Builds abiOf I fgw fg' (iteT wn R1.val S1.val (funT4 "ldivBits" ldivBitsB R1 S1 B1 C1)
        (funT4 "ldivSel" d R1 S1 B1 C1) >>= kt) Rw ot := by
    intro fgw Rw wn hew hfw how hEw hwn' hT'
    have hE : Extends rs' Rw := fun h => hEw (hext h)
    obtain ⟨re, je, n', fg3, hr, h31, h32⟩ :=
      BranchRuns.ldivBitsB (I := I) hA1k hB1v hA2k hC2v hbv' hcv' wn Rw.size fgw (fun _ => Pure.pure none)
    have hot : Ordered fg3.1 :=
      ((Grows.iteFlat (I := I) (Grows.funT fun _ => Grows.funT4 (fun _ _ _ _ => Grows.ldivBitsB _ _ _ _) _ _ _ _)) _ _ _ hr how
        (by simp [Instr.callsB])).1
    refine iteT_false_builds (T := U) hB1v hC2v hwn' hr ⟨h31, h32⟩ (fun kt' ot' hc' => ?_)
      fun fg4 W ys e4 g4 u1 u2 hu => ⟨fg4, hk' fg4 W (Rw ++ ys) (fun h => get_app (hE h)) (u1.trans s1v)
        (u2.trans s2v) hu⟩
    refine funTab0_builds (Y := U) hot
      (fun _ => Grows.funT4 dG _ _ _ _)
      ((Typed.funT4 dT (fun R S B C n fg U s' h => Pushes.ns (dP R S B C) h)).mono fun _ _ => trivial)
      (fun kt'' ot'' h'' => ?_)
      fun fg5 W ys5 _ _ _ u1 u2 hu => ⟨fg5, hc' fg5 W (Rw ++ ys5) (fun h => get_app h) u1 u2 hu⟩
    refine funT4_builds (Y := U) hB1v hC2v hot dG dT (mapM_extends hE hR1)
      (mapM_extends hE hS1) (mapM_extends hE hB1) (mapM_extends hE hC1) ?_
      fun fg5 W ys5 _ _ _ u1 u2 hu => ⟨fg5, h'' fg5 W (Rw ++ ys5) (fun h => get_app h)
        (ColsOf.shape B hB1v u1) (ColsOf.shape C hC2v u2) hu⟩
    intro R2 S2 B2 C2 rs2 kt2 ot2 t1 t2 t3 t4 t5 t6 t7 t8 hR2 hS2 hB2 hC2 hc2
    exact hL (r := R) (s := S) (UB := UB) (UC := UC) (U := U) (r' := R2) (s' := S2) (ub := B2) (uc := C2)
      (ColsOf.shape A hA1k t1) (ColsOf.shape B hB1v t2) (ColsOf.shape A hA2k t3) (ColsOf.shape C hC2v t4)
      (ColsOf.shape B hbk' t5) (ColsOf.shape B hbv' t6) (ColsOf.shape C hck' t7) (ColsOf.shape C hcv' t8)
      hR2 hS2 hB2 hC2 hT' hFacts.2.2 hot
      fun fg6 W ys6 _ _ _ w1 w2 hw => ⟨fg6, hc2 fg6 W (rs2 ++ ys6) (fun h => get_app h) (w1.trans t2) (w2.trans t4) hw⟩
  refine prefixB_rows_builds hx5 hx8 hy hlt ho2 ?_
  intro fg3 p0 l0 ys he3 hf3 ho3 hy63 hl0
  dsimp only
  refine litE fun l1 Q1 hl1 m1 => ?_
  refine Builds.bind1F (Free.call1 _ _) (addB_builds (m1 (get_app hx5)) hl1) fun a1 Q2 ha1 m2 => ?_
  refine litE fun l2 Q3 hl2 m3 => ?_
  refine Builds.bind1F (Free.call1 _ _) (divB_builds (m3 ha1) hl2) fun a2 Q4 ha2 m4 => ?_
  refine Builds.bind1F (Free.call1 _ _) (ltB_builds ha2 (m4 (m3 (m2 (m1 hl0))))) fun big Q5 hbig m5 => ?_
  have X5 : Extends Rn Q5 := fun h => m5 (m4 (m3 (m2 (m1 (get_app h)))))
  have X5' : Extends rs' Q5 := fun h => X5 (hext h)
  have hl05 : Q5[l0]? = some (.size y.toUSize) := m5 (m4 (m3 (m2 (m1 hl0))))
  have he3' : ∃ x, fg3.1 = fg.1 ++ x := FExt.trans he2 he3
  -- the model's first test, `rowBits · T ≤ ka + 2`, as the plan's `(ka + 2) / rowBits < T` in `USize`
  have hbv2 : decide ((Kv + 2) / Tab.rowBits.toUSize < y.toUSize) = decide ¬ (Tab.rowBits * y ≤ Kv.toNat + 2) := by
    have hrb : Tab.rowBits.toUSize.toNat = 64 := by
      rw [Nat.toUSize, USize.toNat_ofNat', h64]; exact Nat.mod_eq_of_lt (by unfold Tab.rowBits; omega)
    have hk2 : (Kv + 2).toNat = Kv.toNat + 2 := by
      rw [USize.toNat_add, show (2 : USize).toNat = 2 from htn 2 (by omega)]
      exact Nat.mod_eq_of_lt (by rw [h64]; omega)
    simp only [decide_eq_decide, USize.lt_iff_toNat_lt, USize.toNat_div, hrb, hk2, htn y hy63,
      Nat.div_lt_iff_lt_mul (by omega : 0 < 64)]
    unfold Tab.rowBits; omega
  rw [hbv2] at hbig
  have hk1 : (Kv + 1).toNat = Kv.toNat + 1 := by
    rw [USize.toNat_add, show (1 : USize).toNat = 1 from htn 1 (by omega)]
    exact Nat.mod_eq_of_lt (by rw [h64]; omega)
  have hdR : Runs I (fun _ => True) (lit (.size 1) >>= fun l3 => call1 (kernel% USize.add) #[x5, l3] >>= fun a3 =>
      code2B R1.n B1.n R1.val B1.val >>= fun a => code2B S1.n C1.n S1.val C1.val >>= fun b =>
      bitsWinB bits l0 a3 a.1 b.1) :=
    (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.code2B hB1v hbv' _ _).bind fun _ _ =>
      (Runs.code2B hC2v hcv' _ _).bind fun _ _ => Runs.bitsWinB hbits _ _ _ _
  have hdG : Grows I (lit (.size 1) >>= fun l3 => call1 (kernel% USize.add) #[x5, l3] >>= fun a3 =>
      code2B R1.n B1.n R1.val B1.val >>= fun a => code2B S1.n C1.n S1.val C1.val >>= fun b =>
      bitsWinB bits l0 a3 a.1 b.1) :=
    (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.code2B _ _ _ _).bind fun _ =>
      (Grows.code2B _ _ _ _).bind fun _ => Grows.bitsWinB _ _ _ _ _
  by_cases hsm : Tab.rowBits * y ≤ Kv.toNat + 2
  · rw [if_pos hsm] at hsel
    have hb5 : Q5[big]? = some (.bit false) := by simpa [hsm] using hbig
    obtain ⟨fg4, he4, hf4, ho4, hB4⟩ := andB_false_builds hb5 hdR hdG ho3
    refine Builds.bind1F (Free.andB _ _) hB4 fun win Q6 hwin m6 => ?_
    exact hElse fg4 Q6 win (FExt.trans he3' he4) (hf2.trans (hf3.trans hf4)) ho4 (fun h => m6 (X5 h)) hwin hsel
  rw [if_neg hsm] at hsel
  have hb5 : Q5[big]? = some (.bit true) := by simpa [hsm] using hbig
  obtain ⟨⟨k1, e1, e2, Zs1⟩, hc1, hsel⟩ := except_bind_ok hsel
  obtain ⟨⟨k2, e3, e4, Zs2⟩, hc2, hsel⟩ := except_bind_ok hsel
  dsimp only at hsel
  have hD2 : ∃ fg5, Builds abiOf I fg3 fg5 ((lit (.size 1) >>= fun l3 => call1 (kernel% USize.add) #[x5, l3] >>= fun a3 =>
      code2B R1.n B1.n R1.val B1.val >>= fun a => code2B S1.n C1.n S1.val C1.val >>= fun b =>
      bitsWinB bits l0 a3 a.1 b.1) >>= fun r => pure #[r]) Q5
      #[.bit (Tab.bitsWin bits y (Kv.toNat + 1) k1.toNat k2.toNat)] := by
    simp only [bind_assoc]
    refine litE fun l3 Q6 hl3 m6 => ?_
    refine Builds.bind1F (Free.call1 _ _) (addB_builds (m6 (X5 hx5)) hl3) fun a3 Q7 ha3 m7 => ?_
    refine code2B_ok hT h63 B (x := R.val) (y := UB.val) hB1v hbv' (mapM_extends (fun h => m7 (m6 (X5' h))) hRv')
      (mapM_extends (fun h => m7 (m6 (X5' h))) hBv') (m7 (m6 (X5' hRn))) (m7 (m6 (X5' hBn))) hbp.1 hc1
      (fun _ Z _ _ => codePre_total Z) ho3 ?_
    intro fg6 Q8 a6 b6 c6 d6 zs6 e6 _ _ ho6 m8 _ _ hr6
    obtain ⟨hka6, -⟩ := mapM_get_cons hr6
    dsimp only
    refine code2B_ok hT h63 C (x := S.val) (y := UC.val) hC2v hcv'
      (mapM_extends (fun h => m8 (m7 (m6 (X5' h)))) hSv') (mapM_extends (fun h => m8 (m7 (m6 (X5' h)))) hCv')
      (m8 (m7 (m6 (X5' hSn)))) (m8 (m7 (m6 (X5' hCn)))) hbp.2.1 hc2 (fun _ Z _ _ => codePre_total Z) ho6 ?_
    intro fg7 Q9 a7 b7 c7 d7 zs7 e7 _ _ _ m9 _ _ hr7
    obtain ⟨hkc7, -⟩ := mapM_get_cons hr7
    dsimp only
    have hwb := bitsWinB_builds (I := I) (fg := fg7) (bits := bits) (m9 (m8 (m7 (m6 hl05)))) (m9 (m8 ha3)) (m9 hka6) hkc7 hbits h64
    rw [htn y hy63, hk1] at hwb
    exact ⟨fg7, hwb⟩
  obtain ⟨fg5, hD2⟩ := hD2
  have ho5 : Ordered fg5.1 := Builds.ordered hD2 (hdG.bind fun _ => Grows.pure _) ho3
  have he5 : ∃ x, fg5.1 = fg.1 ++ x := FExt.trans he3' hD2.1
  have hf5 : GExt I fg fg5 := hf2.trans (hf3.trans hD2.2.1)
  refine Builds.bind1F (Free.andB _ _) (andB_buildsG hb5 hD2) fun win Q6 hwin m6 => ?_
  by_cases hwn2 : Tab.bitsWin bits y (Kv.toNat + 1) k1.toNat k2.toNat = true
  · rw [if_pos hwn2] at hsel
    rw [hwn2] at hwin
    refine iteT_true_builds (T := U) hB1v hC2v hwin (fun kt' ot' hc' => ?_)
      (fun fg1 _ _ => BranchRuns.divB dR dT dP hA1k hB1v hA2k hC2v hbv' hcv' win Q6.size fg1
        (fun _ => Pure.pure none))
      fun fg4 W ys4 e4 g4 u1 u2 hu => ⟨fg4, hk' fg4 W (Q6 ++ ys4) (fun h => get_app (m6 (X5' h))) (u1.trans s1v)
        (u2.trans s2v) hu⟩
    refine funTab0_builds (Y := U) ho5
      (fun _ => Grows.funT4 (fun _ _ _ _ => Grows.ldivBitsB _ _ _ _) _ _ _ _)
      ((Typed.funT4 (fun hR hS hB hC => (Typed.ldivBitsB hR hS hB hC).mono fun _ _ => trivial)
        (fun R S B C n fg U s' h => Pushes.ns (Pushes.ldivBitsB R S B C) h)).mono fun _ _ => trivial)
      (fun kt'' ot'' h'' => ?_)
      fun fg7 W ys7 _ _ _ u1 u2 hu => ⟨fg7, hc' fg7 W (Q6 ++ ys7) (fun h => get_app h) u1 u2 hu⟩
    refine funT4_builds (Y := U) hB1v hC2v ho5 (fun _ _ _ _ => Grows.ldivBitsB _ _ _ _)
      (fun hR hS hB hC => (Typed.ldivBitsB hR hS hB hC).mono fun _ _ => trivial)
      (mapM_extends (fun h => m6 (X5' h)) hR1) (mapM_extends (fun h => m6 (X5' h)) hS1)
      (mapM_extends (fun h => m6 (X5' h)) hB1) (mapM_extends (fun h => m6 (X5' h)) hC1) ?_
      fun fg7 W ys7 _ _ _ u1 u2 hu => ⟨fg7, h'' fg7 W (Q6 ++ ys7) (fun h => get_app h)
        (ColsOf.shape B hB1v u1) (ColsOf.shape C hC2v u2) hu⟩
    intro R2 S2 B2 C2 rs2 kt2 ot2 t1 t2 t3 t4 t5 t6 t7 t8 hR2 hS2 hB2 hC2 hc2
    exact ldivBitsB_builds hT h63 (ColsOf.shape A hA1k t1) (ColsOf.shape B hB1v t2) (ColsOf.shape A hA2k t3)
      (ColsOf.shape C hC2v t4) (ColsOf.shape B hbk' t5) (ColsOf.shape B hbv' t6) (ColsOf.shape C hck' t7)
      (ColsOf.shape C hcv' t8) hR2 hS2 hB2 hC2 hsel (compGroups_lt hG) hbp ho5
      fun fg9 W Rn9 ext _ _ _ u1 u2 hu => ⟨fg9, hc2 fg9 W Rn9 ext (u1.trans t2) (u2.trans t4) hu⟩
  rw [if_neg hwn2] at hsel
  rw [Bool.not_eq_true] at hwn2
  rw [hwn2] at hwin
  exact hElse fg5 Q6 win he5 hf5 ho5 (fun h => m6 (X5 h)) hwin hsel

/-- Specialization to the original `LdivBitsPre` interface. -/
theorem ldivSelB_builds (hT : TagOff) (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h64 : System.Platform.numBits = 64) {bits : Nat} (hbits : bits < 2 ^ 32) (A B C : Obj)
    {Tot Td : Tab A B → Tab A C → Tab B B → Tab C C → Prop}
    {f : Tab A B → Tab A C → Tab B B → Tab C C → Except String (Tab B C)} {d : TabB → TabB → TabB → TabB → Bld TabB}
    (hL : DivSpec I A B C Td f d) (hTot : ∀ r s ub uc, Tot r s ub uc → LdivBitsPre r s ub uc ∧ Td r s ub uc)
    (dG : ∀ R S B C, Grows I (d R S B C))
    (dT : ∀ {m : Nat} {R S B C : TabB}, AllGe m R.regs → AllGe m S.regs → AllGe m B.regs → AllGe m C.regs →
      Typed m (fun _ => True) (d R S B C))
    (dP : ∀ R S B C, Pushes 2 (d R S B C))
    (dR : ∀ {r s UB UC : TabB}, ColsOf A r.key → ColsOf B r.val → ColsOf A s.key → ColsOf C s.val →
      ColsOf B UB.val → ColsOf C UC.val →
      Runs I (fun U => Cols.shape U.key = Cols.shape r.val ∧ Cols.shape U.val = Cols.shape s.val) (d r s UB UC)) :
    DivSpec I A B C Tot (Tab.ldivSel f bits) (ldivSelB d bits) :=
  ldivSelB_builds_of hT hc h63 h64 hbits A B C hL (fun r s ub uc h =>
    let ⟨hp, hd⟩ := hTot r s ub uc h
    ⟨hp.2.2.1, hp.2.2.2, hd⟩) dG dT dP dR

/-- `ldivSelB ldivOfB bitsMax` builds `Tab.ldivSel Tab.ldivOf bitsMax` under `LdivBitsPre`: `ldivSelB_builds` at `bitsMax`. -/
theorem ldivBits_builds (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (hbits : Tab.bitsMax < 2 ^ 32) (A B C : Obj) : LdivSelSpec I A B C LdivBitsPre Tab.bitsMax :=
  ldivSelB_builds hT hT.catOff h63 h64 hbits A B C (ldivOfSpec hT h63 A B C) (fun _ _ _ _ h => ⟨h, trivial⟩)
    Grows.ldivOfB (fun hR hS hB hC => (Typed.ldivOfB hR hS hB hC).mono fun _ _ => trivial) Pushes.ldivOfB
    fun hrk hrv hsk hsv hUB hUC => Runs.ldivOfB hrk hrv hsk hsv hUB hUC

/-! ### `ldivB` (`canonT` of each side, then `ldivOfB`) as `ldivSelB`'s division: what `ldivSelB_builds` asks of it -/

theorem Grows.ldivB (r s UB UC : TabB) : Grows I (Plan.ldivB r s UB UC) :=
  (Grows.canonT _).bind fun _ => (Grows.canonT _).bind fun _ => Grows.ldivOfB _ _ _ _

theorem Typed.ldivB {m : Nat} {r s UB UC : TabB} (hr : AllGe m r.regs) (hs : AllGe m s.regs)
    (hUB : AllGe m UB.regs) (hUC : AllGe m UC.regs) : Typed m (fun U => AllGe m U.regs) (Plan.ldivB r s UB UC) :=
  (Typed.canonT _ hr).bind fun _ h1 => (Typed.canonT _ hs).bind fun _ h2 => Typed.ldivOfB h1 h2 hUB hUC

theorem Pushes.ldivB (r s UB UC : TabB) : Pushes 2 (Plan.ldivB r s UB UC) :=
  (((Pushes.canonT _).bind fun _ => (Pushes.canonT _).bind fun _ => Pushes.ldivOfB _ _ _ _)).le (by omega)

theorem Runs.ldivB {A B C : Obj} {r s UB UC : TabB} (hrk : ColsOf A r.key) (hrv : ColsOf B r.val)
    (hsk : ColsOf A s.key) (hsv : ColsOf C s.val) (hUB : ColsOf B UB.val) (hUC : ColsOf C UC.val) :
    Runs I (fun U => Cols.shape U.key = Cols.shape r.val ∧ Cols.shape U.val = Cols.shape s.val)
      (Plan.ldivB r s UB UC) :=
  (Runs.canonT r).bind fun r' ⟨k1, v1⟩ => (Runs.canonT s).bind fun s' ⟨k2, v2⟩ =>
    (Runs.ldivOfB (ColsOf.shape A hrk k1) (ColsOf.shape B hrv v1) (ColsOf.shape A hsk k2) (ColsOf.shape C hsv v2) hUB
      hUC).mono fun _ ⟨u1, u2⟩ => ⟨u1.trans v1, u2.trans v2⟩

/-- **`rdivB` builds `GenK.rdiv`'s table** with `Tot := LdivBitsPre` of the converses: `rdivB_builds` at the bits plan. The
    premises beyond the registers are `LdivBitsPre Sc Rc UB UA` (the two `USize` bounds and `Sc.WF`, `UB.WF`). -/
theorem rdivBits_builds (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (hbits : Tab.bitsMax < 2 ^ 32) {A B C : Obj} :
    ∀ {R : Tab A C} {S : Tab B C} {UA : Tab A A} {UB : Tab B B} {U : Tab A B} {R' S' ua ub : TabB}
      {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val},
    ColsOf A R'.key → ColsOf C R'.val → ColsOf B S'.key → ColsOf C S'.val → ColsOf A ua.key → ColsOf A ua.val →
    ColsOf B ub.key → ColsOf B ub.val →
    R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
    S'.regs.mapM (fun i => rs[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)) →
    ua.regs.mapM (fun i => rs[i]?) = some (.size UA.n :: (UA.key.regVals ++ UA.val.regVals)) →
    ub.regs.mapM (fun i => rs[i]?) = some (.size UB.n :: (UB.key.regVals ++ UB.val.regVals)) →
    (do (← Tab.ldivSel Tab.ldivOf Tab.bitsMax (← S.conv) (← R.conv) UB UA).conv) = .ok U → ConvPre S → ConvPre R →
    (∀ Sc Rc, S.conv = .ok Sc → R.conv = .ok Rc → LdivBitsPre Sc Rc UB UA) →
    (∀ Sc Rc L, S.conv = .ok Sc → R.conv = .ok Rc → Tab.ldivSel Tab.ldivOf Tab.bitsMax Sc Rc UB UA = .ok L → ConvPre L) →
    Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.key →
      W.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size U.n :: (U.key.regVals ++ U.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (rdivB R' S' ua ub >>= kk) rs out :=
  rdivB_builds (ldivBits_builds hT h63 h64 hbits C B A) h63

/-- **`rdivB` builds `GenK.rdiv`'s table from facts about the inputs**: `LdivBitsPre` of the converses `Sc`, `Rc` follows from
    `Tab.conv_wf` (`Sc.WF`) and `Tab.canon_n_le` (`Sc.n ≤ S.n`, `Rc.n ≤ R.n`); `Tab.bitsMax = 2 ^ 27` is a constant. The
    premises left are the two `USize` bounds on the inputs and `R.WF`, `S.WF`, `UB.WF`. -/
theorem rdivBits_builds' (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64)
    {A B C : Obj} :
    ∀ {R : Tab A C} {S : Tab B C} {UA : Tab A A} {UB : Tab B B} {U : Tab A B} {R' S' ua ub : TabB}
      {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val},
    ColsOf A R'.key → ColsOf C R'.val → ColsOf B S'.key → ColsOf C S'.val → ColsOf A ua.key → ColsOf A ua.val →
    ColsOf B ub.key → ColsOf B ub.val →
    R'.regs.mapM (fun i => rs[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
    S'.regs.mapM (fun i => rs[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)) →
    ua.regs.mapM (fun i => rs[i]?) = some (.size UA.n :: (UA.key.regVals ++ UA.val.regVals)) →
    ub.regs.mapM (fun i => rs[i]?) = some (.size UB.n :: (UB.key.regVals ++ UB.val.regVals)) →
    (do (← Tab.ldivSel Tab.ldivOf Tab.bitsMax (← S.conv) (← R.conv) UB UA).conv) = .ok U → ConvPre S → ConvPre R →
    R.WF → S.WF → UB.WF → S.n.toNat + UB.n.toNat < 2 ^ 63 → R.n.toNat + UA.n.toNat < 2 ^ 63 →
    (∀ Sc Rc L, S.conv = .ok Sc → R.conv = .ok Rc → Tab.ldivSel Tab.ldivOf Tab.bitsMax Sc Rc UB UA = .ok L → ConvPre L) →
    Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.key →
      W.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size U.n :: (U.key.regVals ++ U.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (rdivB R' S' ua ub >>= kk) rs out :=
  fun hR hRv hSk hSv hUAk hUAv hUBk hUBv hRr hSr hUAr hUBr hU hcS hcR wR wS wB bS bR hL hO hk =>
    rdivBits_builds hT h63 h64 (by unfold Tab.bitsMax; decide) hR hRv hSk hSv hUAk hUAv hUBk hUBv hRr hSr hUAr hUBr hU
      hcS hcR (fun Sc Rc hSc hRc => ⟨by have := Tab.canon_n_le hSc ⟨wS.2, wS.1⟩; dsimp only at this; omega,
        by have := Tab.canon_n_le hRc ⟨wR.2, wR.1⟩; dsimp only at this; omega, Tab.conv_wf hSc wS, wB⟩) hL hO hk

end Rel.Lang.Plan
