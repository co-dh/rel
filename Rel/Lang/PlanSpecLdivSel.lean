module

public import Rel.Lang.PlanSpecCompSel

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `ldivSelB` builds `Tab.ldivSel Tab.ldivOf` (PLAN-THM-E12, `LdivSelSpec`)

`ldivSelB d bits` is `funT4` of a body that chooses, as `compSelB` does, between two plan functions of the four
tables: `funT4 ldivBitsB` where `bitsWinB` holds, else `funT4 d`. `funT4_builds` is the step all three share. -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel Rel.Verify

/-- **`funT4 nm b R' S' B' C'` builds what `b` builds** at the four tables renamed to fresh registers
    (`tabsAt_range`), when `b` grows and is typed: `funTab_builds` at four tables, each renamed table holding what its
    original holds. -/
theorem funT4_builds {A C : Obj} {Y : Tab A C} {K V : Cols} {nm : String}
    {b : TabB → TabB → TabB → TabB → Bld TabB} {R' S' B' C' : TabB} {v1 v2 v3 v4 : List Val}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hK : ColsOf A K) (hV : ColsOf C V) (hfo : Ordered fg.1) (hG : ∀ R S B C, Grows (b R S B C))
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
        Builds abiOf fg2 fg2 (kt W) Rn ot) →
      ∃ fg', Builds abiOf fg fg' (b R1 S1 B1 C1 >>= kt) rs' ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape K → Cols.shape W.val = Cols.shape V →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf fg fg' (funT4 nm b R' S' B' C' >>= kk) rs out := by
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
  refine funTab_builds (Us := [U1, U2, U3, U4]) (pv := pv.toArray) hK hV ha hUs hfo ?_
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
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (r1 r2 : Nat), (∃ e, fg2.1 = fg.1 ++ e) → GExt fg.2 fg2.2 →
      Ordered fg2.1 → Extends rs R → R[r1]? = some (.size N) → R[r2]? = some (Reg.put c) →
      ∃ fg', Builds abiOf fg2 fg' (kk (r1, r2)) R out) :
    ∃ fg', Builds abiOf fg fg' (colCatB n₁ n₂ a b >>= kk) rs out := by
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
      (∃ x, fg2.1 = fg.1 ++ x) → GExt fg.2 fg2.2 → Ordered fg2.1 → Extends rs R → Cols.shape zs = Cols.shape xs →
      (Cols.regs zs).mapM (fun i => R[i]?) = some Zs.2.1.regVals →
      [a', b', c', d', e'].mapM (fun i => R[i]?) =
        some [.size k, Reg.put e1, Reg.put e2, .size Zs.1, Reg.put Zs.2.2] →
      ∃ fg', Builds abiOf fg2 fg' (kk (a', b', c', d', zs, e')) R out) :
    ∃ fg', Builds abiOf fg fg' (code2B n₁ n₂ xs ys >>= kk) rs out := by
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

/-- The kernel facts `ldivBitsB_builds` leaves open for `Tab.ldivBits R S UB UC`, as `CompBitsPre` does for `compBits`:
    the `2^63` bounds of the three `code2` joins and of the two `colCat`s over `UC`, `CodePre` of the three joined sides,
    `bitMatrix`'s plan answers, `colCat`'s answer read as one `kscan .first` stream (`colCatB_builds`' `hk`), and where
    `whereCol (ka * kc) o` agrees with the plan's `whereB`, `.rdiv`, `.rmod` (`ldivMat`'s output, as `compMat`'s). -/
def LdivBitsPre {A B C : Obj} (R : Tab A B) (S : Tab A C) (UB : Tab B B) (UC : Tab C C) : Prop :=
  R.n.toNat + S.n.toNat < 2 ^ 63 ∧ R.n.toNat + UB.n.toNat < 2 ^ 63 ∧ S.n.toNat + UC.n.toNat < 2 ^ 63 ∧
  (∀ N Z, catRows R.n S.n = .ok N → ValsB.concat N R.key S.key = .ok Z → CodePre Z) ∧
  (∀ N Z, catRows R.n UB.n = .ok N → ValsB.concat N R.val UB.val = .ok Z → CodePre Z) ∧
  (∀ N Z, catRows S.n UC.n = .ok N → ValsB.concat N S.val UC.val = .ok Z → CodePre Z) ∧
  (∀ n na w r c m, bitMatrix n na w r c = .ok m → ∃ wcol mc ac one f1 f2,
    kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) n w.toUInt64 = .ok wcol ∧
    kscan .mul false .i64 .i64 n none [(n, r), (n, wcol)] [] [] = .ok (mc, f1) ∧
    kscan .add false .i64 .i64 n none [(n, mc), (n, c)] [] [] = .ok (ac, f2) ∧
    kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) n 1 = .ok one ∧ kscatter .last n ac one (na * w) 0 = .ok m) ∧
  (∀ n₁ n₂ a b N c, colCat n₁ n₂ a b = .ok (N, c) →
    ∃ f, kscan .first false .i64 .i64 N none [(n₁, a), (n₂, b)] [] [] = .ok (c, f)) ∧
  (∀ kb kc o zb zc, Tab.ldivMat R S UB UC = .ok (kb, kc, o, zb, zc) → ∀ M sel, whereCol (kb * kc) o = .ok (M, sel) →
    WhereAgree (kb * kc) M o sel ∧ ∃ wcol, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) M kc.toUInt64 = .ok wcol ∧
      (∀ d, colMap .first M sel sel .i64 .i64 [] [(.rdiv, kc.toUInt64)] = .ok d →
        ∃ f, kscan .div false .i64 .i64 M none [(M, sel), (M, wcol)] [] [] = .ok (d, f)) ∧
      (∀ d, colMap .first M sel sel .i64 .i64 [] [(.rmod, kc.toUInt64)] = .ok d →
        ∃ f, kscan .mod false .i64 .i64 M none [(M, sel), (M, wcol)] [] [] = .ok (d, f)))

end Rel.Lang.Plan
