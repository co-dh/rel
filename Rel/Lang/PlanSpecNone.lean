module

public import Rel.Lang.PlanSpecCat
public import Rel.Lang.GenKBits

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `noneB` means `Vals.none`, `zeroB` means `Tab.zero`, `repath` keeps the registers

`noneB z A` writes, for each atom column of a side of `A`, `mapB .add z c c t` of the zero words `c = wordsB z 0`: at
`z` holding `0` that is `colMap .add 0 c c t`, which is `Arr.zeros t 0` (and `Opt.nuls t 0`, `tagCol 0 false`) as the
column the kernels answer for no row (`none_enc`). `repath` has no spec counterpart: it renames the paths of a side's
columns for `Tab.pair`'s key rebracketing, so it keeps `ColsOf` and the registers (`repath_eq`). -/

namespace Rel.Lang.Plan

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

open Rel Rel.Kernel Rel.Verify

theorem Free.ctorB (t : Nat) (o s : Array Nat) : Free (Plan.ctorB t o s) := Free.emit1 _

theorem Free.nth (rs : Array Nat) (i : Nat) (who : String) : Free (Plan.nth rs i who) := by
  unfold Plan.nth; split
  · exact Free.pure _
  · exact Free.throw _

theorem Free.callK (k : Kernel) (as : Array Nat) : Free (Plan.callK k as) := Free.emit _ _

theorem Free.listB (l : List Nat) : Free (Plan.listB l) := by
  unfold Plan.listB
  refine Free.bind (Free.ctorB _ _ _) fun z => ?_
  induction l generalizing z with
  | nil => exact Free.pure _
  | cons x l ih => simp only [List.foldrM_cons]; exact Free.bind (ih z) fun _ => Free.ctorB _ _ _

/-- Discharges `Free` of a straight-line builder: a `bind` split, each step one of the primitives. -/
macro "free" : tactic => `(tactic| repeat (first
    | apply Free.bind
    | apply Free.pure
    | apply Free.lit
    | apply Free.ctorB
    | apply Free.nth
    | apply Free.callK
    | apply Free.call1
    | apply Free.listB
    | apply Free.emit1
    | apply Free.emit
    | intro _))

theorem Free.mapB (op : Kernel.Op) (n a b : Nat) (t s : QAtomicType) (pre post : List (Kernel.Op × UInt64)) :
    Free (Plan.mapB op n a b t s pre post) := by
  unfold Plan.mapB Plan.srcB; free

theorem Free.wordsB (n : Nat) (w : UInt64) : Free (Plan.wordsB n w) := by unfold Plan.wordsB; free

/-- The `kscan` of the one source `(n₁, a)` into `n` rows (`injConvBody`'s band mask), then `k` on a register holding
    its column: `kscan2_builds` with one entry in the source list, continued (`Builds.bind1F`). -/
theorem kscan1_builds {fg : Array Fun × Array Fun} {rs : Array Val} {op : Kernel.Op} {s t : QAtomicType}
    {pre post : List (Kernel.Op × UInt64)} {n n₁ a : Nat} {nv n1 : USize} {ua : Val} {ca rc : Enc}
    {f : Option UInt64} {k : Nat → Bld (Array Nat)} {out : Array Val} (hn : rs[n]? = some (.size nv))
    (h1 : rs[n₁]? = some (.size n1))
    (ha : rs[a]? = some ua) (hga : Reg.get? ua = some ca) (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op)
    (hs : (Reg.get? (Reg.put s) : Option QAtomicType) = some s) (ht : (Reg.get? (Reg.put t) : Option QAtomicType) = some t)
    (hpre : (Reg.get? (Reg.put pre) : Option (List (Kernel.Op × UInt64))) = some pre)
    (hpost : (Reg.get? (Reg.put post) : Option (List (Kernel.Op × UInt64))) = some post)
    (hk : kscan op false s t nv none [(n1, ca)] pre post = .ok (rc, f))
    (hkk : ∀ r R, R[r]? = some (Reg.put rc) → Extends rs R → ∃ fg', Builds abiOf I fg fg' (k r) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let r ← nth (← callK (kernel% Rel.Kernel.kscan) #[← lit (Reg.put op), ← lit (.bit false), ← lit (Reg.put s),
        ← lit (Reg.put t), n, ← ctorB 0 #[] #[], ← listB [← srcB n₁ a], ← lit (Reg.put pre),
        ← lit (Reg.put post)]) 0 "kscan"
      k r) rs out := by
  have h := Builds.bind1F (I := I) (fg := fg) (rs := rs) (out := out) (k := k) (o := Reg.put rc)
    (b := do nth (← callK (kernel% Rel.Kernel.kscan) #[← lit (Reg.put op), ← lit (.bit false), ← lit (Reg.put s),
        ← lit (Reg.put t), n, ← ctorB 0 #[] #[], ← listB [← srcB n₁ a], ← lit (Reg.put pre),
        ← lit (Reg.put post)]) 0 "kscan") (by unfold Plan.srcB; free) ?_ hkk
  · simpa only [bind_assoc] using h
  simp only [bind_assoc]
  refine Builds.litG fun c0 R0 h0 m0 => ?_
  up m0 [hn h1 ha]
  refine Builds.litG fun c1 R1 h1' m1 => ?_
  up m1 [hn h1 ha h0]
  refine Builds.litG fun c2 R2 h2' m2 => ?_
  up m2 [hn h1 ha h0 h1']
  refine Builds.litG fun c3 R3 h3 m3 => ?_
  up m3 [hn h1 ha h0 h1' h2']
  refine Builds.ctorBG (reads_of (l := []) (vs := []) rfl) (reads_of (l := []) (vs := []) rfl) fun g R4 hg m4 => ?_
  up m4 [hn h1 ha h0 h1' h2' h3]
  refine Builds.ctorBG (os := #[.size n1, ua]) (reads_of (l := [n₁, a]) (vs := [.size n1, ua]) (by simp [h1, ha]))
    (reads_of (l := []) (vs := []) rfl) fun x R5 hx m5 => ?_
  up m5 [hn h0 h1' h2' h3 hg]
  refine Builds.listBG (l := [x]) (vs := [.ctor 0 #[.size n1, ua] #[]]) (by simp [hx]) fun l R7 hl m7 => ?_
  up m7 [hn h0 h1' h2' h3 hg]
  refine Builds.litG fun c4 R8 h4 m8 => ?_
  up m8 [hn h0 h1' h2' h3 hg hl]
  refine Builds.litG fun c5 R9 h5 m9 => ?_
  up m9 [hn h0 h1' h2' h3 hg hl h4]
  have hv1 : (Reg.get? (Val.ctor 0 #[.size n1, ua] #[]) : Option (USize × Enc)) = some (n1, ca) := by
    show (do pure (← Reg.get? (Val.size n1), ← Reg.get? ua)) = _; rw [hga]; rfl
  have hlist : (Reg.get? (Val.ctor 1 #[Val.ctor 0 #[.size n1, ua] #[], Val.ctor 0 #[] #[]] #[]) :
      Option (List (USize × Enc))) = some [(n1, ca)] := by
    have h := listGet?_foldr (α := USize × Enc) [Val.ctor 0 #[.size n1, ua] #[]]
    simp only [List.foldr] at h; rw [h]; simp [hv1]
  have hgv : (Reg.get? (Val.ctor 0 #[] #[]) : Option (Option Enc)) = some none := rfl
  refine Builds.callKG (vs := #[Reg.put op, .bit false, Reg.put s, Reg.put t, .size nv, .ctor 0 #[] #[],
      [Val.ctor 0 #[.size n1, ua] #[]].foldr (fun v c => Val.ctor 1 #[v, c] #[]) (.ctor 0 #[] #[]), Reg.put pre,
      Reg.put post])
    (o := #[Reg.put rc, Reg.put f]) (by abiK) (by rop) ?_ ?_ rfl fun a' R hR m => ?_
  · refine reads_of (l := [c0, c1, c2, c3, n, g, l, c4, c5]) (vs := _) ?_
    simp [h0, h1', h2', h3, hn, hg, hl, h4, h5]
  · simp [arg, hop, hs, ht, hpre, hpost, hlist, hgv, hk, Out.out]
    rfl
  · obtain ⟨p, hp0, hpR⟩ := holds_at hR (i := 0) (v := Reg.put rc) rfl
    rw [nth_of (by simpa using hp0), pure_bind]
    exact Builds.pure fun who => by simp [reg, hpR]; rfl

/-- `Builds.bind1F` with the continuation's registers as `rs ++ xs`. -/
theorem Builds.bind1E {fg fg1 : Array Fun × Array Fun} {b : Bld Nat} {k : Nat → Bld (Array Nat)}
    {rs out : Array Val} {o : Val} (hF : Free b) (hb : Builds abiOf I fg fg1 (do let r ← b; Pure.pure #[r]) rs #[o])
    (hk : ∀ r xs, (rs ++ xs)[r]? = some o → ∃ fg', Builds abiOf I fg1 fg' (k r) (rs ++ xs) out) :
    ∃ fg', Builds abiOf I fg fg' (b >>= k) rs out :=
  Builds.bind1F hF hb fun r _ hr hE => by obtain ⟨xs, rfl⟩ := hE.exists_app; exact hk r xs hr

/-- A one-register builder `b`, then `k` on its register in registers `rs ++ xs`. -/
theorem Builds.bind1 {abi : String → Option Kernel} {fg fg1 fg' : Array Fun × Array Fun} {b : Bld Nat}
    {k : Nat → Bld (Array Nat)} {rs out : Array Val} {o : Val}
    (hb : Builds abi I fg fg1 (do let r ← b; Pure.pure #[r]) rs #[o])
    (hk : ∀ r xs, (rs ++ xs)[r]? = some o → Builds abi I fg1 fg' (k r) (rs ++ xs) out) :
    Builds abi I fg fg' (b >>= k) rs out := by
  have e : b >>= k = (do let r ← b; Pure.pure #[r]) >>= fun a => k (a[0]?.getD 0) := by simp
  rw [e]
  refine Builds.bind hb fun a xs h => ?_
  obtain ⟨r, hr, hR⟩ := holds_at (holds_of_reg (h "")) (i := 0) (v := o) rfl
  rw [show a[0]?.getD 0 = r by simp at hr; simp [hr]]
  exact hk r xs hR

/-- `wordsB n w` builds the register `constB_builds` describes: `nv` rows of the word `w`. -/
theorem wordsB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {nv : USize} {w : UInt64} {c : Enc}
    (hn : rs[n]? = some (.size nv)) (hk : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv w = .ok c) :
    Builds abiOf I fg fg (do let r ← wordsB n w; Pure.pure #[r]) rs #[Reg.put c] := by
  unfold wordsB
  simp only [bind_assoc]
  refine Builds.litG fun r R hr ext => ?_
  exact constB_builds (ext hn) hr hk

/-! ### The column of no row

Every kernel answer of no row is `wordsFoR #[]`: `colMap_enc` says it is `wordsFoR` of its own words, and there are
none. So the column `noneB` writes and the ones `Vals.none` names (`Arr.zeros`, `Opt.nuls`, `tagCol` at `0`) are one
`Enc`, with no kernel evaluated. -/

/-- A `colMap` answer of no row is `wordsFoR #[]`. -/
theorem colMap_zero {op : Kernel.Op} {t s : QAtomicType} {a b o : Enc} {pre post : List (Kernel.Op × UInt64)}
    (h : colMap op 0 a b t s pre post = .ok o) (hs : kscanStream op [(0, a), (0, b)] pre post = false)
    (hn : op ≠ .null) (hF : op.nulFold = none ∨ ∀ p ∈ [((0 : USize), a), (0, b)], hasNul p.2 = false) :
    o = wordsFoR #[] := by
  obtain ⟨ho, -, -, hz, -⟩ := colMap_enc h hs hn hF
  rw [ho, Array.eq_empty_of_size_eq_zero (xs := Enc.raw .i64 0 o) (by simpa using hz)]

/-- A column `Enc.WF` at `t` has a width at `t`. -/
theorem Enc.WF.width {t : QAtomicType} {n : USize} {e : Enc} (h : Enc.WF t n e) : t.width.isSome := by
  unfold Enc.WF at h
  split at h
  · exact h.1
  · simp [QAtomicType.width]
  · exact h.elim

/-- A `colArr` of no row is `wordsFoR #[]`, at a type with a width. -/
theorem colArr_zero {op : Kernel.Op} {a b : Enc} {t s : QAtomicType} {pre post : List (Kernel.Op × UInt64)} {hs hF} {y : Arr t 0}
    (h : colArr op 0 a b t s pre post hs hF = .ok y) (hn : op ≠ .null) : y.enc = wordsFoR #[] ∧ t.width.isSome := by
  unfold colArr at h
  split at h
  · rename_i o ho
    cases h
    exact ⟨colMap_zero ho hs hn hF, Enc.WF.width (colMap_closed hs ho hF).2.1⟩
  · cases h

theorem Arr.zeros_zero {t : QAtomicType} {y : Arr t 0} (h : Arr.zeros t 0 = .ok y) :
    y.enc = wordsFoR #[] ∧ t.width.isSome :=
  by unfold Arr.zeros at h; exact colArr_zero h (by decide)

theorem tagCol_zero {y : Arr .u1 0} (h : tagCol 0 false = .ok y) : y.enc = wordsFoR #[] :=
  by unfold tagCol at h; exact (colArr_zero h (by decide)).1

theorem Opt.nuls_zero {t : QAtomicType} {y : Opt t 0} (h : Opt.nuls t 0 = .ok y) :
    y.enc = wordsFoR #[] ∧ t.width.isSome := by
  unfold Opt.nuls at h
  split at h
  · rename_i ht
    cases h
    exact ⟨by simp [Opt.enc, nulMap, packOf], ht⟩
  · cases h

/-- The `kscatter` `wordsB z 0` runs at no row answers. -/
theorem zeros_scatter : ∃ c, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) 0 0 = .ok c :=
  have hv := (wordsFoR_closed #[] (n := 0) (by simp)).1
  kscatter_ok (op := .last) (fill := 0) (n := 0) hv hv (hasNul_wordsFoR _) (hasNul_wordsFoR _)
    (fun k hk => by simp at hk) (fun k hk => by simp at hk)

/-- … and `colMap .add` of its answer, at a type with a width, answers `wordsFoR #[]`: `noneB`'s column. -/
theorem zeros_map {t : QAtomicType} {c : Enc} (ht : t.width.isSome)
    (hc : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) 0 0 = .ok c) :
    ∃ f, kscan .add false .i64 t 0 none [(0, c), (0, c)] [] [] = .ok (wordsFoR #[], f) := by
  obtain ⟨-, cs, -⟩ := kscatter_closed hc
  have cN := kscatter_plain hc (hasNul_wordsFoR _)
  obtain ⟨o, ho⟩ := colMap_ok (op := .add) ht cs cs cN cN (fun i hi => by simp at hi)
  have ho0 := colMap_zero ho (kscanStream_ne (by decide) _ _ _) (by decide) (Or.inr (by simp [cN]))
  subst ho0
  unfold colMap at ho
  obtain ⟨r, hr, hr1⟩ := except_bind_ok ho
  refine ⟨r.2, ?_⟩
  rw [hr]
  cases r
  cases hr1
  rfl

theorem reg_ty (t : QAtomicType) : (Reg.get? (Reg.put t) : Option QAtomicType) = some t := by cases t <;> rfl

theorem reg_add : (Reg.get? (Reg.put Kernel.Op.add) : Option Kernel.Op) = some .add := by with_unfolding_all rfl

theorem reg_nil : (Reg.get? (Reg.put ([] : List (Kernel.Op × UInt64))) : Option (List (Kernel.Op × UInt64))) = some [] := by
  with_unfolding_all rfl

/-- `mapB .add z c c t` at `z` holding `0` and `c` the zero words, then `k` on its register: `wordsFoR #[]`; `k` gives `∃ fg'`. -/
theorem zeroMapB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {z c : Nat} {t : QAtomicType} {cc : Enc}
    {k : Nat → Bld (Array Nat)} {out : Array Val} (hz : rs[z]? = some (.size 0)) (ht : t.width.isSome)
    (hc : rs[c]? = some (Reg.put cc)) (hcc : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) 0 0 = .ok cc)
    (hk : ∀ r xs, (rs ++ xs)[r]? = some (Reg.put (wordsFoR #[])) → ∃ fg', Builds abiOf I fg fg' (k r) (rs ++ xs) out) :
    ∃ fg', Builds abiOf I fg fg' (mapB .add z c c t >>= k) rs out := by
  obtain ⟨f, hk2⟩ := zeros_map ht hcc
  exact Builds.bind1E (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hz hc (enc_get_put _) hc (enc_get_put _) reg_add
    (reg_ty _) (reg_ty _) reg_nil reg_nil hk2) hk

/-- `noneAtomB z t p` builds one atom column whose register holds `wordsFoR #[]`; `kk` gives `∃ fg'`. -/
theorem noneAtomB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {z : Nat} {t : QAtomicType} {p : String}
    {kk : Cols → Bld (Array Nat)} {out : Array Val} (hz : rs[z]? = some (.size 0)) (ht : t.width.isSome)
    (hkk : ∀ (U : Cols) (ys : Array Val), (∃ e, U = [.atom p t e]) →
      (Cols.regs U).mapM (fun i => (rs ++ ys)[i]?) = some [Reg.put (wordsFoR #[])] →
      ∃ fg', Builds abiOf I fg fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (noneAtomB z t p >>= kk) rs out := by
  unfold noneAtomB
  simp only [bind_assoc]
  obtain ⟨cc, hcc⟩ := zeros_scatter
  refine Builds.bind1E (Free.wordsB _ _) (wordsB_builds hz hcc) fun c xs hc =>
    zeroMapB_builds (get_app hz) ht hc hcc fun r xs1 hr => ?_
  simp only [pure_bind]
  rw [Array.append_assoc] at hr ⊢
  exact hkk _ _ ⟨r, rfl⟩ (by simp [Cols.regs, Col.regs, hr])

/-- Lifting a side to a dense sum's summand (`Opt.ofArr` per atom) leaves its storage, so its registers. -/
theorem Vals.regVals_lift : ∀ {A : Obj} {n : USize} (x : Vals A n), (Vals.lift x).regVals = x.regVals
  | .atom _, _, _ => rfl
  | .prod _ _, _, x => by
    simp only [Vals.lift, ValsB.regVals, Vals.regVals_lift x.1, Vals.regVals_lift x.2]
  | .arr _, _, ⟨_, _, _, _⟩
  | .set _, _, ⟨_, _, _, _⟩ => rfl
  | .nonEmpty _, _, ⟨_, _, _, _⟩ => rfl
  | .sum _ _, _, _ => rfl
  | .one, _, _ => rfl
  | .fix _, _, _ => rfl

/-- `defaultColsB A x p` builds the columns of a side of `A` (`ColsOf`) whose registers hold `x`'s, each a `lit` of
    its already encoded value; `kk` gives `∃ fg'`. -/
theorem defaultColsB_builds {fg : Array Fun × Array Fun} (A : Obj) :
    ∀ {o : Bool} {n : USize} (x : ValsB o A n) {c0 : Cols} (p : String) {rs : Array Val}
    {kk : Cols → Bld (Array Nat)} {out : Array Val}, ColsOf A c0 →
    (∀ (U : Cols) (ys : Array Val), ColsOf A U → (Cols.regs U).mapM (fun i => (rs ++ ys)[i]?) = some x.regVals →
      ∃ fg', Builds abiOf I fg fg' (kk U) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (defaultColsB A x p >>= kk) rs out := by
  match A with
  | .fix _ =>
    intro o n x c0 p rs kk out hA
    exact hA.elim
  | .atom t =>
    intro o n x c0 p rs kk out _ hkk
    simp only [defaultColsB, bind_assoc, pure_bind]
    refine litE fun r R hr hE => ?_
    obtain ⟨ys, rfl⟩ := hE.exists_app
    exact hkk _ ys ⟨p, r, rfl⟩ (by simp [Cols.regs, Col.regs, hr, ValsB.regVals])
  | .prod a b =>
    intro o n x c0 p rs kk out hA hkk
    obtain ⟨_, _, -, hca, hcb⟩ := hA
    simp only [defaultColsB, bind_assoc, pure_bind]
    refine defaultColsB_builds a x.1 _ hca fun U ys hU hr => defaultColsB_builds b x.2 _ hcb fun U2 ys2 hU2 hr2 => ?_
    rw [Array.append_assoc] at hr2 ⊢
    refine hkk (U ++ U2) (ys ++ ys2) ⟨U, U2, rfl, hU, hU2⟩ ?_
    rw [Cols.regs_append, List.mapM_append, ← Array.append_assoc, mapM_get_app hr, Array.append_assoc, hr2]
    rfl
  | .arr b | .set b | .nonEmpty b =>
    intro o n x c0 p rs kk out hA hkk
    obtain ⟨k, lo, hi, f⟩ := x
    obtain ⟨_, _, _, _, _, -, hcf⟩ := hA
    simp only [defaultColsB, bind_assoc, pure_bind]
    refine litE fun r0 R0 h0 e0 => litE fun r1 R1 h1 e1 => litE fun r2 R2 h2 e2 => ?_
    obtain ⟨ys0, rfl⟩ := e0.exists_app
    obtain ⟨ys1, rfl⟩ := e1.exists_app
    obtain ⟨ys2, rfl⟩ := e2.exists_app
    refine defaultColsB_builds b f _ hcf fun U ys hU hr => ?_
    simp only [Array.append_assoc] at h1 h2 hr ⊢
    refine hkk _ _ ⟨p, r0, r1, r2, U, rfl, hU⟩ ?_
    have g0 : (rs ++ (ys0 ++ (ys1 ++ (ys2 ++ ys))))[r0]? = some (.size k) := by
      simpa only [Array.append_assoc] using get_app (xs := ys1 ++ (ys2 ++ ys)) h0
    have g1 : (rs ++ (ys0 ++ (ys1 ++ (ys2 ++ ys))))[r1]? = some (Reg.put (ColB.enc lo)) := by
      simpa only [Array.append_assoc] using get_app (xs := ys2 ++ ys) h1
    have g2 : (rs ++ (ys0 ++ (ys1 ++ (ys2 ++ ys))))[r2]? = some (Reg.put (ColB.enc hi)) := by
      simpa only [Array.append_assoc] using get_app (xs := ys) h2
    simp [Cols.regs, Col.regs, ValsB.regVals, g0, g1, g2, hr]
  | .one =>
    intro o n x c0 p rs kk out _ hkk
    simpa [defaultColsB] using hkk [] #[] rfl (by simp [Cols.regs, ValsB.regVals])
  | .sum a b =>
    intro o n x c0 p rs kk out hA hkk
    cases hv : ValsB.view x with
    | opt h e =>
      simp only [defaultColsB, hv, bind_assoc, pure_bind]
      refine litE fun r R hr hE => ?_
      obtain ⟨ys, rfl⟩ := hE.exists_app
      exact hkk _ ys (by simp only [ColsOf, h]; exact ⟨p, r, rfl⟩) (by simp [Cols.regs, Col.regs, hr, ValsB.regVals, hv])
    | gen h tag l r =>
      simp only [ColsOf, h] at hA
      obtain ⟨_, _, _, _, -, hca, hcb⟩ := hA
      simp only [defaultColsB, hv, bind_assoc, pure_bind]
      refine litE fun rt R hr hE => ?_
      obtain ⟨ys0, rfl⟩ := hE.exists_app
      refine defaultColsB_builds a l _ hca fun U ys hU hU' => defaultColsB_builds b r _ hcb fun U2 ys2 hU2 hU2' => ?_
      simp only [Array.append_assoc] at hU' hU2' ⊢
      refine hkk _ _ (by simp only [ColsOf, h]; exact ⟨p, rt, U, U2, rfl, hU, hU2⟩) ?_
      have g0 : (rs ++ (ys0 ++ (ys ++ ys2)))[rt]? = some (Reg.put tag.enc) := by
        simpa only [Array.append_assoc] using get_app (xs := ys ++ ys2) hr
      have e2 : (Cols.regs U).mapM (fun i => (rs ++ (ys0 ++ (ys ++ ys2)))[i]?) = some l.regVals := by
        simpa only [Array.append_assoc] using mapM_get_app (xs := ys2) hU'
      simp [Cols.regs, Col.regs, ValsB.regVals, hv, g0, e2, hU2']

/-- `noneB z A p` builds the columns of a side of `A` (`ColsOf`) whose registers hold `Vals.none A`'s, `z` holding
    the count `0`; `kk` gives `∃ fg'`. `A` has a plan layout (`ColsOf A c0`): a `fix F` side has none yet (FIXF-7). -/
theorem noneB_builds {fg : Array Fun × Array Fun} {z : Nat} (A : Obj) :
    ∀ {c0 : Cols} {p : String} {rs : Array Val} {x : Vals A 0} {kk : Cols → Bld (Array Nat)} {out : Array Val},
    ColsOf A c0 → rs[z]? = some (.size 0) → Vals.none A = .ok x →
    (∀ (U : Cols) (ys : Array Val), ColsOf A U → (Cols.regs U).mapM (fun i => (rs ++ ys)[i]?) = some x.regVals →
      ∃ fg', Builds abiOf I fg fg' (kk U) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (noneB z A p >>= kk) rs out := by
  match A with
  | .fix _ =>
    intro c0 p rs x kk out hA
    exact hA.elim
  | .atom t =>
    intro c0 p rs x kk out _ hz hx hkk
    obtain ⟨he, ht⟩ := Arr.zeros_zero (by unfold Vals.none at hx; exact hx)
    unfold noneB
    exact noneAtomB_builds hz ht fun U ys ⟨e, hU⟩ hr => hkk U ys ⟨p, e, hU⟩
      (by rw [hr]; simp [ValsB.regVals, ColB.enc, he])
  | .prod a b =>
    intro c0 p rs x kk out hA hz hx hkk
    obtain ⟨_, _, -, hca, hcb⟩ := hA
    unfold Vals.none at hx
    obtain ⟨xa, ha, hx⟩ := except_bind_ok hx
    obtain ⟨xb, hb, hx⟩ := except_bind_ok hx
    cases hx
    unfold noneB
    simp only [bind_assoc, pure_bind]
    refine noneB_builds a hca hz ha fun U ys hU hr => noneB_builds b hcb (get_app hz) hb fun U2 ys2 hU2 hr2 => ?_
    rw [Array.append_assoc] at hr2 ⊢
    refine hkk (U ++ U2) (ys ++ ys2) ⟨U, U2, rfl, hU, hU2⟩ ?_
    rw [Cols.regs_append, List.mapM_append, ← Array.append_assoc, mapM_get_app hr, Array.append_assoc, hr2]
    rfl
  | .nonEmpty b =>
    intro c0 p rs x kk out hA hz hx hkk
    obtain ⟨_, _, _, _, _, -, hcf⟩ := hA
    unfold Vals.none at hx
    obtain ⟨f, hf, hx⟩ := except_bind_ok hx
    obtain ⟨z0, hz0, rfl⟩ : ∃ z0, Arr.zeros .i64 0 = .ok z0 ∧ x = ⟨1, z0, z0, f⟩ := by
      split at hx
      · simp only [pure_bind] at hx
        obtain ⟨z0, hz0, hx⟩ := except_bind_ok hx
        cases hx
        exact ⟨z0, hz0, rfl⟩
      · cases hx
    obtain ⟨cc, hcc⟩ := zeros_scatter
    unfold noneB
    simp only [hf, bind_assoc, pure_bind]
    refine Builds.bind1E (Free.wordsB _ _) (wordsB_builds hz hcc) fun c xs hc => litE fun r0 R0 h0 e0 => ?_
    obtain ⟨xs0, rfl⟩ := e0.exists_app
    simp only [Array.append_assoc] at h0 ⊢
    refine zeroMapB_builds (get_app hz) rfl (by simpa only [Array.append_assoc] using get_app (xs := xs0) hc) hcc
      fun r1 xs1 h1 => ?_
    simp only [Array.append_assoc] at h1 ⊢
    refine zeroMapB_builds (get_app hz) rfl
      (by simpa only [Array.append_assoc] using get_app (xs := xs0 ++ xs1) hc) hcc fun r2 xs2 h2 => ?_
    simp only [Array.append_assoc] at h2 ⊢
    refine defaultColsB_builds b f _ hcf fun U ys hU hr => ?_
    simp only [Array.append_assoc] at hr ⊢
    refine hkk _ _ ⟨p, r0, r1, r2, U, rfl, hU⟩ ?_
    have e0 : (rs ++ (xs ++ (xs0 ++ (xs1 ++ (xs2 ++ ys)))))[r0]? = some (.size 1) := by
      simpa only [Array.append_assoc] using get_app (xs := xs1 ++ (xs2 ++ ys)) h0
    have e1 : (rs ++ (xs ++ (xs0 ++ (xs1 ++ (xs2 ++ ys)))))[r1]? = some (Reg.put (wordsFoR #[])) := by
      simpa only [Array.append_assoc] using get_app (xs := xs2 ++ ys) h1
    have e2 : (rs ++ (xs ++ (xs0 ++ (xs1 ++ (xs2 ++ ys)))))[r2]? = some (Reg.put (wordsFoR #[])) := by
      simpa only [Array.append_assoc] using get_app (xs := ys) h2
    simp [Cols.regs, Col.regs, ValsB.regVals, ColB.enc, (Arr.zeros_zero hz0).1, e0, e1, e2, hr]
  | .arr b | .set b =>
    intro c0 p rs x kk out hA hz hx hkk
    obtain ⟨_, _, _, _, _, -, hcf⟩ := hA
    unfold Vals.none at hx
    obtain ⟨lo, hlo, hx⟩ := except_bind_ok hx
    obtain ⟨hi, hhi, hx⟩ := except_bind_ok hx
    obtain ⟨f, hf, hx⟩ := except_bind_ok hx
    cases hx
    obtain ⟨cc, hcc⟩ := zeros_scatter
    unfold noneB
    simp only [bind_assoc, pure_bind]
    refine Builds.bind1E (Free.wordsB _ _) (wordsB_builds hz hcc) fun c xs hc =>
      zeroMapB_builds (get_app hz) rfl hc hcc fun r1 xs1 h1 => ?_
    simp only [Array.append_assoc] at h1 ⊢
    refine zeroMapB_builds (get_app hz) rfl (by simpa only [Array.append_assoc] using get_app (xs := xs1) hc) hcc
      fun r2 xs2 h2 => ?_
    simp only [Array.append_assoc] at h2 ⊢
    refine noneB_builds b hcf (get_app hz) hf fun U ys hU hr => ?_
    simp only [Array.append_assoc] at hr ⊢
    refine hkk _ _ ⟨p, z, r1, r2, U, rfl, hU⟩ ?_
    have e1 : (rs ++ (xs ++ (xs1 ++ (xs2 ++ ys))))[z]? = some (.size 0) := get_app hz
    have e2 : (rs ++ (xs ++ (xs1 ++ (xs2 ++ ys))))[r1]? = some (Reg.put (wordsFoR #[])) := by
      simpa only [Array.append_assoc] using get_app (xs := xs2 ++ ys) h1
    have e3 : (rs ++ (xs ++ (xs1 ++ (xs2 ++ ys))))[r2]? = some (Reg.put (wordsFoR #[])) := by
      simpa only [Array.append_assoc] using get_app (xs := ys) h2
    simp [Cols.regs, Col.regs, ValsB.regVals, ColB.enc, (Arr.zeros_zero hlo).1, (Arr.zeros_zero hhi).1, e1, e2, e3, hr]
  | .one =>
    intro c0 p rs x kk out _ hz hx hkk
    unfold noneB
    simp only [pure_bind]
    obtain ⟨fg', h⟩ := hkk [] #[] rfl rfl
    rw [Array.append_empty] at h
    exact ⟨fg', h⟩
  | .sum a b =>
    intro c0 p rs x kk out hA hz hx hkk
    unfold Vals.none at hx
    unfold noneB
    split at hx
    · rename_i t hband
      obtain ⟨y, hy, hx⟩ := except_bind_ok hx
      cases hx
      obtain ⟨he, ht⟩ := Opt.nuls_zero hy
      simp only [hband]
      exact noneAtomB_builds hz ht fun U ys ⟨e, hU⟩ hr =>
        hkk U ys (by simp only [ColsOf, hband]; exact ⟨p, e, hU⟩)
          (by rw [hr]; simp [ValsB.regVals, ValsB.view_ofOpt, he])
    · rename_i hband
      simp only [ColsOf, hband] at hA
      obtain ⟨_, _, _, _, -, hca, hcb⟩ := hA
      obtain ⟨tag, htag, hx⟩ := except_bind_ok hx
      obtain ⟨xa, ha, hx⟩ := except_bind_ok hx
      obtain ⟨xb, hb, hx⟩ := except_bind_ok hx
      cases hx
      obtain ⟨cc, hcc⟩ := zeros_scatter
      simp only [hband, bind_assoc, pure_bind]
      refine Builds.bind1E (Free.wordsB _ _) (wordsB_builds hz hcc) fun c xs hc =>
        zeroMapB_builds (get_app hz) rfl hc hcc fun r1 xs1 h1 => ?_
      simp only [Array.append_assoc] at h1 ⊢
      refine noneB_builds a hca (get_app hz) ha fun U ys hU hr => ?_
      simp only [Array.append_assoc] at hr ⊢
      refine noneB_builds b hcb (get_app hz) hb fun U2 ys2 hU2 hr2 => ?_
      simp only [Array.append_assoc] at hr2 ⊢
      refine hkk _ _ (by simp only [ColsOf, hband]; exact ⟨p, r1, U, U2, rfl, hU, hU2⟩) ?_
      have e1 : (rs ++ (xs ++ (xs1 ++ (ys ++ ys2))))[r1]? = some (Reg.put (wordsFoR #[])) := by
        simpa only [Array.append_assoc] using get_app (xs := ys ++ ys2) h1
      have e2 : (Cols.regs U).mapM (fun i => (rs ++ (xs ++ (xs1 ++ (ys ++ ys2))))[i]?) = some xa.regVals := by
        simpa only [Array.append_assoc] using mapM_get_app (xs := ys2) hr
      simp [Cols.regs, Col.regs, ValsB.regVals, ValsB.view_ofGen, Vals.regVals_lift, tagCol_zero htag, e1, e2, hr2]

/-- `zeroB A B` builds a table whose registers hold `Tab.zero`'s: the count `0`, then `noneB` of each side; `kk` gives `∃ fg'`. -/
theorem zeroB_builds {fg : Array Fun × Array Fun} {A B : Obj} {R : Tab A B} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} {cA cB : Cols} (hR : Tab.zero = .ok R) (hcA : ColsOf A cA)
    (hcB : ColsOf B cB)
    (hkk : ∀ (U : TabB) (ys : Array Val), ColsOf A U.key → ColsOf B U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size R.n :: (R.key.regVals ++ R.val.regVals)) →
      ∃ fg', Builds abiOf I fg fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (zeroB A B >>= kk) rs out := by
  unfold Tab.zero at hR
  obtain ⟨xa, ha, hR⟩ := except_bind_ok hR
  obtain ⟨xb, hb, hR⟩ := except_bind_ok hR
  cases hR
  unfold zeroB
  simp only [bind_assoc, pure_bind]
  refine litE fun z R0 hz hE => ?_
  obtain ⟨ys0, rfl⟩ := hE.exists_app
  refine noneB_builds A hcA hz ha fun U ys hU hr => noneB_builds B hcB (get_app hz) hb fun U2 ys2 hU2 hr2 => ?_
  simp only [Array.append_assoc] at hr hr2 ⊢
  refine hkk ⟨z, U, U2⟩ _ hU hU2 ?_
  have e2 : (Cols.regs U).mapM (fun i => (rs ++ (ys0 ++ (ys ++ ys2)))[i]?) = some xa.regVals := by
    simpa only [Array.append_assoc] using mapM_get_app (xs := ys2) hr
  have e0 : (rs ++ (ys0 ++ (ys ++ ys2)))[z]? = some (.size 0) := by
    have h := get_app (xs := ys ++ ys2) hz; rwa [Array.append_assoc] at h
  simp only [TabB.regs, Cols.regs_append, List.mapM_append, List.mapM_cons, e0, e2, hr2]
  rfl

/-- The columns of a side of `A` are `objWidth A` many. -/
theorem ColsOf.length_eq : ∀ {A : Obj} {cs : Cols}, ColsOf A cs → cs.length = objWidth A
  | .atom _, _, ⟨_, _, h⟩ => by subst h; simp [objWidth]
  | .prod _ _, _, ⟨_, _, h, h1, h2⟩ => by subst h; simp [objWidth, ColsOf.length_eq h1, ColsOf.length_eq h2]
  | .arr _, _, ⟨_, _, _, _, _, h, _⟩ | .set _, _, ⟨_, _, _, _, _, h, _⟩ | .nonEmpty _, _, ⟨_, _, _, _, _, h, _⟩ => by
    subst h; simp [objWidth]
  | .one, _, h => by subst h; simp [objWidth]
  | .fix _, _, h => by simp only [ColsOf] at h
  | .sum a b, _, h => by
    unfold ColsOf at h
    split at h
    · obtain ⟨_, _, h⟩ := h; subst h; simp [objWidth]
    · obtain ⟨_, _, _, _, h, -⟩ := h; subst h; simp [objWidth]

/-- `repath A pre` has no spec counterpart: it renames the paths of a side's columns (`Tab.pair`'s key rebracketing in
    `pairB`), so it keeps `ColsOf A` and the registers, never failing on a side of `A`. -/
theorem repath_eq : ∀ (A : Obj) {pre : String} {cs : Cols}, ColsOf A cs →
    ∃ cs', repath A pre cs = pure cs' ∧ ColsOf A cs' ∧ Cols.regs cs' = Cols.regs cs
  | .atom t, pre, _, ⟨p, e, h⟩ => by
    subst h; exact ⟨[.atom pre t e], by simp [repath], ⟨pre, e, rfl⟩, by simp [Cols.regs, Col.regs]⟩
  | .prod a b, pre, _, ⟨c1, c2, h, h1, h2⟩ => by
    subst h
    obtain ⟨d1, e1, g1, r1⟩ := repath_eq a (pre := pre ++ ".1") h1
    obtain ⟨d2, e2, g2, r2⟩ := repath_eq b (pre := pre ++ ".2") h2
    refine ⟨d1 ++ d2, ?_, ⟨d1, d2, rfl, g1, g2⟩, by simp [Cols.regs_append, r1, r2]⟩
    have ht : (c1 ++ c2).take (objWidth a) = c1 := by simp [← ColsOf.length_eq h1]
    have hd : (c1 ++ c2).drop (objWidth a) = c2 := by simp [← ColsOf.length_eq h1]
    simp [repath, ht, hd, e1, e2]
  | .arr b, pre, _, ⟨p, m, lo, hi, f, h, hf⟩ | .set b, pre, _, ⟨p, m, lo, hi, f, h, hf⟩
  | .nonEmpty b, pre, _, ⟨p, m, lo, hi, f, h, hf⟩ => by
    subst h
    obtain ⟨f', e, g, r⟩ := repath_eq b (pre := pre ++ ".e") hf
    exact ⟨[.arr pre m lo hi f'], by simp [repath, e], ⟨pre, m, lo, hi, f', rfl, g⟩, by simp [Cols.regs, Col.regs, r]⟩
  | .one, pre, _, h => by subst h; exact ⟨[], by simp [repath], rfl, rfl⟩
  | .fix _, pre, _, h => by simp only [ColsOf] at h
  | .sum a b, pre, cs, h => by
    unfold ColsOf at h
    split at h
    · rename_i t hband
      obtain ⟨p, e, h⟩ := h; subst h
      refine ⟨[.atom pre t e], by simp [repath, hband], by simp only [ColsOf, hband]; exact ⟨pre, e, rfl⟩,
        by simp [Cols.regs, Col.regs]⟩
    · rename_i hband
      obtain ⟨p, tag, x, y, h, hx, hy⟩ := h; subst h
      obtain ⟨x', ex, gx, rx⟩ := repath_eq a (pre := pre ++ ".l") hx
      obtain ⟨y', ey, gy, ry⟩ := repath_eq b (pre := pre ++ ".r") hy
      refine ⟨[.sum pre tag x' y'], by simp [repath, hband, ex, ey],
        by simp only [ColsOf, hband]; exact ⟨pre, tag, x', y', rfl, gx, gy⟩, by simp [Cols.regs, Col.regs, rx, ry]⟩

/-- `repath` emits no op: a continuation that holds for every renamed `cs'` (same registers, so the same values)
    holds for `repath A pre cs >>= kk`. -/
theorem repath_builds {fg : Array Fun × Array Fun} {A : Obj} {pre : String} {cs : Cols} {rs out : Array Val}
    {kk : Cols → Bld (Array Nat)} (h : ColsOf A cs)
    (hkk : ∀ cs', ColsOf A cs' → Cols.regs cs' = Cols.regs cs → ∃ fg', Builds abiOf I fg fg' (kk cs') rs out) :
    ∃ fg', Builds abiOf I fg fg' (repath A pre cs >>= kk) rs out := by
  obtain ⟨cs', e, g, r⟩ := repath_eq A (pre := pre) h
  rw [e, pure_bind]; exact hkk cs' g r

/-! ### `Grows`, `Typed` -/

theorem Grows.noneAtomB (z : Nat) (t : QAtomicType) (p : String) : Grows I (Plan.noneAtomB z t p) := by
  unfold Plan.noneAtomB
  exact (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.pure _

theorem Grows.defaultColsB : {o : Bool} → (A : Obj) → {n : USize} → (x : ValsB o A n) →
    ∀ p, Grows I (Plan.defaultColsB A x p)
  | _, .atom _, _, _, _ => (Grows.lit _).bind fun _ => Grows.pure _
  | _, .prod a b, _, x, _ =>
    (Grows.defaultColsB a x.1 _).bind fun _ => (Grows.defaultColsB b x.2 _).bind fun _ => Grows.pure _
  | _, .arr b, _, ⟨_, _, _, f⟩, _ | _, .set b, _, ⟨_, _, _, f⟩, _ | _, .nonEmpty b, _, ⟨_, _, _, f⟩, _ =>
    (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ =>
      (Grows.defaultColsB b f _).bind fun _ => Grows.pure _
  | _, .sum a b, _, x, _ => by
    unfold Plan.defaultColsB
    split
    · exact (Grows.lit _).bind fun _ => Grows.pure _
    · exact (Grows.lit _).bind fun _ => (Grows.defaultColsB a _ _).bind fun _ =>
        (Grows.defaultColsB b _ _).bind fun _ => Grows.pure _
  | _, .one, _, _, _ => Grows.pure _
  | _, .fix _, _, _, _ => Grows.throw _

theorem Grows.noneB (z : Nat) (A : Obj) : ∀ p, Grows I (Plan.noneB z A p) := by
  match A with
  | .atom t => intro p; unfold Plan.noneB; exact Grows.noneAtomB _ _ _
  | .prod a b =>
    intro p; unfold Plan.noneB
    exact (Grows.noneB z a _).bind fun _ => (Grows.noneB z b _).bind fun _ => Grows.pure _
  | .arr b | .set b =>
    intro p; unfold Plan.noneB
    exact (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.noneB z b _).bind fun _ => Grows.pure _
  | .nonEmpty b =>
    intro p; unfold Plan.noneB
    split
    · exact Grows.throw _
    · exact (Grows.wordsB _ _).bind fun _ => (Grows.lit _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.defaultColsB b _ _).bind fun _ => Grows.pure _
  | .one => intro p; unfold Plan.noneB; exact Grows.pure _
  | .fix _ => intro p; unfold Plan.noneB; exact Grows.pure _
  | .sum a b =>
    intro p; unfold Plan.noneB
    split
    · exact Grows.noneAtomB _ _ _
    · exact (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.noneB z a _).bind fun _ => (Grows.noneB z b _).bind fun _ => Grows.pure _

theorem Grows.zeroB (A B : Obj) : Grows I (Plan.zeroB A B) := by
  unfold Plan.zeroB
  exact (Grows.lit _).bind fun _ => (Grows.noneB _ _ _).bind fun _ => (Grows.noneB _ _ _).bind fun _ => Grows.pure _


theorem Typed.noneAtomB {m z : Nat} {t : QAtomicType} {p : String} (hz : m ≤ z) :
    Typed m (fun r => AllGe m (Cols.regs r)) (Plan.noneAtomB z t p) := by
  unfold Plan.noneAtomB
  exact Typed.wordsB.bind fun c hc => (Typed.mapB hz hc hc).bind fun e he =>
    Typed.pure fun a ha => by simp [Cols.regs, Col.regs] at ha; omega

theorem Typed.defaultColsB {m : Nat} : {o : Bool} → (A : Obj) → {n : USize} → (x : ValsB o A n) →
    ∀ p, Typed m (fun r => AllGe m (Cols.regs r)) (Plan.defaultColsB A x p)
  | _, .atom _, _, _, _ => (Typed.lit _).bind fun _ he => Typed.pure fun a ha => by
    simp [Cols.regs, Col.regs] at ha; subst a; exact he
  | _, .prod a b, _, x, _ =>
    (Typed.defaultColsB a x.1 _).bind fun _ hl => (Typed.defaultColsB b x.2 _).bind fun _ hr =>
      Typed.pure fun c hc => by
        rw [Cols.regs_append] at hc
        exact (List.mem_append.1 hc).elim (hl _) (hr _)
  | _, .arr b, _, ⟨_, _, _, f⟩, _ | _, .set b, _, ⟨_, _, _, f⟩, _ | _, .nonEmpty b, _, ⟨_, _, _, f⟩, _ =>
    (Typed.lit _).bind fun _ hk => (Typed.lit _).bind fun _ hlo => (Typed.lit _).bind fun _ hhi =>
      (Typed.defaultColsB b f _).bind fun _ hf => Typed.pure fun a ha => by
        simp only [Cols.regs, Col.regs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with (rfl | rfl | rfl) | ha <;> first | exact hk | exact hlo | exact hhi | exact hf _ ha
  | _, .sum a b, _, x, _ => by
    unfold Plan.defaultColsB
    split
    · exact (Typed.lit _).bind fun _ he => Typed.pure fun a ha => by
        simp [Cols.regs, Col.regs] at ha; subst a; exact he
    · exact (Typed.lit _).bind fun _ ht => (Typed.defaultColsB a _ _).bind fun _ hl =>
        (Typed.defaultColsB b _ _).bind fun _ hr => Typed.pure fun c hc => by
          simp only [Cols.regs, Col.regs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
            List.append_nil] at hc
          rcases hc with (rfl | hc) | hc <;> first | exact ht | exact hl _ hc | exact hr _ hc
  | _, .one, _, _, _ => Typed.pure fun a ha => by simp [Cols.regs] at ha
  | _, .fix _, _, _, _ => Typed.throw _

theorem Typed.noneB {m z : Nat} (hz : m ≤ z) (A : Obj) :
    ∀ p, Typed m (fun r => AllGe m (Cols.regs r)) (Plan.noneB z A p) := by
  match A with
  | .atom t => intro p; unfold Plan.noneB; exact Typed.noneAtomB hz
  | .prod a b =>
    intro p; unfold Plan.noneB
    exact (Typed.noneB hz a _).bind fun x hx => (Typed.noneB hz b _).bind fun y hy => Typed.pure fun a ha => by
      rw [Cols.regs_append] at ha; rcases List.mem_append.1 ha with ha | ha <;> first | exact hx a ha | exact hy a ha
  | .arr b | .set b =>
    intro p; unfold Plan.noneB
    exact Typed.wordsB.bind fun c hc => (Typed.mapB hz hc hc).bind fun lo hlo =>
      (Typed.mapB hz hc hc).bind fun hi hhi => (Typed.noneB hz b _).bind fun f hf => Typed.pure fun a ha => by
        simp only [Cols.regs, Col.regs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with (rfl | rfl | rfl) | ha <;> first | exact hz | exact hlo | exact hhi | exact hf _ ha
  | .nonEmpty b =>
    intro p; unfold Plan.noneB
    split
    · exact Typed.throw _
    · exact Typed.wordsB.bind fun c hc => (Typed.lit _).bind fun _ hk => (Typed.mapB hz hc hc).bind fun lo hlo =>
        (Typed.mapB hz hc hc).bind fun hi hhi => (Typed.defaultColsB b _ _).bind fun f hf => Typed.pure fun a ha => by
          simp only [Cols.regs, Col.regs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with (rfl | rfl | rfl) | ha <;> first | exact hk | exact hlo | exact hhi | exact hf _ ha
  | .one => intro p; unfold Plan.noneB; exact Typed.pure fun a ha => by simp [Cols.regs] at ha
  | .fix _ => intro p; unfold Plan.noneB; exact Typed.pure fun a ha => by simp [Cols.regs] at ha
  | .sum a b =>
    intro p; unfold Plan.noneB
    split
    · exact Typed.noneAtomB hz
    · exact Typed.wordsB.bind fun c hc => (Typed.mapB hz hc hc).bind fun tag htag =>
        (Typed.noneB hz a _).bind fun x hx => (Typed.noneB hz b _).bind fun y hy => Typed.pure fun a ha => by
          simp only [Cols.regs, Col.regs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
            List.append_nil] at ha
          rcases ha with (rfl | ha) | ha <;> first | exact htag | exact hx _ ha | exact hy _ ha

theorem Typed.zeroB {m : Nat} (A B : Obj) :
    Typed m (fun T : TabB => AllGe m T.regs) (Plan.zeroB A B) := by
  unfold Plan.zeroB
  exact (Typed.lit _).bind fun z hz => (Typed.noneB hz A "").bind fun x hx =>
    (Typed.noneB hz B "").bind fun y hy => Typed.pure fun a ha => by
      simp only [TabB.regs, List.mem_cons, List.mem_append, Cols.regs_append] at ha
      rcases ha with rfl | ha | ha <;> first | exact hz | exact hx _ ha | exact hy _ ha

/-- A sub-list of the columns holds registers among theirs. -/
theorem AllGe.sub {m : Nat} {cs ds : Cols} (h : AllGe m (Cols.regs cs)) (hs : ∀ c ∈ ds, c ∈ cs) :
    AllGe m (Cols.regs ds) := (Cols.regs_all ds).2 fun c hc => (Cols.regs_all cs).1 h c (hs c hc)

theorem Typed.repath {m : Nat} (A : Obj) :
    ∀ (pre : String) (cs : Cols), AllGe m (Cols.regs cs) →
      Typed m (fun r => AllGe m (Cols.regs r)) (Plan.repath A pre cs) := by
  match A with
  | .atom t =>
    intro pre cs hcs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Typed.throw _ | exact Typed.pure fun a ha => hcs a (by simpa [Cols.regs, Col.regs] using ha)
  | .prod a b =>
    intro pre cs hcs; simp only [Plan.repath]
    exact (Typed.repath a _ _ (hcs.sub fun c hc => List.mem_of_mem_take hc)).bind fun x hx =>
      (Typed.repath b _ _ (hcs.sub fun c hc => List.mem_of_mem_drop hc)).bind fun y hy => Typed.pure fun r hr => by
        rw [Cols.regs_append] at hr
        rcases List.mem_append.1 hr with hr | hr <;> first | exact hx r hr | exact hy r hr
  | .arr b | .set b | .nonEmpty b =>
    intro pre cs hcs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Typed.throw _ | skip
    have hf : AllGe m (Cols.regs f) := fun a ha => hcs a (by simp [Cols.regs, Col.regs, ha])
    exact (Typed.repath b _ _ hf).bind fun f' hf' => Typed.pure fun a ha => by
      simp only [Cols.regs, Col.regs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with (rfl | rfl | rfl) | ha <;>
        first | exact hf' _ ha | exact hcs _ (by simp [Cols.regs, Col.regs])
  | .one =>
    intro pre cs hcs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Typed.throw _ | exact Typed.pure fun a ha => by simp [Cols.regs] at ha
  | .fix _ =>
    intro pre cs hcs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Typed.throw _ | exact Typed.pure fun a ha => by simp [Cols.regs] at ha
  | .sum a b =>
    intro pre cs hcs
    rcases hb : Obj.band a b with _ | t
    · rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;>
        simp only [Plan.repath, hb] <;> first | exact Typed.throw _ | skip
      have hx : AllGe m (Cols.regs x) := fun a ha => hcs a (by simp [Cols.regs, Col.regs, ha])
      have hy : AllGe m (Cols.regs y) := fun a ha => hcs a (by simp [Cols.regs, Col.regs, ha])
      exact (Typed.repath a _ _ hx).bind fun x' hx' => (Typed.repath b _ _ hy).bind fun y' hy' => Typed.pure fun a ha => by
        simp only [Cols.regs, Col.regs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
          List.append_nil] at ha
        rcases ha with (rfl | ha) | ha <;>
          first | exact hx' _ ha | exact hy' _ ha | exact hcs _ (by simp [Cols.regs, Col.regs])
    · rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;>
        simp only [Plan.repath, hb] <;>
        first | exact Typed.throw _ | exact Typed.pure fun a ha => hcs a (by simpa [Cols.regs, Col.regs] using ha)

theorem Grows.repath (A : Obj) : ∀ (pre : String) (cs : Cols), Grows I (Plan.repath A pre cs) := by
  match A with
  | .atom t =>
    intro pre cs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Grows.throw _ | exact Grows.pure _
  | .prod a b =>
    intro pre cs; simp only [Plan.repath]
    exact (Grows.repath a _ _).bind fun _ => (Grows.repath b _ _).bind fun _ => Grows.pure _
  | .arr b | .set b | .nonEmpty b =>
    intro pre cs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Grows.throw _ | exact (Grows.repath b _ _).bind fun _ => Grows.pure _
  | .one =>
    intro pre cs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Grows.throw _ | exact Grows.pure _
  | .fix _ =>
    intro pre cs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Grows.throw _ | exact Grows.pure _
  | .sum a b =>
    intro pre cs
    rcases hb : Obj.band a b with _ | t <;>
      rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;>
      simp only [Plan.repath, hb] <;>
      first | exact Grows.throw _ | exact Grows.pure _ | exact (Grows.repath a _ _).bind fun _ => (Grows.repath b _ _).bind fun _ => Grows.pure _

end Rel.Lang.Plan

