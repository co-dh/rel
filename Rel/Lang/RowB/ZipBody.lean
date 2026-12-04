module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.RepWF

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- The `funT` body of `zipB` (`EmitC.lean:1619-1627`), exposed so `zipB_builds` factors cleanly. -/
def zipBody (A B : Obj) (P : TabB) : Bld TabB := do
  let (m₁, lo₁, hi₁, f₁) ← arrCol "zip" (P.val.take 1)
  let (m₂, lo₂, hi₂, f₂) ← arrCol "zip" (P.val.drop 1)
  cellsBoundB "zip" P.n (← call1 (kernel% USize.add) #[m₁, m₂])
  let w ← mapB .min P.n (← mapB .sub P.n hi₁ lo₁) (← mapB .sub P.n hi₂ lo₂)
  let (T, G, u) ← expandB P.n w
  let x ← gatherCols T (← mapB .add T (← gatherB T G P.n lo₁) u) m₁ f₁
  let y ← gatherCols T (← mapB .add T (← gatherB T G P.n lo₂) u) m₂ f₂
  let (lo', hi') ← cellsLayB P.n w (← prefixB .add P.n w).1
  canonT ⟨P.n, P.key, [.arr "" T lo' hi' ((← repath A ".e.1" x) ++ (← repath B ".e.2" y))]⟩

/-- **`zipBody` builds `Tab.zip`**: `arrCol`s, `call1 USize.add`, `cellsBoundB`, `mapB` (`sub`, `sub`, `min`),
    `expandB_spec`, two `gatherB` + `mapB` + `gatherCols` branches, `cells_kernels` (`prefixB`, `cellsLayB`),
    `repath`, and `canonT_builds`. -/
theorem zipBody_builds (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {K A B : Obj}
    {Pv : Tab K (.prod (.arr A) (.arr B))} {Pu : Tab K (.arr (.prod A B))} {P : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hzip : Tab.zip Pv = .ok Pu) (hw : Pv.WF)
    (hPk : ColsOf K P.key) (hPv : ColsOf (.prod (.arr A) (.arr B)) P.val) (hP : TabHolds P Pv rs)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf K U.key → ColsOf (.arr (.prod A B)) U.val →
      TabHolds U Pu (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (zipBody A B P >>= kk) rs out := by
  unfold Tab.zip at hzip
  obtain ⟨Z, hZip, hCanon⟩ := Except.bind_eq_ok'.1 hzip
  have hW1 : Vals.WF (A := .arr A) Pv.val.1 := hw.2.1
  have hW2 : Vals.WF (A := .arr B) Pv.val.2 := hw.2.2
  rcases hx : Pv.val.1 with ⟨m₁, lo₁, hi₁, f₁⟩
  rcases hy : Pv.val.2 with ⟨m₂, lo₂, hi₂, f₂⟩
  rw [hx, hy] at hZip
  rw [hx] at hW1
  rw [hy] at hW2
  simp only [Vals.zip] at hZip
  split at hZip; · cases hZip
  rename_i hBound
  simp only [pure_bind] at hZip
  obtain ⟨w1, hw1, h⟩ := Except.bind_eq_ok'.1 hZip
  obtain ⟨w2, hw2, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨w, hw, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨⟨T, G, u⟩, hExpand, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨g1, hg1, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨i1, hi1, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨x, hX, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨g2, hg2, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨i2, hi2, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨y, hY, hCells⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨pref, lo, hi, fl, fh, rfl, hPref, hLo, hHi⟩ := cells_kernels hCells
  have hSum : (m₁ + m₂).toNat = m₁.toNat + m₂.toNat := by
    rw [USize.toNat_add, Nat.mod_eq_of_lt]
    have h := USize.toNat_lt_size (2 ^ 63 : USize)
    rw [h63] at h
    change m₁.toNat + m₂.toNat < USize.size
    omega
  have hBounds := cellsBound_facts h63 (n := Pv.n) (m := m₁ + m₂) (by rw [hSum]; omega)
  have hPlain := Or.inr (nulFree₂ (n := Pv.n) (colMap_closed (by lockstep) hw1).2.2 (colMap_closed (by lockstep) hw2).2.2)
    (a := Kernel.Op.min.nulFold = none)
  have hv : hasNul w = false := (colMap_closed (by lockstep) hw hPlain).2.2
  have hPrefixBound : ∀ P, colPrefix .add Pv.n w = .ok P → 0 < Pv.n.toNat →
      ((P.raw .i64 Pv.n)[Pv.n.toNat - 1]?.getD 0).toNat < 2 ^ 63 := by
    obtain ⟨s₁, e₁, h₁, hb₁, _⟩ := cellSpan_spec (fun i => hW1.2.2.1 i trivial) (by omega) f₁
    obtain ⟨s₂, e₂, h₂, hb₂, _⟩ := cellSpan_spec (fun i => hW2.2.2.1 i trivial) (by omega) f₂
    have width1 (i : Nat) (hi : i < Pv.n.toNat) :
        (w1.raw .i64 Pv.n)[i]?.getD 0 = (e₁ i - s₁ i).toUInt64 := by
      have h := (colMap_raw hw1).2.2.2 i hi
      rw [(h₁ i hi).2, (h₁ i hi).1] at h
      simp only [Kernel.Op.eval, Except.ok.injEq] at h
      rw [← h, toUInt64_sub (hb₁ i).1]
    have width2 (i : Nat) (hi : i < Pv.n.toNat) :
        (w2.raw .i64 Pv.n)[i]?.getD 0 = (e₂ i - s₂ i).toUInt64 := by
      have h := (colMap_raw hw2).2.2.2 i hi
      rw [(h₂ i hi).2, (h₂ i hi).1] at h
      simp only [Kernel.Op.eval, Except.ok.injEq] at h
      rw [← h, toUInt64_sub (hb₂ i).1]
    let width (i : Nat) :=
      if Kernel.Op.i (e₂ i - s₂ i).toUInt64 < Kernel.Op.i (e₁ i - s₁ i).toUInt64 then e₂ i - s₂ i
      else e₁ i - s₁ i
    have widths (i : Nat) (hi : i < Pv.n.toNat) : (w.raw .i64 Pv.n)[i]?.getD 0 = (width i).toUInt64 := by
      have h := (colMap_raw hw (hF := hPlain)).2.2.2 i hi
      rw [width1 i hi, width2 i hi] at h
      simp only [Kernel.Op.eval, Except.ok.injEq] at h
      rw [← h]
      dsimp [width]
      split <;> rename_i h <;> simp [h]
    have wBound (i : Nat) : width i ≤ m₁.toNat + m₂.toNat := by
      have := hb₁ i
      have := hb₂ i
      dsimp [width]
      split <;> omega
    have sBound (j : Nat) : ((List.range j).map width).sum ≤ j * (m₁.toNat + m₂.toNat) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ', Nat.succ_mul]
        have := wBound j
        omega
    intro P' hP' hPos
    rw [colPrefix_add_sum hP' width widths _ (by omega), Nat.sub_add_cancel (by omega : 1 ≤ Pv.n.toNat)]
    change ((List.range Pv.n.toNat).map width).sum % 2 ^ 64 < 2 ^ 63
    have h := sBound Pv.n.toNat
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  obtain ⟨zero, R, hzero, hScan, hPref'⟩ := colPrefix_kscan hPref
  have hSome := kscan_last_isSome (w := 8) (by decide) (by lockstep) (Or.inl rfl) hScan
  have bindScan {fg0 : Array Fun × Array Fun} {S : Array Val}
      {n a b : Nat} {nv : USize} {x y z : Enc} {op : Kernel.Op} {f : Option UInt64} {next : Nat → Bld (Array Nat)}
      (hn : S[n]? = some (.size nv)) (ha : S[a]? = some (Reg.put x)) (hb : S[b]? = some (Reg.put y))
      (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op)
      (hm : kscan op false .i64 .i64 nv none [(nv, x), (nv, y)] [] [] = .ok (z, f))
      (hNext : ∀ r S', S'[r]? = some (Reg.put z) → Extends S S' →
        ∃ fg', Builds abiOf I fg0 fg' (next r) S' out) :
      ∃ fg', Builds abiOf I fg0 fg' (mapB op n a b >>= next) S out :=
    Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
      (mapB_builds hn ha (enc_get_put _) hb (enc_get_put _) hop
        (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hm) hNext
  have bindMap {fg0 : Array Fun × Array Fun} {S : Array Val}
      {n a b : Nat} {nv : USize} {x y z : Enc} {op : Kernel.Op} {next : Nat → Bld (Array Nat)}
      (hn : S[n]? = some (.size nv)) (ha : S[a]? = some (Reg.put x)) (hb : S[b]? = some (Reg.put y))
      (hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op)
      (hm : colMap op nv x y = .ok z)
      (hNext : ∀ r S', S'[r]? = some (Reg.put z) → Extends S S' →
        ∃ fg', Builds abiOf I fg0 fg' (next r) S' out) :
      ∃ fg', Builds abiOf I fg0 fg' (mapB op n a b >>= next) S out := by
    obtain ⟨f, hscan⟩ := colMap_kscan hm
    exact bindScan hn ha hb hop hscan hNext
  have bindGather {fg0 : Array Fun × Array Fun} {S : Array Val}
      {m ix n e : Nat} {mv nv : USize} {iv ev ov : Enc} {next : Nat → Bld (Array Nat)}
      (hm : S[m]? = some (.size mv)) (hi : S[ix]? = some (Reg.put iv)) (hn : S[n]? = some (.size nv))
      (he : S[e]? = some (Reg.put ev)) (hg : kgather mv iv nv ev = .ok ov)
      (hNext : ∀ r S', S'[r]? = some (Reg.put ov) → Extends S S' →
        ∃ fg', Builds abiOf I fg0 fg' (next r) S' out) :
      ∃ fg', Builds abiOf I fg0 fg' (gatherB m ix n e >>= next) S out :=
    Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hm hi hn he hg) hNext
  have boundBuild {S : Array Val} {nr n : Nat} {next : Bld (Array Nat)}
      (hn : S[n]? = some (.size Pv.n)) (hm : S[nr]? = some (.size (m₁ + m₂)))
      (hNext : ∀ S', Extends S S' → ∃ fg', Builds abiOf I fg fg' next S' out) :
      ∃ fg', Builds abiOf I fg fg' (cellsBoundB "zip" n nr >>= fun _ => next) S out := by
    have hb : Builds abiOf I fg fg (cellsBoundB "zip" n nr >>= fun _ => pure #[]) S #[] :=
      cellsBoundB_builds hn hm hBounds.1 hBounds.2.1 hBounds.2.2
        (fun _ _ => Builds.pure fun _ => by simp <;> rfl)
    have h := Builds.bindF (k := fun _ => next)
      (Free.bind (Free.cellsBoundB "zip" n nr) (fun _ => Free.pure #[])) hb
      (fun _ xs _ => hNext (S ++ xs) (fun h => get_app h))
    simpa only [bind_assoc, pure_bind] using h
  obtain ⟨nVal, hKey, hVal⟩ := TabHolds.parts hPk hP
  obtain ⟨c1, c2, hc, ⟨p1, m1, l1, h1, fc1, rfl, hf1⟩, ⟨p2, m2, l2, h2, fc2, rfl, hf2⟩⟩ := hPv
  rw [hc, Cols.regs_append] at hVal
  have hVal' : (Cols.regs [.arr p1 m1 l1 h1 fc1] ++ Cols.regs [.arr p2 m2 l2 h2 fc2]).mapM
      (fun i => rs[i]?) = some (Pv.val.1.regVals ++ Pv.val.2.regVals) := hVal
  obtain ⟨r1, r2⟩ := mapM_split (ColsOf.regs_length (A := .arr A) ⟨p1, m1, l1, h1, fc1, rfl, hf1⟩ Pv.val.1) hVal'
  rw [hx] at r1
  rw [hy] at r2
  simp only [Cols.regs, Col.regs, List.append_nil, ValsB.regVals] at r1 r2
  obtain ⟨hm1, r1⟩ := mapM_get_cons r1
  obtain ⟨hl1, r1⟩ := mapM_get_cons r1
  obtain ⟨hh1, hf1r⟩ := mapM_get_cons r1
  obtain ⟨hm2, r2⟩ := mapM_get_cons r2
  obtain ⟨hl2, r2⟩ := mapM_get_cons r2
  obtain ⟨hh2, hf2r⟩ := mapM_get_cons r2
  have addCounts : Builds abiOf I fg fg (do let r ← call1 (kernel% USize.add) #[m1, m2]; pure #[r])
      rs #[.size (m₁ + m₂)] := by
    refine Builds.call1 (v := .size (m₁ + m₂)) (by abiK) rfl (vs := #[.size m₁, .size m₂]) (by simp [reg, hm1, hm2]; rfl) ?_ rfl ?_
    · rfl
    · exact Builds.pure fun who => by simp [reg] <;> rfl
  unfold zipBody
  rw [hc]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, arrCol, pure_bind, bind_assoc]
  refine Builds.bind1F (Free.call1 _ _) addCounts fun rm S hm E => ?_
  refine boundBuild (E nVal) hm fun S0 E0 => ?_
  have E : Extends rs S0 := fun h => E0 (E h)
  have hn := E nVal
  have hlo₁ := E hl1
  have hlo₂ := E hl2
  have hhi₁ := E hh1
  have hhi₂ := E hh2
  have hm₁ := E hm1
  have hm₂ := E hm2
  have hKey := mapM_extends E hKey
  have hf1r := mapM_extends E hf1r
  have hf2r := mapM_extends E hf2r
  refine bindMap hn hhi₁ hlo₁ (by rop) hw1 fun rw1 S hw1r E' => ?_
  up E' [hn hlo₁ hlo₂ hhi₂ hm₁ hm₂]
  have hKey := mapM_extends E' hKey
  have hf1r := mapM_extends E' hf1r
  have hf2r := mapM_extends E' hf2r
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap hn hhi₂ hlo₂ (by rop) hw2 fun rw2 S hw2r E' => ?_
  up E' [hn hlo₁ hlo₂ hm₁ hm₂ hw1r]
  have hKey := mapM_extends E' hKey
  have hf1r := mapM_extends E' hf1r
  have hf2r := mapM_extends E' hf2r
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap hn hw1r hw2r (by rop) hw fun rw S hwr E' => ?_
  up E' [hn hlo₁ hlo₂ hm₁ hm₂]
  have hKey := mapM_extends E' hKey
  have hf1r := mapM_extends E' hf1r
  have hf2r := mapM_extends E' hf2r
  have E : Extends rs S := fun h => E' (E h)
  refine expandB_spec hn hwr hv hPrefixBound hExpand hfo ?_
  intro fg2 zs rt rg ru hF2 hG2 hOrd2 hExpand
  obtain ⟨htr, hExpand⟩ := mapM_get_cons hExpand
  obtain ⟨hgr, hExpand⟩ := mapM_get_cons hExpand
  obtain ⟨hur, _⟩ := mapM_get_cons hExpand
  have Ex : Extends S (S ++ zs) := fun h => get_app h
  up Ex [hn hlo₁ hlo₂ hm₁ hm₂ hwr]
  have hKey := mapM_extends Ex hKey
  have hf1r := mapM_extends Ex hf1r
  have hf2r := mapM_extends Ex hf2r
  have E : Extends rs (S ++ zs) := fun h => Ex (E h)
  dsimp only
  refine bindGather htr hgr hn hlo₁ hg1 fun rg1 S hrg1 E' => ?_
  up E' [htr hgr hur hn hlo₂ hm₁ hm₂ hwr]
  have hKey := mapM_extends E' hKey
  have hf1r := mapM_extends E' hf1r
  have hf2r := mapM_extends E' hf2r
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr hrg1 hur (by rop) hi1 fun ix1 S hix1 E' => ?_
  up E' [htr hgr hur hn hlo₂ hm₁ hm₂ hwr]
  have hKey := mapM_extends E' hKey
  have hf1r := mapM_extends E' hf1r
  have hf2r := mapM_extends E' hf2r
  have E : Extends rs S := fun h => E' (E h)
  refine gatherCols_builds A hf1 hf1r htr hix1 hm₁ hX hOrd2 ?_
  intro fg3 X xs hF3 hG3 hOrd3 hXs hXr
  have Ex : Extends S (S ++ xs) := fun h => get_app h
  up Ex [htr hgr hur hn hlo₂ hm₂ hwr]
  have hKey := mapM_extends Ex hKey
  have hf2r := mapM_extends Ex hf2r
  have E : Extends rs (S ++ xs) := fun h => Ex (E h)
  refine bindGather htr hgr hn hlo₂ hg2 fun rg2 S hrg2 E' => ?_
  up E' [htr hur hn hm₂ hwr]
  have hKey := mapM_extends E' hKey
  have hXr := mapM_extends E' hXr
  have hf2r := mapM_extends E' hf2r
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr hrg2 hur (by rop) hi2 fun ix2 S hix2 E' => ?_
  up E' [htr hn hm₂ hwr]
  have hKey := mapM_extends E' hKey
  have hXr := mapM_extends E' hXr
  have hf2r := mapM_extends E' hf2r
  have E : Extends rs S := fun h => E' (E h)
  refine gatherCols_builds B hf2 hf2r htr hix2 hm₂ hY hOrd3 ?_
  intro fg4 Y ys hF4 hG4 hOrd4 hYs hYr
  have Ex : Extends S (S ++ ys) := fun h => get_app h
  refine prefixB_builds (by rop) (Ex hn) (Ex hwr) hzero hScan hSome hOrd4 ?_
  intro fg5 rp _ vs hF5 hG5 hOrd5 hpr _
  have Es : Extends (S ++ ys) ((S ++ ys) ++ vs) := fun h => get_app h
  refine Builds.bind2F (Free.cellsLayB _ _ _) (cellsLayB_builds (Es (Ex hn)) (Es (Ex hwr))
    (by simpa only [hPref'] using hpr) hLo hHi) fun rl rh S' hrl hrh E' => ?_
  have Em : Extends S S' := fun h => E' (Es (Ex h))
  have En : Extends rs S' := fun h => Em (E h)
  obtain ⟨cx, hpx, hcx, hRx⟩ := repath_eq A (pre := ".e.1") (ColsOf.shape _ hf1 hXs)
  obtain ⟨cy, hpy, hcy, hRy⟩ := repath_eq B (pre := ".e.2") (ColsOf.shape _ hf2 hYs)
  simp only [hpx, hpy, pure_bind]
  let C : TabB := ⟨P.n, P.key, [.arr "" rt rl rh (cx ++ cy)]⟩
  have hCv : ColsOf (.arr (.prod A B)) C.val := ⟨"", rt, rl, rh, cx ++ cy, rfl, ⟨cx, cy, rfl, hcx, hcy⟩⟩
  have hT : TabHolds C (⟨Pv.n, Pv.key, ⟨T, lo, hi, (x, y)⟩⟩ : Tab K (.arr (.prod A B))) S' := by
    have hxr := mapM_extends Em hXr
    have hyr := mapM_extends E' (mapM_extends Es hYr)
    simp [C, TabHolds, tabVals, TabB.regs, Cols.regs_append, Cols.regs, Col.regs, List.mapM_append,
      ValsB.regVals, Em hn, mapM_extends Em hKey, Em htr, hrl, hrh, hRx, hRy, hxr, hyr]
    exact ⟨rfl, rfl⟩
  obtain ⟨z, hz, hScanC⟩ := canOK_total (⟨Pv.n, Pv.key, ⟨T, lo, hi, (x, y)⟩⟩ : Tab K (.arr (.prod A B)))
  refine canonT_builds h63 hPk hCv hT hCanon hz hScanC hOrd5 ?_
  intro fg6 W ws hF6 hG6 hOrd6 hWk hWv hW
  have Eall : Extends rs (S' ++ ws) := fun h => get_app (En h)
  obtain ⟨extra, he⟩ := Eall.exists_app
  rw [he] at hW ⊢
  exact hkk fg6 W extra (FExt.trans hF2 (FExt.trans hF3 (FExt.trans hF4 (FExt.trans hF5 hF6))))
    (hG2.trans (hG3.trans (hG4.trans (hG5.trans hG6)))) hOrd6 (ColsOf.shape _ hPk hWk)
    (ColsOf.shape _ hCv hWv) hW

end Rel.Lang.Plan
