module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- `cellCatB`'s `d` column: `colMap .first nv lo₂.enc lo₂.enc .i64 .i64 [] [(.add, m₁.toUInt64)] = .ok d`
    equals `kscatter` (`colConst nv m₁.toUInt64`) then `kscan .add` (`constOp_total`, `colMap_const_eq`). -/
theorem cellCat_d_kernels {nv : USize} (lo₂ : Arr .i64 nv) (m₁ : USize) {d : Enc}
    (hd : colMap .first nv lo₂.enc lo₂.enc .i64 .i64 [] [(.add, m₁.toUInt64)] = .ok d) :
    ∃ k1 f1, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv m₁.toUInt64 = .ok k1 ∧
      kscan .add false .i64 .i64 nv none [(nv, lo₂.enc), (nv, k1)] [] [] = .ok (d, f1) := by
  obtain ⟨k, o, hk, ho⟩ := constOp_total (op := .add) (fun _ _ => ⟨_, rfl⟩)
    (by decide) (by decide) lo₂ m₁.toUInt64
  obtain rfl : o = d := colMap_const_eq hk ho hd (by
    intro x y h
    simpa only [Kernel.Op.eval, UInt64.add_comm] using h)
  obtain ⟨f, hf⟩ := colMap_kscan ho
  exact ⟨k, f, (Rel.colConst_eq nv m₁.toUInt64).symm ▸ hk, hf⟩

/-- **`cellCatB` builds `Vals.cat`**: `catB`, `cellsBoundB`, `concatB`, `mapB` (`w₁`, `w`), `expandB`,
    `gatherB` + `mapB` (`a`, `b`, `c`, `b + c*(a - b)`), `gatherCols`, `prefixB`, `cellsLayB`, `repath`. -/
theorem cellCatB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {B : Obj}
    {nv m₁ m₂ : USize} {lo₁ hi₁ lo₂ hi₂ : Arr .i64 nv} {f₁ : Vals B m₁} {f₂ : Vals B m₂}
    {Z : Vals (.arr B) nv} {px py : String} {fc₁ fc₂ : Cols}
    {n r_m₁ r_lo₁ r_hi₁ r_m₂ r_lo₂ r_hi₂ : Nat}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : Col → Bld (Array Nat)} {out : Array Val}
    (hcat : Vals.cat ⟨m₁, lo₁, hi₁, f₁⟩ ⟨m₂, lo₂, hi₂, f₂⟩ = .ok Z)
    (hw₁ : Vals.WF (A := .arr B) ⟨m₁, lo₁, hi₁, f₁⟩)
    (hw₂ : Vals.WF (A := .arr B) ⟨m₂, lo₂, hi₂, f₂⟩)
    (hf₁ : ColsOf B fc₁) (hf₂ : ColsOf B fc₂)
    (hn : rs[n]? = some (.size nv))
    (hm₁ : rs[r_m₁]? = some (.size m₁)) (hlo₁ : rs[r_lo₁]? = some (Reg.put lo₁.enc))
    (hhi₁ : rs[r_hi₁]? = some (Reg.put hi₁.enc))
    (hfr₁ : (Cols.regs fc₁).mapM (fun i => rs[i]?) = some f₁.regVals)
    (hm₂ : rs[r_m₂]? = some (.size m₂)) (hlo₂ : rs[r_lo₂]? = some (Reg.put lo₂.enc))
    (hhi₂ : rs[r_hi₂]? = some (Reg.put hi₂.enc))
    (hfr₂ : (Cols.regs fc₂).mapM (fun i => rs[i]?) = some f₂.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (c' : Col) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) [c'] →
      (Col.regs c').mapM (fun i => (rs ++ ys)[i]?) = some Z.regVals →
      ∃ fg', Builds abiOf I fg2 fg' (kk c') (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg'
      (cellCatB B n (r_m₁, r_lo₁, r_hi₁, fc₁) (r_m₂, r_lo₂, r_hi₂, fc₂) >>= kk) rs out := by
  simp only [Vals.cat] at hcat
  split at hcat; · cases hcat
  rename_i hBound
  simp only [pure_bind] at hcat
  obtain ⟨N, hN, h⟩ := Except.bind_eq_ok'.1 hcat
  obtain ⟨F, hF, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨w1, hw1, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨w2, hw2, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨w, hw, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨⟨T, G, u⟩, hexpand, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ga, hga, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨a, ha, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ds, hds, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨d, hd, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨gb, hgb, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨b, hb, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨gc, hgc, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨c, hcmp, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ab, hab, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨cab, hcab, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ix, hix, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨g, hg, hCells⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨P, lo, hi, fLo, fHi, rfl, hP, hLo, hHi⟩ := cells_kernels hCells
  have hNn := catRows_ok hN
  have hBounds := cellsBound_facts h63 (n := nv) (m := N) (by rw [hNn]; omega)
  obtain ⟨offConst, off, fOff, hOffConst, hOff⟩ := hc m₁ m₂ (by omega)
  have hwN : hasNul w = false := (colMap_closed (by lockstep) hw).2.2
  have hPrefixBound : ∀ P, colPrefix .add nv w = .ok P → 0 < nv.toNat →
      ((P.raw .i64 nv)[nv.toNat - 1]?.getD 0).toNat < 2 ^ 63 := by
    obtain ⟨s₁, e₁, h₁, hb₁, _⟩ := cellSpan_spec (fun i => hw₁.2.2.1 i trivial) (by omega) f₁
    obtain ⟨s₂, e₂, h₂, hb₂, _⟩ := cellSpan_spec (fun i => hw₂.2.2.1 i trivial) (by omega) f₂
    have width1 (i : Nat) (hi : i < nv.toNat) :
        (w1.raw .i64 nv)[i]?.getD 0 = (e₁ i - s₁ i).toUInt64 := by
      have h := (colMap_raw hw1).2.2.2 i hi
      rw [(h₁ i hi).2, (h₁ i hi).1] at h
      simp only [Kernel.Op.eval, Except.ok.injEq] at h
      rw [← h, toUInt64_sub (hb₁ i).1]
    have width2 (i : Nat) (hi : i < nv.toNat) :
        (w2.raw .i64 nv)[i]?.getD 0 = (e₂ i - s₂ i).toUInt64 := by
      have h := (colMap_raw hw2).2.2.2 i hi
      rw [(h₂ i hi).2, (h₂ i hi).1] at h
      simp only [Kernel.Op.eval, Except.ok.injEq] at h
      rw [← h, toUInt64_sub (hb₂ i).1]
    let width (i : Nat) := e₁ i - s₁ i + (e₂ i - s₂ i)
    have widths (i : Nat) (hi : i < nv.toNat) : (w.raw .i64 nv)[i]?.getD 0 = (width i).toUInt64 := by
      have h := (colMap_raw hw).2.2.2 i hi
      rw [width1 i hi, width2 i hi] at h
      simp only [Kernel.Op.eval, Except.ok.injEq] at h
      dsimp [width]
      rw [← h]
      exact (UInt64.ofNat_add _ _).symm
    have wBound (i : Nat) : width i ≤ m₁.toNat + m₂.toNat := by
      have := hb₁ i
      have := hb₂ i
      dsimp [width]
      omega
    have sBound (j : Nat) : ((List.range j).map width).sum ≤ j * (m₁.toNat + m₂.toNat) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ', Nat.succ_mul]
        have := wBound j
        omega
    intro P' hP' hPos
    rw [colPrefix_add_sum hP' width widths _ (by omega), Nat.sub_add_cancel (by omega : 1 ≤ nv.toNat)]
    change ((List.range nv.toNat).map width).sum % 2 ^ 64 < 2 ^ 63
    have h := sBound nv.toNat
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  obtain ⟨k, fk, hk, hAdd⟩ := cellCat_d_kernels lo₂ m₁ hds
  obtain ⟨zero, R, hzero, hScan, hP'⟩ := colPrefix_kscan hP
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
  have boundBuild {S : Array Val} {nr : Nat} {next : Bld (Array Nat)}
      (hn : S[n]? = some (.size nv)) (hm : S[nr]? = some (.size N))
      (hNext : ∀ S', Extends S S' → ∃ fg', Builds abiOf I fg fg' next S' out) :
      ∃ fg', Builds abiOf I fg fg' (cellsBoundB "cat" n nr >>= fun _ => next) S out := by
    have hb : Builds abiOf I fg fg (cellsBoundB "cat" n nr >>= fun _ => pure #[]) S #[] :=
      cellsBoundB_builds hn hm hBounds.1 hBounds.2.1 hBounds.2.2
        (fun _ _ => Builds.pure fun _ => by simp <;> rfl)
    have h := Builds.bindF (k := fun _ => next)
      (Free.bind (Free.cellsBoundB "cat" n nr) (fun _ => Free.pure #[])) hb
      (fun _ xs _ => hNext (S ++ xs) (fun h => get_app h))
    simpa only [bind_assoc, pure_bind] using h
  unfold cellCatB
  simp only [bind_assoc, pure_bind]
  refine Builds.bind2F (Free.catB _ _) (catB_builds hm₁ hm₂ hN hOffConst hOff) fun rN rOff S1 hNr _ E1 => ?_
  dsimp only
  refine boundBuild (E1 hn) hNr fun S2 E2 => ?_
  have E12 : Extends rs S2 := fun h => E2 (E1 h)
  refine concatB_builds hc h63 B (off := rOff) hf₁ hf₂ (mapM_extends E12 hfr₁) (mapM_extends E12 hfr₂)
    (E2 hNr) (E12 hm₁) (E12 hm₂) hF hfo ?_
  intro fg3 Fc ys hF3 hG3 hOrd3 hFc hFr
  have E : Extends rs (S2 ++ ys) := fun h => get_app (E12 h)
  have hn := E hn
  have hm₁ := E hm₁
  have hlo₁ := E hlo₁
  have hlo₂ := E hlo₂
  have hhi₁ := E hhi₁
  have hhi₂ := E hhi₂
  have hNr := get_app (xs := ys) (E2 hNr)
  refine bindMap hn hhi₁ hlo₁ (by rop) hw1 fun rw1 S hw1r E' => ?_
  up E' [hn hm₁ hlo₁ hlo₂ hhi₂ hNr]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap hn hhi₂ hlo₂ (by rop) hw2 fun rw2 S hw2r E' => ?_
  up E' [hn hm₁ hlo₁ hlo₂ hNr hw1r]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap hn hw1r hw2r (by rop) hw fun rw S hwr E' => ?_
  up E' [hn hm₁ hlo₁ hlo₂ hNr hw1r]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine expandB_spec hn hwr hwN hPrefixBound hexpand hOrd3 ?_
  intro fg4 zs rt rg ru hF4 hG4 hOrd4 hExpand
  obtain ⟨htr, hExpand⟩ := mapM_get_cons hExpand
  obtain ⟨hgr, hExpand⟩ := mapM_get_cons hExpand
  obtain ⟨hur, _⟩ := mapM_get_cons hExpand
  have Ex : Extends S (S ++ zs) := fun h => get_app h
  up Ex [hn hm₁ hlo₁ hlo₂ hNr hw1r hwr]
  have hFr := mapM_extends Ex hFr
  have E : Extends rs (S ++ zs) := fun h => Ex (E h)
  dsimp only
  refine bindGather htr hgr hn hlo₁ hga fun rga S hgar E' => ?_
  up E' [hn hm₁ hlo₂ hNr hw1r hwr htr hgr hur]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr hgar hur (by rop) ha fun ra S har E' => ?_
  up E' [hn hm₁ hlo₂ hNr hw1r hwr htr hgr hur]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine Builds.bind1F (by unfold u64B; exact Free.call1 _ _) (u64B_builds hm₁) fun rm S hmr E' => ?_
  up E' [hn hlo₂ hNr hw1r hwr htr hgr hur har]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine Builds.bind1F (Free.constB _ _) (constB_builds hn hmr hk) fun rk S hkr E' => ?_
  up E' [hn hlo₂ hNr hw1r hwr htr hgr hur har]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindScan hn hlo₂ hkr (by rop) hAdd fun rds S hdsr E' => ?_
  up E' [hn hNr hw1r hwr htr hgr hur har]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap hn hdsr hw1r (by rop) hd fun rd S hdr E' => ?_
  up E' [hn hNr hw1r hwr htr hgr hur har]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindGather htr hgr hn hdr hgb fun rgb S hgbr E' => ?_
  up E' [hn hNr hw1r hwr htr hgr hur har]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr hgbr hur (by rop) hb fun rb S hbr E' => ?_
  up E' [hn hNr hw1r hwr htr hgr hur har]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindGather htr hgr hn hw1r hgc fun rgc S hgcr E' => ?_
  up E' [hn hNr hwr htr hur har hbr]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr hur hgcr (by rop) hcmp fun rc S hcr E' => ?_
  up E' [hn hNr hwr htr har hbr]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr har hbr (by rop) hab fun rab S habr E' => ?_
  up E' [hn hNr hwr htr hbr hcr]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr hcr habr (by rop) hcab fun rcab S hcabr E' => ?_
  up E' [hn hNr hwr htr hbr]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  refine bindMap htr hbr hcabr (by rop) hix fun rix S hixr E' => ?_
  up E' [hn hNr hwr htr]
  have hFr := mapM_extends E' hFr
  have E : Extends rs S := fun h => E' (E h)
  have hFc' := ColsOf.shape B hf₁ hFc
  refine gatherCols_builds B hFc' hFr htr hixr hNr hg hOrd4 ?_
  intro fg5 pay ws hF5 hG5 hOrd5 hPay hPayR
  have Ep : Extends S (S ++ ws) := fun h => get_app h
  refine prefixB_builds (by rop) (Ep hn) (Ep hwr) hzero hScan hSome hOrd5 ?_
  intro fg6 rp _ vs hF6 hG6 hOrd6 hpr _
  have Es : Extends (S ++ ws) ((S ++ ws) ++ vs) := fun h => get_app h
  refine Builds.bind2F (Free.cellsLayB _ _ _) (cellsLayB_builds (Es (Ep hn)) (Es (Ep hwr))
    (by simpa only [hP'] using hpr) hLo hHi) fun rl rh U hlr hhr Eu => ?_
  have hPay' := ColsOf.shape B hFc' hPay
  obtain ⟨cs, hPath, hcs, hRegs⟩ := repath_eq B (pre := ".e") hPay'
  simp only [hPath, pure_bind]
  have Ef : Extends rs U := fun h => Eu (Es (Ep (E h)))
  obtain ⟨xs, rfl⟩ := Ef.exists_app
  refine hkk fg6 (.arr "" rt rl rh cs) xs (FExt.trans hF3 (FExt.trans hF4 (FExt.trans hF5 hF6)))
    (hG3.trans (hG4.trans (hG5.trans hG6))) hOrd6 ⟨"", rt, rl, rh, cs, rfl, hcs⟩ ?_
  have hr := mapM_extends Eu (mapM_extends Es hPayR)
  simp [Col.regs, ValsB.regVals, hRegs, Eu (Es (Ep htr)), hlr, hhr, hr]
  exact ⟨rfl, rfl⟩

end Rel.Lang.Plan
