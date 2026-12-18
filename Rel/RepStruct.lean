module

public import Rel.Run.Struct
public import Rel.RepTabComp
public import Rel.RepSetOps
public import Rel.Core.Rel

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of the structural operators (`Rel/Run/Struct.lean`), each with its `Tm` constructor's denotation
(`Tm.den`, `Rel/Lang/Den.lean`) as the right-hand side, and their checks against their denotations as sets. -/

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel
open  Rel.Kernel Rel.Verify Enc
open scoped Rel.Core.Rel
/-- `Arr.zeros` holds `0` at every row. -/
theorem Arr.zeros_get {n : USize} {z : Arr .i64 n} (h : Arr.zeros .i64 n = .ok z) (i : Fin n.toNat) : z.get i = 0 := by
  unfold Arr.zeros at h
  obtain ⟨w, hw, es⟩ := colMap_first_chain (colArr_ok h) i.1 i.2
  simp [chain, Op.eval] at hw
  have e0 : (raw .i64 n z.enc)[i.1]?.getD 0 = 0 := by simp [es, ← hw]
  rw [Arr.get_i64, e0]; rfl

/-- **Every row of `wordsFoR` of `n` zero words with every row flagged is the null**: what `Opt.nuls` and `Opt.fill`
write. -/
theorem Opt.get_nulWords {t : QAtomicType} {n : USize} (x : Opt t n)
    (hx : x.enc = wordsFoR (Array.replicate n.toNat 0) (packOf n.toNat fun _ => true) 1 t.unsigned t.forbidden) (i : Fin n.toNat) :
    x.get i = none := by
  obtain ⟨e, hw, hM⟩ := x
  simp only [Opt.enc] at hx; subst hx
  have hf := foRNuls_wordsFoR t (Array.replicate n.toNat 0) (packOf n.toNat fun _ => true) (n := n) (by simp) i.1
    (by simpa using i.2) fun hb => by rw [bitAt_packOf _ _ _ i.2] at hb; cases hb
  rw [bitAt_packOf _ _ _ i.2, if_pos rfl] at hf
  have hn : Opt.isNul ⟨wordsFoR (Array.replicate n.toNat 0) (packOf n.toNat fun _ => true) 1 t.unsigned t.forbidden, hw, hM⟩ i = true := by
    cases hc : Opt.isNul ⟨wordsFoR (Array.replicate n.toNat 0) (packOf n.toNat fun _ => true) 1 t.unsigned t.forbidden, hw, hM⟩ i
    · exact absurd (Option.some.inj (((Opt.isNul_eq_false _ i).1 hc).symm.trans hf)) (by decide)
    · rfl
  simp only [Opt.get_eq, hn, if_true]

/-- **Every row of `Opt.nuls t n` is the null** (`Opt.get_nulWords`). -/
theorem Opt.nuls_get {t : QAtomicType} {n : USize} {x : Opt t n} (h : Opt.nuls t n = .ok x) (i : Fin n.toNat) :
    x.get i = none := by
  unfold Opt.nuls at h
  split at h
  rotate_left; · cases h
  cases h
  exact Opt.get_nulWords _ rfl i

/-- **Off `general`, `Opt.fill` writes `Opt.nuls`'s flagged zero words.** `cases t` runs before `Opt.fill` unfolds:
on a context holding the `Enc.WF` proof of the match, `cases t` hits Lean's missing `Enc.WF.match_1` splitter. -/
theorem Opt.fill_enc {t : QAtomicType} {n : USize} {x : Opt t n} (hg : t ≠ .general) (h : Opt.fill t n = .ok x) :
    x.enc = wordsFoR (Array.replicate n.toNat 0) (packOf n.toNat fun _ => true) 1 t.unsigned t.forbidden := by
  have hn : Opt.fill t n = Opt.nuls t n := by cases t <;> first | exact absurd rfl hg | rfl
  rw [hn] at h; unfold Opt.nuls at h; split at h <;> cases h; rfl

/-- **Every row of `Opt.fill t n` is `Opt.filler t`**: `Opt.nuls`'s nulls off `general`, `default` at `general`. -/
theorem Opt.fill_get {t : QAtomicType} {n : USize} {x : Opt t n} (h : Opt.fill t n = .ok x) (i : Fin n.toNat) :
    x.get i = Opt.filler t := by
  by_cases hg : t = .general
  · subst hg
    unfold Opt.fill Opt.nuls at h
    simp [QAtomicType.width] at h
  · rw [Opt.get_nulWords _ (Opt.fill_enc hg h) i, Opt.filler_ne hg]

/-- **`Vals.lift`'s answer reads as `x`**: each `Opt.ofArr` holds `some` of the `Arr`'s element (`Opt.get_ofArr`). -/
theorem Vals.lift_row {w : String} {A : Obj} {n : USize} (x : Vals A n) (y : ValsB true A n)
    (h : Vals.lift w x = .ok y) (i : Fin n.toNat) : ValsB.row y i = ValsB.row x i := by
  match A with
  | .atom _ => simp only [Vals.lift] at h; simp only [ValsB.row, ColB.get, Opt.get_ofArr h, Option.getD_some]
  | .prod a b =>
    simp only [Vals.lift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    simp only [ValsB.row, Vals.lift_row (A := a) _ _ hp i, Vals.lift_row (A := b) _ _ hq i]
  | .arr _ | .set _ | .nonEmpty _ | .vec _ _ | .bag _ =>
    obtain ⟨m, lo, hi, f⟩ := x
    simp only [Vals.lift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    -- v4.33's simp leaves `x = x` whose implicit types differ at `.implicit`; `rfl` checks at `.default`
    simp only [ValsB.row, sliceRows, ColB.get, Opt.get_ofArr ha, Opt.get_ofArr hc, Option.getD_some]; rfl
  | .sum _ _ => simp only [Vals.lift, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .one => rfl
  | .fix _ =>
    obtain ⟨m, lo, hi, d, f⟩ := x
    simp only [Vals.lift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    simp only [ValsB.row, sliceRows, ColB.get, Opt.get_ofArr ha, Opt.get_ofArr hc, Option.getD_some]; rfl

/-- A nullable `i64` column holding some column with no null element by element reads the same cells. -/
theorem ColB.rowsImpl_of_get {n : USize} {x : Arr .i64 n} {y : Opt .i64 n} (h : ∀ i, y.get i = some (x.get i)) :
    ColB.rowsImpl (o := true) y = ColB.rowsImpl (o := false) x := by
  rw [ColB.rowsImpl_eq, ColB.rowsImpl_eq]; congr 1; funext j
  simp only [ColB.get, h, Option.getD_some]

/-- **`Vals.lift` of a `Vals.WF` side owns every row**: no `Opt.ofArr` row is null. -/
theorem Vals.lift_wf {w : String} {A : Obj} {n : USize} (x : Vals A n) (y : ValsB true A n)
    (h : Vals.lift w x = .ok y) (hx : Vals.WF x) : ValsB.WFOn y fun _ => True := by
  have own : ∀ {t : QAtomicType} {k : USize} {a : Arr t k} {b : Opt t k} {s}, Opt.ofArr a s = .ok b →
      ColB.OwnedOn (o := true) b fun _ => True := fun hb i =>
    ⟨fun _ => by show Opt.get _ i ≠ Option.none; rw [Opt.get_ofArr hb]; simp, fun h => (h trivial).elim⟩
  have val : ∀ {k : USize} {a : Arr .i64 k} {b : Opt .i64 k} {s}, Opt.ofArr a s = .ok b → Enc.Valid k a.enc →
      Enc.Valid k b.enc := fun hb v => by unfold Opt.ofArr at hb; rw [Opt.ofEnc_enc hb]; exact v
  match A with
  | .atom _ => simp only [Vals.lift] at h; exact own h
  | .prod a b =>
    simp only [Vals.lift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    exact ⟨Vals.lift_wf (A := a) _ _ hp hx.1, Vals.lift_wf (A := b) _ _ hq hx.2⟩
  | .arr _ =>
    obtain ⟨m, lo, hi, f⟩ := x
    simp only [Vals.lift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    obtain ⟨-, -, hb, hf, vl, vh⟩ := hx
    refine ⟨own ha, own hc, fun i hp => ?_, hf, val ha vl, val hc vh⟩
    have := hb i hp
    simp only [ColB.get, Opt.get_ofArr ha, Opt.get_ofArr hc, Option.getD_some] at this ⊢
    exact this
  | .set _ | .nonEmpty _ | .vec _ _ | .bag _ =>
    obtain ⟨m, lo, hi, f⟩ := x
    simp only [Vals.lift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    obtain ⟨-, -, hb, hf, hs, vl, vh⟩ := hx
    refine ⟨own ha, own hc, fun i hp => ?_, hf, fun i hp => ?_, val ha vl, val hc vh⟩
    · have := hb i hp
      simp only [ColB.get, Opt.get_ofArr ha, Opt.get_ofArr hc, Option.getD_some] at this ⊢
      exact this
    · have := hs i hp
      simp only [sliceRows, ColB.get, Opt.get_ofArr ha, Opt.get_ofArr hc, Option.getD_some] at this ⊢
      exact this
  | .sum _ _ => simp only [Vals.lift, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hx
  | .one => trivial
  | .fix _ =>
    obtain ⟨m, lo, hi, d, f⟩ := x
    simp only [Vals.lift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    obtain ⟨-, -, hb, hf, ht, hd, vl, vh⟩ := hx
    refine ⟨own ha, own hc, fun i hp => ?_, hf, fun i hp => ?_, fun i hp => ?_, val ha vl, val hc vh⟩
    · have := hb i hp
      simp only [ColB.get, Opt.get_ofArr ha, Opt.get_ofArr hc, Option.getD_some] at this ⊢
      exact this
    · have := ht i hp
      simp only [sliceRows, ColB.get, Opt.get_ofArr ha, Opt.get_ofArr hc, Option.getD_some] at this ⊢
      exact this
    · rw [ColB.rowsImpl_of_get (Opt.get_ofArr ha), ColB.rowsImpl_of_get (Opt.get_ofArr hc)]
      exact hd i hp

/-- **`Vals.unlift`'s answer reads as `x`**: each `Opt.toArr` keeps the encoding (`Opt.toArr_enc`). -/
theorem Vals.unlift_row {w : String} {A : Obj} {n : USize} (x : ValsB true A n) (u : Vals A n)
    (h : Vals.unlift w x = .ok u) (i : Fin n.toNat) : ValsB.row x i = ValsB.row u i := by
  match A with
  | .atom _ =>
    simp only [Vals.unlift] at h
    simp only [ValsB.row, ColB.get, Opt.get_of_enc (Opt.toArr_enc h).symm, Option.getD_some]
  | .prod a b =>
    simp only [Vals.unlift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    simp only [ValsB.row, Vals.unlift_row (A := a) _ _ hp i, Vals.unlift_row (A := b) _ _ hq i]
  | .arr _ | .set _ | .nonEmpty _ | .vec _ _ | .fix _ | .bag _ =>
    simp only [Vals.unlift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    simp only [ValsB.row, sliceRows, ColB.get, Opt.get_of_enc (Opt.toArr_enc ha).symm,
      Opt.get_of_enc (Opt.toArr_enc hc).symm, Option.getD_some]; rfl
  | .sum _ _ => simp only [Vals.unlift, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .one => rfl

/-- **What `Vals.unlift` answers from a column owning every row is `Vals.WF`**. -/
theorem Vals.wf_of_unlift {w : String} {A : Obj} {n : USize} (x : ValsB true A n) (u : Vals A n)
    (h : Vals.unlift w x = .ok u) (hx : ValsB.WFOn x fun _ => True) : Vals.WF u := by
  have val : ∀ {k : USize} {a : Opt .i64 k} {b : Arr .i64 k} {s}, a.toArr s = .ok b → Enc.Valid k a.enc →
      Enc.Valid k b.enc := fun hb v => by rw [Opt.toArr_enc hb]; exact v
  match A with
  | .atom _ => trivial
  | .one => trivial
  | .prod a b =>
    simp only [Vals.unlift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    exact ⟨Vals.wf_of_unlift (A := a) _ _ hp hx.1, Vals.wf_of_unlift (A := b) _ _ hq hx.2⟩
  | .arr _ =>
    obtain ⟨m, lo, hi, f⟩ := x
    simp only [Vals.unlift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    obtain ⟨-, -, hb, hf, vl, vh⟩ := hx
    refine ⟨trivial, trivial, fun i hp => ?_, hf, val ha vl, val hc vh⟩
    have := hb i hp
    simp only [ColB.get, Opt.get_of_enc (Opt.toArr_enc ha).symm, Opt.get_of_enc (Opt.toArr_enc hc).symm,
      Option.getD_some] at this ⊢
    exact this
  | .set _ | .nonEmpty _ | .vec _ _ | .bag _ =>
    obtain ⟨m, lo, hi, f⟩ := x
    simp only [Vals.unlift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    obtain ⟨-, -, hb, hf, hs, vl, vh⟩ := hx
    refine ⟨trivial, trivial, fun i hp => ?_, hf, fun i hp => ?_, val ha vl, val hc vh⟩
    · have := hb i hp
      simp only [ColB.get, Opt.get_of_enc (Opt.toArr_enc ha).symm, Opt.get_of_enc (Opt.toArr_enc hc).symm,
        Option.getD_some] at this ⊢
      exact this
    · have := hs i hp
      simp only [sliceRows, ColB.get, Opt.get_of_enc (Opt.toArr_enc ha).symm, Opt.get_of_enc (Opt.toArr_enc hc).symm,
        Option.getD_some] at this ⊢
      exact this
  | .sum _ _ => simp only [Vals.unlift, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hx
  | .fix _ =>
    obtain ⟨m, lo, hi, d, f⟩ := x
    simp only [Vals.unlift, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i a ha; split at h; · cases h
    rename_i c hc; cases h
    obtain ⟨-, -, hb, hf, ht, hd, vl, vh⟩ := hx
    refine ⟨trivial, trivial, fun i hp => ?_, hf, fun i hp => ?_, fun i hp => ?_, val ha vl, val hc vh⟩
    · have := hb i hp
      simp only [ColB.get, Opt.get_of_enc (Opt.toArr_enc ha).symm, Opt.get_of_enc (Opt.toArr_enc hc).symm,
        Option.getD_some] at this ⊢
      exact this
    · have := ht i hp
      simp only [sliceRows, ColB.get, Opt.get_of_enc (Opt.toArr_enc ha).symm, Opt.get_of_enc (Opt.toArr_enc hc).symm,
        Option.getD_some] at this ⊢
      exact this
    · have := hd i hp
      rwa [ColB.rowsImpl_of_get (Opt.get_of_enc (Opt.toArr_enc ha).symm),
        ColB.rowsImpl_of_get (Opt.get_of_enc (Opt.toArr_enc hc).symm)] at this

/-- `Arr.zeros` is in the writers' layout: a `colMap` answer (`colMap_valid`). -/
theorem Arr.zeros_valid {t : QAtomicType} {n : USize} {x : Arr t n} (h : Arr.zeros t n = .ok x) : Enc.Valid n x.enc :=
  colMap_valid (colArr_ok h)

/-- `Opt.fill` is in the writers' layout: `wordsFoR`'s answer (`wordsFoR_nul`). -/
theorem Opt.fill_valid {t : QAtomicType} {n : USize} {x : Opt t n} (h : Opt.fill t n = .ok x) : Enc.Valid n x.enc := by
  unfold Opt.fill Opt.nuls at h; split at h
  · cases h; exact (wordsFoR_nul (a := t) _ _ (by simp)).1
  · cases h

/-- **`Opt.fill` owns no row**: every row the filler (`Opt.fill_get`). -/
theorem Opt.fill_owned {t : QAtomicType} {n : USize} {x : Opt t n} (h : Opt.fill t n = .ok x) :
    ColB.OwnedOn (o := true) x fun _ => False := fun i => ⟨fun h => h.elim, fun _ => Opt.fill_get h i⟩

/-- **`sumNilOf` owns no row**: the band's nulls (`Opt.nuls_get`), or the tag `false` over summands owning none. -/
theorem sumNilOf_wf {va vb : USize → Type} {bd : Option QAtomicType} {n : USize} {zl : Except String (va n)}
    {zr : Except String (vb n)} {s : SumCols va vb n bd} {wx : va n → (Fin n.toNat → Prop) → Prop}
    {wy : vb n → (Fin n.toNat → Prop) → Prop} (h : sumNilOf bd n zl zr = .ok s)
    (hl : ∀ x, zl = .ok x → wx x fun _ => False) (hr : ∀ y, zr = .ok y → wy y fun _ => False)
    (cx : ∀ x {P Q : Fin n.toNat → Prop}, (∀ i, P i ↔ Q i) → (wx x P ↔ wx x Q))
    (cy : ∀ y {P Q : Fin n.toNat → Prop}, (∀ i, P i ↔ Q i) → (wy y P ↔ wy y Q)) :
    sumWFOf wx wy (fun _ => False) (scView bd s) := by
  cases bd with
  | some t => exact fun i _ => Opt.nuls_get h i
  | none =>
    simp only [sumNilOf, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨tg, htg, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨p, hp, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨q, hq, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨fun i _ => tagCol_get htg i, (cx _ fun i => iff_of_false id fun h => h.1).1 (hl _ hp),
      (cy _ fun i => iff_of_false id fun h => h.1).1 (hr _ hq)⟩

mutual
/-- **A side of no rows is `Vals.WF`**: an `arr` or `fix F` side of it has no cell. -/
theorem Vals.none_wf : (A : Obj) → {x : Vals A 0} → Vals.none A = .ok x → Vals.WF x
  | .atom _, _, _ => trivial
  | .one, _, _ => trivial
  | .fix F, x, h => by
    simp only [Vals.none, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨l, hl, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨u, hu, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨d, -, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨f, hf, h⟩ := h
    cases h
    exact ⟨trivial, trivial, fun i _ => absurd i.2 (by simp), Lang.PF.none_wf F hf, fun i _ => absurd i.2 (by simp),
      fun i _ => absurd i.2 (by simp), Arr.zeros_valid hl, Arr.zeros_valid hu⟩
  | .prod a b, x, h => by
    simp only [Vals.none, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    exact ⟨Vals.none_wf a hp, Vals.none_wf b hq⟩
  | .arr b, x, h => by
    simp only [Vals.none, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨l, hl, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨u, hu, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨f, hf, h⟩ := h
    cases h
    exact ⟨trivial, trivial, fun i _ => absurd i.2 (by simp), Vals.none_wf b hf, Arr.zeros_valid hl, Arr.zeros_valid hu⟩
  | .set b, x, h | .bag b, x, h => by
    simp only [Vals.none, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨l, hl, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨u, hu, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨f, hf, h⟩ := h
    cases h
    exact ⟨trivial, trivial, fun i _ => absurd i.2 (by simp), Vals.none_wf b hf, fun i _ => absurd i.2 (by simp),
      Arr.zeros_valid hl, Arr.zeros_valid hu⟩
  | .vec _ b, x, h => by
    simp only [Vals.none, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨l, hl, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨u, hu, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨f, hf, h⟩ := h
    cases h
    exact ⟨trivial, trivial, fun i _ => absurd i.2 (by simp), Vals.none_wf b hf, fun i _ => absurd i.2 (by simp),
      Arr.zeros_valid hl, Arr.zeros_valid hu⟩
  | .nonEmpty b, x, h => by
    simp only [Vals.none, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    split at h; · cases h
    rename_i hw
    split at h; · cases h
    rename_i z hz; cases h
    exact ⟨trivial, trivial, fun i _ => absurd i.2 (by simp), Vals.cellsOk_wf (ValsB.cellsOkK_ok hw),
      fun i _ => absurd i.2 (by simp), Arr.zeros_valid hz, Arr.zeros_valid hz⟩
  | .sum a b, x, h => by
    unfold Vals.none at h
    split at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      split at h; · cases h
      cases h
      simp only [Vals.WF, ValsB.WFOn, ValsB.view_ofOpt]
      exact fun i hp => (hp trivial).elim
    · simp only [bind, Except.bind, pure, Except.pure] at h
      split at h; · cases h
      split at h; · cases h
      rename_i p hp; split at h; · cases h
      rename_i p' hp'; split at h; · cases h
      rename_i q hq; split at h; · cases h
      rename_i q' hq'; cases h
      simp only [Vals.WF, ValsB.WFOn, ValsB.view_ofGen]
      refine ⟨fun i hp => (hp trivial).elim, ?_, ?_⟩
      · exact (ValsB.WFOn_congr _ fun i => absurd i.2 (by simp)).1 (Vals.lift_wf _ _ hp' (Vals.none_wf a hp))
      · exact (ValsB.WFOn_congr _ fun i => absurd i.2 (by simp)).1 (Vals.lift_wf _ _ hq' (Vals.none_wf b hq))

/-- **The columns of no shape row own every row**: `Vals.none_wf` per constant, `sumNilOf_wf` per sum. -/
theorem Lang.PF.none_wf : {b : Bool} → (F : Lang.PF Obj b) → {x : Lang.PF.Cols false F 0} → Lang.PF.none F = .ok x →
    Lang.PF.WFOn x fun _ => True
  | _, .one, _, _ => trivial
  | _, .X _, _, _ => trivial
  | _, .const A, _, h => Vals.none_wf A h
  | _, .prod f g _, x, h => by
    simp only [Lang.PF.none, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    exact ⟨Lang.PF.none_wf f hp, Lang.PF.none_wf g hq⟩
  | _, .sum f g _, x, h => by
    refine (Lang.PF.WFOn_congr x (P := fun _ => False) fun i => absurd i.2 (by simp)).1 ?_
    simp only [Lang.PF.none] at h; simp only [Lang.PF.WFOn]
    exact sumNilOf_wf h (fun _ hz => Lang.PF.zeros_ok f 0 hz) (fun _ hz => Lang.PF.zeros_ok g 0 hz)
      (fun x _ _ => Lang.PF.WFOn_congr x) (fun y _ _ => Lang.PF.WFOn_congr y)

/-- **`Vals.zeros A n` owns no row**: every leaf the filler (`Opt.fill_owned`), a band column's nulls (`Opt.nuls_get`),
an `arr` side's payload `Vals.none`, a sum's tag `false` over two such summands. By `induction`, not a match with `h`
as a discriminant: that match's compilation reduces `Opt.fill`'s `Enc.WF` decision and hits Lean's missing splitter. -/
theorem Vals.zeros_ok (A : Obj) (n : USize) (x : ValsB true A n) (h : Vals.zeros A n = .ok x) :
    ValsB.WFOn x fun _ => False := by
  match A with
  | .atom t => simp only [Vals.zeros] at h; exact Opt.fill_owned h
  | .one => trivial
  | .fix F =>
    simp only [Vals.zeros, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i lo hlo; split at h; · cases h
    rename_i hi hhi; split at h; · cases h
    split at h; · cases h
    rename_i f hf; cases h; cases hhi
    exact ⟨Opt.fill_owned hlo, Opt.fill_owned hlo, fun _ h => h.elim, Lang.PF.none_wf F hf, fun _ h => h.elim,
      fun _ h => h.elim, Opt.fill_valid hlo, Opt.fill_valid hlo⟩
  | .prod a b =>
    simp only [Vals.zeros, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    exact ⟨Vals.zeros_ok a _ _ hp, Vals.zeros_ok b _ _ hq⟩
  | .arr b =>
    simp only [Vals.zeros, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i lo hlo; split at h; · cases h
    -- the second `Opt.fill .i64 n` splits as the first: `hhi : .ok lo = .ok hi`
    rename_i hi hhi; split at h; · cases h
    rename_i f hf; cases h; cases hhi
    exact ⟨Opt.fill_owned hlo, Opt.fill_owned hlo, fun _ h => h.elim, Vals.none_wf b hf, Opt.fill_valid hlo,
      Opt.fill_valid hlo⟩
  | .set b | .bag b =>
    simp only [Vals.zeros, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i lo hlo; split at h; · cases h
    -- the second `Opt.fill .i64 n` splits as the first: `hhi : .ok lo = .ok hi`
    rename_i hi hhi; split at h; · cases h
    rename_i f hf; cases h; cases hhi
    exact ⟨Opt.fill_owned hlo, Opt.fill_owned hlo, fun _ h => h.elim, Vals.none_wf b hf, fun _ h => h.elim,
      Opt.fill_valid hlo, Opt.fill_valid hlo⟩
  | .vec _ b =>
    simp only [Vals.zeros, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i lo hlo; split at h; · cases h
    rename_i hi hhi; split at h; · cases h
    rename_i f hf; cases h; cases hhi
    exact ⟨Opt.fill_owned hlo, Opt.fill_owned hlo, fun _ h => h.elim, Vals.none_wf b hf, fun _ h => h.elim,
      Opt.fill_valid hlo, Opt.fill_valid hlo⟩
  | .nonEmpty b =>
    simp only [Vals.zeros, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    split at h; · cases h
    rename_i hw
    split at h; · cases h
    rename_i lo hlo; cases h
    exact ⟨Opt.fill_owned hlo, Opt.fill_owned hlo, fun _ h => h.elim, Vals.cellsOk_wf (ValsB.cellsOkK_ok hw),
      fun _ h => h.elim, Opt.fill_valid hlo, Opt.fill_valid hlo⟩
  | .sum a b =>
    unfold Vals.zeros at h
    split at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      split at h; · cases h
      rename_i z hz; cases h
      simp only [ValsB.WFOn, ValsB.view_ofOpt]
      exact fun i _ => Opt.nuls_get hz i
    · simp only [bind, Except.bind, pure, Except.pure] at h
      split at h; · cases h
      rename_i tg htg; split at h; · cases h
      rename_i p hp; split at h; · cases h
      rename_i q hq; cases h
      simp only [ValsB.WFOn, ValsB.view_ofGen]
      exact ⟨fun i _ => tagCol_get htg i, (ValsB.WFOn_congr _ fun i => iff_of_false id fun h => h.1).1
        (Vals.zeros_ok a _ _ hp), (ValsB.WFOn_congr _ fun i => iff_of_false id fun h => h.1).1 (Vals.zeros_ok b _ _ hq)⟩

/-- **`Lang.PF.zeros F n` owns no row**: `Vals.zeros_ok` per constant, `sumNilOf_wf` per sum. -/
theorem Lang.PF.zeros_ok : {b : Bool} → (F : Lang.PF Obj b) → (n : USize) → {x : Lang.PF.Cols true F n} →
    Lang.PF.zeros F n = .ok x → Lang.PF.WFOn x fun _ => False
  | _, .one, _, _, _ => trivial
  | _, .X _, _, _, _ => trivial
  | _, .const A, n, _, h => Vals.zeros_ok A n _ h
  | _, .prod f g _, n, x, h => by
    simp only [Lang.PF.zeros, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p hp; split at h; · cases h
    rename_i q hq; cases h
    exact ⟨Lang.PF.zeros_ok f n hp, Lang.PF.zeros_ok g n hq⟩
  | _, .sum f g _, n, x, h => by
    simp only [Lang.PF.zeros] at h; simp only [Lang.PF.WFOn]
    exact sumNilOf_wf h (fun _ hz => Lang.PF.zeros_ok f n hz) (fun _ hz => Lang.PF.zeros_ok g n hz)
      (fun x _ _ => Lang.PF.WFOn_congr x) (fun y _ _ => Lang.PF.WFOn_congr y)
end

/-- **`ValsB.ofGen` is `Vals.WF`** on summands owning the rows their tag names. -/
theorem Vals.ofGen_wf {a b : Obj} {n : USize} {h : Obj.band a b = Option.none} {tag : Arr .u1 n} {x : ValsB true a n}
    {y : ValsB true b n} (hx : ValsB.WFOn x fun i => tag.get i = false) (hy : ValsB.WFOn y fun i => tag.get i = true) :
    Vals.WF (ValsB.ofGen (o := false) h tag x y) := by
  simp only [Vals.WF, ValsB.WFOn, ValsB.view_ofGen]
  exact ⟨fun i hp => (hp trivial).elim, (ValsB.WFOn_congr x fun i => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩).1 hx,
    (ValsB.WFOn_congr y fun i => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩).1 hy⟩

/-- **The summands of `inl`/`inr`'s dense sum**: `Vals.lift` of a `Vals.WF` side owns the rows of tag `s`, which are all
of them (`tagCol_get`); `Vals.zeros` owns none, which are the rows of tag `!s`. -/
theorem Vals.inj_wf {A B : Obj} {n : USize} {s : Bool} {tag : Arr .u1 n} (htg : tagCol n s = .ok tag) {X : Vals A n}
    (hX : Vals.WF X) {w : String} {L : ValsB true A n} (hl : Vals.lift w X = .ok L) {z : ValsB true B n}
    (hz : Vals.zeros B n = .ok z) :
    ValsB.WFOn L (fun i => tag.get i = s) ∧ ValsB.WFOn z (fun i => tag.get i = !s) :=
  ⟨(ValsB.WFOn_congr _ fun i => iff_of_true trivial (tagCol_get htg i)).1 (Vals.lift_wf X L hl hX),
    (ValsB.WFOn_congr _ fun i => iff_of_false id (by rw [tagCol_get htg i]; cases s <;> decide)).1
      (Vals.zeros_ok B n z hz)⟩

namespace Tab
variable {A B C D I : Obj}

/-- **`𝟘` is `Tab.WF`**: both sides `Vals.none`. -/
theorem zero_wf {t : Tab A B} (h : (Tab.zero : Except String (Tab A B)) = .ok t) : t.WF := by
  simp only [Tab.zero, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i x hx; split at h; · cases h
  rename_i y hy; cases h
  exact ⟨Vals.none_wf _ hx, Vals.none_wf _ hy⟩

/-- **`dom` keeps `Tab.WF`**: `Vals.nub` of the key side, on both sides. -/
theorem dom_wf {R : Tab A B} {t : Tab A A} (h : R.dom = .ok t) (hR : R.WF) : t.WF := by
  unfold Tab.dom at h
  cases hn : Vals.nub R.key with
  | error e => simp [hn, Functor.map, Except.map] at h
  | ok y =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h; subst h
    exact ⟨Vals.nub_wf hn hR.1, Vals.nub_wf hn hR.1⟩

/-- **`ran` keeps `Tab.WF`**: `Vals.nub` of the value side, on both sides. -/
theorem ran_wf {R : Tab A B} {t : Tab B B} (h : R.ran = .ok t) (hR : R.WF) : t.WF := by
  unfold Tab.ran at h
  cases hn : Vals.nub R.val with
  | error e => simp [hn, Functor.map, Except.map] at h
  | ok y =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h; subst h
    exact ⟨Vals.nub_wf hn hR.2, Vals.nub_wf hn hR.2⟩

/-- **`idU X` is `Tab.WF`** on a `Vals.WF` `X` (`dom_wf`). -/
theorem idU_wf {n : USize} {X : Vals A n} {t : Tab A A} (h : Tab.idU X = .ok t) (hX : Vals.WF X) : t.WF :=
  dom_wf h ⟨hX, hX⟩

/-- **`R°` keeps `Tab.WF`**: the two sides swapped. -/
theorem conv_wf {R : Tab A B} {t : Tab B A} (h : R.conv = .ok t) (hR : R.WF) : t.WF :=
  by obtain rfl := Except.ok.inj h; exact ⟨hR.2, hR.1⟩

theorem outl_wf {n : USize} {X : Vals (.prod A B) n} {t : Tab (.prod A B) A} (h : Tab.outl X = .ok t)
    (hX : Vals.WF X) : t.WF := by obtain rfl := Except.ok.inj h; exact ⟨hX, hX.1⟩

theorem outr_wf {n : USize} {X : Vals (.prod A B) n} {t : Tab (.prod A B) B} (h : Tab.outr X = .ok t)
    (hX : Vals.WF X) : t.WF := by obtain rfl := Except.ok.inj h; exact ⟨hX, hX.2⟩

/-- **`tagged` keeps `Tab.WF`**: its table is the concatenation. -/
theorem tagged_wf {R S : Tab A B} {p : Tab A B × Enc} (h : R.tagged S = .ok p) (hR : R.WF) (hS : S.WF) :
    p.1.WF := by
  simp only [Tab.tagged, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i q hq
  have hn := catRows_ok hq
  split at h; · cases h
  rename_i x hx; split at h; · cases h
  rename_i y hy; okSplit
  cases h; exact ⟨Vals.concat_wf hn hx hR.1 hS.1, Vals.concat_wf hn hy hR.2 hS.2⟩

/-- **`select` keeps `Tab.WF`**: the kept groups' rows gathered from the tagged concatenation. -/
theorem select_wf {keep : USize → Enc → Enc → Except String Enc} {R S t : Tab A B} (h : select keep R S = .ok t)
    (hR : R.WF) (hS : S.WF) : t.WF := by
  simp only [Tab.select, bind, Except.bind, Functor.map, Except.map] at h
  split at h; · cases h
  rename_i p hp
  obtain ⟨C, tag⟩ := p
  have hC : Vals.WF (A := .prod A B) (C.key, C.val) := tagged_wf hp hR hS
  dsimp only at h
  okSplit
  cases h; exact Vals.gather_wf ‹_› hC

theorem inter_wf {R S t : Tab A B} (h : R.inter S = .ok t) (hR : R.WF) (hS : S.WF) : t.WF := select_wf h hR hS

theorem diff_wf {R S t : Tab A B} (h : R.diff S = .ok t) (hR : R.WF) (hS : S.WF) : t.WF := select_wf h hR hS

/-- **`diag q D` keeps `Tab.WF`** where `q` does (`inter_wf`). -/
theorem diag_wf {q : Tab A A → Except String (Tab A A)} (hq : ∀ D t, q D = .ok t → D.WF → t.WF) {D t : Tab A A}
    (h : diag q D = .ok t) (hD : D.WF) : t.WF := by
  simp only [Tab.diag, bind, Except.bind] at h
  split at h; · cases h
  exact inter_wf h (hq _ _ ‹_› hD) hD

end Tab

/-- **`Tab.ofBits` is `Tab.WF`** on `Vals.WF` sides: both gathered. -/
theorem Tab.ofBits_wf {n m : USize} {g w : USize} {o ra rc : Enc} {x : Vals A n} {y : Vals C m} {t : Tab A C}
    (h : Tab.ofBits g w o x ra y rc = .ok t) (hx : Vals.WF x) (hy : Vals.WF y) : t.WF := by
  simp only [Tab.ofBits, bind, Except.bind, pure, Except.pure] at h
  okSplit
  cases h; exact ⟨Vals.gather_wf ‹_› hx, Vals.gather_wf ‹_› hy⟩

/-- **`Vals.cross` keeps `Vals.WF`**: both sides gathered. -/
theorem Vals.cross_wf {n m : USize} {x : Vals A n} {y : Vals B m} {r : (T : USize) × Vals A T × Vals B T}
    (h : Vals.cross x y = .ok r) (hx : Vals.WF x) (hy : Vals.WF y) : Vals.WF r.2.1 ∧ Vals.WF r.2.2 := by
  simp only [Vals.cross, bind, Except.bind, pure, Except.pure] at h
  okSplit
  cases h; exact ⟨Vals.gather_wf ‹_› hx, Vals.gather_wf ‹_› hy⟩

namespace Tab

theorem cross_wf {n m : USize} {X : Vals A n} {Y : Vals B m} {t : Tab A B} (h : Tab.cross X Y = .ok t)
    (hX : Vals.WF X) (hY : Vals.WF Y) : t.WF := by
  simp only [Tab.cross, bind, Except.bind] at h
  split at h; · cases h
  rename_i r hr
  obtain rfl := Except.ok.inj h; exact (Vals.cross_wf hr hX hY)

/-- **`inl X` keeps `Tab.WF`**: `X` on both sides, a right summand of no row. -/
theorem inl_wf {n : USize} {X : Vals A n} {t : Tab A (.sum A B)} (h : Tab.inl (B := B) X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  unfold Tab.inl at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    obtain rfl := Except.ok.inj h; exact ⟨hX, by simp only [Vals.WF, ValsB.WFOn, ValsB.view_ofOpt, sumWFOf, not_true_eq_false, false_implies, implies_true]⟩
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i tg htg; split at h; · cases h
    rename_i L hl; split at h; · cases h
    rename_i z hz
    obtain rfl := Except.ok.inj h; exact ⟨hX, Vals.ofGen_wf (h := ‹_›) (Vals.inj_wf htg hX hl hz).1 (Vals.inj_wf htg hX hl hz).2⟩

theorem inr_wf {n : USize} {Y : Vals B n} {t : Tab B (.sum A B)} (h : Tab.inr (A := A) Y = .ok t)
    (hY : Vals.WF Y) : t.WF := by
  unfold Tab.inr at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    obtain rfl := Except.ok.inj h; exact ⟨hY, by
      simp only [Vals.WF, ValsB.WFOn, ValsB.view_ofOpt, sumWFOf, not_true_eq_false, false_implies, implies_true]⟩
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i tg htg; split at h; · cases h
    rename_i z hz; split at h; · cases h
    rename_i L hl
    obtain rfl := Except.ok.inj h; exact ⟨hY, Vals.ofGen_wf (h := ‹_›) (Vals.inj_wf htg hY hl hz).2 (Vals.inj_wf htg hY hl hz).1⟩

/-- **`compPairs` keeps `Tab.WF`**: `comp`, or `compFrom` within `crossMax`. -/
theorem compPairs_wf {R : Tab A B} {S : Tab B C} {t : Tab A C} (h : Tab.compPairs R S = .ok t) (hR : R.WF)
    (hS : S.WF) : t.WF := by
  simp only [Tab.compPairs, bind, Except.bind] at h
  okSplit
  all_goals first | exact comp_wf h hR hS | exact compFrom_wf h hR hS

/-- **`⟨R, S⟩` keeps `Tab.WF`**: `compPairs` of `⟨𝟙, R⟩°` and `S`, its key rebracketed. -/
theorem pair_wf {R : Tab A B} {S : Tab A C} {t : Tab A (.prod B C)} (h : R.pair S = .ok t) (hR : R.WF)
    (hS : S.WF) : t.WF := by
  simp only [Tab.pair, Functor.map, Except.map] at h
  split at h; · cases h
  rename_i T hT; cases h
  have := compPairs_wf hT ⟨⟨hR.1, hR.2⟩, hR.1⟩ hS
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- **`Rᴵ` keeps `Tab.WF`** on a `Vals.WF` `X` (`outl_wf`, `outr_wf`, `comp_wf`, `inter_wf`). -/
theorem flat_wf {n : USize} {X : Vals (.prod I A) n} {R : Tab I (.prod A B)} {t : Tab (.prod I A) B}
    (h : Tab.flat X R = .ok t) (hX : Vals.WF X) (hR : R.WF) : t.WF := by
  simp only [Tab.flat, bind, Except.bind] at h
  split at h; · cases h
  rename_i a ha; split at h; · cases h
  rename_i L hL; split at h; · cases h
  rename_i b hb; split at h; · cases h
  rename_i c hc; split at h; · cases h
  rename_i d hd; split at h; · cases h
  rename_i M hM; split at h; · cases h
  rename_i P hP; split at h; · cases h
  rename_i e he
  have hRv : Vals.WF R.val := hR.2
  have wL := comp_wf hL (outl_wf ha hX) hR
  have wM := comp_wf hM (outr_wf hb hX) (conv_wf hd (outl_wf hc hRv))
  exact comp_wf h (inter_wf hP wL wM) (outr_wf he hRv)

end Tab

/-- **CROSS's index columns**: `T = n · m` rows, row `t` reading `t / m` and `t % m`. -/
theorem crossIx_ok {n m T : USize} {iR iS : Enc} (h : crossIx n m = .ok (T, iR, iS)) :
    T.toNat = n.toNat * m.toNat ∧ ∀ t < T.toNat,
      ((raw .i64 T iR)[t]?.getD 0).toNat = t / m.toNat ∧ ((raw .i64 T iS)[t]?.getD 0).toNat = t % m.toNat := by
  unfold crossIx at h
  by_cases hb : 2 ^ 63 ≤ n.toNat * m.toNat + m.toNat ∨ USize.size ≤ n.toNat * m.toNat
  · rw [if_pos hb] at h; simp [bind, Except.bind] at h
  simp only [hb, if_false, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i d hd
  split at h; · cases h
  rename_i e he
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hT : (n.toNat * m.toNat).toUSize.toNat = n.toNat * m.toNat := USize.toNat_ofNat_of_lt' (by omega)
  refine ⟨hT, fun t ht => ?_⟩
  rw [hT] at ht
  have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
  have hmU : m.toUInt64 = m.toNat.toUInt64 := UInt64.toNat_inj.mp (by simp)
  have hp : (raw .i64 (n.toNat * m.toNat).toUSize (.pos : Enc))[t]?.getD 0 = t.toUInt64 := raw_pos_word (by omega)
  have e1 := (colMap_post hd).2 t (by omega)
  have e2 := (colMap_post he).2 t (by omega)
  rw [hp, hmU, eval_rdiv_nat (by omega) (by omega) hm0, Except.ok.injEq] at e1
  rw [hp, hmU, eval_rmod_nat (by omega) (by omega) hm0, Except.ok.injEq] at e2
  rw [← e1, ← e2, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := Nat.div_le_self t m.toNat; omega),
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := Nat.mod_lt t hm0; omega)]
  exact ⟨rfl, rfl⟩

/-- **CROSS holds every pair of rows**: a row of the answer is a row of `x` beside a row of `y`, and each such pair
is a row. -/
theorem Vals.cross_rows {A B : Obj} {n m : USize} {x : Vals A n} {y : Vals B m}
    {r : (T : USize) × Vals A T × Vals B T} (h : Vals.cross x y = .ok r) (a : A.El) (b : B.El) :
    (∃ t, ValsB.row r.2.1 t = a ∧ ValsB.row r.2.2 t = b) ↔ (∃ i, ValsB.row x i = a) ∧ ∃ j, ValsB.row y j = b := by
  unfold Vals.cross at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  rename_i c hc
  obtain ⟨T, iR, iS⟩ := c
  split at h; · cases h
  rename_i gx hx
  split at h; · cases h
  rename_i gy hy
  cases h
  obtain ⟨hT, hw⟩ := crossIx_ok hc
  constructor
  · rintro ⟨t, ha, hb⟩
    obtain ⟨i, -, hi⟩ := ValsB.gather_row x hx t
    obtain ⟨j, -, hj⟩ := ValsB.gather_row y hy t
    exact ⟨⟨i, hi.symm.trans ha⟩, ⟨j, hj.symm.trans hb⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    have hm0 : 0 < m.toNat := by have := j.2; omega
    have hle := Nat.mul_le_mul_left m.toNat (show i.1 + 1 ≤ n.toNat by have := i.2; omega)
    have ht : m.toNat * i.1 + j.1 < T.toNat := by
      rw [hT, Nat.mul_comm n.toNat m.toNat]; rw [Nat.mul_add, Nat.mul_one] at hle; have := j.2; omega
    obtain ⟨i', e1, hi⟩ := ValsB.gather_row x hx ⟨_, ht⟩
    obtain ⟨j', e2, hj⟩ := ValsB.gather_row y hy ⟨_, ht⟩
    rw [(hw _ ht).1, Nat.mul_add_div hm0, Nat.div_eq_of_lt j.2, Nat.add_zero] at e1
    rw [(hw _ ht).2, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2] at e2
    exact ⟨⟨_, ht⟩, by rw [hi, Fin.ext e1], by rw [hj, Fin.ext e2]⟩

namespace Tab
variable {A B C D I : Obj}

/-- **`cross X Y` denotes `X × Y`**: every pair of a row of `X` and a row of `Y` (`Vals.cross_rows`). -/
theorem cross_holds {n m : USize} {X : Vals A n} {Y : Vals B m} {T : Tab A B} (h : cross X Y = .ok T) (hX : Vals.WF X)
    (hY : Vals.WF Y) (a : A.El) (b : B.El) : T.Holds a b ↔ (∃ i, X.row i = a) ∧ ∃ j, Y.row j = b := by
  unfold cross at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i r hr
  obtain ⟨T', x, y⟩ := r
  obtain rfl := Except.ok.inj h
  exact Vals.cross_rows hr a b

/-- **`Tab.zero` denotes `𝟘`** (`Tm.den` at `zero`). -/
theorem zero_holds {T : Tab A B} (h : (Tab.zero : Except String (Tab A B)) = .ok T) (a : A.El) (b : B.El) :
    T.Holds a b ↔ False := by
  unfold Tab.zero at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  cases h
  exact ⟨fun ⟨i, _⟩ => absurd i.2 (by simp), False.elim⟩

/-- **`Tab.idU X` denotes `𝟙` on the values of `X`** (`Tm.den` at `id`, `uni`: `idU X ≫ 𝟙`). -/
theorem idU_holds {n : USize} {X : Vals A n} {T : Tab A A} (h : Tab.idU X = .ok T) (hX : Vals.WF X) (a b : A.El) :
    T.Holds a b ↔ a = b ∧ ∃ i, X.row i = a := by
  rw [dom_holds h hX]
  exact ⟨fun ⟨e, _, i, h1, _⟩ => ⟨e, i, h1⟩, fun ⟨e, i, h1⟩ => ⟨e, _, i, h1, rfl⟩⟩

/-- **`Tab.top K L` denotes `K ≫ ⊤ ≫ L`**: every value of `K` beside every value of `L`. -/
theorem top_holds {n m : USize} {K : Vals A n} {L : Vals B m} {T : Tab A B} (h : Tab.top K L = .ok T) (hK : Vals.WF K)
    (hL : Vals.WF L) (a : A.El) (b : B.El) : T.Holds a b ↔ (∃ i, K.row i = a) ∧ ∃ j, L.row j = b := cross_holds h hK hL a b

/-- **`Tab.top X V.val` denotes `⊤ ≫ V` on the values of `X`** (`Tm.den` at `top`: `idU X ≫ ⊤ ≫ ⟦V⟧`), `top_holds`
with `L` the values of `V`. -/
theorem top_val_holds {n : USize} {X : Vals A n} {V : Tab B B} {T : Tab A B} (h : Tab.top X V.val = .ok T) (hX : Vals.WF X) (hV : V.WF)
    (a : A.El) (b : B.El) : T.Holds a b ↔ (∃ i, X.row i = a) ∧ (Top.top ≫ V.Holds) a b := by
  rw [top_holds h hX hV.2]
  exact and_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ⟨_, trivial, j, rfl, hj⟩, fun ⟨_, _, j, _, hj⟩ => ⟨j, hj⟩⟩

/-- **`Tab.outl X` denotes `π₁` on the pairs `X`** (`Tm.den` at `outl`: `idU X ≫ graph Prod.fst`). -/
theorem outl_holds {n : USize} {X : Vals (.prod A B) n} {T : Tab (.prod A B) A} (h : Tab.outl X = .ok T) (hX : Vals.WF X)
    (p : (Obj.prod A B).El) (a : A.El) : T.Holds p a ↔ (∃ i, X.row i = p) ∧ Core.Rel.graph Prod.fst p a := by
  obtain rfl := Except.ok.inj h
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, by subst h1 h2; rfl⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, by subst h1 h2; rfl⟩⟩

/-- **`Tab.outr X` denotes `π₂` on the pairs `X`** (`Tm.den` at `outr`: `idU X ≫ graph Prod.snd`). -/
theorem outr_holds {n : USize} {X : Vals (.prod A B) n} {T : Tab (.prod A B) B} (h : Tab.outr X = .ok T) (hX : Vals.WF X)
    (p : (Obj.prod A B).El) (b : B.El) : T.Holds p b ↔ (∃ i, X.row i = p) ∧ Core.Rel.graph Prod.snd p b := by
  obtain rfl := Except.ok.inj h
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, by subst h1 h2; rfl⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, by subst h1 h2; rfl⟩⟩

/-- **`compPairs` denotes `R ≫ S`**: `comp`, or `compFrom` of `compGroups` within `crossMax` (`compFrom_canon`). -/
theorem compPairs_holds {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : compPairs R S = .ok T) (hR : R.WF)
    (hS : S.WF) (a : A.El) (c : C.El) : T.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  unfold compPairs at h
  split at h
  · exact comp_holds h hR hS a c
  · simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨x, hx, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨k, -, h⟩ := h
    split at h; · cases h
    obtain ⟨U, hU, hUw, hH⟩ := compFrom_canon hx h hR hS
    rw [canon_holds hU hUw]; exact hH a c

/-- **`R.pair S` denotes `⟨R, S⟩`** (`Tm.den` at `pair`: `rpair`). -/
theorem pair_holds {R : Tab A B} {S : Tab A C} {T : Tab A (.prod B C)} (h : R.pair S = .ok T) (hR : R.WF)
    (hS : S.WF) (a : A.El) (q : (Obj.prod B C).El) : T.Holds a q ↔ Core.Rel.rpair R.Holds S.Holds a q := by
  unfold Tab.pair at h
  cases hc : compPairs (⟨R.n, (R.key, R.val), R.key⟩ : Tab (.prod A B) A) S with
  | error s => simp [hc, Functor.map, Except.map] at h
  | ok U =>
    simp only [hc, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨b, c⟩ := q
    have e := compPairs_holds hc ⟨⟨hR.1, hR.2⟩, hR.1⟩ hS (a, b) c
    simp only [Tab.Holds, Core.Rel.rpair, ValsB.row, Prod.mk.injEq] at e ⊢
    rw [show (∃ i, U.key.1.row i = a ∧ U.key.2.row i = b ∧ U.val.row i = c) ↔
      ∃ i, (U.key.1.row i = a ∧ U.key.2.row i = b) ∧ U.val.row i = c from by simp only [and_assoc], e]
    exact ⟨fun ⟨_, ⟨i, ⟨h1, h2⟩, h3⟩, hS⟩ => ⟨⟨i, h1, h2⟩, by subst h3; rwa [h1] at hS⟩,
      fun ⟨⟨i, h1, h2⟩, hS⟩ => ⟨a, ⟨i, ⟨h1, h2⟩, h1⟩, hS⟩⟩

/-- **`Tab.flat X R` denotes `Rᴵ` on the pairs `X`** (`Tm.den` at `flat`: `idU X ≫ flatDen ⟦R⟧`,
`flatDen T x b = T x.1 (x.2, b)`). -/
theorem flat_holds {n : USize} {X : Vals (.prod I A) n} {R : Tab I (.prod A B)} {T : Tab (.prod I A) B}
    (h : Tab.flat X R = .ok T) (hX : Vals.WF X) (hR : R.WF) (p : (Obj.prod I A).El) (b : B.El) :
    T.Holds p b ↔ (∃ i, X.row i = p) ∧ R.Holds p.1 (p.2, b) := by
  unfold Tab.flat at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i O1 hO1
  split at h; · cases h
  rename_i L hL
  split at h; · cases h
  rename_i O2 hO2
  split at h; · cases h
  rename_i O3 hO3
  split at h; · cases h
  rename_i O3c hO3c
  split at h; · cases h
  rename_i M hM
  split at h; · cases h
  rename_i J hJ
  split at h; · cases h
  rename_i O4 hO4
  have hRv : Vals.WF R.val := hR.2
  have w1 := outl_wf hO1 hX
  have wL := comp_wf hL w1 hR
  have w2 := outr_wf hO2 hX
  have w3 := conv_wf hO3c (outl_wf hO3 hRv)
  have wM := comp_wf hM w2 w3
  rw [comp_holds h (inter_wf hJ wL wM) (outr_wf hO4 hRv)]
  simp only [inter_holds hJ wL wM, comp_holds hL w1 hR, comp_holds hM w2 w3, conv_holds hO3c (outl_wf hO3 hRv), outl_holds hO1 hX,
    outr_holds hO2 hX, outl_holds hO3 hRv, outr_holds hO4 hRv, Core.Rel.graph]
  obtain ⟨i, a⟩ := p
  constructor
  · rintro ⟨⟨a', b'⟩, ⟨⟨i', ⟨hx, rfl⟩, hR⟩, ⟨a'', ⟨-, rfl⟩, ⟨-, rfl⟩⟩⟩, ⟨-, rfl⟩⟩
    exact ⟨hx, hR⟩
  · rintro ⟨hx, hR⟩
    have hy : ∃ j, R.val.row j = (a, b) := let ⟨j, _, hj⟩ := hR; ⟨j, hj⟩
    exact ⟨(a, b), ⟨⟨i, ⟨hx, rfl⟩, hR⟩, ⟨a, ⟨hx, rfl⟩, ⟨hy, rfl⟩⟩⟩, ⟨hy, rfl⟩⟩


/-- **Every row of `Vals.optInr h Y` is `inr` of `Y`'s row**, the band column's element read as `a + b`. -/
theorem Vals.optInr_get {a b : Obj} {t : QAtomicType} {n : USize} (h : Obj.band a b = some t) (Y : Vals b n)
    {z : Opt t n} (hz : Vals.optInr h Y = .ok z) (i : Fin n.toNat) :
    Obj.optEl h (z.get i) = .inr (ValsB.row Y i) := by
  obtain ⟨rfl, rfl⟩ := Obj.band_some h
  unfold Vals.optInr at hz; unfold Obj.optEl
  generalize Obj.band_some h = p at hz ⊢; obtain ⟨p1, p2⟩ := p
  simp only [Opt.get_ofArr hz]; rfl

/-- The table `⟨n, X, V⟩` of rows `inl` of `X`'s rows denotes `inl` on `X`. -/
private theorem holds_inl_of_row {n : USize} {X : Vals A n} {V : Vals (.sum A B) n}
    (hrow : ∀ k, ValsB.row V k = .inl (X.row k)) (a : A.El) (s : (Obj.sum A B).El) :
    Tab.Holds (⟨n, X, V⟩ : Tab A (.sum A B)) a s ↔ (∃ i, X.row i = a) ∧ Core.Rel.inl a s := by
  simp only [Tab.Holds, hrow, Core.Rel.inl, Core.Rel.graph]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, by rw [← h2, h1]⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, by rw [h2, h1]⟩⟩

private theorem holds_inr_of_row {n : USize} {Y : Vals B n} {V : Vals (.sum A B) n}
    (hrow : ∀ k, ValsB.row V k = .inr (Y.row k)) (b : B.El) (s : (Obj.sum A B).El) :
    Tab.Holds (⟨n, Y, V⟩ : Tab B (.sum A B)) b s ↔ (∃ i, Y.row i = b) ∧ Core.Rel.inr b s := by
  simp only [Tab.Holds, hrow, Core.Rel.inr, Core.Rel.graph]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, by rw [← h2, h1]⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, by rw [h2, h1]⟩⟩

/-- `not` of a boolean column holds `1` exactly at its `false` rows. -/
theorem Arr.not_mask {n : USize} {tag : Arr .u1 n} {b : Enc} (hbm : colMap .not n tag.enc tag.enc = .ok b)
    (i : Fin n.toNat) : (Enc.raw .i64 n b)[i.1]?.getD 0 = if (!tag.get i) = true then 1 else 0 := by
  obtain ⟨-, -, -, hr⟩ := colMap_raw hbm
  obtain ⟨a, ha, he⟩ := Arr.get_u1 tag i
  have := hr i.1 i.2
  rw [ha] at this
  simp only [Option.getD_some, Op.eval, Except.ok.injEq] at this
  rw [← this, he]; cases tag.get i <;> decide

/-- A boolean column holds `1` exactly at its `true` rows. -/
theorem Arr.u1_mask {n : USize} (tag : Arr .u1 n) (i : Fin n.toNat) :
    (Enc.raw .i64 n tag.enc)[i.1]?.getD 0 = if tag.get i = true then 1 else 0 := by
  obtain ⟨a, ha, he⟩ := Arr.get_u1 tag i
  rw [ha, Option.getD_some, he]

/-- **The rows `whereCol` selects, gathered from `X` and `g`**: where `b` holds `1` exactly at the rows with `p`, the
table of `X` beside `g` is `Tab.WF`, and it has the pairs `(X.row i, g.row i)` of the rows `i` with
`p i`. -/
theorem selConv_holds {S C : Obj} {n m : USize} {sel b : Enc} {w : String} {X : Vals S n} {g : ValsB true C n}
    {G : Vals S m} {g' : ValsB true C m} {u : Vals C m} {T : Tab S C} {p : Fin n.toNat → Bool}
    (hb : ∀ i : Fin n.toNat, (Enc.raw .i64 n b)[i.1]?.getD 0 = if p i then 1 else 0)
    (hw : whereCol n b = .ok (m, sel)) (hG : ValsB.gather m sel X = .ok G) (hg' : ValsB.gather m sel g = .ok g')
    (hu : Vals.unlift w g' = .ok u) (hc : (pure ⟨m, G, u⟩ : Except String (Tab S C)) = .ok T) (hX : Vals.WF X)
    (hg : ValsB.WFOn g fun i => p i = true) :
    Tab.WF (⟨m, G, u⟩ : Tab S C) ∧ ∀ s c, (T.Holds s c ↔ ∃ i, p i = true ∧ X.row i = s ∧ g.row i = c) := by
  have hb2 : ∀ i < n.toNat, (Enc.raw .i64 n b)[i]?.getD 0 < 2 := fun i hi => by
    rw [hb ⟨i, hi⟩]; split <;> decide
  have hsel := whereCol_spec hw hb2
  have hsz := whereCol_size hw
  have hp : ∀ i : Fin n.toNat, i.1 ∈ (Enc.raw .i64 m sel).toList.map UInt64.toNat ↔ p i = true := fun i => by
    rw [hsel, List.mem_filter, List.mem_range, hb i]
    cases p i <;> simp [i.2]
  -- every selected row has `p`, so `g'` owns every row and `u` is `Vals.WF`
  have hpj : ∀ (j : Fin m.toNat) (i : Fin n.toNat), ((Enc.raw .i64 m sel)[j.1]?.getD 0).toNat = i.1 → p i = true :=
    fun j i hi => by
      have hj : j.1 < (Enc.raw .i64 m sel).size := by rw [hsz]; exact j.2
      refine (hp i).1 (List.mem_map.2 ⟨(Enc.raw .i64 m sel)[j.1], by simp, ?_⟩)
      rw [Array.getElem?_eq_getElem hj, Option.getD_some] at hi; exact hi
  have hgw : ValsB.WFOn g' fun _ => True := (ValsB.WFOn_congr _ fun j => ⟨fun _ => trivial, fun _ =>
    (ValsB.gather_row g hg' j).imp fun i e => ⟨e.1, hpj j i e.1⟩⟩).1 (ValsB.gather_wf hg' _ hg)
  have hur : ∀ j, ValsB.row u j = ValsB.row g' j := fun j => (Vals.unlift_row g' u hu j).symm
  have wT : Tab.WF (⟨m, G, u⟩ : Tab S C) := ⟨Vals.gather_wf hG hX, Vals.wf_of_unlift g' u hu hgw⟩
  refine ⟨wT, fun s c => ?_⟩
  obtain rfl := Except.ok.inj hc
  constructor
  · rintro ⟨j, rfl, rfl⟩
    obtain ⟨i, hi, hr⟩ := ValsB.gather_row X hG j
    obtain ⟨i', hi', hr'⟩ := ValsB.gather_row g hg' j
    obtain rfl : i' = i := Fin.ext (hi'.symm.trans hi)
    exact ⟨i', hpj j i' hi', hr.symm, by rw [hur, hr']⟩
  · rintro ⟨i, hpi, rfl, rfl⟩
    obtain ⟨w, hw', hwi⟩ := List.mem_map.1 ((hp i).2 hpi)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw'
    have hj' : j < (Enc.raw .i64 m sel).size := by simpa using hj
    have hjM : j < m.toNat := by rw [← hsz]; exact hj'
    simp only [Array.getElem_toList] at hwi
    obtain ⟨i2, hi2, hr⟩ := ValsB.gather_row X hG ⟨j, hjM⟩
    obtain ⟨i3, hi3, hr3⟩ := ValsB.gather_row g hg' ⟨j, hjM⟩
    have e2 : i2 = i := Fin.ext (by rw [← hi2]; simp only [Array.getElem?_eq_getElem hj', Option.getD_some, hwi])
    have e3 : i3 = i := Fin.ext (by rw [← hi3]; simp only [Array.getElem?_eq_getElem hj', Option.getD_some, hwi])
    subst e2; subst e3
    exact ⟨⟨j, hjM⟩, hr, (hur _).trans hr3⟩

/-- **`Tab.inl X` denotes `inl` on the values `X`** (`idU X ≫ Core.Rel.inl`, the injection `junc` is defined by). -/
theorem inl_holds {n : USize} {X : Vals A n} {T : Tab A (.sum A B)} (h : Tab.inl X = .ok T) (hX : Vals.WF X)
    (a : A.El) (s : (Obj.sum A B).El) : T.Holds a s ↔ (∃ i, X.row i = a) ∧ Core.Rel.inl a s := by
  unfold Tab.inl at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i z hz
    obtain rfl := Except.ok.inj h
    refine holds_inl_of_row (fun k => ?_) a s
    obtain ⟨rfl, rfl⟩ := Obj.band_some ht
    simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf, Opt.nuls_get hz k]
    unfold Obj.optEl; generalize Obj.band_some ht = p; obtain ⟨p1, p2⟩ := p; rfl
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i tg htg
    split at h; · cases h
    rename_i L hl
    split at h; · cases h
    rename_i y hy
    obtain rfl := Except.ok.inj h
    refine holds_inl_of_row (fun k => ?_) a s
    simp only [ValsB.row, ValsB.view_ofGen, sumRowOf, tagCol_get htg k, Bool.false_eq_true, if_false,
      Vals.lift_row _ _ hl]
    all_goals first | rfl | assumption

/-- **`Tab.inr Y` denotes `inr` on the values `Y`** (`idU Y ≫ Core.Rel.inr`). -/
theorem inr_holds {n : USize} {Y : Vals B n} {T : Tab B (.sum A B)} (h : Tab.inr Y = .ok T) (hY : Vals.WF Y)
    (b : B.El) (s : (Obj.sum A B).El) : T.Holds b s ↔ (∃ i, Y.row i = b) ∧ Core.Rel.inr b s := by
  unfold Tab.inr at h
  split at h
  · rename_i t ht
    simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i z hz
    obtain rfl := Except.ok.inj h
    refine holds_inr_of_row (fun k => ?_) b s
    simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf]
    exact Vals.optInr_get ht Y hz k
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i tg htg
    split at h; · cases h
    rename_i x hx
    split at h; · cases h
    rename_i L hl
    obtain rfl := Except.ok.inj h
    refine holds_inr_of_row (fun k => ?_) b s
    simp only [ValsB.row, ValsB.view_ofGen, sumRowOf, tagCol_get htg k, if_true, Vals.lift_row _ _ hl]
    all_goals first | rfl | assumption

/-- **`Tab.inlConv X` denotes `inl°` on the values `X`** (`idU X ≫ Core.Rel.inl°`): a sum value of `X` beside its
left summand, where it has one. -/
theorem inlConv_holds {n : USize} {X : Vals (.sum A B) n} {T : Tab (.sum A B) A} (h : Tab.inlConv X = .ok T)
    (hX : Vals.WF X) (s : (Obj.sum A B).El) (a : A.El) : T.Holds s a ↔ (∃ i, X.row i = s) ∧ Core.Rel.inl a s := by
  rcases hv : X.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> unfold Tab.inlConv at h <;> simp only [hv] at h
  · -- a band column: `inl`'s one null row, whose left payload is the unit `1`, which every `a` is
    obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i D hD
    split at h; · cases h
    rename_i I hI
    split at h; · cases h
    rename_i C hC
    have wI := inl_wf hI (trivial : Vals.WF (Vals.unit rfl))
    rw [comp_holds h (idU_wf hD hX) (conv_wf hC wI)]
    constructor
    · rintro ⟨s', hd, hc⟩
      obtain ⟨rfl, hs⟩ := (idU_holds hD hX _ _).1 hd
      exact ⟨hs, ((inl_holds hI trivial _ _).1 ((conv_holds hC wI _ _).1 hc)).2⟩
    · rintro ⟨⟨i, hi⟩, hs⟩
      exact ⟨s, (idU_holds hD hX _ _).2 ⟨rfl, i, hi⟩, (conv_holds hC wI _ _).2
        ((inl_holds hI trivial _ _).2 ⟨⟨⟨0, by simp⟩, rfl⟩, hs⟩)⟩
  have hXw := hX
  simp only [Vals.WF, ValsB.WFOn, hv] at hX
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i b hbm
  split at h; · cases h
  rename_i ws hws; obtain ⟨M, sel⟩ := ws
  split at h; · cases h
  rename_i G hG
  split at h; · cases h
  rename_i g hg
  split at h; · cases h
  rename_i u hu
  have hrow : ∀ i, X.row i = if tag.get i then .inr (y.row i) else .inl (x.row i) := fun i => by simp only [ValsB.row, hv, sumRowOf]
  rw [(selConv_holds (p := fun i => !tag.get i) (Arr.not_mask hbm) hws hG hg hu h hXw
    ((ValsB.WFOn_congr x fun i => by simp).1 hX.2.1)).2]
  simp only [Core.Rel.inl, Core.Rel.graph]
  constructor
  · rintro ⟨i, hp, rfl, rfl⟩
    have ht : tag.get i = false := by simpa using hp
    exact ⟨⟨i, rfl⟩, by rw [hrow, ht]; rfl⟩
  · rintro ⟨⟨i, hi⟩, hs⟩
    subst hs
    rcases ht : tag.get i with _ | _
    · refine ⟨i, by simp [ht], hi, ?_⟩
      simpa [hrow, ht] using hi
    · simp [hrow, ht] at hi

/-- **`Tab.inrConv X` denotes `inr°` on the values `X`** (`idU X ≫ Core.Rel.inr°`): the mirror of `inlConv_holds`. -/
theorem inrConv_holds {n : USize} {X : Vals (.sum A B) n} {T : Tab (.sum A B) B} (h : Tab.inrConv X = .ok T)
    (hX : Vals.WF X) (s : (Obj.sum A B).El) (b : B.El) : T.Holds s b ↔ (∃ i, X.row i = s) ∧ Core.Rel.inr b s := by
  rcases hv : X.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> unfold Tab.inrConv at h <;> simp only [hv] at h
  · -- a band column: the rows `kscan .null`, `not` and `whereCol` keep are the non-null ones (`Opt.isNul_eq_false`)
    rename_i t
    have hXr : ∀ i, X.row i = Obj.optEl hb (x.get i) := fun i => by simp only [ValsB.row, hv, sumRowOf]
    obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    -- `inrConvBand`'s own `obtain ⟨rfl, rfl⟩` is a cast by `rfl` proofs at `.one`, `.atom t`: its body, by `rfl`
    replace h : (do
        let Fb ← kscan .null false t .u1 n none [(n, x.enc)] [] [(.not, 0)]
        let Ms ← whereCol n Fb.1
        let G ← ValsB.gather Ms.1 Ms.2 (ValsB.ofOpt hb x)
        let yo ← Opt.gather Ms.1 Ms.2 x
        let Y ← yo.toArr "inr°"
        pure (⟨Ms.1, G, Y⟩ : Tab (.sum .one (.atom t)) (.atom t))) = .ok T := h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i Fb hFb
    split at h; · cases h
    rename_i Ms hMs; obtain ⟨M, sel⟩ := Ms
    split at h; · cases h
    rename_i G hG
    split at h; · cases h
    rename_i yo hyo
    split at h; · cases h
    rename_i Y hY
    obtain rfl := Except.ok.inj h
    obtain ⟨-, hFw⟩ := kscan_null_chain (by simp [kscanStream]) hFb
    -- the kept word is `1` exactly at a flag `0`, the flags being bits
    have hword : ∀ i < n.toNat, (Enc.raw .i64 n Fb.1)[i]?.getD 0 = if (foRNuls n x.enc)[i]?.getD 0 = 0 then 1 else 0 := by
      intro i hi
      obtain ⟨w, hw, hr⟩ := hFw i hi
      have e := foRNuls_bit n x.enc hi
      rcases hq : (foRNuls n x.enc)[i]? with _ | v
      · rw [hq] at e; cases e
      · rw [hq] at e
        simp only [Option.some.injEq, Option.getD_some] at e
        simp only [hq, chain, Op.eval, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure,
          Option.getD_some, Except.ok.injEq, ↓reduceIte] at hw hr
        subst hw
        rw [hr]; simp only [Option.getD_some]
        by_cases hv0 : v = 0
        · subst hv0; decide
        · have h1 : v = 1 := by simpa [hv0] using e
          subst h1; decide
    have hsel := whereCol_spec hMs (fun i hi => by rw [hword i hi]; split <;> decide)
    have hsz := whereCol_size hMs
    have hnul : ∀ i : Fin n.toNat, x.isNul i = false ↔ (foRNuls n x.enc)[i.1]?.getD 0 = 0 := fun i => by
      rw [Opt.isNul_eq_false, Array.getElem?_eq_getElem (by rw [foRNuls_size]; exact i.2)]; simp
    have optInr : ∀ v, Obj.optEl hb (some v) = Sum.inr v := fun v => by
      unfold Obj.optEl; generalize Obj.band_some hb = p; obtain ⟨p1, p2⟩ := p; rfl
    have optInl : Obj.optEl hb none = Sum.inl () := by
      unfold Obj.optEl; generalize Obj.band_some hb = p; obtain ⟨p1, p2⟩ := p; rfl
    have hGr : ∀ j : Fin M.toNat, ∃ i : Fin n.toNat, ((Enc.raw .i64 M sel)[j.1]?.getD 0).toNat = i.1 ∧
        ValsB.row G j = Obj.optEl hb (x.get i) ∧ ValsB.row (o := false) (A := .atom t) Y j = Y.get j ∧ x.get i = some (Y.get j) := fun j => by
      obtain ⟨i, hi, hr⟩ := ValsB.gather_row _ hG j
      obtain ⟨i', hi', hy⟩ := Opt.gather_row x hyo j
      obtain rfl : i' = i := Fin.ext (by rw [← hi', hi])
      refine ⟨i', hi, by rw [hr]; simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf], rfl, ?_⟩
      rw [← hy]; exact Opt.get_of_enc (Opt.toArr_enc hY).symm j
    simp only [Tab.Holds, Core.Rel.inr, Core.Rel.graph]
    constructor
    · rintro ⟨j, rfl, rfl⟩
      obtain ⟨i, -, hg, -, hx⟩ := hGr j
      rw [hg, hx, optInr]
      exact ⟨⟨i, by rw [hXr, hx, optInr]⟩, rfl⟩
    · rintro ⟨⟨i, rfl⟩, hs⟩
      rw [hXr] at hs
      cases hxi : x.get i with
      | none => rw [hxi, optInl] at hs; cases hs
      | some v =>
        rw [hxi, optInr] at hs; cases hs
        have hnn : x.isNul i = false := by
          cases hc : x.isNul i
          · rfl
          · simp [Opt.get_eq, hc] at hxi
        have hi0 : (Enc.raw .i64 n Fb.1)[i.1]?.getD 0 ≠ 0 := by
          rw [hword i.1 i.2, if_pos ((hnul i).1 hnn)]; decide
        have hm : i.1 ∈ (Enc.raw .i64 M sel).toList.map UInt64.toNat := by
          rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨i.2, hi0⟩
        obtain ⟨w, hw, hwi⟩ := List.mem_map.1 hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        have hj' : j < (Enc.raw .i64 M sel).size := by simpa using hj
        have hjM : j < M.toNat := by rw [← hsz]; exact hj'
        simp only [Array.getElem_toList] at hwi
        obtain ⟨i2, hi2, hg, hy, hx2⟩ := hGr ⟨j, hjM⟩
        have e2 : i2 = i := Fin.ext (by
          rw [← hi2]; simp only [Array.getElem?_eq_getElem hj', Option.getD_some, hwi])
        subst e2
        refine ⟨⟨j, hjM⟩, by rw [hXr]; exact hg, ?_⟩
        rw [hy]; rw [hxi] at hx2; exact (Option.some.inj hx2).symm
  have hXw := hX
  simp only [Vals.WF, ValsB.WFOn, hv] at hX
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i ws hws; obtain ⟨M, sel⟩ := ws
  split at h; · cases h
  rename_i G hG
  split at h; · cases h
  rename_i g hg
  split at h; · cases h
  rename_i u hu
  have hrow : ∀ i, X.row i = if tag.get i then .inr (y.row i) else .inl (x.row i) := fun i => by simp only [ValsB.row, hv, sumRowOf]
  rw [(selConv_holds (p := fun i => tag.get i) (Arr.u1_mask tag) hws hG hg hu h hXw
    ((ValsB.WFOn_congr y fun i => by simp).1 hX.2.2)).2]
  simp only [Core.Rel.inr, Core.Rel.graph]
  constructor
  · rintro ⟨i, hp, rfl, rfl⟩
    have ht : tag.get i = true := hp
    exact ⟨⟨i, rfl⟩, by rw [hrow, ht]; rfl⟩
  · rintro ⟨⟨i, hi⟩, hs⟩
    subst hs
    rcases ht : tag.get i with _ | _
    · simp [hrow, ht] at hi
    · refine ⟨i, ht, hi, ?_⟩
      simpa [hrow, ht] using hi

end Tab

/-! ## Checks on `foR` tables -/



end Rel
