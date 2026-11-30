module

public import Rel.RepCataDen

@[expose] public section

namespace Rel
open Rel.Kernel Rel.Verify Enc Rel.Rep Rel.Lang
open Rel.Lang.GenK (bind_ok)

theorem Tab.rootOf_spec {F : PF Obj true} {n : USize} {B : Obj} {X : Vals (.fix F) n} {L : Levels}
    {X₀ : Tab (.atom .i64) B} {t : Tab (.fix F) B}
    (h : Tab.rootOf X L X₀ = .ok t) (wX : Vals.WF X) (w0 : X₀.WF) :
    t.WF ∧ (n.toNat = 0 ∨ ∃ a c a', L.bounds 0 = .ok (a, c, a') ∧ c.toNat = n.toNat) ∧
      ∀ x y, t.Holds x y ↔ ∃ i : Fin n.toNat, X.row i = x ∧ X₀.Holds (keyN i.1) y := by
  obtain ⟨m, lo, hi, d, S⟩ := X
  unfold Tab.rootOf at h
  by_cases hn : n = 0
  · subst hn
    simp only [if_true] at h
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases h
    refine ⟨Tab.zero_wf hz, Or.inl rfl, fun x y => ?_⟩
    rw [Tab.zero_holds hz]
    exact ⟨False.elim, fun ⟨i, _⟩ => absurd i.2 (by simp)⟩
  · simp only [hn, if_false] at h
    obtain ⟨u0, -, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    obtain ⟨k, hk, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨u, hu, h⟩ := bind_ok h
    by_cases he : u.1 ≠ 0
    · simp [he, bind, Except.bind] at h
    simp only [if_neg he] at h
    obtain ⟨u1, -, h⟩ := bind_ok h
    obtain ⟨⟨a, c0, a'⟩, hL, h⟩ := bind_ok h
    by_cases hc : c0 ≠ n
    · simp [hc, bind, Except.bind] at h
    simp only [if_neg hc] at h
    obtain ⟨u2, -, h⟩ := bind_ok h
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨C, hC, h⟩ := bind_ok h
    have wP : Tab.WF (⟨n, ⟨m, lo, hi, d, S⟩, p⟩ : Tab (.fix F) (.atom .i64)) := ⟨wX, trivial⟩
    have wC := Tab.comp_wf hC wP w0
    refine ⟨Tab.canon_wf h wC, Or.inr ⟨a, c0, a', hL, by rw [show c0 = n by simpa using hc]⟩, fun x y => ?_⟩
    rw [Tab.canon_holds h wC, Tab.comp_holds hC wP w0]
    constructor
    · rintro ⟨b', ⟨i, hk', hv⟩, h0⟩
      subst hv
      rw [Vals.row_atom, Arr.pos_get hp] at h0
      exact ⟨i, hk', h0⟩
    · rintro ⟨i, hk', h0⟩
      exact ⟨keyN i.1, ⟨i, hk', by rw [Vals.row_atom, Arr.pos_get hp]; rfl⟩, h0⟩

theorem sumBelow_eq (f : Nat → Nat) : ∀ k a, sumBelow f k a = a + ((List.range k).map f).sum := by
  intro k
  induction k with
  | zero => intro a; simp [sumBelow]
  | succ k ih => intro a; rw [sumBelow, ih, List.range_succ]; simp; omega

/-- A passed `Tab.cataSizes` is the three size premises of `Tab.cataRounds_levels` (its sum is `CataSizes`'s, `cellWord` unfolded). -/
theorem Tab.cataSizes_ok {F : PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m}
    (h : Tab.cataSizes (F := F) (⟨m, lo, up, d, S⟩ : Vals (.fix F) n) = .ok ()) :
    n.toNat < 2 ^ 63 ∧ m.toNat < 2 ^ 63 ∧
      ((List.range n.toNat).map fun i => cellWord up i - cellWord lo i).sum < 2 ^ 63 := by
  unfold Tab.cataSizes at h
  simp only at h
  split at h
  · exact nomatch h
  · rename_i hn
    simp only [not_or, Nat.not_le] at hn
    have e := sumBelow_eq (fun i => (((ColB.rowsImpl (o := false) up)[i]?.getD 0).toInt.toNat -
      ((ColB.rowsImpl (o := false) lo)[i]?.getD 0).toInt.toNat)) n.toNat 0
    refine ⟨hn.1, hn.2.1, ?_⟩
    have := hn.2.2
    rw [e] at this
    simpa [cellWord] using this

/-- **`GenK.cata` at the cell-slice level** (FIXF-10e): a run of the emitted level-by-level cata on the well-formed cells `X` (the
chain `treeCheck`, `Tab.levels`, `Tab.cataRounds` of `cataRelStep`, `Tab.rootOf`) gives a `WF` table `t`, and every cell's
slice is one tree (`hok`), with `t.Holds x y` exactly when `x` is the value of a cell `i` whose slice folds to `y` by `H`.
Premises left: `h64` (word size), `hpl` (`F` is a type, its
place count is not bounded by the input). The link from the slice to `Obj.treeOf` (FIXF-10f) is not here. -/
theorem GenK.cata_run {F : PF Obj true} {B : Obj} {h : Rel (F.app fun _ => B) B}
    {H : Core.Rel (F.app fun _ => B).El B.El} (hH : ∀ K, K.WF → h.Reps K H) (wH : h.Wf) {n m : USize}
    {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m}
    (h64 : System.Platform.numBits = 64) (hpl : F.places < 2 ^ 63)
    {X : Vals (.fix F) n} (hX : X = ⟨m, lo, up, d, S⟩) (wX : Vals.WF X) {K : Known (.fix F) B}
    (hK : K.dom = some ⟨n, X⟩) {t : Tab (.fix F) B} (ht : (GenK.cata F B h).runE K = .ok t) :
    t.WF ∧ ∃ hok : ∀ i < n.toNat, TreeOK F.Sh.2
        (rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i)),
      ∀ x y, t.Holds x y ↔ ∃ (i : Nat) (hi : i < n.toNat), X.row ⟨i, hi⟩ = x ∧
        foldRel H ⟨rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i), hok i hi⟩ y := by
  subst hX
  simp only [GenK.cata, GenK.ofVals, Rel.Rel.runE, hK, Option.elim] at ht
  obtain ⟨u, hu, ht⟩ := bind_ok ht
  obtain ⟨u', hsz, ht⟩ := bind_ok ht
  cases u'
  obtain ⟨hn63, hm63, hs⟩ := Tab.cataSizes_ok hsz
  obtain ⟨L, hL, ht⟩ := bind_ok ht
  obtain ⟨z, hz, ht⟩ := bind_ok ht
  obtain ⟨X₀, hX₀, ht⟩ := bind_ok ht
  cases u
  have hSw := wX.2.2.2.1
  have wz := Tab.zero_wf hz
  obtain ⟨wX₀, hr⟩ := Tab.cataRounds_levels hH wH rfl rfl rfl hn63 hm63 wX hu hs hL h64 hSw hpl L.nlev (Nat.le_refl _) z X₀ hX₀ wz
  have hz0 : Rep.rep z = fun _ _ => False := funext fun k => funext fun v => propext
    ((Iff.of_eq (rep_apply z k v)).trans (Tab.zero_holds hz k v))
  rw [hz0] at hr
  obtain ⟨wt, hb, hiff⟩ := Tab.rootOf_spec ht wX wX₀
  refine ⟨wt, ?_⟩
  rcases hb with hb | ⟨a, c, a', hb0, hc0⟩
  · have hn : ∀ i < n.toNat, TreeOK F.Sh.2
        (rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i)) :=
      fun i hi => absurd hi (by omega)
    refine ⟨hn, fun x y => (hiff x y).trans ⟨fun ⟨i, _⟩ => absurd i.2 (by omega), fun ⟨i, hi, _⟩ => absurd hi (by omega)⟩⟩
  · obtain ⟨-, hall⟩ := Tab.cataRel_roots (SN := cellWord lo) (EN := cellWord up) rfl rfl rfl hn63 hm63 wX hu hs hL H hb0 hc0
    have hok : ∀ i (hi : i < n.toNat), TreeOK F.Sh.2
        (rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i)) :=
      fun i hi => (hall i hi).2.2.elim fun hk _ => hk
    have hfold : ∀ i (hi : i < n.toNat) w, cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN i) w ↔
        foldRel H ⟨rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i), hok i hi⟩ w :=
      fun i hi w => (hall i hi).2.2.elim fun _ h => h w
    refine ⟨hok, fun x y => (hiff x y).trans ?_⟩
    constructor
    · rintro ⟨i, hx, h0⟩
      refine ⟨i.1, i.2, hx, ?_⟩
      have := congrFun (congrFun hr (keyN i.1)) y
      rw [Iff.of_eq (rep_apply _ _ _)] at this
      exact (hfold i.1 i.2 y).1 (this ▸ h0)
    · rintro ⟨i, hi, hx, hf⟩
      refine ⟨⟨i, hi⟩, hx, ?_⟩
      have := congrFun (congrFun hr (keyN i)) y
      rw [Iff.of_eq (rep_apply _ _ _)] at this
      exact this ▸ (hfold i hi y).2 hf

/-- **`GenK.cata` of a `Wf` step reads back `WF`** (no meaning needed: `Tab.cataRounds_wf`, `Tab.rootOf_spec`). -/
theorem GenK.cata_wf {F : PF Obj true} {B : Obj} {h : Rel (F.app fun _ => B) B} (wH : h.Wf)
    (h64 : System.Platform.numBits = 64) (hpl : F.places < 2 ^ 63) : (GenK.cata F B h).Wf := by
  refine GenK.ofVals_wf fun n X t wX ht => ?_
  obtain ⟨m, lo, up, d, S⟩ := X
  obtain ⟨u, hu, ht⟩ := bind_ok ht
  obtain ⟨u', hsz, ht⟩ := bind_ok ht
  cases u
  cases u'
  obtain ⟨hn63, hm63, hs⟩ := Tab.cataSizes_ok hsz
  obtain ⟨L, hL, ht⟩ := bind_ok ht
  obtain ⟨z, hz, ht⟩ := bind_ok ht
  obtain ⟨X₀, hX₀, ht⟩ := bind_ok ht
  have wX₀ := Tab.cataRounds_wf wH rfl rfl rfl hn63 hm63 wX hu hs hL h64 wX.2.2.2.1 hpl L.nlev (Nat.le_refl _) z X₀ hX₀
    (Tab.zero_wf hz)
  exact (Tab.rootOf_spec ht wX wX₀).1

/-- A `fix F` row's slice (`ValsB.row`) is the `rowSlice` of the payload rows `cata_run` reads (`cellWord` the cell bounds). -/
theorem sliceRows_rowSlice {n m : USize} {F : PF Obj true} {lo up : Arr .i64 n} {S : PF.Cols false F m} (i : Fin n.toNat) :
    sliceRows (o := false) lo up i (PF.row S) =
      rowSlice (PF.rowsImpl S).toList (cellWord lo i.1) (cellWord up i.1 - cellWord lo i.1) := by
  rw [sliceRows_eq, PF.rowsImpl_eq]; rfl

/-- **`GenK.cata` represents `Y`** on every well-formed input (the sizes are `Tab.cataSizes`' guard), given the link `hlink` from a cell's
slice-level fold to `Y` at the cell's value: `Y (X.row i) y ↔ foldRel H (slice of cell i) y` (FIXF-10f, `Obj.treeOf`). -/
theorem GenK.cata_sound {F : PF Obj true} {B : Obj} {h : Rel (F.app fun _ => B) B}
    {H : Core.Rel (F.app fun _ => B).El B.El} (hH : ∀ K, K.WF → h.Reps K H) (wH : h.Wf)
    {Y : Core.Rel (Obj.fix F).El B.El} (h64 : System.Platform.numBits = 64) (hpl : F.places < 2 ^ 63)
    (hlink : ∀ {n m} {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m} {X : Vals (.fix F) n},
      X = ⟨m, lo, up, d, S⟩ → Vals.WF X →
      ∀ i (hi : i < n.toNat) hok y, foldRel H ⟨rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i), hok⟩ y ↔
        Y (X.row ⟨i, hi⟩) y) :
    ∀ K, K.WF → (GenK.cata F B h).Reps K Y := by
  intro K hK
  rw [GenK.reps_iff]
  intro t ht x y hx _ _
  cases hd : K.dom with
  | none => simp [GenK.cata, GenK.ofVals, Rel.Rel.runE, hd] at ht
  | some c =>
    obtain ⟨n, X⟩ := c
    have wX : Vals.WF X := by have h1 := hK.1; rw [hd] at h1; exact h1
    obtain ⟨m, lo, up, d, S⟩ := X
    obtain ⟨-, hok, hiff⟩ := GenK.cata_run hH wH h64 hpl rfl wX hd ht
    obtain ⟨i0, hx0⟩ := (GenK.side_some hd x).1 hx
    rw [rep_apply, hiff]
    constructor
    · rintro ⟨i, hi, hxi, hf⟩
      subst hxi
      exact (hlink rfl wX i hi _ y).1 hf
    · intro hY
      subst hx0
      exact ⟨i0.1, i0.2, rfl, (hlink rfl wX i0.1 i0.2 (hok _ i0.2) y).2 hY⟩

end Rel
