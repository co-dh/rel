module

public import Rel.RepCataFn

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
    by_cases he : 0 < u.1.toNat
    · rw [dif_pos he] at h
      rcases hA : Arr.of .i64 u.1 u.2 "cata: the empty cells" with e' | y
      · simp [hA, bind, Except.bind] at h
      · cases hr : y.read ⟨0, he⟩ <;> simp [hA, hr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    rw [dif_neg he] at h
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

/-- **The roots of either path**: `Tab.rootOf` on a `WF` state `X₀` whose row at each root key `keyN i` (`i < n`) is the
level rounds' fold `cataRel (levelStepDen S L H)` gives a `WF` table, every cell's slice one tree (`hok`), and
`t.Holds x y` exactly when `x` is the value of a cell `i` whose slice folds to `y` by `H` (`Tab.cataRel_roots`). -/
theorem Tab.cata_roots {F : PF Obj true} {B : Obj} {H : Core.Rel (F.app fun _ => B).El B.El} {n m : USize}
    {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m} {L : Levels} {X₀ : Tab (.atom .i64) B}
    {t : Tab (.fix F) B} (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    {X : Vals (.fix F) n} (hX : X = ⟨m, lo, up, d, S⟩) (wX : Vals.WF X)
    (hs : ((List.range n.toNat).map fun i => cellWord up i - cellWord lo i).sum < 2 ^ 63)
    (hL : Tab.levels X = .ok L) (wX₀ : X₀.WF)
    (hr : ∀ i < n.toNat, ∀ y, X₀.Holds (keyN i) y ↔ cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN i) y)
    (ht : Tab.rootOf X L X₀ = .ok t) :
    t.WF ∧ ∃ hok : ∀ i < n.toNat, TreeOK F.Sh.2
        (rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i)),
      ∀ x y, t.Holds x y ↔ ∃ (i : Nat) (hi : i < n.toNat), X.row ⟨i, hi⟩ = x ∧
        foldRel H ⟨rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i), hok i hi⟩ y := by
  subst hX
  obtain ⟨wt, hb, hiff⟩ := Tab.rootOf_spec ht wX wX₀
  refine ⟨wt, ?_⟩
  rcases hb with hb | ⟨a, c, a', hb0, hc0⟩
  · have hn : ∀ i < n.toNat, TreeOK F.Sh.2
        (rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i)) :=
      fun i hi => absurd hi (by omega)
    refine ⟨hn, fun x y => (hiff x y).trans ⟨fun ⟨i, _⟩ => absurd i.2 (by omega), fun ⟨i, hi, _⟩ => absurd hi (by omega)⟩⟩
  · obtain ⟨-, hall⟩ := Tab.cataRel_roots (SN := cellWord lo) (EN := cellWord up)
      rfl rfl rfl hn63 hm63 wX hs hL H hb0 hc0
    have hok : ∀ i (hi : i < n.toNat), TreeOK F.Sh.2
        (rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i)) :=
      fun i hi => (hall i hi).2.2.elim fun hk _ => hk
    have hfold : ∀ i (hi : i < n.toNat) w, cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN i) w ↔
        foldRel H ⟨rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i), hok i hi⟩ w :=
      fun i hi w => (hall i hi).2.2.elim fun _ h => h w
    refine ⟨hok, fun x y => (hiff x y).trans ⟨fun ⟨i, hx, h0⟩ => ⟨i.1, i.2, hx, (hfold i.1 i.2 y).1 ((hr i.1 i.2 y).1 h0)⟩,
      fun ⟨i, hi, hx, hf⟩ => ⟨⟨i, hi⟩, hx, (hr i hi y).2 ((hfold i hi y).2 hf)⟩⟩⟩

/-- Past the last level there is no level: its start is `L.T` (`Levels.bounds` throws). -/
theorem Levels.start_past {L : Levels} {l : Nat} (hl : L.nlev ≤ l) : L.start l = L.T.toNat := by
  unfold Levels.start
  split
  · rename_i a c a' hb
    simp [Levels.bounds, hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
  · rfl

/-- **The function path's rounds from `Tab.zero`** (`GenK.cataLevels`): the state of level `0` (`FnLevel`), given the
step `h` meets `hh` under `M`. `Tab.zero` is the state past the last level (`Levels.start_past`). -/
theorem Tab.cataFnRounds_zero {F : PF Obj true} {B : Obj} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : PF.Cols false F m} {L : Levels}
    {h : Tab (.atom .i64) (F.app fun _ => B) → Except String (Tab (.atom .i64) B)}
    {H : Core.Rel (F.app fun _ => B).El B.El} {M : Prop}
    (hh : ∀ R T, R.WF → h R = .ok T → T.WF ∧ (M → ∀ k w, T.Holds k w ↔ ∃ r, R.Holds k r ∧ H r w))
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63) {X : Vals (.fix F) n}
    (hX : X = ⟨m, lo, up, d, S⟩) (wX : Vals.WF X)
    (hs : ((List.range n.toNat).map fun i => cellWord up i - cellWord lo i).sum < 2 ^ 63)
    (hL : Tab.levels X = .ok L) (h64 : System.Platform.numBits = 64)
    (hpl : F.places + L.T.toNat < 2 ^ 63) {z X₀ : Tab (.atom .i64) B} (hz : (Tab.zero : Except String _) = .ok z)
    (hX₀ : Tab.cataRounds (Tab.cataFnStep X L h) L.nlev z = .ok X₀) : FnLevel S L H M 0 X₀ := by
  subst hX
  have hz0 : z.n = 0 := by
    simp only [Tab.zero, bind, Except.bind_eq_ok', pure, Except.pure] at hz
    obtain ⟨_, _, _, _, hz⟩ := hz
    cases hz; rfl
  have hz1 : z.n.toNat = 0 := by rw [hz0]; rfl
  refine Tab.cataFnRounds_levels hh rfl rfl rfl hn63 hm63 wX hs hL h64 wX.2.2.2.1 hpl L.nlev (Nat.le_refl _) z X₀ hX₀
    ⟨Tab.zero_wf hz, ?_, fun j => absurd j.2 (by omega), fun _ j => absurd j.2 (by omega)⟩
  rw [hz0, Levels.start_past (Nat.le_succ _), Levels.start_past (Nat.le_refl _)]; simp

/-- **`GenK.cataLevels` reads back `WF`** (no meaning needed): the relation path by `Tab.cataRounds_wf`, the function
path by `Tab.cataFnRounds_zero` at `M := False`, then `Tab.rootOf_spec`. -/
theorem GenK.cataLevels_wf {F : PF Obj true} {B : Obj} {h : Rel (F.app fun _ => B) B} (wH : h.Wf)
    (h64 : System.Platform.numBits = 64) {n : USize} {X : Vals (.fix F) n} (wX : Vals.WF X) {t : Tab (.fix F) B}
    (ht : GenK.cataLevels h X = .ok (some t)) : t.WF := by
  obtain ⟨m, lo, up, d, S⟩ := X
  unfold GenK.cataLevels at ht
  obtain ⟨u', hsz, ht⟩ := bind_ok ht
  cases u'
  obtain ⟨hn63, hm63, hs⟩ := Tab.cataSizes_ok hsz
  obtain ⟨L, hL, ht⟩ := bind_ok ht
  split at ht
  · rename_i hp
    obtain ⟨z, hz, ht⟩ := bind_ok ht
    obtain ⟨X₀, hX₀, ht⟩ := bind_ok ht
    obtain ⟨t', ht', ht⟩ := bind_ok ht
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ht; subst ht
    have wX₀ := Tab.cataRounds_wf wH rfl rfl rfl hn63 hm63 wX hs hL h64 wX.2.2.2.1 (by omega) L.nlev (Nat.le_refl _) z X₀
      hX₀ (Tab.zero_wf hz)
    exact (Tab.rootOf_spec ht' wX wX₀).1
  · split at ht
    · simp [pure, Except.pure] at ht
    · rename_i hpl
      obtain ⟨z, hz, ht⟩ := bind_ok ht
      split at ht
      · rename_i X₀ hX₀
        obtain ⟨t', ht', ht⟩ := bind_ok ht
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ht; subst ht
        obtain ⟨wX₀, -⟩ := Tab.cataFnRounds_zero (H := fun _ _ => False) (M := False)
          (fun R T wR hT => by
            obtain ⟨Y, hY, hN⟩ := bind_ok hT
            have hK : Known.WF ({ dom := some ⟨R.n, R.val⟩ } : Known (F.app fun _ => B) B) := ⟨wR.2, trivial, trivial⟩
            exact ⟨Tab.comp_wf hN wR (Rel.Wf.runE wH hK hY), False.elim⟩)
          hn63 hm63 rfl wX hs hL h64 (by omega) hz hX₀
        exact (Tab.rootOf_spec ht' wX wX₀).1
      · simp [pure, Except.pure] at ht

/-- **`GenK.cata` at the cell-slice level** (FIXF-10e, FIXF-R7): a level run (`GenK.cataLevels`) on the well-formed
cells `X` that answers a table `t` gives a `WF` table, every cell's slice is one tree (`hok`), and `t.Holds x y` exactly
when `x` is the value of a cell `i` whose slice folds to `y` by `H`. Either path reaches `Tab.cata_roots`: the relation
path by `Tab.cataRounds_levels`, the function path by `Tab.cataFnRounds_zero` (its state at level `0` is keyed by the
roots in order, `L.start 0 = 0`). `h64` is the word size; `F.places` is bounded by `places ≤ 1` or the run's guard. -/
theorem GenK.cata_run {F : PF Obj true} {B : Obj} {h : Rel (F.app fun _ => B) B}
    {H : Core.Rel (F.app fun _ => B).El B.El} (hH : ∀ K, K.WF → h.Reps K H) (wH : h.Wf) {n m : USize}
    {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m}
    (h64 : System.Platform.numBits = 64)
    {X : Vals (.fix F) n} (hX : X = ⟨m, lo, up, d, S⟩) (wX : Vals.WF X) {t : Tab (.fix F) B}
    (ht : GenK.cataLevels h X = .ok (some t)) :
    t.WF ∧ ∃ hok : ∀ i < n.toNat, TreeOK F.Sh.2
        (rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i)),
      ∀ x y, t.Holds x y ↔ ∃ (i : Nat) (hi : i < n.toNat), X.row ⟨i, hi⟩ = x ∧
        foldRel H ⟨rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i), hok i hi⟩ y := by
  subst hX
  unfold GenK.cataLevels at ht
  obtain ⟨u', hsz, ht⟩ := bind_ok ht
  cases u'
  obtain ⟨hn63, hm63, hs⟩ := Tab.cataSizes_ok hsz
  obtain ⟨L, hL, ht⟩ := bind_ok ht
  split at ht
  · rename_i hp
    obtain ⟨z, hz, ht⟩ := bind_ok ht
    obtain ⟨X₀, hX₀, ht⟩ := bind_ok ht
    obtain ⟨t', ht', ht⟩ := bind_ok ht
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ht; subst ht
    obtain ⟨wX₀, hr⟩ := Tab.cataRounds_levels hH wH rfl rfl rfl
      hn63 hm63 wX hs hL h64 wX.2.2.2.1 (by omega) L.nlev (Nat.le_refl _) z X₀ hX₀ (Tab.zero_wf hz)
    have hz0 : Rep.rep z = fun _ _ => False := funext fun k => funext fun v => propext
      ((Iff.of_eq (rep_apply z k v)).trans (Tab.zero_holds hz k v))
    rw [hz0] at hr
    refine Tab.cata_roots hn63 hm63 rfl wX hs hL wX₀ (fun i _ y => ?_) ht'
    have := congrFun (congrFun hr (keyN i)) y
    rw [Iff.of_eq (rep_apply _ _ _)] at this
    exact Iff.of_eq this
  · split at ht
    · simp [pure, Except.pure] at ht
    · rename_i hpl
      obtain ⟨z, hz, ht⟩ := bind_ok ht
      split at ht
      · rename_i X₀ hX₀
        obtain ⟨t', ht', ht⟩ := bind_ok ht
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ht; subst ht
        obtain ⟨wX₀, hn0, hk0, hv0⟩ := Tab.cataFnRounds_zero (H := H) (M := True)
          (fun R T wR hT => by
            obtain ⟨Y, hY, hN⟩ := bind_ok hT
            obtain ⟨wT, hT'⟩ := cataStep_N_holds hH wH wR hY hN
            exact ⟨wT, fun _ => hT'⟩)
          hn63 hm63 rfl wX hs hL h64 (by omega) hz hX₀
        obtain ⟨h0s, hlev, -, -⟩ := Tab.levels_trees_data rfl rfl rfl hn63 hm63 wX hs hL
        refine Tab.cata_roots hn63 hm63 rfl wX hs hL wX₀ (fun i hi y => ?_) ht'
        -- level 0 holds the roots in cell order: `X₀.n = c = n`
        have hXn : n.toNat ≤ X₀.n.toNat := by
          rcases (Tab.rootOf_spec ht' wX wX₀).2.1 with h0 | ⟨a, c, a', hb, hc⟩
          · omega
          · have := Levels.bounds_add hlev hb
            rw [hn0, Levels.start_succ hlev hb, h0s]; omega
        have hiX : i < X₀.n.toNat := by omega
        have hX64 : X₀.n.toNat < 2 ^ 64 := by have := X₀.n.toNat_lt_two_pow_numBits; rwa [h64] at this
        constructor
        · rintro ⟨j, hj, hv⟩
          rw [hk0 j] at hj
          obtain rfl : j = ⟨i, hiX⟩ := Fin.ext (keyN_inj (by omega) (by omega) hj)
          have := (hv0 trivial _ y).1 hv
          rwa [h0s, Nat.zero_add] at this
        · intro hc
          exact ⟨⟨i, hiX⟩, hk0 _, (hv0 trivial _ y).2 (by rwa [h0s, Nat.zero_add])⟩
      · simp [pure, Except.pure] at ht

/-- **`GenK.cata` of a `Wf` step reads back `WF`** where its node path `node` does (`GenK.cataLevels_wf`). -/
theorem GenK.cata_wf {F : PF Obj true} {B : Obj} {h : Rel (F.app fun _ => B) B} {node : Rel (.fix F) B} (wH : h.Wf)
    (wo : node.Wf) (h64 : System.Platform.numBits = 64) : (GenK.cata F B h node).Wf := by
  intro K hK
  cases hd : K.dom with
  | none => simp only [hd]; exact wo
  | some c =>
    obtain ⟨n, X⟩ := c
    have wX : Vals.WF X := by have h1 := hK.1; rw [hd] at h1; exact h1
    cases hrun : GenK.cataLevels h X with
    | error e => simp only [hd, hrun]; exact trivial
    | ok o => cases o with
      | none => simp only [hd, hrun]; exact wo
      | some t => simp only [hd, hrun]; exact GenK.cataLevels_wf wH h64 wX hrun

/-- A `fix F` row's slice (`ValsB.row`) is the `rowSlice` of the payload rows `cata_run` reads (`cellWord` the cell bounds). -/
theorem sliceRows_rowSlice {n m : USize} {F : PF Obj true} {lo up : Arr .i64 n} {S : PF.Cols false F m} (i : Fin n.toNat) :
    sliceRows (o := false) lo up i (PF.row S) =
      rowSlice (PF.rowsImpl S).toList (cellWord lo i.1) (cellWord up i.1 - cellWord lo i.1) := by
  rw [sliceRows_eq, PF.rowsImpl_eq]; rfl

/-- **`GenK.cata` represents `Y`** on every well-formed input where its node path `node` does, given the link `hlink`
from a cell's slice-level fold to `Y` at the cell's value: `Y (X.row i) y ↔ foldRel H (slice of cell i) y` (FIXF-10f,
`Obj.treeOf`). No bound on `F.places`: the level run checks the one it needs (FIXF-R7). -/
theorem GenK.cata_sound {F : PF Obj true} {B : Obj} {h : Rel (F.app fun _ => B) B} {node : Rel (.fix F) B}
    {H : Core.Rel (F.app fun _ => B).El B.El} (hH : ∀ K, K.WF → h.Reps K H) (wH : h.Wf)
    {Y : Core.Rel (Obj.fix F).El B.El} (h64 : System.Platform.numBits = 64) (ho : ∀ K, K.WF → node.Reps K Y)
    (hlink : ∀ {n m} {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m} {X : Vals (.fix F) n},
      X = ⟨m, lo, up, d, S⟩ → Vals.WF X →
      ∀ i (hi : i < n.toNat) hok y, foldRel H ⟨rowSlice (PF.rowsImpl S).toList (cellWord lo i) (cellWord up i - cellWord lo i), hok⟩ y ↔
        Y (X.row ⟨i, hi⟩) y) :
    ∀ K, K.WF → (GenK.cata F B h node).Reps K Y := by
  intro K hK
  simp only [GenK.cata, Rel.Rel.Reps]
  cases hd : K.dom with
  | none => exact ho K hK
  | some c =>
    obtain ⟨n, X⟩ := c
    have wX : Vals.WF X := by have h1 := hK.1; rw [hd] at h1; exact h1
    obtain ⟨m, lo, up, d, S⟩ := X
    cases hrun : GenK.cataLevels h ⟨m, lo, up, d, S⟩ with
    | error e => simp only [hrun]; exact trivial
    | ok o => cases o with
      | none => simp only [hrun]; exact ho K hK
      | some t =>
        simp only [hrun]
        intro x y hx _ _
        show t.Holds x y ↔ Y x y
        obtain ⟨-, hok, hiff⟩ := GenK.cata_run hH wH h64 rfl wX hrun
        obtain ⟨i0, hx0⟩ := (GenK.side_some hd x).1 hx
        rw [hiff]
        constructor
        · rintro ⟨i, hi, hxi, hf⟩
          subst hxi
          exact (hlink rfl wX i hi _ y).1 hf
        · intro hY
          subst hx0
          exact ⟨i0.1, i0.2, rfl, (hlink rfl wX i0.1 i0.2 (hok _ i0.2) y).2 hY⟩

end Rel
