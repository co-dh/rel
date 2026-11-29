module

public import Rel.RepTree
public import Rel.RepAlpha
public import Rel.RepMerge
public import Rel.RepSymRank

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.treeMap`'s node-row spec, above `Tab.comp`'s laws (`RepTabComp` imports `RepTree` through `RepCols`, so it cannot sit there). -/

namespace Rel
open Rel.Kernel Rel.Verify

/-- `choose` of Mathlib, for one binder. -/
theorem exists_fun {α β : Type} {Q : α → β → Prop} (h : ∀ a, ∃ b, Q a b) : ∃ f : α → β, ∀ a, Q a (f a) :=
  ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

/-- A map of the first `m` numbers into themselves that is strictly increasing is the identity. -/
theorem id_of_strictMono {m : Nat} {h : Nat → Nat} (hm : ∀ i, i < m → h i < m)
    (hs : ∀ i j, i < j → j < m → h i < h j) : ∀ i, i < m → h i = i := by
  have lo : ∀ i, i < m → i ≤ h i := by
    intro i; induction i with
    | zero => intro _; omega
    | succ i ih => intro hi; have := hs i (i + 1) (by omega) hi; have := ih (by omega); omega
  have up : ∀ d i, i + d < m → h i + d ≤ h (i + d) := by
    intro d; induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hi
      have := ih i (by omega); have := hs (i + d) (i + d + 1) (by omega) (by omega)
      have e : i + (d + 1) = i + d + 1 := rfl
      rw [e]; omega
  intro i hi
  have := up (m - 1 - i) i (by omega)
  rw [show i + (m - 1 - i) = m - 1 by omega] at this
  have := hm (m - 1) (by omega); have := lo i hi; omega

/-- **`Vals.nub` is strictly ascending in `Obj.lt`**: `nub_sorted`'s `lexLe` of two rows with different codes is `Obj.lt`
(as `Tab.canon_lt` for `canon`). -/
theorem Vals.nub_lt {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    (hx : Vals.WF x) (j j' : Fin r.1.toNat) (hjj : j.1 < j'.1) : A.lt (ValsB.row r.2 j) (ValsB.row r.2 j') := by
  obtain ⟨es, vs, p, -, -, -, -, -, hes, ha, -⟩ := Vals.nub_ok h
  obtain ⟨sel, hrow, hsel⟩ := Vals.nub_sorted h hes
  obtain ⟨cs, hcs, -⟩ := kasc_ok ha
  obtain ⟨hl, hne⟩ := hsel j j' hjj
  rw [hrow j, hrow j']
  exact ValsB.lt_of_codes x (fun _ => True) hx hes hcs (sel j) (sel j') trivial trivial (lexLe_lt _ hl hne)

/-- The `Int64` at position `i` of `Arr.pos m` is `i`. -/
theorem Arr.pos_row_toInt {m : USize} {P : Arr .i64 m} (hP : Arr.pos m = .ok P) (hm : m.toNat < 2 ^ 63)
    (i : Fin m.toNat) : (ValsB.row (o := false) (A := .long) P i).toInt = i.1 := by
  have e : ValsB.row (o := false) (A := .long) P i = P.get i := Vals.row_atom (t := .i64) P i
  rw [e, Arr.pos_get hP i]
  have h1 : i.1.toUInt64.toNat = i.1 := by have := i.2; simp [Nat.toUInt64]; omega
  have h2 : (i.1.toUInt64.toInt64).toBitVec = i.1.toUInt64.toBitVec := rfl
  rw [← Int64.toInt_toBitVec, h2, BitVec.toInt_eq_toNat_cond]
  have h3 : i.1.toUInt64.toBitVec.toNat = i.1 := h1
  have h4 := i.2
  rw [h3]; split <;> omega

/-- **Row `j` of `⟨pos, v⟩ ≫ R` is an `R`-image of row `j` of `v`**, when the result `X` has one row per position and `m`
distinct keys (`X.dom.n = m`): `canon` sorts `X` by key, so the keys are `0 … m-1` in order, and row `j` came from
position `j`. -/
theorem Tab.comp_pos_row {B C : Obj} {m : USize} {P : Arr .i64 m} {v : Vals B m} {R : Tab B C} {X : Tab .long C}
    {D : Tab .long .long} (hP : Arr.pos m = .ok P) (hv : Vals.WF v) (hR : R.WF)
    (hX : Tab.comp ⟨m, P, v⟩ R = .ok X) (hD : X.dom = .ok D) (hDn : D.n = m) (hC : X.n = m) (j : Fin X.n.toNat) :
    ∃ hj : j.1 < m.toNat, R.Holds (ValsB.row v ⟨j.1, hj⟩) (ValsB.row X.val j) := by
  have hLw : (⟨m, P, v⟩ : Tab .long B).WF := ⟨trivial, hv⟩
  have hXw := Tab.comp_wf hX hLw hR
  obtain ⟨U, hU, hUw, -⟩ := Tab.comp_canon hX hLw hR
  have hC' : X.n.toNat = m.toNat := by rw [hC]
  unfold Tab.dom at hD
  cases hn : Vals.nub X.key with
  | error s => simp [hn, Functor.map, Except.map] at hD
  | ok r =>
  simp only [hn, Functor.map, Except.map, Except.ok.injEq] at hD
  subst hD
  have hDn' : r.1.toNat = m.toNat := by rw [← hDn]
  have hm63 : m.toNat < 2 ^ 63 := by have := Vals.nub_n_lt hn; omega
  -- positions as numbers: `row P p` orders and separates like `p`
  have hPlt : ∀ p p' : Fin m.toNat, Obj.lt .long (ValsB.row (o := false) (A := .long) P p) (ValsB.row (o := false) (A := .long) P p') ↔ p.1 < p'.1 := by
    intro p p'
    rw [Lang.Table.Obj.lt_long, Int64.lt_iff_toInt_lt, Arr.pos_row_toInt hP hm63, Arr.pos_row_toInt hP hm63]; omega
  have hPinj : ∀ p p' : Fin m.toNat, ValsB.row (o := false) (A := .long) P p = ValsB.row (o := false) (A := .long) P p' → p = p' := by
    intro p p' e
    have := congrArg Int64.toInt e
    rw [Arr.pos_row_toInt hP hm63, Arr.pos_row_toInt hP hm63] at this
    exact Fin.ext (by omega)
  -- every row of `X` came from a position `κ j`
  have hκ : ∀ i : Fin X.n.toNat, ∃ p : Fin m.toNat, ValsB.row X.key i = ValsB.row (o := false) (A := .long) P p ∧
      R.Holds (ValsB.row v p) (ValsB.row X.val i) := by
    intro i
    obtain ⟨b, ⟨p, hp1, hp2⟩, hRb⟩ := (Tab.comp_holds hX hLw hR (X.key.row i) (X.val.row i)).1 ⟨i, rfl, rfl⟩
    exact ⟨p, hp1.symm, by rw [hp2]; exact hRb⟩
  obtain ⟨κ, hκ12⟩ := exists_fun hκ
  have hκ1 := fun i => (hκ12 i).1
  have hκ2 := fun i => (hκ12 i).2
  -- the `m` distinct keys are the positions `0 … m-1` in order
  have hDp : ∀ j : Fin r.1.toNat, ∃ p : Fin m.toNat, ValsB.row r.2 j = ValsB.row (o := false) (A := .long) P p := by
    intro j
    obtain ⟨i, hi⟩ := Vals.nub_sub hn j
    exact ⟨κ i, hi.trans (hκ1 i)⟩
  obtain ⟨q, hq⟩ := exists_fun hDp
  have hqid : ∀ j : Fin r.1.toNat, (q j).1 = j.1 := by
    have := id_of_strictMono (m := r.1.toNat) (h := fun j => if hj : j < r.1.toNat then (q ⟨j, hj⟩).1 else 0)
      (fun i hi => by simp only [dif_pos hi]; have := (q ⟨i, hi⟩).2; omega)
      (fun i j hij hj => by
        simp only [dif_pos hj, dif_pos (show i < r.1.toNat by omega)]
        have := Vals.nub_lt hn hXw.1 ⟨i, by omega⟩ ⟨j, hj⟩ hij
        rw [hq, hq] at this
        exact (hPlt _ _).1 this)
    intro j; have := this j.1 j.2; simpa [dif_pos j.2] using this
  have hDrow : ∀ i : Fin m.toNat, ∃ jx : Fin X.n.toNat, ValsB.row X.key jx = ValsB.row (o := false) (A := .long) P i := by
    intro i
    have hi : i.1 < r.1.toNat := by omega
    exact (Vals.nub_rows hn hXw.1 (ValsB.row (o := false) (A := .long) P i)).1
      ⟨⟨i.1, hi⟩, (hq ⟨i.1, hi⟩).trans (by rw [show q ⟨i.1, hi⟩ = i from Fin.ext (hqid _)])⟩
  obtain ⟨jx, hjx⟩ := exists_fun hDrow
  -- `canon` sorts by key, so the keys of `X` never decrease
  have hasc : ∀ j j' : Fin X.n.toNat, j.1 < j'.1 →
      ¬ Obj.lt .long (ValsB.row X.key j') (ValsB.row X.key j) := by
    intro j j' hjj hlt
    rcases (Obj.lt_prod .long C _ _ _ _).1 (Tab.canon_lt hU hUw j j' hjj) with h1 | ⟨h1, -⟩
    · exact Obj.lt_asymm _ h1 hlt
    · unfold Obj.lt at hlt; rw [h1] at hlt; exact List.lt_irrefl _ hlt
  have hκmono : ∀ j j' : Fin X.n.toNat, j.1 < j'.1 → (κ j).1 ≤ (κ j').1 := by
    intro j j' hjj
    refine Nat.le_of_not_lt fun hc => hasc j j' hjj ?_
    rw [hκ1 j', hκ1 j]; exact (hPlt _ _).2 hc
  have hκjx : ∀ i, κ (jx i) = i := fun i => hPinj _ _ ((hκ1 _).symm.trans (hjx i))
  -- the first row of each key is the position itself: `jx` is a strictly increasing self-map of `0 … m-1`
  have hjxid : ∀ i : Fin m.toNat, (jx i).1 = i.1 := by
    have := id_of_strictMono (m := m.toNat) (h := fun i => if hi : i < m.toNat then (jx ⟨i, hi⟩).1 else 0)
      (fun i hi => by simp only [dif_pos hi]; have := (jx ⟨i, hi⟩).2; omega)
      (fun i i' hii hi' => by
        have hi : i < m.toNat := by omega
        simp only [dif_pos hi, dif_pos hi']
        refine Nat.lt_of_not_le fun hc => ?_
        rcases Nat.lt_or_eq_of_le hc with hlt | heq
        · have := hκmono _ _ hlt
          rw [hκjx, hκjx] at this; dsimp only at this; omega
        · have e : jx ⟨i', hi'⟩ = jx ⟨i, hi⟩ := Fin.ext heq
          have h1 := hκjx ⟨i', hi'⟩; rw [e, hκjx] at h1
          have := congrArg Fin.val h1; dsimp only at this; omega)
    intro i; simpa using this i.1 i.2
  have hj : j.1 < m.toNat := by omega
  refine ⟨hj, ?_⟩
  have e1 : jx ⟨j.1, hj⟩ = j := Fin.ext (hjxid _)
  have e0 : ValsB.row X.key j = ValsB.row (o := false) (A := .long) P ⟨j.1, hj⟩ := by
    have := hjx ⟨j.1, hj⟩; rwa [e1] at this
  have e2 : κ j = ⟨j.1, hj⟩ := hPinj _ _ ((hκ1 j).symm.trans e0)
  have := hκ2 j; rw [e2] at this; exact this

/-- **`Tab.treeMap`'s node-row spec** (`T(f)`, work-table step 12; `= ⟦⦇F(f, 𝟙) α⦈⟧` waits for FIXF-11). The result has the
input's key side, `lo`, `hi`, `d`, and shape columns `f'` whose every cell is one tree of `F'` (`TreeOK`, from
`Tab.treeCheck`); where `R` is a function on the shape rows that occur, up to shape (every `R`-image `y` of the row
`toV f` row `j` has shape `g` of that row's), `f'` row `j` is `g` of `f` row `j`, so each cell's node rows are the
input's mapped by `g`, in the input's order. -/
theorem Tab.treeMap_spec {F F' : Lang.PF Obj true} {n : USize} {R : Tab (F.app fun _ => .one) (F'.app fun _ => .one)}
    {m : USize} {lo hi : ColB false .i64 n} {d : Arr .i64 m} {f : Lang.PF.Cols false F m}
    {T : Tab (.fix F) (.fix F')} (hf : Lang.PF.WFOn f (fun _ => True)) (hR : R.WF)
    (h : Tab.treeMap R ⟨m, lo, hi, d, f⟩ = .ok (some T)) :
    ∃ f' : Lang.PF.Cols false F' m, T = ⟨n, ⟨m, lo, hi, d, f⟩, ⟨m, lo, hi, d, f'⟩⟩ ∧
      (∀ i, TreeOK F'.Sh.2 (sliceRows lo hi i (Lang.PF.row f'))) ∧
      ∀ g : F.Sh.1 → F'.Sh.1,
        (∀ (j : Fin m.toNat) (y : (F'.app fun _ => Obj.one).El), R.Holds (ValsB.row (Lang.PF.toV f) j) y →
          Lang.PF.shOf F' y = g (Lang.PF.shOf F (ValsB.row (Lang.PF.toV f) j))) →
        ∀ i, sliceRows lo hi i (Lang.PF.row f') = (sliceRows lo hi i (Lang.PF.row f)).map g := by
  obtain ⟨P, C, D, hC, hP, hcomp, hCD, hDn, rfl, hT⟩ := Tab.treeMap_ok h
  subst hC
  refine ⟨_, rfl, ?_, fun g hg i => ?_⟩
  · intro i
    have hv := Tab.treeCheck_val hT
    exact cellTreeBad_none (treeCheck_fix_cell hv) i rfl
  · have hv : Vals.WF (Lang.PF.toV f) := Lang.PF.toV_wf f _ hf
    have hrow : ∀ j, Lang.PF.row (Lang.PF.ofV C.val) j = g (Lang.PF.row f j) := by
      intro j
      rw [Lang.PF.ofV_row]
      obtain ⟨_, hH⟩ := Tab.comp_pos_row hP hv hR hcomp hCD hDn rfl j
      exact (hg j _ hH).trans (congrArg g (Lang.PF.toV_row f j))
    rw [show Lang.PF.row _ = _ from funext hrow, sliceRows_map_fn]

end Rel
