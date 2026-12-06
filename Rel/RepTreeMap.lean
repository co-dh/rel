module

public import Rel.RepTree
public import Rel.RepAlpha
public import Rel.RepMerge
public import Rel.RepSymRank
public import Rel.RepCataDen
public import Rel.RepLevels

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

/-- **Row `j` of `⟨pos, v⟩ ≫ R` is the one `R`-image of row `j` of `v`**, when the result `X` has one row per position and `m`
distinct keys (`X.dom.n = m`): `canon` sorts `X` by key, so the keys are `0 … m-1` in order, and row `j` came from
position `j`. -/
theorem Tab.comp_pos_row {B C : Obj} {m : USize} {P : Arr .i64 m} {v : Vals B m} {R : Tab B C} {X : Tab .long C}
    {D : Tab .long .long} (hP : Arr.pos m = .ok P) (hv : Vals.WF v) (hR : R.WF)
    (hX : Tab.comp ⟨m, P, v⟩ R = .ok X) (hD : X.dom = .ok D) (hDn : D.n = m) (hC : X.n = m) (j : Fin X.n.toNat) :
    ∃ hj : j.1 < m.toNat, R.Holds (ValsB.row v ⟨j.1, hj⟩) (ValsB.row X.val j) ∧
      ∀ y, R.Holds (ValsB.row v ⟨j.1, hj⟩) y → y = ValsB.row X.val j := by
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
  have hκid : ∀ i : Fin X.n.toNat, (κ i).1 = i.1 := by
    intro i
    have := hκjx ⟨i.1, by omega⟩
    rw [show jx ⟨i.1, _⟩ = i from Fin.ext (hjxid _)] at this
    rw [this]
  refine ⟨hj, ?_, fun y hy => ?_⟩
  · have e2 : κ j = ⟨j.1, hj⟩ := Fin.ext (hκid j)
    have := hκ2 j; rw [e2] at this; exact this
  · -- every image of row `j` is a row of `X` keyed by position `j`, and that row is `j`
    obtain ⟨i, hi1, hi2⟩ := (Tab.comp_holds hX hLw hR _ y).2 ⟨_, ⟨⟨j.1, hj⟩, rfl, rfl⟩, hy⟩
    have e : κ i = ⟨j.1, hj⟩ := hPinj _ _ ((hκ1 i).symm.trans hi1)
    obtain rfl : i = j := Fin.ext ((hκid i).symm.trans (congrArg Fin.val e))
    exact hi2.symm

/-- **`Tab.treeMap`'s node-row spec** (`T(f)`, work-table step 12; `= ⟦⦇F(f, 𝟙) α⦈⟧` is `Tab.treeMap_holds`). The result has the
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
      obtain ⟨_, hH, -⟩ := Tab.comp_pos_row hP hv hR hcomp hCD hDn rfl j
      exact (hg j _ hH).trans (congrArg g (Lang.PF.toV_row f j))
    rw [show Lang.PF.row _ = _ from funext hrow, sliceRows_map_fn]

/-! ### One depth list fixes the arities (FIXF-12c) -/

/-- **Two scans over one depth list that end owing nothing read one arity per row**, and agree on the stack they start
from: run backwards from the end, a row's arity is what its level owes right after it (`depthStep_owe`), and the
levels above owe what they owed before, one less at the parent. -/
theorem depthRun_arity_eq : ∀ (xs ys : List (Nat × Nat)) (st st' fx fy : List Nat), xs.map (·.1) = ys.map (·.1) →
    depthRun st xs = some fx → depthRun st' ys = some fy → (∀ k, fx.reverse.getD k 0 = fy.reverse.getD k 0) →
    (∀ k, st.reverse.getD k 0 = st'.reverse.getD k 0) ∧ xs.map (·.2) = ys.map (·.2)
  | [], [], _, _, _, _, _, hx, hy, hf => by
    simp only [depthRun, Option.some.injEq] at hx hy; subst hx; subst hy; exact ⟨hf, rfl⟩
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _, _ => by simp at h
  | (d, a) :: xs, (e, b) :: ys, st, st', fx, fy, h, hx, hy, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [depthRun] at hx hy
    cases hs : depthStep st (d, a) with
    | none => simp [hs] at hx
    | some s2 =>
    cases ht : depthStep st' (d, b) with
    | none => simp [ht] at hy
    | some t2 =>
    rw [hs, Option.bind_some] at hx
    rw [ht, Option.bind_some] at hy
    obtain ⟨he, hrest⟩ := depthRun_arity_eq xs ys s2 t2 fx fy h hx hy hf
    obtain ⟨a1, -, a3, a4, a5, -, -⟩ := depthStep_owe hs
    obtain ⟨b1, -, b3, b4, b5, -, -⟩ := depthStep_owe ht
    refine ⟨fun k => ?_, ?_⟩
    · rcases Nat.lt_or_ge (k + 1) d with hk | hk
      · rw [← a4 k hk, ← b4 k hk]; exact he k
      · rcases Nat.lt_or_ge k d with hk' | hk'
        · obtain ⟨x1, x2⟩ := a5 k (by omega); obtain ⟨y1, y2⟩ := b5 k (by omega)
          have := he k; omega
        · rw [a3 k hk', b3 k hk']
    · have hab := he d; rw [a1, b1] at hab
      simp only [List.map_cons, hrest, hab]

/-- **Two cells with one depth list, each a `DepthForest`, have one arity per row**: `depthRows` reads the depths off
the positions alone, and a forest's scan ends owing nothing. -/
theorem depthRows_arity_eq {α β : Type} {ar : α → Nat} {ar' : β → Nat} {ds : Array Int} {base : Int} {j : Nat}
    {l : List α} {l' : List β} (hlen : l.length = l'.length) (hx : DepthForest (depthRows ar ds base l j))
    (hy : DepthForest (depthRows ar' ds base l' j)) : l.map ar = l'.map ar' := by
  have hd : ∀ (l : List α) (l' : List β) j, l.length = l'.length →
      (depthRows ar ds base l j).map (·.1) = (depthRows ar' ds base l' j).map (·.1) := by
    intro l; induction l with
    | nil => intro l' j h; cases l' with | nil => rfl | cons => simp at h
    | cons a l ih =>
      intro l' j h
      cases l' with
      | nil => simp at h
      | cons b l' =>
        have := ih l' (j + 1) (by simpa using h)
        simp only [depthRows, List.zipIdx_cons, List.map_cons, List.cons.injEq] at this ⊢
        exact ⟨trivial, this⟩
  have ha : ∀ {γ : Type} (ar : γ → Nat) (l : List γ) j, (depthRows ar ds base l j).map (·.2) = l.map ar := by
    intro γ ar l; induction l with
    | nil => intro j; rfl
    | cons a l ih =>
      intro j; have := ih (j + 1)
      simp only [depthRows, List.zipIdx_cons, List.map_cons] at this ⊢; rw [this]
  have z : ∀ (s : List Nat), s.sum = 0 → ∀ k, s.reverse.getD k 0 = 0 := by
    intro s hs k
    rw [List.getD_eq_getElem?_getD]
    cases hk : s.reverse[k]? with
    | none => rfl
    | some v => exact List.sum_eq_zero_iff_forall_eq_nat.1 hs v (List.mem_reverse.1 (List.mem_of_getElem? hk))
  obtain ⟨fx, hfx, hfx0⟩ := hx
  obtain ⟨fy, hfy, hfy0⟩ := hy
  have := (depthRun_arity_eq _ _ [] [] fx fy (hd l l' j hlen) hfx hfy
    fun k => by rw [z fx hfx0, z fy hfy0]).2
  rwa [ha, ha] at this

/-- **Two `fix` columns with one `lo`, `hi`, `d` that pass `treeCheck` have one child count per row in every cell**
(`F.Sh.2` against `F'.Sh.2`): a preorder tree's depth list fixes each node's number of children. -/
theorem treeCheck_fix_arity {o : Bool} {F F' : Lang.PF Obj true} {n m : USize} {lo hi : ColB o .i64 n}
    {d : Arr .i64 m} {f : Lang.PF.Cols false F m} {f' : Lang.PF.Cols false F' m} {P : Fin n.toNat → Bool}
    (h : ValsB.treeCheck (A := .fix F) (⟨m, lo, hi, d, f⟩ : ValsB o (.fix F) n) P = .ok ())
    (h' : ValsB.treeCheck (A := .fix F') (⟨m, lo, hi, d, f'⟩ : ValsB o (.fix F') n) P = .ok ()) (i : Fin n.toNat)
    (hp : P i = true) :
    (sliceRows lo hi i (Lang.PF.row f)).map F.Sh.2 = (sliceRows lo hi i (Lang.PF.row f')).map F'.Sh.2 := by
  obtain ⟨hc, hd⟩ := treeCheck_fix h
  obtain ⟨hc', hd'⟩ := treeCheck_fix h'
  have ht := cellTreeBad_none hc i hp
  have ht' := cellTreeBad_none hc' i hp
  have hb := hd i.1 i.2 hp
  have hb' := hd' i.1 i.2 hp
  rw [Lang.PF.rowsImpl_eq] at hb hb'
  rw [sliceRows_eq] at ht ht'
  rw [sliceRows_eq, sliceRows_eq]
  exact depthRows_arity_eq (by simp) (DepthForest.of_cell ht hb) (DepthForest.of_cell ht' hb')

/-! ### `T(σ) = ⦇F(σ, 𝟙) α'⦈` and `Tab.treeMap` against it (FIXF-12) -/

section TreeMapDen
open Rel.Lang
open scoped Rel.Core.Rel

/-- **`F(σ, 𝟙) ≫ α'`**, the algebra of the type functor `T(σ) = ⦇F(σ, 𝟙) α'⦈` (architecture §8.7 "`T(f)` 与 `F(R)`"):
an `F(fix F')` split into its shape row and places, `σ` on the shape row, the places kept, joined by `F'`'s `α`. -/
def Lang.PF.treeMapAlg {F F' : Lang.PF Obj true} (σ : _root_.Rel F.Sh.1 F'.Sh.1) :
    _root_.Rel (F.app fun _ => Obj.fix F').El (Obj.fix F').El :=
  (Core.Rel.graph (F.toEl (A := .fix F')))° ∘r Core.Rel.graph (F.split (X := (Obj.fix F').El)) ∘r
    Core.Rel.rprodMap σ (Core.Rel.id _) ∘r (Core.Rel.graph (F'.split (X := (Obj.fix F').El)))° ∘r Core.Rel.graph F'.alpha

theorem Lang.PF.treeMapAlg_toEl {F F' : Lang.PF Obj true} (σ : _root_.Rel F.Sh.1 F'.Sh.1) (y : F.El (Obj.fix F').El)
    (w : (Obj.fix F').El) : Lang.PF.treeMapAlg σ (F.toEl y) w ↔
      ∃ v : F'.El (Obj.fix F').El, σ (F.split y).1 (F'.split v).1 ∧ (F.split y).2 = (F'.split v).2 ∧ w = F'.alpha v := by
  constructor
  · rintro ⟨u, hu, p, hp, q, ⟨h1, h2⟩, v, hv, hw⟩
    obtain rfl : y = u := F.toEl_injective hu
    subst hp; subst hv
    exact ⟨v, h1, h2, hw⟩
  · rintro ⟨v, h1, h2, hw⟩
    exact ⟨y, rfl, _, rfl, _, ⟨h1, h2⟩, v, rfl, hw⟩

/-- Rows related one by one by a relation that keeps the number of `X` places owe the same subtrees. -/
theorem treeNeed_all2 {S S' : Type} {ar : S → Nat} {ar' : S' → Nat} {Q : S → S' → Prop}
    (hQ : ∀ s s', Q s s' → ar' s' = ar s) {l : List S} {l' : List S'} (h : List.Forall₂ Q l l') :
    ∀ k, treeNeed ar' k l' = treeNeed ar k l := by
  induction h with
  | nil => intro k; rfl
  | cons hq _ ih =>
    intro k
    cases k with
    | zero => simp only [treeNeed]
    | succ k => simp only [treeNeed]; rw [hQ _ _ hq, ih]

theorem _root_.List.Forall₂.flatten_map {α β S S' : Type} {Q : S → S' → Prop} {f : α → List S} {f' : β → List S'}
    {ts : List α} {ts' : List β} (h : List.Forall₂ (fun a b => List.Forall₂ Q (f a) (f' b)) ts ts') :
    List.Forall₂ Q (ts.map f).flatten (ts'.map f').flatten := by
  induction h with
  | nil => exact .nil
  | cons hq _ ih => simp only [List.map_cons, List.flatten_cons]; exact List.rel_append hq ih

/-- Rows `l'` related one by one to the rows of the trees `ts`, by a relation that keeps the number of `X` places, are
the rows of trees `ts'` related tree by tree. -/
theorem _root_.List.Forall₂.unflatten_trees {F F' : Lang.PF Obj true} {Q : F.Sh.1 → F'.Sh.1 → Prop}
    (hQ : ∀ s s', Q s s' → F'.Sh.2 s' = F.Sh.2 s) :
    ∀ (ts : List (Obj.fix F).El) (l' : List F'.Sh.1), List.Forall₂ Q (ts.map (·.1)).flatten l' →
      ∃ ts' : List (Obj.fix F').El, l' = (ts'.map (·.1)).flatten ∧ List.Forall₂ (fun a b => List.Forall₂ Q a.1 b.1) ts ts'
  | [], l', h => by
    simp only [List.map_nil, List.flatten_nil] at h
    cases h; exact ⟨[], rfl, .nil⟩
  | t :: ts, l', h => by
    simp only [List.map_cons, List.flatten_cons] at h
    have hlen := List.Forall₂.length_eq h
    rw [← List.take_append_drop t.1.length l'] at h
    obtain ⟨h1, h2⟩ := List.Forall₂.append_inj (by simp only [List.length_append] at hlen; rw [List.length_take]; omega) h
    obtain ⟨ts', e, h3⟩ := List.Forall₂.unflatten_trees hQ ts _ h2
    have hok : TreeOK F'.Sh.2 (l'.take t.1.length) := by
      show treeNeed _ 1 _ = some 0
      rw [treeNeed_all2 hQ h1 1]; exact t.2
    refine ⟨⟨_, hok⟩ :: ts', ?_, .cons h1 h3⟩
    rw [List.map_cons, List.flatten_cons, ← e, List.take_append_drop]

/-- **`T(σ)` relates trees row by row** (the stronger form of `T(f)`'s spec): `⦇F(σ, 𝟙) α'⦈` relates `t` to `t'` exactly
when their preorder rows are `σ`-related one by one, each pair with one number of `X` places. A relational `σ` gives
every pointwise choice, so a tree has as many images as the product of its rows' image counts. -/
theorem Lang.PF.treeMap_fold {F F' : Lang.PF Obj true} (σ : _root_.Rel F.Sh.1 F'.Sh.1) :
    ∀ (t : (Obj.fix F).El) (t' : (Obj.fix F').El), foldRel (Lang.PF.treeMapAlg σ) t t' ↔
      List.Forall₂ (fun s s' => σ s s' ∧ F'.Sh.2 s' = F.Sh.2 s) t.1 t'.1 := by
  intro t
  induction hn : t.1.length using Nat.strongRecOn generalizing t with
  | _ n ih =>
  intro t'
  obtain ⟨x, rfl⟩ := F.alpha_surjective t
  have ih' : ∀ a ∈ (F.split x).2, ∀ b, foldRel (Lang.PF.treeMapAlg σ) a b ↔
      List.Forall₂ (fun s s' => σ s s' ∧ F'.Sh.2 s' = F.Sh.2 s) a.1 b.1 := by
    intro a ha
    refine ih _ ?_ a rfl
    have hm := List.Sublist.length_le (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := (·.1)) ha))
    rw [← hn]; simp only [Lang.PF.alpha, List.length_cons]; omega
  rw [foldRel_alpha]
  constructor
  · rintro ⟨y, hm, hH⟩
    obtain ⟨hs, hl⟩ := (F.mapDen_split _ x y).1 hm
    obtain ⟨v, h1, h2, rfl⟩ := (Lang.PF.treeMapAlg_toEl σ y t').1 hH
    show List.Forall₂ _ ((F.split x).1 :: _) ((F'.split v).1 :: _)
    refine .cons ⟨by rw [hs]; exact h1, ?_⟩ ?_
    · rw [← F'.split_len v, ← h2, F.split_len y, hs]
    · rw [← h2]; exact List.Forall₂.flatten_map ((List.Forall₂.local_iff fun a ha b => ih' a ha b).1 hl)
  · intro h
    rcases t' with ⟨_ | ⟨s', rest'⟩, hok'⟩
    · change List.Forall₂ _ (_ :: _) [] at h; cases h
    change List.Forall₂ _ (_ :: _) (_ :: _) at h
    cases h with
    | cons hq hrest =>
    obtain ⟨ts', e, h3⟩ := List.Forall₂.unflatten_trees (fun _ _ h => h.2) _ _ hrest
    have hx : ts'.length = F.Sh.2 (F.split x).1 := by rw [← List.Forall₂.length_eq h3, F.split_len]
    have hv : ts'.length = F'.Sh.2 s' := by rw [hx, hq.2]
    refine ⟨F.join (F.split x).1 ts' hx, ?_, ?_⟩
    · refine (F.mapDen_split _ x _).2 ⟨by rw [F.split_join], ?_⟩
      rw [F.split_join]; exact (List.Forall₂.local_iff fun a ha b => ih' a ha b).2 h3
    · refine (Lang.PF.treeMapAlg_toEl σ _ _).2 ⟨F'.join s' ts' hv, ?_, ?_, ?_⟩
      · rw [F.split_join, F'.split_join]; exact hq.1
      · rw [F.split_join, F'.split_join]
      · apply Subtype.ext
        simp only [Lang.PF.alpha, F'.split_join]
        rw [e]

theorem Lang.PF.shOf_injective : {b : Bool} → (G : Lang.PF Obj b) → Function.Injective (Lang.PF.shOf G)
  | _, .one, _, _, h => h
  | _, .const _, _, _, h => h
  | _, .X _, _, _, _ => rfl
  | _, .sum f g _, x, y, h => by
    rcases x with a | a <;> rcases y with c | c <;> simp only [Lang.PF.shOf, reduceCtorEq] at h
    · exact congrArg Sum.inl (Lang.PF.shOf_injective f (Sum.inl.inj h))
    · exact congrArg Sum.inr (Lang.PF.shOf_injective g (Sum.inr.inj h))
  | _, .prod f g _, x, y, h => by
    obtain ⟨a, b⟩ := x; obtain ⟨c, e⟩ := y
    simp only [Lang.PF.shOf] at h
    rw [Lang.PF.shOf_injective f (congrArg Prod.fst h), Lang.PF.shOf_injective g (congrArg Prod.snd h)]

theorem sliceRows_exists {α : Type} {o : Bool} {n m : USize} {lo hi : ColB o .i64 n} {i : Fin n.toNat}
    {r : Fin m.toNat → α} {s : α} (h : s ∈ sliceRows lo hi i r) : ∃ j, r j = s := by
  simp only [sliceRows, List.mem_filterMap] at h
  obtain ⟨j, -, hj⟩ := h
  split at hj
  · exact ⟨j, Option.some.inj hj⟩
  · cases hj

/-- A relation that is the graph of `g` at every row of `l` relates `l` one by one to `l.map g` alone. -/
theorem _root_.List.Forall₂.iff_map {α β : Type} {Q : α → β → Prop} {g : α → β} :
    ∀ {l : List α}, (∀ s ∈ l, ∀ s', Q s s' ↔ s' = g s) → ∀ l' : List β, (List.Forall₂ Q l l' ↔ l' = l.map g)
  | [], _, l' => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nil⟩
  | _ :: _, _, [] => ⟨fun h => (by cases h), fun h => (by simp at h)⟩
  | s :: l, hQ, s' :: l' => by
    rw [List.map_cons, List.cons.injEq, ← hQ s (by simp) s',
      ← List.Forall₂.iff_map (fun t ht => hQ t (by simp [ht])) l']
    exact ⟨fun h => by cases h with | cons a b => exact ⟨a, b⟩, fun ⟨a, b⟩ => .cons a b⟩

/-- The shape-row relation `R` stores, read through `shOf`: `σ_R = (graph shOf)° ≫ R ≫ graph shOf`. -/
def Tab.shRel {F F' : Lang.PF Obj true} (R : Tab (F.app fun _ => .one) (F'.app fun _ => .one)) :
    _root_.Rel F.Sh.1 F'.Sh.1 :=
  (Core.Rel.graph (Lang.PF.shOf F))° ∘r R.Holds ∘r Core.Rel.graph (Lang.PF.shOf F')

/-- A table that passes `Tab.treeCheck` passes it on its key side. -/
theorem Tab.treeCheck_key {k v : Obj} {R : Tab k v} (h : R.treeCheck = .ok ()) :
    ValsB.treeCheck R.key (fun _ => true) = .ok () := by
  unfold Tab.treeCheck at h
  cases hk : ValsB.treeCheck R.key (fun _ => true) with
  | error e => simp [Bind.bind, Except.bind, hk] at h
  | ok u => rfl

/-- **`Tab.treeMap` is `X ≫ T(R)`** (`T(f) = ⦇F(f, 𝟙) α⦈`, work-table step 12): the result relates the tree of cell `i`
to its `⦇F(σ_R, 𝟙) α'⦈` images and nothing else, with no premise on `R` beyond `R.WF`. A passed run gives the rest:
each stored row has exactly one `R`-image (`Tab.comp_pos_row`), so `R` is a function `g` on the stored rows up to
shape, and `g` keeps each row's number of `X` places, since `Tab.treeCheck` checks the one `d` against both sides and
one depth list fixes the child counts (`treeCheck_fix_arity`). -/
theorem Tab.treeMap_holds {F F' : Lang.PF Obj true} {n : USize} {R : Tab (F.app fun _ => .one) (F'.app fun _ => .one)}
    {m : USize} {lo hi : ColB false .i64 n} {d : Arr .i64 m} {f : Lang.PF.Cols false F m}
    {T : Tab (.fix F) (.fix F')} (hf : Lang.PF.WFOn f (fun _ => True)) (hR : R.WF)
    (h : Tab.treeMap R ⟨m, lo, hi, d, f⟩ = .ok (some T)) (x : (Obj.fix F).El) (y : (Obj.fix F').El) :
    T.Holds x y ↔ ∃ i, ValsB.row (⟨m, lo, hi, d, f⟩ : Vals (.fix F) n) i = x ∧
      foldRel (Lang.PF.treeMapAlg (Tab.shRel R)) x y := by
  obtain ⟨f', rfl, hok', hmap⟩ := Tab.treeMap_spec hf hR h
  obtain ⟨P, C, D, hC, hP, hcomp, hCD, hDn, -, hT⟩ := Tab.treeMap_ok h
  have hv : Vals.WF (Lang.PF.toV f) := Lang.PF.toV_wf f _ hf
  -- each stored row has one image (the run's check), so `R` is, up to shape, a function `g` on the stored rows
  have hex : ∀ s : F.Sh.1, ∃ s' : F'.Sh.1, ∀ (j : Fin m.toNat) (y : (F'.app fun _ => Obj.one).El),
      R.Holds (ValsB.row (Lang.PF.toV f) j) y → Lang.PF.row f j = s → Lang.PF.shOf F' y = s' := by
    intro s
    by_cases hs : ∃ j : Fin m.toNat, Lang.PF.row f j = s
    · obtain ⟨j0, hj0⟩ := hs
      obtain ⟨_, -, hu⟩ := Tab.comp_pos_row hP hv hR hcomp hCD hDn hC ⟨j0.1, by rw [hC]; exact j0.2⟩
      refine ⟨Lang.PF.shOf F' (ValsB.row C.val ⟨j0.1, by rw [hC]; exact j0.2⟩), fun j y hy hjs => ?_⟩
      have e : ValsB.row (Lang.PF.toV f) j = ValsB.row (Lang.PF.toV f) j0 :=
        Lang.PF.shOf_injective F (by rw [Lang.PF.toV_row, Lang.PF.toV_row, hjs, hj0])
      rw [e] at hy
      rw [hu y hy]
    · exact ⟨F'.shDflt, fun j _ _ hjs => absurd ⟨j, hjs⟩ hs⟩
  obtain ⟨g, hg'⟩ := exists_fun hex
  have hg : ∀ (j : Fin m.toNat) (y : (F'.app fun _ => Obj.one).El), R.Holds (ValsB.row (Lang.PF.toV f) j) y →
      Lang.PF.shOf F' y = g (Lang.PF.shOf F (ValsB.row (Lang.PF.toV f) j)) :=
    fun j y hy => by rw [Lang.PF.toV_row]; exact hg' _ j y hy rfl
  have hmap := hmap g hg
  have hval := Tab.treeCheck_val hT
  have hkey : ValsB.treeCheck (A := .fix F) (⟨m, lo, hi, d, f⟩ : ValsB false (.fix F) n) (fun _ => true) = .ok () :=
    Tab.treeCheck_key hT
  -- `g` keeps the child count of every row a cell holds: both sides pass one `d`
  have har : ∀ i, ∀ s ∈ sliceRows lo hi i (Lang.PF.row f), F'.Sh.2 (g s) = F.Sh.2 s := by
    intro i
    have := treeCheck_fix_arity hkey hval i rfl
    rw [hmap i, List.map_map] at this
    exact fun s hs => (List.map_inj_left.1 this s hs).symm
  -- the stored shape row `j` has exactly the `σ_R`-image `g (row j)`
  have hrow : ∀ (j : Fin m.toNat) s', Tab.shRel R (Lang.PF.row f j) s' ↔ s' = g (Lang.PF.row f j) := by
    intro j s'
    constructor
    · rintro ⟨a, ha, b, hab, rfl⟩
      obtain rfl : a = ValsB.row (Lang.PF.toV f) j :=
        Lang.PF.shOf_injective F (ha.symm.trans (Lang.PF.toV_row f j).symm)
      rw [hg j b hab, Lang.PF.toV_row]
    · rintro rfl
      obtain ⟨_, hH, -⟩ := Tab.comp_pos_row hP hv hR hcomp hCD hDn hC ⟨j.1, by rw [hC]; exact j.2⟩
      refine ⟨ValsB.row (Lang.PF.toV f) j, (Lang.PF.toV_row f j).symm, _, hH, ?_⟩
      show g (Lang.PF.row f j) = Lang.PF.shOf F' _
      rw [hg j _ hH, Lang.PF.toV_row]
  have hQ : ∀ i, ∀ s ∈ sliceRows lo hi i (Lang.PF.row f), ∀ s',
      (Tab.shRel R s s' ∧ F'.Sh.2 s' = F.Sh.2 s) ↔ s' = g s := by
    intro i s hs s'
    have ha := har i s hs
    obtain ⟨j, rfl⟩ := sliceRows_exists hs
    rw [hrow j]
    exact ⟨fun h => h.1, fun e => ⟨e, by rw [e]; exact ha⟩⟩
  have hin : ∀ i, TreeOK F.Sh.2 (sliceRows lo hi i (Lang.PF.row f)) :=
    fun i => cellTreeBad_none (treeCheck_fix_cell hkey) i rfl
  constructor
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, rfl, ?_⟩
    show foldRel _ (Obj.treeOf F _) (Obj.treeOf F' (sliceRows lo hi i (Lang.PF.row f')))
    rw [Obj.treeOf, dif_pos (hin i), Obj.treeOf, dif_pos (hok' i), Lang.PF.treeMap_fold]
    dsimp only
    rw [hmap i]
    exact (List.Forall₂.iff_map (hQ i) _).2 rfl
  · rintro ⟨i, rfl, hy⟩
    refine ⟨i, rfl, ?_⟩
    change foldRel _ (Obj.treeOf F (sliceRows lo hi i (Lang.PF.row f))) y at hy
    rw [Obj.treeOf, dif_pos (hin i), Lang.PF.treeMap_fold] at hy
    show Obj.treeOf F' (sliceRows lo hi i (Lang.PF.row f')) = y
    rw [Obj.treeOf, dif_pos (hok' i)]
    exact Subtype.ext ((hmap i).trans ((List.Forall₂.iff_map (hQ i) _).1 hy).symm)

/-- **`T(Q) = ⦇F(Q, 𝟙) α'⦈` for the meaning `Q` of `F(f, 𝟙)` at `F(1)`** (architecture §8.7 "`T(f)` 与 `F(R)`"): where `R`
agrees with `Q` on the rows the input holds, the result is `X ≫ ⦇F(σ_Q, 𝟙) α'⦈`, `σ_Q` being `Q` read on shape rows,
`(graph shOf)° ≫ Q ≫ graph shOf`. `Q` off the stored rows does not count, and need not be a function: the run's own
check makes `R` one there. A payload function `e` is `Q = graph e`. -/
theorem Tab.treeMap_holds_rel {F F' : Lang.PF Obj true} {n : USize}
    {R : Tab (F.app fun _ => .one) (F'.app fun _ => .one)} {m : USize} {lo hi : ColB false .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {T : Tab (.fix F) (.fix F')} (hf : Lang.PF.WFOn f (fun _ => True)) (hR : R.WF)
    (h : Tab.treeMap R ⟨m, lo, hi, d, f⟩ = .ok (some T))
    (Q : _root_.Rel (F.app fun _ => Obj.one).El (F'.app fun _ => Obj.one).El)
    (he : ∀ (j : Fin m.toNat) y, R.Holds (ValsB.row (Lang.PF.toV f) j) y ↔ Q (ValsB.row (Lang.PF.toV f) j) y)
    (x : (Obj.fix F).El) (y : (Obj.fix F').El) :
    T.Holds x y ↔ ∃ i, ValsB.row (⟨m, lo, hi, d, f⟩ : Vals (.fix F) n) i = x ∧
      foldRel (Lang.PF.treeMapAlg
        ((Core.Rel.graph (Lang.PF.shOf F))° ∘r Q ∘r Core.Rel.graph (Lang.PF.shOf F'))) x y := by
  rw [Tab.treeMap_holds hf hR h]
  obtain ⟨_, _, _, _, _, _, _, _, rfl, hT⟩ := Tab.treeMap_ok h
  have hkey : ValsB.treeCheck (A := .fix F) (⟨m, lo, hi, d, f⟩ : ValsB false (.fix F) n) (fun _ => true) = .ok () :=
    Tab.treeCheck_key hT
  refine exists_congr fun i => and_congr_right fun hx => ?_
  subst hx
  rw [Lang.PF.treeMap_fold, Lang.PF.treeMap_fold]
  refine List.Forall₂.local_iff fun s hs s' => ?_
  have hs' : s ∈ sliceRows lo hi i (Lang.PF.row f) := by
    change s ∈ (Obj.treeOf F (sliceRows lo hi i (Lang.PF.row f))).1 at hs
    rw [Obj.treeOf, dif_pos (cellTreeBad_none (treeCheck_fix_cell hkey) i rfl)] at hs
    exact hs
  obtain ⟨j, rfl⟩ := sliceRows_exists hs'
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  all_goals rintro ⟨a, ha, b, hab, rfl⟩
  all_goals obtain rfl : a = ValsB.row (Lang.PF.toV f) j :=
    Lang.PF.shOf_injective F (ha.symm.trans (Lang.PF.toV_row f j).symm)
  · exact ⟨_, ha, _, (he j b).1 hab, rfl⟩
  · exact ⟨_, ha, _, (he j b).2 hab, rfl⟩

/-- **`Tab.treeMap` keeps `Tab.WF`**: the key side is the input; the value side its `lo`, `hi` over the shape columns of
the images of `⟨pos, v⟩ ≫ R` (`Tab.comp_wf`, `PF.ofV_wf`), each cell one tree (the run's `Tab.treeCheck`). -/
theorem Tab.treeMap_wf {F F' : Lang.PF Obj true} {n : USize} {R : Tab (F.app fun _ => .one) (F'.app fun _ => .one)}
    {X : Vals (.fix F) n} {T : Tab (.fix F) (.fix F')} (hX : Vals.WF X) (hR : R.WF)
    (h : Tab.treeMap R X = .ok (some T)) : T.WF := by
  obtain ⟨m, lo, hi, d, f⟩ := X
  obtain ⟨P, C, D, hC, hP, hcomp, -, -, rfl, hT⟩ := Tab.treeMap_ok h
  subst hC
  have wC : C.WF := Tab.comp_wf hcomp ⟨trivial, Lang.PF.toV_wf f _ hX.2.2.2.1⟩ hR
  exact ⟨hX, trivial, trivial, hX.2.2.1, Lang.PF.ofV_wf _ _ wC.2,
    fun i _ => cellTreeBad_none (treeCheck_fix_cell (Tab.treeCheck_val hT)) i rfl,
    fun i _ => (treeCheck_fix (Tab.treeCheck_val hT)).2 i.1 i.2 rfl⟩

end TreeMapDen

end Rel
