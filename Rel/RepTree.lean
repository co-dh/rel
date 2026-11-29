module

public import Rel.Run.Tree
public import Rel.Run.TreeMap

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The node check of a `fix F` side (`treeBad`, `Rel/Run/Tree.lean`) decides `ValsB.WFOn`'s `TreeOK` clause: a cell it
passes is the preorder of exactly one tree. -/

namespace Rel

/-- `firstBad` that finds nothing from `j` on: `p` holds at every `i ≥ j`. -/
theorem firstBad_none {n : Nat} {p : Fin n → Bool} (j : Nat) (h : firstBad p j = none) (i : Fin n) (hi : j ≤ i.1) :
    p i = true := by
  induction hk : n - j generalizing j with
  | zero => exact absurd i.2 (by omega)
  | succ k ih =>
    rw [firstBad] at h
    have hj : j < n := by omega
    rw [dif_pos hj] at h
    by_cases hp : p ⟨j, hj⟩ = true
    · rw [if_pos hp] at h
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · exact ih (j + 1) h hlt (by omega)
      · exact (show i = ⟨j, hj⟩ from Fin.ext heq.symm) ▸ hp
    · rw [if_neg hp] at h; cases h

/-- `treeNeedAt` is `treeNeed` of the `fuel` rows from `j` on, read as a list. -/
theorem treeNeedAt_eq {α : Type} (ar : α → Nat) (rs : Array α) :
    ∀ fuel j k, treeNeedAt ar rs fuel j k = treeNeed ar k ((rs.toList.drop j).take fuel)
  | 0, j, k => by simp [treeNeedAt, treeNeed]
  | fuel + 1, j, 0 => by
    by_cases h : j < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using h)]; simp [treeNeedAt, treeNeed, h]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [treeNeedAt, treeNeed, h]
  | fuel + 1, j, k + 1 => by
    by_cases h : j < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using h)]
      simp [treeNeedAt, treeNeed, h, treeNeedAt_eq ar rs fuel (j + 1)]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [treeNeedAt, treeNeed, h]

/-- `sliceRows` is the run of payload rows `sliceRowsImpl` reads, at the bounds it reads. -/
theorem sliceRows_eq {α : Type} {o : Bool} {n m : USize} (r : Fin m.toNat → α) (lo hi : ColB o .i64 n)
    (i : Fin n.toNat) : sliceRows lo hi i r =
      ((Array.ofFn r).toList.drop ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat).take
        (((ColB.rowsImpl hi)[i.1]?.getD 0).toInt.toNat - ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat) := by
  have e := congrArg (·[i.1]?) (sliceRowsImpl_eq r lo hi)
  simp only [sliceRowsImpl, Array.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at e
  rw [← e, Array.toList_extract, List.extract_eq_drop_take]; rfl

/-- **`treeBad` that finds no cell**: every cell `P` owns is one tree of the payload rows `r`. -/
theorem treeBad_none {α : Type} {o : Bool} {n m : USize} (ar : α → Nat) (r : Fin m.toNat → α) (lo hi : ColB o .i64 n)
    (P : Fin n.toNat → Bool) (h : treeBad ar (Array.ofFn r) lo hi P = none) (i : Fin n.toNat) (hp : P i = true) :
    TreeOK ar (sliceRows lo hi i r) := by
  have := firstBad_none 0 h i (Nat.zero_le _)
  simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq, treeNeedAt_eq] at this
  rw [TreeOK, sliceRows_eq]; exact this

/-- **`cellTreeBad` that finds no cell**: every cell `P` owns is one tree of the shape rows of `f`. -/
theorem cellTreeBad_none {o : Bool} {n m : USize} {F : Lang.PF Obj true} {lo hi : ColB o .i64 n}
    {f : Lang.PF.Cols false F m} {P : Fin n.toNat → Bool} (h : cellTreeBad F lo hi f P = none) (i : Fin n.toNat)
    (hp : P i = true) : TreeOK F.Sh.2 (sliceRows lo hi i (Lang.PF.row f)) := by
  unfold cellTreeBad at h; rw [Lang.PF.rowsImpl_eq] at h; exact treeBad_none _ _ lo hi P h i hp

/-- **What `Tab.treeMap` returns** (`T(f)`, work-table step 12): a result `T` is the input column with only its shape
columns replaced, by `ofV` of the images `C` of the `m` positions' shape rows (`pos ≫ R`, one image each: `C` has `m`
rows and `m` keys); `lo`, `hi`, `d` and the key side are the input's, and `T` passed `Tab.treeCheck`. -/
theorem Tab.treeMap_ok {F F' : Lang.PF Obj true} {n : USize} {R : Tab (F.app fun _ => .one) (F'.app fun _ => .one)}
    {m : USize} {lo hi : ColB false .i64 n} {d : Arr .i64 m} {f : Lang.PF.Cols false F m}
    {T : Tab (.fix F) (.fix F')} (h : Tab.treeMap R ⟨m, lo, hi, d, f⟩ = .ok (some T)) :
    ∃ (P : Arr .i64 m) (C : Tab .long (F'.app fun _ => .one)) (D : Tab .long .long) (hC : C.n = m),
      Arr.pos m = .ok P ∧ Tab.comp ⟨m, P, Lang.PF.toV f⟩ R = .ok C ∧ C.dom = .ok D ∧ D.n = m ∧
      T = ⟨n, ⟨m, lo, hi, d, f⟩, ⟨m, lo, hi, d, Lang.PF.ofV (hC ▸ C.val)⟩⟩ ∧ T.treeCheck = .ok () := by
  unfold Tab.treeMap at h
  simp only [bind, Except.bind] at h
  split at h <;> try (cases h; done)
  rename_i P hP
  split at h <;> try (cases h; done)
  rename_i C hC
  split at h <;> try (cases h; done)
  rename_i hn
  split at h <;> try (cases h; done)
  rename_i D hD
  split at h <;> try (cases h; done)
  rename_i hD'
  split at h <;> try (cases h; done)
  rename_i u hu
  cases h
  exact ⟨P, C, D, hn, hP, hC, hD, by simpa using hD', rfl, hu⟩

/-- A cell's rows read through `g` are `g` of the cell's rows: `sliceRows` is a slice of the row function. -/
theorem sliceRows_map_fn {α β : Type} {o : Bool} {n m : USize} (g : α → β) (lo hi : ColB o .i64 n) (i : Fin n.toNat)
    (r : Fin m.toNat → α) : sliceRows lo hi i (fun j => g (r j)) = (sliceRows lo hi i r).map g := by
  rw [sliceRows_eq, sliceRows_eq]
  have : Array.ofFn (fun j => g (r j)) = (Array.ofFn r).map g := by ext <;> simp
  rw [this, Array.toList_map, List.map_take, List.map_drop]

/-- A `fix F` side that passes `ValsB.treeCheck` has no cell `cellTreeBad` finds. -/
theorem treeCheck_fix_cell {F : Lang.PF Obj true} {n m : USize} {lo hi : ColB false .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {P : Fin n.toNat → Bool}
    (h : ValsB.treeCheck (A := .fix F) (⟨m, lo, hi, d, f⟩ : ValsB false (.fix F) n) P = .ok ()) :
    cellTreeBad F lo hi f P = none := by
  cases hb : cellTreeBad F lo hi f P with
  | none => rfl
  | some i => unfold ValsB.treeCheck at h; simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- A table that passes `Tab.treeCheck` passes it on its value side. -/
theorem Tab.treeCheck_val {k v : Obj} {R : Tab k v} (h : R.treeCheck = .ok ()) :
    ValsB.treeCheck R.val (fun _ => true) = .ok () := by
  unfold Tab.treeCheck at h
  cases hk : ValsB.treeCheck R.key (fun _ => true) with
  | error e => simp [bind, Except.bind, hk] at h
  | ok u => simpa [bind, Except.bind, hk] using h

/-- **`Tab.treeMap`'s node-row spec** (`T(f)`, work-table step 12; `= ⟦⦇F(f, 𝟙) α⦈⟧` waits for FIXF-11). The result has the
input's key side, `lo`, `hi`, `d`, and shape columns `f'` whose every cell is one tree of `F'` (`TreeOK`, from
`Tab.treeCheck`); where `g` is the function `R` gives on the shape rows (`f'` row `j` is `g` of `f` row `j`), each cell's
node rows are the input's mapped by `g`, in the input's order. -/
theorem Tab.treeMap_spec {F F' : Lang.PF Obj true} {n : USize} {R : Tab (F.app fun _ => .one) (F'.app fun _ => .one)}
    {m : USize} {lo hi : ColB false .i64 n} {d : Arr .i64 m} {f : Lang.PF.Cols false F m}
    {T : Tab (.fix F) (.fix F')} (h : Tab.treeMap R ⟨m, lo, hi, d, f⟩ = .ok (some T)) :
    ∃ f' : Lang.PF.Cols false F' m, T = ⟨n, ⟨m, lo, hi, d, f⟩, ⟨m, lo, hi, d, f'⟩⟩ ∧
      (∀ i, TreeOK F'.Sh.2 (sliceRows lo hi i (Lang.PF.row f'))) ∧
      ∀ g : F.Sh.1 → F'.Sh.1, (∀ j, Lang.PF.row f' j = g (Lang.PF.row f j)) →
        ∀ i, sliceRows lo hi i (Lang.PF.row f') = (sliceRows lo hi i (Lang.PF.row f)).map g := by
  obtain ⟨P, C, D, hC, -, -, -, -, rfl, hT⟩ := Tab.treeMap_ok h
  refine ⟨_, rfl, ?_, fun g hg i => ?_⟩
  · intro i
    have hv := Tab.treeCheck_val hT
    exact cellTreeBad_none (treeCheck_fix_cell hv) i rfl
  · rw [show Lang.PF.row _ = _ from funext hg, sliceRows_map_fn]

end Rel
