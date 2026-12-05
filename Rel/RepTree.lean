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

/-- **`cellDepthBad` that finds no cell**: in every cell `P` owns, `d - d[lo]` is each row's depth, the depth clause of
`ValsB.WFOn`. -/
theorem cellDepthBad_none {o : Bool} {n m : USize} {F : Lang.PF Obj true} {lo hi : ColB o .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {P : Fin n.toNat → Bool} (h : cellDepthBad F lo hi d f P = none) (i : Fin n.toNat)
    (hp : P i = true) : depthBadAt F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
      ((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat]?.getD 0)
      (((ColB.rowsImpl hi)[i.1]?.getD 0).toInt.toNat - ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat)
      ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat [] = none := by
  have := firstBad_none 0 h i (Nat.zero_le _)
  have hd : (Arr.rowsImpl d).map (·.toInt) = Array.ofFn fun i : Fin m.toNat => (d.get i).toInt := by
    rw [Arr.rowsImpl_eq]; ext <;> simp
  simpa only [hd, hp, Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] using this

/-- `depthBadAt` reads only the `fuel` rows and depths from `j` on: two arrays alike there scan alike. -/
theorem depthBadAt_congr {α : Type} (ar : α → Nat) {rs rs' : Array α} {ds ds' : Array Int} (base : Int) :
    ∀ fuel j j' st, (∀ k < fuel, rs[j + k]? = rs'[j' + k]? ∧ ds[j + k]?.getD 0 = ds'[j' + k]?.getD 0) →
      (depthBadAt ar rs ds base fuel j st = none ↔ depthBadAt ar rs' ds' base fuel j' st = none)
  | 0, _, _, _, _ => by simp [depthBadAt]
  | fuel + 1, j, j', st, h => by
    obtain ⟨h1, h2⟩ := h 0 (by omega)
    simp only [Nat.add_zero] at h1 h2
    have ih := @depthBadAt_congr α ar rs rs' ds ds' base fuel (j + 1) (j' + 1)
    have hk : ∀ k < fuel, rs[j + 1 + k]? = rs'[j' + 1 + k]? ∧ ds[j + 1 + k]?.getD 0 = ds'[j' + 1 + k]?.getD 0 :=
      fun k hk => by
        have := h (k + 1) (by omega)
        rwa [show j + (k + 1) = j + 1 + k by omega, show j' + (k + 1) = j' + 1 + k by omega] at this
    by_cases hj : j < rs.size
    · have hj' : j' < rs'.size := by
        refine Nat.lt_of_not_le fun c => ?_
        rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_none c] at h1; cases h1
      have e : rs[j] = rs'[j'] := by
        rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj'] at h1; exact Option.some.inj h1
      simp only [depthBadAt, dif_pos hj, dif_pos hj', e, h2]
      split
      · exact ih _ hk
      · simp
    · have hj' : ¬ j' < rs'.size := by
        intro c
        rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_getElem c] at h1; cases h1
      simp only [depthBadAt, dif_neg hj, dif_neg hj']

/-- `depthBadAt` stops at the end of the array: `fuel` past it reads nothing more. -/
theorem depthBadAt_min {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (base : Int) :
    ∀ fuel j st, depthBadAt ar rs ds base fuel j st = depthBadAt ar rs ds base (min fuel (rs.size - j)) j st
  | 0, _, _ => by simp
  | fuel + 1, j, st => by
    by_cases hj : j < rs.size
    · rw [show min (fuel + 1) (rs.size - j) = min fuel (rs.size - (j + 1)) + 1 by omega]
      simp only [depthBadAt, dif_pos hj]
      split
      · exact depthBadAt_min ar rs ds base fuel (j + 1) _
      · rfl
    · rw [show min (fuel + 1) (rs.size - j) = 0 by omega]
      simp [depthBadAt, dif_neg hj]

/-- **The depth clause of a cell is a clause of its slices**: the scan of cell `i` over the payload (`r` its rows, `e`
their depths) passes iff the scan of the cell's own rows and depths, based at its first depth, passes. -/
theorem depthBadAt_cell {α : Type} {o : Bool} {n m : USize} (ar : α → Nat) (r : Fin m.toNat → α)
    (e : Fin m.toNat → Int) (lo hi : ColB o .i64 n) (i : Fin n.toNat) :
    depthBadAt ar (Array.ofFn r) (Array.ofFn e)
      ((Array.ofFn e)[((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat]?.getD 0)
      (((ColB.rowsImpl hi)[i.1]?.getD 0).toInt.toNat - ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat)
      ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat [] = none ↔
    depthBadAt ar (sliceRows lo hi i r).toArray (sliceRows lo hi i e).toArray ((sliceRows lo hi i e).headD 0)
      (sliceRows lo hi i r).length 0 [] = none := by
  rw [sliceRows_eq, sliceRows_eq]
  generalize ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat = a
  generalize ((ColB.rowsImpl hi)[i.1]?.getD 0).toInt.toNat = b
  by_cases hab : b - a = 0
  · rw [hab]; simp [depthBadAt]
  have hk : ∀ k < b - a, (Array.ofFn r)[a + k]? = (((Array.ofFn r).toList.drop a).take (b - a)).toArray[0 + k]? ∧
      (Array.ofFn e)[a + k]?.getD 0 = (((Array.ofFn e).toList.drop a).take (b - a)).toArray[0 + k]?.getD 0 := by
    intro k hk
    simp only [List.getElem?_toArray, List.getElem?_take, List.getElem?_drop, Array.getElem?_toList, Nat.zero_add,
      if_pos hk]
    constructor <;> (try trivial) <;> rfl
  have hb : (Array.ofFn e)[a]?.getD 0 = (((Array.ofFn e).toList.drop a).take (b - a)).headD 0 := by
    have := (hk 0 (by omega)).2
    simp only [Nat.add_zero, Nat.zero_add] at this
    rw [this]; generalize ((Array.ofFn e).toList.drop a).take (b - a) = l; cases l <;> rfl
  rw [hb, depthBadAt_congr ar _ (b - a) a 0 [] hk, depthBadAt_min]
  simp only [List.size_toArray, List.length_take, List.length_drop, Array.length_toList, Array.size_ofFn,
    Nat.sub_zero]
  rw [show min (b - a) (min (b - a) (m.toNat - a)) = min (b - a) (m.toNat - a) by omega]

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
theorem treeCheck_fix_cell {o : Bool} {F : Lang.PF Obj true} {n m : USize} {lo hi : ColB o .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {P : Fin n.toNat → Bool}
    (h : ValsB.treeCheck (A := .fix F) (⟨m, lo, hi, d, f⟩ : ValsB o (.fix F) n) P = .ok ()) :
    cellTreeBad F lo hi f P = none := by
  cases hb : cellTreeBad F lo hi f P with
  | none => rfl
  | some i => unfold ValsB.treeCheck at h; simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- **`treeCheck ⟹ TreeOK`**: a `fix F` side that passes `ValsB.treeCheck` has every cell `P` owns one tree of its shape
rows, the `TreeOK` clause of `ValsB.WFOn`. -/
theorem treeCheck_fix_treeOK {o : Bool} {F : Lang.PF Obj true} {n m : USize} {lo hi : ColB o .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {P : Fin n.toNat → Bool}
    (h : ValsB.treeCheck (A := .fix F) (⟨m, lo, hi, d, f⟩ : ValsB o (.fix F) n) P = .ok ()) (i : Fin n.toNat)
    (hp : P i = true) : TreeOK F.Sh.2 (sliceRows lo hi i (Lang.PF.row f)) :=
  cellTreeBad_none (treeCheck_fix_cell h) i hp

/-- A table that passes `Tab.treeCheck` passes it on its value side. -/
theorem Tab.treeCheck_val {k v : Obj} {R : Tab k v} (h : R.treeCheck = .ok ()) :
    ValsB.treeCheck R.val (fun _ => true) = .ok () := by
  unfold Tab.treeCheck at h
  cases hk : ValsB.treeCheck R.key (fun _ => true) with
  | error e => simp [bind, Except.bind, hk] at h
  | ok u => simpa [bind, Except.bind, hk] using h

/-- A table whose value side is `fix F` and that passes `Tab.treeCheck` has each value cell one tree. -/
theorem Tab.treeCheck_ok {k : Obj} {F : Lang.PF Obj true} {R : Tab k (.fix F)} (h : R.treeCheck = .ok ())
    (i : Fin R.n.toNat) : match R.val with
      | ⟨_, lo, hi, _, f⟩ => TreeOK F.Sh.2 (sliceRows lo hi i (Lang.PF.row f)) := by
  have := Tab.treeCheck_val h
  rcases R with ⟨n, key, ⟨m, lo, hi, d, f⟩⟩
  exact treeCheck_fix_treeOK this i rfl

/-! ### Preorder slices of a node (FIXF-11g)

Over a plain row list `rows` whose rows are one tree (`TreeOK`): the node at position `p` owns the run of rows
`rowSlice rows p sz`, `sz` the length `treeNeed` consumes from `p`; that run is again one tree, `row :: children`, the
children being `rowSlices rows (p+1) szs`, each starting where the previous one ends. -/

/-- The `sz` rows from position `p` on. -/
def rowSlice {S : Type} (rows : List S) (p sz : Nat) : List S := (rows.drop p).take sz

/-- The slices of sizes `szs` at consecutive offsets `c, c + s₀, c + s₀ + s₁, …`. -/
def rowSlices {S : Type} (rows : List S) : Nat → List Nat → List (List S)
  | _, [] => []
  | c, s :: ss => rowSlice rows c s :: rowSlices rows (c + s) ss

/-- Consecutive slices concatenate to the one slice of the total size. -/
theorem rowSlices_flatten {S : Type} (rows : List S) :
    ∀ (szs : List Nat) (c : Nat), (rowSlices rows c szs).flatten = rowSlice rows c szs.sum
  | [], c => by simp [rowSlices, rowSlice]
  | s :: ss, c => by
    rw [rowSlices, List.flatten_cons, rowSlices_flatten rows ss (c + s), List.sum_cons]
    simp only [rowSlice, List.take_add, List.drop_drop]

/-- Trees laid end to end at `c` are the consecutive slices of their own lengths. -/
theorem rowSlices_of_flatten {S : Type} (rows : List S) :
    ∀ (ts : List (List S)) (c : Nat) (rest : List S), rows.drop c = ts.flatten ++ rest →
      rowSlices rows c (ts.map List.length) = ts
  | [], _, _, _ => rfl
  | t :: ts, c, rest, h => by
    rw [List.flatten_cons, List.append_assoc] at h
    have h2 : rows.drop (c + t.length) = ts.flatten ++ rest := by
      rw [← List.drop_drop, h, List.drop_left]
    rw [List.map_cons, rowSlices, rowSlices_of_flatten rows ts _ rest h2]
    simp [rowSlice, h]

/-- A slice of a slice is the slice at the summed offset, when it fits. -/
theorem rowSlice_rowSlice {S : Type} (rows : List S) (a n u sz : Nat) (h : u + sz ≤ n) :
    rowSlice (rowSlice rows a n) u sz = rowSlice rows (a + u) sz := by
  simp only [rowSlice, List.drop_take, List.take_take, List.drop_drop]
  rw [show min sz (n - u) = sz by omega]

/-- **A tree slice splits**: a `TreeOK` slice at `p` is its row `r` followed by the consecutive child slices from
`p + 1`, each `TreeOK`, `ar r` of them. -/
theorem treeSlice_cons {S : Type} (ar : S → Nat) (rows : List S) (p sz : Nat) (h : TreeOK ar (rowSlice rows p sz)) :
    ∃ (r : S) (szs : List Nat), rows[p]? = some r ∧ szs.length = ar r ∧
      (rowSlice rows p sz).length = 1 + szs.sum ∧
      rowSlice rows p sz = r :: (rowSlices rows (p + 1) szs).flatten ∧
      ∀ c ∈ rowSlices rows (p + 1) szs, TreeOK ar c := by
  generalize ht : rowSlice rows p sz = t at h
  cases t with
  | nil => simp [TreeOK, treeNeed] at h
  | cons r l' =>
    have h' : treeNeed ar (ar r) l' = some 0 := by simpa [TreeOK, treeNeed] using h
    obtain ⟨ts, hl, hflat, hok⟩ := treeNeed_split ar l' _ h'
    obtain ⟨rest, hrest⟩ : ∃ rest, rest = (rows.drop p).drop sz := ⟨_, rfl⟩
    have hd : rows.drop p = r :: (ts.flatten ++ rest) := by
      rw [← hflat, ← List.cons_append, ← ht, rowSlice, hrest, List.take_append_drop]
    have hd1 : rows.drop (p + 1) = ts.flatten ++ rest := by
      rw [show rows.drop (p + 1) = (rows.drop p).drop 1 by rw [List.drop_drop, Nat.add_comm], hd]; simp
    have hs := rowSlices_of_flatten rows ts (p + 1) _ hd1
    have hsum : (ts.map List.length).sum = l'.length := by
      rw [hflat, List.length_flatten]
    refine ⟨r, ts.map List.length, ?_, by simp [hl], by simp [hsum, Nat.add_comm], ?_, ?_⟩
    · have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    · rw [hs, ← hflat]
    · rw [hs]; exact hok

/-- **Every node owns a tree slice**: in one tree `rows`, the rows from position `p < length` on start with one tree. -/
theorem treeSlice_exists {S : Type} (ar : S → Nat) (rows : List S) (hok : TreeOK ar rows) (p : Nat)
    (hp : p < rows.length) : ∃ sz, TreeOK ar (rowSlice rows p sz) := by
  have e := treeNeed_append ar (rows.take p) (rows.drop p) 1
  rw [List.take_append_drop] at e
  unfold TreeOK at hok
  rw [e] at hok
  cases hk : treeNeed ar 1 (rows.take p) with
  | none => simp [hk] at hok
  | some k =>
    rw [hk] at hok
    have hok : treeNeed ar k (rows.drop p) = some 0 := hok
    cases k with
    | zero =>
      rw [List.drop_eq_getElem_cons hp] at hok; simp [treeNeed] at hok
    | succ k =>
      obtain ⟨ts, hl, hflat, hts⟩ := treeNeed_split ar _ _ hok
      cases ts with
      | nil => simp at hl
      | cons t ts =>
        refine ⟨t.length, ?_⟩
        rw [rowSlice, hflat, List.flatten_cons, List.take_left]
        exact hts t (by simp)

/-- **The size is unique**: two `TreeOK` slices at one position have one length (`treeNeed_prefix`). -/
theorem treeSlice_length_unique {S : Type} (ar : S → Nat) (rows : List S) (p a b : Nat)
    (ha : TreeOK ar (rowSlice rows p a)) (hb : TreeOK ar (rowSlice rows p b)) :
    (rowSlice rows p a).length = (rowSlice rows p b).length := by
  have := treeNeed_prefix ar (rowSlice rows p a) (rowSlice rows p b) ((rows.drop p).drop a) ((rows.drop p).drop b) 1
    (by simp only [rowSlice, List.take_append_drop]) ha hb
  rw [this]

end Rel
