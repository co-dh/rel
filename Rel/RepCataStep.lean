module

public import Rel.RepLevels
public import Rel.RepCata
public import Rel.RepAlpha
public import Rel.RepCanon
public import Rel.RepCols
public import Rel.RepTabCompBase

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! Specs of the kernel steps of `Tab.cataRelStep` (`Rel/Run/Cata.lean`), read off `Tab.levels` (`levels_wf`). -/

namespace Rel
open Rel.Kernel Rel.Verify Enc Rel.Rep

/-- **`Levels.bounds` from the first words** (`levels_wf`): with `Fs` the first sorted row of each level (word `j` of
`L.first` is `Fs[j]`) and `N` the node count, level `l` starts at `Fs[l]` and ends at `Fs[l+1]`, `N` at the last level. -/
theorem Levels.bounds_eq {L : Levels} {Fs : List Nat} {N : Nat} {dep : Nat → Nat} (hT : L.T.toNat = N)
    (hnl : L.nlev = Fs.length)
    (hfw : ∀ j (hj : j < Fs.length), (raw .i64 L.nlev.toUSize L.first)[j]?.getD 0 = Fs[j].toUInt64)
    (hmono : ∀ a b, a ≤ b → b < N → dep a ≤ dep b)
    (hFs : ∀ j (hj : j < Fs.length), Fs[j] < N ∧ dep Fs[j] = j ∧ ∀ q < Fs[j], dep q ≠ j)
    (l : Nat) (hl : l < Fs.length) :
    ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat = Fs[l] ∧ a'.toNat = (Fs ++ [N]).getD (l + 1) 0 ∧
      c.toNat = (Fs ++ [N]).getD (l + 1) 0 - Fs[l] := by
  have hN : N < USize.size := by rw [← hT]; exact L.T.toNat_lt_size
  have hlt : ∀ j (hj : j < Fs.length), Fs[j] < N := fun j hj => (hFs j hj).1
  have hup : Fs[l] < (Fs ++ [N]).getD (l + 1) 0 ∧ (Fs ++ [N]).getD (l + 1) 0 ≤ N := by
    by_cases h : l + 1 < Fs.length
    · have e : (Fs ++ [N]).getD (l + 1) 0 = Fs[l + 1] := by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h]; simp [h]
      rw [e]
      refine ⟨Decidable.byContradiction fun hc => ?_, Nat.le_of_lt (hlt _ h)⟩
      have := hmono _ _ (by omega : Fs[l + 1] ≤ Fs[l]) (hlt l hl)
      rw [(hFs (l + 1) h).2.1, (hFs l hl).2.1] at this; omega
    · have e : (Fs ++ [N]).getD (l + 1) 0 = N := by
        have : l + 1 = Fs.length := by omega
        simp [List.getD_eq_getElem?_getD, this]
      rw [e]; exact ⟨hlt l hl, Nat.le_refl _⟩
  have hU : USize.size ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]
  have hw : ∀ j (hj : j < Fs.length), ((raw .i64 L.nlev.toUSize L.first).getD j 0).toUSize.toNat = Fs[j] := fun j hj => by
    rw [Array.getD_eq_getD_getElem?, hfw j hj, UInt64.toNat_toUSize, UInt64.toNat_ofNat_of_lt' (by have := hlt j hj; have : UInt64.size = 2 ^ 64 := rfl; omega)]
    exact Nat.mod_eq_of_lt (by have := hlt j hj; have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)
  generalize hf : raw .i64 L.nlev.toUSize L.first = f at hw
  have ha : (f.getD l 0).toUSize.toNat = Fs[l] := hw l hl
  obtain ⟨a', hae, hat⟩ : ∃ a' : USize, (if l + 1 < L.nlev then (f.getD (l + 1) 0).toUSize else L.T) = a' ∧
      a'.toNat = (Fs ++ [N]).getD (l + 1) 0 := by
    by_cases h : l + 1 < Fs.length
    · refine ⟨_, if_pos (by omega), ?_⟩
      rw [hw (l + 1) h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]; simp [h]
    · refine ⟨_, if_neg (by omega), ?_⟩
      have : l + 1 = Fs.length := by omega
      rw [hT]; simp [List.getD_eq_getElem?_getD, this]
  have hle : (f.getD l 0).toUSize ≤ a' := by rw [USize.le_iff_toNat_le, ha, hat]; omega
  refine ⟨(f.getD l 0).toUSize, a' - (f.getD l 0).toUSize, a', ?_, ha, hat, ?_⟩
  · unfold Levels.bounds
    rw [if_neg (by omega)]
    simp only [hf, hae]
    rw [if_neg (by rw [USize.lt_iff_toNat_lt, hat, ha]; omega)]
    rfl
  · rw [USize.toNat_sub_of_le _ _ hle, ha, hat]

/-- **The index column `ix` of a level**: word `r` of `colMap .first c p p (+ a)` over `Arr.pos c` is `a + r`. -/
theorem levelIx_word {c T a : USize} {p : Arr .i64 c} {ix : Enc} (hp : Arr.pos c = .ok p)
    (hix : colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)] = .ok ix) (hc : c.toNat < 2 ^ 63)
    (haT : a.toNat + c.toNat ≤ T.toNat) (r : Nat) (hr : r < c.toNat) :
    ((raw .i64 c ix)[r]?.getD 0).toNat = a.toNat + r := by
  have hpos := Arr.pos_ixOn hp hc ⟨r, hr⟩
  obtain ⟨w, hw, hixr⟩ := colMap_first_chain hix r hr
  have hw' : w = a.toUInt64 + (raw .i64 c p.enc)[r]?.getD 0 := by
    simp [chain, Op.eval] at hw; exact hw.symm
  have hixw : (raw .i64 c ix)[r]?.getD 0 = w := by simp [hixr]
  have hU : USize.size ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]
  have hTs := T.toNat_lt_size
  rw [hixw, hw', UInt64.toNat_add, USize.toNat_toUInt64, hpos]
  have : UInt64.size = 2 ^ 64 := rfl
  exact Nat.mod_eq_of_lt (by omega)

/-- **A level's column gathered from a sorted-row column** (`ms`, `sl` of `Tab.cataRelStep`): word `r` of
`kgather c ix T E` is word `a + r` of `E`. -/
theorem levelGather_word {c T a : USize} {p : Arr .i64 c} {ix E o : Enc} (hp : Arr.pos c = .ok p)
    (hix : colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)] = .ok ix) (hc : c.toNat < 2 ^ 63)
    (haT : a.toNat + c.toNat ≤ T.toNat) (hg : kgather c ix T E = .ok o) (hn : hasNul E = false) (r : Nat)
    (hr : r < c.toNat) : (raw .i64 c o)[r]?.getD 0 = (raw .i64 T E)[a.toNat + r]?.getD 0 := by
  obtain ⟨-, hw⟩ := kgather_word hg hn r hr
  rw [hw, levelIx_word hp hix hc haT r hr]

/-- **`Tab.levelShapes`, row by row**: row `r` of the shape columns is the shape row of payload row `L.row[a + r]`, the
node of sorted row `a + r` (`ix` words `a + r`, `kgather` of `L.row`, `ValsB.gather` of `S`). -/
theorem Tab.levelShapes_row {F : Lang.PF Obj true} {m : USize} {S : Lang.PF.Cols false F m} {L : Levels} {a c : USize}
    {Sl : Lang.PF.Cols false F c} (h : Tab.levelShapes S L a c = .ok Sl) (hc : c.toNat < 2 ^ 63)
    (hn : hasNul L.row = false) (haT : a.toNat + c.toNat ≤ L.T.toNat) (r : Fin c.toNat) :
    ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[a.toNat + r.1]?.getD 0).toNat = i.1 ∧
      Lang.PF.row Sl r = Lang.PF.row S i := by
  unfold Tab.levelShapes at h
  obtain ⟨p, hp, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ix, hix, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨rr, hr, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨y, hy, h⟩ := Except.bind_eq_ok'.1 h
  have hSl : Lang.PF.ofV y = Sl := Except.ok.inj h
  have hixn := levelIx_word hp hix hc haT r.1 r.2
  obtain ⟨hlt, hrw⟩ := kgather_word hr hn r.1 r.2
  obtain ⟨i, hi, hrow⟩ := ValsB.gather_row (Lang.PF.toV S) hy r
  refine ⟨i, ?_, ?_⟩
  · rw [← hi, hrw, hixn]
  · rw [← hSl, Lang.PF.ofV_row, hrow, Lang.PF.toV_row]

/-- **The TU/TL shape gathers keep `Lang.PF.WFOn`** (`ofV (ValsB.gather k ix (toV Sl))` of `Tab.cataRelStep`): `toV`, `Vals.gather` (every
index is in range) and `ofV` each keep it. -/
theorem shapeGather_wf {F : Lang.PF Obj true} {c : USize} {Sl : Lang.PF.Cols false F c} {k : USize} {ix : Enc}
    {y : ValsB false (F.app fun _ => .one) k} (h : ValsB.gather k ix (Lang.PF.toV Sl) = .ok y)
    (hS : Lang.PF.WFOn Sl fun _ => True) : Lang.PF.WFOn (Lang.PF.ofV (G := F) y) fun _ => True :=
  Lang.PF.ofV_wf y _ (Vals.gather_wf h (Lang.PF.toV_wf Sl _ hS))

/-- **`Tab.levelShapes` keeps `Lang.PF.WFOn`**: by `shapeGather_wf` (`hS` of `Tab.rollF_wf`). -/
theorem Tab.levelShapes_wf {F : Lang.PF Obj true} {m : USize} {S : Lang.PF.Cols false F m} {L : Levels} {a c : USize}
    {Sl : Lang.PF.Cols false F c} (h : Tab.levelShapes S L a c = .ok Sl) (hS : Lang.PF.WFOn S fun _ => True) :
    Lang.PF.WFOn Sl fun _ => True := by
  unfold Tab.levelShapes at h
  obtain ⟨p, hp, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨ix, hix, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨rr, hr, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨y, hy, h⟩ := Except.bind_eq_ok'.1 h
  rw [← Except.ok.inj h]
  exact shapeGather_wf hy hS

/-- **The arity words `ms` of a level are the `X` counts of its shape rows**: word `r` of `ms = kgather c ix L.T L.m` is
`F.Sh.2` of row `r` of `Tab.levelShapes` (`har` is `levels_arity`). -/
theorem levelArity_word {F : Lang.PF Obj true} {m : USize} {S : Lang.PF.Cols false F m} {L : Levels} {a c : USize}
    {Sl : Lang.PF.Cols false F c} {p : Arr .i64 c} {ix ms : Enc} (hSl : Tab.levelShapes S L a c = .ok Sl)
    (hp : Arr.pos c = .ok p) (hix : colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)] = .ok ix)
    (hms : kgather c ix L.T L.m = .ok ms) (hc : c.toNat < 2 ^ 63) (hn : hasNul L.row = false) (hnm : hasNul L.m = false)
    (haT : a.toNat + c.toNat ≤ L.T.toNat)
    (har : ∀ q < L.T.toNat, ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[q]?.getD 0).toNat = i.1 ∧
      (raw .i64 L.T L.m)[q]?.getD 0 = (F.Sh.2 (Lang.PF.row S i)).toUInt64 ∧ F.Sh.2 (Lang.PF.row S i) < 2 ^ 63)
    (r : Fin c.toNat) :
    (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64 := by
  obtain ⟨i, h1, h2⟩ := Tab.levelShapes_row hSl hc hn haT r
  obtain ⟨i', h1', h2', -⟩ := har (a.toNat + r.1) (by have := r.2; omega)
  have : i = i' := Fin.ext (by omega)
  subst this
  rw [levelGather_word hp hix hc haT hms hnm r.1 r.2, h2', h2]

/-- **A selection `whereCol c (colMap op c ms (colConst c k))`** (`on k op` of `Tab.cataRelStep`): with `op x k = 1`
exactly where `P x` and `0` elsewhere, it lists the positions `i < c` with `P ms[i]`, ascending. -/
theorem onSel_spec {op : Op} {c K : USize} {ms kk o' o : Enc} {k : UInt64} {P : UInt64 → Bool}
    (hP : ∀ x, op.eval x k = .ok (if P x then 1 else 0)) (hkk : colConst c k = .ok kk)
    (hcm : ∀ i < c.toNat, op.eval ((raw .i64 c ms)[i]?.getD 0) ((raw .i64 c kk)[i]?.getD 0) = .ok ((raw .i64 c o')[i]?.getD 0))
    (hw : whereCol c o' = .ok (K, o)) :
    (raw .i64 K o).toList.map UInt64.toNat = (List.range c.toNat).filter fun i => P ((raw .i64 c ms)[i]?.getD 0) := by
  have hb : ∀ i < c.toNat, (raw .i64 c o')[i]?.getD 0 = if P ((raw .i64 c ms)[i]?.getD 0) then 1 else 0 := fun i hi => by
    have := hcm i hi
    rw [(colConst_get hkk).2 i hi, hP] at this
    exact (Except.ok.inj this).symm
  rw [whereCol_spec hw (fun i hi => by rw [hb i hi]; split <;> decide)]
  refine List.filter_congr fun i hi => ?_
  rw [hb i (List.mem_range.1 hi)]
  by_cases hp : P ((raw .i64 c ms)[i]?.getD 0) <;> simp [hp]

/-- **`on k .eq`**: the positions `i` with `ms[i] = k`. -/
theorem onEq_spec {c K : USize} {ms kk o' o : Enc} {k : UInt64} (hms : hasNul ms = false) (hkk : colConst c k = .ok kk)
    (hm : colMap .eq c ms kk = .ok o') (hw : whereCol c o' = .ok (K, o)) :
    (raw .i64 K o).toList.map UInt64.toNat = (List.range c.toNat).filter fun i => (raw .i64 c ms)[i]?.getD 0 == k :=
  onSel_spec (P := (· == k)) (fun x => by simp [Op.eval, Op.w]) hkk
    (fun i hi => (colMap_raw hm (hF := Or.inl rfl)).2.2.2 i hi) hw

/-- **`on k .gt`** over words below `2^63` (arities): the positions `i` with `k < ms[i]`. -/
theorem onGt_spec {c K : USize} {ms kk o' o : Enc} {k : UInt64} (hk : k.toNat < 2 ^ 63) (hms : hasNul ms = false)
    (hb : ∀ i < c.toNat, ((raw .i64 c ms)[i]?.getD 0).toNat < 2 ^ 63) (hkk : colConst c k = .ok kk)
    (hm : colMap .gt c ms kk = .ok o') (hw : whereCol c o' = .ok (K, o)) :
    (raw .i64 K o).toList.map UInt64.toNat = (List.range c.toNat).filter fun i => k.toNat < ((raw .i64 c ms)[i]?.getD 0).toNat := by
  rw [onSel_spec (P := fun x => decide (k.toInt64 < x.toInt64)) (op := .gt) (fun x => by simp [Op.eval, Op.w, Op.i]) hkk
    (fun i hi => (colMap_raw hm (hF := Or.inl rfl)).2.2.2 i hi) hw]
  refine List.filter_congr fun i hi => ?_
  have := hb i (List.mem_range.1 hi)
  generalize (raw .i64 c ms)[i]?.getD 0 = x at this ⊢
  have e : ∀ y : UInt64, y.toNat < 2 ^ 63 → y.toInt64.toInt = y.toNat := fun y hy => by
    show y.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [UInt64.toNat_toBitVec]; omega)]; rfl
  simp only [decide_eq_decide, Int64.lt_iff_toInt_lt, e _ hk, e _ this]
  omega

/-- **A shift by a constant** (`colMap .add` of a column and `colConst a`): word `i` is the word plus `a` (the key shift
of `Tab.cataRelStep` and the `+ a'` of the child keys). -/
theorem shift_word {n : USize} {x kk e : Enc} {a : UInt64} (hc : colConst n a = .ok kk) (hm : colMap .add n x kk = .ok e)
    (i : Nat) (hi : i < n.toNat) : (raw .i64 n e)[i]?.getD 0 = (raw .i64 n x)[i]?.getD 0 + a := by
  have h := (colMap_raw hm (hF := Or.inl rfl)).2.2.2 i hi
  rw [(colConst_get hc).2 i hi] at h
  simp only [Op.eval, Except.ok.injEq] at h
  exact h.symm

/-- **The key shift as `Int64` rows**: `Arr.of` of a shifted key column has row `i` the key row plus `a`. -/
theorem shiftKey_row {n : USize} {x y : Arr .i64 n} {a : UInt64} {kk e : Enc} {w : String} (hc : colConst n a = .ok kk)
    (hm : colMap .add n x.enc kk = .ok e) (hy : Arr.of .i64 n e w = .ok y) (i : Fin n.toNat) :
    y.get i = x.get i + a.toInt64 := by
  rw [Arr.get_i64, Arr.get_i64, Arr.of_enc hy, shift_word hc hm i.1 i.2]; rfl

/-- **The child keys `ck`** of `Tab.cataRelStep`: `colMap .add` of `kgather nu pu c sl` and `colConst nu a'` has word `j`
the word `sl[pu[j]]` of the selected position `pu[j] < c`, plus `a'`. -/
theorem childKey_word {nu c : USize} {pu sl g kc ck : Enc} {a' : UInt64} (hsl : hasNul sl = false)
    (hg : kgather nu pu c sl = .ok g) (hkc : colConst nu a' = .ok kc) (hck : colMap .add nu g kc = .ok ck) (j : Nat)
    (hj : j < nu.toNat) :
    (raw .i64 nu ck)[j]?.getD 0 = (raw .i64 c sl)[((raw .i64 nu pu)[j]?.getD 0).toNat]?.getD 0 + a' ∧
      ((raw .i64 nu pu)[j]?.getD 0).toNat < c.toNat := by
  obtain ⟨hlt, hw⟩ := kgather_word hg hsl j hj
  exact ⟨by rw [shift_word hkc hck j hj, hw], hlt⟩

/-- A constant count `d` below `m` sums to `d * m`. -/
theorem sum_range_const {f : Nat → Nat} {d : Nat} : ∀ m, (∀ j < m, f j = d) → ((List.range m).map f).sum = d * m
  | 0, _ => rfl
  | m + 1, h => by
    simp [List.range_succ, sum_range_const m fun j hj => h j (by omega), h m (Nat.lt_succ_self m), Nat.mul_succ]

/-- **`Tab.rollF` at a constant count** (`d = 0` the leaves, `d = 1` the nodes with one child): row `i` is shape row `i`
filled by the `d` children from child row `d * i` on. -/
theorem Tab.rollF_row_const {B : Obj} {b : Bool} {F : Lang.PF Obj b} {n k : USize} (S : Lang.PF.Cols false F n)
    (C : Vals B k) (R : Vals (F.app fun _ => B) n) (h : Tab.rollF S C = .ok R) (hC : Vals.WF C) (d : Nat)
    (hd : ∀ j < n.toNat, Lang.PF.cntAt S j = d) (hs : d * n.toNat < 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (i : Fin n.toNat) :
    ValsB.row R i = F.toEl (F.join (Lang.PF.row S i) (Vals.rowsAt C (d * i.1) (F.Sh.2 (Lang.PF.row S i)))
      (Vals.rowsAt_length C _ _)) := by
  have e := Tab.rollF_row S C R h hC (by rw [sum_range_const _ hd]; exact hs) h64 i
  have hi : ((List.range i.1).map (Lang.PF.cntAt S)).sum = d * i.1 :=
    sum_range_const _ fun j hj => hd j (Nat.lt_trans hj i.2)
  generalize ((List.range i.1).map (Lang.PF.cntAt S)).sum = s at e hi
  subst hi; exact e

/-- **`big = 0`**: the count `K` of `on k .gt` is `0` iff no word of `ms` exceeds `k`. -/
theorem onGt_zero {c K : USize} {ms kk o' o : Enc} {k : UInt64} (hk : k.toNat < 2 ^ 63) (hms : hasNul ms = false)
    (hb : ∀ i < c.toNat, ((raw .i64 c ms)[i]?.getD 0).toNat < 2 ^ 63) (hkk : colConst c k = .ok kk)
    (hm : colMap .gt c ms kk = .ok o') (hw : whereCol c o' = .ok (K, o)) :
    K = 0 ↔ ∀ i < c.toNat, ((raw .i64 c ms)[i]?.getD 0).toNat ≤ k.toNat := by
  have h := onGt_spec hk hms hb hkk hm hw
  have hl := congrArg List.length h
  rw [List.length_map, Array.length_toList, whereCol_size hw] at hl
  rw [← USize.toNat_inj, USize.toNat_zero, hl, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp only [List.mem_range, decide_eq_true_eq, Nat.not_lt]

/-- **A tree has no row owing more children than it has rows**: with `k` owed at the start and `m` at the end, `k` and
every row's count are at most the rows left plus `m` (the owed count falls by one per row). -/
theorem treeNeed_ar_le {S : Type} (ar : S → Nat) : ∀ (l : List S) (k m : Nat), treeNeed ar k l = some m →
    k ≤ l.length + m ∧ ∀ x ∈ l, ar x ≤ l.length + m
  | [], k, m, h => by simp only [treeNeed, Option.some.injEq] at h; simp [h]
  | s :: l, 0, m, h => by simp [treeNeed] at h
  | s :: l, k + 1, m, h => by
    simp only [treeNeed] at h
    obtain ⟨h1, h2⟩ := treeNeed_ar_le ar l (k + ar s) m h
    refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [List.length_cons]; omega
    · have := h2 x hx; simp only [List.length_cons]; omega

theorem TreeOK_ar_le {S : Type} {ar : S → Nat} {l : List S} (h : TreeOK ar l) : ∀ x ∈ l, ar x ≤ l.length :=
  fun x hx => by have := (treeNeed_ar_le ar l 1 0 h).2 x hx; omega

theorem sliceRows_mem {α : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat) (r : Fin m.toNat → α)
    (j : Fin m.toNat) (h1 : (ColB.get lo i).toInt ≤ (j.1 : Int)) (h2 : (j.1 : Int) < (ColB.get hi i).toInt) :
    r j ∈ sliceRows lo hi i r := by
  simp only [sliceRows, List.mem_filterMap]
  exact ⟨j, List.mem_finRange j, by simp [h1, h2]⟩

theorem sliceRows_length_le {α : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat)
    (r : Fin m.toNat → α) : (sliceRows lo hi i r).length ≤ m.toNat := by
  have := List.length_filterMap_le (fun j : Fin m.toNat =>
    if (ColB.get lo i).toInt ≤ (j.1 : Int) ∧ (j.1 : Int) < (ColB.get hi i).toInt then some (r j) else none)
    (List.finRange m.toNat)
  simpa [sliceRows] using this

/-- **The arity words of `Tab.levels`** (`L.m`, item 1): sorted row `q` has payload row `i < m` (word `L.row[q]`) and arity word
the `X` count `F.Sh.2` of that shape row, so `kgather` of `L.m` at `a + r` is the arity of `Tab.levelShapes_row`'s row `r`. -/
theorem levels_arity {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {L : Levels} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (htc : ValsB.treeCheck (A := .fix F) (⟨m, lo, up, d, S⟩ : ValsB false (.fix F) n) (fun _ => true) = .ok ())
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (h : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    ∀ q < L.T.toNat, ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[q]?.getD 0).toNat = i.1 ∧
      (raw .i64 L.T L.m)[q]?.getD 0 = (F.Sh.2 (Lang.PF.row S i)).toUInt64 ∧ F.Sh.2 (Lang.PF.row S i) < 2 ^ 63 := by
  obtain ⟨g, Fs, hg, hT, -, -, -, -, -, -, hq⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf htc hs h
  obtain ⟨-, -, hbd, -, htr⟩ := hwf
  have hb : ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i) := by
    intro i
    subst hSN hEN
    by_cases hi : i < n.toNat
    · have : 0 ≤ (lo.get ⟨i, hi⟩).toInt ∧ (lo.get ⟨i, hi⟩).toInt ≤ (up.get ⟨i, hi⟩).toInt ∧
          (up.get ⟨i, hi⟩).toInt ≤ (m.toNat : Int) := hbd ⟨i, hi⟩ trivial
      rw [cellWord_get lo hi, cellWord_get up hi]
      omega
    · rw [cellWord_nil lo hi, cellWord_nil up hi]; omega
  have hsz : (Lang.PF.rowsImpl S).size = m.toNat := by rw [Lang.PF.rowsImpl_eq]; exact Array.size_ofFn
  have hlen := cellForest_length F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN
    (fun i _ => by have := (hb i).2.2; omega)
  subst hxs
  intro q hqT
  rw [hT] at hqT
  obtain ⟨-, hr, hm, -⟩ := hq q hqT
  have hgq : g.getD q 0 < (cellNodes n.toNat SN fun i => EN i - SN i).length := by
    have := hg.length_eq
    have hmem : g.getD q 0 ∈ g := by rw [List.getD_eq_getElem?_getD]; simp [List.getElem?_eq_getElem (by simp at this; omega : q < g.length)]
    have := List.mem_range.1 (hg.subset hmem)
    omega
  obtain ⟨i, u, hi, hu, hrs, e1, e2⟩ := cellForest_entry F.Sh.2 (Lang.PF.rowsImpl S)
    (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN (fun i _ => by have := (hb i).2.2; omega) hgq
  have hlt : SN i + u < m.toNat := by omega
  have har := fix_ar (F := F) (f := S) (n := n.toNat) (SN := SN) (EN := EN) (ds := Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) hb
    (g.getD q 0) hgq
  refine ⟨⟨SN i + u, hlt⟩, ?_, ?_, ?_⟩
  · rw [hr, e1]
    simp only
    have : SN i + u < 2 ^ 64 := by omega
    rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)]
  · rw [hm, har, e1]
    simp only [Lang.PF.arAt, hlt, ↓reduceDIte]
  · -- the node's slice is one tree (`TreeOK`), so no row owes more children than the slice has rows
    have hbi := hbd ⟨i, hi⟩ trivial
    have hS1 : (ColB.get (o := false) (t := .i64) lo ⟨i, hi⟩).toInt = (SN i : Int) := by
      rw [hSN, cellWord_get lo hi]; exact (Int.toNat_of_nonneg hbi.1).symm
    have hS2 : (ColB.get (o := false) (t := .i64) up ⟨i, hi⟩).toInt = (EN i : Int) := by
      rw [hEN, cellWord_get up hi]; exact (Int.toNat_of_nonneg (Int.le_trans hbi.1 hbi.2.1)).symm
    have hle := (hb i).1
    have hmem := sliceRows_mem (o := false) lo up ⟨i, hi⟩ (Lang.PF.row S) ⟨SN i + u, hlt⟩ (by rw [hS1]; show (SN i : Int) ≤ ((SN i + u : Nat) : Int); omega)
      (by rw [hS2]; show ((SN i + u : Nat) : Int) < (EN i : Int); omega)
    have h1 := TreeOK_ar_le (htr ⟨i, hi⟩ trivial) _ hmem
    have h2 := sliceRows_length_le (o := false) lo up ⟨i, hi⟩ (Lang.PF.row S)
    omega

/-- A sum of naturals as a word is the sum of their words' naturals. -/
theorem sum_toUInt64 : ∀ l : List Nat, l.sum.toUInt64 = (l.map fun x : Nat => x.toUInt64.toNat).sum.toUInt64
  | [] => rfl
  | x :: l => by
    have ih := sum_toUInt64 l
    simp only [List.sum_cons, List.map_cons]
    show UInt64.ofNat (x + l.sum) = UInt64.ofNat (x.toUInt64.toNat + (l.map fun x : Nat => x.toUInt64.toNat).sum)
    rw [UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_toNat]
    exact congrArg (UInt64.ofNat x + ·) ih

/-- **The level starts and the `s` words of `Tab.levels`** (item 2): with `Fs` the first sorted row of each level, level `j`
is `[Fs[j], Fs[j+1])` (`Levels.bounds_eq`, `Fs[nlev]` read as `T`), sorted row `q` has level word `j` with `Fs[j] ≤ q`, and
its `s` word is the sum of the arity words `L.m` of the rows of its level before it. -/
theorem levels_side {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {L : Levels} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (htc : ValsB.treeCheck (A := .fix F) (⟨m, lo, up, d, S⟩ : ValsB false (.fix F) n) (fun _ => true) = .ok ())
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (h : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    ∃ Fs : List Nat, L.nlev = Fs.length ∧
      (∀ l (hl : l < Fs.length), ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat = Fs[l] ∧
        a'.toNat = (Fs ++ [L.T.toNat]).getD (l + 1) 0 ∧ c.toNat = (Fs ++ [L.T.toNat]).getD (l + 1) 0 - Fs[l]) ∧
      (∀ q < L.T.toNat, ∃ j, ∃ hj : j < Fs.length, (raw .i64 L.T L.lev)[q]?.getD 0 = j.toUInt64 ∧ Fs[j] ≤ q ∧
        (raw .i64 L.T L.s)[q]?.getD 0 =
          ((List.range (q - Fs[j])).map fun i => ((raw .i64 L.T L.m)[Fs[j] + i]?.getD 0).toNat).sum.toUInt64) ∧
    ∀ l (hl : l < Fs.length) (q : Nat), Fs[l] ≤ q → q < (Fs ++ [L.T.toNat]).getD (l + 1) 0 →
      (raw .i64 L.T L.lev)[q]?.getD 0 = l.toUInt64 := by
  obtain ⟨g, Fs, hg, hT, -, hmono, hnl, hfw, hFs, hcov, hq⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf htc hs h
  have hge : ∀ l, l < Fs.length → (Fs ++ [L.T.toNat]).getD (l + 1) 0 = Fs.getD (l + 1) xs.length := fun l hl => by
    by_cases h : l + 1 < Fs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, h]
    · simp [List.getD_eq_getElem?_getD, show l + 1 = Fs.length by omega, hT]
  refine ⟨Fs, hnl, fun l hl => ?_, fun q hqT => ?_, fun l hl q h1 h2 => ?_⟩
  · have := Levels.bounds_eq hT hnl hfw hmono hFs l hl
    rw [← hT] at this
    exact this
  rotate_left
  · rw [hge l hl] at h2
    have hNF : ∀ l, Fs.getD (l + 1) xs.length ≤ xs.length := fun l => by
      by_cases h : l + 1 < Fs.length
      · simp [List.getD_eq_getElem?_getD, h]; exact Nat.le_of_lt (hFs _ h).1
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show Fs.length ≤ l + 1 by omega)]
    have hqN : q < xs.length := by have := hNF l; omega
    have := (levels_blk (lev := fun q => (xs.getD (g.getD q 0) (0, 0)).1) hmono hcov hFs hl q).2 ⟨h1, h2⟩
    rw [(hq q hqN).1, this.2]
  rw [hT] at hqT
  obtain ⟨hlev, -, -, hj, hFq, hsw⟩ := hq q hqT
  refine ⟨_, hj, hlev, hFq, ?_⟩
  rw [hsw, sum_toUInt64]
  congr 2
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hlt : Fs[(xs.getD (g.getD q 0) (0, 0)).1] + i < xs.length := by omega
  obtain ⟨-, -, hw, -⟩ := hq _ hlt
  rw [hw]; rfl

end Rel
