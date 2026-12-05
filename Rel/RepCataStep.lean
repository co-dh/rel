module

public import Rel.RepLevels
public import Rel.Lang.Laws.Lambek
public import Rel.RepCata
public import Rel.RepAlpha
public import Rel.RepCanon
public import Rel.RepCols
public import Rel.RepTabCompBase
public import Rel.Lang.GenKSpec
public import Rel.Lang.GenKBits

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! Specs of the kernel steps of `Tab.cataRelStep` (`Rel/Run/Cata.lean`), read off `Tab.levels` (`levels_wf`). -/

namespace Rel.Lang
open scoped Rel.Core.Rel

theorem All2.length_eq {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem All2.append' {α β : Type} {R : α → β → Prop} {l₁ l₁' l₂ l₂'} (h1 : All2 R l₁ l₁') (h2 : All2 R l₂ l₂') :
    All2 R (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

/-- `All2 R` of an append splits along it when the left parts have one length. -/
theorem All2.append_inj {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {l₁' l₂' : List β}, l₁.length = l₁'.length → All2 R (l₁ ++ l₂) (l₁' ++ l₂') →
      All2 R l₁ l₁' ∧ All2 R l₂ l₂'
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | _ :: _, _, _ :: _, _, hl, .cons h1 h2 =>
    let ⟨a, b⟩ := All2.append_inj (Nat.succ.inj hl) h2; ⟨.cons h1 a, b⟩

/-- **`F(R)` is shape equality and `R` on the places**: `x` and `y` are `F(R)`-related when their shape rows agree and the
`X` places are `R`-related one by one. -/
theorem PF.mapDen_split : {b : Bool} → (F : PF Obj b) → {X Y : Type} → (R : Core.Rel X Y) → (x : F.El X) → (y : F.El Y) →
    (F.mapDen R x y ↔ (F.split x).1 = (F.split y).1 ∧ All2 R (F.split x).2 (F.split y).2)
  | _, .one, _, _, _, _, _ => ⟨fun _ => ⟨rfl, .nil⟩, fun _ => rfl⟩
  | _, .const _, _, _, _, _, _ => ⟨fun h => ⟨h, .nil⟩, fun h => h.1⟩
  | _, .X _, _, _, _, _, _ => ⟨fun h => ⟨rfl, .cons h .nil⟩, fun ⟨_, h⟩ => by cases h with | cons h _ => exact h⟩
  | _, .sum f g _, _, _, R, x, y => by
    cases x with
    | inl a =>
      cases y with
      | inl c =>
        refine (Core.Rel.sumMap_inl_inl).trans ((f.mapDen_split R a c).trans ?_)
        simp only [PF.split, Sum.inl.injEq]
      | inr d =>
        exact iff_of_false Core.Rel.sumMap_inl_inr (fun h => nomatch h.1)
    | inr b =>
      cases y with
      | inl c =>
        exact iff_of_false Core.Rel.sumMap_inr_inl (fun h => nomatch h.1)
      | inr d =>
        refine (Core.Rel.sumMap_inr_inr).trans ((g.mapDen_split R b d).trans ?_)
        simp only [PF.split, Sum.inr.injEq]
  | _, .prod f g _, _, _, R, x, y => by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hs, hl⟩ => ?_⟩
    · obtain ⟨e1, l1⟩ := (f.mapDen_split R a c).1 h1
      obtain ⟨e2, l2⟩ := (g.mapDen_split R b d).1 h2
      exact ⟨by simp only [PF.split, e1, e2], All2.append' l1 l2⟩
    · simp only [PF.split, Prod.mk.injEq] at hs hl
      have hlen : (f.split a).2.length = (f.split c).2.length := by
        rw [f.split_len, f.split_len, hs.1]
      obtain ⟨hl1, hl2⟩ := All2.append_inj hlen hl
      exact ⟨(f.mapDen_split R a c).2 ⟨hs.1, hl1⟩, (g.mapDen_split R b d).2 ⟨hs.2, hl2⟩⟩

/-- `F(R)` at `join s ts` relates it to the `join s ds` whose places `ds` are `R`-related to `ts`. -/
theorem PF.mapDen_join {b : Bool} (F : PF Obj b) {X Y : Type} (R : Core.Rel X Y) (s : F.Sh.1) (ts : List X)
    (h : ts.length = F.Sh.2 s) (y : F.El Y) :
    F.mapDen R (F.join s ts h) y ↔ ∃ ds, ∃ hd : ds.length = F.Sh.2 s, y = F.join s ds hd ∧ All2 R ts ds := by
  rw [F.mapDen_split, F.split_join]
  constructor
  · rintro ⟨hs, hl⟩
    dsimp only at hs hl
    subst hs
    exact ⟨_, F.split_len y, (F.join_split y).symm, hl⟩
  · rintro ⟨ds, hd, rfl, hl⟩
    rw [F.split_join]
    exact ⟨rfl, hl⟩

theorem All2.of_get {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length →
      (∀ j (h : j < l.length) (h' : j < l'.length), R l[j] l'[j]) → All2 R l l'
  | [], [], _, _ => .nil
  | a :: l, b :: l', hl, h =>
    .cons (h 0 (by simp) (by simp))
      (All2.of_get (Nat.succ.inj hl) fun j hj hj' => h (j + 1) (by simpa using hj) (by simpa using hj'))
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

theorem All2.get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    ∀ j (hj : j < l.length) (hj' : j < l'.length), R l[j] l'[j] := by
  induction h with
  | nil => intro j hj; simp at hj
  | cons r _ ih =>
    intro j hj hj'
    cases j with
    | zero => exact r
    | succ j => exact ih j (by simpa using hj) (by simpa using hj')

end Rel.Lang

namespace Rel
open Rel.Kernel Rel.Verify Enc Rel.Rep

/-- A row of a column with standard blocks is read: the one-row `kgather` of `Enc.row` answers. -/
theorem Arr.read_ok {t : QAtomicType} {n : USize} (x : Arr t n) (hV : Enc.Valid n x.enc) (i : Fin n.toNat) :
    ∃ v, x.read i = .ok v := by
  have h64 : i.1 < 2 ^ 64 := by
    have h1 := USize.toNat_lt_two_pow_numBits n
    have h2 := i.2
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at h1 <;> omega
  have hix := wordsFoR_closed #[i.1.toUInt64] (n := 1) (by simp)
  obtain ⟨o, ho⟩ := kgather_ok hix.1 hV (hasNul_wordsFoR _) (fun k hk => by
    have h0 : k = 0 := by simp at hk; omega
    subst h0; rw [hix.2.1]; simp [Nat.toUInt64, Nat.mod_eq_of_lt h64])
  have e : Coc.encode (USize.ofNat32 8 (by decide)) (Column.pushBits .empty i.1.toUInt64 8) = wordsFoR #[i.1.toUInt64] := rfl
  unfold Arr.read Enc.row
  simp only [e, ho, bind, Except.bind]
  exact ⟨_, rfl⟩

/-- `Arr.word` of the checked `first` column answers the raw word, `0` past its end (`raw` has `n` words under `wf`). -/
theorem Levels.word_eq {L : Levels} {y : Arr .i64 L.nlev.toUSize} (hy : L.firstA = .ok y) {i : Nat} {v : UInt64}
    (hv : y.word i = .ok v) : v = (raw .i64 L.nlev.toUSize L.first)[i]?.getD 0 := by
  have he : y.enc = L.first := Arr.of_enc hy
  unfold Arr.word at hv
  split at hv
  · rename_i h
    cases hr : y.read ⟨i, h⟩ with
    | error s => rw [hr] at hv; cases hv
    | ok w =>
      rw [hr] at hv; cases hv
      rw [Arr.read_sound _ _ hr, Arr.get_i64, he]
      exact UInt64.toUInt64_toInt64 _
  · rename_i h
    cases hv
    rw [← he, Array.getElem?_eq_none (by rw [raw_size_wf (by decide) y.wf]; omega)]
    rfl

/-- **`Levels.bounds` from the first words** (`levels_wf`): with `Fs` the first sorted row of each level (word `j` of
`L.first` is `Fs[j]`) and `N` the node count, level `l` starts at `Fs[l]` and ends at `Fs[l+1]`, `N` at the last level.
`hA`: `Tab.levels` checked `first` as a column of standard blocks, so its words are read (`Tab.levels_first`). -/
theorem Levels.bounds_eq {L : Levels} (hA : (∃ y, L.firstA = .ok y) ∧ Enc.Valid L.nlev.toUSize L.first)
    {Fs : List Nat} {N : Nat} {dep : Nat → Nat} (hT : L.T.toNat = N)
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
  obtain ⟨⟨f, hf⟩, hV⟩ := hA
  let W : Nat → UInt64 := fun j => (raw .i64 L.nlev.toUSize L.first)[j]?.getD 0
  have hword : ∀ i, f.word i = .ok (W i) := fun i => by
    obtain ⟨v, hv⟩ : ∃ v, f.word i = .ok v := by
      unfold Arr.word
      split
      · rename_i h
        obtain ⟨w, hw⟩ := Arr.read_ok f (by rw [show f.enc = L.first from Arr.of_enc hf]; exact hV) ⟨i, h⟩
        rw [hw]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rw [hv, Levels.word_eq hf hv]
  have hw : ∀ j (hj : j < Fs.length), (W j).toUSize.toNat = Fs[j] := fun j hj => by
    simp only [W]
    rw [hfw j hj,UInt64.toNat_toUSize, UInt64.toNat_ofNat_of_lt' (by have := hlt j hj; have : UInt64.size = 2 ^ 64 := rfl; omega)]
    exact Nat.mod_eq_of_lt (by have := hlt j hj; have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)
  have ha : (W l).toUSize.toNat = Fs[l] := hw l hl
  obtain ⟨a', hae, hat⟩ : ∃ a' : USize, (if l + 1 < L.nlev then (W (l + 1)).toUSize else L.T) = a' ∧
      a'.toNat = (Fs ++ [N]).getD (l + 1) 0 := by
    by_cases h : l + 1 < Fs.length
    · refine ⟨_, if_pos (by omega), ?_⟩
      rw [hw (l + 1) h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]; simp [h]
    · refine ⟨_, if_neg (by omega), ?_⟩
      have : l + 1 = Fs.length := by omega
      rw [hT]; simp [List.getD_eq_getElem?_getD, this]
  have hle : (W l).toUSize ≤ a' := by rw [USize.le_iff_toNat_le, ha, hat]; omega
  refine ⟨(W l).toUSize, a' - (W l).toUSize, a', ?_, ha, hat, ?_⟩
  · have hlt' : ¬ a' < (W l).toUSize := by rw [USize.lt_iff_toNat_lt, hat, ha]; omega
    unfold Levels.bounds
    rw [if_neg (by omega)]
    by_cases hn : l + 1 < L.nlev <;> simp only [hn, ↓reduceIte] at hae <;> subst hae <;>
      simp only [hf, hword, hn, hlt', ↓reduceIte, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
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

/-- The cell words of a well-formed forest column: `SN i ≤ EN i`, `SN i < 2^63`, the slice ends inside the payload or is empty. -/
theorem cell_bounds {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {SN EN : Nat → Nat} (hSN : SN = cellWord lo) (hEN : EN = cellWord up) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True) :
    ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i) := by
  have hbd := hwf.2.2.1
  intro i
  subst hSN hEN
  by_cases hi : i < n.toNat
  · have : 0 ≤ (lo.get ⟨i, hi⟩).toInt ∧ (lo.get ⟨i, hi⟩).toInt ≤ (up.get ⟨i, hi⟩).toInt ∧
        (up.get ⟨i, hi⟩).toInt ≤ (m.toNat : Int) := hbd ⟨i, hi⟩ trivial
    rw [cellWord_get lo hi, cellWord_get up hi]
    omega
  · rw [cellWord_nil lo hi, cellWord_nil up hi]; omega

/-- **The arity words of `Tab.levels`** (`L.m`, item 1): sorted row `q` has payload row `i < m` (word `L.row[q]`) and arity word
the `X` count `F.Sh.2` of that shape row, so `kgather` of `L.m` at `a + r` is the arity of `Tab.levelShapes_row`'s row `r`. -/
theorem levels_arity {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {L : Levels} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (h : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    ∀ q < L.T.toNat, ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[q]?.getD 0).toNat = i.1 ∧
      (raw .i64 L.T L.m)[q]?.getD 0 = (F.Sh.2 (Lang.PF.row S i)).toUInt64 ∧ F.Sh.2 (Lang.PF.row S i) < 2 ^ 63 := by
  obtain ⟨g, Fs, hg, hT, -, -, -, -, -, -, hq⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs h
  have hb := cell_bounds hSN hEN hm63 hwf
  obtain ⟨-, -, hbd, -, htr⟩ := hwf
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
    have h1 := TreeOK_ar_le (htr.1 ⟨i, hi⟩ trivial) _ hmem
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
  obtain ⟨g, Fs, hg, hT, -, hmono, hnl, hfw, hFs, hcov, hq⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs h
  have hge : ∀ l, l < Fs.length → (Fs ++ [L.T.toNat]).getD (l + 1) 0 = Fs.getD (l + 1) xs.length := fun l hl => by
    by_cases h : l + 1 < Fs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, h]
    · simp [List.getD_eq_getElem?_getD, show l + 1 = Fs.length by omega, hT]
  refine ⟨Fs, hnl, fun l hl => ?_, fun q hqT => ?_, fun l hl q h1 h2 => ?_⟩
  · have := Levels.bounds_eq (Tab.levels_first h) hT hnl hfw hmono hFs l hl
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

/-- **No null words in the level columns** (`L.row`, `L.m`, `L.s` of `Tab.levels`): `kgather` and `colMap` of null-free
columns are null-free, so `kgather_word`/`levelGather_word` read them as plain words. -/
theorem levels_nul {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {L : Levels} (h : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    hasNul L.row = false ∧ hasNul L.m = false ∧ hasNul L.s = false := by
  obtain ⟨w, G, u, b, r, dr, db, dn, nx, T, dv, p, k, gw, f, r', c, P, e, h1, h2, s, hw, hex, hgb, hr, hdr, hdb, hdn,
    ha, hk, hr', hnS, hc, hP, he, h1h, h2h, hs, hL⟩ := Tab.levels_unfold h
  subst hL
  have hnb : hasNul b = false := kgather_nul hgb lo.plain
  have hnu : hasNul u = false := expand_plain hex
  have hrn : hasNul r = false := (colMap_closed (by lockstep) hr).2.2
  have hnn : hasNul nx = false := Lang.PF.nX_nul S hnS
  have hen : hasNul e = false := (colMap_closed (by lockstep) he).2.2
  have hh1n : hasNul h1 = false := kgather_nul h1h hen
  have h2n : hasNul h2 = false := kgather_nul h2h hh1n
  exact ⟨kgather_nul hr' hrn, kgather_nul hc hnn, (colMap_closed (by lockstep) hs).2.2⟩

/-- A band column `b` that `ValsB.asOpt` reads off a side `WFOn` at `P` is null off `P`. -/
theorem ValsB.asOpt_null {n : USize} {t : QAtomicType} (ht : t ≠ .general) {A : Obj} {r : ValsB true A n}
    {b : Opt t n} (h : ValsB.asOpt t r = some b) {P : Fin n.toNat → Prop} (hw : ValsB.WFOn r P) :
    ∀ i, ¬P i → b.get i = none := by
  cases A with
  | atom t' =>
    simp only [ValsB.asOpt] at h
    split at h
    · rename_i e; subst e; cases h
      simp only [ValsB.WFOn, ColB.OwnedOn] at hw
      intro i hi; rw [(hw i).2 hi, Opt.filler_ne ht]
    · cases h
  | _ => simp [ValsB.asOpt] at h

theorem Lang.PF.rollGo_wf {B : Obj} {k : USize} (C : Vals B k) (Bt : ValsB true B (k + 1)) (hC : Vals.WF C)
    (wB : ValsB.WFOn Bt fun j => j.1 < k.toNat) (h63 : k.toNat < 2 ^ 63) :
    {o b : Bool} → (G : Lang.PF Obj b) → {n : USize} → (ix : Enc) → (S : Lang.PF.Cols o G n) →
    {R : ValsB o (G.app fun _ => B) n} → Lang.PF.rollGo C Bt G ix S = .ok R → G.places + k.toNat < 2 ^ 63 →
    (P : Fin n.toNat → Prop) → Lang.PF.WFOn S P →
    (∀ i, (P i → ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + G.Sh.2 (Lang.PF.row S i) ≤ k.toNat) ∧
      (¬P i → (Enc.raw .i64 n ix)[i.1]?.getD 0 = k.toUInt64)) →
    ValsB.WFOn R P
  | _, _, .one, _, _, _, _, h, _, _, _, _ => by
    simp only [Lang.PF.rollGo, pure, Except.pure, Except.ok.injEq] at h; subst h; exact trivial
  | _, _, .const _, _, _, _, _, h, _, _, hS, _ => by
    simp only [Lang.PF.rollGo, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hS
  | false, _, .X _, n, ix, _, R, h, _, P, _, hix => by
    simp only [Lang.PF.rollGo] at h
    refine (ValsB.WFOn_congr _ fun j => ⟨fun _ => ?_, fun _ => trivial⟩).1 (Vals.gather_wf h hC)
    by_cases hj : P j
    · exact hj
    · obtain ⟨i, e, -⟩ := ValsB.gather_row C h j
      rw [(hix j).2 hj, USize.toNat_toUInt64] at e
      have := i.2
      omega
  | true, _, .X _, n, ix, _, R, h, _, P, _, hix => by
    simp only [Lang.PF.rollGo] at h
    have key : ∀ j : Fin n.toNat, (∃ i : Fin (k + 1).toNat, ((Enc.raw .i64 n ix)[j.1]?.getD 0).toNat = i.1 ∧
        i.1 < k.toNat) ↔ P j := fun j => by
      refine ⟨fun ⟨i, e, hp⟩ => ?_, fun hj => ?_⟩
      · by_cases hj : P j
        · exact hj
        · rw [(hix j).2 hj, USize.toNat_toUInt64] at e
          omega
      · obtain ⟨i, e, -⟩ := ValsB.gather_row Bt h j
        have h1 : ((Enc.raw .i64 n ix)[j.1]?.getD 0).toNat + 1 ≤ k.toNat := (hix j).1 hj
        exact ⟨i, e, by omega⟩
    exact (ValsB.WFOn_congr _ key).1 (ValsB.gather_wf h _ wB)
  | _, _, .prod f g _, n, ix, x, R, h, hpl, P, hS, hix => by
    simp only [Lang.PF.places] at hpl
    simp only [Lang.PF.WFOn] at hS
    simp only [Lang.PF.rollGo, bind, Except.bind_eq_ok', pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨c, hc, a, ha, kk, hkk, ix₂, hix₂, r₁, h₁, r₂, h₂, h⟩ := h
    subst h
    obtain ⟨-, rc⟩ := Lang.PF.nX_spec x.1 hc
    obtain ⟨-, rk⟩ := colConst_get hkk
    obtain ⟨-, -, -, ra⟩ := colMap_raw ha
    obtain ⟨-, -, -, rm⟩ := colMap_raw hix₂ (hF := Or.inr (nulFree₂ (colMap_closed (by lockstep) ha).2.2
      (colConst_plain hkk).2))
    have hw₂ : ∀ i : Fin n.toNat, (P i → ((Enc.raw .i64 n ix₂)[i.1]?.getD 0).toNat =
        ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + f.Sh.2 (Lang.PF.row x.1 i)) ∧
        (¬P i → (Enc.raw .i64 n ix₂)[i.1]?.getD 0 = k.toUInt64) := fun i => by
      have hp := hix i
      have hcf := Lang.PF.sh_le_places f (Lang.PF.row x.1 i)
      have hlow : ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + f.Sh.2 (Lang.PF.row x.1 i) < 2 ^ 63 := by
        by_cases hP : P i
        · have := hp.1 hP; simp only [Lang.PF.row] at this; omega
        · rw [hp.2 hP, USize.toNat_toUInt64]; omega
      have ea := ra i.1 i.2
      simp only [Op.eval, Except.ok.injEq, rc i] at ea
      have hs : ((Enc.raw .i64 n a)[i.1]?.getD 0).toNat =
          ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + f.Sh.2 (Lang.PF.row x.1 i) := by
        have e : ∀ m : Nat, (UInt64.ofNat m).toNat = m % 2 ^ 64 := fun m => by simp
        rw [← ea, UInt64.toNat_add, e]; omega
      have em := rm i.1 i.2
      rw [rk i.1 i.2, Op.eval_min (by omega) (by rw [USize.toNat_toUInt64]; omega)] at em
      rw [← Except.ok.inj em]
      refine ⟨fun hP => ?_, fun hP => ?_⟩
      · have := hp.1 hP; simp only [Lang.PF.row] at this
        rw [if_neg (by rw [USize.toNat_toUInt64]; omega), hs]
      · have hix' := hp.2 hP
        by_cases hlt : k.toUInt64.toNat < ((Enc.raw .i64 n a)[i.1]?.getD 0).toNat
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          rw [hix', USize.toNat_toUInt64] at hs
          rw [USize.toNat_toUInt64] at hlt
          exact UInt64.toNat_inj.1 (by rw [USize.toNat_toUInt64]; omega)
    have i1 := Lang.PF.rollGo_wf C Bt hC wB h63 f ix x.1 h₁ (by omega) P hS.1
      (fun i => ⟨fun hP => by have := (hix i).1 hP; simp only [Lang.PF.row] at this; omega, (hix i).2⟩)
    have i2 := Lang.PF.rollGo_wf C Bt hC wB h63 g ix₂ x.2 h₂ (by omega) P hS.2
      (fun i => ⟨fun hP => by
        have h1 := (hix i).1 hP; simp only [Lang.PF.row] at h1; rw [(hw₂ i).1 hP]; omega, (hw₂ i).2⟩)
    exact ⟨i1, i2⟩
  | _, _, .sum f g _, n, ix, s, R, h, hpl, P, hS, hix => by
    simp only [Lang.PF.places] at hpl
    simp only [Lang.PF.WFOn] at hS
    rcases hv : scView _ s with ⟨hh, x⟩ | ⟨hh, tag, x, y⟩
    · rw [hv] at hS
      simp only [sumWFOf] at hS
      simp only [Lang.PF.rollGo, hv] at h
      by_cases hX : f.isX = true
      · simp [hX, bind, Except.bind] at h
      · simp only [hX, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
        split at h
        · split at h
          · rename_i ht; subst ht; cases h
            simp only [ValsB.WFOn, ValsB.view_ofOpt, sumWFOf]
            exact hS
          · cases h
        · cases h
    · rw [hv] at hS
      simp only [sumWFOf] at hS
      simp only [Lang.PF.rollGo, hv, bind, Except.bind_eq_ok'] at h
      obtain ⟨kk, hkk, d, hd, td, htd, a₁, ha₁, r₁, h₁, a₂, ha₂, r₂, h₂, h⟩ := h
      obtain ⟨-, rk⟩ := colConst_get hkk
      obtain ⟨-, -, -, rd⟩ := colMap_raw hd
      obtain ⟨-, -, -, rt⟩ := colMap_raw htd
      obtain ⟨-, -, -, r1⟩ := colMap_raw ha₁
      obtain ⟨-, -, -, r2⟩ := colMap_raw ha₂
      have hw : ∀ j : Fin n.toNat, (Enc.raw .i64 n a₁)[j.1]?.getD 0 =
          (if tag.get j then k.toUInt64 else (Enc.raw .i64 n ix)[j.1]?.getD 0) ∧
          (Enc.raw .i64 n a₂)[j.1]?.getD 0 = (if tag.get j then (Enc.raw .i64 n ix)[j.1]?.getD 0 else k.toUInt64) := by
        have u : ∀ K W : UInt64, K - (K - W) = W := fun K W => by
          have e : W + (K - W) = K := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
          calc K - (K - W) = (W + (K - W)) - (K - W) := by rw [e]
            _ = W := UInt64.add_sub_cancel _ _
        intro j
        obtain ⟨b, hb, eb⟩ := Arr.get_u1 tag j
        have e1 := rd j.1 j.2
        have e2 := rt j.1 j.2
        have e3 := r1 j.1 j.2
        have e4 := r2 j.1 j.2
        simp only [Op.eval, Except.ok.injEq, rk j.1 j.2, hb, Option.getD_some, eb] at e1 e2 e3 e4
        rw [← e3, ← e4, ← e2, ← e1]
        cases tag.get j <;> simp only [if_true, if_false, Bool.false_eq_true, UInt64.mul_one, UInt64.mul_zero,
          UInt64.add_zero, UInt64.sub_zero, and_true] <;>
          exact ⟨by rw [UInt64.add_comm, UInt64.sub_add_cancel], u _ _⟩
      have hr : ∀ j, Lang.PF.row s j = if tag.get j then .inr (Lang.PF.row y j) else .inl (Lang.PF.row x j) := by
        intro j; simp only [Lang.PF.row, hv, sumRowOf]
      have i1 := Lang.PF.rollGo_wf C Bt hC wB h63 f a₁ x h₁ (by omega) (fun j => P j ∧ tag.get j = false) hS.2.1
        (fun j => ⟨fun ⟨hj, htj⟩ => by
          have := (hix j).1 hj; rw [hr j, htj] at this; rw [(hw j).1, htj]; simpa using this,
          fun hn => by
          by_cases htj : tag.get j = true
          · rw [(hw j).1, htj]; rfl
          · have htj' : tag.get j = false := by simpa using htj
            have hnp : ¬P j := fun hj => hn ⟨hj, htj'⟩
            rw [(hw j).1, htj']; simpa using (hix j).2 hnp⟩)
      have i2 := Lang.PF.rollGo_wf C Bt hC wB h63 g a₂ y h₂ (by omega) (fun j => P j ∧ tag.get j = true) hS.2.2
        (fun j => ⟨fun ⟨hj, htj⟩ => by
          have := (hix j).1 hj; rw [hr j, htj] at this; rw [(hw j).2, htj]; simpa using this,
          fun hn => by
          by_cases htj : tag.get j = true
          · have hnp : ¬P j := fun hj => hn ⟨hj, htj⟩
            rw [(hw j).2, htj]; simpa using (hix j).2 hnp
          · have htj' : tag.get j = false := by simpa using htj
            rw [(hw j).2, htj']; rfl⟩)
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        simp only [ValsB.WFOn, ValsB.view_ofGen, sumWFOf]
        exact ⟨hS.1, i1, i2⟩
      · rename_i t hB
        split at h
        · rename_i b hab
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          obtain ⟨hf1, hg1⟩ := Obj.band_some hB
          have hgen : t ≠ .general := by
            rintro rfl; rw [hf1, hg1] at hB; simp [Obj.band, QAtomicType.width] at hB
          simp only [ValsB.WFOn, ValsB.view_ofOpt, sumWFOf]
          exact fun j hj => ValsB.asOpt_null hgen hab i2 j (fun hp => hj hp.1)
        · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **`Tab.rollF` keeps `Vals.WF`**: on shape columns `S` and children `C` that are `WF` (`hS`, `hC`), every row of `F(B)`
is owned. `hpl` bounds an `X` count of a shape row (`places`) plus `k` below `2^63`, so an unowned row at index `k` stays
at `k` through the product's `ix + nX` clamp. -/
theorem Tab.rollF_wf {B : Obj} {b : Bool} {F : Lang.PF Obj b} {n k : USize} (S : Lang.PF.Cols false F n)
    (C : Vals B k) (R : Vals (F.app fun _ => B) n) (h : Tab.rollF S C = .ok R) (hC : Vals.WF C)
    (hS : Lang.PF.WFOn S fun _ => True)
    (hs : ((List.range n.toNat).map (Lang.PF.cntAt S)).sum < 2 ^ 63) (hpl : F.places + k.toNat < 2 ^ 63)
    (h64 : System.Platform.numBits = 64) : Vals.WF R := by
  obtain ⟨ix, Bt, hR, hix, hT, wB, -⟩ := Tab.rollF_unfold S C R h hC hs h64
  have hle : ∀ m ≤ n.toNat, ((List.range m).map (Lang.PF.cntAt S)).sum ≤ k.toNat := fun m hm => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    rw [← hT, hd, List.range_add, List.map_append]; simp
  have e0 : ∀ m : Nat, (UInt64.ofNat m).toNat = m % 2 ^ 64 := fun m => by simp
  refine Lang.PF.rollGo_wf C Bt hC wB (by omega) F ix S hR hpl (fun _ => True) hS fun i => ⟨fun _ => ?_,
    fun hn => (hn trivial).elim⟩
  have hp : ((List.range i.1).map (Lang.PF.cntAt S)).sum + F.Sh.2 (Lang.PF.row S i) ≤ k.toNat := by
    have := hle (i.1 + 1) i.2
    rw [List.range_succ, List.map_append] at this
    simpa [Lang.PF.cntAt, dif_pos i.2] using this
  have e : ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat = ((List.range i.1).map (Lang.PF.cntAt S)).sum := by
    rw [hix i]; show (UInt64.ofNat _).toNat = _
    have := hle i.1 (Nat.le_of_lt i.2)
    rw [e0, Nat.mod_eq_of_lt (by omega)]
  rw [e]; exact hp

/-- The key of sorted node `n`: the `Int64` of its number. -/
def keyN (n : Nat) : (Obj.atom .i64).El := n.toUInt64.toInt64

/-- **The level shift of a key**: `keyN q` plus the level start `a` as an `Int64` is `keyN (a + q)` (the last `colMap .add` of
`Tab.cataRelStep`, `shiftKey_row`). -/
theorem keyN_add (q : Nat) (a : USize) : keyN q + a.toUInt64.toInt64 = keyN (a.toNat + q) := by
  apply Int64.toBitVec_inj.1
  simp only [keyN, Int64.toBitVec_add, UInt64.toInt64]
  show q.toUInt64.toBitVec + a.toUInt64.toBitVec = (a.toNat + q).toUInt64.toBitVec
  rw [← UInt64.toBitVec_add, Nat.add_comm]
  apply congrArg
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, USize.toNat_toUInt64]
  simp [Nat.toUInt64, UInt64.toNat_ofNat]

/-- `UInt64 → Int64` is additive (a child key `keyN`-word plus the level start). -/
theorem toInt64_add (x y : UInt64) : (x + y).toInt64 = x.toInt64 + y.toInt64 := by
  apply Int64.toBitVec_inj.1; simp only [UInt64.toInt64, Int64.toBitVec_add]; exact UInt64.toBitVec_add

/-- **The arity facts of a level** (`hmn`, `hw64`, `hlt` of the `on k` selections of `Tab.cataRelStep`): `ms` has no null, its word
`r` is the arity `F.Sh.2` of row `r` of `Tab.levelShapes`, and every such arity is below `2^63`. -/
theorem cata_ar_facts {F : Lang.PF Obj true} {m : USize} {S : Lang.PF.Cols false F m} {L : Levels} {a c : USize}
    {Sl : Lang.PF.Cols false F c} {p : Arr .i64 c} {ix ms : Enc} (hSl : Tab.levelShapes S L a c = .ok Sl)
    (hp : Arr.pos c = .ok p) (hix : colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)] = .ok ix)
    (hms : kgather c ix L.T L.m = .ok ms) (hc : c.toNat < 2 ^ 63) (hn : hasNul L.row = false) (hnm : hasNul L.m = false)
    (haT : a.toNat + c.toNat ≤ L.T.toNat)
    (har : ∀ q < L.T.toNat, ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[q]?.getD 0).toNat = i.1 ∧
      (raw .i64 L.T L.m)[q]?.getD 0 = (F.Sh.2 (Lang.PF.row S i)).toUInt64 ∧ F.Sh.2 (Lang.PF.row S i) < 2 ^ 63) :
    hasNul ms = false ∧
      (∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64) ∧
      ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63 :=
  ⟨kgather_nul hms hnm, levelArity_word hSl hp hix hms hc hn hnm haT har, fun r => by
    obtain ⟨i, h1, h2⟩ := Tab.levelShapes_row hSl hc hn haT r
    obtain ⟨i', h1', -, h3⟩ := har (a.toNat + r.1) (by have := r.2; omega)
    have : i = i' := Fin.ext (by omega)
    subst this
    rw [h2]; exact h3⟩

/-- **The `sl` words of a level** (`hslw` of `cataStep_TU_rows`): word `r` of `sl = kgather c ix L.T L.s` is word `a + r` of `L.s`,
the arity prefix sum `sOf (a + r)`. -/
theorem levelS_word {c a : USize} {L : Levels} {p : Arr .i64 c} {ix sl : Enc} (hp : Arr.pos c = .ok p)
    (hix : colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)] = .ok ix) (hsl : kgather c ix L.T L.s = .ok sl)
    (hc : c.toNat < 2 ^ 63) (hns : hasNul L.s = false) (haT : a.toNat + c.toNat ≤ L.T.toNat) {sOf : Nat → Nat}
    (hs : ∀ q < L.T.toNat, (raw .i64 L.T L.s)[q]?.getD 0 = (sOf q).toUInt64) (r : Fin c.toNat) :
    (raw .i64 c sl)[r.1]?.getD 0 = (sOf (a.toNat + r.1)).toUInt64 := by
  rw [levelGather_word hp hix hc haT hsl hns r.1 r.2]
  exact hs _ (by have := r.2; omega)

/-- **Every shape row of a level owes at most one child** (the `big = 0` branch of `Tab.cataRelStep`): `K1 = 0` of `on 1 .gt`
over the arity words `ms` gives `F.Sh.2 ≤ 1` for the rows of `Tab.levelShapes`. -/
theorem cata_ar_le_one {F : Lang.PF Obj true} {m : USize} {S : Lang.PF.Cols false F m} {L : Levels} {a c : USize}
    {Sl : Lang.PF.Cols false F c} {p : Arr .i64 c} {ix ms kk o' o : Enc} (hSl : Tab.levelShapes S L a c = .ok Sl)
    (hp : Arr.pos c = .ok p) (hix : colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)] = .ok ix)
    (hms : kgather c ix L.T L.m = .ok ms) (hc : c.toNat < 2 ^ 63) (hn : hasNul L.row = false) (hnm : hasNul L.m = false)
    (haT : a.toNat + c.toNat ≤ L.T.toNat)
    (har : ∀ q < L.T.toNat, ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[q]?.getD 0).toNat = i.1 ∧
      (raw .i64 L.T L.m)[q]?.getD 0 = (F.Sh.2 (Lang.PF.row S i)).toUInt64 ∧ F.Sh.2 (Lang.PF.row S i) < 2 ^ 63)
    {K : USize} (hkk : colConst c 1 = .ok kk) (hm : colMap .gt c ms kk = .ok o') (hw : whereCol c o' = .ok (K, o))
    (hK : K = 0) (r : Fin c.toNat) : F.Sh.2 (Lang.PF.row Sl r) ≤ 1 := by
  obtain ⟨hmn, hw64, hlt⟩ := cata_ar_facts hSl hp hix hms hc hn hnm haT har
  have e : ∀ r : Fin c.toNat, ((raw .i64 c ms)[r.1]?.getD 0).toNat = F.Sh.2 (Lang.PF.row Sl r) := fun r => by
    rw [hw64 r, UInt64.toNat_ofNat_of_lt' (by have := hlt r; have : UInt64.size = 2 ^ 64 := rfl; omega)]
  have := (onGt_zero (k := 1) (by decide) hmn (fun i hi => by rw [e ⟨i, hi⟩]; exact hlt ⟨i, hi⟩) hkk hm hw).1 hK r.1 r.2
  rw [e r] at this
  exact this

/-- **A shape gather by an index column** (`ValsB.gather k ix (toV Sl)`, the TL and TU shape gathers of `Tab.cataRelStep`):
row `j` of the gathered shapes is the shape row at the index word. -/
theorem shapeGather_row {F : Lang.PF Obj true} {c k : USize} {Sl : Lang.PF.Cols false F c} {ix : Enc}
    {y : ValsB false (F.app fun _ => .one) k} (h : ValsB.gather k ix (Lang.PF.toV Sl) = .ok y) (j : Fin k.toNat) :
    ∃ i : Fin c.toNat, ((raw .i64 k ix)[j.1]?.getD 0).toNat = i.1 ∧
      Lang.PF.row (Lang.PF.ofV (G := F) y) j = Lang.PF.row Sl i := by
  obtain ⟨i, hi, hrow⟩ := ValsB.gather_row (Lang.PF.toV Sl) h j
  exact ⟨i, hi, by rw [Lang.PF.ofV_row, hrow, Lang.PF.toV_row]⟩

/-- **The positions a selection lists**: with `(raw K o).toList.map toNat = l`, word `j < K` is a member of `l`, and every member
of `l` is some word. -/
theorem selList_mem {K : USize} {o : Enc} {l : List Nat} (hl : (raw .i64 K o).toList.map UInt64.toNat = l) (hK : (raw .i64 K o).size = K.toNat) :
    (∀ j < K.toNat, ((raw .i64 K o)[j]?.getD 0).toNat ∈ l) ∧ ∀ q ∈ l, ∃ j, j < K.toNat ∧ ((raw .i64 K o)[j]?.getD 0).toNat = q := by
  refine ⟨fun j hj => ?_, fun q hq => ?_⟩
  · rw [← hl]
    refine List.mem_map.2 ⟨_, ?_, rfl⟩
    rw [Array.getElem?_eq_getElem (by omega)]
    simpa using Array.getElem_mem (by omega : j < (raw .i64 K o).size)
  · rw [← hl] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    refine ⟨j, by simp at hj; omega, ?_⟩
    rw [Array.getElem?_eq_getElem (by simpa using hj)]
    simp

/-- **`on k .eq` over the arity words**: with the word of row `r` the count `ar r` (below `2^63`), the positions listed are
exactly the rows with count `k`. -/
theorem onEq_ar {c K : USize} {ms kk o' o : Enc} {k : UInt64} {ar : Fin c.toNat → Nat} (hlt : ∀ r, ar r < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (ar r).toUInt64) (hms : hasNul ms = false)
    (hkk : colConst c k = .ok kk) (hm : colMap .eq c ms kk = .ok o') (hw : whereCol c o' = .ok (K, o)) :
    (∀ j < K.toNat, ∃ r : Fin c.toNat, ((raw .i64 K o)[j]?.getD 0).toNat = r.1 ∧ ar r = k.toNat) ∧
      ∀ r : Fin c.toNat, ar r = k.toNat → ∃ j, j < K.toNat ∧ ((raw .i64 K o)[j]?.getD 0).toNat = r.1 := by
  obtain ⟨h1, h2⟩ := selList_mem (onEq_spec hms hkk hm hw) (whereCol_size hw)
  have e : ∀ r : Fin c.toNat, ((raw .i64 c ms)[r.1]?.getD 0 == k) = true ↔ ar r = k.toNat := fun r => by
    rw [hw64 r, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' (by have := hlt r; have : UInt64.size = 2 ^ 64 := rfl; omega)]
  refine ⟨fun j hj => ?_, fun r hr => ?_⟩
  · have := h1 j hj
    obtain ⟨hq, hp⟩ := List.mem_filter.1 this
    have hq' := List.mem_range.1 hq
    exact ⟨⟨_, hq'⟩, rfl, (e ⟨_, hq'⟩).1 hp⟩
  · obtain ⟨j, hj, hjr⟩ := h2 r.1 (List.mem_filter.2 ⟨List.mem_range.2 r.2, (e r).2 hr⟩)
    exact ⟨j, hj, hjr⟩

/-- **The leaf rows `TL` of `Tab.cataRelStep`**: row `j` of the rolled leaves is the shape row `q` listed at word `j` of the
`on 0 .eq` selection `pl`, which has no `X` place, joined to no children (`rollF` with `d = 0`). -/
theorem cataStep_TL_rows {F : Lang.PF Obj true} {B : Obj} {c nl : USize} {Sl : Lang.PF.Cols false F c}
    {ms kk o' pl : Enc} {z : Enc} {none0 : Vals B 0} {gl : ValsB false (F.app fun _ => .one) nl}
    {RL : Vals (F.app fun _ => B) nl} {W : Tab (.atom .i64) B} (wW : W.WF)
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 0 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nl, pl)) (_hz : colConst 0 0 = .ok z) (hnone0 : ValsB.gather 0 z W.val = .ok none0)
    (hgl : ValsB.gather nl pl (Lang.PF.toV Sl) = .ok gl) (hRL : Tab.rollF (B := B) (Lang.PF.ofV gl) none0 = .ok RL)
    (h64 : System.Platform.numBits = 64) (j : Fin nl.toNat) :
    ∃ q : Fin c.toNat, ((raw .i64 nl pl)[j.1]?.getD 0).toNat = q.1 ∧ F.Sh.2 (Lang.PF.row Sl q) = 0 ∧
      ∀ hc : ([] : List B.El).length = F.Sh.2 (Lang.PF.row Sl q),
        ValsB.row RL j = F.toEl (F.join (Lang.PF.row Sl q) [] hc) := by
  have h1 := (onEq_ar (ar := fun r => F.Sh.2 (Lang.PF.row Sl r)) hlt hw64 hmn hkk hm hw).1
  have key : ∀ j : Fin nl.toNat, ∃ q : Fin c.toNat, ((raw .i64 nl pl)[j.1]?.getD 0).toNat = q.1 ∧
      F.Sh.2 (Lang.PF.row Sl q) = 0 ∧ Lang.PF.row (Lang.PF.ofV (G := F) gl) j = Lang.PF.row Sl q := fun j => by
    obtain ⟨r, hr, h0⟩ := h1 j.1 j.2
    obtain ⟨i, hi, hrow⟩ := shapeGather_row hgl j
    have : i = r := Fin.ext (by omega)
    subst this
    exact ⟨i, hi, h0, hrow⟩
  have hC : Vals.WF none0 := Vals.gather_wf hnone0 wW.2
  have hd : ∀ j' < nl.toNat, Lang.PF.cntAt (Lang.PF.ofV (G := F) gl) j' = 0 := fun j' hj' => by
    obtain ⟨q, -, h0, hrow⟩ := key ⟨j', hj'⟩
    simp only [Lang.PF.cntAt, dif_pos hj']
    rw [hrow]; exact h0
  have := Tab.rollF_row_const (Lang.PF.ofV (G := F) gl) none0 RL hRL hC 0 hd (by simp) h64 j
  obtain ⟨q, hq, h0, hrow⟩ := key j
  refine ⟨q, hq, h0, fun hc => ?_⟩
  rw [this]
  simp only [hrow, h0]
  rfl

/-- **The node rows `TU` of `Tab.cataRelStep`**: row `i` of `P = comp (pu, child keys) W` is a node `q` (key `keyN q`) with one
child, whose child key `keyN (a' + sw q)` holds in `W` at the row's value `x`; the rolled row is the shape row `q` joined to `[x]`
(`rollF` with `d = 1`). `sw q` is the arity prefix sum word of `sl` at `q`. -/
theorem cataStep_TU_rows {F : Lang.PF Obj true} {B : Obj} {c nu : USize} {Sl : Lang.PF.Cols false F c}
    {ms kk o' pu sl g kc ck : Enc} {a' : USize} {ku kck : Arr .i64 nu} {what1 what2 : String}
    {P : Tab (.atom .i64) B} {gu : ValsB false (F.app fun _ => .one) P.n} {RU : Vals (F.app fun _ => B) P.n}
    {W : Tab (.atom .i64) B} (wW : W.WF)
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 1 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nu, pu)) (hsl : hasNul sl = false) (sw : Fin c.toNat → Nat)
    (hslw : ∀ r : Fin c.toNat, (raw .i64 c sl)[r.1]?.getD 0 = (sw r).toUInt64)
    (hg : kgather nu pu c sl = .ok g) (hkc : colConst nu a'.toUInt64 = .ok kc) (hck : colMap .add nu g kc = .ok ck)
    (hku : Arr.of .i64 nu pu what1 = .ok ku) (hkck : Arr.of .i64 nu ck what2 = .ok kck)
    (hP : Tab.comp (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) W = .ok P)
    (hgu : ValsB.gather P.n P.key.enc (Lang.PF.toV Sl) = .ok gu)
    (hRU : Tab.rollF (B := B) (Lang.PF.ofV gu) P.val = .ok RU)
    (hPn : P.n.toNat < 2 ^ 63) (h64 : System.Platform.numBits = 64) (i : Fin P.n.toNat) :
    ∃ q : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl q) = 1 ∧ P.key.row i = keyN q.1 ∧
      W.Holds (keyN (a'.toNat + sw q)) (P.val.row i) ∧
      ∀ hc : [P.val.row i].length = F.Sh.2 (Lang.PF.row Sl q),
        ValsB.row RU i = F.toEl (F.join (Lang.PF.row Sl q) [P.val.row i] hc) := by
  have h1 := (onEq_ar (ar := fun r => F.Sh.2 (Lang.PF.row Sl r)) hlt hw64 hmn hkk hm hw).1
  have wR : Tab.WF (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) :=
    ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn]⟩
  have wP := Tab.comp_wf hP wR wW
  have key : ∀ i : Fin P.n.toNat, ∃ q : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl q) = 1 ∧ P.key.row i = keyN q.1 ∧
      W.Holds (keyN (a'.toNat + sw q)) (P.val.row i) ∧ Lang.PF.row (Lang.PF.ofV (G := F) gu) i = Lang.PF.row Sl q := fun i => by
    obtain ⟨b, ⟨j, hj1, hj2⟩, hW⟩ := (Tab.comp_holds hP wR wW (P.key.row i) (P.val.row i)).1 ⟨i, rfl, rfl⟩
    obtain ⟨r, hr, h0⟩ := h1 j.1 j.2
    obtain ⟨q, hq, hrow⟩ := shapeGather_row hgu i
    have hku' := Arr.of_enc hku
    have hkck' := Arr.of_enc hkck
    have e1 : ku.get j = (((raw .i64 nu pu)[j.1]?.getD 0)).toInt64 := by rw [Arr.get_i64, hku']
    have e2 : P.key.row i = ((raw .i64 P.n P.key.enc)[i.1]?.getD 0).toInt64 := Arr.get_i64 _ _
    have e3 : ((raw .i64 nu pu)[j.1]?.getD 0) = ((raw .i64 P.n P.key.enc)[i.1]?.getD 0) := by
      have : ku.get j = P.key.row i := hj1
      rw [e1, e2] at this
      exact toInt64_inj this
    have hqr : q = r := Fin.ext (by rw [← hq, ← e3]; exact hr)
    subst hqr
    have hwd : ((raw .i64 nu pu)[j.1]?.getD 0) = q.1.toUInt64 := by rw [← hr]; simp
    refine ⟨q, by simpa using h0, ?_, ?_, hrow⟩
    · rw [e2, ← e3, hwd]; rfl
    · have e4 : kck.get j = ((raw .i64 nu ck)[j.1]?.getD 0).toInt64 := by rw [Arr.get_i64, hkck']
      obtain ⟨hc1, -⟩ := childKey_word hsl hg hkc hck j.1 j.2
      have hb : b = kck.get j := hj2.symm
      rw [hb] at hW
      rw [e4, hc1, hr, hslw q, toInt64_add] at hW
      rw [← keyN_add (sw q) a']
      exact hW
  have hd : ∀ j' < P.n.toNat, Lang.PF.cntAt (Lang.PF.ofV (G := F) gu) j' = 1 := fun j' hj' => by
    obtain ⟨q, h0, -, -, hrow⟩ := key ⟨j', hj'⟩
    simp only [Lang.PF.cntAt, dif_pos hj']
    rw [hrow]; exact h0
  have := Tab.rollF_row_const (Lang.PF.ofV (G := F) gu) P.val RU hRU wP.2 1 hd (by simpa using hPn) h64 i
  obtain ⟨q, h0, hk, hH, hrow⟩ := key i
  refine ⟨q, h0, hk, hH, fun hc => ?_⟩
  have hrs : P.val.rowsAt (1 * i.1) 1 = [ValsB.row P.val i] := by simp [Vals.rowsAt, i.2]
  rw [this]
  simp only [hrow, h0, hrs]

/-- **A key column of node numbers** (the `ku`/`kl` of `Tab.cataRelStep`, `Arr.of` of a selection `pl`): row `j` is `keyN q` when
word `j` of the selection is `q`. -/
theorem cataStep_TL_key {n : USize} {pl : Enc} {kl : Arr .i64 n} {w : String} (hkl : Arr.of .i64 n pl w = .ok kl)
    (j : Fin n.toNat) (q : Nat) (hq : ((raw .i64 n pl)[j.1]?.getD 0).toNat = q) : kl.get j = keyN q := by
  rw [Arr.get_i64, Arr.of_enc hkl]
  have : (raw .i64 n pl)[j.1]?.getD 0 = q.toUInt64 := by rw [← hq]; simp
  rw [this]; rfl

/-- **Every leaf node is a row of `TL`**: a shape row `q` of arity `0` is at some word `j` of the `on 0 .eq` selection `pl`. -/
theorem cataStep_TL_cover {F : Lang.PF Obj true} {c nl : USize} {Sl : Lang.PF.Cols false F c} {ms kk o' pl : Enc}
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 0 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nl, pl)) (q : Fin c.toNat) (h0 : F.Sh.2 (Lang.PF.row Sl q) = 0) :
    ∃ j : Fin nl.toNat, ((raw .i64 nl pl)[j.1]?.getD 0).toNat = q.1 := by
  obtain ⟨j, hj, hjr⟩ := (onEq_ar (ar := fun r => F.Sh.2 (Lang.PF.row Sl r)) hlt hw64 hmn hkk hm hw).2 q (by simpa using h0)
  exact ⟨⟨j, hj⟩, hjr⟩

/-- **Every node with one child whose child key holds is a row of `P`** (the converse of `cataStep_TU_rows`): a shape row `q` of
arity `1` with `W.Holds (keyN (a' + sw q)) x` is row `i` of `P = comp (pu, child keys) W`, with key `keyN q` and value `x`. -/
theorem cataStep_TU_cover {F : Lang.PF Obj true} {B : Obj} {c nu : USize} {Sl : Lang.PF.Cols false F c}
    {ms kk o' pu sl g kc ck : Enc} {a' : USize} {ku kck : Arr .i64 nu} {what1 what2 : String}
    {P : Tab (.atom .i64) B} {W : Tab (.atom .i64) B} (wW : W.WF)
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 1 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nu, pu)) (hsl : hasNul sl = false) (sw : Fin c.toNat → Nat)
    (hslw : ∀ r : Fin c.toNat, (raw .i64 c sl)[r.1]?.getD 0 = (sw r).toUInt64)
    (hg : kgather nu pu c sl = .ok g) (hkc : colConst nu a'.toUInt64 = .ok kc) (hck : colMap .add nu g kc = .ok ck)
    (hku : Arr.of .i64 nu pu what1 = .ok ku) (hkck : Arr.of .i64 nu ck what2 = .ok kck)
    (hP : Tab.comp (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) W = .ok P)
    (q : Fin c.toNat) (h1 : F.Sh.2 (Lang.PF.row Sl q) = 1) (x : B.El)
    (hx : W.Holds (keyN (a'.toNat + sw q)) x) :
    ∃ i : Fin P.n.toNat, P.key.row i = keyN q.1 ∧ P.val.row i = x := by
  have wR : Tab.WF (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) :=
    ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn]⟩
  obtain ⟨j, hj, hjr⟩ := (onEq_ar (ar := fun r => F.Sh.2 (Lang.PF.row Sl r)) hlt hw64 hmn hkk hm hw).2 q (by simpa using h1)
  have e4 : kck.get ⟨j, hj⟩ = ((raw .i64 nu ck)[j]?.getD 0).toInt64 := by rw [Arr.get_i64, Arr.of_enc hkck]
  obtain ⟨hc1, -⟩ := childKey_word hsl hg hkc hck j hj
  have hkey : kck.get ⟨j, hj⟩ = keyN (a'.toNat + sw q) := by
    rw [e4, hc1, hjr, hslw q, toInt64_add]; exact keyN_add (sw q) a'
  exact (Tab.comp_holds hP wR wW (keyN q.1) x).2 ⟨kck.get ⟨j, hj⟩, ⟨⟨j, hj⟩, cataStep_TL_key hku ⟨j, hj⟩ q.1 hjr, rfl⟩,
    hkey ▸ hx⟩

/-- Node numbers below `2^64` have distinct keys. -/
theorem keyN_inj {p q : Nat} (hp : p < 2 ^ 64) (hq : q < 2 ^ 64) (h : keyN p = keyN q) : p = q := by
  have := congrArg UInt64.toNat (toInt64_inj h)
  simpa [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using this

/-- **`hLr`/`hLc` of `cataStep_V_holds`** for `TL = ⟨nl, kl, RL⟩`: `cataStep_TL_rows` with the key `keyN q` of `cataStep_TL_key`
(row form), and `cataStep_TL_cover` with the word's `q` fixed by `cataStep_TL_rows` at the covering row (cover form). -/
theorem cataStep_L_hyps {F : Lang.PF Obj true} {B : Obj} {c nl : USize} {Sl : Lang.PF.Cols false F c}
    {ms kk o' pl : Enc} {z : Enc} {none0 : Vals B 0} {gl : ValsB false (F.app fun _ => .one) nl}
    {RL : Vals (F.app fun _ => B) nl} {kl : Arr .i64 nl} {w : String} {W : Tab (.atom .i64) B} (wW : W.WF)
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 0 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nl, pl)) (hz : colConst 0 0 = .ok z) (hnone0 : ValsB.gather 0 z W.val = .ok none0)
    (hkl : Arr.of .i64 nl pl w = .ok kl)
    (hgl : ValsB.gather nl pl (Lang.PF.toV Sl) = .ok gl) (hRL : Tab.rollF (B := B) (Lang.PF.ofV gl) none0 = .ok RL)
    (h64 : System.Platform.numBits = 64) :
    (∀ j : Fin (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)).n.toNat, ∃ q : Fin c.toNat,
      (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)).key.row j = keyN q.1 ∧ F.Sh.2 (Lang.PF.row Sl q) = 0 ∧
      ∀ hc : ([] : List B.El).length = F.Sh.2 (Lang.PF.row Sl q),
        (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)).val.row j = F.toEl (F.join (Lang.PF.row Sl q) [] hc)) ∧
    ∀ q : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl q) = 0 →
      ∃ j : Fin (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)).n.toNat,
        (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)).key.row j = keyN q.1 ∧
        ∀ hc : ([] : List B.El).length = F.Sh.2 (Lang.PF.row Sl q),
          (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)).val.row j = F.toEl (F.join (Lang.PF.row Sl q) [] hc) := by
  have rows := cataStep_TL_rows wW hlt hw64 hmn hkk hm hw hz hnone0 hgl hRL h64
  refine ⟨fun j => ?_, fun q h0 => ?_⟩
  · obtain ⟨q, hq, h0, hv⟩ := rows j
    exact ⟨q, cataStep_TL_key hkl j q.1 hq, h0, hv⟩
  · obtain ⟨j, hj⟩ := cataStep_TL_cover hlt hw64 hmn hkk hm hw q h0
    obtain ⟨q', hq', -, hv⟩ := rows j
    obtain rfl : q' = q := Fin.ext (by omega)
    exact ⟨j, cataStep_TL_key hkl j q'.1 hq', hv⟩

/-- **`hUr`/`hUc` of `cataStep_V_holds`** for `TU = ⟨P.n, P.key, RU⟩`: `cataStep_TU_rows` with `x` the row's value (row form), and
`cataStep_TU_cover` with the covering row's `q'` equal to `q` by `keyN_inj` (cover form). -/
theorem cataStep_U_hyps {F : Lang.PF Obj true} {B : Obj} {c nu : USize} {Sl : Lang.PF.Cols false F c}
    {ms kk o' pu sl g kc ck : Enc} {a' : USize} {ku kck : Arr .i64 nu} {what1 what2 : String}
    {P : Tab (.atom .i64) B} {gu : ValsB false (F.app fun _ => .one) P.n} {RU : Vals (F.app fun _ => B) P.n}
    {W : Tab (.atom .i64) B} (wW : W.WF) (hc : c.toNat < 2 ^ 63)
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 1 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nu, pu)) (hsl : hasNul sl = false) (sw : Fin c.toNat → Nat)
    (hslw : ∀ r : Fin c.toNat, (raw .i64 c sl)[r.1]?.getD 0 = (sw r).toUInt64)
    (hg : kgather nu pu c sl = .ok g) (hkc : colConst nu a'.toUInt64 = .ok kc) (hck : colMap .add nu g kc = .ok ck)
    (hku : Arr.of .i64 nu pu what1 = .ok ku) (hkck : Arr.of .i64 nu ck what2 = .ok kck)
    (hP : Tab.comp (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) W = .ok P)
    (hgu : ValsB.gather P.n P.key.enc (Lang.PF.toV Sl) = .ok gu)
    (hRU : Tab.rollF (B := B) (Lang.PF.ofV gu) P.val = .ok RU)
    (hPn : P.n.toNat < 2 ^ 63) (h64 : System.Platform.numBits = 64) :
    (∀ i : Fin (⟨P.n, P.key, RU⟩ : Tab (.atom .i64) (F.app fun _ => B)).n.toNat, ∃ q : Fin c.toNat, ∃ x : B.El,
      F.Sh.2 (Lang.PF.row Sl q) = 1 ∧ (⟨P.n, P.key, RU⟩ : Tab (.atom .i64) (F.app fun _ => B)).key.row i = keyN q.1 ∧
      W.Holds (keyN (a'.toNat + sw q)) x ∧
      ∀ hc : [x].length = F.Sh.2 (Lang.PF.row Sl q),
        (⟨P.n, P.key, RU⟩ : Tab (.atom .i64) (F.app fun _ => B)).val.row i = F.toEl (F.join (Lang.PF.row Sl q) [x] hc)) ∧
    ∀ q : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl q) = 1 → ∀ x : B.El, W.Holds (keyN (a'.toNat + sw q)) x →
      ∃ i : Fin (⟨P.n, P.key, RU⟩ : Tab (.atom .i64) (F.app fun _ => B)).n.toNat,
        (⟨P.n, P.key, RU⟩ : Tab (.atom .i64) (F.app fun _ => B)).key.row i = keyN q.1 ∧
        ∀ hc : [x].length = F.Sh.2 (Lang.PF.row Sl q),
          (⟨P.n, P.key, RU⟩ : Tab (.atom .i64) (F.app fun _ => B)).val.row i = F.toEl (F.join (Lang.PF.row Sl q) [x] hc) := by
  have rows := cataStep_TU_rows wW hlt hw64 hmn hkk hm hw hsl sw hslw hg hkc hck hku hkck hP hgu hRU hPn h64
  refine ⟨fun i => ?_, fun q h1 x hx => ?_⟩
  · obtain ⟨q, h1, hk, hW, hv⟩ := rows i
    exact ⟨q, P.val.row i, h1, hk, hW, hv⟩
  · obtain ⟨i, hik, hiv⟩ := cataStep_TU_cover wW hlt hw64 hmn hkk hm hw hsl sw hslw hg hkc hck hku hkck hP q h1 x hx
    obtain ⟨q', h1', hk', -, hv⟩ := rows i
    obtain rfl : q' = q := Fin.ext (keyN_inj (by have := q'.2; omega) (by have := q.2; omega) (hk'.symm.trans hik))
    exact ⟨i, hik, fun hc => by rw [← hiv]; exact hv (by rw [hiv]; exact hc)⟩

/-- **The joined rows `V = TU ∪ TL` of `Tab.cataRelStep`**:`V` holds `(k, e)` iff `k` is a node `q` of the level and `e` is its
shape row joined to children `cs`, each of which holds in `W` at the key `a' + sw q + j`. `hL*`/`hU*` read the rows and the
cover of `TL` (arity `0`) and `TU` (arity `1`) off `cataStep_TL_rows`/`TU_rows`/`*_cover`; at most one child per row. -/
theorem cataStep_V_holds {F : Lang.PF Obj true} {B : Obj} {c : USize} {Sl : Lang.PF.Cols false F c}
    {TU TL V : Tab (.atom .i64) (F.app fun _ => B)} {W : Tab (.atom .i64) B} {a' : USize} (sw : Fin c.toNat → Nat)
    (hV : TU.union TL = .ok V) (wU : TU.WF) (wL : TL.WF) (har : ∀ q : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl q) ≤ 1)
    (hLr : ∀ j : Fin TL.n.toNat, ∃ q : Fin c.toNat, TL.key.row j = keyN q.1 ∧ F.Sh.2 (Lang.PF.row Sl q) = 0 ∧
      ∀ hc : ([] : List B.El).length = F.Sh.2 (Lang.PF.row Sl q), TL.val.row j = F.toEl (F.join (Lang.PF.row Sl q) [] hc))
    (hLc : ∀ q : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl q) = 0 → ∃ j : Fin TL.n.toNat, TL.key.row j = keyN q.1 ∧
      ∀ hc : ([] : List B.El).length = F.Sh.2 (Lang.PF.row Sl q), TL.val.row j = F.toEl (F.join (Lang.PF.row Sl q) [] hc))
    (hUr : ∀ i : Fin TU.n.toNat, ∃ q : Fin c.toNat, ∃ x : B.El, F.Sh.2 (Lang.PF.row Sl q) = 1 ∧ TU.key.row i = keyN q.1 ∧
      W.Holds (keyN (a'.toNat + sw q)) x ∧
      ∀ hc : [x].length = F.Sh.2 (Lang.PF.row Sl q), TU.val.row i = F.toEl (F.join (Lang.PF.row Sl q) [x] hc))
    (hUc : ∀ q : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl q) = 1 → ∀ x : B.El, W.Holds (keyN (a'.toNat + sw q)) x →
      ∃ i : Fin TU.n.toNat, TU.key.row i = keyN q.1 ∧
        ∀ hc : [x].length = F.Sh.2 (Lang.PF.row Sl q), TU.val.row i = F.toEl (F.join (Lang.PF.row Sl q) [x] hc))
    (k : (Obj.atom .i64).El) (e : (F.app fun _ => B).El) :
    V.Holds k e ↔ ∃ q : Fin c.toNat, k = keyN q.1 ∧ ∃ cs : List B.El, ∃ hc : cs.length = F.Sh.2 (Lang.PF.row Sl q),
      (∀ j (hj : j < cs.length), W.Holds (keyN (a'.toNat + sw q + j)) cs[j]) ∧ e = F.toEl (F.join (Lang.PF.row Sl q) cs hc) := by
  rw [Tab.union_holds hV wU wL]
  constructor
  · rintro (⟨i, hk, hv⟩ | ⟨j, hk, hv⟩)
    · obtain ⟨q, x, h1, hkq, hW, hval⟩ := hUr i
      have hc : [x].length = F.Sh.2 (Lang.PF.row Sl q) := by simp [h1]
      refine ⟨q, by rw [← hk]; exact hkq, [x], hc, fun j hj => ?_, by rw [← hv]; exact hval hc⟩
      obtain rfl : j = 0 := by simpa using hj
      simpa using hW
    · obtain ⟨q, hkq, h0, hval⟩ := hLr j
      have hc : ([] : List B.El).length = F.Sh.2 (Lang.PF.row Sl q) := by simp [h0]
      exact ⟨q, by rw [← hk]; exact hkq, [], hc, fun j hj => absurd hj (by simp), by rw [← hv]; exact hval hc⟩
  · rintro ⟨q, hk, cs, hc, hcs, he⟩
    by_cases h0 : F.Sh.2 (Lang.PF.row Sl q) = 0
    · obtain rfl : cs = [] := List.length_eq_zero_iff.1 (hc.trans h0)
      obtain ⟨j, hjk, hjv⟩ := hLc q h0
      exact Or.inr ⟨j, hjk.trans hk.symm, he ▸ (hjv hc)⟩
    · have h1 : F.Sh.2 (Lang.PF.row Sl q) = 1 := by have := har q; omega
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (hc.trans h1)
      obtain ⟨i, hik, hiv⟩ := hUc q h1 x (by simpa using hcs 0 (by simp))
      exact Or.inl ⟨i, hik.trans hk.symm, he ▸ (hiv hc)⟩

/-- **The composed rows `N = V ∘ h` of `Tab.cataRelStep`**: `h` run in the context that knows only `V`'s values (`dom`) is
`Tab.WF`, and `N` holds `(k, w)` iff `V` holds `(k, b)` for some `b` with `H b w`. -/
theorem cataStep_N_holds {F : Lang.PF Obj true} {B : Obj} {V : Tab (.atom .i64) (F.app fun _ => B)} {N : Tab (.atom .i64) B} {Y : Tab (F.app fun _ => B) B}
    {h : Rel (F.app fun _ => B) B} {H : Core.Rel (F.app fun _ => B).El B.El} (hH : ∀ K, K.WF → h.Reps K H) (wH : h.Wf)
    (wV : V.WF) (hY : h.runE { dom := some ⟨V.n, V.val⟩ } = .ok Y) (hN : Tab.comp V Y = .ok N) :
    N.WF ∧ ∀ k w, N.Holds k w ↔ ∃ b, V.Holds k b ∧ H b w := by
  have hK : Known.WF ({ dom := some ⟨V.n, V.val⟩ } : Known (F.app fun _ => B) B) := ⟨by exact wV.2, trivial, trivial⟩
  have wY := Rel.Wf.runE wH hK hY
  have ag := (Lang.GenK.reps_iff _ h H).1 (hH _ hK) Y hY
  refine ⟨Tab.comp_wf hN wV wY, fun k w => ?_⟩
  rw [Tab.comp_holds hN wV wY]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  obtain ⟨i, -, hi⟩ := hb
  exact ag b w ((Lang.GenK.side_some (o := (some ⟨V.n, V.val⟩ : Option ((n : USize) × Vals (F.app fun _ => B) n))) rfl b).2 ⟨i, hi⟩)
    rfl trivial

/-- **The last union of `Tab.cataRelStep`**: `W ∪ (N with every key shifted by the level start `a`)` holds `(k, v)` iff `W` does, or
`N` holds `(k', v)` with `k = k' + a` as `Int64`s. -/
theorem cataStep_T_holds {B : Obj} {N W T : Tab (.atom .i64) B} {a : USize} {kk e : Enc} {ky : Arr .i64 N.n} {w : String}
    (wN : N.WF) (wW : W.WF) (hc : colConst N.n a.toUInt64 = .ok kk) (hm : colMap .add N.n N.key.enc kk = .ok e)
    (hy : Arr.of .i64 N.n e w = .ok ky) (hT : W.union ⟨N.n, ky, N.val⟩ = .ok T) :
    T.WF ∧ ∀ k v, T.Holds k v ↔ W.Holds k v ∨ ∃ k', N.Holds k' v ∧ k = k' + a.toUInt64.toInt64 := by
  have wK : Tab.WF (⟨N.n, ky, N.val⟩ : Tab (.atom .i64) B) := ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], wN.2⟩
  refine ⟨Tab.union_wf hT wW wK, fun k v => ?_⟩
  rw [Tab.union_holds hT wW wK]
  refine or_congr_right ⟨fun ⟨i, hk, hv⟩ => ⟨N.key.row i, ⟨i, rfl, hv⟩, ?_⟩, fun ⟨k', ⟨i, hk', hv⟩, hk⟩ => ⟨i, ?_, hv⟩⟩
  · rw [← hk]; exact (shiftKey_row hc hm hy i)
  · rw [hk, ← hk']; exact (shiftKey_row hc hm hy i)

/-- **`Vals.nub` does not add rows**: `sel` of `nub_sorted` is injective (`nub_distinct`). -/
theorem Vals.nub_n_le {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    (hw : Vals.WF x) : r.1.toNat ≤ n.toNat := by
  obtain ⟨es, -, -, -, -, -, -, -, hes, -⟩ := Vals.nub_ok h
  obtain ⟨sel, hsel, -⟩ := Vals.nub_sorted h hes
  have inj : Function.Injective sel := fun j j' e =>
    Decidable.byContradiction fun hne => Vals.nub_distinct h hw hne (by rw [hsel, hsel, e])
  let g (i : Nat) : Nat := if h : i < r.1.toNat then (sel ⟨i, h⟩).1 else 0
  have := nodup_length_le (l₁ := (List.range r.1.toNat).map g) (l₂ := List.range n.toNat)
    (List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {a b} ha hb hne e => hne (by
      have ha := List.mem_range.1 ha
      have hb := List.mem_range.1 hb
      simp only [g, dif_pos ha, dif_pos hb] at e
      exact congrArg Fin.val (inj (Fin.ext e))))) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi := List.mem_range.1 hi
      simp only [g, dif_pos hi]
      exact List.mem_range.2 (sel _).2
  simpa using this

/-- **`Tab.canon` does not add rows.** -/
theorem Tab.canon_n_le {k v : Obj} {R t : Tab k v} (h : R.canon = .ok t) (hR : R.WF) : t.n.toNat ≤ R.n.toNat := by
  unfold Tab.canon at h
  cases hn : Vals.nub (A := .prod k v) (R.key, R.val) with
  | error e => simp [hn, Functor.map, Except.map] at h
  | ok y =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h
    subst h; exact Vals.nub_n_le hn hR

/-- **`Tab.comp` answers on fewer than `2^63` rows** (its answer is a `canon`, `comp_canon`; `canon_n_le`, `canon_n_lt`). -/
theorem Tab.comp_n_lt {A B C : Obj} {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : R.comp S = .ok T) (hR : R.WF)
    (hS : S.WF) : T.n.toNat < 2 ^ 63 := by
  obtain ⟨U, hU, wU, -⟩ := Tab.comp_canon h hR hS
  exact Nat.lt_of_le_of_lt (Tab.canon_n_le hU wU) (Tab.canon_n_lt hU)

/-- **`TL` of `Tab.cataRelStep` is `Tab.WF`**: its key is an `Arr`; its value is `rollF` over the leaf shapes (every one of arity `0`, so
the count sum is `0 * nl`) and `none0`, by `Tab.rollF_wf`. `hpl` is `F.places < 2^63`. -/
theorem cataStep_wL {F : Lang.PF Obj true} {B : Obj} {c nl : USize} {Sl : Lang.PF.Cols false F c}
    {ms kk o' pl z : Enc} {none0 : Vals B 0} {gl : ValsB false (F.app fun _ => .one) nl} {kl : Arr .i64 nl}
    {RL : Vals (F.app fun _ => B) nl} {W : Tab (.atom .i64) B} (wW : W.WF) (hSl : Lang.PF.WFOn Sl fun _ => True)
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 0 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nl, pl)) (hnone0 : ValsB.gather 0 z W.val = .ok none0)
    (hgl : ValsB.gather nl pl (Lang.PF.toV Sl) = .ok gl) (hRL : Tab.rollF (B := B) (Lang.PF.ofV gl) none0 = .ok RL)
    (hpl : F.places < 2 ^ 63) (h64 : System.Platform.numBits = 64) :
    Tab.WF (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)) := by
  have h1 := (onEq_ar (ar := fun r => F.Sh.2 (Lang.PF.row Sl r)) hlt hw64 hmn hkk hm hw).1
  have hd : ∀ j' < nl.toNat, Lang.PF.cntAt (Lang.PF.ofV (G := F) gl) j' = 0 := fun j' hj' => by
    obtain ⟨r, hr, h0⟩ := h1 j' hj'
    obtain ⟨i, hi, hrow⟩ := shapeGather_row hgl ⟨j', hj'⟩
    have : i = r := Fin.ext (hi.symm.trans hr)
    subst this
    simp only [Lang.PF.cntAt, dif_pos hj']
    rw [hrow]; exact h0
  refine ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], Tab.rollF_wf (Lang.PF.ofV gl) none0 RL hRL
    (Vals.gather_wf hnone0 wW.2) (shapeGather_wf hgl hSl) ?_ (by simpa using hpl) h64⟩
  rw [sum_range_const _ hd]; simp

/-- **`TU` of `Tab.cataRelStep` is `Tab.WF`**: its key is `P`'s (`Tab.comp_wf`); its value is `rollF` over the node shapes (every one of
arity `1`, read off `cataStep_TU_rows` and the gather's index word, so the count sum is `1 * P.n`) and `P.val`, by `Tab.rollF_wf`.
`hpP` is `F.places + P.n < 2^63` (the guard of `Tab.cataRelStep` after `P`). -/
theorem cataStep_wU {F : Lang.PF Obj true} {B : Obj} {c nu : USize} {Sl : Lang.PF.Cols false F c}
    {ms kk o' pu sl g kc ck : Enc} {a' : USize} {ku kck : Arr .i64 nu} {what1 what2 : String}
    {P : Tab (.atom .i64) B} {gu : ValsB false (F.app fun _ => .one) P.n} {RU : Vals (F.app fun _ => B) P.n}
    {W : Tab (.atom .i64) B} (wW : W.WF) (hSl : Lang.PF.WFOn Sl fun _ => True)
    (hlt : ∀ r : Fin c.toNat, F.Sh.2 (Lang.PF.row Sl r) < 2 ^ 63)
    (hw64 : ∀ r : Fin c.toNat, (raw .i64 c ms)[r.1]?.getD 0 = (F.Sh.2 (Lang.PF.row Sl r)).toUInt64)
    (hmn : hasNul ms = false) (hkk : colConst c 1 = .ok kk) (hm : colMap .eq c ms kk = .ok o')
    (hw : whereCol c o' = .ok (nu, pu)) (hsl : hasNul sl = false) (sw : Fin c.toNat → Nat)
    (hslw : ∀ r : Fin c.toNat, (raw .i64 c sl)[r.1]?.getD 0 = (sw r).toUInt64)
    (hg : kgather nu pu c sl = .ok g) (hkc : colConst nu a'.toUInt64 = .ok kc) (hck : colMap .add nu g kc = .ok ck)
    (hku : Arr.of .i64 nu pu what1 = .ok ku) (hkck : Arr.of .i64 nu ck what2 = .ok kck)
    (hP : Tab.comp (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) W = .ok P)
    (hgu : ValsB.gather P.n P.key.enc (Lang.PF.toV Sl) = .ok gu)
    (hRU : Tab.rollF (B := B) (Lang.PF.ofV gu) P.val = .ok RU)
    (hpP : F.places + P.n.toNat < 2 ^ 63) (h64 : System.Platform.numBits = 64) :
    Tab.WF (⟨P.n, P.key, RU⟩ : Tab (.atom .i64) (F.app fun _ => B)) := by
  have wR : Tab.WF (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) :=
    ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn]⟩
  have wP := Tab.comp_wf hP wR wW
  have hPn : P.n.toNat < 2 ^ 63 := Tab.comp_n_lt hP wR wW
  have hd : ∀ j' < P.n.toNat, Lang.PF.cntAt (Lang.PF.ofV (G := F) gu) j' = 1 := fun j' hj' => by
    obtain ⟨q, h0, hk, -, -⟩ := cataStep_TU_rows wW hlt hw64 hmn hkk hm hw hsl sw hslw hg hkc hck hku hkck hP hgu hRU hPn h64
      ⟨j', hj'⟩
    obtain ⟨q', hq', hrow⟩ := shapeGather_row hgu ⟨j', hj'⟩
    have e2 : P.key.row ⟨j', hj'⟩ = ((raw .i64 P.n P.key.enc)[j']?.getD 0).toInt64 := Arr.get_i64 _ _
    have hword : (raw .i64 P.n P.key.enc)[j']?.getD 0 = q.1.toUInt64 := toInt64_inj (by rw [← e2, hk]; rfl)
    have hqc : q.1 < 2 ^ 64 := by
      have := q.2; have := c.toNat_lt_size; rw [USize.size_eq_two_pow, h64] at this; omega
    have : q' = q := Fin.ext (by
      rw [← hq', hword]; simp [Nat.mod_eq_of_lt hqc])
    subst this
    simp only [Lang.PF.cntAt, dif_pos hj']
    rw [hrow]; exact h0
  refine ⟨wP.1, Tab.rollF_wf (Lang.PF.ofV gu) P.val RU hRU wP.2 (shapeGather_wf hgu hSl) ?_ hpP h64⟩
  rw [sum_range_const _ hd]; simpa using hPn
/-- **The round `Step`** of the relation path (`Tab.cataRelStep`): `X` and, for each node `a + q` of the level (`q < c`), the
value `w` with `H (F.toEl (join shape children)) w`, the children being the `X`-values at the keys `a' + sOf (a + q) + j`
of the next level (`sOf` the arity prefix sums, `ri` the payload row of a sorted node). -/
def cataStepDen {F : Lang.PF Obj true} {m : USize} {B : Obj} (S : Lang.PF.Cols false F m) (a a' c : Nat)
    (ri sOf : Nat → Nat) (H : Core.Rel (F.app fun _ => B).El B.El) (X : Core.Rel (Obj.atom .i64).El B.El) :
    Core.Rel (Obj.atom .i64).El B.El :=
  Core.Rel.union X
    (Core.Rel.comp (Core.Rel.recip (Core.Rel.graph keyN)) (Core.Rel.comp (Core.Rel.corefl (Nat.le a))
      (Core.Rel.comp (Core.Rel.corefl (GT.gt (a + c)))
        (Core.Rel.comp (Core.Rel.rpair (Core.Rel.comp (Core.Rel.graph ri) (Core.Rel.recip (Core.Rel.graph Fin.val)))
            (Core.Rel.id Nat))
          (Core.Rel.comp (Core.Rel.graph fun p : Fin m.toNat × Nat =>
              F.join (Lang.PF.row S p.1) (List.ofFn fun j : Fin (F.Sh.2 (Lang.PF.row S p.1)) => keyN (a' + sOf p.2 + j))
                List.length_ofFn)
            (Core.Rel.comp (F.mapDen X) (Core.Rel.comp (Core.Rel.graph F.toEl) H)))))))

/-- The pointwise form of `cataStepDen`. -/
theorem cataStepDen_iff {F : Lang.PF Obj true} {m : USize} {B : Obj} (S : Lang.PF.Cols false F m) (a a' c : Nat)
    (ri sOf : Nat → Nat) (H : Core.Rel (F.app fun _ => B).El B.El) (X : Core.Rel (Obj.atom .i64).El B.El)
    (k : (Obj.atom .i64).El) (w : B.El) :
    cataStepDen S a a' c ri sOf H X k w ↔ X k w ∨ ∃ q < c, ∃ i : Fin m.toNat, ri (a + q) = i.1 ∧ k = keyN (a + q) ∧
      ∃ cs : List B.El, ∃ hc : cs.length = F.Sh.2 (Lang.PF.row S i),
        (∀ j (hj : j < cs.length), X (keyN (a' + sOf (a + q) + j)) cs[j]) ∧
        H (F.toEl (F.join (Lang.PF.row S i) cs hc)) w := by
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨n, hk, n1, ⟨h1, ha⟩, n2, ⟨h2, hb⟩, ⟨i, n3⟩, ⟨⟨r, hr, hri⟩, hn⟩, y, rfl, ys, hm, z, rfl, hH⟩
    subst h1 h2 hn
    have ha : a ≤ n := ha
    have hb : n < a + c := hb
    obtain ⟨ds, hd, rfl, hall⟩ := (Lang.PF.mapDen_join F _ _ _ _ _).1 hm
    obtain ⟨q, rfl⟩ : ∃ q, n = a + q := ⟨n - a, by omega⟩
    refine ⟨q, by omega, i, hr ▸ hri, hk, ds, hd, fun j hj => ?_, hH⟩
    have := hall.get j (by rw [List.length_ofFn, ← hd]; exact hj) hj
    simpa using this
  · rintro ⟨q, hq, i, hi, hk, cs, hc, hcs, hH⟩
    refine ⟨a + q, hk, a + q, ⟨rfl, show a ≤ a + q by omega⟩, a + q, ⟨rfl, show a + q < a + c by omega⟩, (i, a + q), ⟨⟨ri (a + q), rfl, hi⟩, rfl⟩, _, rfl,
      _, (Lang.PF.mapDen_join F _ _ _ _ _).2 ⟨cs, hc, rfl, Lang.All2.of_get (by simpa using hc.symm) fun j hj hj' => ?_⟩, _, rfl, hH⟩
    simpa using hcs j hj'

/-- **`Tab.cataRelStep` denotes `cataStepDen`** and is `Tab.WF`: `cata_ar_facts`, `levelS_word` and the `*_hyps` lemmas feed
`cataStep_V_holds`, `cataStep_N_holds`, `cataStep_T_holds`; `hpl` is `F.places < 2^63` (the rest of the `rollF_wf` bounds come
from the guard after `P` and `Tab.comp_n_lt`). -/
theorem Tab.cataRelStep_rep {F : Lang.PF Obj true} {n m : USize} {B : Obj} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : Lang.PF.Cols false F m} {L : Levels} {h : Rel (F.app fun _ => B) B} {H : Core.Rel (F.app fun _ => B).El B.El}
    (hH : ∀ K, K.WF → h.Reps K H) (wH : h.Wf) {l : Nat} {a c a' : USize} (hb : L.bounds l = .ok (a, c, a'))
    (hbd : a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat) (hc : c.toNat < 2 ^ 63)
    (hn : hasNul L.row = false) (hnm : hasNul L.m = false) (hns : hasNul L.s = false)
    (har : ∀ q < L.T.toNat, ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[q]?.getD 0).toNat = i.1 ∧
      (raw .i64 L.T L.m)[q]?.getD 0 = (F.Sh.2 (Lang.PF.row S i)).toUInt64 ∧ F.Sh.2 (Lang.PF.row S i) < 2 ^ 63)
    {sOf : Nat → Nat} (hs : ∀ q < L.T.toNat, (raw .i64 L.T L.s)[q]?.getD 0 = (sOf q).toUInt64)
    (h64 : System.Platform.numBits = 64) (hSw : Lang.PF.WFOn S (fun _ => True)) (hpl : F.places < 2 ^ 63)
    {W T : Tab (.atom .i64) B} (wW : W.WF) (hT : Tab.cataRelStep ⟨m, lo, up, d, S⟩ L h l W = .ok T) :
    T.WF ∧ Rep.rep T = cataStepDen S a.toNat a'.toNat c.toNat (fun q => ((raw .i64 L.T L.row)[q]?.getD 0).toNat) sOf H
      (Rep.rep W) := by
  unfold Tab.cataRelStep at hT
  rw [hb] at hT
  simp only [bind, Except.bind_eq_ok'] at hT
  obtain ⟨p0, hp0, pp, hpp, ix, hix, ms, hms, sl, hsl, hT⟩ := hT
  cases Except.ok.inj hp0
  obtain ⟨⟨K1, o1⟩, ⟨kk1, hkk1, o1', hm1, hw1⟩, hT⟩ := hT
  have hK1 : K1 = 0 := Decidable.byContradiction fun hne => by
    simp [hne, Except.bind] at hT
    repeat' (first | cases hT | split at hT)
  simp only [hK1, ne_eq, not_true_eq_false, ↓reduceIte] at hT
  simp only [Except.bind_eq_ok'] at hT
  obtain ⟨u, hu, Sl, hSl, hT⟩ := hT
  obtain ⟨r0, ⟨kk0, hkk0, o0', hm0, hw0⟩, hT⟩ := hT
  obtain ⟨z, hz, none0, hnone0, kl, hkl, gl, hgl, RL, hRL, hT⟩ := hT
  obtain ⟨ru, ⟨kk1', hkk1', o1'', hm1', hw1'⟩, hT⟩ := hT
  obtain ⟨g, hg, kc, hkc, ck, hck, ku, hku, kck, hkck, P, hP, hT⟩ := hT
  obtain ⟨nl, pl⟩ := r0
  obtain ⟨nu, pu⟩ := ru
  dsimp only at *
  have hpP : F.places + P.n.toNat < 2 ^ 63 := Decidable.byContradiction fun hne => by
    rw [if_pos (Nat.not_lt.1 hne)] at hT
    simp [Except.bind] at hT
  rw [if_neg (Nat.not_le.2 hpP)] at hT
  simp only [Except.bind_eq_ok'] at hT
  obtain ⟨u2, hu2, gu, hgu, RU, hRU, V, hV, Y, hY, N, hN, kk, hkk, e, hme, ky, hky, hT⟩ := hT
  have haT : a.toNat + c.toNat ≤ L.T.toNat := by omega
  obtain ⟨hmn, hw64, hlt⟩ := cata_ar_facts hSl hpp hix hms hc hn hnm haT har
  have har1 := cata_ar_le_one hSl hpp hix hms hc hn hnm haT har hkk1 hm1 hw1 hK1
  have hSl' := Tab.levelShapes_wf hSl hSw
  have hsln : hasNul sl = false := kgather_nul hsl hns
  have hslw := levelS_word hpp hix hsl hc hns haT hs
  have wL : Tab.WF (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)) := cataStep_wL wW hSl' hlt hw64 hmn hkk0 hm0 hw0 hnone0 hgl hRL hpl h64
  have hL := cataStep_L_hyps wW hlt hw64 hmn hkk0 hm0 hw0 hz hnone0 hkl hgl hRL h64
  have wR : Tab.WF (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) :=
    ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn]⟩
  have hPn := Tab.comp_n_lt hP wR wW
  have wU := cataStep_wU wW hSl' hlt hw64 hmn hkk1' hm1' hw1' hsln (fun r : Fin c.toNat => sOf (a.toNat + r.1)) hslw hg hkc hck hku
    hkck hP hgu hRU hpP h64
  have hU := cataStep_U_hyps wW hc hlt hw64 hmn hkk1' hm1' hw1' hsln (fun r : Fin c.toNat => sOf (a.toNat + r.1)) hslw hg hkc hck
    hku hkck hP hgu hRU hPn h64
  have hVh := cataStep_V_holds (fun r : Fin c.toNat => sOf (a.toNat + r.1)) hV wU wL har1 hL.1 hL.2 hU.1 hU.2
  have wV := Tab.union_wf hV wU wL
  obtain ⟨wN, hNh⟩ := cataStep_N_holds hH wH wV hY hN
  obtain ⟨wT, hTh⟩ := cataStep_T_holds wN wW hkk hme hky hT
  have tr : ∀ {r r' : _} (cs : List B.El), r = r' → ∀ (h1 : cs.length = F.Sh.2 r) (h2 : cs.length = F.Sh.2 r'),
      F.join r cs h1 = F.join r' cs h2 := by
    intro r r' cs e; subst e; intros; rfl
  refine ⟨wT, funext fun k => funext fun w => propext ?_⟩
  simp only [cataStepDen_iff, Rep.rep_apply]
  rw [hTh]
  refine or_congr_right ⟨fun ⟨k', hN', hk⟩ => ?_, fun ⟨q, hq, i, hi, hk, cs, hc', hcs, hH'⟩ => ?_⟩
  · obtain ⟨b, hVb, hHb⟩ := (hNh k' w).1 hN'
    obtain ⟨q, hk', cs, hc', hcs, hb⟩ := (hVh k' b).1 hVb
    obtain ⟨i, hi, hrow⟩ := Tab.levelShapes_row hSl hc hn haT q
    refine ⟨q.1, q.2, i, hi, by rw [hk, hk']; exact keyN_add q.1 a, cs, hrow ▸ hc', hcs, ?_⟩
    subst hb
    rwa [← tr cs hrow hc' (hrow ▸ hc')]
  · let q : Fin c.toNat := ⟨q, hq⟩
    obtain ⟨i', hi', hrow⟩ := Tab.levelShapes_row hSl hc hn haT q
    obtain rfl : i' = i := Fin.ext (hi'.symm.trans hi)
    have hc'' : cs.length = F.Sh.2 (Lang.PF.row Sl q) := hrow ▸ hc'
    refine ⟨keyN q.1, (hNh _ w).2 ⟨_, (hVh _ _).2 ⟨q, rfl, cs, hc'', hcs, rfl⟩, ?_⟩, ?_⟩
    · rw [tr cs hrow hc'' hc']; exact hH'
    · rw [keyN_add]; exact hk


/-- **`Tab.cataRelStep` is `Tab.WF`** with no `H` (`cataRelStep_rep` without its denotation: `gen_wf` has no meaning to represent). -/
theorem Tab.cataRelStep_wf {F : Lang.PF Obj true} {n m : USize} {B : Obj} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : Lang.PF.Cols false F m} {L : Levels} {h : Rel (F.app fun _ => B) B}
    (wH : h.Wf) {l : Nat} {a c a' : USize} (hb : L.bounds l = .ok (a, c, a'))
    (hbd : a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat) (hc : c.toNat < 2 ^ 63)
    (hn : hasNul L.row = false) (hnm : hasNul L.m = false) (hns : hasNul L.s = false)
    (har : ∀ q < L.T.toNat, ∃ i : Fin m.toNat, ((raw .i64 L.T L.row)[q]?.getD 0).toNat = i.1 ∧
      (raw .i64 L.T L.m)[q]?.getD 0 = (F.Sh.2 (Lang.PF.row S i)).toUInt64 ∧ F.Sh.2 (Lang.PF.row S i) < 2 ^ 63)
    {sOf : Nat → Nat} (hs : ∀ q < L.T.toNat, (raw .i64 L.T L.s)[q]?.getD 0 = (sOf q).toUInt64)
    (h64 : System.Platform.numBits = 64) (hSw : Lang.PF.WFOn S (fun _ => True)) (hpl : F.places < 2 ^ 63)
    {W T : Tab (.atom .i64) B} (wW : W.WF) (hT : Tab.cataRelStep ⟨m, lo, up, d, S⟩ L h l W = .ok T) :
    T.WF := by
  unfold Tab.cataRelStep at hT
  rw [hb] at hT
  simp only [bind, Except.bind_eq_ok'] at hT
  obtain ⟨p0, hp0, pp, hpp, ix, hix, ms, hms, sl, hsl, hT⟩ := hT
  cases Except.ok.inj hp0
  obtain ⟨⟨K1, o1⟩, ⟨kk1, hkk1, o1', hm1, hw1⟩, hT⟩ := hT
  have hK1 : K1 = 0 := Decidable.byContradiction fun hne => by
    simp [hne, Except.bind] at hT
    repeat' (first | cases hT | split at hT)
  simp only [hK1, ne_eq, not_true_eq_false, ↓reduceIte] at hT
  simp only [Except.bind_eq_ok'] at hT
  obtain ⟨u, hu, Sl, hSl, hT⟩ := hT
  obtain ⟨r0, ⟨kk0, hkk0, o0', hm0, hw0⟩, hT⟩ := hT
  obtain ⟨z, hz, none0, hnone0, kl, hkl, gl, hgl, RL, hRL, hT⟩ := hT
  obtain ⟨ru, ⟨kk1', hkk1', o1'', hm1', hw1'⟩, hT⟩ := hT
  obtain ⟨g, hg, kc, hkc, ck, hck, ku, hku, kck, hkck, P, hP, hT⟩ := hT
  obtain ⟨nl, pl⟩ := r0
  obtain ⟨nu, pu⟩ := ru
  dsimp only at *
  have hpP : F.places + P.n.toNat < 2 ^ 63 := Decidable.byContradiction fun hne => by
    rw [if_pos (Nat.not_lt.1 hne)] at hT
    simp [Except.bind] at hT
  rw [if_neg (Nat.not_le.2 hpP)] at hT
  simp only [Except.bind_eq_ok'] at hT
  obtain ⟨u2, hu2, gu, hgu, RU, hRU, V, hV, Y, hY, N, hN, kk, hkk, e, hme, ky, hky, hT⟩ := hT
  have haT : a.toNat + c.toNat ≤ L.T.toNat := by omega
  obtain ⟨hmn, hw64, hlt⟩ := cata_ar_facts hSl hpp hix hms hc hn hnm haT har
  have hSl' := Tab.levelShapes_wf hSl hSw
  have hsln : hasNul sl = false := kgather_nul hsl hns
  have hslw := levelS_word hpp hix hsl hc hns haT hs
  have wL : Tab.WF (⟨nl, kl, RL⟩ : Tab (.atom .i64) (F.app fun _ => B)) := cataStep_wL wW hSl' hlt hw64 hmn hkk0 hm0 hw0 hnone0 hgl hRL hpl h64
  have wR : Tab.WF (⟨nu, ku, kck⟩ : Tab (.atom .i64) (.atom .i64)) :=
    ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn]⟩
  have hPn := Tab.comp_n_lt hP wR wW
  have wU := cataStep_wU wW hSl' hlt hw64 hmn hkk1' hm1' hw1' hsln (fun r : Fin c.toNat => sOf (a.toNat + r.1)) hslw hg hkc hck hku
    hkck hP hgu hRU hpP h64
  have wV := Tab.union_wf hV wU wL
  have hK : Known.WF ({ dom := some ⟨V.n, V.val⟩ } : Known (F.app fun _ => B) B) := ⟨by exact wV.2, trivial, trivial⟩
  exact (cataStep_T_holds (Tab.comp_wf hN wV (Rel.Wf.runE wH hK hY)) wW hkk hme hky hT).1
/-- **The round of level `l`** at the state level: `cataStepDen` at the bounds of `L.bounds l`, `ri` the payload row of a
sorted node and `sOf` its side word (`L.row`, `L.s`); a level past the last has no round. -/
def levelStepDen {F : Lang.PF Obj true} {m : USize} {B : Obj} (S : Lang.PF.Cols false F m) (L : Levels)
    (H : Core.Rel (F.app fun _ => B).El B.El) (l : Nat) (X : Core.Rel (Obj.atom .i64).El B.El) :
    Core.Rel (Obj.atom .i64).El B.El :=
  match L.bounds l with
  | .ok (a, c, a') => cataStepDen S a.toNat a'.toNat c.toNat (fun q => ((raw .i64 L.T L.row)[q]?.getD 0).toNat)
      (fun q => ((raw .i64 L.T L.s)[q]?.getD 0).toNat) H X
  | .error _ => X

/-- The forest column of `levels_wf` is a `DepthForest` (`treeCheck`, as in `levels_wf`'s call of `levels_children`). -/
theorem levels_forest {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True) :
    DepthForest xs := by
  have hb := cell_bounds hSN hEN hm63 hwf
  have hE : ∀ i, EN i < 2 ^ 63 := fun i => by have := hb i; omega
  have hbd := hwf.2.2.1
  have hse : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64 := by
    intro i hi
    subst hSN hEN
    have : 0 ≤ (lo.get ⟨i, hi⟩).toInt ∧ (lo.get ⟨i, hi⟩).toInt ≤ (up.get ⟨i, hi⟩).toInt ∧
        (up.get ⟨i, hi⟩).toInt ≤ (m.toNat : Int) := hbd ⟨i, hi⟩ trivial
    exact ⟨cellWord_hse lo hi (by omega), cellWord_hse up hi (by omega)⟩
  subst hxs
  exact fix_forest hwf hse (fun i => (hb i).2.1) hE

/-- The node count of a forest column whose cell lengths sum below `2^63` is below `2^63`. -/
theorem levels_xs_lt {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63) : xs.length < 2 ^ 63 := by
  have hb := cell_bounds hSN hEN hm63 hwf
  have hsz : (Lang.PF.rowsImpl S).size = m.toNat := by rw [Lang.PF.rowsImpl_eq]; exact Array.size_ofFn
  subst hxs
  rw [cellForest_length _ _ _ _ _ _ (fun i _ => by have := (hb i).2.2; omega), cellNodes_length]
  exact hs

/-- **`Tab.cataRounds` of `Tab.cataRelStep` holds the levels' rounds**: for `L` the result of `Tab.levels` on a well-formed forest
column (the hypotheses of `levels_wf`), the per-level bounds (`levels_side`, `Levels.bounds_eq`: `Fs` is monotone because
`dep Fs[j] = j`), the null-freeness (`levels_nul`) and the arity words (`levels_arity`) are discharged here, so `N ≤ L.nlev`
rounds from `P` take `rep P` to `cataRel (levelStepDen S L H) N (rep P)`. `sOf` is `L.s` itself. -/
theorem Tab.cataRounds_levels {F : Lang.PF Obj true} {n m : USize} {B : Obj} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : Lang.PF.Cols false F m} {L : Levels} {h : Rel (F.app fun _ => B) B} {H : Core.Rel (F.app fun _ => B).El B.El}
    {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hH : ∀ K, K.WF → h.Reps K H) (wH : h.Wf)
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hL : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L)
    (h64 : System.Platform.numBits = 64) (hSw : Lang.PF.WFOn S (fun _ => True)) (hpl : F.places < 2 ^ 63) :
    ∀ N, N ≤ L.nlev → ∀ P res, Tab.cataRounds (Tab.cataRelStep ⟨m, lo, up, d, S⟩ L h) N P = .ok res → P.WF →
      res.WF ∧ Rep.rep res = cataRel (levelStepDen S L H) N (Rep.rep P) := by
  obtain ⟨hn, hnm, hns⟩ := levels_nul hL
  have har := levels_arity hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨g, Fs, hg, hT, -, hmono, hnl, hfw, hFs, -, -⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs hL
  have hxl := levels_xs_lt hSN hEN hxs hm63 hwf hs
  have hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧
      (a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat) ∧ c.toNat < 2 ^ 63 := by
    intro l hl
    rw [hnl] at hl
    obtain ⟨a, c, a', hb, ha, ha', hc⟩ := Levels.bounds_eq (Tab.levels_first hL) hT hnl hfw hmono hFs l hl
    have h1 := (hFs l hl).1
    have h2 : Fs[l] ≤ (Fs ++ [xs.length]).getD (l + 1) 0 ∧ (Fs ++ [xs.length]).getD (l + 1) 0 ≤ xs.length := by
      by_cases h' : l + 1 < Fs.length
      · have e : (Fs ++ [xs.length]).getD (l + 1) 0 = Fs[l + 1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h', List.getElem?_eq_getElem h']
        rw [e]
        have h3 := (hFs (l + 1) h').1
        refine ⟨Nat.not_lt.1 fun hlt => ?_, by omega⟩
        have := hmono _ _ (Nat.le_of_lt hlt) (hFs l hl).1
        have e1 := (hFs (l + 1) h').2.1
        have e2 := (hFs l hl).2.1
        omega
      · have e : (Fs ++ [xs.length]).getD (l + 1) 0 = xs.length := by
          simp [List.getD_eq_getElem?_getD, show l + 1 = Fs.length by omega]
        omega
    refine ⟨a, c, a', hb, ⟨by omega, by omega⟩, by omega⟩
  intro N
  induction N with
  | zero =>
    intro _ P res hr wP
    simp only [Tab.cataRounds, pure, Except.pure] at hr; cases hr
    exact ⟨wP, rfl⟩
  | succ N ih =>
    intro hN P res hr wP
    simp only [Tab.cataRounds, bind, Except.bind_eq_ok'] at hr
    obtain ⟨T, hT, T', hT', hr⟩ := hr
    obtain ⟨a, c, a', hb, hbd, hc⟩ := hlev N hN
    obtain ⟨wT, hTr⟩ := Tab.cataRelStep_rep hH wH hb hbd hc hn hnm hns har (sOf := fun q => ((raw .i64 L.T L.s)[q]?.getD 0).toNat)
      (fun q _ => by simp) h64 hSw hpl wP hT
    have wT' := Tab.pack_wf hT' wT
    obtain ⟨wres, ih'⟩ := ih (by omega) T' res hr wT'
    refine ⟨wres, ?_⟩
    have : Rep.rep T' = Rep.rep T := funext fun k => funext fun v => propext (Tab.pack_holds hT' wT k v)
    rw [ih', this, hTr]
    simp only [cataRel, levelStepDen, hb]

theorem Tab.cataRounds_wf {F : Lang.PF Obj true} {n m : USize} {B : Obj} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : Lang.PF.Cols false F m} {L : Levels} {h : Rel (F.app fun _ => B) B}
    {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (wH : h.Wf)
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hL : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L)
    (h64 : System.Platform.numBits = 64) (hSw : Lang.PF.WFOn S (fun _ => True)) (hpl : F.places < 2 ^ 63) :
    ∀ N, N ≤ L.nlev → ∀ P res, Tab.cataRounds (Tab.cataRelStep ⟨m, lo, up, d, S⟩ L h) N P = .ok res → P.WF →
      res.WF := by
  obtain ⟨hn, hnm, hns⟩ := levels_nul hL
  have har := levels_arity hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨g, Fs, hg, hT, -, hmono, hnl, hfw, hFs, -, -⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs hL
  have hxl := levels_xs_lt hSN hEN hxs hm63 hwf hs
  have hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧
      (a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat) ∧ c.toNat < 2 ^ 63 := by
    intro l hl
    rw [hnl] at hl
    obtain ⟨a, c, a', hb, ha, ha', hc⟩ := Levels.bounds_eq (Tab.levels_first hL) hT hnl hfw hmono hFs l hl
    have h1 := (hFs l hl).1
    have h2 : Fs[l] ≤ (Fs ++ [xs.length]).getD (l + 1) 0 ∧ (Fs ++ [xs.length]).getD (l + 1) 0 ≤ xs.length := by
      by_cases h' : l + 1 < Fs.length
      · have e : (Fs ++ [xs.length]).getD (l + 1) 0 = Fs[l + 1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h', List.getElem?_eq_getElem h']
        rw [e]
        have h3 := (hFs (l + 1) h').1
        refine ⟨Nat.not_lt.1 fun hlt => ?_, by omega⟩
        have := hmono _ _ (Nat.le_of_lt hlt) (hFs l hl).1
        have e1 := (hFs (l + 1) h').2.1
        have e2 := (hFs l hl).2.1
        omega
      · have e : (Fs ++ [xs.length]).getD (l + 1) 0 = xs.length := by
          simp [List.getD_eq_getElem?_getD, show l + 1 = Fs.length by omega]
        omega
    refine ⟨a, c, a', hb, ⟨by omega, by omega⟩, by omega⟩
  intro N
  induction N with
  | zero =>
    intro _ P res hr wP
    simp only [Tab.cataRounds, pure, Except.pure] at hr; cases hr
    exact wP
  | succ N ih =>
    intro hN P res hr wP
    simp only [Tab.cataRounds, bind, Except.bind_eq_ok'] at hr
    obtain ⟨T, hT, T', hT', hr⟩ := hr
    obtain ⟨a, c, a', hb, hbd, hc⟩ := hlev N hN
    have wT := Tab.cataRelStep_wf wH hb hbd hc hn hnm hns har
      (sOf := fun q => ((raw .i64 L.T L.s)[q]?.getD 0).toNat) (fun q _ => by simp) h64 hSw hpl wP hT
    exact ih (by omega) T' res hr (Tab.pack_wf hT' wT)


/-- **The children keys of a round are the previous round's rows** (c31a): in round `l` the node at sorted row `a + p`
reads its `j`-th child at key `a' + s + j`, `s` its side word (`sOf (a + p)` of `levelStepDen`); that key lies in the block
`[a2, a2 + c2)` of level `l + 1` (the rows round `l + 1` writes) and its sorted row `g[a' + s + j]` is the forest node `i`, the
`(s + j)`-th of level `l + 1`, whose parent is the node `g[a + p]` itself. -/
theorem Tab.levels_children_keys {F : Lang.PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : Lang.PF.Cols false F m} {L : Levels} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hL : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    ∃ (g Fs : List Nat), g.Perm (List.range xs.length) ∧ L.nlev = Fs.length ∧
      ∀ l (hl : l < Fs.length), ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat = Fs[l] ∧
        c.toNat = (levelOf xs l).length ∧ a'.toNat = a.toNat + c.toNat ∧
        ∀ p < (levelOf xs l).length, ∀ j < (xs.getD ((levelOf xs l).getD p 0) (0, 0)).2,
          g.getD (a.toNat + p) 0 = (levelOf xs l).getD p 0 ∧
          ∃ a2 c2 a2' : USize, L.bounds (l + 1) = .ok (a2, c2, a2') ∧ a2.toNat = a'.toNat ∧
            ((raw .i64 L.T L.s)[a.toNat + p]?.getD 0).toNat + j < c2.toNat ∧
            ∃ i, (levelOf xs (l + 1))[((raw .i64 L.T L.s)[a.toNat + p]?.getD 0).toNat + j]? = some i ∧
              parentOf xs i = some ((levelOf xs l).getD p 0) ∧
              g.getD (a'.toNat + ((raw .i64 L.T L.s)[a.toNat + p]?.getD 0).toNat + j) 0 = i := by
  have hxf := levels_forest hSN hEN hxs hm63 hwf
  have hxl := levels_xs_lt hSN hEN hxs hm63 hwf hs
  obtain ⟨g, Fs, hg, hT, hlev, hmono, hnl, hfw, hFs, hcov, hrow⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs hL
  have hget : ∀ l', l' < Fs.length → (Fs ++ [xs.length]).getD (l' + 1) 0 = Fs.getD (l' + 1) xs.length := by
    intro l' h'
    by_cases h2 : l' + 1 < Fs.length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]; rfl
    · simp [List.getD_eq_getElem?_getD, show l' + 1 = Fs.length by omega]
  refine ⟨g, Fs, hg, hnl, fun l hl => ?_⟩
  obtain ⟨hB1, hB2, hB3, hB4⟩ := levels_block_children hxf hlev hmono hcov hFs hl
  obtain ⟨a, c, a', hb, ha, ha', hc⟩ := Levels.bounds_eq (Tab.levels_first hL) hT hnl hfw hmono hFs l hl
  have hF1 : a'.toNat = Fs[l] + (levelOf xs l).length := by rw [ha', hget l hl]; exact hB1
  have hc' : c.toNat = (levelOf xs l).length := by rw [hc, hget l hl, hB1]; omega
  refine ⟨a, c, a', hb, ha, hc', by omega, fun p hp j hj => ?_⟩
  rw [ha]
  have hq := hB2 p hp
  obtain ⟨i, hi, hpar⟩ := hB4 p hp j hj
  obtain ⟨-, -, -, hj1, -, hsv⟩ := hrow (Fs[l] + p) hq.1
  have e : (xs.getD (g.getD (Fs[l] + p) 0) (0, 0)).1 = l := hq.2.1
  simp only [e, Nat.add_sub_cancel_left] at hsv
  generalize hS : ((List.range p).map fun i => (xs.getD (g.getD (Fs[l] + i) 0) (0, 0)).2).sum = S0 at hsv hi
  have hSj : S0 + j < (levelOf xs (l + 1)).length := (List.getElem?_eq_some_iff.1 hi).1
  have hlen : (levelOf xs (l + 1)).length ≤ xs.length := by
    simp only [levelOf]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hsn : ((raw .i64 L.T L.s)[Fs[l] + p]?.getD 0).toNat = S0 := by
    rw [hsv]
    have : UInt64.size = 2 ^ 64 := rfl
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  rw [hsn]
  have hmem : i ∈ levelOf xs (l + 1) := List.mem_of_getElem? hi
  rw [hlev (l + 1), List.mem_map] at hmem
  obtain ⟨q', hq', hqi⟩ := hmem
  have hl1 : l + 1 < Fs.length := by
    have := hcov q' (List.mem_range.1 (List.mem_filter.1 hq').1)
    have h3 := (beq_iff_eq.1 (List.mem_filter.1 hq').2)
    omega
  obtain ⟨a2, c2, a2', hb2, ha2, ha2', hc2⟩ := Levels.bounds_eq (Tab.levels_first hL) hT hnl hfw hmono hFs (l + 1) hl1
  obtain ⟨hC1, hC2, -, -⟩ := levels_block_children hxf hlev hmono hcov hFs hl1
  have hFg : Fs.getD (l + 1) xs.length = Fs[l + 1] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1]
  have ha2' : a2.toNat = a'.toNat := by rw [ha2, hF1, ← hB1, hFg]
  have hc2' : c2.toNat = (levelOf xs (l + 1)).length := by
    rw [hc2, hget (l + 1) hl1, hC1]; omega
  refine ⟨hq.2.2, a2, c2, a2', hb2, ha2', by omega, i, hi, hpar, ?_⟩
  have := (hC2 (S0 + j) hSj).2.2
  rw [← ha2', ha2, Nat.add_assoc, this, List.getD_eq_getElem?_getD, hi]
  rfl

end Rel
