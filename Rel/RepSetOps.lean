module

public import Rel.Run.SetOps
public import Rel.RepCols

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of `Tab.union`, `Tab.inter`, `Tab.diff` and `Tab.le` (`Rel/Run/SetOps.lean`), from the five kernels' laws
and `Tab.canon`'s (`Rel/RepCanon.lean`). -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-! ## WHERE -/

/-- Among the positions `< n` where `f` holds, ascending, the one at index `#{j < i | f j}` is `i` (`f i`, `i < n`):
`range (i + 1)` is a prefix of `range n`, and its filter ends in `i`. -/
private theorem filter_range_at (f : Nat → Bool) {n i : Nat} (hi : i < n) (hf : f i) :
    ∃ h : ((List.range i).filter f).length < ((List.range n).filter f).length,
      ((List.range n).filter f)[((List.range i).filter f).length] = i := by
  have hp : ((List.range (i + 1)).filter f) <+: ((List.range n).filter f) := List.IsPrefix.filter f
    (List.prefix_iff_eq_take.2 (by rw [List.length_range, List.take_range, Nat.min_eq_left (by omega)]))
  have hl : (List.range (i + 1)).filter f = (List.range i).filter f ++ [i] := by
    rw [List.range_succ, List.filter_append]; simp [hf]
  have hlt : ((List.range i).filter f).length < ((List.range (i + 1)).filter f).length := by rw [hl]; simp
  exact ⟨Nat.lt_of_lt_of_le hlt hp.length_le, by rw [← hp.getElem hlt]; simp [hl]⟩

/-- **`whereCol m b` answers the positions of `b`'s `1` words, ascending**, `b` holding `0`/`1` words. With `C i` the
number of kept rows before row `i`: the prefix sum is `C (i + 1)` (`colPrefix_add_sum`), its fold result `C m = K`
(`kscan_last`), the destination `d = s − b` is `C i`; a kept row `i` is the last row sent to cell `C i` (every later
row's `C` is larger), so the cell holds `i`; and the kept row at index `c` of the filter is the one with `C i = c`
(`filter_range_at`). -/
theorem whereCol_spec {m K : USize} {b o : Enc} (h : whereCol m b = .ok (K, o))
    (hb : ∀ i < m.toNat, (Enc.raw .i64 m b)[i]?.getD 0 < 2) :
    (Enc.raw .i64 K o).toList.map UInt64.toNat =
      (List.range m.toNat).filter fun i => (Enc.raw .i64 m b)[i]?.getD 0 ≠ 0 := by
  unfold whereCol at h
  have hB : m.toNat < min (USize.size - 1) (2 ^ 63) := by
    refine Classical.byContradiction fun hn => ?_; simp only [hn, if_false] at h; cases h
  simp only [hB, if_true, bind, Except.bind, Functor.map, Except.map] at h
  repeat (split at h; · cases h)
  rename_i _ z hz _ sk hsk _ d hd _ e he _ o' ho'
  obtain ⟨hK, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  rw [hK] at he ho'
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hc64 : ∀ a, a < 2 ^ 63 → a.toUInt64.toNat = a := fun a ha => by simp; omega
  obtain ⟨f, hf⟩ : ∃ f : Nat → Bool, f = fun i => decide ((Enc.raw .i64 m b)[i]?.getD 0 ≠ 0) := ⟨_, rfl⟩
  suffices hs : (Enc.raw .i64 K o').toList.map UInt64.toNat = (List.range m.toNat).filter f by rw [hf] at hs; exact hs
  obtain ⟨C, hC⟩ : ∃ C : Nat → Nat, C = fun a => ((List.range a).filter f).length := ⟨_, rfl⟩
  -- `b[i]` is `f i` as a word
  have hbit : ∀ i < m.toNat, (Enc.raw .i64 m b)[i]?.getD 0 = if f i then 1 else 0 := by
    intro i hi
    have h2 := UInt64.lt_iff_toNat_lt.1 (hb i hi)
    rw [hf]
    by_cases h0 : (Enc.raw .i64 m b)[i]?.getD 0 = 0
    · simp [h0]
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, if_true]
      have : ((Enc.raw .i64 m b)[i]?.getD 0).toNat ≠ 0 := fun e0 => h0 (UInt64.toNat_inj.1 (by simpa using e0))
      apply UInt64.toNat_inj.1; simp at h2 ⊢; omega
  have hstep : ∀ a, C (a + 1) = C a + if f a then 1 else 0 := fun a => by
    rw [hC]; dsimp only; rw [List.range_succ, List.filter_append, List.length_append]; by_cases hfa : f a <;> simp [hfa]
  have hCle : ∀ a, C a ≤ a := fun a => by
    rw [hC]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hmono : ∀ a a', a ≤ a' → C a ≤ C a' := fun a a' h => by
    rw [hC]; exact (List.IsPrefix.filter f (List.prefix_iff_eq_take.2
      (by rw [List.length_range, List.take_range, Nat.min_eq_left h]))).length_le
  -- the prefix sum: `s[i] = C (i + 1)`
  have hP : colPrefix .add m b = .ok sk.1 := by
    unfold colPrefix; simp only [hz, hsk, bind, Except.bind, pure, Except.pure]
  have hsum : ∀ a, ((List.range a).map fun G => if f G then 1 else 0).sum = C a := by
    intro a; induction a with
    | zero => rw [hC]; rfl
    | succ a ih => rw [hstep, ← ih, List.range_succ, List.map_append, List.sum_append_nat]; simp
  have hs : ∀ i < m.toNat, (Enc.raw .i64 m sk.1)[i]?.getD 0 = (C (i + 1)).toUInt64 := fun i hi => by
    rw [colPrefix_add_sum hP (fun G => if f G then 1 else 0) (fun G hG => by rw [hbit G hG]; by_cases hfg : f G <;> simp [hfg]) i hi,
      hsum]
  -- the count: the fold result is `C m`, `0` with no rows
  have hk : sk.2.getD 0 = (C m.toNat).toUInt64 := by
    rw [kscan_last (w := 8) rfl (by lockstep) (Or.inl rfl) hsk]
    simp only [Bool.false_eq_true, if_false]
    rcases Nat.eq_zero_or_pos m.toNat with h0 | h0
    · rw [h0, hC]; simp [(colPrefix_raw hP).2.1, h0]
    · have := hs (m.toNat - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      rw [← this, Array.getElem?_eq_getElem (by rw [(colPrefix_raw hP).2.1]; omega)]
  have hKn : K.toNat = C m.toNat := by
    rw [← hK, hk, hc64 _ (by have := hCle m.toNat; omega)]
    exact USize.toNat_ofNat_of_lt' (by have := hCle m.toNat; omega)
  -- the destination: `d[i] = s[i] − b[i] = C i`
  have hdv : ∀ i < m.toNat, (Enc.raw .i64 m d)[i]?.getD 0 = (C i).toUInt64 := by
    intro i hi
    have := (colMap_raw hd).2.2.2 i hi
    rw [hs i hi, hbit i hi, hstep] at this
    simp only [Op.eval, Except.ok.injEq] at this
    rw [← this]
    cases f i
    · simp
    · show UInt64.ofNat (C i + 1) - 1 = UInt64.ofNat (C i); rw [UInt64.ofNat_add]; simp
  -- a kept row `i` is the last row sent to cell `C i`
  obtain ⟨-, -, -, hws, -, -, hlast⟩ := raw_scatter m d .pos _ 0 e rfl he
  have hpos : ∀ n : USize, ∀ k < n.toNat, (Enc.raw .i64 n (.pos : Enc))[k]?.getD 0 = k.toUInt64 := fun n k hk => by
    simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, hk, if_true, Option.map_some, Option.getD_some]
  have hcell : ∀ i < m.toNat, f i → (Enc.raw .i64 (K.toNat + 1).toUSize e)[C i]? = some i.toUInt64 := by
    intro i hi hfi
    have := hlast i hi fun k' h1 h2 e' => by
      rw [hdv k' h2, hdv i hi] at e'
      have := congrArg UInt64.toNat e'
      rw [hc64 _ (by have := hCle k'; omega), hc64 _ (by have := hCle i; omega)] at this
      have := hmono (i + 1) k' h1; rw [hstep, if_pos hfi] at this; omega
    rwa [hdv i hi, hc64 _ (by have := hCle i; omega), hpos m i hi] at this
  -- the answer: cell `c` of `e` at each `c < K`
  obtain ⟨his, -, -, -⟩ := raw_kgather _ _ _ _ _ ho'
  have hro : Enc.raw .i64 K o' = (Enc.raw .i64 K (.pos : Enc)).map fun c =>
      (Enc.raw .i64 (K.toNat + 1).toUSize e)[c.toNat]?.getD 0 := by
    rw [kgather_plain ho' (kscatter_plain he rfl), (wordsFoR_closed _ (by rw [Array.size_map, his])).2.1]
  -- the filter ascends strictly, so a position names one index
  have hpw := List.pairwise_iff_getElem.1 ((List.pairwise_lt_range (n := m.toNat)).filter f)
  apply List.ext_getElem
  · rw [List.length_map, Array.length_toList, hro, Array.size_map, his, hKn, hC]
  · intro c h1 h2
    have hj := List.getElem_mem h2
    rw [List.mem_filter, List.mem_range] at hj
    obtain ⟨hlt, hat⟩ := filter_range_at f hj.1 hj.2
    have hcj : C ((List.range m.toNat).filter f)[c] = c := by
      rw [hC]; dsimp only
      rcases Nat.lt_trichotomy ((List.range ((List.range m.toNat).filter f)[c]).filter f).length c with h | h | h
      · have := hpw _ _ hlt h2 h; rw [hat] at this; omega
      · exact h
      · have := hpw _ _ h2 hlt h; rw [hat] at this; omega
    have hcK : c < K.toNat := by rw [hKn, hC]; exact h2
    have hcm : c < 2 ^ 63 := by have := hCle m.toNat; omega
    have hpc : ∀ hc, (Enc.raw .i64 K (.pos : Enc))[c]'hc = c.toUInt64 := fun hc => by
      have := hpos K c hcK; rwa [Array.getElem?_eq_getElem hc, Option.getD_some] at this
    have hec : (Enc.raw .i64 (K.toNat + 1).toUSize e)[c]? = some (((List.range m.toNat).filter f)[c]).toUInt64 := by
      have := hcell _ hj.1 hj.2; rwa [hcj] at this
    simp only [List.getElem_map, Array.getElem_toList, hro, Array.getElem_map, hpc, hc64 _ hcm, hec, Option.getD_some]
    exact hc64 _ (by omega)

/-- **`whereCol` answers `K` words**: its last step is a `kgather` of `K` rows. -/
theorem whereCol_size {m K : USize} {b o : Enc} (h : whereCol m b = .ok (K, o)) : (Enc.raw .i64 K o).size = K.toNat := by
  unfold whereCol at h
  have hB : m.toNat < min (USize.size - 1) (2 ^ 63) := by
    refine Classical.byContradiction fun hn => ?_; simp only [hn, if_false] at h; cases h
  simp only [hB, if_true, bind, Except.bind, Functor.map, Except.map] at h
  repeat (split at h; · cases h)
  rename_i o' ho'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h).symm
  obtain ⟨his, -, -, hoe⟩ := raw_kgather _ _ _ _ _ ho'
  rw [hoe, (wordsFoR_nul _ _ (by rw [Array.size_map, his])).2.1]

/-- **`whereCol` lists the positions of the `1` words**: some answer row holds `i` exactly when `b[i]` is set. -/
theorem whereCol_mem {m K : USize} {b o : Enc} (h : whereCol m b = .ok (K, o))
    (hb : ∀ i < m.toNat, (Enc.raw .i64 m b)[i]?.getD 0 < 2) (i : Nat) :
    (∃ k < K.toNat, ((Enc.raw .i64 K o)[k]?.getD 0).toNat = i) ↔ i < m.toNat ∧ (Enc.raw .i64 m b)[i]?.getD 0 ≠ 0 := by
  have hsz := whereCol_size h
  have hmem : i ∈ (Enc.raw .i64 K o).toList.map UInt64.toNat ↔ i < m.toNat ∧ (Enc.raw .i64 m b)[i]?.getD 0 ≠ 0 := by
    rw [whereCol_spec h hb, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [← hmem, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_, Array.getElem_mem_toList (by rw [hsz]; exact hk : k < (Enc.raw .i64 K o).size), ?_⟩
    rw [getElem?_pos (Enc.raw .i64 K o) k (by omega), Option.getD_some]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    rw [Array.length_toList] at hk
    refine ⟨k, hsz ▸ hk, ?_⟩
    rw [Array.getElem_toList, getElem?_pos (Enc.raw .i64 K o) k hk, Option.getD_some]

/-- **The rows of one `kseen` key are one run** where `kseen` answers: its rows are in `kasc` order (`kseen_sorted`),
so a row between two rows of one key is `lexLe` both ways with them (`lexLe_trans`). -/
theorem kseen_runs {n : USize} {es : List (AscKey × Enc)} {r : Nat × Enc × Enc} (h : kseen n es = .ok r) :
    ∀ a b c, a ≤ b → b ≤ c → c < n.toNat → seenKey n es a = seenKey n es c → seenKey n es b = seenKey n es a := by
  exact lexLe_runs _ (kseen_sorted h)

/-! ## CONCAT and `∪` -/
namespace Tab
variable {k v : Obj}

/-- **`keep T b` holds the rows of `T` whose word of `b` is `1`**, `b` holding `0`/`1` words: answer row `j` is input
row `sel[j]`, and `sel` lists every position of a `1` (`whereCol_spec`, `whereCol_size`). -/
theorem keep_holds {A B : Obj} {T U : Tab A B} {b : Enc} (h : T.keep b = .ok U)
    (hb : ∀ i < T.n.toNat, (Enc.raw .i64 T.n b)[i]?.getD 0 < 2) (a : A.El) (c : B.El) :
    U.Holds a c ↔ ∃ i : Fin T.n.toNat, (Enc.raw .i64 T.n b)[i.1]?.getD 0 ≠ 0 ∧ T.key.row i = a ∧ T.val.row i = c := by
  unfold keep at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i Ms hMs; obtain ⟨M, sel⟩ := Ms
  split at h; · cases h
  rename_i x hx
  split at h; · cases h
  rename_i y hy
  cases h
  have hsel := whereCol_spec hMs hb
  have hsz := whereCol_size hMs
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    obtain ⟨i, hi, hxi⟩ := ValsB.gather_row _ hx j
    obtain ⟨i', hi', hyi⟩ := ValsB.gather_row _ hy j
    have e : i' = i := Fin.ext (by rw [← hi', hi])
    subst e
    have hj : j.1 < (Enc.raw .i64 M sel).size := by rw [hsz]; exact j.2
    have hGm := List.mem_map_of_mem (f := UInt64.toNat) (Array.getElem_mem_toList hj)
    rw [hsel, List.mem_filter, decide_eq_true_eq] at hGm
    rw [Array.getElem?_eq_getElem hj, Option.getD_some] at hi
    rw [hi] at hGm
    exact ⟨i', hGm.2, hxi.symm, hyi.symm⟩
  · rintro ⟨i, hbi, rfl, rfl⟩
    have hm : i.1 ∈ (Enc.raw .i64 M sel).toList.map UInt64.toNat := by
      rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨i.2, hbi⟩
    obtain ⟨w, hw, hwi⟩ := List.mem_map.1 hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hj' : j < (Enc.raw .i64 M sel).size := by simpa using hj
    have hjM : j < M.toNat := by rw [← hsz]; exact hj'
    simp only [Array.getElem_toList] at hwi
    have hsj : ((Enc.raw .i64 M sel)[j]?.getD 0).toNat = i.1 := by
      rw [Array.getElem?_eq_getElem hj', Option.getD_some, hwi]
    obtain ⟨i1, hi1, hx1⟩ := ValsB.gather_row _ hx ⟨j, hjM⟩
    obtain ⟨i2, hi2, hy2⟩ := ValsB.gather_row _ hy ⟨j, hjM⟩
    have e1 : i1 = i := Fin.ext (by rw [← hi1, hsj])
    have e2 : i2 = i := Fin.ext (by rw [← hi2, hsj])
    subst e1 e2
    exact ⟨⟨j, hjM⟩, hx1, hy2⟩

/-- **`R.concat S` denotes `R ∪ S`**, rows counted with repeats. -/
theorem concat_holds {R S C : Tab k v} (h : R.concat S = .ok C) (hR : R.WF) (hS : S.WF) (a : k.El) (b : v.El) :
    C.Holds a b ↔ R.Holds a b ∨ S.Holds a b := by
  unfold Tab.concat at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i n hp
  split at h; · cases h
  rename_i K hK
  split at h; · cases h
  rename_i V hV
  cases h
  have hn := catRows_ok hp
  have rk := fun c => ValsB.concat_row hn R.key S.key hK hR.1 hS.1 c (by split <;> trivial)
  have rv := fun c => ValsB.concat_row hn R.val S.val hV hR.2 hS.2 c (by split <;> trivial)
  simp only [Tab.Holds]
  constructor
  · rintro ⟨c, ha, hb⟩
    rw [rk] at ha; rw [rv] at hb
    split at ha
    · rename_i hl; rw [dif_pos hl] at hb; exact .inl ⟨_, ha, hb⟩
    · rename_i hl; rw [dif_neg hl] at hb; exact .inr ⟨_, ha, hb⟩
  · rintro (⟨i, ha, hb⟩ | ⟨j, ha, hb⟩)
    · refine ⟨⟨i.1, by omega⟩, ?_, ?_⟩
      · rw [rk, dif_pos i.2]; exact ha
      · rw [rv, dif_pos i.2]; exact hb
    · refine ⟨⟨R.n.toNat + j.1, by omega⟩, ?_, ?_⟩
      · rw [rk, dif_neg (by simp)]; simpa using ha
      · rw [rv, dif_neg (by simp)]; simpa using hb

end Tab

/-- An `or` fold of `0`/`1` words from a `0`/`1` word is `0`/`1`, and `0` exactly when every word is. -/
theorem foldl_or01 : ∀ (l : List UInt64) (a : UInt64), (a = 0 ∨ a = 1) → (∀ y ∈ l, y = 0 ∨ y = 1) →
    (l.foldl (· ||| ·) a = 0 ∨ l.foldl (· ||| ·) a = 1) ∧ (l.foldl (· ||| ·) a = 0 ↔ a = 0 ∧ ∀ y ∈ l, y = 0)
  | [], a, ha, _ => by simpa using ha
  | y :: l, a, ha, hl => by
    have hy := hl y List.mem_cons_self
    have hay : (a ||| y = 0 ∨ a ||| y = 1) ∧ (a ||| y = 0 ↔ a = 0 ∧ y = 0) := by
      rcases ha with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    obtain ⟨h1, h2⟩ := foldl_or01 l (a ||| y) hay.1 fun z hz => hl z (List.mem_cons_of_mem _ hz)
    simp only [List.foldl_cons, List.forall_mem_cons]
    exact ⟨h1, h2.trans (by rw [hay.2, and_assoc])⟩

/-- An `or` fold of `0`/`1` words from `0` is `1` exactly when a word is `1`. -/
theorem foldl_or01_one (l : List UInt64) (hl : ∀ y ∈ l, y = 0 ∨ y = 1) : l.foldl (· ||| ·) 0 = 1 ↔ 1 ∈ l := by
  obtain ⟨h1, h2⟩ := foldl_or01 l 0 (.inl rfl) hl
  refine ⟨fun h => ?_, fun hm => ?_⟩
  · refine Classical.byContradiction fun hn => ?_
    rw [h2.2 ⟨rfl, fun y hy => (hl y hy).resolve_right fun e => hn (e ▸ hy)⟩] at h; exact absurd h (by decide)
  · rcases h1 with h | h
    · exact absurd ((h2.1 h).2 1 hm) (by decide)
    · exact h

/-- An `and` fold of `0`/`1` words from a `0`/`1` word is `0`/`1`, and `0` exactly when the seed or a word is. -/
theorem foldl_and01 : ∀ (l : List UInt64) (a : UInt64), (a = 0 ∨ a = 1) → (∀ y ∈ l, y = 0 ∨ y = 1) →
    (l.foldl (· &&& ·) a = 0 ∨ l.foldl (· &&& ·) a = 1) ∧ (l.foldl (· &&& ·) a = 0 ↔ a = 0 ∨ 0 ∈ l)
  | [], a, ha, _ => by simpa using ha
  | y :: l, a, ha, hl => by
    have hy := hl y List.mem_cons_self
    have hay : (a &&& y = 0 ∨ a &&& y = 1) ∧ (a &&& y = 0 ↔ a = 0 ∨ y = 0) := by
      rcases ha with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    obtain ⟨h1, h2⟩ := foldl_and01 l (a &&& y) hay.1 fun z hz => hl z (List.mem_cons_of_mem _ hz)
    simp only [List.foldl_cons]
    refine ⟨h1, h2.trans ?_⟩
    rw [hay.2, List.mem_cons]
    exact ⟨fun h => h.elim (·.elim .inl fun e => .inr (.inl e.symm)) fun m => .inr (.inr m), fun h => h.elim (fun e => .inl (.inl e)) (·.elim (fun e => .inl (.inr e.symm)) .inr)⟩

set_option hygiene false in
/-- `h : x = .ok t` split through its binds and matches: each error branch closed, each other one kept. -/
macro "okSplit" : tactic => `(tactic| repeat' (split at h <;> try (cases h; done)))

namespace Tab

/-- **`keep` keeps `Tab.WF`**: both sides gathered. -/
theorem keep_wf {T t : Tab k v} {b : Enc} (h : T.keep b = .ok t) (hT : T.WF) : t.WF := by
  simp only [Tab.keep, bind, Except.bind, pure, Except.pure] at h
  okSplit
  cases h; exact ⟨Vals.gather_wf ‹_› hT.1, Vals.gather_wf ‹_› hT.2⟩

/-- **`concat` keeps `Tab.WF`** (`Vals.concat_wf` on `catRows`' count). -/
theorem concat_wf {R S t : Tab k v} (h : R.concat S = .ok t) (hR : R.WF) (hS : S.WF) : t.WF := by
  simp only [Tab.concat, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p hp
  have hn := catRows_ok hp
  split at h; · cases h
  rename_i x hx; split at h; · cases h
  rename_i y hy; cases h
  exact ⟨Vals.concat_wf hn hx hR.1 hS.1, Vals.concat_wf hn hy hR.2 hS.2⟩

/-- **`R.union S` denotes `R ∪ S`** (`Rep.rep_unionC`'s statement, pointwise). -/
theorem union_holds {R S U : Tab k v} (h : R.union S = .ok U) (hR : R.WF) (hS : S.WF) (a : k.El) (b : v.El) :
    U.Holds a b ↔ R.Holds a b ∨ S.Holds a b := by
  unfold Tab.union at h
  cases hc : R.concat S with
  | error s => simp [hc, bind, Except.bind] at h
  | ok C =>
    simp only [hc, bind, Except.bind] at h
    rw [canon_holds h (concat_wf hc hR hS), concat_holds hc hR hS]

/-- **`∪` keeps `Tab.WF`**: `canon` of the concatenation. -/
theorem union_wf {R S t : Tab k v} (h : R.union S = .ok t) (hR : R.WF) (hS : S.WF) : t.WF := by
  simp only [Tab.union, bind, Except.bind] at h
  split at h; · cases h
  exact canon_wf h (concat_wf ‹_› hR hS)

/-- **`R.canon` is sorted and duplicate-free**: `Vals.nub_sorted` of its pair side, the rows of `U` being rows `sel j`
of `R`, ascending in `kasc`'s order of their codes, no two with equal codes. -/
theorem canon_sorted {R U : Tab k v} (h : R.canon = .ok U) {es : List (AscKey × Enc)}
    (hes : ValsB.cols (A := .prod k v) (R.key, R.val) = .ok es) :
    ∃ sel : Fin U.n.toNat → Fin R.n.toNat,
      (∀ j, (U.key.row j, U.val.row j) = (R.key.row (sel j), R.val.row (sel j))) ∧
      ∀ j j' : Fin U.n.toNat, j.1 < j'.1 → lexLe (ascKeys R.n es) (sel j) (sel j') = true ∧
        seenKey R.n es (sel j) ≠ seenKey R.n es (sel j') := by
  unfold Tab.canon at h
  cases hn : Vals.nub (A := .prod k v) (R.key, R.val) with
  | error s => simp [hn, Functor.map, Except.map] at h
  | ok r =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact Vals.nub_sorted hn hes

/-- **`R.canon`'s rows are distinct** (`Vals.nub_distinct` of its pair side). -/
theorem canon_distinct {k v : Obj} {R U : Tab k v} (h : R.canon = .ok U) (hR : R.WF)
    {j j' : Fin U.n.toNat} (hjj : j ≠ j') :
    (U.key.row j, U.val.row j) ≠ (U.key.row j', U.val.row j') := by
  unfold Tab.canon at h
  cases hn : Vals.nub (A := .prod k v) (R.key, R.val) with
  | error s => simp [hn, Functor.map, Except.map] at h
  | ok r =>
    simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact Vals.nub_distinct hn hR hjj

/-- **A canonical table's columns have codes**: `canon`
ran `ValsB.cols` and `kasc` on `(R.key, R.val)`. -/
theorem canon_codes {k v : Obj} {R r : Tab k v} (h : R.canon = .ok r) :
    ∃ es cs, ValsB.cols (A := .prod k v) (R.key, R.val) = .ok es ∧ es.mapM (ascCol R.n) = .ok cs := by
  simp only [Tab.canon, Functor.map, Except.map] at h
  split at h; · cases h
  rename_i y hy
  obtain ⟨es, cs, -, -, -, hes, hcs, -⟩ := Vals.nub_ok hy
  exact ⟨es, cs, hes, hcs⟩


/-- **`R.union S` is sorted and duplicate-free**: `canon_sorted` of the concatenation. -/
theorem union_sorted {R S U : Tab k v} (h : R.union S = .ok U) :
    ∃ C, R.concat S = .ok C ∧ C.canon = .ok U := by
  unfold Tab.union at h
  cases hc : R.concat S with
  | error s => simp [hc, bind, Except.bind] at h
  | ok C => simp only [hc, bind, Except.bind] at h; exact ⟨C, rfl, h⟩

/-- **The source tag of `R.tagged S`**: its table is `R.concat S`, and row `c`'s tag is `1` iff `c ≥ R.n` (a row of
`S`), `0` below (a row of `R`). -/
theorem tagged_ok {R S C : Tab k v} {tag : Enc} (h : R.tagged S = .ok (C, tag)) :
    R.concat S = .ok C ∧ C.n.toNat = R.n.toNat + S.n.toNat ∧ (Enc.raw .i64 C.n tag).size = C.n.toNat ∧
      (∀ c < C.n.toNat, (Enc.raw .i64 C.n tag)[c]?.getD 0 = if R.n.toNat ≤ c then 1 else 0) ∧ hasNul tag = false := by
  unfold Tab.tagged at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i n hp
  split at h; · cases h
  rename_i K hK
  split at h; · cases h
  rename_i V hV
  split at h; · cases h
  rename_i off ho
  split at h; · cases h
  rename_i one h1
  split at h; · cases h
  rename_i t ht
  cases h
  have hn := catRows_ok hp
  -- `shiftCol` puts word `k` of `S` at `R.n + k`, a count below `n < USize.size ≤ 2^64`
  have hoff : ∀ k < S.n.toNat, ((Enc.raw .i64 S.n off)[k]?.getD 0).toNat = R.n.toNat + k := fun k hk => by
    have := n.toNat_lt_size; have := USize.size_le
    rw [shiftCol_raw ho k hk]
    simp [UInt64.toNat_add]
    omega
  refine ⟨by unfold Tab.concat; simp only [hp, hK, hV, bind, Except.bind, pure, Except.pure], hn, ?_⟩
  obtain ⟨-, -, -, hws, -, hfix, hlast⟩ := raw_scatter S.n off one n 0 _ (kscatter_plain h1 rfl) ht
  refine ⟨hws, fun c hc => ?_, kscatter_plain ht (kscatter_plain h1 rfl)⟩
  have hc' : c < n.toNat := hc
  split
  · rename_i hl
    have e := hlast (c - R.n.toNat) (by omega) fun k' h1 h2 e => by
      have := congrArg UInt64.toNat e; rw [hoff k' h2, hoff _ (by omega)] at this; omega
    rw [hoff _ (by omega), show R.n.toNat + (c - R.n.toNat) = c by omega] at e
    rw [e, colConst_raw h1]
    simp [show c - R.n.toNat < S.n.toNat by omega]
  · rename_i hl
    have e := hfix c hc' fun k hk e => by rw [hoff k hk] at e; omega
    simp [e]

/-- **`R.concat S` row by row**: its rows below `R.n` are `R`'s, from there `S`'s. -/
theorem concat_split {R S C : Tab k v} (h : R.concat S = .ok C) (hR : R.WF) (hS : S.WF) {a : k.El} {b : v.El} :
    ((∃ c : Fin C.n.toNat, c.1 < R.n.toNat ∧ C.key.row c = a ∧ C.val.row c = b) ↔ R.Holds a b) ∧
      ((∃ c : Fin C.n.toNat, R.n.toNat ≤ c.1 ∧ C.key.row c = a ∧ C.val.row c = b) ↔ S.Holds a b) := by
  unfold Tab.concat at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i n hp
  split at h; · cases h
  rename_i K hK
  split at h; · cases h
  rename_i V hV
  cases h
  have hn := catRows_ok hp
  have rk := fun c => ValsB.concat_row hn R.key S.key hK hR.1 hS.1 c (by split <;> trivial)
  have rv := fun c => ValsB.concat_row hn R.val S.val hV hR.2 hS.2 c (by split <;> trivial)
  simp only [Tab.Holds]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨c, hl, ha, hb⟩
    rw [rk, dif_pos hl] at ha; rw [rv, dif_pos hl] at hb; exact ⟨_, ha, hb⟩
  · rintro ⟨i, ha, hb⟩
    exact ⟨⟨i.1, by omega⟩, i.2, by rw [rk, dif_pos i.2]; exact ha, by rw [rv, dif_pos i.2]; exact hb⟩
  · rintro ⟨c, hl, ha, hb⟩
    rw [rk, dif_neg (by omega)] at ha; rw [rv, dif_neg (by omega)] at hb; exact ⟨_, ha, hb⟩
  · rintro ⟨j, ha, hb⟩
    refine ⟨⟨R.n.toNat + j.1, by omega⟩, by simp, ?_, ?_⟩
    · rw [rk, dif_neg (by simp)]; simpa using ha
    · rw [rv, dif_neg (by simp)]; simpa using hb

/-- **A `foR` column read at `t` is its `i64` words cut to `t`'s width** (`raw_foR`). -/
theorem _root_.Rel.raw_foR_cut {t : QAtomicType} {w : Nat} (ht : t.width = some w) (hb : t ≠ .u1) (n : USize) {e : Enc}
    {M P : ByteArray} (he : e = .foR M P) : Enc.raw t n e =
      (Enc.raw .i64 n e).map fun x => UInt64.ofNat (x.toNat % 2 ^ (8 * w)) := by
  have hw : w ≤ 8 := by cases t <;> simp [QAtomicType.width] at ht hb ⊢ <;> omega
  subst he; rw [raw_foR t w ht hb, raw_foR .i64 8 rfl (by decide), Array.map_map]
  refine Array.ext (by simp) fun i _ _ => ?_
  simp only [Array.getElem_map, Function.comp_apply, UInt64.toNat_ofNat']
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 8 * w ≤ 64)), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 8 * w ≤ 8 * 8))]

/-- With the same encoding order as `i64` and no boolean cut, the scan writes the same
column at either type. Reading it at `i64` keeps every word whole. -/
theorem _root_.Rel.kscan_i64 {op : Op} {rev : Bool} {s t : QAtomicType} {w : Nat} (ht : t.width = some w) (hb : t ≠ .u1)
    {n : USize} {seg : Option Enc} {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (hu : t.unsigned = QAtomicType.i64.unsigned)
    (h : kscan op rev s t n seg es pre post = .ok r) : ∃ v, kscan op rev s .i64 n seg es pre post = .ok (r.1, v) := by
  unfold kscan at h ⊢
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h ⊢
  split at h; · cases h
  rename_i g hg
  split at h; · cases h
  rename_i cs hc
  split at h; · cases h
  rename_i c cs'
  split at h; · cases h
  rename_i out₀ hf
  split at h; · cases h
  rename_i out hp
  rw [ht] at h
  dsimp only at h
  split at h; · cases h
  rename_i nl hnl
  simp only [hb, ↓reduceIte, Except.ok.injEq] at h
  subst h
  have hz : t.forbidden = QAtomicType.i64.forbidden := congrArg (fun u => if u then (-1 : Int64) else Int64.minValue) hu
  have hk : ∀ cs ws, kscanStep op .i64 seg es pre post cs ws = kscanStep op t seg es pre post cs ws := fun _ _ => by
    unfold kscanStep; simp [hb, hu]
  have hf : (false || QAtomicType.i64 == .u1) = (false || t == .u1) := by simp [hb]
  exact ⟨_, by simp only [hnl, QAtomicType.width, show QAtomicType.i64 ≠ .u1 by decide, ↓reduceIte, hk, hf, hu, hz]; rfl⟩

/-- **A segmented `kscan` over runs is a prefix fold per run, at any read type and chains**: `Kk` names each row's run
(`hruns`) and the segment marks after row `0` (which always starts one) are `0` exactly off the runs' first rows; every word read at `s` goes through
`chain pre` (`pw`), the seed column's to `z`, and every answer through `chain post` (`pf`). So row `i` of the scan read
at `t` is `pf` of `fn` (the total `op`) folded from `z` over the `pw` words of `x` at the rows `≤ i` of `i`'s run, in
row order, cut to `t`'s width (`raw_kscanChain`). -/
theorem runScanChain_ok {op : Op} {fn : UInt64 → UInt64 → UInt64} (hop : ∀ a x, op.eval a x = .ok (fn a x))
    (hnl : op ≠ .null)
    {α : Type} [DecidableEq α] {s t : QAtomicType} {w : Nat} (ht : t.width = some w) {n : USize} {Kk : Nat → α}
    (hruns : ∀ a b c, a ≤ b → b ≤ c → c < n.toNat → Kk a = Kk c → Kk b = Kk a)
    {pre post : List (Op × UInt64)} {pw pf : UInt64 → UInt64} (hpre : ∀ a, chain pre a = .ok (pw a))
    (hpost : ∀ a, chain post a = .ok (pf a)) {z : UInt64} {seg zc x sc : Enc} {v : Option UInt64}
    (hsu : ∀ i, 0 < i → i < n.toNat → ((Enc.raw .u1 n seg)[i]?.getD 0 = 0 ↔ i ∉ firstsOf Kk n.toNat))
    (hz : ∀ i < n.toNat, pw ((Enc.raw s n zc)[i]?.getD 0) = z)
    (hs : kscanStream op [(n, zc), (n, x)] pre post = false)
    (h4 : kscan op false s t n seg [(n, zc), (n, x)] pre post = .ok (sc, v)) (hF : op.nulFold = none := by rfl) :
    (Enc.raw t n sc).size = n.toNat ∧ ∀ i < n.toNat, (Enc.raw t n sc)[i]?.getD 0 = UInt64.ofNat ((pf
      ((((List.range (i + 1)).filter fun q => Verify.groupOf Kk n.toNat q = Verify.groupOf Kk n.toNat i).map
        fun q => pw ((Enc.raw s n x)[q]?.getD 0)).foldl fn z)).toNat % 2 ^ (if t = .u1 then 1 else 8 * w)) := by
  have fs := firsts_spec Kk n.toNat
  -- the scan: each row folds its own word into the previous row's, or into `z` on a first row
  obtain ⟨g, hg, -, c, cs, hc, out₀, out, hos, hp, he, -, hrow⟩ :=
    raw_kscanChain op false s t w ht n seg [(n, zc), (n, x)] pre post _ hs (Or.inl hF) h4
  obtain ⟨rfl, -⟩ := rawAll_ok (show rawAll .u1 n seg = .ok g from hg)
  obtain ⟨e₀, es₀, ws', -, hm, hcs⟩ := hc
  rw [if_neg hnl] at hcs; cases hcs
  obtain ⟨hl, hP⟩ := mapM_chain (es := [zc, x]) hm
  obtain ⟨c1, rfl⟩ : ∃ c1, cs = [c1] := by
    match cs, hl with
    | [c1], _ => exact ⟨c1, rfl⟩
  have hw : ∀ e a, (e, a) ∈ [zc, x].zip [c, c1] → ∀ i < n.toNat, a[i]?.getD 0 = pw ((Enc.raw s n e)[i]?.getD 0) :=
    fun e a hm i hi => by
      have := (hP _ hm).2.2 i hi; rw [hpre] at this; exact (Except.ok.inj this).symm
  have hc0 := hw zc c (by simp); have hc1 := hw x c1 (by simp)
  have hstep : ∀ i < n.toNat, out₀[i]?.getD 0 = fn (if 0 < i ∧ (Enc.raw .u1 n seg)[i]?.getD 0 = 0
      then out₀[i - 1]?.getD 0 else z) (pw ((Enc.raw s n x)[i]?.getD 0)) := by
    intro i hi
    have e := hrow i (by omega)
    simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons, List.foldlM_nil,
      hop, hc0 i hi, hz i hi, hc1 i hi, bind_pure, Except.ok.injEq] at e
    rw [Array.getElem?_eq_getElem (by omega), Option.getD_some]; exact e.symm
  have claim : ∀ i < n.toNat, out₀[i]?.getD 0 = (((List.range (i + 1)).filter fun q =>
      Verify.groupOf Kk n.toNat q = Verify.groupOf Kk n.toNat i).map
        fun q => pw ((Enc.raw s n x)[q]?.getD 0)).foldl fn z := by
    intro i
    induction i with
    | zero => intro hi; rw [hstep 0 hi]; simp
    | succ i ih =>
      intro hi
      have hsing : ([i + 1].filter fun q => decide (Verify.groupOf Kk n.toNat q = Verify.groupOf Kk n.toNat (i + 1))) =
          [i + 1] := by simp
      rw [hstep (i + 1) hi, List.range_succ, List.filter_append, hsing, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      congr 1
      by_cases hs : (Enc.raw .u1 n seg)[i + 1]?.getD 0 = 0
      · -- not a first row: the row before holds its key (`firsts_runs`), so its group
        have hni := (hsu (i + 1) (by omega) hi).1 hs
        rw [firsts_runs hruns] at hni
        have hK' : Kk i = Kk (i + 1) := Classical.byContradiction fun ne =>
          hni ⟨hi, fun q e => by rw [show q = i by omega]; exact ne⟩
        have hgi := (fs.2.2.1 i (by omega) (i + 1) hi).2 hK'
        rw [if_pos ⟨by omega, hs⟩, Nat.add_sub_cancel, ih (by omega), hgi]
      · -- a first row: no earlier row holds its key
        have hm : i + 1 ∈ firstsOf Kk n.toNat := Classical.byContradiction fun hm => hs ((hsu (i + 1) (by omega) hi).2 hm)
        have hnil : ((List.range (i + 1)).filter fun q => Verify.groupOf Kk n.toNat q = Verify.groupOf Kk n.toNat (i + 1)) = [] :=
          List.filter_eq_nil_iff.2 fun q hq e => by
            rw [decide_eq_true_eq] at e
            have hq := List.mem_range.1 hq
            exact ((fs.2.1 _).1 hm).2 q hq ((fs.2.2.1 q (by omega) (i + 1) hi).1 e)
        rw [if_neg fun h => hs h.2, hnil]; rfl
  obtain ⟨hps, hpw⟩ := chainAll_ok hp
  simp only [Bool.false_eq_true, ↓reduceIte] at he
  refine ⟨by rw [he]; simp [hps, hos], fun i hi => ?_⟩
  have e := hpw i (by omega)
  rw [hpost, claim i hi] at e
  rw [he, Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
    ← Option.getD_some (a := out[i]) (b := 0), ← Array.getElem?_eq_getElem (by omega), ← Except.ok.inj e]

/-- **A segmented `kscan` over runs is a prefix fold per run** (`runScanChain_ok` at `i64`, no chains, the seed
`colConst n z`): row `i` of the scan holds `fn` folded from `z` over `x` at the rows `≤ i` of `i`'s run. -/
theorem runScan_ok {op : Op} {fn : UInt64 → UInt64 → UInt64} (hop : ∀ a x, op.eval a x = .ok (fn a x))
    (hnl : op ≠ .null)
    {α : Type} [DecidableEq α] {n : USize} {Kk : Nat → α}
    (hruns : ∀ a b c, a ≤ b → b ≤ c → c < n.toNat → Kk a = Kk c → Kk b = Kk a)
    {z : UInt64} {seg zc x sc : Enc} {v : Option UInt64}
    (hsu : ∀ i < n.toNat, ((Enc.raw .u1 n seg)[i]?.getD 0 = 0 ↔ i ∉ firstsOf Kk n.toNat))
    (h3 : colConst n z = .ok zc) (hs : kscanStream op [(n, zc), (n, x)] [] [] = false)
    (h4 : kscan op false .i64 .i64 n seg [(n, zc), (n, x)] = .ok (sc, v)) (hF : op.nulFold = none := by rfl) :
    (Enc.raw .i64 n sc).size = n.toNat ∧ ∀ i < n.toNat, (Enc.raw .i64 n sc)[i]?.getD 0 =
      (((List.range (i + 1)).filter fun q => Verify.groupOf Kk n.toNat q =
        Verify.groupOf Kk n.toNat i).map ((Enc.raw .i64 n x)[·]?.getD 0)).foldl fn z := by
  obtain ⟨hs, hr⟩ := runScanChain_ok (w := 8) hop hnl rfl hruns (pw := id) (pf := id) (fun _ => rfl) (fun _ => rfl) (fun i _ hi => hsu i hi)
    (fun i hi => by rw [colConst_raw h3, Array.getElem?_replicate, if_pos hi]) hs h4 hF
  exact ⟨hs, fun i hi => by rw [hr i hi]; exact ofNat_toNat_mod64 _⟩

/-- **The segment marks of `kseen`'s groups** (`groupFold`'s and `Tab.sums`'s): ones `kscatter`ed to the first rows `f`,
read as booleans, are `0` exactly off the groups' first rows, the form `runScan_ok` folds by. -/
theorem seenSeg_ok {n : USize} {es : List (AscKey × Enc)} {m : Nat} {g f : Enc} (hr : kseen n es = .ok (m, g, f))
    {seg : Enc} (h : seenSeg n f m.toUSize = .ok seg) :
    ∀ i < n.toNat, ((Enc.raw .u1 n seg)[i]?.getD 0 = 0 ↔ i ∉ firstsOf (seenKey n es) n.toNat) := by
  unfold seenSeg at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i one h1
  have h2 := h
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with e | e <;> omega
  have hn := n.toNat_lt_size
  have hc64 : ∀ a, a < n.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
  have hruns := kseen_runs hr
  obtain ⟨hK, -, hf⟩ := kseen_ok hr
  generalize seenKey n es = Kk at hK hf hruns ⊢
  have fs := firsts_spec Kk n.toNat
  have hmn : m ≤ n.toNat := by
    rw [hK]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hmU : m.toUSize.toNat = m := USize.toNat_ofNat_of_lt' (by omega)
  have hFlt : ∀ G (hG : G < (firstsOf Kk n.toNat).length), (firstsOf Kk n.toNat)[G] < n.toNat :=
    fun G hG => ((fs.2.1 _).1 (List.getElem_mem hG)).1
  have hrf : Enc.raw .i64 m.toUSize f = ((firstsOf Kk n.toNat).map Nat.toUInt64).toArray := by
    rw [hf]; exact (wordsFoR_closed _ (by rw [hmU, hK]; simp)).2.1
  have hfsz : (Enc.raw .i64 m.toUSize f).size = (firstsOf Kk n.toNat).length := by rw [hrf]; simp
  have hfw : ∀ G (hG : G < (firstsOf Kk n.toNat).length),
      ((Enc.raw .i64 m.toUSize f)[G]?.getD 0).toNat = (firstsOf Kk n.toNat)[G] := fun G hG => by
    rw [hrf]
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hG, Option.map_some,
      Option.getD_some]
    exact hc64 _ (hFlt G hG)
  -- the segment marks: `1` exactly at the first rows
  obtain ⟨hfs, -, hw2⟩ := kscatter_words h2 (kscatter_plain h1 rfl)
  obtain ⟨hss, hsw⟩ := scatterWords_fold (f := fun _ y => y) (fun _ _ => rfl) hw2
  have hlast1 : ∀ (l : List Nat) (a : UInt64),
      (l.map fun _ => (1 : UInt64)).foldl (fun _ y => y) a = if l = [] then a else 1 := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons y l ih => intro a; simp only [List.map_cons, List.foldl_cons, ih, ite_self, List.cons_ne_nil, if_false]
  have hseg : ∀ i < n.toNat, (Enc.raw .i64 n seg)[i]?.getD 0 = if i ∈ firstsOf Kk n.toNat then 1 else 0 := by
    intro i hi
    have hmap : ((List.range (Enc.raw .i64 m.toUSize f).size).filter fun k =>
        ((Enc.raw .i64 m.toUSize f)[k]?.getD 0).toNat = i).map ((Enc.raw .i64 m.toUSize one)[·]?.getD 0) =
        ((List.range (Enc.raw .i64 m.toUSize f).size).filter fun k =>
        ((Enc.raw .i64 m.toUSize f)[k]?.getD 0).toNat = i).map fun _ => (1 : UInt64) :=
      List.map_congr_left fun k hk => by
        rw [List.mem_filter, List.mem_range] at hk
        have := hk.1
        rw [colConst_raw h1, Array.getElem?_replicate, if_pos (by omega)]; rfl
    have hiff : ((List.range (Enc.raw .i64 m.toUSize f).size).filter fun k =>
        ((Enc.raw .i64 m.toUSize f)[k]?.getD 0).toNat = i) = [] ↔ i ∉ firstsOf Kk n.toNat := by
      rw [List.filter_eq_nil_iff, List.mem_iff_getElem, hfsz]
      constructor
      · rintro hall ⟨G, hG, e⟩; exact hall G (List.mem_range.2 hG) (by rw [hfw G hG, e]; simp)
      · intro hni G hG e
        rw [decide_eq_true_eq, hfw G (List.mem_range.1 hG)] at e
        exact hni ⟨G, List.mem_range.1 hG, e⟩
    rw [hsw i hi, hmap, hlast1]
    by_cases hm : i ∈ firstsOf Kk n.toNat
    · rw [if_neg fun e => (hiff.1 e) hm, if_pos hm]
    · rw [if_pos (hiff.2 hm), if_neg hm]
  -- `kscan` reads them as booleans: `0` exactly off the first rows
  have hsu : ∀ i < n.toNat, ((Enc.raw .u1 n seg)[i]?.getD 0 = 0 ↔ i ∉ firstsOf Kk n.toNat) := by
    have hu : Enc.raw .u1 n seg = (Enc.raw .i64 n seg).map fun w => UInt64.ofNat (w.toNat % 2) := by
      obtain ⟨hfo, -⟩ := raw_scatter m.toUSize f one n 0 seg (kscatter_plain h1 rfl) h2
      simp only [Coc.encode] at hfo
      generalize Coc.encodeAt _ _ _ _ _ = q at hfo; subst hfo
      simp only [Enc.raw, QAtomicType.width, Array.map_map]
      refine Array.ext (by simp) fun j _ _ => ?_
      simp
    intro i hi
    have e := hseg i hi
    rw [Array.getElem?_eq_getElem (by omega), Option.getD_some] at e
    rw [hu, Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some, e]
    by_cases hm : i ∈ firstsOf Kk n.toNat <;> simp [hm]
  exact hsu

/-- Two ascending lists of the same members are one list. -/
private theorem eq_of_lt_mem : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have ab : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with e | ha
      · exact e
      rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with e | hb
      · exact e.symm
      have := h₁.1 b hb; have := h₂.1 a ha; omega
    subst ab
    have e : l₁ = l₂ := eq_of_lt_mem h₁.2 h₂.2 fun x => ⟨fun hx => by
        have := h₁.1 x hx
        rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
        · omega
        · exact e, fun hx => by
        have := h₂.1 x hx
        rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
        · omega
        · exact e⟩
    rw [e]

/-- The cut of a filter of `range n` at the last row `e` satisfying `p`. -/
private theorem filter_range_cut {p : Nat → Bool} {e n : Nat} (hen : e < n) (h : ∀ q, e < q → q < n → p q = false) :
    (List.range n).filter p = (List.range (e + 1)).filter p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hen' : e < n
    · rw [List.range_succ, List.filter_append, ih hen' fun q h1 h2 => h q h1 (by omega)]
      simp [h n hen' (by omega)]
    · rw [show n = e by omega]

/-- **The last rows of runs**: where equal keys `Kk` sit in runs, the rows `i` with `i + 1 = n` or `i + 1` a first row
are one per group, the `j`-th of them in group `j`, with no later row in its group. -/
theorem endsOf_spec {α : Type} [DecidableEq α] {Kk : Nat → α} {n : Nat}
    (hruns : ∀ a b c, a ≤ b → b ≤ c → c < n → Kk a = Kk c → Kk b = Kk a) :
    ((List.range n).filter fun i => decide (i + 1 = n ∨ i + 1 ∈ firstsOf Kk n)).length = (firstsOf Kk n).length ∧
      ∀ j (hj : j < ((List.range n).filter fun i => decide (i + 1 = n ∨ i + 1 ∈ firstsOf Kk n)).length),
        groupOf Kk n ((List.range n).filter fun i => decide (i + 1 = n ∨ i + 1 ∈ firstsOf Kk n))[j] = j ∧
          ∀ q < n, groupOf Kk n q = j →
            q ≤ ((List.range n).filter fun i => decide (i + 1 = n ∨ i + 1 ∈ firstsOf Kk n))[j] := by
  have fs := firsts_spec Kk n
  generalize hL : ((List.range n).filter fun i => decide (i + 1 = n ∨ i + 1 ∈ firstsOf Kk n)) = L
  have hLmem : ∀ e, e ∈ L ↔ e < n ∧ (e + 1 = n ∨ e + 1 ∈ firstsOf Kk n) := fun e => by
    rw [← hL, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hLs : L.Pairwise (· < ·) := hL ▸ (pairwise_range n).filter _
  -- an end's group holds no later row
  have hAg : ∀ e ∈ L, ∀ q < n, groupOf Kk n q = groupOf Kk n e → q ≤ e := by
    intro e he q hq hg
    obtain ⟨hen, h1⟩ := (hLmem e).1 he
    refine Nat.le_of_not_lt fun hlt => ?_
    have hk := (fs.2.2.1 q hq e hen).1 hg
    rcases h1 with h1 | h1
    · omega
    · exact ((fs.2.1 (e + 1)).1 h1).2 e (by omega) (hruns e (e + 1) q (by omega) (by omega) hq hk.symm).symm
  -- the group is monotone in the row
  have hB : ∀ i i', i ≤ i' → i' < n → groupOf Kk n i ≤ groupOf Kk n i' := by
    intro i i' hii hi'
    refine Nat.le_of_not_lt fun hlt => ?_
    obtain ⟨ha, -, hak, -⟩ := fs.2.2.2.2.2 i' hi'
    obtain ⟨hb, hbl, hbk, hbf⟩ := fs.2.2.2.2.2 i (by omega)
    have hab : (firstsOf Kk n)[groupOf Kk n i'] < (firstsOf Kk n)[groupOf Kk n i] :=
      List.pairwise_iff_getElem.1 fs.1 _ _ ha hb hlt
    have h3 := hruns _ _ i' (Nat.le_of_lt hab) (Nat.le_trans hbl hii) hi' hak
    exact hbf _ hab (h3.symm.trans hbk)
  -- every row has an end of its key at or after it
  have hE : ∀ d q, q + d + 1 = n → ∃ e ∈ L, q ≤ e ∧ Kk e = Kk q := by
    intro d
    induction d with
    | zero => intro q hq; exact ⟨q, (hLmem q).2 ⟨by omega, Or.inl (by omega)⟩, Nat.le_refl _, rfl⟩
    | succ d ih =>
      intro q hq
      by_cases hf : q + 1 ∈ firstsOf Kk n
      · exact ⟨q, (hLmem q).2 ⟨by omega, Or.inr hf⟩, Nat.le_refl _, rfl⟩
      · obtain ⟨e, he, hqe, hk⟩ := ih (q + 1) (by omega)
        rw [firsts_runs hruns] at hf
        have hk' : Kk (q + 1) = Kk q := Classical.byContradiction fun ne =>
          hf ⟨by omega, fun q' e' h => ne (by rw [show q' = q by omega] at h; exact h.symm)⟩
        exact ⟨e, he, by omega, hk.trans hk'⟩
  have hM : L.map (groupOf Kk n) = List.range (firstsOf Kk n).length := by
    apply eq_of_lt_mem
    · rw [List.pairwise_map]
      refine hLs.imp_of_mem fun {a b} ha hb hab => ?_
      have hbn := ((hLmem b).1 hb).1
      refine Nat.lt_of_le_of_ne (hB a b (Nat.le_of_lt hab) hbn) fun e => ?_
      have := hAg a ha b hbn e.symm
      omega
    · exact pairwise_range _
    · intro x
      rw [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨hj, -⟩ := (fs.2.2.2.2.1 e ((hLmem e).1 he).1 _).1 rfl
        exact hj
      · intro hx
        have hFx := ((fs.2.1 _).1 (List.getElem_mem hx)).1
        obtain ⟨e, he, -, hk⟩ := hE (n - 1 - (firstsOf Kk n)[x]) (firstsOf Kk n)[x] (by omega)
        exact ⟨e, he, by rw [(fs.2.2.1 e ((hLmem e).1 he).1 _ hFx).2 hk, fs.2.2.2.1 x hx]⟩
  have hlen : L.length = (firstsOf Kk n).length := by simpa using congrArg List.length hM
  refine ⟨hlen, fun j hj => ?_⟩
  have hgj : groupOf Kk n L[j] = j := by
    have := congrArg (·[j]?) hM
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, List.getElem?_range (hlen ▸ hj)]
      at this
    exact Option.some.inj this
  exact ⟨hgj, fun q hq hg => hAg _ (List.getElem_mem hj) q hq (by rw [hg, hgj])⟩

/-- **`groupFold` over `kseen`'s groups is a fold per group** (design §4: a fold is a scan's last row): where `op` is
the total `fn`, group `j`'s word is `fn` folded from `z` over `x` at the rows of `j` in row order. Each row of the
segmented scan holds the fold of its group's rows up to it (`runScan_ok`); `ends` keeps the runs' last rows
(`kscan_ends`), the `j`-th of which is group `j`'s last row (`endsOf_spec`), so it holds all of the group. -/
theorem groupFold_ok {op : Op} {fn : UInt64 → UInt64 → UInt64} (hop : ∀ a x, op.eval a x = .ok (fn a x))
    {n : USize} {es : List (AscKey × Enc)} {m : Nat} {g f : Enc} (hr : kseen n es = .ok (m, g, f))
    {z : UInt64} {seg x o : Enc} (hs : seenSeg n f m.toUSize = .ok seg) (h : groupFold op n g seg m.toUSize z x = .ok o)
    (ho : op ≠ .first := by decide) (hn : op ≠ .null := by decide) (hF : op.nulFold = none := by rfl) :
    (Enc.raw .i64 n g).size = n.toNat ∧ (Enc.raw .i64 m.toUSize o).size = m.toUSize.toNat ∧
      ∀ j < m.toUSize.toNat, (Enc.raw .i64 m.toUSize o)[j]?.getD 0 =
        (((List.range (Enc.raw .i64 n g).size).filter fun k => ((Enc.raw .i64 n g)[k]?.getD 0).toNat = j).map
          ((Enc.raw .i64 n x)[·]?.getD 0)).foldl fn z := by
  unfold groupFold at h
  simp only [bind, Except.bind] at h
  repeat (split at h; · cases h)
  rename_i _ zc h3 _ r h4
  obtain ⟨o', v⟩ := r
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨⟨sc, v0⟩, h0⟩ := kscan_ends_ok h4
  obtain ⟨hsz, claim⟩ := runScan_ok hop hn (kseen_runs hr) (seenSeg_ok hr hs) h3 (kscanStream_ne ho _ _ _) h0 hF
  obtain ⟨-, gg, hgg, m', hm', hraw⟩ := kscan_ends (w := 8) rfl (kscanStream_ne ho _ _ _) (Or.inl hF) h0 h4
  obtain ⟨rfl, -⟩ := rawAll_ok (show rawAll .u1 n seg = .ok gg from hgg)
  simp only [Bool.false_eq_true, ↓reduceIte] at hm' hraw
  have hsu := seenSeg_ok hr hs
  have hruns := kseen_runs hr
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with e | e <;> omega
  have hnU := n.toNat_lt_size
  have hc64 : ∀ a, a < n.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
  obtain ⟨hK, hg, -⟩ := kseen_ok hr
  generalize seenKey n es = Kk at hK hg claim hsu hruns
  have fs := firsts_spec Kk n.toNat
  have hmn : m ≤ n.toNat := by
    rw [hK]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hmU : m.toUSize.toNat = m := USize.toNat_ofNat_of_lt' (by omega)
  have hgr : Enc.raw .i64 n g = Array.ofFn (n := n.toNat) fun i => (Verify.groupOf Kk n.toNat i.1).toUInt64 := by
    rw [hg]; exact (wordsFoR_closed _ (by simp)).2.1
  have hgs : (Enc.raw .i64 n g).size = n.toNat := by rw [hgr]; simp
  have hgv : ∀ q < n.toNat, ((Enc.raw .i64 n g)[q]?.getD 0).toNat = Verify.groupOf Kk n.toNat q := fun q hq => by
    obtain ⟨hgl, -⟩ := fs.2.2.2.2.2 q hq
    rw [hgr, Array.getElem?_ofFn, dif_pos hq, Option.getD_some]; exact hc64 (Verify.groupOf Kk n.toNat q) (by omega)
  -- the ends `kscan` keeps are the last rows of the runs
  have hfilt : ((List.range (Enc.raw .i64 n sc).size).filter fun i => decide (i + 1 = (Enc.raw .i64 n sc).size ∨
      (Enc.raw .u1 n seg)[i + 1]?.getD 0 ≠ 0)) =
      (List.range n.toNat).filter fun i => decide (i + 1 = n.toNat ∨ i + 1 ∈ firstsOf Kk n.toNat) := by
    rw [hsz]
    refine List.filter_congr fun i hi => ?_
    rw [List.mem_range] at hi
    by_cases e : i + 1 = n.toNat
    · simp [e]
    · have hi' := hsu (i + 1) (by omega)
      simp only [e, false_or, decide_eq_decide]
      exact ⟨fun h => Classical.byContradiction fun hm => h (hi'.2 hm), fun h h0 => hi'.1 h0 h⟩
  unfold endRows at hm' hraw
  rw [hfilt] at hm' hraw
  obtain ⟨hlen, hend⟩ := endsOf_spec hruns
  have hmm : m' = m.toUSize := USize.toNat_inj.1 (by rw [hm', hmU, hK]; simpa using hlen)
  subst hmm
  have hfl : ∀ j, ((List.range (Enc.raw .i64 n g).size).filter fun k => ((Enc.raw .i64 n g)[k]?.getD 0).toNat = j) =
      (List.range n.toNat).filter fun k => Verify.groupOf Kk n.toNat k = j := fun j => by
    rw [hgs]; exact List.filter_congr fun k hk => by rw [hgv k (List.mem_range.1 hk)]
  refine ⟨hgs, by rw [hraw, hmU, hK]; simpa using hlen, fun j hj => ?_⟩
  have hjL : j < ((List.range n.toNat).filter fun i => decide (i + 1 = n.toNat ∨ i + 1 ∈ firstsOf Kk n.toNat)).length := by
    rw [hlen, ← hK, ← hmU]; exact hj
  obtain ⟨hgj, hmax⟩ := hend j hjL
  have hEn := (List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hjL)).1)
  rw [hraw, Array.getElem?_map, List.getElem?_toArray, List.getElem?_eq_getElem hjL, Option.map_some,
    Option.getD_some, claim _ hEn]
  simp only [hgj]
  rw [hfl, filter_range_cut (p := fun k => decide (groupOf Kk n.toNat k = j)) hEn fun q h1 h2 => ?_]
  exact decide_eq_false fun e => by have := hmax q h2 e; omega

/-- A `groupFold` answer holds no null: it is a `kscan` answer cut to its ends, which holds none
(`kscan_ends_plain`). -/
theorem groupFold_plain {op : Op} {n : USize} {g seg : Enc} {m : USize} {z : UInt64} {x o : Enc}
    (h : groupFold op n g seg m z x = .ok o) (ho : op ≠ .first := by decide) (hF : op.nulFold = none := by rfl) : hasNul o = false := by
  unfold groupFold at h
  simp only [bind, Except.bind] at h
  repeat (split at h; · cases h)
  rename_i _ _ _ _ r h4
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact kscan_ends_plain (kscanStream_ne ho _ _ _) (Or.inl hF) h4


/-- The `m` words of `mn` and of `mx` are all `0` or `1`: what a `select` `keep` may rely on. -/
def Flags01 (m : USize) (mn mx : Enc) : Prop :=
  ∀ G < m.toNat, ((Enc.raw .i64 m mn)[G]?.getD 0 = 0 ∨ (Enc.raw .i64 m mn)[G]?.getD 0 = 1) ∧
    ((Enc.raw .i64 m mx)[G]?.getD 0 = 0 ∨ (Enc.raw .i64 m mx)[G]?.getD 0 = 1)

/-- **A `select` that succeeds ran on fewer than `2^63` rows** (its guard). -/
theorem select_lt {kp : USize → Enc → Enc → Except String Enc} {R S T : Tab k v} (h : select kp R S = .ok T) :
    R.n.toNat + S.n.toNat < 2 ^ 63 := by
  unfold select at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i C hC
    obtain ⟨-, hn, -⟩ := tagged_ok (R := R) (S := S) (C := C.1) (tag := C.2) hC
    split at h
    · cases h
    · omega

/-- **The per-group flags of `select` are `0`/`1` words**: the `and` and `or` of a group's tags (`groupFold` over the
tags `kgather`ed into sorted order) read only `tagged_ok`'s `0`/`1` tags, so `keep` is only ever shown `0`/`1` words —
needing no well-formedness of `R`, `S`. -/
theorem select_flags01 {R S C : Tab k v} {tag p ts g f seg mn mx : Enc} {m : Nat} {es : List (AscKey × Enc)}
    (hCt : R.tagged S = .ok (C, tag)) (hts : kgather C.n p C.n tag = .ok ts) (hr : kseen C.n es = .ok (m, g, f))
    (hsg : seenSeg C.n f m.toUSize = .ok seg) (hmn : groupFold .and C.n g seg m.toUSize 1 ts = .ok mn)
    (hmx : groupFold .or C.n g seg m.toUSize 0 ts = .ok mx) : Flags01 m.toUSize mn mx := by
  obtain ⟨-, -, -, htag, hTN⟩ := tagged_ok hCt
  have hts' := kgather_plain hts hTN
  obtain ⟨his, -, -, -⟩ := raw_kgather _ _ _ _ _ hts
  have hrt : Enc.raw .i64 C.n ts = (Enc.raw .i64 C.n p).map fun i => (Enc.raw .i64 C.n tag)[i.toNat]?.getD 0 := by
    rw [hts']; exact (wordsFoR_closed _ (by simp [his])).2.1
  have hw : ∀ q : Nat, (Enc.raw .i64 C.n ts)[q]?.getD 0 = 0 ∨ (Enc.raw .i64 C.n ts)[q]?.getD 0 = 1 := by
    intro q
    rw [hrt, Array.getElem?_map]
    cases (Enc.raw .i64 C.n p)[q]? with
    | none => simp
    | some i =>
      simp only [Option.map_some, Option.getD_some]
      by_cases hi : i.toNat < C.n.toNat
      · rw [htag _ hi]; split <;> simp
      · rw [Array.getElem?_eq_none (by
          have := (tagged_ok hCt).2.2.1; omega)]
        simp
  have hl01 : ∀ G, ∀ x ∈ ((List.range (Enc.raw .i64 C.n g).size).filter fun q =>
      ((Enc.raw .i64 C.n g)[q]?.getD 0).toNat = G).map ((Enc.raw .i64 C.n ts)[·]?.getD 0), x = 0 ∨ x = 1 := by
    intro G x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact hw q
  have hfmn := (groupFold_ok (fn := (· &&& ·)) (fun _ _ => rfl) hr hsg hmn).2.2
  have hfmx := (groupFold_ok (fn := (· ||| ·)) (fun _ _ => rfl) hr hsg hmx).2.2
  unfold Flags01
  intro G hG
  rw [hfmn G hG, hfmx G hG]
  exact ⟨(foldl_and01 _ 1 (.inr rfl) (hl01 G)).1, (foldl_or01 _ 0 (.inl rfl) (hl01 G)).1⟩

/-- **What `select keep R S` answers**, `keep` answering per group a `0`/`1` word that is `1` iff
`κ (and = 0) (or = 1)`: the pairs of `R ∪ S` whose flags pass `κ`, and, in `Tab.canon_sorted`'s form over
`C = R.concat S`, its rows ascending with unequal codes. A group is a run of equal rows (`ValsB.row_of_codes`,
`ValsB.codes_of_row`), its `and` of the tags is `0` iff it holds a row of `R` and its `or` is `1` iff one of `S`
(`scatterWords_fold`), the kept groups are `whereCol_spec`'s positions, ascending, and answer row `j` is the first input
row `ps[F[sel[j]]]` of its group (`ValsB.gather_row`), which ascend with `sel` (`Verify.firsts_sorted`). -/
theorem select_ok {keep : USize → Enc → Enc → Except String Enc} {κ : Prop → Prop → Prop}
    (hk : ∀ M mn mx o, keep M mn mx = .ok o → (Enc.raw .i64 M o).size = M.toNat ∧ ∀ G < M.toNat,
      (Enc.raw .i64 M mn)[G]?.getD 0 < 2 → (Enc.raw .i64 M mx)[G]?.getD 0 < 2 →
      (Enc.raw .i64 M o)[G]?.getD 0 < 2 ∧ ((Enc.raw .i64 M o)[G]?.getD 0 ≠ 0 ↔
        κ ((Enc.raw .i64 M mn)[G]?.getD 0 = 0) ((Enc.raw .i64 M mx)[G]?.getD 0 = 1)))
    {R S U : Tab k v} (h : select keep R S = .ok U) (hR : R.WF) (hS : S.WF) :
    (∀ a b, U.Holds a b ↔ (R.Holds a b ∨ S.Holds a b) ∧ κ (R.Holds a b) (S.Holds a b)) ∧
    ∃ C es, R.concat S = .ok C ∧ ValsB.cols (A := .prod k v) (C.key, C.val) = .ok es ∧
      ∃ sel : Fin U.n.toNat → Fin C.n.toNat,
        (∀ j, (U.key.row j, U.val.row j) = (C.key.row (sel j), C.val.row (sel j))) ∧
        ∀ j j' : Fin U.n.toNat, j.1 < j'.1 → lexLe (ascKeys C.n es) (sel j) (sel j') = true ∧
          seenKey C.n es (sel j) ≠ seenKey C.n es (sel j') := by
  unfold select at h
  simp only [bind, Except.bind, Functor.map, Except.map] at h
  repeat (split at h; · cases h)
  rename_i _ Ct hCt hltC _ es hes _ vp hvp _ r hr _ ts hts _ sg hsg _ mn hmn _ mx hmx _ kb hkb _ Ks hKs _ ix1 hix1 _ ix hix _ y hy
  obtain ⟨C, tag⟩ := Ct; obtain ⟨vs, p⟩ := vp; obtain ⟨mm, g, f⟩ := r; obtain ⟨K, sel⟩ := Ks
  injection h with h; subst h
  dsimp only at *
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hn := C.n.toNat_lt_size
  obtain ⟨hcat, hCn, htsz, htag, hTN⟩ := tagged_ok hCt
  have hsplit := fun (a : k.El) (b : v.El) => concat_split hcat hR hS (a := a) (b := b)
  -- the sorted rows: `ps`, and the sorted rows' keys are the input's at `ps`
  obtain ⟨ps, hp, hperm, hvl, hcol⟩ := asc_perm _ _ _ _ hvp
  obtain ⟨cs, hc, -⟩ := kasc_ok hvp
  have hlen : ps.length = C.n.toNat := by simpa using hperm.length_eq
  have hpsl : ∀ q (hq : q < ps.length), ps[q] < C.n.toNat := fun q hq =>
    List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem hq))
  have hc64 : ∀ a, a < C.n.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
  have hkey : ∀ q (hq : q < ps.length), seenKey C.n ((es.map (·.1)).zip vs) q = seenKey C.n es ps[q] := by
    obtain ⟨-, -, -, hk⟩ := kasc_grade hvp (ValsB.cols_wf _ hes)
    rw [asc_perm_grade hvp hp hperm]; exact hk
  obtain ⟨hmm, hg, hf⟩ := kseen_ok hr
  generalize seenKey C.n ((es.map (·.1)).zip vs) = Kf at hmm hg hf hkey
  generalize hF : firstsOf Kf C.n.toNat = F at hmm hg hf
  have hsp := firsts_spec Kf C.n.toNat; rw [hF] at hsp
  have hFlt : ∀ G (hG : G < F.length), F[G] < C.n.toNat := fun G hG => ((hsp.2.1 _).1 (List.getElem_mem hG)).1
  have hmn' : mm ≤ C.n.toNat := by rw [hmm, ← hF]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hmU : mm.toUSize.toNat = mm := USize.toNat_ofNat_of_lt' (by omega)
  -- rows in one group are equal rows
  have hgrp : ∀ q (hq : q < ps.length) G (hG : G < F.length),
      Verify.groupOf Kf C.n.toNat q = G ↔ ValsB.row (A := .prod k v) (C.key, C.val) ⟨ps[q], hpsl q hq⟩ =
        ValsB.row (A := .prod k v) (C.key, C.val) ⟨ps[F[G]]'(by have := hFlt G hG; omega), hpsl _ _⟩ := by
    intro q hq G hG
    rw [(hsp.2.2.2.2.1 q (by omega) G), exists_prop_of_true hG, hkey _ (by have := hFlt G hG; omega), hkey q hq]
    exact ⟨fun e => ValsB.row_of_codes (A := .prod k v) (C.key, C.val) _ (concat_wf hcat hR hS) hes hc _ _ trivial trivial e.symm,
      fun e => (ValsB.codes_of_row (A := .prod k v) (C.key, C.val) _ (concat_wf hcat hR hS) hes hc _ _ trivial trivial e).symm⟩
  -- the tags in sorted order, and their `and`/`or` per group
  have hts' := kgather_plain hts hTN
  have hrp : Enc.raw .i64 C.n p = (ps.map Nat.toUInt64).toArray := by
    rw [hp]; exact (wordsFoR_closed _ (by simp [hlen])).2.1
  have htv : ∀ q (hq : q < ps.length), (Enc.raw .i64 C.n ts)[q]?.getD 0 = if R.n.toNat ≤ ps[q] then 1 else 0 := by
    intro q hq
    rw [hts', (wordsFoR_closed _ (by simp [hrp, hlen])).2.1, hrp]
    simp only [Array.getElem?_map, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hq,
      Option.map_some, Option.getD_some, hc64 _ (hpsl q hq)]
    exact htag _ (hpsl q hq)
  have hgr : Enc.raw .i64 C.n g = Array.ofFn (n := C.n.toNat) fun i => (Verify.groupOf Kf C.n.toNat i.1).toUInt64 := by
    rw [hg]; exact (wordsFoR_closed _ (by simp)).2.1
  have hgv : ∀ q < C.n.toNat, ((Enc.raw .i64 C.n g)[q]?.getD 0).toNat = Verify.groupOf Kf C.n.toNat q := by
    intro q hq
    obtain ⟨hgl, -⟩ := hsp.2.2.2.2.2 q hq
    rw [hgr, Array.getElem?_ofFn, dif_pos hq, Option.getD_some]; exact hc64 (Verify.groupOf Kf C.n.toNat q) (by omega)
  obtain ⟨hgs, hfmn⟩ := groupFold_ok (fn := (· &&& ·)) (fun _ _ => rfl) hr hsg hmn
  have hfmx := (groupFold_ok (fn := (· ||| ·)) (fun _ _ => rfl) hr hsg hmx).2
  -- the list a group's fold reads, and its members
  have hl01 : ∀ G, ∀ x ∈ ((List.range (Enc.raw .i64 C.n g).size).filter fun q =>
      ((Enc.raw .i64 C.n g)[q]?.getD 0).toNat = G).map ((Enc.raw .i64 C.n ts)[·]?.getD 0), x = 0 ∨ x = 1 := by
    intro G x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    have hq' : q < ps.length := by rw [hlen, ← hgs]; exact List.mem_range.1 (List.mem_filter.1 hq).1
    rw [htv q hq']; split <;> simp
  have hmem : ∀ G (w : UInt64), w ∈ ((List.range (Enc.raw .i64 C.n g).size).filter fun q =>
      ((Enc.raw .i64 C.n g)[q]?.getD 0).toNat = G).map ((Enc.raw .i64 C.n ts)[·]?.getD 0) ↔
      ∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ (if R.n.toNat ≤ ps[q] then 1 else 0) = w := by
    intro G w
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, hgs]
    constructor
    · rintro ⟨q, ⟨hq, hqG⟩, rfl⟩; exact ⟨q, by omega, by rw [← hgv q hq, hqG], (htv q (by omega)).symm⟩
    · rintro ⟨q, hq, hqG, rfl⟩; exact ⟨q, ⟨by omega, by rw [hgv q (by omega), hqG]⟩, htv q hq⟩
  -- per group: `mn = 0` iff it holds a row of `R`, `mx = 1` iff one of `S`
  have hR0 : ∀ G < mm, ((Enc.raw .i64 mm.toUSize mn)[G]?.getD 0 = 0 ∨ (Enc.raw .i64 mm.toUSize mn)[G]?.getD 0 = 1) ∧
      ((Enc.raw .i64 mm.toUSize mn)[G]?.getD 0 = 0 ↔
        ∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ ps[q] < R.n.toNat) := by
    intro G hG
    have h0 := (select_flags01 hCt hts hr hsg hmn hmx G (by rw [hmU]; exact hG)).1
    rw [hfmn.2 G (by omega)] at h0 ⊢
    obtain ⟨-, h2⟩ := foldl_and01 _ 1 (.inr rfl) (hl01 G)
    refine ⟨h0, h2.trans ?_⟩
    rw [hmem]
    simp only [show (1 : UInt64) ≠ 0 by decide, false_or]
    exact exists_congr fun q => exists_congr fun hq => and_congr_right fun _ => by split <;> simp <;> omega
  have hS1 : ∀ G < mm, ((Enc.raw .i64 mm.toUSize mx)[G]?.getD 0 = 0 ∨ (Enc.raw .i64 mm.toUSize mx)[G]?.getD 0 = 1) ∧
      ((Enc.raw .i64 mm.toUSize mx)[G]?.getD 0 = 1 ↔
        ∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ R.n.toNat ≤ ps[q]) := by
    intro G hG
    have h0 := (select_flags01 hCt hts hr hsg hmn hmx G (by rw [hmU]; exact hG)).2
    rw [hfmx.2 G (by omega)] at h0 ⊢
    refine ⟨h0, (foldl_or01_one _ (hl01 G)).trans ?_⟩
    rw [hmem]
    exact exists_congr fun q => exists_congr fun hq => and_congr_right fun _ => by split <;> simp <;> omega
  -- a group's flags say whether `R` and `S` hold its row
  have hgrpR : ∀ G (hG : G < F.length) (w : (Obj.prod k v).El),
      ValsB.row (A := .prod k v) (C.key, C.val) ⟨ps[F[G]]'(by have := hFlt G hG; omega), hpsl _ _⟩ = w →
      ((∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ ps[q] < R.n.toNat) ↔ R.Holds w.1 w.2) ∧
      ((∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ R.n.toNat ≤ ps[q]) ↔ S.Holds w.1 w.2) := by
    intro G hG w hw
    have key : ∀ (P : Nat → Prop), (∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ P ps[q]) ↔
        ∃ c : Fin C.n.toNat, P c.1 ∧ C.key.row c = w.1 ∧ C.val.row c = w.2 := by
      intro P
      constructor
      · rintro ⟨q, hq, hqG, hP⟩
        have e := (hgrp q hq G hG).1 hqG
        rw [hw] at e
        exact ⟨⟨ps[q], hpsl q hq⟩, hP, congrArg Prod.fst e, congrArg Prod.snd e⟩
      · rintro ⟨c, hP, h1, h2⟩
        obtain ⟨q, hq, hqc⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 c.2))
        refine ⟨q, hq, (hgrp q hq G hG).2 ?_, hqc ▸ hP⟩
        rw [hw]
        have : (⟨ps[q], hpsl q hq⟩ : Fin C.n.toNat) = c := Fin.ext hqc
        rw [this]; exact Prod.ext h1 h2
    exact ⟨(key (· < R.n.toNat)).trans (hsplit w.1 w.2).1, (key (R.n.toNat ≤ ·)).trans (hsplit w.1 w.2).2⟩
  -- the kept groups, ascending (`whereCol_spec`)
  obtain ⟨-, hbits⟩ := hk _ _ _ _ hkb
  have hbit : ∀ G < mm, ((Enc.raw .i64 mm.toUSize kb)[G]?.getD 0 ≠ 0 ↔
      κ (∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ ps[q] < R.n.toNat)
        (∃ q, ∃ hq : q < ps.length, Verify.groupOf Kf C.n.toNat q = G ∧ R.n.toNat ≤ ps[q])) ∧
      (Enc.raw .i64 mm.toUSize kb)[G]?.getD 0 < 2 := by
    intro G hG
    have b2 : ∀ w : UInt64, w = 0 ∨ w = 1 → w < 2 := fun w hw => by rcases hw with rfl | rfl <;> decide
    obtain ⟨h2, hiff⟩ := hbits G (by omega) (b2 _ (hR0 G hG).1) (b2 _ (hS1 G hG).1)
    rw [← propext (hR0 G hG).2, ← propext (hS1 G hG).2]
    exact ⟨hiff, h2⟩
  have hsel := whereCol_spec hKs fun G hG => (hbit G (by omega)).2
  -- row `j` of the answer is input row `ps[F[sel[j]]]`
  obtain ⟨his1, -, -, -⟩ := raw_kgather _ _ _ _ _ hix1
  obtain ⟨his2, -, -, -⟩ := raw_kgather _ _ _ _ _ hix
  have hix1' := kgather_plain hix1 (by rw [hf]; exact hasNul_wordsFoR _)
  have hix' := kgather_plain hix (by rw [hp]; exact hasNul_wordsFoR _)
  have hrf : Enc.raw .i64 mm.toUSize f = (F.map Nat.toUInt64).toArray := by
    rw [hf]; exact (wordsFoR_closed _ (by rw [hmU, hmm]; simp)).2.1
  have hrix : Enc.raw .i64 K ix = ((Enc.raw .i64 K sel).map fun i => (Enc.raw .i64 mm.toUSize f)[i.toNat]?.getD 0).map
      fun i => (Enc.raw .i64 C.n p)[i.toNat]?.getD 0 := by
    rw [hix', (wordsFoR_closed _ (by rw [Array.size_map, his2])).2.1, hix1',
      (wordsFoR_closed _ (by rw [Array.size_map, his1])).2.1]
  have hixv : ∀ j (hj : j < K.toNat) G (hG : G < F.length), ((Enc.raw .i64 K sel)[j]?.getD 0).toNat = G →
      ((Enc.raw .i64 K ix)[j]?.getD 0).toNat = ps[F[G]]'(by have := hFlt G hG; omega) := by
    intro j hj G hG hjG
    have hj' : j < (Enc.raw .i64 K sel).size := by rw [his1]; exact hj
    rw [Array.getElem?_eq_getElem hj', Option.getD_some] at hjG
    have hpj : F[G] < ps.length := by have := hFlt G hG; omega
    rw [hrix, Array.getElem?_map, Array.getElem?_map, Array.getElem?_eq_getElem hj', Option.map_some,
      Option.map_some, Option.getD_some, hjG, hrf, hrp]
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hG, Option.map_some,
      Option.getD_some, hc64 _ (hFlt G hG), List.getElem?_eq_getElem hpj, hc64 _ (hpsl _ hpj)]
  refine ⟨fun a b => ?_, ?_⟩
  rotate_left
  · -- answer row `j` is input row `ps[F[G]]`, `G = sel[j]` ascending (`whereCol_spec`)
    have hrow : ∀ j : Fin K.toNat, ∃ i : Fin C.n.toNat, ValsB.row y j = ValsB.row (A := .prod k v) (C.key, C.val) i ∧
        F[((Enc.raw .i64 K sel)[j.1]'(by rw [his1]; exact j.2)).toNat]?.bind (ps[·]?) = some i.1 := by
      intro j
      obtain ⟨i, hi, hyi⟩ := ValsB.gather_row _ hy j
      have hj : j.1 < (Enc.raw .i64 K sel).size := by rw [his1]; exact j.2
      have hGm := List.mem_map_of_mem (f := UInt64.toNat) (Array.getElem_mem_toList hj)
      rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq] at hGm
      have hGF : ((Enc.raw .i64 K sel)[j.1]).toNat < F.length := by have := hGm.1; rw [hmU] at this; omega
      have hiv := hixv j j.2 _ hGF (by rw [Array.getElem?_eq_getElem hj, Option.getD_some])
      rw [hi] at hiv
      refine ⟨i, hyi, ?_⟩
      rw [List.getElem?_eq_getElem hGF, Option.bind_some,
        List.getElem?_eq_getElem (by have := hFlt _ hGF; omega), hiv]
    obtain ⟨sl, hs⟩ := Classical.axiomOfChoice hrow
    refine ⟨C, es, hcat, hes, sl, fun j => (hs j).1, fun j j' hjj => ?_⟩
    have hpw : ((Enc.raw .i64 K sel).toList.map UInt64.toNat).Pairwise (· < ·) := by
      rw [hsel]; exact List.pairwise_lt_range.filter _
    have hGG := List.pairwise_iff_getElem.1 hpw j j' (by simp [his1]) (by simp [his1]) hjj
    simp only [List.getElem_map, Array.getElem_toList] at hGG
    have e := (hs j).2; have e' := (hs j').2
    have hpsg := asc_perm_grade hvp hp hperm
    subst hF hpsg
    exact Verify.firsts_sorted hkey hGG e e'
  have hCH := concat_holds hcat hR hS a b
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, ha, hb⟩
    obtain ⟨i, hi, hyi⟩ := ValsB.gather_row _ hy j
    have hj : j.1 < (Enc.raw .i64 K sel).size := by rw [his1]; exact j.2
    have hGm := List.mem_map_of_mem (f := UInt64.toNat) (Array.getElem_mem_toList hj)
    rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq] at hGm
    obtain ⟨hGlt, hGbit⟩ := hGm
    rw [hmU] at hGlt
    have hGF : ((Enc.raw .i64 K sel)[j.1]).toNat < F.length := by omega
    have hiv := hixv j j.2 _ hGF (by rw [Array.getElem?_eq_getElem hj, Option.getD_some])
    rw [hi] at hiv
    have hxi : ValsB.row (A := .prod k v) (C.key, C.val) i = (a, b) := by
      rw [← hyi]; show (ValsB.row _ j, ValsB.row _ j) = (a, b); rw [ha, hb]
    have hw : ValsB.row (A := .prod k v) (C.key, C.val) ⟨ps[F[((Enc.raw .i64 K sel)[j.1]).toNat]]'(by
        have := hFlt _ hGF; omega), hpsl _ _⟩ = (a, b) := by
      rw [← hxi]; exact congrArg _ (Fin.ext hiv.symm)
    have hκ := ((hbit _ hGlt).1).1 hGbit
    rw [propext (hgrpR _ hGF _ hw).1, propext (hgrpR _ hGF _ hw).2] at hκ
    exact ⟨hCH.1 ⟨i, congrArg Prod.fst hxi, congrArg Prod.snd hxi⟩, hκ⟩
  · rintro ⟨hRS, hκ⟩
    obtain ⟨c, hca, hcb⟩ := hCH.2 hRS
    obtain ⟨q, hq, hqc⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 c.2))
    obtain ⟨hGF, -, -, -⟩ := hsp.2.2.2.2.2 q (by omega)
    generalize hG : Verify.groupOf Kf C.n.toNat q = G at hGF
    have hw : ValsB.row (A := .prod k v) (C.key, C.val) ⟨ps[F[G]]'(by have := hFlt G hGF; omega), hpsl _ _⟩ =
        (a, b) := by
      rw [← (hgrp q hq G hGF).1 hG]
      have : (⟨ps[q], hpsl q hq⟩ : Fin C.n.toNat) = c := Fin.ext hqc
      rw [this]; exact Prod.ext hca hcb
    have hGm : G < mm := by omega
    have hbG := ((hbit G hGm).1).2 (by
      rw [propext (hgrpR _ hGF _ hw).1, propext (hgrpR _ hGF _ hw).2]; exact hκ)
    have hmemG : G ∈ (Enc.raw .i64 K sel).toList.map UInt64.toNat := by
      rw [hsel, List.mem_filter, List.mem_range, decide_eq_true_eq, hmU]; exact ⟨hGm, hbG⟩
    obtain ⟨j, hj, hjG⟩ := List.mem_iff_getElem.1 hmemG
    have hjK : j < K.toNat := by simp at hj; omega
    obtain ⟨i, hi, hyi⟩ := ValsB.gather_row _ hy ⟨j, hjK⟩
    have hiv := hixv j hjK G hGF (by
      rw [← hjG, List.getElem_map, Array.getElem_toList, Array.getElem?_eq_getElem (by rw [his1]; exact hjK),
        Option.getD_some])
    rw [hi] at hiv
    have : i = ⟨ps[F[G]]'(by have := hFlt G hGF; omega), hpsl _ _⟩ := Fin.ext hiv
    rw [this, hw] at hyi
    exact ⟨⟨j, hjK⟩, congrArg Prod.fst hyi, congrArg Prod.snd hyi⟩

/-- A word below `2` is `0` or `1`. -/
private theorem bit01 {w : UInt64} (hw : w < 2) : w = 0 ∨ w = 1 := by
  have : w.toNat < 2 := hw
  rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h | h
  · exact .inl (UInt64.toNat_inj.1 h)
  · exact .inr (UInt64.toNat_inj.1 h)

/-- `inter`'s `keep`, `and < or` (`colMap .lt`), is `1` exactly where a group holds a row of each side. -/
theorem inter_keep (M : USize) (mn mx o : Enc) (ho : colMap .lt M mn mx = .ok o) :
    (Enc.raw .i64 M o).size = M.toNat ∧ ∀ G < M.toNat,
      (Enc.raw .i64 M mn)[G]?.getD 0 < 2 → (Enc.raw .i64 M mx)[G]?.getD 0 < 2 →
      (Enc.raw .i64 M o)[G]?.getD 0 < 2 ∧ ((Enc.raw .i64 M o)[G]?.getD 0 ≠ 0 ↔
        ((Enc.raw .i64 M mn)[G]?.getD 0 = 0) ∧ ((Enc.raw .i64 M mx)[G]?.getD 0 = 1)) := by
  obtain ⟨-, -, hs, hrow⟩ := colMap_raw ho
  refine ⟨hs, fun G hG h1 h2 => ?_⟩
  have e := hrow G hG
  generalize (Enc.raw .i64 M mn)[G]?.getD 0 = x at h1 e ⊢
  generalize (Enc.raw .i64 M mx)[G]?.getD 0 = y at h2 e ⊢
  generalize (Enc.raw .i64 M o)[G]?.getD 0 = z at e ⊢
  rcases bit01 h1 with rfl | rfl <;> rcases bit01 h2 with rfl | rfl <;>
    (simp only [Op.eval, Except.ok.injEq] at e; subst e; (try dsimp only); decide)

/-- **`R.inter S` denotes `R ∩ S`**: `select` keeping the groups with `and < or`, a row of each. -/
theorem inter_holds {R S U : Tab k v} (h : R.inter S = .ok U) (hR : R.WF) (hS : S.WF) (a : k.El) (b : v.El) :
    U.Holds a b ↔ R.Holds a b ∧ S.Holds a b := by
  rw [(select_ok (κ := (· ∧ ·)) inter_keep h hR hS).1 a b]
  exact ⟨fun h => h.2, fun h => ⟨.inl h.1, h⟩⟩

/-- **`R.inter S` is sorted and duplicate-free**, in `Tab.canon_sorted`'s form over `R.concat S` (`select_ok`). -/
theorem inter_sorted {R S U : Tab k v} (h : R.inter S = .ok U) (hR : R.WF) (hS : S.WF) :
    ∃ C es, R.concat S = .ok C ∧ ValsB.cols (A := .prod k v) (C.key, C.val) = .ok es ∧
      ∃ sel : Fin U.n.toNat → Fin C.n.toNat,
        (∀ j, (U.key.row j, U.val.row j) = (C.key.row (sel j), C.val.row (sel j))) ∧
        ∀ j j' : Fin U.n.toNat, j.1 < j'.1 → lexLe (ascKeys C.n es) (sel j) (sel j') = true ∧
          seenKey C.n es (sel j) ≠ seenKey C.n es (sel j') :=
  (select_ok (κ := (· ∧ ·)) inter_keep h hR hS).2

/-- `diff`'s `keep`, `not` of the `or` (`colMap .not`), is `1` exactly where a group holds no row of `S`. -/
theorem diff_keep (M : USize) (mn mx o : Enc) (ho : colMap .not M mx mx = .ok o) :
    (Enc.raw .i64 M o).size = M.toNat ∧ ∀ G < M.toNat,
      (Enc.raw .i64 M mn)[G]?.getD 0 < 2 → (Enc.raw .i64 M mx)[G]?.getD 0 < 2 →
      (Enc.raw .i64 M o)[G]?.getD 0 < 2 ∧ ((Enc.raw .i64 M o)[G]?.getD 0 ≠ 0 ↔
        ¬((Enc.raw .i64 M mx)[G]?.getD 0 = 1)) := by
  obtain ⟨-, -, hs, hrow⟩ := colMap_raw ho
  refine ⟨hs, fun G hG _ h2 => ?_⟩
  have e := hrow G hG
  generalize (Enc.raw .i64 M mx)[G]?.getD 0 = y at h2 e ⊢
  generalize (Enc.raw .i64 M o)[G]?.getD 0 = z at e ⊢
  rcases bit01 h2 with rfl | rfl <;>
    (simp only [Op.eval, Except.ok.injEq] at e; subst e; (try dsimp only); decide)

/-- **`R.diff S` denotes `R − S`**: `select` keeping the groups with `or = 0`, no row of `S`. -/
theorem diff_holds {R S U : Tab k v} (h : R.diff S = .ok U) (hR : R.WF) (hS : S.WF) (a : k.El) (b : v.El) :
    U.Holds a b ↔ R.Holds a b ∧ ¬S.Holds a b := by
  rw [(select_ok (κ := fun _ s => ¬s) diff_keep h hR hS).1 a b]
  exact ⟨fun h => ⟨h.1.resolve_right h.2, h.2⟩, fun h => ⟨.inl h.1, h.2⟩⟩

/-- **`R.diff S` is sorted and duplicate-free**, in `Tab.canon_sorted`'s form over `R.concat S` (`select_ok`). -/
theorem diff_sorted {R S U : Tab k v} (h : R.diff S = .ok U) (hR : R.WF) (hS : S.WF) :
    ∃ C es, R.concat S = .ok C ∧ ValsB.cols (A := .prod k v) (C.key, C.val) = .ok es ∧
      ∃ sel : Fin U.n.toNat → Fin C.n.toNat,
        (∀ j, (U.key.row j, U.val.row j) = (C.key.row (sel j), C.val.row (sel j))) ∧
        ∀ j j' : Fin U.n.toNat, j.1 < j'.1 → lexLe (ascKeys C.n es) (sel j) (sel j') = true ∧
          seenKey C.n es (sel j) ≠ seenKey C.n es (sel j') :=
  (select_ok (κ := fun _ s => ¬s) diff_keep h hR hS).2

/-- `rdiff`'s `keep`, the `and` itself (`colMap .last`), is `1` exactly where a group holds no row of `R`. -/
theorem rdiff_keep (M : USize) (mn mx o : Enc) (ho : colMap .last M mn mn = .ok o) :
    (Enc.raw .i64 M o).size = M.toNat ∧ ∀ G < M.toNat,
      (Enc.raw .i64 M mn)[G]?.getD 0 < 2 → (Enc.raw .i64 M mx)[G]?.getD 0 < 2 →
      (Enc.raw .i64 M o)[G]?.getD 0 < 2 ∧ ((Enc.raw .i64 M o)[G]?.getD 0 ≠ 0 ↔
        ¬((Enc.raw .i64 M mn)[G]?.getD 0 = 0)) := by
  obtain ⟨-, -, hs, hrow⟩ := colMap_raw ho
  refine ⟨hs, fun G hG h1 _ => ?_⟩
  have e := hrow G hG
  generalize (Enc.raw .i64 M mn)[G]?.getD 0 = x at h1 e ⊢
  generalize (Enc.raw .i64 M o)[G]?.getD 0 = z at e ⊢
  rcases bit01 h1 with rfl | rfl <;>
    (simp only [Op.eval, Except.ok.injEq] at e; subst e; (try dsimp only); decide)

/-- **`R.rdiff S` denotes `S − R`**: `select` keeping the groups with `and ≠ 0`, no row of `R`. -/
theorem rdiff_holds {R S U : Tab k v} (h : R.rdiff S = .ok U) (hR : R.WF) (hS : S.WF) (a : k.El) (b : v.El) :
    U.Holds a b ↔ S.Holds a b ∧ ¬R.Holds a b := by
  rw [(select_ok (κ := fun r _ => ¬r) rdiff_keep h hR hS).1 a b]
  exact ⟨fun h => ⟨h.1.resolve_left h.2, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩

/-- **`R.unionDiff S` is `(R.union S, R.rdiff S)`**: every kernel call of the two is one of its calls on the same
arguments (`tagged_ok`: the tagged concatenation is `R.concat S`). -/
theorem unionDiff_ok {R S V U : Tab k v} (h : R.unionDiff S = .ok (V, U)) : R.union S = .ok V ∧ R.rdiff S = .ok U := by
  unfold unionDiff at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i Ct hCt
  split at h; · cases h
  rename_i hlt
  repeat (split at h; · cases h)
  rename_i _ es hes _ vp hvp _ r hr _ iu hiu _ u hu _ ts hts _ sg hsg _ mn hmn _ mx hmx _ kb hkb _ Ks hKs _ ix1 hix1
    _ ix hix _ d hd
  obtain ⟨C, tag⟩ := Ct; obtain ⟨vs, p⟩ := vp; obtain ⟨mm, g, f⟩ := r; obtain ⟨K, sel⟩ := Ks
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  dsimp only at *
  refine ⟨?_, ?_⟩
  · -- `Vals.nub`'s guard: where the rows are in order already, its gather is this one (`Vals.kgather_firsts`)
    cases hks : kseen C.n es with
    | error e =>
      simp only [Tab.union, (tagged_ok hCt).1, Tab.canon, Vals.nub, Vals.nubAsc, bind, Except.bind, hlt, ↓reduceIte, pure,
        Except.pure, hes, hks, hvp, hr, hiu, hu, Functor.map, Except.map]
    | ok t =>
      obtain ⟨k', g', f'⟩ := t
      obtain ⟨rfl, rfl⟩ := Vals.kgather_firsts hes hvp hr hiu hks
      simp only [Tab.union, (tagged_ok hCt).1, Tab.canon, Vals.nub, bind, Except.bind, hlt, ↓reduceIte, pure, Except.pure,
        hes, hks, hu, Functor.map, Except.map]
  · simp only [Tab.rdiff, Tab.select, hCt, hes, hvp, hr, hts, hsg, hmn, hmx, hkb, hKs, hix1, hix, hd, bind, Except.bind,
      Functor.map, Except.map, hlt, ↓reduceIte, pure, Except.pure]

/-- **`R.le S` answers `R ≤ S`**: `R.diff S` has no row iff every pair of `R` is one of `S` (`diff_holds`). -/
theorem le_holds {R S : Tab k v} {r : Bool} (h : R.le S = .ok r) (hR : R.WF) (hS : S.WF) : r = true ↔ ∀ a b, R.Holds a b → S.Holds a b := by
  unfold Tab.le at h
  cases hd : R.diff S with
  | error s => simp [hd, Functor.map, Except.map] at h
  | ok D =>
    simp only [hd, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have hD := diff_holds hd hR hS
    rw [beq_iff_eq, ← USize.toNat_inj, USize.toNat_zero]
    constructor
    · intro h0 a b hR; refine Classical.byContradiction fun hS => ?_
      obtain ⟨i, -⟩ := (hD a b).2 ⟨hR, hS⟩
      exact absurd i.2 (by omega)
    · intro hall
      refine Classical.byContradiction fun hn => ?_
      have hpos : 0 < D.n.toNat := by omega
      obtain ⟨hR, hS⟩ := (hD (D.key.row ⟨0, hpos⟩) (D.val.row ⟨0, hpos⟩)).1 ⟨⟨0, hpos⟩, rfl, rfl⟩
      exact hS (hall _ _ hR)

end Tab

/-! ## Checks on `foR` tables -/


end Rel
