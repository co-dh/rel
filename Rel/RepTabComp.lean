module

public import Rel.RepPack

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of `Tab.comp`'s blocks and the whole (`Rel/Run/Comp.lean`), after `Tab.pack` (`Rel/RepPack.lean`). -/

namespace Rel
open  Rel.Kernel Rel.Verify Enc

namespace Tab
variable {A B C : Obj}

/-- **One round of `concatPairs` keeps `Tab.WF` and the rows**: a table of the answer holds what a table of `ts`
holds (`concat_holds`). -/
theorem concatPairs_ok {k v : Obj} : ∀ {ts us : List (Tab k v)}, concatPairs ts = .ok us → (∀ t ∈ ts, t.WF) →
    (∀ u ∈ us, u.WF) ∧ ∀ a b, (∃ u ∈ us, u.Holds a b) ↔ ∃ t ∈ ts, t.Holds a b
  | t1 :: t2 :: ts, us, h, hw => by
    simp only [concatPairs, bind, Except.bind] at h
    split at h; · cases h
    rename_i C hC
    split at h; · cases h
    rename_i vs hv
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have h1 := hw t1 (by simp); have h2 := hw t2 (by simp)
    obtain ⟨hvw, hvH⟩ := concatPairs_ok hv fun t ht => hw t (by simp [ht])
    refine ⟨fun u hu => ?_, fun a b => ?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact concat_wf hC h1 h2
      · exact hvw u hu
    · simp only [List.mem_cons, exists_eq_or_imp, concat_holds hC h1 h2 a b, hvH a b, or_assoc]
  | [], us, h, _ => by simp only [concatPairs, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | [t], us, h, hw => by
    simp only [concatPairs, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hw, fun _ _ => .rfl⟩

/-- **`concats` keeps `Tab.WF` and denotes the union of `ts`** (rounds of `concatPairs_ok`). -/
theorem concats_ok {k v : Obj} (fuel : Nat) : ∀ {ts : List (Tab k v)} {T : Tab k v}, concats fuel ts = .ok T →
    (∀ t ∈ ts, t.WF) → T.WF ∧ ∀ a b, T.Holds a b ↔ ∃ t ∈ ts, t.Holds a b := by
  induction fuel with
  | zero =>
    intro ts T h hw
    rcases ts with _ | ⟨t, _ | ⟨t', ts⟩⟩ <;> simp only [concats, pure, Except.pure, Except.ok.injEq] at h <;>
      try cases h
    exact ⟨hw _ (by simp), by simp⟩
  | succ fuel ih =>
    intro ts T h hw
    by_cases h1 : ∃ t, ts = [t]
    · obtain ⟨t, rfl⟩ := h1
      simp only [concats, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hw _ (by simp), by simp⟩
    have e : concats (fuel + 1) ts = concatPairs ts >>= concats fuel := by
      rcases ts with _ | ⟨t, _ | ⟨t', ts⟩⟩
      · rfl
      · exact absurd ⟨t, rfl⟩ h1
      · rfl
    rw [e] at h; simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i us hus
    obtain ⟨huw, huH⟩ := concatPairs_ok hus hw
    obtain ⟨hTw, hTH⟩ := ih h huw
    exact ⟨hTw, fun a b => (hTH a b).trans (huH a b)⟩

/-- **`mapUpTo f n acc` holds `acc` and one answer of `f j` per `j < n`, and nothing else.** -/
theorem mapUpTo_ok {α : Type} {f : Nat → Except String α} : ∀ {n : Nat} {acc bs : List α}, mapUpTo f n acc = .ok bs →
    (∀ X ∈ bs, X ∈ acc ∨ ∃ j < n, f j = .ok X) ∧ (∀ X ∈ acc, X ∈ bs) ∧ ∀ j < n, ∃ X ∈ bs, f j = .ok X
  | 0, acc, bs, h => by
    simp only [mapUpTo, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | j + 1, acc, bs, h => by
    simp only [mapUpTo, bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨X, hX, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := mapUpTo_ok h
    refine ⟨fun Y hY => ?_, fun Y hY => h2 Y (by simp [hY]), fun i hi => ?_⟩
    · rcases h1 Y hY with hY | ⟨i, hi, e⟩
      · rcases List.mem_cons.1 hY with rfl | hY
        · exact .inr ⟨j, by omega, hX⟩
        · exact .inl hY
      · exact .inr ⟨i, by omega, e⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h3 i hi
      · exact ⟨X, h2 X (by simp), hX⟩

/-- **`compBlocks` keeps `Tab.WF`**: each block by `compExpand_wf`, `concats_ok`, then `canon_wf`. -/
theorem compBlocks_wf {R : Tab A B} {S : Tab B C} {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc} {nb : Nat}
    {bid : Arr .i64 R.n} {t : Tab A C} (h : compBlocks R S x nb bid = .ok t) (hR : R.WF) (hS : S.WF) : t.WF := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold compBlocks at h
  by_cases hnb : 2 ^ 63 ≤ nb
  · simp [hnb] at h; cases h
  simp only [hnb, if_false, bind] at h
  repeat (rw [Except.bind_eq_ok'] at h; obtain ⟨_, _, h⟩ := h)
  rename_i bs hbs U hU
  refine canon_wf h (concats_ok _ hU fun X hX => ?_).1
  obtain ⟨j, -, hfx⟩ := ((mapUpTo_ok hbs).1 X hX).resolve_left (List.not_mem_nil)
  rw [Except.bind_eq_ok'] at hfx; obtain ⟨_, -, hfx⟩ := hfx
  exact compExpand_wf hfx hR hS

/-- **`compBlocks` denotes `R ≫ S` and is a `canon`**, whatever the block words `bid`: clamped into `[0, nb - 1]`,
every row of `R` is in one block `j`, whose mask selects exactly the sorted rows from `R` rows of word `j`
(`compExpand_canon` at `M i := c[i] = j`), and every block is in the `concats`. -/
theorem compBlocks_canon {R : Tab A B} {S : Tab B C} {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc}
    {nb : Nat} {bid : Arr .i64 R.n} {T : Tab A C} (hx : compGroups R S = .ok x) (h : compBlocks R S x nb bid = .ok T)
    (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  obtain ⟨k, -, -, -, ps, -, -, -, -, -, -, -, hNn, -, -, -, -, -, -, -, -, -, hpsN, -, -, hpw, -, -, hnU, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hn63⟩ := Tab.compGroups_facts hx hR hS
  have hU64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  unfold compBlocks at h
  by_cases hnb : 2 ^ 63 ≤ nb
  · simp [hnb] at h; cases h
  simp only [hnb, if_false, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sc, hsc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨bq, hbq, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨bs, hbs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨U, hU, h⟩ := h
  -- each row's clamped word is a block `j ≤ nb - 1`
  have hj : ∀ i : Fin R.n.toNat, ∃ j ≤ nb - 1, (raw .i64 R.n c.enc)[i.1]?.getD 0 = j.toUInt64 := fun i => by
    have e := Arr.clampShift_get (by simp; omega) hc i
    rw [Arr.get_i64 c] at e
    have h00 : ((0 : UInt64).toNat : Int) = 0 := rfl
    rw [h00, Int.add_zero] at e
    have hn := toInt64_nonneg (x := (raw .i64 R.n c.enc)[i.1]?.getD 0) (by rw [e]; omega)
    refine ⟨((raw .i64 R.n c.enc)[i.1]?.getD 0).toNat, ?_, by simp⟩
    have : ((nb - 1).toUInt64.toNat : Int) = (nb - 1 : Nat) := by
      rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    omega
  -- `sc` holds `c` at the `R` rows and the fill `nb` at the `S` rows; `bq` reads it through `p`
  have hsp := kscatter_plain hsc c.plain
  have hscR : ∀ i < R.n.toNat, (raw .i64 N sc)[i]?.getD 0 = (raw .i64 R.n c.enc)[i]?.getD 0 :=
    scatter_last_at hsc c.plain id (fun q hq => raw_pos_word hq) (fun q hq => by simp; omega) (fun _ _ _ _ e => e)
  have hscS : ∀ i < N.toNat, R.n.toNat ≤ i → (raw .i64 N sc)[i]?.getD 0 = nb.toUInt64 := fun i hi hRi => by
    obtain ⟨hs, -, hw⟩ := kscatter_words hsc c.plain
    have := ((scatterWords_spec _ _ _ _).2 _ hw).2.1 i hi fun q hq e => by
      have e' : ((raw .i64 R.n (.pos : Enc))[q]?.getD 0).toNat = i := e
      rw [raw_pos_word (by omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at e'; omega
    rw [this]; rfl
  have hbqw : ∀ q < N.toNat, (raw .i64 N bq)[q]?.getD 0 =
      if ps[q]?.getD 0 < R.n.toNat then (raw .i64 R.n c.enc)[ps[q]?.getD 0]?.getD 0 else nb.toUInt64 := fun q hq => by
    have hpq : ((raw .i64 N p)[q]?.getD 0).toNat = ps[q]?.getD 0 := by
      rw [hpw q hq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hpsN q hq; omega)]
    rw [(kgather_word hbq hsp q hq).2, hpq]
    split
    · exact hscR _ ‹_›
    · exact hscS _ (hpsN q hq) (by omega)
  -- block `j` is `compExpand_canon` at `M i := c[i] = j`
  obtain ⟨hin, -, hall⟩ := mapUpTo_ok hbs
  have hnb0 : 0 < nb := Nat.pos_of_ne_zero fun h0 => by
    subst h0; simp only [mapUpTo, pure, Except.pure, Except.ok.injEq] at hbs; subst hbs; simp [concats] at hU
  have hblk : ∀ j < nb, ∀ X, (∃ mk, colMap .first N bq bq .i64 .i64 [] [(.eq, j.toUInt64)] = .ok mk ∧
      compExpand R S mk (N, p, g, f, K, cR, cS, w) = .ok X) → ∃ V : Tab A C, V.canon = .ok X ∧ V.WF ∧
      ∀ a d, V.Holds a d ↔ ∃ b, (∃ i : Fin R.n.toNat, (raw .i64 R.n c.enc)[i.1]?.getD 0 = j.toUInt64 ∧
        R.key.row i = a ∧ R.val.row i = b) ∧ S.Holds b d := fun j hjn X ⟨mq, hm, hfx⟩ => by
    refine Tab.compExpand_canon hx (fun i => (raw .i64 R.n c.enc)[i]?.getD 0 = j.toUInt64)
      (colMap_closed (by lockstep) hm).2.2 (fun q hq => ?_) hfx hR hS
    have e := (colMap_post hm).2 q hq
    have e2 : Op.eval .eq j.toUInt64 ((raw .i64 N bq)[q]?.getD 0) =
        .ok (if (raw .i64 N bq)[q]?.getD 0 = j.toUInt64 then 1 else 0) := by
      show Except.ok (if (j.toUInt64 == (raw .i64 N bq)[q]?.getD 0) = true then 1 else 0) = _
      by_cases hq : (raw .i64 N bq)[q]?.getD 0 = j.toUInt64
      · simp [hq]
      · simp [hq, Ne.symm hq]
    rw [e2, Except.ok.injEq] at e
    have hpq : ((raw .i64 N p)[q]?.getD 0).toNat = ps[q]?.getD 0 := by
      rw [hpw q hq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hpsN q hq; omega)]
    rw [← e, hbqw q hq, hpq]
    by_cases hr : ps[q]?.getD 0 < R.n.toNat
    · simp [hr]
    · have : nb.toUInt64 ≠ j.toUInt64 := fun e => by
        have := congrArg UInt64.toNat e
        rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
          UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this; omega
      simp [hr, this]
  have hmem : ∀ X ∈ bs, ∃ j < nb, ∃ V : Tab A C, V.canon = .ok X ∧ V.WF ∧ ∀ a d, V.Holds a d ↔
      ∃ b, (∃ i : Fin R.n.toNat, (raw .i64 R.n c.enc)[i.1]?.getD 0 = j.toUInt64 ∧ R.key.row i = a ∧
        R.val.row i = b) ∧ S.Holds b d := fun X hX => by
    obtain ⟨j, hjn, hfx⟩ := (hin X hX).resolve_left List.not_mem_nil
    exact ⟨j, hjn, hblk j hjn X (Except.bind_eq_ok'.1 hfx)⟩
  obtain ⟨hUw, hUH⟩ := concats_ok _ hU fun X hX => by
    obtain ⟨-, -, V, hV, hVw, -⟩ := hmem X hX
    exact canon_wf hV hVw
  refine ⟨U, h, hUw, fun a d => (hUH a d).trans ⟨fun ⟨X, hX, hXa⟩ => ?_, fun ⟨b, ⟨i, h1, h2⟩, hs⟩ => ?_⟩⟩
  · obtain ⟨j, -, V, hV, hVw, hVH⟩ := hmem X hX
    obtain ⟨b, ⟨i, -, h1, h2⟩, hs⟩ := (hVH a d).1 ((canon_holds hV hVw a d).1 hXa)
    exact ⟨b, ⟨i, h1, h2⟩, hs⟩
  · obtain ⟨j, hjn, hji⟩ := hj i
    have hjn' : j < nb := by omega
    obtain ⟨X, hX, hfx⟩ := hall j hjn'
    obtain ⟨V, hV, hVw, hVH⟩ := hblk j hjn' X (Except.bind_eq_ok'.1 hfx)
    exact ⟨X, hX, (canon_holds hV hVw a d).2 ((hVH a d).2 ⟨b, ⟨i, hji, h1, h2⟩, hs⟩)⟩

theorem compFrom_wf {bound : Nat} {R : Tab A B} {S : Tab B C} {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc}
    {t : Tab A C} (h : compFrom bound R S x = .ok t) (hR : R.WF) (hS : S.WF) : t.WF := by
  simp only [Tab.compFrom, bind, Except.bind] at h
  okSplit
  all_goals first | exact compExpand_wf h hR hS | exact compBlocks_wf h hR hS

/-- **`R ≫ S` keeps `Tab.WF`** (`compOne_wf`, `compFrom_wf`). -/
theorem comp_wf {R : Tab A B} {S : Tab B C} {t : Tab A C} (h : R.comp S = .ok t) (hR : R.WF) (hS : S.WF) :
    t.WF := by
  simp only [Tab.comp, Tab.compWith, bind, Except.bind] at h
  okSplit
  all_goals first | exact compOne_wf h hR hS | exact compFrom_wf h hR hS

/-- **`R.compWith bound S` is `canon` of a table denoting `R ≫ S`**, at every `bound`; `Tab.comp` is `bound =
blockRows`. -/
theorem compFrom_canon {bound : Nat} {R : Tab A B} {S : Tab B C}
    {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc} {T : Tab A C} (hx : compGroups R S = .ok x)
    (h : compFrom bound R S x = .ok T) (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  simp only [compFrom, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, -, h⟩ := h
  rcases o with _ | ⟨nb, bid⟩
  · exact compOne_canon (by rw [compOne, hx]; exact h) hR hS
  · exact compBlocks_canon hx h hR hS

theorem comp_canon {bound : Nat} {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : compWith bound R S = .ok T)
    (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  unfold compWith at h
  split at h
  · exact compOne_canon h hR hS
  · simp only [bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨x, hx, h⟩ := h
    exact compFrom_canon hx h hR hS

/-- **`R.comp S` denotes `R ≫ S`** (`Rep.rep_comp`'s statement, pointwise). -/
theorem comp_holds {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : R.comp S = .ok T) (hR : R.WF) (hS : S.WF)
    (a : A.El) (c : C.El) :
    T.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  obtain ⟨U, hU, hUw, hH⟩ := comp_canon h hR hS; rw [canon_holds hU hUw]; exact hH a c

/-- **`R.conv` denotes `R°`** (`Rep.rep_conv`'s statement, pointwise). -/
theorem conv_holds {R : Tab A B} {S : Tab B A} (h : R.conv = .ok S) (hR : R.WF) (b : B.El) (a : A.El) :
    S.Holds b a ↔ R.Holds a b := by
  rw [canon_holds h ⟨hR.2, hR.1⟩]; exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩

end Tab

/-! ## Checks on `foR` tables -/



end Rel
