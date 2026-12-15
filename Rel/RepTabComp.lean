module

public import Rel.RepPack
public import Rel.KernelSpec.KJoin1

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

/-- `compGroups`' group column holds no null: it is `kseen`'s (`kseen_plain`). -/
theorem compGroups_plain {R : Tab A B} {S : Tab B C} {N : USize} {p g f : Enc} {K : USize} {cR cS w : Enc}
    (hx : compGroups R S = .ok (N, p, g, f, K, cR, cS, w)) : hasNul g = false := by
  dsimp only [Tab.compGroups] at hx
  split at hx; · cases hx
  simp only [bind] at hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨N', -, hx⟩ := hx; try dsimp only at hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨z, -, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨es, -, hx⟩ := hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨⟨vs, p'⟩, -, hx⟩ := hx; try dsimp only at hx
  rw [Except.bind_eq_ok'] at hx; obtain ⟨⟨k, g', f'⟩, hseen, hx⟩ := hx; try dsimp only at hx
  repeat (rw [Except.bind_eq_ok'] at hx; obtain ⟨_, -, hx⟩ := hx)
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
  rw [← hx.2.2.1]; exact (kseen_plain hseen).1

/-- **`wordAt m e j` is word `j` of `e`**, and `j` is below `m`. -/
theorem wordAt_word {m : USize} {e : Enc} {j L : Nat} (h : wordAt m e j = .ok L) (he : hasNul e = false)
    (hj : j < 2 ^ 64) : j < m.toNat ∧ ∀ x < 2 ^ 63, (raw .i64 m e)[j]?.getD 0 = x.toUInt64 → L = x := by
  simp only [wordAt, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨P, c⟩, hP, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  have h1 : (1 : USize).toNat = 1 := by simp
  have hi := shiftCol_raw hix 0 (by rw [h1]; omega)
  have hjj : (j.toUInt64).toNat = j := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have h0 : ((0 : Nat).toUInt64 + j.toUInt64) = j.toUInt64 := by simp
  obtain ⟨hb, hw⟩ := kgather_word ho he 0 (by rw [h1]; omega)
  rw [hi, h0, hjj] at hb hw
  refine ⟨hb, fun x hx hxw => ?_⟩
  have hs := colPrefix_add_sum (colPrefixN_prefix hP) (fun _ => x) (fun G hG => by
    rw [h1] at hG; obtain rfl : G = 0 := by omega
    rw [hw, hxw])
  exact colPrefixN_eq hP (hF := .inr (by rw [kgather_plain ho he]; exact hasNul_wordsFoR _)) (hx := hx)
    (hl := fun _ => by have := hs 0 (by rw [h1]; omega); rw [h1]; simpa using this) (h0 := by rw [h1]; omega)

/-- **`compBlocks` keeps `Tab.WF`**: each block by `compExpand_wf`, `concats_ok`, then `canon_wf`. -/
theorem compBlocks_wf {R : Tab A B} {S : Tab B C} {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc} {pk : Enc}
    {nb : Nat} {bid : Arr .i64 R.n} {t : Tab A C} (h : compBlocks R S x pk nb bid = .ok t) (hR : R.WF) (hS : S.WF) :
    t.WF := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold compBlocks at h
  by_cases hnb : 2 ^ 63 ≤ nb
  · simp [show (9223372036854775808 : Nat) ≤ nb from hnb] at h; cases h
  simp only [hnb, if_false, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨one, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cb, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨P, cP⟩, -, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gI, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gk, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨bs, hbs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨U, hU, h⟩ := h
  refine canon_wf h (concats_ok _ hU fun X hX => ?_).1
  obtain ⟨j, -, hfx⟩ := ((mapUpTo_ok hbs).1 X hX).resolve_left (List.not_mem_nil)
  repeat (rw [Except.bind_eq_ok'] at hfx; obtain ⟨_, -, hfx⟩ := hfx)
  exact compExpand_wf hfx hR hS

/-- **`compBlocks` denotes `R ≫ S` and is a `canon`**, whatever the block words `bid`: clamped into `[0, nb - 1]`, they
count `cbN j` rows in block `j`, and block `j` is `compExpand_canon` over the grade positions `[s, s + cbN j)` of `R`
(`s` the counts before `j`, `M i` = row `i` at such a position); the ranges cover the `n` positions (`exists_group`). -/
theorem compBlocks_canon {R : Tab A B} {S : Tab B C} {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc}
    {es : List (AscKey × Enc)} {vk : List Enc} {pk : Enc} {nb : Nat} {bid : Arr .i64 R.n} {T : Tab A C}
    (hx : compGroups R S = .ok x) (hes : ValsB.cols R.key = .ok es) (hpk : kasc R.n es = .ok (vk, pk))
    (h : compBlocks R S x pk nb bid = .ok T) (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  classical
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  obtain ⟨k, -, -, -, ps, -, -, -, -, -, -, -, hNn, -, -, -, hpN, hperm, -, -, -, -, hpsN, -, -, hpw, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hn63⟩ := Tab.compGroups_facts hx hR hS
  have hU64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := R.n.toNat_lt_size
  have hgn := compGroups_plain hx
  -- `R`'s grade `pl` (`kasc_grade`), a permutation of its rows
  obtain ⟨-, -, hpkw, -⟩ := kasc_grade hpk (ValsB.cols_wf _ hes)
  obtain ⟨hpl, -⟩ := ascGrade_spec R.n.toNat (ascKeys R.n es)
  generalize ascGrade R.n.toNat (ascKeys R.n es) = pl at hpkw hpl
  have hpll : pl.length = R.n.toNat := by simpa using hpl.length_eq
  have hpld : pl.Nodup := hpl.nodup_iff.2 List.nodup_range
  have hpsd : ps.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hpsl : ps.length = N.toNat := by simpa using hperm.length_eq
  have hpkn := kasc_plain hpk
  have hplt : ∀ t < R.n.toNat, pl[t]?.getD 0 < R.n.toNat := fun t ht => by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.1 (hpl.mem_iff.1 (List.getElem_mem _))
  have hpkt : ∀ t < R.n.toNat, (raw .i64 R.n pk)[t]?.getD 0 = (pl[t]?.getD 0).toUInt64 := fun t ht => by
    rw [hpkw]; simp [List.getElem?_eq_getElem (show t < pl.length by omega)]
  -- a duplicate-free list's positions are told apart by their elements (`List.pairwise_iff_getElem`)
  have inj : ∀ {l : List Nat}, l.Nodup → ∀ a < l.length, ∀ b < l.length, l[a]?.getD 0 = l[b]?.getD 0 → a = b := by
    intro l hl a ha b hb e
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at e
    have := List.pairwise_iff_getElem.1 hl
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd e (this a b ha hb h)
    · exact h
    · exact absurd e.symm (this b a hb ha h)
  have hpli : ∀ a < R.n.toNat, ∀ b < R.n.toNat, pl[a]?.getD 0 = pl[b]?.getD 0 → a = b := fun a ha b hb e =>
    inj hpld a (by omega) b (by omega) e
  have hpsi : ∀ a < N.toNat, ∀ b < N.toNat, ps[a]?.getD 0 = ps[b]?.getD 0 → a = b := fun a ha b hb e =>
    inj hpsd a (by omega) b (by omega) e
  -- the sorted row of `R` row `i` is `ps.idxOf i`
  have hidx : ∀ i < R.n.toNat, ps.idxOf i < N.toNat ∧ ps[ps.idxOf i]?.getD 0 = i := fun i hi => by
    have hl := List.idxOf_lt_length_of_mem (hperm.mem_iff.2 (List.mem_range.2 (show i < N.toNat by omega)))
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_eq_getElem hl, Option.getD_some, List.getElem_idxOf]
  unfold compBlocks at h
  by_cases hnb : 2 ^ 63 ≤ nb
  · simp [show (9223372036854775808 : Nat) ≤ nb from hnb] at h; cases h
  simp only [hnb, if_false, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨one, hone, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cb, hcb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨P, cP⟩, hP, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gI, hgI, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gk, hgk, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨bs, hbs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨U, hU, h⟩ := h
  obtain ⟨hin, -, hall⟩ := mapUpTo_ok hbs
  have hnb0 : 0 < nb := Nat.pos_of_ne_zero fun h0 => by
    subst h0; simp only [mapUpTo, pure, Except.pure, Except.ok.injEq] at hbs; subst hbs; simp [concats] at hU
  have hcbp := kscatter_plain hcb (colConst_plain hone).2
  have hPp : hasNul P = false := (colPrefixN_closed hP (hF := .inr hcbp)).2.2
  -- `nb` is below `USize.size`: block `nb - 1` reads word `nb - 1` of the `nb` words `cb`
  have hnbU : nb.toUSize.toNat = nb := by
    obtain ⟨X, -, hfx⟩ := hall (nb - 1) (by omega)
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨L, hL, -⟩ := hfx
    have := (wordAt_word hL hcbp (by omega)).1
    have h2 : nb.toUSize.toNat ≤ nb := by rw [USize.toNat_ofNat']; exact Nat.mod_le _ _
    omega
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
  have hcw : ∀ q < R.n.toNat, ((raw .i64 R.n c.enc)[q]?.getD 0).toNat < nb := fun q hq => by
    obtain ⟨j, hj1, hj2⟩ := hj ⟨q, hq⟩
    rw [hj2, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega
  -- block `j` holds `cbN j` rows (`scatter_add_count`), `n` in all (`sum_countP_groups`)
  obtain ⟨cbN, hcbN⟩ : ∃ F : Nat → Nat, F = fun G => (List.range R.n.toNat).countP
      fun q => ((raw .i64 R.n c.enc)[q]?.getD 0).toNat == G && true := ⟨_, rfl⟩
  have hcbw : ∀ G < nb, (raw .i64 nb.toUSize cb)[G]?.getD 0 = (cbN G).toUInt64 := fun G hG => by
    rw [hcbN]
    exact scatter_add_count hcb (colConst_plain hone).2 (fun q => ((raw .i64 R.n c.enc)[q]?.getD 0).toNat)
      (fun _ => true) (fun q _ => by simp) (fun q _ => UInt64.toNat_lt _)
      (fun q hq => by simp [colConst_raw hone, hq]) G (by omega)
  have hcbn : ∀ G, cbN G ≤ R.n.toNat := fun G => by
    rw [hcbN]; exact Nat.le_trans (List.countP_le_length) (by simp)
  have hsum : ((List.range nb).map cbN).sum = R.n.toNat := by
    rw [hcbN]
    refine (sum_countP_groups (fun q => ((raw .i64 R.n c.enc)[q]?.getD 0).toNat) (fun _ => true) _ nb).trans ?_
    rw [List.countP_eq_length.2 fun q hq => by simp [hcw q (List.mem_range.1 hq)], List.length_range]
  have hPw : ∀ G < nb, (raw .i64 nb.toUSize P)[G]?.getD 0 = ((List.range (G + 1)).map cbN).sum.toUInt64 :=
    fun G hG => colPrefix_add_sum (colPrefixN_prefix hP) cbN (fun G hG => hcbw G (by omega)) G (by omega)
  have hmono : ∀ a b, ((List.range a).map cbN).sum ≤ ((List.range (a + b)).map cbN).sum := fun a b => by
    rw [List.range_add, List.map_append, List.sum_append_nat]; omega
  -- `gk[t]` is the group of the sorted row of `R` row `pl[t]`
  have hgIp := kscatter_plain hgI hgn
  have hgI' : ∀ q < N.toNat, (raw .i64 N gI)[ps[q]?.getD 0]?.getD 0 = (raw .i64 N g)[q]?.getD 0 :=
    scatter_last_at hgI hgn (fun q => ps[q]?.getD 0) hpw hpsN (fun q hq q' hq' e => hpsi q hq q' hq' e)
  have hgkp : hasNul gk = false := by rw [kgather_plain hgk hgIp]; exact hasNul_wordsFoR _
  have hgkw : ∀ t < R.n.toNat, (raw .i64 R.n gk)[t]?.getD 0 = (raw .i64 N gI)[pl[t]?.getD 0]?.getD 0 := fun t ht => by
    rw [(kgather_word hgk hgIp t ht).2, hpkt t ht,
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hplt t ht; omega)]
  have hblk : ∀ j < nb, ∀ X L s' ix gL pL mk, wordAt nb.toUSize cb j = .ok L → wordAt nb.toUSize P j = .ok s' →
      shiftCol L.toUSize (s' - L).toUInt64 = .ok ix → kgather L.toUSize ix R.n gk = .ok gL →
      kgather L.toUSize ix R.n pk = .ok pL → colConst L.toUSize 1 = .ok mk →
      compExpand R S L.toUSize gL pL mk (N, p, g, f, K, cR, cS, w) = .ok X →
      ∃ V : Tab A C, V.canon = .ok X ∧ V.WF ∧ ∀ a d, V.Holds a d ↔ ∃ b, (∃ i : Fin R.n.toNat,
        (∃ t, ((List.range j).map cbN).sum ≤ t ∧ t < ((List.range j).map cbN).sum + cbN j ∧ pl[t]?.getD 0 = i.1) ∧
        R.key.row i = a ∧ R.val.row i = b) ∧ S.Holds b d := by
    intro j hj X L s' ix gL pL mk hL hs' hix hgL hpL hmk hX
    have hjs := hmono (j + 1) (nb - (j + 1))
    rw [show j + 1 + (nb - (j + 1)) = nb by omega, hsum] at hjs
    have hsj : ((List.range (j + 1)).map cbN).sum = ((List.range j).map cbN).sum + cbN j := by
      rw [List.range_succ, List.map_append, List.sum_append_nat]; simp
    have hLe : L = cbN j := (wordAt_word hL hcbp (by omega)).2 _ (by have := hcbn j; omega) (hcbw j hj)
    have hse : s' = ((List.range (j + 1)).map cbN).sum := (wordAt_word hs' hPp (by omega)).2 _ (by omega) (hPw j hj)
    subst hLe hse
    obtain ⟨s, hs⟩ : ∃ s, s = ((List.range j).map cbN).sum := ⟨_, rfl⟩
    rw [hsj, ← hs, Nat.add_sub_cancel] at hix
    rw [← hs]
    rw [hsj, ← hs] at hjs
    have hLU : (cbN j).toUSize.toNat = cbN j := USize.toNat_ofNat_of_lt' (by omega)
    have hixw : ∀ q < cbN j, ((raw .i64 (cbN j).toUSize ix)[q]?.getD 0).toNat = s + q := fun q hq => by
      rw [shiftCol_raw hix q (by omega), UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hrq : ∀ q < (cbN j).toUSize.toNat, ps.idxOf (pl[s + q]?.getD 0) < N.toNat ∧
        (raw .i64 (cbN j).toUSize gL)[q]?.getD 0 = (raw .i64 N g)[ps.idxOf (pl[s + q]?.getD 0)]?.getD 0 ∧
        (raw .i64 (cbN j).toUSize pL)[q]?.getD 0 = (raw .i64 N p)[ps.idxOf (pl[s + q]?.getD 0)]?.getD 0 :=
        fun q hq => by
      rw [hLU] at hq
      have ht : s + q < R.n.toNat := by omega
      obtain ⟨hr, hr'⟩ := hidx _ (hplt _ ht)
      refine ⟨hr, ?_, ?_⟩
      · rw [(kgather_word hgL hgkp q (by omega)).2, hixw q hq, hgkw _ ht]
        have := hgI' _ hr; rw [hr'] at this; exact this
      · rw [(kgather_word hpL hpkn q (by omega)).2, hixw q hq, hpkt _ ht, hpw _ hr, hr']
    have hinj : ∀ q < (cbN j).toUSize.toNat, ∀ q' < (cbN j).toUSize.toNat,
        ps.idxOf (pl[s + q]?.getD 0) = ps.idxOf (pl[s + q']?.getD 0) → q = q' := fun q hq q' hq' e => by
      rw [hLU] at hq hq'
      have e2 := congrArg (fun r => ps[r]?.getD 0) e
      rw [(hidx _ (hplt _ (by omega))).2, (hidx _ (hplt _ (by omega))).2] at e2
      have := hpli _ (by omega) _ (by omega) e2; omega
    have hcov : ∀ r < N.toNat, ((raw .i64 N p)[r]?.getD 0).toNat < R.n.toNat →
        (∃ t, s ≤ t ∧ t < s + cbN j ∧ pl[t]?.getD 0 = ((raw .i64 N p)[r]?.getD 0).toNat) →
        ∃ q < (cbN j).toUSize.toNat, ps.idxOf (pl[s + q]?.getD 0) = r := fun r hr hrn ⟨t, h1, h2, h3⟩ => by
      have hpr : ((raw .i64 N p)[r]?.getD 0).toNat = ps[r]?.getD 0 := by
        rw [hpw r hr, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hpsN r hr; omega)]
      rw [hpr] at hrn h3
      refine ⟨t - s, by omega, ?_⟩
      rw [show s + (t - s) = t by omega, h3]
      obtain ⟨h4, h5⟩ := hidx _ hrn
      exact hpsi _ h4 _ hr h5
    have hmkw : ∀ q < (cbN j).toUSize.toNat, (raw .i64 (cbN j).toUSize mk)[q]?.getD 0 =
        if ((raw .i64 (cbN j).toUSize pL)[q]?.getD 0).toNat < R.n.toNat ∧ (∃ t, s ≤ t ∧ t < s + cbN j ∧
          pl[t]?.getD 0 = ((raw .i64 (cbN j).toUSize pL)[q]?.getD 0).toNat) then 1 else 0 := fun q hq => by
      have hq' := hq; rw [hLU] at hq'
      have e : ((raw .i64 (cbN j).toUSize pL)[q]?.getD 0).toNat = pl[s + q]?.getD 0 := by
        rw [(kgather_word hpL hpkn q hq).2, hixw q hq', hpkt _ (by omega),
          UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := hplt (s + q) (by omega); omega)]
      rw [if_pos (by rw [e]; exact ⟨hplt _ (by omega), s + q, by omega, by omega, rfl⟩)]
      rw [colConst_raw hmk, hLU]; simp [hq']
    exact Tab.compExpand_canon hx (fun i => ∃ t, s ≤ t ∧ t < s + cbN j ∧ pl[t]?.getD 0 = i)
      (colConst_plain hmk).2 (by rw [kgather_plain hpL hpkn]; exact hasNul_wordsFoR _) _ hrq hinj hcov hmkw hX hR hS
  have hmem : ∀ X ∈ bs, ∃ j < nb, ∃ V : Tab A C, V.canon = .ok X ∧ V.WF ∧ ∀ a d, V.Holds a d ↔
      ∃ b, (∃ i : Fin R.n.toNat, (∃ t, ((List.range j).map cbN).sum ≤ t ∧
        t < ((List.range j).map cbN).sum + cbN j ∧ pl[t]?.getD 0 = i.1) ∧ R.key.row i = a ∧
        R.val.row i = b) ∧ S.Holds b d := fun X hX => by
    obtain ⟨j, hjn, hfx⟩ := (hin X hX).resolve_left List.not_mem_nil
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨L, hL, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨s', hs', hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨ix, hix, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨gL, hgL, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨pL, hpL, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨mk, hmk, hfx⟩ := hfx
    exact ⟨j, hjn, hblk j hjn X _ _ _ _ _ _ hL hs' hix hgL hpL hmk hfx⟩
  obtain ⟨hUw, hUH⟩ := concats_ok _ hU fun X hX => by
    obtain ⟨-, -, V, hV, hVw, -⟩ := hmem X hX
    exact canon_wf hV hVw
  refine ⟨U, h, hUw, fun a d => (hUH a d).trans ⟨fun ⟨X, hX, hXa⟩ => ?_, fun ⟨b, ⟨i, h1, h2⟩, hs⟩ => ?_⟩⟩
  · obtain ⟨j, -, V, hV, hVw, hVH⟩ := hmem X hX
    obtain ⟨b, ⟨i, -, h1, h2⟩, hs⟩ := (hVH a d).1 ((canon_holds hV hVw a d).1 hXa)
    exact ⟨b, ⟨i, h1, h2⟩, hs⟩
  · have ht := List.idxOf_lt_length_of_mem (hpl.mem_iff.2 (List.mem_range.2 i.2))
    rw [hpll] at ht
    obtain ⟨j, hjn, ht1, ht2⟩ := exists_group cbN nb (pl.idxOf i.1) (by rw [hsum]; exact ht)
    obtain ⟨X, hX, hfx⟩ := hall j hjn
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨L, hL, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨s', hs', hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨ix, hix, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨gL, hgL, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨pL, hpL, hfx⟩ := hfx
    rw [Except.bind_eq_ok'] at hfx; obtain ⟨mk, hmk, hfx⟩ := hfx
    obtain ⟨V, hV, hVw, hVH⟩ := hblk j hjn X _ _ _ _ _ _ hL hs' hix hgL hpL hmk hfx
    have hpi : pl[pl.idxOf i.1]?.getD 0 = i.1 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, List.getElem_idxOf]
    exact ⟨X, hX, (canon_holds hV hVw a d).2 ((hVH a d).2 ⟨b, ⟨i, ⟨_, ht1, ht2, hpi⟩, h1, h2⟩, hs⟩)⟩

theorem compFrom_wf {bound : Nat} {R : Tab A B} {S : Tab B C} {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc}
    {t : Tab A C} (h : compFrom bound R S x = .ok t) (hR : R.WF) (hS : S.WF) : t.WF := by
  simp only [Tab.compFrom, bind, Except.bind] at h
  okSplit
  all_goals first | exact compExpand_wf h hR hS | exact compBlocks_wf h hR hS

/-- **`R.compWith bound S` is `canon` of a table denoting `R ≫ S`**, at every `bound`; `Tab.comp` is `bound =
blockRows`. -/
theorem compFrom_canon {bound : Nat} {R : Tab A B} {S : Tab B C}
    {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc} {T : Tab A C} (hx : compGroups R S = .ok x)
    (h : compFrom bound R S x = .ok T) (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  simp only [compFrom, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨r, -, h⟩ := h
  split at h
  · rw [Except.bind_eq_ok'] at h; obtain ⟨mk, hmk, h⟩ := h
    exact compOne_canon (by simp only [compOne, bind, Except.bind, hx, hmk]; exact h) hR hS
  · rw [Except.bind_eq_ok'] at h; obtain ⟨es, hes, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨vk, pk⟩, hpk, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨nb, bid⟩, -, h⟩ := h; try dsimp only at h
    exact compBlocks_canon hx hes hpk h hR hS

/-- **`R.comp1 S` is `canon` of a table denoting `R ≫ S`** where it answers: row `t` pairs `R` row `iR[t]` with `S` row
`iS[t]`, whose middle values are equal (`raw_kjoin1`, `ValsB.row_of_codes`), and every meeting pair is a row
(`ValsB.codes_of_row`). -/
theorem comp1_canon {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : comp1 R S = .ok (some T)) (hR : R.WF)
    (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  simp only [comp1, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨N, hN, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨es, hes, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  rcases o with _ | ⟨k, iR, iS⟩
  · simp [pure, Except.pure] at h
  dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨X, hX, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y, hY, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨T', hT', h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
  have hNn := catRows_ok hN
  have hzw := Vals.concat_wf hNn hz hR.2 hS.1
  obtain ⟨⟨cs, hcs⟩, hnN, hk, hrow, -, hall⟩ := raw_kjoin1 ho
  have h64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hNU := N.toNat_lt_size
  have hkU : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  refine ⟨_, hT', ⟨Vals.gather_wf hX hR.1, Vals.gather_wf hY hS.2⟩, fun a c => ?_⟩
  have zR : ∀ i (hi : i < R.n.toNat), z.row ⟨i, by omega⟩ = R.val.row ⟨i, hi⟩ := fun i hi => by
    rw [ValsB.concat_row hNn R.val S.key hz hR.2 hS.1 _ (by split <;> trivial), dif_pos hi]
  have zS : ∀ j (hj : j < S.n.toNat), z.row ⟨R.n.toNat + j, by omega⟩ = S.key.row ⟨j, hj⟩ := fun j hj => by
    rw [ValsB.concat_row hNn R.val S.key hz hR.2 hS.1 _ (by split <;> trivial), dif_neg (by simp)]
    simp only [Nat.add_sub_cancel_left]
  unfold Tab.Holds
  constructor
  · rintro ⟨t, ha, hc⟩
    obtain ⟨i, j, hi, hj, wR, wS, e⟩ := hrow t.1 (by have := t.2; dsimp only at this; omega)
    obtain ⟨⟨i', hi'n⟩, hi', hXi⟩ := ValsB.gather_row R.key hX t
    obtain ⟨⟨j', hj'n⟩, hj', hYj⟩ := ValsB.gather_row S.val hY t
    rw [wR, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hi'
    rw [wS, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hj'
    dsimp only at hi' hj'; subst hi' hj'
    have ez := ValsB.row_of_codes z _ hzw hes hcs ⟨i, by omega⟩ ⟨R.n.toNat + j, by omega⟩ trivial trivial e
    refine ⟨R.val.row ⟨i, hi'n⟩, ⟨⟨i, hi'n⟩, hXi.symm.trans ha, rfl⟩, ⟨⟨j, hj'n⟩, ?_, hYj.symm.trans hc⟩⟩
    rw [← zS j hj'n, ← zR i hi'n]; exact ez.symm
  · rintro ⟨b, ⟨i, hia, hib⟩, ⟨j, hjb, hjc⟩⟩
    have e := ValsB.codes_of_row z _ hzw hes hcs ⟨i.1, by omega⟩ ⟨R.n.toNat + j.1, by omega⟩ trivial trivial
      (by rw [zR i.1 i.2, zS j.1 j.2]; exact hib.trans hjb.symm)
    obtain ⟨t, ht, wR, wS⟩ := hall i.1 i.2 j.1 (by omega) e
    have htk : t < k.toUSize.toNat := by omega
    obtain ⟨⟨i', hi'n⟩, hi', hXi⟩ := ValsB.gather_row R.key hX ⟨t, htk⟩
    obtain ⟨⟨j', hj'n⟩, hj', hYj⟩ := ValsB.gather_row S.val hY ⟨t, htk⟩
    rw [wR, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hi'
    rw [wS, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hj'
    dsimp only at hi' hj'; subst hi' hj'
    exact ⟨⟨t, htk⟩, hXi.trans hia, hYj.trans hjc⟩

theorem comp_canon {bound : Nat} {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : compWith bound R S = .ok T)
    (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  unfold compWith at h
  simp only [bind] at h; rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  rcases o with _ | T'
  · dsimp only at h
    split at h
    · exact compOne_canon h hR hS
    · rw [Except.bind_eq_ok'] at h; obtain ⟨x, hx, h⟩ := h
      exact compFrom_canon hx h hR hS
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact comp1_canon ho hR hS

/-- **`R ≫ S` keeps `Tab.WF`**: it is `canon` of a well-formed table (`comp_canon`). -/
theorem comp_wf {R : Tab A B} {S : Tab B C} {t : Tab A C} (h : R.comp S = .ok t) (hR : R.WF) (hS : S.WF) :
    t.WF := by
  obtain ⟨U, hU, hUw, -⟩ := comp_canon h hR hS; exact canon_wf hU hUw

/-- **`R.comp S` denotes `R ≫ S`** (`Rep.rep_comp`'s statement, pointwise). -/
theorem comp_holds {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : R.comp S = .ok T) (hR : R.WF) (hS : S.WF)
    (a : A.El) (c : C.El) :
    T.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  obtain ⟨U, hU, hUw, hH⟩ := comp_canon h hR hS; rw [canon_holds hU hUw]; exact hH a c

/-- **`R.conv` denotes `R°`** (`Rep.rep_conv`'s statement, pointwise). -/
theorem conv_holds {R : Tab A B} {S : Tab B A} (h : R.conv = .ok S) (hR : R.WF) (b : B.El) (a : A.El) :
    S.Holds b a ↔ R.Holds a b := by
  obtain rfl := Except.ok.inj h; exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩

end Tab

/-! ## Checks on `foR` tables -/



end Rel
