module


public import Rel.KernelSpec.KJoin1 public import Rel.RepTabCompBase

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of `Tab.comp`'s blocks and the whole (`Rel/Run/Comp.lean`), after `Tab.pack` (`Rel/RepPack.lean`). -/

namespace Rel
open  Rel.Kernel Rel.Verify Enc

namespace Tab
variable {A B C : Obj}

/-! ### Words: span bounds, cells and raw equality (`compHit`, `pullHit`) -/

/-- **A two-source `kscan` fold lies below every cell** (each through the chain `pre`, read as `f`) for an order
`le` the step keeps below both operands. -/
theorem kscan_fold_le {op : Op} {s : QAtomicType} (hn : op ≠ .null) {le : UInt64 → UInt64 → Prop}
    (htr : ∀ a b c, le a b → le b c → le a c) (hop : ∀ a x v, op.eval a x = .ok v → le v a ∧ le v x)
    {pre : List (Op × UInt64)} {f : UInt64 → UInt64} (hf : ∀ a, chain pre a = .ok (f a))
    {m : USize} {x z : Enc} {r : Enc × Option UInt64} (hz : colConst m 0 = .ok z) (hN : hasNul x = false)
    (hs : kscanStream op [(m, x), (m, x)] pre [] = false)
    (h : kscan op false s .i64 m (some z) [(m, x), (m, x)] pre [] = .ok r) :
    ∀ j < m.toNat, le (r.2.getD 0) (f ((Enc.raw s m x)[j]?.getD 0)) := by
  obtain ⟨g, hg, -, c', cs', ⟨e₀, es₀, ws', -, hm, hcs⟩, out₀, out, hos, hp, -, hv, hrow⟩ :=
    raw_kscanChain op false s .i64 8 rfl m (some z) [(m, x), (m, x)] pre [] r
      hs (Or.inr (by simp [hN])) h
  obtain ⟨rfl, -⟩ := rawAll_ok (show rawAll .u1 m z = .ok g from hg)
  rw [ite_eq_right_iff.mpr (fun h => absurd h hn)] at hcs; cases hcs
  obtain ⟨hl, hP⟩ := mapM_chain (es := [x, x]) hm
  obtain ⟨c1, rfl⟩ : ∃ c1, cs' = [c1] := by
    match cs', hl with
    | [c1], _ => exact ⟨c1, rfl⟩
  have hw : ∀ a, (x, a) ∈ [x, x].zip [c', c1] → ∀ i < m.toNat, a[i]?.getD 0 = f ((Enc.raw s m x)[i]?.getD 0) :=
    fun a hm i hi => Except.ok.inj (((hP _ hm).2.2 i hi).symm.trans (hf _))
  rw [chainAll_nil] at hp; cases hp
  have hstep : ∀ i < m.toNat, op.eval (if 0 < i then out₀[i - 1]?.getD 0 else f ((Enc.raw s m x)[i]?.getD 0))
      (f ((Enc.raw s m x)[i]?.getD 0)) = .ok (out₀[i]?.getD 0) := by
    intro i hi
    have e := hrow i (by omega)
    simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons, List.foldlM_nil,
      bind_pure, colConst_zero hz i hi, and_true, hw c' (by simp) i hi, hw c1 (by simp) i hi] at e
    rw [Array.getElem?_eq_getElem (xs := out₀) (i := i) (by omega), Option.getD_some]; exact e
  have claim : ∀ i < m.toNat, ∀ j ≤ i, le (out₀[i]?.getD 0) (f ((Enc.raw s m x)[j]?.getD 0)) := by
    intro i
    induction i with
    | zero =>
      intro hi j hj
      have e := hstep 0 hi; simp only [Nat.lt_irrefl, ↓reduceIte] at e
      rw [show j = 0 by omega]; exact (hop _ _ _ e).2
    | succ i ih =>
      intro hi j hj
      have e := hstep (i + 1) hi; simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at e
      rcases Nat.le_succ_iff.mp hj with hj | rfl
      · exact htr _ _ _ (hop _ _ _ e).1 (ih (by omega) j hj)
      · exact (hop _ _ _ e).2
  intro j hj
  rw [hv, Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some, Option.getD_some, show (QAtomicType.i64 = .u1) = False from by decide, ↓reduceIte,
    Nat.reduceMul, ofNat_toNat_mod64]
  have := claim (out₀.size - 1) (by omega) j (by omega)
  rwa [Array.getElem?_eq_getElem (by omega), Option.getD_some] at this

/-- `toInt64` read as a natural number shifted by `2^64` when the top bit is set. -/
theorem ti (x : UInt64) :
    x.toInt64.toInt = if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
  rw [Int64.toInt, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond]; rfl

/-- `UInt64` subtraction as natural numbers modulo `2^64`. -/
theorem tn (a b : UInt64) : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
  rw [UInt64.toNat_sub, Nat.add_comm]

/-- **`colSpan` brackets every cell**: `lo ≤ x[j] ≤ hi`, signed, on the words at `t` through the chain `pre`, read as
`f`. -/
theorem colSpan_bound {t : QAtomicType} {pre : List (Op × UInt64)} {f : UInt64 → UInt64}
    (hf : ∀ a, chain pre a = .ok (f a)) {m : USize} {x : Enc} {lo hi : UInt64} (h : colSpan t pre m x = .ok (lo, hi))
    (hN : hasNul x = false) : ∀ j < m.toNat, lo.toInt64 ≤ (f ((Enc.raw t m x)[j]?.getD 0)).toInt64 ∧
      (f ((Enc.raw t m x)[j]?.getD 0)).toInt64 ≤ hi.toInt64 := by
  unfold colSpan at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i z hz
  split at h; · cases h
  rename_i r1 h1
  split at h; · cases h
  rename_i r2 h2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have hF : ∀ p ∈ [(m, x), (m, x)], hasNul p.2 = false := by simp [hN]
  obtain ⟨s1, e1⟩ := kscan_ends_ok h1
  obtain ⟨s2, e2⟩ := kscan_ends_ok h2
  rw [(kscan_ends rfl rfl (.inr hF) e1 h1).1, (kscan_ends rfl rfl (.inr hF) e2 h2).1]
  intro j hj
  refine ⟨kscan_fold_le (le := fun a b => a.toInt64 ≤ b.toInt64) (by decide) (fun _ _ _ => Int64.le_trans)
    (fun a x v e => ?_) hf hz hN rfl e1 j hj, kscan_fold_le (le := fun a b => b.toInt64 ≤ a.toInt64)
    (by decide) (fun _ _ _ h h' => Int64.le_trans h' h) (fun a x v e => ?_) hf hz hN rfl e2 j hj⟩ <;>
  · simp only [Op.eval, Op.i, Except.ok.injEq] at e; subst e
    by_cases hc : x.toInt64 < a.toInt64 <;> by_cases hc' : a.toInt64 < x.toInt64 <;>
      simp only [hc, hc', ↓reduceIte] <;> simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt] at * <;> omega

/-- **A word within the signed span `[lo, hi]` lies in its cells**: `b - lo` is below `hi - lo + 1`, that not wrapped to 0. -/
theorem span_cell {lo hi b : UInt64} (h0 : hi - lo + 1 ≠ 0) (h1 : lo.toInt64 ≤ b.toInt64) (h2 : b.toInt64 ≤ hi.toInt64) :
    (b - lo).toNat < (hi - lo + 1).toNat := by
  rw [Int64.le_iff_toInt_le, ti, ti] at h1 h2
  have := UInt64.toNat_lt_size lo; have := UInt64.toNat_lt_size b; have := UInt64.toNat_lt_size hi
  rw [ne_eq, ← UInt64.toNat_inj] at h0
  simp only [UInt64.toNat_add, tn, UInt64.toNat_one, UInt64.size, UInt64.toNat_zero] at *
  split at h1 <;> split at h1 <;> split at h2 <;> omega

/-- **`pullHit`'s two cell maps meet exactly on equal values**: a key `k` within the span lands on `(1 - lo) + k`,
the value `v` on `1 + min_u(v - lo, s)` (unsigned min by a `2^63` shift), and the two agree iff `k = v`. -/
theorem cell_eq (lo s k v : UInt64) (hk : (k - lo).toNat < s.toNat) :
    (1 - lo) + k = 0x8000000000000001 + (if ((0x8000000000000000 - lo) + v).toInt64 < (0x8000000000000000 + s).toInt64
      then (0x8000000000000000 - lo) + v else 0x8000000000000000 + s) ↔ k = v := by
  have := UInt64.toNat_lt_size lo; have := UInt64.toNat_lt_size s; have := UInt64.toNat_lt_size k
  have := UInt64.toNat_lt_size v
  split <;> rename_i hc <;> rw [Int64.lt_iff_toInt_lt, ti, ti] at hc <;> rw [← UInt64.toNat_inj, ← UInt64.toNat_inj] <;>
    simp only [UInt64.toNat_add, tn, UInt64.size, UInt64.toNat_ofNat] at * <;>
    split at hc <;> split at hc <;> omega

/-- The last index below `m` where `P` holds, given one. -/
theorem exists_last {P : Nat → Prop} :
    ∀ {m k : Nat}, k < m → P k → ∃ k', k' < m ∧ P k' ∧ ∀ k'', k' < k'' → k'' < m → ¬ P k''
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk, hp => by
    by_cases hm : P m
    · exact ⟨m, by omega, hm, fun k'' a b => absurd b (by omega)⟩
    · obtain ⟨k', h1, h2, h3⟩ := exists_last (m := m) (show k < m by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl; · exact h
        · exact absurd hp hm) hp
      refine ⟨k', by omega, h2, fun k'' a b => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp b with b | rfl
      · exact h3 k'' a b
      · exact hm

/-- Row `i` of an `Arr` of a `w`-byte atom: its element is the atom of its `i64` word `a` (`Arr.get_raw_atom`), and its
word at `t` is `a` cut to `t`'s bits (`Enc.raw`). -/
theorem raw_at {t : QAtomicType} {w : Nat} (hw : t.width = some w) {n : USize} (x : Arr t n)
    (i : Fin n.toNat) : ∃ a, (t = .u1 → a < 2) ∧
      x.get i = (Dep.Carrier.of? t (Column.atomOfBits t a (QAtomicType.ne_general_of_width hw))).getD default ∧
      (Enc.raw t n x.enc)[i.1]?.getD 0 = UInt64.ofNat (a.toNat % 2 ^ (if t = .u1 then 1 else 8 * w)) := by
  obtain ⟨a, ha, hu, e⟩ := Arr.get_raw_atom x (QAtomicType.ne_general_of_width hw) i
  refine ⟨a, hu, e, ?_⟩
  have hx := x.wf
  cases hc : x.enc with
  | foR M P =>
    rw [hc, raw_foR .i64 8 rfl (by decide)] at ha
    simp only [Array.getElem?_map, Array.getElem?_range, i.2, if_true, Option.map_some, Option.some.injEq,
      Nat.reduceMul, ofNat_toNat_mod64] at ha
    subst ha
    by_cases h1 : t = .u1
    · subst h1; simp [Enc.raw, i.2]
    · rw [raw_foR t w hw h1]; simp [i.2, h1]
  | pos =>
    rw [hc] at hx ha
    cases t <;> simp only [Enc.WF] at hx
    cases hw
    simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, i.2, if_true, Option.map_some,
      Option.some.injEq] at ha
    subst ha; simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, i.2, if_true, Option.map_some,
      Option.getD_some]
    exact UInt64.toNat_inj.1 (by simp)

/-- **Equal elements iff equal words at their type**: two `Arr`s of one atom hold one element at `i` and `j` exactly
where their `Enc.raw t` words there agree (the atom reads only the low bits, `atomOfBits_mod`, and determines them,
`mod_of_atomOfBits`; a `u1` word is `0` or `1`). -/
theorem get_eq_iff {t : QAtomicType} {n m : USize} (x : Arr t n) (y : Arr t m) (i : Fin n.toNat) (j : Fin m.toNat) :
    x.get i = y.get j ↔ (Enc.raw t n x.enc)[i.1]?.getD 0 = (Enc.raw t m y.enc)[j.1]?.getD 0 := by
  have hg : t ≠ .general := by
    rintro rfl; have hw := x.wf
    cases hc : x.enc <;> rw [hc] at hw <;> simp [Enc.WF, QAtomicType.width] at hw
  obtain ⟨w, hw⟩ : ∃ w, t.width = some w := by cases t <;> first | exact absurd rfl hg | exact ⟨_, rfl⟩
  obtain ⟨a, hua, ea, ra⟩ := raw_at hw x i
  obtain ⟨b, hub, eb, rb⟩ := raw_at hw y j
  rw [ea, eb, ra, rb]
  have hof : (Dep.Carrier.of? t (Column.atomOfBits t a (QAtomicType.ne_general_of_width hw))).getD default =
      (Dep.Carrier.of? t (Column.atomOfBits t b (QAtomicType.ne_general_of_width hw))).getD default ↔
      Column.atomOfBits t a (QAtomicType.ne_general_of_width hw) =
        Column.atomOfBits t b (QAtomicType.ne_general_of_width hw) := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    cases t <;> first | exact absurd rfl hg | simp_all [Column.atomOfBits, Dep.Carrier.of?, UInt64.toNat_inj]
  rw [hof]
  by_cases h1 : t = .u1
  · subst h1
    simp only [QAtomicType.width, Option.some.injEq] at hw; subst hw
    have h01 : ∀ c : UInt64, c < 2 → c = 0 ∨ c = 1 := fun c hc => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (UInt64.lt_iff_toNat_lt.1 hc) with h | h
      · exact .inl (UInt64.toNat_inj.1 (by simp at h ⊢; omega))
      · exact .inr (UInt64.toNat_inj.1 (by simp [h]))
    rcases h01 a (hua rfl) with rfl | rfl <;> rcases h01 b (hub rfl) with rfl | rfl <;> simp [Column.atomOfBits]
  · simp only [h1, if_false]
    constructor
    · intro h; rw [mod_of_atomOfBits hw h1 h]
    · intro h; rw [← atomOfBits_mod hw h1 a, ← atomOfBits_mod hw h1 b, h]

/-- `UInt64`s with one `Int64` value are one. -/
theorem ti_inj {p q : UInt64} (h : p.toInt64.toInt = q.toInt64.toInt) : p = q := by
  rw [ti, ti] at h
  have := UInt64.toNat_lt_size p; have := UInt64.toNat_lt_size q
  apply UInt64.toNat_inj.1
  simp only [UInt64.size] at *
  split at h <;> split at h <;> omega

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

/-- **`R.compHit S` is `canon` of a table denoting `R ≫ S`** where it answers. -/
theorem compHit_canon {s : QAtomicType} {R : Tab A (.atom s)} {S : Tab (.atom s) C} {T : Tab A C}
    (h : compHit R S = .ok (some T)) (hR : R.WF) (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  unfold compHit at h
  simp only [bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · -- `S` keyed by its positions: `R` row `i` meets `S` row `R.val[i]` where that is below `S.n`
    rename_i hpos
    obtain ⟨hp, hn63⟩ := hpos
    have henc : S.key.enc = .pos := by
      cases he : S.key.enc with
      | pos => rfl
      | foR _ _ => rw [he] at hp; simp [Enc.isPos] at hp
    -- `Arr.enc`, the form `Arr.wf` and `get_eq_iff` read
    have henc' : Arr.enc S.key = .pos := henc
    have hs : s = .i64 := by
      have hw := S.key.wf; rw [henc'] at hw; cases s <;> first | rfl | simp [Enc.WF] at hw
    subst hs
    split at h; · cases h
    rename_i bits hbits
    split at h; · cases h
    rename_i MS hMS
    obtain ⟨M, sel⟩ := MS
    dsimp only at h
    split at h; · cases h
    rename_i iS hiS
    split at h; · cases h
    rename_i X hX
    split at h; · cases h
    rename_i Y hY
    split at h; · cases h
    rename_i T' hT'
    cases h
    refine ⟨_, hT', ⟨Vals.gather_wf hX hR.1, Vals.gather_wf hY hS.2⟩, fun a c => ?_⟩
    have h64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
    have hSn := S.n.toNat_lt_size
    have hjn : ∀ j : Fin S.n.toNat, j.1.toUInt64.toNat = j.1 := fun j => by
      have := j.2; simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hrow : ∀ (k : Fin S.n.toNat) (i : Fin R.n.toNat),
        S.key.row k = R.val.row i ↔ (Enc.raw .i64 R.n R.val.enc)[i.1]?.getD 0 = k.1.toUInt64 := fun k i =>
      (get_eq_iff S.key R.val k i).trans (by rw [henc']; simp [Enc.raw, k.2]; exact eq_comm)
    have hlt : ∀ v : UInt64, (0x8000000000000000 + v).toInt64 < (0x8000000000000000 + S.n.toUInt64).toInt64 ↔
        v.toNat < S.n.toNat := fun v => by
      have := UInt64.toNat_lt_size v
      rw [Int64.lt_iff_toInt_lt, ti, ti]
      simp only [UInt64.toNat_add, USize.toNat_toUInt64, UInt64.size, UInt64.toNat_ofNat] at *
      split <;> split <;> constructor <;> intro <;> omega
    have hbit : ∀ i < R.n.toNat, (Enc.raw .i64 R.n bits)[i]?.getD 0 =
        if ((Enc.raw .i64 R.n R.val.enc)[i]?.getD 0).toNat < S.n.toNat then 1 else 0 := by
      intro i hi'
      obtain ⟨w, hw, ho⟩ := colMap_first_chain hbits i hi'
      simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, Op.i, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hw
      simp only [ho, Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1), ← hw, Op.w, hlt,
        decide_eq_true_eq]
    have hb : ∀ i < R.n.toNat, (Enc.raw .i64 R.n bits)[i]?.getD 0 < 2 := fun i hi' => by
      rw [hbit i hi']; split <;> decide
    obtain ⟨hsels, -, -, -⟩ := raw_kgather _ _ _ _ _ hiS
    have hiS1 : ∀ m < M.toNat, (Enc.raw .i64 M iS)[m]?.getD 0 =
        (Enc.raw .i64 R.n R.val.enc)[((Enc.raw .i64 M sel)[m]?.getD 0).toNat]?.getD 0 := by
      intro m hm
      rw [kgather_plain hiS R.val.plain, (wordsFoR_closed _ (by simp [hsels])).2.1]
      simp [Array.getElem?_eq_getElem (show m < (Enc.raw .i64 M sel).size by omega)]
    unfold Tab.Holds
    constructor
    · rintro ⟨⟨m, hm⟩, ha, hc⟩
      obtain ⟨i, hsi, hXi⟩ := ValsB.gather_row R.key hX ⟨m, hm⟩
      obtain ⟨k, hsk, hYk⟩ := ValsB.gather_row S.val hY ⟨m, hm⟩
      refine ⟨R.val.row i, ⟨i, hXi.symm.trans ha, rfl⟩, ⟨k, (hrow k i).2 ?_, hYk.symm.trans hc⟩⟩
      rw [← hsi, ← hiS1 m hm]
      exact UInt64.toNat_inj.1 (by rw [hsk, hjn])
    · rintro ⟨b, ⟨i, hia, hib⟩, ⟨j, hjb, hjc⟩⟩
      have hv := (hrow j i).1 (hjb.trans hib.symm)
      have hnz : (Enc.raw .i64 R.n bits)[i.1]?.getD 0 ≠ 0 := by
        rw [hbit i i.2, hv, hjn, if_pos j.2]; decide
      obtain ⟨m, hm, hsm⟩ := (whereCol_mem hMS hb i.1).2 ⟨i.2, hnz⟩
      obtain ⟨i', hsi', hXi⟩ := ValsB.gather_row R.key hX ⟨m, hm⟩
      obtain ⟨k, hsk, hYk⟩ := ValsB.gather_row S.val hY ⟨m, hm⟩
      have ei : i' = i := Fin.ext (hsi'.symm.trans hsm)
      subst ei
      have e : k = j := Fin.ext (by rw [← hsk, hiS1 m hm, hsm, hv, hjn])
      subst e
      exact ⟨⟨m, hm⟩, hXi.trans hia, hYk.trans hjc⟩
  split at h; · cases h
  rename_i sp hsp
  obtain ⟨lo, hi⟩ := sp
  dsimp only at h
  split at h; swap; · simp [pure, Except.pure] at h
  rename_i hfit
  split at h; · cases h
  rename_i ix hix
  split at h; · cases h
  rename_i js hjs
  split at h; · cases h
  rename_i bm hbm
  split at h; · cases h
  rename_i back hback
  split at h; · cases h
  rename_i dif hdif
  split at h; · cases h
  rename_i dd hdd
  obtain ⟨dlo, dhi⟩ := dd
  dsimp only at h
  split at h; swap; · simp [pure, Except.pure] at h
  rename_i hd0
  obtain ⟨rfl, rfl⟩ := hd0
  split at h; · cases h
  rename_i cv hcv
  split at h; · cases h
  rename_i hit hhit
  split at h; · cases h
  rename_i bits hbits
  split at h; · cases h
  rename_i MS hMS
  obtain ⟨M, sel⟩ := MS
  dsimp only at h
  split at h; · cases h
  rename_i g hg
  split at h; · cases h
  rename_i iS hiS
  split at h; · cases h
  rename_i X hX
  split at h; · cases h
  rename_i Y hY
  split at h; · cases h
  rename_i T' hT'
  cases h
  refine ⟨_, hT', ⟨Vals.gather_wf hX hR.1, Vals.gather_wf hY hS.2⟩, fun a c => ?_⟩
  have h64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hSn := S.n.toNat_lt_size
  have hQ : hasNul S.key.enc = false := S.key.plain
  have hk : ∀ j < S.n.toNat, ((Enc.raw s S.n S.key.enc)[j]?.getD 0 - lo).toNat < (hi - lo + 1).toNat := fun j hj =>
    span_cell hfit.1.1 (colSpan_bound (f := id) (fun _ => rfl) hsp hQ j hj).1
      (colSpan_bound (f := id) (fun _ => rfl) hsp hQ j hj).2
  have hI : ∀ j < S.n.toNat, (Enc.raw .i64 S.n ix)[j]?.getD 0 = (1 - lo) + (Enc.raw s S.n S.key.enc)[j]?.getD 0 := by
    intro j hj
    obtain ⟨x, y, v, w, hx, -, hv, hw, hr⟩ := (colMap_chain hix (by simp [kscanStream])).2.2.2 j hj
    cases hx; cases hv
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hw
    simp [hr, hw]
  have hV : ∀ i < R.n.toNat, (Enc.raw .i64 R.n cv)[i]?.getD 0 = 0x8000000000000001 +
      (if ((0x8000000000000000 - lo) + (Enc.raw s R.n R.val.enc)[i]?.getD 0).toInt64 <
          (0x8000000000000000 + (hi - lo + 1)).toInt64
       then (0x8000000000000000 - lo) + (Enc.raw s R.n R.val.enc)[i]?.getD 0
       else 0x8000000000000000 + (hi - lo + 1)) := by
    intro i hi'
    obtain ⟨x, y, v, w, hx, -, hv, hw, hr⟩ := (colMap_chain hcv (by simp [kscanStream])).2.2.2 i hi'
    cases hx; cases hv
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, Op.i, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hw
    simp [hr, ← hw]
  have hJ := shiftCol_raw hjs
  have hjsP : hasNul js = false := (colMap_closed (h := hjs) (by simp [kscanStream])).2.2
  have hbmP := kscatter_plain hbm hjsP
  obtain ⟨hixs, -, hsb⟩ := kscatter_words hbm hjsP
  obtain ⟨-, hfix, -⟩ := (scatterWords_spec _ _ _ _).2 _ hsb
  obtain ⟨-, -, -, hdr⟩ := colMap_raw hdif
  have hdifP : hasNul dif = false := (colMap_closed (h := hdif) (by simp [kscanStream])).2.2
  have hbk : ∀ j < S.n.toNat, (Enc.raw .i64 S.n back)[j]?.getD 0 =
      (Enc.raw .i64 ((hi - lo + 1).toNat + 2).toUSize bm)[ixAt (Enc.raw .i64 S.n ix) j]?.getD 0 := by
    intro j hj
    rw [kgather_plain hback hbmP, (wordsFoR_closed _ (by simp [hixs])).2.1]
    simp [Array.getElem?_eq_getElem (show j < (Enc.raw .i64 S.n ix).size by omega), ixAt]
  -- every key reads its own row back (the span of back - js is 0), so no two keys share a cell
  have hown : ∀ j < S.n.toNat, (Enc.raw .i64 ((hi - lo + 1).toNat + 2).toUSize bm)[ixAt (Enc.raw .i64 S.n ix) j]?.getD 0
      = j.toUInt64 + 1 := by
    intro j hj
    obtain ⟨h1, h2⟩ := colSpan_bound (f := id) (fun _ => rfl) hdd hdifP j hj
    have e := hdr j hj
    simp only [Op.eval, Except.ok.injEq, id] at e h1 h2
    have h0 : (Enc.raw .i64 S.n dif)[j]?.getD 0 = 0 := ti_inj (congrArg Int64.toInt (le_antisymm h2 h1))
    rw [← hbk j hj, ← hJ j hj]
    rw [← UInt64.sub_add_cancel ((Enc.raw .i64 S.n back)[j]?.getD 0) ((Enc.raw .i64 S.n js)[j]?.getD 0), e.trans h0,
      UInt64.zero_add]
  have hinj : ∀ j < S.n.toNat, ∀ k < S.n.toNat, ixAt (Enc.raw .i64 S.n ix) k = ixAt (Enc.raw .i64 S.n ix) j → k = j := by
    intro j hj k hk e
    have e2 := congrArg UInt64.toNat ((UInt64.add_left_inj 1).mp ((hown k hk).symm.trans (e ▸ hown j hj)))
    simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at e2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
    exact e2
  obtain ⟨-, -, hcl, -⟩ := raw_kgather _ _ _ _ _ hhit
  have hH : ∀ i < R.n.toNat, (Enc.raw .i64 R.n hit)[i]?.getD 0 =
      (Enc.raw .i64 ((hi - lo + 1).toNat + 2).toUSize bm)[((Enc.raw .i64 R.n cv)[i]?.getD 0).toNat]?.getD 0 := by
    intro i hi'
    obtain ⟨hcs, -, -, -⟩ := raw_kgather _ _ _ _ _ hhit
    rw [kgather_plain hhit hbmP, (wordsFoR_closed _ (by simp [hcs])).2.1]
    simp [Array.getElem?_eq_getElem (show i < (Enc.raw .i64 R.n cv).size by omega)]
  have hM : ∀ i : Fin R.n.toNat, ((Enc.raw .i64 R.n hit)[i.1]?.getD 0 = 0 ∧ ∀ k : Fin S.n.toNat, S.key.row k ≠ R.val.row i) ∨
      ∃ k : Fin S.n.toNat, (Enc.raw .i64 R.n hit)[i.1]?.getD 0 = k.1.toUInt64 + 1 ∧ S.key.row k = R.val.row i := by
    intro i
    have hp := hcl i.1 i.2
    have heq : ∀ k : Fin S.n.toNat, ixAt (Enc.raw .i64 S.n ix) k = ((Enc.raw .i64 R.n cv)[i.1]?.getD 0).toNat ↔
        S.key.row k = R.val.row i := by
      intro k
      rw [ixAt, UInt64.toNat_inj, hI k k.2, hV i i.2, cell_eq _ _ _ _ (hk k k.2)]
      exact (get_eq_iff S.key R.val k i).symm
    rw [hH i i.2]
    by_cases hex : ∃ k : Fin S.n.toNat, S.key.row k = R.val.row i
    · obtain ⟨k, hk'⟩ := hex
      right; refine ⟨k, ?_, hk'⟩
      rw [← (heq k).2 hk']; exact hown k k.2
    · left
      refine ⟨?_, fun k e => hex ⟨k, e⟩⟩
      rw [hfix _ hp fun k hk e => hex ⟨⟨k, by omega⟩, (heq ⟨k, by omega⟩).1 e⟩]; rfl
  obtain ⟨-, hbr⟩ := colMap_post hbits
  have hbit : ∀ i < R.n.toNat, (Enc.raw .i64 R.n bits)[i]?.getD 0 = if (Enc.raw .i64 R.n hit)[i]?.getD 0 = 0 then 0 else 1 := by
    intro i hi'
    have e := hbr i hi'
    simp only [Op.eval, Except.ok.injEq] at e
    rw [← e]; by_cases hz : (Enc.raw .i64 R.n hit)[i]?.getD 0 = 0
    · simp [hz, Op.w]
    · simp [hz, Ne.symm hz, Op.w]
  have hb : ∀ i < R.n.toNat, (Enc.raw .i64 R.n bits)[i]?.getD 0 < 2 := fun i hi' => by
    rw [hbit i hi']; split <;> decide
  have hitP : hasNul hit = false := by rw [kgather_plain hhit hbmP]; exact hasNul_wordsFoR _
  obtain ⟨hsels, -, -, -⟩ := raw_kgather _ _ _ _ _ hg
  obtain ⟨-, hiSr⟩ := colMap_post hiS
  have hiS1 : ∀ m < M.toNat, ∀ i : Fin R.n.toNat, ((Enc.raw .i64 M sel)[m]?.getD 0).toNat = i.1 →
      (Enc.raw .i64 M iS)[m]?.getD 0 = (Enc.raw .i64 R.n hit)[i.1]?.getD 0 - 1 := by
    intro m hm i e
    have e1 := hiSr m hm
    simp only [Op.eval, Except.ok.injEq] at e1
    rw [← e1, neg_add_word, kgather_plain hg hitP, (wordsFoR_closed _ (by simp [hsels])).2.1]
    rw [← e]; simp [Array.getElem?_eq_getElem (show m < (Enc.raw .i64 M sel).size by omega)]
  have hk1 : ∀ k : Fin S.n.toNat, (k.1.toUInt64 + 1 - 1).toNat = k.1 := fun k => by
    have := k.2
    simp only [UInt64.add_sub_cancel, Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold Tab.Holds
  constructor
  · rintro ⟨⟨m, hm⟩, ha, hc⟩
    obtain ⟨i, hsi, hXi⟩ := ValsB.gather_row R.key hX ⟨m, hm⟩
    obtain ⟨k, hsk, hYk⟩ := ValsB.gather_row S.val hY ⟨m, hm⟩
    have hin := ((whereCol_mem hMS hb i.1).1 ⟨m, hm, hsi⟩).2
    rw [hbit i i.2] at hin
    rcases hM i with ⟨h0, -⟩ | ⟨k', hk', hrow⟩
    · simp [h0] at hin
    have e : k = k' := Fin.ext (by rw [← hsk, hiS1 m hm i hsi, hk', hk1])
    subst e
    exact ⟨R.val.row i, ⟨i, hXi.symm.trans ha, rfl⟩, ⟨k, hrow, hYk.symm.trans hc⟩⟩
  · rintro ⟨b, ⟨i, hia, hib⟩, ⟨j, hjb, hjc⟩⟩
    rcases hM i with ⟨-, hno⟩ | ⟨k', hk', hrow⟩
    · exact absurd (hjb.trans hib.symm) (hno j)
    have ekj : k' = j := Fin.ext (hinj j.1 j.2 k'.1 k'.2 (by
      simp only [ixAt]
      rw [hI _ k'.2, hI _ j.2, (get_eq_iff S.key S.key k' j).1 (hrow.trans (hib.trans hjb.symm))]))
    subst ekj
    have hnz : (Enc.raw .i64 R.n bits)[i.1]?.getD 0 ≠ 0 := by
      rw [hbit i i.2, hk']; split
      · rename_i e0; have := congrArg UInt64.toNat e0
        simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat', UInt64.toNat_one, UInt64.toNat_zero] at this
        have := k'.2
        omega
      · decide
    obtain ⟨m, hm, hsm⟩ := (whereCol_mem hMS hb i.1).2 ⟨i.2, hnz⟩
    obtain ⟨i', hsi', hXi⟩ := ValsB.gather_row R.key hX ⟨m, hm⟩
    obtain ⟨k, hsk, hYk⟩ := ValsB.gather_row S.val hY ⟨m, hm⟩
    have ei : i' = i := Fin.ext (hsi'.symm.trans hsm)
    subst ei
    have e : k = k' := Fin.ext (by rw [← hsk, hiS1 m hm i' hsm, hk', hk1])
    subst e
    exact ⟨⟨m, hm⟩, hXi.trans hia, hYk.trans hjc⟩

/-- **`R.comp1 S` is `canon` of a table denoting `R ≫ S`** where it answers: row `t` pairs `R` row `iR[t]` with `S` row
`iS[t]`, whose middle values are equal (`raw_kjoin1`, `ValsB.row_of_codes`), and every meeting pair is a row
(`ValsB.codes_of_row`). -/
theorem comp1_canon {R : Tab A B} {S : Tab B C} {T : Tab A C} (h : comp1 R S = .ok (some T)) (hR : R.WF)
    (hS : S.WF) :
    ∃ U : Tab A C, U.canon = .ok T ∧ U.WF ∧ ∀ a c, U.Holds a c ↔ ∃ b, R.Holds a b ∧ S.Holds b c := by
  simp only [comp1, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  rcases o with _ | T'
  swap
  · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    split at ho
    · exact compHit_canon ho hR hS
    · cases ho
  dsimp only at h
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
