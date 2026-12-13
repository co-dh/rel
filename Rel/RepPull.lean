module

public import Rel.Run.Pull
public import Rel.RepCanon
public import Rel.RepTreeMap
public import Rel.RepSetOps
public import Rel.RepTabComp
public import Rel.ObjOrder
public import Rel.RepSums

@[expose] public section

/-! `Tab.pull` answers the rows of `dom(c ≫ Q)` (`Tab.pull_toList`): the bit column `pullHit` marks exactly the rows
of `c` whose value is a key of `Q` (`Tab.pullHit_bit`). -/

namespace Rel.Tab
open Rel.Kernel Rel.Verify

/-- A word of `t` through `keyChain t`, which never fails (`chain_kw`). -/
private def kw (t : QAtomicType) (a : UInt64) : UInt64 := (chain (keyChain t) a).toOption.getD a

private theorem chain_kw (t : QAtomicType) (a : UInt64) : chain (keyChain t) a = .ok (kw t a) := by
  cases t <;> rfl

/-- **A two-source `kscan` fold lies below every cell** (each through the chain `pre`, read as `f`) for an order
`le` the step keeps below both operands. -/
private theorem kscan_fold_le {op : Op} {s : QAtomicType} (hn : op ≠ .null) {le : UInt64 → UInt64 → Prop}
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
private theorem ti (x : UInt64) :
    x.toInt64.toInt = if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
  rw [Int64.toInt, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond]; rfl

/-- `UInt64` subtraction as natural numbers modulo `2^64`. -/
private theorem tn (a b : UInt64) : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
  rw [UInt64.toNat_sub, Nat.add_comm]

/-- **`colSpan` brackets every cell**: `lo ≤ x[j] ≤ hi`, signed, on the words at `t` through `keyChain t`. -/
private theorem colSpan_bound {t : QAtomicType} {m : USize} {x : Enc} {lo hi : UInt64} (h : colSpan t m x = .ok (lo, hi))
    (hN : hasNul x = false) : ∀ j < m.toNat, lo.toInt64 ≤ (kw t ((Enc.raw t m x)[j]?.getD 0)).toInt64 ∧
      (kw t ((Enc.raw t m x)[j]?.getD 0)).toInt64 ≤ hi.toInt64 := by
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
    (fun a x v e => ?_) (chain_kw t) hz hN rfl e1 j hj, kscan_fold_le (le := fun a b => b.toInt64 ≤ a.toInt64)
    (by decide) (fun _ _ _ h h' => Int64.le_trans h' h) (fun a x v e => ?_) (chain_kw t) hz hN rfl e2 j hj⟩ <;>
  · simp only [Op.eval, Op.i, Except.ok.injEq] at e; subst e
    by_cases hc : x.toInt64 < a.toInt64 <;> by_cases hc' : a.toInt64 < x.toInt64 <;>
      simp only [hc, hc', ↓reduceIte] <;> simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt] at * <;> omega

/-- **`pullHit`'s two cell maps meet exactly on equal values**: a key `k` within the span lands on `(1 - lo) + k`,
the value `v` on `1 + min_u(v - lo, s)` (unsigned min by a `2^63` shift), and the two agree iff `k = v`. -/
private theorem cell_eq (lo s k v : UInt64) (hk : (k - lo).toNat < s.toNat) :
    (1 - lo) + k = 0x8000000000000001 + (if ((0x8000000000000000 - lo) + v).toInt64 < (0x8000000000000000 + s).toInt64
      then (0x8000000000000000 - lo) + v else 0x8000000000000000 + s) ↔ k = v := by
  have := UInt64.toNat_lt_size lo; have := UInt64.toNat_lt_size s; have := UInt64.toNat_lt_size k
  have := UInt64.toNat_lt_size v
  split <;> rename_i hc <;> rw [Int64.lt_iff_toInt_lt, ti, ti] at hc <;> rw [← UInt64.toNat_inj, ← UInt64.toNat_inj] <;>
    simp only [UInt64.toNat_add, tn, UInt64.size, UInt64.toNat_ofNat] at * <;>
    split at hc <;> split at hc <;> omega

/-- The last index below `m` where `P` holds, given one. -/
private theorem exists_last {P : Nat → Prop} :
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
private theorem raw_at {t : QAtomicType} {w : Nat} (hw : t.width = some w) {n : USize} (x : Arr t n)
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
private theorem ti_inj {p q : UInt64} (h : p.toInt64.toInt = q.toInt64.toInt) : p = q := by
  rw [ti, ti] at h
  have := UInt64.toNat_lt_size p; have := UInt64.toNat_lt_size q
  apply UInt64.toNat_inj.1
  simp only [UInt64.size] at *
  split at h <;> split at h <;> omega

/-- **Equal elements iff equal key words**: `get_eq_iff` through `keyChain t`. At an integer-stored atom the chain
is `castWord r .i64`, the element's value (`castWord_int`), `-2^63` only at the least word (q's null), so one to
one (`num_order`); any other atom's chain is empty. -/
private theorem key_eq_iff {t : QAtomicType} {n m : USize} (x : Arr t n) (y : Arr t m) (i : Fin n.toNat)
    (j : Fin m.toNat) : x.get i = y.get j ↔
      kw t ((Enc.raw t n x.enc)[i.1]?.getD 0) = kw t ((Enc.raw t m y.enc)[j.1]?.getD 0) := by
  by_cases hI : t.intOrd = true
  swap; · rw [get_eq_iff]; simp only [kw, keyChain, hI, chain, Bool.false_eq_true, if_false, List.foldlM_nil]; exact Iff.rfl
  by_cases h64 : t = .i64
  · subst h64; rw [get_eq_iff]; exact Iff.rfl
  obtain ⟨r, w, s, hr, hrs, hst, -, hw, hsw, hx, hb⟩ := Rel.Lang.intOrd_shape hI
  have hk : ∀ a, kw t a = QAtomicType.castWord r .i64 a := fun a => by
    cases t <;> first | exact absurd hI (by decide) | exact absurd rfl h64 | (cases Option.some.inj hr.symm; rfl)
  have cw : ∀ x, (QAtomicType.castWord r .i64 x).toInt64.toInt =
      if (QAtomicType.NumFmt.int s (8 * w)).lo ≤ t.num (QAtomicType.ofBits t x) then t.num (QAtomicType.ofBits t x)
      else -2 ^ 63 := fun x => by
    have hv := hb (QAtomicType.ofBits t x)
    rw [← hx x]; refine Rel.Lang.castWord_int hrs ?_ x ?_
    · rcases hw with rfl | rfl | rfl | rfl <;> cases s <;> simp [QAtomicType.NumFmt.lo]
    · rw [hx x]; rcases hw with rfl | rfl | rfl | rfl <;> cases s <;> simp [QAtomicType.NumFmt.lo] at hv hsw ⊢ <;> omega
  have hO : t.ordNum.isSome := by rw [hr]; rfl
  rw [Arr.get_word x hO i, Arr.get_word y hO j, hk, hk]
  generalize (Enc.raw t n x.enc)[i.1]?.getD 0 = A; generalize (Enc.raw t m y.enc)[j.1]?.getD 0 = B
  constructor
  · intro h; exact ti_inj (by rw [cw, cw, h])
  · intro h
    have e := congrArg (fun p : UInt64 => p.toInt64.toInt) h
    simp only [cw] at e
    apply (Rel.Lang.num_order hI _ _).2.2.2
    have hv := hb (QAtomicType.ofBits t A); have hv' := hb (QAtomicType.ofBits t B)
    generalize t.num (QAtomicType.ofBits t A) = NA at *; generalize t.num (QAtomicType.ofBits t B) = NB at *
    rcases hw with rfl | rfl | rfl | rfl <;> cases s <;> simp [QAtomicType.NumFmt.lo] at hv hv' hsw e ⊢ <;>
      (try split at e) <;> (try split at e) <;> omega

/-- **`pullHit` marks exactly the rows of `v` that are keys of `Q`**: each cell is a bit, nonzero iff some key
equals the row. -/
theorem pullHit_bit {t : QAtomicType} {C : Obj} {n : USize} {v : Arr t n} {Q : Tab (.atom t) C} {lo hi : UInt64}
    {e : Enc} (hs : colSpan t Q.n Q.key.enc = .ok (lo, hi)) (h0 : hi - lo + 1 ≠ 0) (h : pullHit n v.enc Q lo hi = .ok e)
    (i : Fin n.toNat) : (Enc.raw .i64 n e)[i.1]?.getD 0 < 2 ∧
      ((Enc.raw .i64 n e)[i.1]?.getD 0 ≠ 0 ↔ ∃ j, Q.key.row j = v.get i) := by
  have hQ : hasNul Q.key.enc = false := Q.key.plain
  have hk : ∀ j < Q.n.toNat, (kw t ((Enc.raw t Q.n Q.key.enc)[j]?.getD 0) - lo).toNat < (hi - lo + 1).toNat := by
    intro j hj
    obtain ⟨h1, h2⟩ := colSpan_bound hs hQ j hj
    generalize kw t ((Enc.raw t Q.n Q.key.enc)[j]?.getD 0) = b at h1 h2
    rw [Int64.le_iff_toInt_le, ti, ti] at h1 h2
    have := UInt64.toNat_lt_size lo; have := UInt64.toNat_lt_size b; have := UInt64.toNat_lt_size hi
    rw [ne_eq, ← UInt64.toNat_inj] at h0
    simp only [UInt64.toNat_add, tn, UInt64.toNat_one, UInt64.size, UInt64.toNat_zero] at *
    split at h1 <;> split at h1 <;> split at h2 <;> omega
  unfold pullHit at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i ix hix
  split at h; · cases h
  rename_i one hone
  split at h; · cases h
  rename_i bm hbm
  split at h; · cases h
  rename_i cv hcv
  have hI : ∀ j < Q.n.toNat, (Enc.raw .i64 Q.n ix)[j]?.getD 0 = (1 - lo) + kw t ((Enc.raw t Q.n Q.key.enc)[j]?.getD 0) := by
    intro j hj
    obtain ⟨x, y, v, w, hx, -, hv, hw, hr⟩ := (colMap_chain hix (by simp [kscanStream])).2.2.2 j hj
    rw [chain_kw] at hx; cases hx; cases hv
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hw
    simp [hr, hw]
  have hV : ∀ k < n.toNat, (Enc.raw .i64 n cv)[k]?.getD 0 = 0x8000000000000001 +
      (if ((0x8000000000000000 - lo) + kw t ((Enc.raw t n v.enc)[k]?.getD 0)).toInt64 <
          (0x8000000000000000 + (hi - lo + 1)).toInt64
       then (0x8000000000000000 - lo) + kw t ((Enc.raw t n v.enc)[k]?.getD 0)
       else 0x8000000000000000 + (hi - lo + 1)) := by
    intro k hk
    obtain ⟨x, y, v, w, hx, -, hv, hw, hr⟩ := (colMap_chain hcv (by simp [kscanStream])).2.2.2 k hk
    rw [chain_kw] at hx; cases hx; cases hv
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, Op.i, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hw
    simp [hr, ← hw]
  have hoP := (colConst_plain hone).2
  obtain ⟨hps, -, hsw⟩ := kscatter_words (show kscatter .last 0 .pos .pos Q.n 1 = .ok one from hone) rfl
  have hO : ∀ k < Q.n.toNat, (Enc.raw .i64 Q.n one)[k]?.getD 0 = 1 := fun k hk => by
    rw [((scatterWords_spec _ _ _ _).2 _ hsw).2.1 k hk fun k' hk' => absurd hk' (by simp [hps])]; rfl
  obtain ⟨hixs, -, hsb⟩ := kscatter_words hbm hoP
  obtain ⟨-, hfix, hlast⟩ := (scatterWords_spec _ _ _ _).2 _ hsb
  have hB : ∀ p < ((hi - lo + 1).toNat + 2).toUSize.toNat,
      (Enc.raw .i64 ((hi - lo + 1).toNat + 2).toUSize bm)[p]?.getD 0 =
      if ∃ k < Q.n.toNat, ixAt (Enc.raw .i64 Q.n ix) k = p then 1 else 0 := by
    intro p hp
    split
    · rename_i hex
      obtain ⟨k, hk1, hk2⟩ := hex
      obtain ⟨k', h1, h2, h3⟩ := exists_last (P := fun k => ixAt (Enc.raw .i64 Q.n ix) k = p) hk1 hk2
      have := hlast k' (by omega) fun k'' a b c => h3 k'' a (by omega) (c.trans h2)
      rw [h2] at this; rw [this, Option.getD_some]; exact hO k' h1
    · rename_i hn; rw [hfix p hp fun k hk e => hn ⟨k, by omega, e⟩]; rfl
  obtain ⟨his, hes, hlt, rfl⟩ := raw_kgather _ _ _ _ _ h
  rw [kscatter_plain hbm hoP] at *
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [(wordsFoR_closed _ (by simp [his])).2.1]
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem (show i.1 < (Enc.raw .i64 n cv).size by omega),
    Option.map_some, Option.getD_some]
  have hp := hlt i i.2
  rw [Array.getElem?_eq_getElem (show i.1 < (Enc.raw .i64 n cv).size by omega), Option.getD_some] at hp
  rw [hB _ hp]
  refine ⟨by split <;> decide, ?_⟩
  have hiv := hV i i.2
  rw [Array.getElem?_eq_getElem (show i.1 < (Enc.raw .i64 n cv).size by omega), Option.getD_some] at hiv
  have hite : ∀ (P : Prop) [Decidable P], ((if P then (1 : UInt64) else 0) ≠ 0 ↔ P) := fun P _ => by
    split <;> simp_all
  rw [hite]; simp only [ixAt]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have e := UInt64.toNat_inj.mp hk2
    rw [hI k hk1, hiv, cell_eq _ _ _ _ (hk k hk1)] at e
    exact ⟨⟨k, hk1⟩, (key_eq_iff Q.key v ⟨k, hk1⟩ i).2 e⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, j.2, congrArg UInt64.toNat ?_⟩
    rw [hI j j.2, hiv, cell_eq _ _ _ _ (hk j j.2)]
    exact (key_eq_iff Q.key v j i).1 hj

/-- **`dom`'s rows ascend strictly** (`Vals.nub_lt` on the key, read on both sides). -/
theorem dom_lt {k v : Obj} {R : Tab k v} {S : Tab k k} (h : R.dom = .ok S) (hw : Vals.WF R.key)
    (t t' : Fin S.n.toNat) (htt : t.1 < t'.1) :
    (Obj.prod k k).lt (S.key.row t, S.val.row t) (S.key.row t', S.val.row t') := by
  unfold dom at h
  cases hn : Vals.nub R.key with
  | error e => rw [hn] at h; cases h
  | ok r =>
    rw [hn] at h; simp only [Functor.map, Except.map] at h; cases h
    exact (Obj.lt_prod _ _ _ _ _ _).2 (.inl (Vals.nub_lt hn hw t t' htt))

/-- **`pull(c, Q)` denotes `dom(c ≫ Q)`** (`dom_holds` of `comp_holds`'s relation), on both paths. -/
theorem pull_holds {A C : Obj} {t : QAtomicType} {c : Tab A (.atom t)} {Q : Tab (.atom t) C} {X : Tab A A} (h : c.pull Q = .ok X) (hc : c.WF)
    (hQ : Q.WF) (a b : A.El) : X.Holds a b ↔ a = b ∧ ∃ y, ∃ z, c.Holds a z ∧ Q.Holds z y := by
  unfold pull at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨lo, hi⟩, hs, h⟩ := h
  dsimp only at h
  split at h
  · rename_i hg
    rw [Except.bind_eq_ok'] at h; obtain ⟨e, he, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
    have hit := pullHit_bit (v := c.val) hs hg.1 he
    rw [dom_holds h (keep_wf hK hc).1]
    simp only [keep_holds hK fun i hn => (hit ⟨i, hn⟩).1]
    constructor
    · rintro ⟨rfl, -, i, hn, rfl, rfl⟩
      obtain ⟨j, hj⟩ := (hit i).2.1 hn
      exact ⟨rfl, Q.val.row j, c.val.row i, ⟨i, rfl, rfl⟩, j, hj, rfl⟩
    · rintro ⟨rfl, -, -, ⟨i, rfl, rfl⟩, j, hj, -⟩
      exact ⟨rfl, c.val.row i, i, (hit i).2.2 ⟨j, hj⟩, rfl, rfl⟩
  · rw [Except.bind_eq_ok'] at h; obtain ⟨T, hT, h⟩ := h
    rw [dom_holds h (comp_wf hT hc hQ).1]
    simp only [comp_holds hT hc hQ]

/-- **`pull(c, Q)` answers `dom(c ≫ Q)`'s rows**, both ascending (`dom_lt`) with one relation (`pull_holds`). -/
theorem pull_toList {A C : Obj} {t : QAtomicType} {c : Tab A (.atom t)} {Q : Tab (.atom t) C} {X Y : Tab A A} (h : c.pull Q = .ok X)
    (h' : (do dom (← c.comp Q)) = .ok Y) (hc : c.WF) (hQ : Q.WF) : X.toList = Y.toList := by
  have hX := h
  unfold pull at h
  simp only [bind] at h h'
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨lo, hi⟩, hs, h⟩ := h
  dsimp only at h
  rw [Except.bind_eq_ok'] at h'; obtain ⟨T, hT, h'⟩ := h'
  split at h
  · rw [Except.bind_eq_ok'] at h; obtain ⟨e, he, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
    refine toList_eq_of_lt ?_ (dom_lt h (keep_wf hK hc).1) (dom_lt h' (comp_wf hT hc hQ).1)
    funext a b; apply propext
    rw [pull_holds hX hc hQ, dom_holds h' (comp_wf hT hc hQ).1]
    simp only [comp_holds hT hc hQ]
  · rw [Except.bind_eq_ok'] at h; obtain ⟨T', hT', h⟩ := h
    rw [hT] at hT'; cases hT'; rw [h] at h'; cases h'; rfl

/-- **`pull` keeps `Tab.WF`**: `dom` of the kept rows or of the composition. -/
theorem pull_wf {A C : Obj} {t : QAtomicType} {c : Tab A (.atom t)} {Q : Tab (.atom t) C} {X : Tab A A} (h : c.pull Q = .ok X) (hc : c.WF)
    (hQ : Q.WF) : X.WF := by
  unfold pull at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨lo, hi⟩, -, h⟩ := h
  dsimp only at h
  split at h
  · rw [Except.bind_eq_ok'] at h; obtain ⟨e, -, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
    exact dom_wf h (keep_wf hK hc)
  · rw [Except.bind_eq_ok'] at h; obtain ⟨T, hT, h⟩ := h
    exact dom_wf h (comp_wf hT hc hQ)

/-- **`pullAt(c, Q)` denotes `dom(c ≫ Q)`** at every middle object (`pull_holds` at an atom). -/
theorem pullAt_holds {A B C : Obj} {c : Tab A B} {Q : Tab B C} {X : Tab A A} (h : c.pullAt Q = .ok X) (hc : c.WF)
    (hQ : Q.WF) (a b : A.El) : X.Holds a b ↔ a = b ∧ ∃ y, ∃ z, c.Holds a z ∧ Q.Holds z y := by
  unfold pullAt at h
  split at h
  · exact pull_holds h hc hQ a b
  · simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨T, hT, h⟩ := h
    rw [dom_holds h (comp_wf hT hc hQ).1]
    simp only [comp_holds hT hc hQ]

theorem pullAt_wf {A B C : Obj} {c : Tab A B} {Q : Tab B C} {X : Tab A A} (h : c.pullAt Q = .ok X) (hc : c.WF)
    (hQ : Q.WF) : X.WF := by
  unfold pullAt at h
  split at h
  · exact pull_wf h hc hQ
  · simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨T, hT, h⟩ := h
    exact dom_wf h (comp_wf hT hc hQ)

end Rel.Tab
