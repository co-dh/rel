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
    {e : Enc} (hs : colSpan t (keyChain t) Q.n Q.key.enc = .ok (lo, hi)) (h0 : hi - lo + 1 ≠ 0) (h : pullHit n v.enc Q lo hi = .ok e)
    (i : Fin n.toNat) : (Enc.raw .i64 n e)[i.1]?.getD 0 < 2 ∧
      ((Enc.raw .i64 n e)[i.1]?.getD 0 ≠ 0 ↔ ∃ j, Q.key.row j = v.get i) := by
  have hQ : hasNul Q.key.enc = false := Q.key.plain
  have hk : ∀ j < Q.n.toNat, (kw t ((Enc.raw t Q.n Q.key.enc)[j]?.getD 0) - lo).toNat < (hi - lo + 1).toNat := by
    intro j hj
    obtain ⟨h1, h2⟩ := colSpan_bound (chain_kw t) hs hQ j hj
    exact span_cell h0 h1 h2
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
