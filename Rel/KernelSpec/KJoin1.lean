module

public import Rel.Kernel.Join1
public import Rel.KernelSpec.KSeen
public import Rel.KernelSpec.Closure

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `join1`'s laws: `raw_kjoin1` reads its answer as the pairs of an `R` row `i < n` and the `S` row `n + j` with
its key (`seenKey`, `kseen`'s and `kasc`'s codes), `i` ascending, every such pair once. -/

namespace Rel.Verify
open Rel.Kernel Enc

/-- Every element answers, so the list does. -/
theorem mapM_ok_of {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α}, (∀ (i : Nat) a, l[i]? = some a → ∃ b, f a = .ok b) → ∃ r, l.mapM f = .ok r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h 0 a rfl
    obtain ⟨r, hr⟩ := mapM_ok_of (l := l) fun i a' e => h (i + 1) a' (by simpa using e)
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr, bind, Except.bind, pure, Except.pure]⟩

/-- **What `kjoin1` answers where no two `S` rows share a key**: every column reads (`ascCol`), `n ≤ N`, and its `k`
rows are pairs `(iR[t], iS[t]) = (i, j)` of an `R` row `i < n` and an `S` row `j < N - n` whose row `n + j` has `i`'s
key, `i` strictly ascending in `t`, and every such pair is one of them. -/
theorem raw_kjoin1 {N n : USize} {es : List (AscKey × Enc)} {k : Nat} {iR iS : Enc}
    (h : kjoin1 N n es = .ok (some (k, iR, iS))) :
    (∃ cs, es.mapM (ascCol N) = .ok cs) ∧ n.toNat ≤ N.toNat ∧ k ≤ n.toNat ∧
      (∀ t < k, ∃ i j, i < n.toNat ∧ j < N.toNat - n.toNat ∧ (raw .i64 k.toUSize iR)[t]?.getD 0 = i.toUInt64 ∧
        (raw .i64 k.toUSize iS)[t]?.getD 0 = j.toUInt64 ∧ seenKey N es i = seenKey N es (n.toNat + j)) ∧
      (∀ t t', t < t' → t' < k →
        ((raw .i64 k.toUSize iR)[t]?.getD 0).toNat < ((raw .i64 k.toUSize iR)[t']?.getD 0).toNat) ∧
      ∀ i < n.toNat, ∀ j < N.toNat - n.toNat, seenKey N es i = seenKey N es (n.toNat + j) →
        ∃ t < k, (raw .i64 k.toUSize iR)[t]?.getD 0 = i.toUInt64 ∧ (raw .i64 k.toUSize iS)[t]?.getD 0 = j.toUInt64 := by
  unfold kjoin1 at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i kss heq
  have hks := kseen_keys heq
  have hcs : ∃ cs, es.mapM (ascCol N) = .ok cs := mapM_ok_of fun i a ha => by
    obtain ⟨hlen, hf⟩ := mapM_ok heq
    obtain ⟨b, hb⟩ : ∃ b, kss[i]? = some b :=
      ⟨kss[i]'(by have := (List.getElem?_eq_some_iff.1 ha).1; rw [hlen, List.length_zipIdx]; exact this),
        List.getElem?_eq_getElem _⟩
    have he := hf i (a, i) b (by simp [List.getElem?_zipIdx, ha]) hb
    cases hce : ascCol N a with
    | error s => simp [hce, Functor.map, Except.map, Except.mapError] at he
    | ok x => exact ⟨x, rfl⟩
  by_cases hnN : n ≤ N
  rotate_left
  · simp [hnN, throw, throwThe, MonadExceptOf.throw] at h
  rw [if_pos hnN] at h
  have hnN : n.toNat ≤ N.toNat := by simpa [USize.le_iff_toNat_le] using hnN
  have hsk' : ∀ i, (ascKeys N es).map (·[i]?.getD 0) = seenKey N es i := fun _ => rfl
  simp only [hks, hsk'] at h
  split at h
  rotate_left
  · simp [pure, Except.pure] at h
  rename_i hnd
  simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  generalize hsk : (List.range' n.toNat (N.toNat - n.toNat)).map (seenKey N es) = sk at hnd
  generalize hps : (List.range n.toNat).filterMap (fun i => (sk.idxOf? (seenKey N es i)).map (i, ·)) = ps
  have hlsk : sk.length = N.toNat - n.toNat := by rw [← hsk]; simp
  have gsk : ∀ j (hj : j < sk.length), sk[j] = seenKey N es (n.toNat + j) := fun j hj => by simp [← hsk]
  have mem : ∀ i j, (i, j) ∈ ps ↔ i < n.toNat ∧ sk.idxOf? (seenKey N es i) = some j := fun i j => by
    rw [← hps]; simp [List.mem_filterMap, Option.map_eq_some_iff]
  have idx : ∀ i j, sk.idxOf? (seenKey N es i) = some j ↔ j < N.toNat - n.toNat ∧
      seenKey N es i = seenKey N es (n.toNat + j) := fun i j => by
    rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem]
    constructor
    · rintro ⟨hj, e, -⟩; rw [gsk j hj] at e; exact ⟨hlsk ▸ hj, (beq_iff_eq.1 e).symm⟩
    · rintro ⟨hj, e⟩
      have hj' : j < sk.length := by omega
      refine ⟨hj', by rw [gsk j hj', e]; exact beq_self_eq_true _, fun j' hj'j e' => ?_⟩
      exact List.pairwise_iff_getElem.1 hnd j' j (by omega) hj' hj'j
        (by rw [gsk j hj', ← e]; exact (beq_iff_eq.1 e'))
  have hpw : ps.Pairwise (fun x y => x.1 < y.1) := by
    rw [← hps, List.pairwise_filterMap]
    exact List.pairwise_lt_range.imp fun hab b hb b' hb' => by
      simp only [Option.mem_def, Option.map_eq_some_iff] at hb hb'
      obtain ⟨_, -, rfl⟩ := hb; obtain ⟨_, -, rfl⟩ := hb'; exact hab
  have hk : ps.length ≤ n.toNat := by rw [← hps]; exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have h64 : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := n.toNat_lt_size
  have hkU : ps.length.toUSize.toNat = ps.length := USize.toNat_ofNat_of_lt' (by omega)
  have el : ∀ t (ht : t < ps.length), ps[t].1 < n.toNat ∧ ps[t].2 < N.toNat - n.toNat ∧
      seenKey N es ps[t].1 = seenKey N es (n.toNat + ps[t].2) := fun t ht => by
    obtain ⟨h1, h2⟩ := (mem ps[t].1 ps[t].2).1 (List.getElem_mem ht)
    exact ⟨h1, (idx _ _).1 h2⟩
  have rd : ∀ t (ht : t < ps.length),
      (raw .i64 ps.length.toUSize (wordsFoR (ps.map (·.1.toUInt64)).toArray))[t]?.getD 0 = ps[t].1.toUInt64 ∧
      (raw .i64 ps.length.toUSize (wordsFoR (ps.map (·.2.toUInt64)).toArray))[t]?.getD 0 = ps[t].2.toUInt64 :=
    fun t ht => by
      rw [(wordsFoR_closed (ps.map (·.1.toUInt64)).toArray (n := ps.length.toUSize) (by simpa using hkU)).2.1,
        (wordsFoR_closed (ps.map (·.2.toUInt64)).toArray (n := ps.length.toUSize) (by simpa using hkU)).2.1]; simp [ht]
  refine ⟨hcs, hnN, hk, fun t ht => ⟨_, _, (el t ht).1, (el t ht).2.1, (rd t ht).1, (rd t ht).2, (el t ht).2.2⟩,
    fun t t' htt ht' => ?_, fun i hi j hj e => ?_⟩
  · rw [(rd t (by omega)).1, (rd t' ht').1, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := (el t (by omega)).1; omega),
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := (el t' ht').1; omega)]
    exact List.pairwise_iff_getElem.1 hpw t t' (by omega) ht' htt
  · obtain ⟨t, ht, et⟩ := List.mem_iff_getElem.1 ((mem i j).2 ⟨hi, (idx i j).2 ⟨hj, e⟩⟩)
    exact ⟨t, ht, by rw [(rd t ht).1, et], by rw [(rd t ht).2, et]⟩

end Rel.Verify
