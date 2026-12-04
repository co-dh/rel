module

public import Rel.Lang.RowB.MapFoldB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

private theorem kgather_pos_eq (m : USize) (ix : Enc) {T : USize} {p : Arr .i64 T} (hp : Arr.pos T = .ok p) :
    kgather m ix T p.enc = kgather m ix T .pos := by
  have hsh : shiftCol T 0 = .ok p.enc := by
    unfold Arr.pos at hp
    split at hp
    · next h => injection hp with h'; subst h'; exact h
    · cases hp
  obtain ⟨hv, -, hnul⟩ := colMap_closed (by simp [kscanStream]) hsh (Or.inl rfl)
  obtain ⟨-, -, -, hsz, hget⟩ := colMap_enc hsh (by simp [kscanStream]) (by decide) (Or.inl rfl)
  have hok1 : foROk T p.enc = true := by
    cases hpe : p.enc with
    | pos => rfl
    | foR md pk => simp only [hpe, Enc.Valid] at hv; simp [foROk, hv]
  have hraw : Enc.raw .i64 T p.enc = Enc.raw .i64 T .pos := by
    refine Array.ext_getElem? fun i => ?_
    by_cases hi : i < T.toNat
    · obtain ⟨x, y, v, w, hx, _, hv', hw', ho⟩ := hget i hi
      simp only [chain, List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Op.eval, Rel.Enc.raw, Array.getElem?_map, Array.getElem?_range, hi] at hx hv' hw' ho ⊢
      subst hx hv' hw'
      simpa using ho
    · have h1 : ¬ i < (Enc.raw .i64 T p.enc).size := by omega
      have h2 : ¬ i < (Enc.raw .i64 T .pos).size := by simp [Rel.Enc.raw]; omega
      simp [Array.getElem?_eq_none (Nat.le_of_not_lt h1), Array.getElem?_eq_none (Nat.le_of_not_lt h2)]
  simp only [kgather, foRWords, hok1, ↓reduceIte, if_pos (by rfl : foROk T .pos = true),
    hraw, hnul, Bool.false_eq_true, show hasNul .pos = false from rfl]

private theorem arrGather_pos_eq (m : USize) (ix : Enc) {T : USize} {p : Arr .i64 T} (hp : Arr.pos T = .ok p) :
    Arr.gather m ix p = Arr.gather m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) := by
  have he : kgather m ix T p.enc = kgather m ix T (Arr.enc (⟨.pos, trivial, rfl⟩ : Arr .i64 T)) :=
    kgather_pos_eq m ix hp
  unfold Arr.gather
  split <;> split
  · next o1 h1 o2 h2 => rw [h1, h2] at he; injection he with h; subst h; rfl
  · next o1 h1 s2 h2 => rw [h1, h2] at he; cases he
  · next s1 h1 o2 h2 => rw [h1, h2] at he; cases he
  · next s1 h1 s2 h2 => rw [h1, h2] at he; exact congrArg Except.error (Except.error.inj he)

end Rel.Lang.Plan
