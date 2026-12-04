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

private theorem except_bind_congr {α β : Type} (m : Except String α) {f g : α → Except String β}
    (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) :=
  match m with | .error _ => rfl | .ok x => h x

-- Each `Tab.comp*` step gets its own lemma: proved together they time out (the earlier attempt).
private theorem compExpand_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (x) :
    Tab.compExpand (⟨T, p, v⟩ : Tab .long A) R x =
      Tab.compExpand (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R x := by
  have heq : ∀ (m : USize) (ix : Enc), ValsB.gather (o := false) (A := .long) m ix p =
      ValsB.gather (o := false) (A := .long) m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) :=
    fun m ix => arrGather_pos_eq m ix hp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := x
  unfold Tab.compExpand
  exact except_bind_congr _ fun (T0, G0, u0) => except_bind_congr _ fun ft => except_bind_congr _ fun ct =>
    except_bind_congr _ fun iR => except_bind_congr _ fun qS => except_bind_congr _ fun pq =>
    except_bind_congr _ fun iS => by simp only [heq]

private theorem keep_pos_eq {A : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (hp : Arr.pos T = .ok p) (b) :
    Tab.keep (⟨T, p, v⟩ : Tab .long A) b = Tab.keep (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) b := by
  have heq : ∀ (m : USize) (ix : Enc), ValsB.gather (o := false) (A := .long) m ix p =
      ValsB.gather (o := false) (A := .long) m ix (⟨.pos, trivial, rfl⟩ : Arr .i64 T) :=
    fun m ix => arrGather_pos_eq m ix hp
  unfold Tab.keep
  exact except_bind_congr _ fun (M, sel) => by simp only [heq]

private theorem compBlock_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (c j) :
    Tab.compBlock (⟨T, p, v⟩ : Tab .long A) R c j =
      Tab.compBlock (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R c j := by
  simp only [Tab.compBlock, keep_pos_eq hp]

private theorem compBlocks_pos_eq {A B : Obj} {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) (nb bid) :
    Tab.compBlocks (⟨T, p, v⟩ : Tab .long A) R nb bid =
      Tab.compBlocks (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R nb bid := by
  -- rewrite only the `compBlock` calls: `split` on `2 ^ 63 ≤ nb` timed out in the kernel
  simp only [Tab.compBlocks, compBlock_pos_eq R hp]

private theorem compWith_pos_eq {A B : Obj} (bound : Nat) {T : USize} {p : Arr .i64 T} {v : Vals A T}
    (R : Tab A B) (hp : Arr.pos T = .ok p) :
    Tab.compWith bound (⟨T, p, v⟩ : Tab .long A) R =
      Tab.compWith bound (⟨T, (⟨.pos, trivial, rfl⟩ : Arr .i64 T), v⟩ : Tab .long A) R := by
  unfold Tab.compWith
  split
  · unfold Tab.compOne; exact except_bind_congr _ (compExpand_pos_eq R hp)
  · refine except_bind_congr _ fun x => ?_
    unfold Tab.compFrom
    exact except_bind_congr _ fun opt => match opt with
      | none => compExpand_pos_eq R hp x | some (nb, bid) => compBlocks_pos_eq R hp nb bid

end Rel.Lang.Plan
