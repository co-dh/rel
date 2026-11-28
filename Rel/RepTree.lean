module

public import Rel.Run.Tree

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The node check of a `fix F` side (`treeBad`, `Rel/Run/Tree.lean`) decides `ValsB.WFOn`'s `TreeOK` clause: a cell it
passes is the preorder of exactly one tree. -/

namespace Rel

/-- `firstBad` that finds nothing from `j` on: `p` holds at every `i ≥ j`. -/
theorem firstBad_none {n : Nat} {p : Fin n → Bool} (j : Nat) (h : firstBad p j = none) (i : Fin n) (hi : j ≤ i.1) :
    p i = true := by
  induction hk : n - j generalizing j with
  | zero => exact absurd i.2 (by omega)
  | succ k ih =>
    rw [firstBad] at h
    have hj : j < n := by omega
    rw [dif_pos hj] at h
    by_cases hp : p ⟨j, hj⟩ = true
    · rw [if_pos hp] at h
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · exact ih (j + 1) h hlt (by omega)
      · exact (show i = ⟨j, hj⟩ from Fin.ext heq.symm) ▸ hp
    · rw [if_neg hp] at h; cases h

/-- `treeNeedAt` is `treeNeed` of the `fuel` rows from `j` on, read as a list. -/
theorem treeNeedAt_eq {α : Type} (ar : α → Nat) (rs : Array α) :
    ∀ fuel j k, treeNeedAt ar rs fuel j k = treeNeed ar k ((rs.toList.drop j).take fuel)
  | 0, j, k => by simp [treeNeedAt, treeNeed]
  | fuel + 1, j, 0 => by
    by_cases h : j < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using h)]; simp [treeNeedAt, treeNeed, h]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [treeNeedAt, treeNeed, h]
  | fuel + 1, j, k + 1 => by
    by_cases h : j < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using h)]
      simp [treeNeedAt, treeNeed, h, treeNeedAt_eq ar rs fuel (j + 1)]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [treeNeedAt, treeNeed, h]

/-- `sliceRows` is the run of payload rows `sliceRowsImpl` reads, at the bounds it reads. -/
theorem sliceRows_eq {α : Type} {o : Bool} {n m : USize} (r : Fin m.toNat → α) (lo hi : ColB o .i64 n)
    (i : Fin n.toNat) : sliceRows lo hi i r =
      ((Array.ofFn r).toList.drop ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat).take
        (((ColB.rowsImpl hi)[i.1]?.getD 0).toInt.toNat - ((ColB.rowsImpl lo)[i.1]?.getD 0).toInt.toNat) := by
  have e := congrArg (·[i.1]?) (sliceRowsImpl_eq r lo hi)
  simp only [sliceRowsImpl, Array.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at e
  rw [← e, Array.toList_extract, List.extract_eq_drop_take]; rfl

/-- **`treeBad` that finds no cell**: every cell `P` owns is one tree of the payload rows `r`. -/
theorem treeBad_none {α : Type} {o : Bool} {n m : USize} (ar : α → Nat) (r : Fin m.toNat → α) (lo hi : ColB o .i64 n)
    (P : Fin n.toNat → Bool) (h : treeBad ar (Array.ofFn r) lo hi P = none) (i : Fin n.toNat) (hp : P i = true) :
    TreeOK ar (sliceRows lo hi i r) := by
  have := firstBad_none 0 h i (Nat.zero_le _)
  simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq, treeNeedAt_eq] at this
  rw [TreeOK, sliceRows_eq]; exact this

/-- **`cellTreeBad` that finds no cell**: every cell `P` owns is one tree of the shape rows of `f`. -/
theorem cellTreeBad_none {o : Bool} {n m : USize} {F : Lang.PF Obj true} {lo hi : ColB o .i64 n}
    {f : Lang.PF.Cols false F m} {P : Fin n.toNat → Bool} (h : cellTreeBad F lo hi f P = none) (i : Fin n.toNat)
    (hp : P i = true) : TreeOK F.Sh.2 (sliceRows lo hi i (Lang.PF.row f)) := by
  unfold cellTreeBad at h; rw [Lang.PF.rowsImpl_eq] at h; exact treeBad_none _ _ lo hi P h i hp

end Rel
