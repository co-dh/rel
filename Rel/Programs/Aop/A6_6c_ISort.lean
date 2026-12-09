import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA6_6c_ISort

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA6_6c_ISort where
    add : [A]×A ⟶ [A] ≜ (cat°×𝟙)⟨⟨π₁π₁,π₂⟩snoc,π₁π₂⟩cat
    -- Stronger form of Freyd.Alg.RelSet.ISort.insertion_sort (06-recursive.typ:455): the sorted-ness relation `ordered R` is
    -- any `O : [α] ⟶ [α]` (`ordered(Q)` is an instance); freyd proves `nil ⊑ nil ordered R` (`wrap_ordered`), here it is a premise.
    lean theorem insertionSort' {B : Obj} (ins : _root_.Rel (List B.El × B.El) (List B.El))
        (O : _root_.Rel (List B.El) (List B.El))
        (h1 : Rel.Lang.nilDen (A := Obj.one) (B := B) ≤ Rel.Lang.nilDen ≫ O)
        (h2 : Core.Rel.rprodMap O (𝟙 _) ≫ ins ≤ aopA6_6c_ISort.add.rel ≫ O) :
        Rel.Lang.foldDen (𝟙 _ ⊓ (Rel.Lang.nilDen (A := Obj.one) (B := B))° ≫ Rel.Lang.nilDen) ins ≤
          perm.rel ≫ O := by
      unfold perm.rel
      refine Rel.Lang.foldDen_le_comp ?_ ?_
      · rintro w ⟨_, -, m, -, hw⟩
        obtain ⟨v, hv, hO⟩ := h1 m w hw
        exact ⟨v, ⟨v, rfl, m, hv, hv⟩, hO⟩
      · intro v u x w hS hG
        exact h2 (v, x) w ⟨(u, x), ⟨hS, rfl⟩, hG⟩
    theorem insertionSort(ins : [A]×A ⟶ [A], O : [A] ⟶ [A]) if nil ⊑ nil O, (O×𝟙) ins ⊑ add O then ⦇nil, ins⦈ ⊑ perm O by Rel.Lang.Tm.insertionSort_den

-- not ported: Freyd.Alg.RelSet.ISort.insert_add (06-recursive.typ:466): about the concrete `insert` of the file (a fold-defined `insertR` on a connected transitive preorder) and the prelude `ordered(Q)`, a call node with no `_den` lemma; needs list-level proofs of `insert` and of `ordered`

end Rel.Programs
