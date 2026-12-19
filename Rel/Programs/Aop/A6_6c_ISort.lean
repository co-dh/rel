module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # B&dM §6.6 insertion sort (`AOP/A6_6c_ISort.lean`) as Lean declarations

`perm = ⦇nil, addAny⦈`, so `insertionSort` is left-fold fusion `foldLFusion` (AOP (6.4)) at `perm`. `addAny` is the book's
`add`, renamed because the prelude's `add` is `⟨R, S⟩ plus`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- B&dM p.130 `add`: the new element goes anywhere in the array so far, the step of `perm`. -/
def addAny : A.L × A ⟶ A.L := (cat° × 𝟙) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat

/-- Freyd.Alg.RelSet.ISort.insertion_sort (06-recursive.typ:455), stronger form: any `O` with the two premises
    (`ordered(Q)` is an instance; freyd proves `nil ⊑ nil ordered R`, here a premise). -/
theorem insertionSort (ins : A.L × A ⟶ A.L) (O : A.L ⟶ A.L) (h1 : (nil : Obj.one ⟶ A.L) ≤ nil ≫ O)
    (h2 : (O × 𝟙) ≫ ins ≤ addAny ≫ O) : ⦇nil, ins⦈ ≤ perm ≫ O :=
  calc ⦇nil, ins⦈ ≤ ⦇nil, addAny⦈ ≫ O := foldLFusion h1 h2
    _ = perm ≫ O := by rel_step [perm, addAny] rfl

end Rel.Programs.Aop
