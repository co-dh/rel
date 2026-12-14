import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Lists as a fixed point (`doc/list-as-fix.zh.typ`), the `rel_program listFix` rows as Lean declarations

Ported so far: `up` and `upLax`. The row laws `catNat`, `tauNat`, `headLax` (as `atLax`) and `dropOneLax`
(as `tailLax`) are laws in `Rel/Lang/Laws/Prog.lean`; `forkLe` is `compPairLe` there and `catFork` is
`Core.Rel.rpair_rprodMap` then `catNat`. The other rows stay in `Rel/Programs/ListFix.lean` until ported. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.ListFix

variable {A B : Obj}

/-- `up`: the head moved to the end, `x :: xs ↦ xs ++ [x]`; `tail` replaces the old `drop({(∗,1)})`. -/
def up : A.L ⟶ A.L := ⟨tail, «at» 0 ≫ Λ 𝟙 ≫ elems⟩ ≫ cat

/-- `up` is lax natural: `L(S) up ⊑ up L(S)`. -/
theorem upLax (S : A ⟶ B) : L S ≫ up ≤ up ≫ L S :=
  calc L S ≫ up = (L S ≫ ⟨tail, «at» 0 ≫ Λ 𝟙 ≫ elems⟩) ≫ cat := by rel_step [up] rfl
    _ ≤ ⟨L S ≫ tail, L S ≫ «at» 0 ≫ Λ 𝟙 ≫ elems⟩ ≫ cat := Core.Rel.comp_mono (compPairLe _ _ _) le_rfl
    _ = ⟨L S ≫ tail, (L S ≫ «at» 0) ≫ Λ 𝟙 ≫ elems⟩ ≫ cat := by rel_step [] rfl
    _ ≤ ⟨tail ≫ L S, (L S ≫ «at» 0) ≫ Λ 𝟙 ≫ elems⟩ ≫ cat := Core.Rel.comp_mono (Core.Rel.rpair_mono (tailLax S) le_rfl) le_rfl
    _ ≤ ⟨tail ≫ L S, («at» 0 ≫ S) ≫ Λ 𝟙 ≫ elems⟩ ≫ cat :=
      Core.Rel.comp_mono (Core.Rel.rpair_mono le_rfl (Core.Rel.comp_mono (atLax 0 S) le_rfl)) le_rfl
    _ = ⟨tail ≫ L S, «at» 0 ≫ (Λ 𝟙 ≫ elems) ≫ L S⟩ ≫ cat := by rel_step [] (tauNat S)
    _ = ⟨tail, «at» 0 ≫ Λ 𝟙 ≫ elems⟩ ≫ (L S × L S) ≫ cat := by
      rel_step [pair, prod] (Core.Rel.rpair_rprodMap tail («at» 0 ≫ Λ 𝟙 ≫ elems) (L S) (L S))
    _ = up ≫ L S := by rel_step [up, cat] (catNat S)

end Rel.Programs.ListFix
