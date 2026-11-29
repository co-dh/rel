import Rel.Programs.Prelude
import Rel.Diag.Export

/-! 9.9c: a calc whose lines hold `∪`, `∩`, `[R,S]` and `inl`, drawn by `#rel_diagram` (the lines are `≜` unfoldings, so
    nothing here needs a proof). Not in a lake library: `lean` runs it and writes `/data/tmp/diag-exp/*.typ`. -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program diagBranch where
    obj N = 0…2

    R : N ⟶ N ≜ {(0,1)}
    S : N ⟶ N ≜ {(1,2)}
    Ru : N ⟶ N ≜ R ∪ S
    Rm : N ⟶ N ≜ R ∩ S
    Rj : N+N ⟶ N ≜ [R, S]
    theorem uDef : Ru R = (R ∪ S) R := calc
      Ru R
        := ≜ Ru
      (R ∪ S) R
    theorem mDef : S Rm = S (R ∩ S) := calc
      S Rm
        := ≜ Rm
      S (R ∩ S)
    theorem jDef : Rj R = [R, S] R := calc
      Rj R
        := ≜ Rj
      [R, S] R
    theorem inlDef : R inl = R inl := calc
      R inl
        = := ≜ R
      R inl

end Rel.Programs

#rel_diagram Rel.Programs.diagBranch.uDef to "doc/diag/generated/branch.u.typ"
#rel_diagram Rel.Programs.diagBranch.mDef to "doc/diag/generated/branch.m.typ"
#rel_diagram Rel.Programs.diagBranch.jDef to "doc/diag/generated/branch.j.typ"
