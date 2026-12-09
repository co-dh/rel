import Rel.Programs.Prelude
import Rel.Programs.ListFix

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.listFix in
rel_program calcWrapTmp where
    obj N(A) = [A]
    N(S : A ⟶ B) : N A ⟶ N B ≜ L(S)
    g : F(N A, N L⁺ A) ⟶ N L⁺ A ≜ [N(inl), zip N(inr)] N(al)
    theorem pc(R : A ⟶ B, S : B ⟶ D) : L⁺(R S) = L⁺(R) L⁺(S) := calc
      L⁺(R S)
        = := lplusComp(R, S)
      L⁺(R) L⁺(S)
    theorem nc(R : A ⟶ B, S : B ⟶ D, T : N D ⟶ E) : N(R) N(S) T = N(R S) T := calc
      N(R) N(S) T
        = := Fcomp(R, S)
      N(R S) T
    theorem un(S : A ⟶ B) : N(S) up ⊑ up N(S) := calc
      N(S) up
        ⊑ := upLax(S)
      up N(S)

end Rel.Programs
