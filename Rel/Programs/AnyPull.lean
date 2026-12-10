import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.Along
import Rel.Lang.Laws.Map

/-! # q's `any … by` on a pulled-back predicate: Frobenius T3′ (`doc/rel-architecture.zh.typ`, use 1 of `∃_f`)

`c : N ⟶ K` sends a row position to its group, `Q ⊑ 𝟙_K` is a set of groups. `pull(c, Q)` keeps the rows whose group is
in `Q`, and `any(c, …)` takes their groups back: for a simple `c` that is `ran(c) ∩ Q` (T3′). `anyPullRan` writes the
same set as `ran(c) ∩ Q`. Rows 0 1 | 2 3 | 4 5 fall in groups A B C and `Q = {A, C}`, so A and C remain. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program anyPull where
    obj K = {A,B,C}                               -- the groups
    obj N = 0…5                                   -- the row positions

    c : N ⟶ K ≜ {(0,A),(1,A),(2,B),(3,B),(4,C),(5,C)}   -- the group of each row
    Q : K ⟶ K ≜ {(A,A),(C,C)}                           -- the groups kept

    out : K ⟶ K ≜ any(c, pull(c, Q))
    test out = {(A,A),(C,C)}
    theorem qCorefl : Q ⊑ 𝟙 by Rel.Lang.Tm.corefl_tab
    theorem cSimple : c° c ⊑ 𝟙 by Rel.Lang.Tm.simple_tab
    -- the rows of a literal are its listed pairs (`Tab.mem_of_rep`), decided by the kernel
    lean theorem qCorefl' : Q ≤ 𝟙 _ := fun a b h => by
      delta Q.rel at h; refine (show ∀ p ∈ _, Prod.fst p = p.2 from ?_) _ (Rel.Lang.Tab.mem_of_rep h); rows_decide
    lean theorem cSimple' : c° ≫ c ≤ 𝟙 _ := fun b b' ⟨a, h, h'⟩ => by
      delta c.rel at h h'; refine (show ∀ p ∈ _, ∀ q ∈ _, Prod.fst p = Prod.fst q → p.2 = q.2 from ?_)
        _ (Rel.Lang.Tab.mem_of_rep h) _ (Rel.Lang.Tab.mem_of_rep h') rfl; rows_decide
    theorem ranLaw if Q ⊑ 𝟙, c° c ⊑ 𝟙 then out = ran(c) ∩ Q by Rel.Lang.Tm.anyCall_pullCall_den
    -- `X0`, `X1` named: the rows are typed at `Int64`, which `Obj.El ?X` does not unify with
    lean theorem ranLaw' (hQ : Q ≤ 𝟙 _) (hc : c° ≫ c ≤ 𝟙 _) : out = ran (X0 := .atom .i64) (X1 := .atom .i64) c ⊓ Q :=
      Rel.Lang.any_pull_rel hQ hc
    -- `ranLaw`'s `if`s are `qCorefl` and `cSimple`
    lean theorem ranMeet'  : Eq ⊓ c.rel° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°)° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°) ≫ c.rel = Eq ⊓ c.rel° ≫ c.rel ⊓ Q.rel := calc
        (Eq ⊓ c.rel° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°)° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°) ≫ c.rel : _root_.Rel Int64 Int64)
        _ = (Eq ⊓ c.rel° ≫ c.rel ⊓ Q.rel : _root_.Rel Int64 Int64) := by rel_step [] (ranLaw.rel (by rel_step [] (qCorefl.rel)) (by rel_step [] (cSimple.rel)))

open Rel.Programs.prelude in
rel_program anyPullRan where
    obj K = {A,B,C}
    obj N = 0…5

    c : N ⟶ K ≜ {(0,A),(1,A),(2,B),(3,B),(4,C),(5,C)}
    Q : K ⟶ K ≜ {(A,A),(C,C)}

    out : K ⟶ K ≜ ran(c) ∩ Q
    test out = {(A,A),(C,C)}
    theorem qCorefl : Q ⊑ 𝟙 by Rel.Lang.Tm.corefl_tab
    theorem cSimple : c° c ⊑ 𝟙 by Rel.Lang.Tm.simple_tab
    lean theorem qCorefl' : Q ≤ 𝟙 _ := fun a b h => by
      delta Q.rel at h; refine (show ∀ p ∈ _, Prod.fst p = p.2 from ?_) _ (Rel.Lang.Tab.mem_of_rep h); rows_decide
    lean theorem cSimple' : c° ≫ c ≤ 𝟙 _ := fun b b' ⟨a, h, h'⟩ => by
      delta c.rel at h h'; refine (show ∀ p ∈ _, ∀ q ∈ _, Prod.fst p = Prod.fst q → p.2 = q.2 from ?_)
        _ (Rel.Lang.Tab.mem_of_rep h) _ (Rel.Lang.Tab.mem_of_rep h') rfl; rows_decide
    theorem pullLaw if Q ⊑ 𝟙, c° c ⊑ 𝟙 then any(c, pull(c, Q)) = out by Rel.Lang.Tm.anyCall_pullCall_den
    lean theorem pullLaw' (hQ : Q ≤ 𝟙 _) (hc : c° ≫ c ≤ 𝟙 _) :
        any (X0 := .atom .i64) (X1 := .atom .i64) c (pull (X0 := .atom .i64) (X1 := .atom .i64) c Q) = out :=
      Rel.Lang.any_pull_rel hQ hc
    -- `pullLaw`'s `if`s are `qCorefl` and `cSimple`
    lean theorem anyPull'  : Eq ⊓ c.rel° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°)° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°) ≫ c.rel = out.rel := calc
        (Eq ⊓ c.rel° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°)° ≫ (Eq ⊓ c.rel ≫ Q.rel ≫ Q.rel° ≫ c.rel°) ≫ c.rel : _root_.Rel Int64 Int64)
        _ = (out.rel : _root_.Rel Int64 Int64) := by rel_step [out] (pullLaw.rel (by rel_step [] (qCorefl.rel)) (by rel_step [] (cSimple.rel)))

end Rel.Programs
