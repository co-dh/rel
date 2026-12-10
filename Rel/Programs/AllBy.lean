import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.Along
import Rel.Lang.Laws.Map

/-! # q's `all … by`: every row of a group satisfies `P` (`doc/rel-architecture.zh.typ`, use 2 of `∀_f`)

`f : N ⟶ K` sends a row position to its group, `P ⊑ 𝟙_N` is the set of passing rows. `all(f, P)` is the set of groups
of `ran f` all of whose rows pass; it is written with `−` (`¬∃¬`, prelude), `allByDiv` writes the same set with `\`.
Each program's theorem ties its form to the other's by T5's `\` corollary, `Tm.allCall_ldiv_den`.
Rows 0 1 | 2 3 | 4 5 fall in groups A B C, and row 5 fails, so only A and B pass. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program allBy where
    obj K = {A,B,C}                               -- the groups
    obj N = 0…5                                   -- the row positions

    f : N ⟶ K ≜ {(0,A),(1,A),(2,B),(3,B),(4,C),(5,C)}   -- the group of each row
    P : N ⟶ N ≜ {(0,0),(1,1),(2,2),(3,3),(4,4)}         -- the rows that pass

    out : K ⟶ K ≜ all(f, P)
    test out = {(A,A),(B,B)}
    theorem pCorefl : P ⊑ 𝟙 by Rel.Lang.Tm.corefl_tab
    -- the rows of a literal are its listed pairs (`Tab.mem_of_rep`), decided by the kernel
    lean theorem pCorefl' : P ≤ 𝟙 _ := fun a b h => by
      delta allBy.P.rel at h; refine (show ∀ p ∈ _, Prod.fst p = p.2 from ?_) _ (Rel.Lang.Tab.mem_of_rep h); rows_decide
    theorem divLaw if P ⊑ 𝟙 then ran(f) ∩ (f \ (P f)) = out by Rel.Lang.Tm.allCall_ldiv_den
    lean theorem divLaw' (hP : P ≤ 𝟙 _) : ran (X0 := .atom .i64) (X1 := .atom .i64) f ⊓ Core.Rel.ldiv f (P ≫ f) = out :=
      ((Rel.Lang.all_rel hP).trans (by rw [Core.Rel.every, ← inf_assoc, inf_of_le_left inf_le_left]; rfl)).symm
    -- `divLaw`'s `if` is `pCorefl`
    lean theorem divForm'  : Eq ⊓ f.rel° ≫ f.rel ⊓ @Lang.ldivDen (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) f.rel (allBy.P.rel ≫ f.rel) (Relation.Comp (β := Fin (USize.ofNat 3).toNat) (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))° (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))) (Relation.Comp (β := Fin (USize.ofNat 3).toNat) (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))° (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))) = out.rel := calc
        (Eq ⊓ f.rel° ≫ f.rel ⊓ @Lang.ldivDen (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) f.rel (allBy.P.rel ≫ f.rel) (Relation.Comp (β := Fin (USize.ofNat 3).toNat) (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))° (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))) (Relation.Comp (β := Fin (USize.ofNat 3).toNat) (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))° (Core.Rel.graph (@ValsB.row false (Obj.atom QAtomicType.i64) (USize.ofNat 3) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 3) [680564733841876926945195958937245974528] (id (Eq.refl true))).1))) : _root_.Rel Int64 Int64)
        _ = (out.rel : _root_.Rel Int64 Int64) := by rel_step [] (divLaw.rel (by rel_step [] (pCorefl.rel)))

open Rel.Programs.prelude in
rel_program allByDiv where
    obj K = {A,B,C}
    obj N = 0…5

    f : N ⟶ K ≜ {(0,A),(1,A),(2,B),(3,B),(4,C),(5,C)}
    P : N ⟶ N ≜ {(0,0),(1,1),(2,2),(3,3),(4,4)}

    out : K ⟶ K ≜ ran(f) ∩ (f \ (P f))
    test out = {(A,A),(B,B)}
    theorem pCorefl : P ⊑ 𝟙 by Rel.Lang.Tm.corefl_tab
    -- the rows of a literal are its listed pairs (`Tab.mem_of_rep`), decided by the kernel
    lean theorem pCorefl' : P ≤ 𝟙 _ := fun a b h => by
      delta allByDiv.P.rel at h; refine (show ∀ p ∈ _, Prod.fst p = p.2 from ?_) _ (Rel.Lang.Tab.mem_of_rep h); rows_decide
    theorem allLaw if P ⊑ 𝟙 then out = all(f, P) by Rel.Lang.Tm.allCall_ldiv_den
    -- `out`'s `\` is bounded by `K`'s universe; `ran_inf_ldivDen` drops the bound
    lean theorem allLaw' (hP : P ≤ 𝟙 _) : out = all (X0 := .atom .i64) (X1 := .atom .i64) f P :=
      Rel.Lang.ran_inf_ldivDen.trans
        ((Rel.Lang.all_rel hP).trans (by rw [Core.Rel.every, ← inf_assoc, inf_of_le_left inf_le_left])).symm
    -- `allLaw`'s `if` is `pCorefl`
    lean theorem allForm'  : out.rel = @allBy.Rel.Programs.prelude.all.num.«2».«2».rel (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) f.rel allByDiv.P.rel := calc
        (out.rel : _root_.Rel Int64 Int64)
        _ = (@allBy.Rel.Programs.prelude.all.num.«2».«2».rel (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) f.rel allByDiv.P.rel : _root_.Rel Int64 Int64) := by rel_step [] (allLaw.rel (by rel_step [] (pCorefl.rel)))

end Rel.Programs
