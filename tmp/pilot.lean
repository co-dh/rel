import Rel.Programs.ListFix

open Rel.Core Rel.Core.Rel Rel.Lang
open scoped Rel.Core.Rel
open Rel.Programs.listFix
open Rel.Programs.aopA5_2

namespace Pilot

/-! 1. `prodCross` (`Rel/Programs/ListFix.lean:25–28`) -/
theorem prodCross {C E D G : Rel.Obj} (A : _root_.Rel C.El E.El) (B : _root_.Rel D.El G.El) :
    rprodMap (𝟙 C.El) B ≫ rprodMap A (𝟙 G.El) = rprodMap A B := calc
  rprodMap (𝟙 C.El) B ≫ rprodMap A (𝟙 G.El)
  _ = rprodMap A B := by
    rw [← rpair_fst_eq_rprodMap, pairProdMap.rel (A := C.prod D),
      Relation.comp_assoc, Relation.comp_eq, rpair_comp_eq_rprodMap]

/-! 2. `upLax` (`Rel/Programs/ListFix.lean:124–140`) -/
theorem upLax {A B : Rel.Obj} (S : _root_.Rel A.El B.El) :
    listRelator.map S ≫ up.rel ≤ up.rel ≫ listRelator.map S := by
  let drop1 {X : Rel.Obj} : _root_.Rel (List X.El) (List X.El) :=
    Rel.Programs.prelude.drop.rel
      (Rel.Rep.rep
        (Gen.relV Rel.Obj.one (Rel.Obj.atom Rel.QAtomicType.i64) (USize.ofNat 1)
            (Gen.oneV false (USize.ofNat 1))
            (Gen.atom Rel.QAtomicType.i64 (USize.ofNat 1) [1] rfl)).1)
  let at0 (X : Rel.Obj) : _root_.Rel (List X.El) X.El :=
    rpair Eq
        (⊤ ≫
          Rel.Rep.rep
            (Gen.relV (Rel.Obj.atom Rel.QAtomicType.i64) (Rel.Obj.atom Rel.QAtomicType.i64) (USize.ofNat 1)
                (Gen.atom Rel.QAtomicType.i64 (USize.ofNat 1) [0] rfl)
                (Gen.atom Rel.QAtomicType.i64 (USize.ofNat 1) [0] rfl)).1) ≫
      atOn X (Rel.Obj.atom Rel.QAtomicType.i64)
  calc listRelator.map S ≫ up.rel
    _ = listRelator.map S ≫ rpair drop1 (at0 B ≫ graph fun a => [a]) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      simp only [up.rel, drop1, at0, Relation.comp_assoc]
    _ ≤ rpair (listRelator.map S ≫ drop1) (listRelator.map S ≫ at0 B ≫ graph fun a => [a]) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      have h {R1 R2} {δ} (Z : _root_.Rel _ δ) :=
        comp_mono (forkLe.rel (A := A.arr) (B := B.arr) (C := B.arr) (D := B.arr) (listRelator.map S) R1 R2) (le_refl Z)
      simp only [Relation.comp_assoc] at h
      grw [h]
    _ ≤ rpair (drop1 ≫ listRelator.map S) (listRelator.map S ≫ at0 B ≫ graph fun a => [a]) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      grw [dropOneLax.rel S]
    _ ≤ rpair (drop1 ≫ listRelator.map S) (at0 A ≫ S ≫ graph fun a => [a]) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      have h {δ} (Z : _root_.Rel _ δ) := comp_mono (headLax.rel S) (le_refl Z)
      simp only [Relation.comp_assoc] at h
      simp only [at0, Relation.comp_assoc]
      grw [h]
    _ = rpair (drop1 ≫ listRelator.map S) (at0 A ≫ (graph fun a => [a]) ≫ listRelator.map S) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      rw [← tauNat.rel S]
    _ = rpair drop1 (at0 A ≫ graph fun a => [a]) ≫
          (graph fun p : List A.El × List A.El => p.1 ++ p.2) ≫ listRelator.map S := by
      simpa only [Relation.comp_assoc] using
        catFork.rel (C := A.arr) (A := A) (B := B) drop1 (at0 A ≫ graph fun a => [a]) S
    _ = up.rel ≫ listRelator.map S := by
      simp only [up.rel, drop1, at0, Relation.comp_assoc]

/-! 3. `concatNat` (`Rel/Programs/ListFix.lean:179–188`) -/
theorem concatNat {A B : Rel.Obj} (S : _root_.Rel A.El B.El) :
    (graph fun xss => xss.flatten) ≫ listRelator.map S =
      listRelator.map (listRelator.map S) ≫ graph fun xss => xss.flatten := calc
  ((graph fun xss => xss.flatten) ≫ listRelator.map S : _root_.Rel (List (List A.El)) (List B.El))
  _ = (foldDen (E := A.arr) (Rel.Programs.prelude.ran.rel (X0 := Rel.Obj.one) (X1 := A.arr) nilDen)
        (graph fun p => p.1 ++ p.2) ≫ listRelator.map S : _root_.Rel (List (List A.El)) (List B.El)) := by
    rw [← @concatFold.rel A]
  _ = (foldDen (E := A.arr) (Rel.Programs.prelude.ran.rel (X0 := Rel.Obj.one) (X1 := B.arr) nilDen)
        (rprodMap (𝟙 _) (listRelator.map S) ≫ graph fun p => p.1 ++ p.2) : _root_.Rel (List (List A.El)) (List B.El)) := by
    exact foldFusion.rel (B := A.arr) (A := A.arr) (C := B.arr)
      (nilDen (A := Rel.Obj.one) (B := A)) (graph fun p => p.1 ++ p.2)
      (nilDen (A := Rel.Obj.one) (B := B)) (rprodMap (𝟙 _) (listRelator.map S) ≫ graph fun p => p.1 ++ p.2)
      (listRelator.map S)
      (nilF.rel («nilF#0» := Rel.Obj.one) S) (catStep.rel S)
  _ = (listRelator.map (listRelator.map S) ≫
        foldDen (E := B.arr) (Rel.Programs.prelude.ran.rel (X0 := Rel.Obj.one) (X1 := B.arr) nilDen)
          (graph fun p => p.1 ++ p.2) : _root_.Rel (List (List A.El)) (List B.El)) := by
    rw [← fmapFusion.rel (A := A.arr) (B := B.arr) (C := B.arr)]; rfl
  _ = (listRelator.map (listRelator.map S) ≫ graph fun xss => xss.flatten : _root_.Rel (List (List A.El)) (List B.El)) := by
    rw [@concatFold.rel B]; rfl

end Pilot
