import Rel.Programs.ListFix

/-- Close a single Rel `calc` step by unfolding `[ds,*]`, normalizing `≫` associativity / identity /
    `rpair`-to-`rprodMap` folds (matching `Rel.Lang.Embed.denFold`), and trying the cited law `L` in
    `Rel.Lang.Embed.tacStepAt`'s fixed order:
    0. `def`/`rfl` (already closed after unfolding and normalization)
    1. `law` as written (`rw [h]`, `rw [← h]`, `grw +useKAbstract [h]`)
    2. `conv` (conversed via `congrArg flip h` / `Rel.Core.Rel.recip_mono h`)
    3. `law·Z` (lifted by universal tail `Z` via `congrArg (Relation.Comp · Z) h` / `Rel.Core.Rel.comp_mono h (le_refl Z)`)
    4. `conv·Z` (conversed + lifted by universal tail `Z`)
    Each branch normalizes the remaining goal and requires `done` so partial rewrites backtrack. -/
macro "rel_step" "[" ds:term,* "]" L:term : tactic =>
  `(tactic| (
    (try simp only [$[$ds:term],*, Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
      Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
      Rel.Core.Rel.rpair_snd_eq_rprodMap])
    first
      | (first | done | (rfl; done) | (exact le_refl _; done))
      | (have h := $L
         (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
           Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
           Rel.Core.Rel.rpair_snd_eq_rprodMap] at h)
         first
           -- 1. law as written (=, ←, ≤)
           | (rw [h]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           | (rw [← h]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           | (grw +useKAbstract [h]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           -- 2. conversed law (=, ←, ≤)
           | (have hc := congrArg flip h
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hc)
              first
                | (rw [hc]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done))
                | (rw [← hc]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done)))
           | (have hc := Rel.Core.Rel.recip_mono h
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hc)
              grw +useKAbstract [hc]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           -- 3. law lifted by universal tail Z (=, ←, ≤)
           | (have hz {δ} (Z : _root_.Rel _ δ) := congrArg (Relation.Comp · Z) h
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hz)
              first
                | (rw [hz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done))
                | (rw [← hz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done)))
           | (have hz {δ} (Z : _root_.Rel _ δ) := Rel.Core.Rel.comp_mono h (le_refl Z)
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hz)
              grw +useKAbstract [hz]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           -- 4. conversed law lifted by universal tail Z (=, ←, ≤)
           | (have hcz {δ} (Z : _root_.Rel _ δ) := congrArg (Relation.Comp · Z) (congrArg flip h)
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hcz)
              first
                | (rw [hcz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done))
                | (rw [← hcz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done)))
           | (have hcz {δ} (Z : _root_.Rel _ δ) := Rel.Core.Rel.comp_mono (Rel.Core.Rel.recip_mono h) (le_refl Z)
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hcz)
              grw +useKAbstract [hcz]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done)))))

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
    rel_step [] (pairProdMap.rel (A := C.prod D) (graph Prod.fst) (graph Prod.snd ≫ B) A (𝟙 G.El))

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
      rel_step [up.rel, drop1, at0] rfl
    _ ≤ rpair (listRelator.map S ≫ drop1) (listRelator.map S ≫ at0 B ≫ graph fun a => [a]) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      rel_step [] (forkLe.rel (A := A.arr) (B := B.arr) (C := B.arr) (D := B.arr)
        (listRelator.map S) drop1 (at0 B ≫ graph fun a => [a]))
    _ ≤ rpair (drop1 ≫ listRelator.map S) (listRelator.map S ≫ at0 B ≫ graph fun a => [a]) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      rel_step [] (dropOneLax.rel S)
    _ ≤ rpair (drop1 ≫ listRelator.map S) (at0 A ≫ S ≫ graph fun a => [a]) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      rel_step [at0] (headLax.rel S)
    _ = rpair (drop1 ≫ listRelator.map S) (at0 A ≫ (graph fun a => [a]) ≫ listRelator.map S) ≫
          graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
      rel_step [] (tauNat.rel S)
    _ = rpair drop1 (at0 A ≫ graph fun a => [a]) ≫
          (graph fun p : List A.El × List A.El => p.1 ++ p.2) ≫ listRelator.map S := by
      rel_step [] (catFork.rel (C := A.arr) (A := A) (B := B) drop1 (at0 A ≫ graph fun a => [a]) S)
    _ = up.rel ≫ listRelator.map S := by
      rel_step [up.rel, drop1, at0] rfl

/-! 3. `concatNat` (`Rel/Programs/ListFix.lean:179–188`) -/
theorem concatNat {A B : Rel.Obj} (S : _root_.Rel A.El B.El) :
    (graph fun xss => xss.flatten) ≫ listRelator.map S =
      listRelator.map (listRelator.map S) ≫ graph fun xss => xss.flatten := calc
  ((graph fun xss => xss.flatten) ≫ listRelator.map S : _root_.Rel (List (List A.El)) (List B.El))
  _ = (foldDen (E := A.arr) (Rel.Programs.prelude.ran.rel (X0 := Rel.Obj.one) (X1 := A.arr) nilDen)
        (graph fun p => p.1 ++ p.2) ≫ listRelator.map S : _root_.Rel (List (List A.El)) (List B.El)) := by
    rel_step [] (@concatFold.rel A)
  _ = (foldDen (E := A.arr) (Rel.Programs.prelude.ran.rel (X0 := Rel.Obj.one) (X1 := B.arr) nilDen)
        (rprodMap (𝟙 _) (listRelator.map S) ≫ graph fun p => p.1 ++ p.2) : _root_.Rel (List (List A.El)) (List B.El)) := by
    rel_step [] (foldFusion.rel (B := A.arr) (A := A.arr) (C := B.arr)
      (nilDen (A := Rel.Obj.one) (B := A)) (graph fun p => p.1 ++ p.2)
      (nilDen (A := Rel.Obj.one) (B := B)) (rprodMap (𝟙 _) (listRelator.map S) ≫ graph fun p => p.1 ++ p.2)
      (listRelator.map S)
      (nilF.rel («nilF#0» := Rel.Obj.one) S) (catStep.rel S))
  _ = (listRelator.map (listRelator.map S) ≫
        foldDen (E := B.arr) (Rel.Programs.prelude.ran.rel (X0 := Rel.Obj.one) (X1 := B.arr) nilDen)
          (graph fun p => p.1 ++ p.2) : _root_.Rel (List (List A.El)) (List B.El)) := by
    rel_step [] (fmapFusion.rel (A := A.arr) (B := B.arr) (C := B.arr))
  _ = (listRelator.map (listRelator.map S) ≫ graph fun xss => xss.flatten : _root_.Rel (List (List A.El)) (List B.El)) := by
    rel_step [] (@concatFold.rel B)

end Pilot
