import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA6_6b_SortConcrete

/-! # Selection sort, fully concrete (freyd `AOP/A6_6b_SortConcrete.lean`, B&dM §6.6)

The prelude folds over `snoc`, so freyd's `ok cons` is `K snoc` with `K : [α]×α ⟶ [α]×α` (the book's `ok`, "the element
is below every element of the array"), and `perm` is a parameter `P` with the two facts the proof reads of it: `K` commutes
with `P×𝟙` (Ex 6.22) and `snoc P = (P×𝟙) snoc P` (the snoc branch of `perm`'s fold). This is the stronger form of the rows,
`P = perm`, `K = ok` an instance, and `select` any `S : [α] ⟶ [α]×α`. The seed is any `e : 1 ⟶ [α]`, `nil` an instance. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA6_6b_SortConcrete where
    -- B&dM p.152 ok(Q): (xs, a) with x Q a for every x in xs (the snoc form of the book's `ok cons`)
    ok(Q : A ⟶ A) : [A]×A ⟶ [A]×A ≜ dom(⟨π₂,π₁⟩cor(Q°/∋))
    theorem orderedCata(Q : A ⟶ A) : ordered(Q) = ⦇nil, ok(Q) snoc⦈ by Rel.Lang.Tm.orderedCata_den  -- Freyd.Alg.RelSet.Sort.ordered_cata, 06-recursive.typ:295
    theorem selectProviso(P : [A] ⟶ [A], K : [A]×A ⟶ [A]×A, S : [A] ⟶ [A]×A) if K (P×𝟙) = (P×𝟙) K, snoc P = ((P×𝟙) snoc) P, S° ⊑ (K snoc) P then (P×𝟙) S° ⊑ (K snoc) P by Rel.Lang.Tm.selectProviso_den  -- Freyd.Alg.RelSet.Sort.select_proviso, 06-recursive.typ:317
    theorem selectionSort(P : [A] ⟶ [A], O : [A] ⟶ [A], K : [A]×A ⟶ [A]×A, S : [A] ⟶ [A]×A, e : 1 ⟶ [A]) if P° = P, O ⊑ 𝟙, O = ⦇e, K snoc⦈, K (P×𝟙) = (P×𝟙) K, snoc P = ((P×𝟙) snoc) P, e ⊑ e P, S° ⊑ (K snoc) P then ⦇e, S°⦈° ⊑ P O by Rel.Lang.Tm.selectionSort_den  -- Freyd.Alg.RelSet.Sort.selection_sort, 06-recursive.typ:308
    theorem sortRec(S : [A] ⟶ [A]×A, e : 1 ⟶ [A]) : ⦇e, S°⦈° = e° nil ∪ ((S (⦇e, S°⦈°×𝟙)) snoc) by Rel.Lang.Tm.sortRec_den  -- Freyd.Alg.RelSet.Sort.sort_rec, 06-recursive.typ:330
    lean theorem selectProviso' {B : Obj} (P : _root_.Rel (List B.El) (List B.El))
        (K : _root_.Rel (List B.El × B.El) (List B.El × B.El)) (S : _root_.Rel (List B.El) (List B.El × B.El))
        (hK : K ≫ Core.Rel.rprodMap P (𝟙 _) = Core.Rel.rprodMap P (𝟙 _) ≫ K)
        (hs : Core.Rel.graph (fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P =
          (Core.Rel.rprodMap P (𝟙 _) ≫ Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P)
        (hsel : S° ≤ (K ≫ Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P) :
        Core.Rel.rprodMap P (𝟙 _) ≫ S° ≤ (K ≫ Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P :=
      Rel.Lang.selectProviso_core hK hs hsel
    lean theorem selectionSort' {B : Obj} (P O : _root_.Rel (List B.El) (List B.El))
        (K : _root_.Rel (List B.El × B.El) (List B.El × B.El)) (S : _root_.Rel (List B.El) (List B.El × B.El))
        (e : _root_.Rel Obj.one.El (List B.El)) (hP : P° = P) (hOid : O ≤ 𝟙 _)
        (hO : O = Rel.Lang.foldDen (V := B.arr) (E := B) (𝟙 _ ⊓ e° ≫ e)
          (K ≫ Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2]))
        (hK : K ≫ Core.Rel.rprodMap P (𝟙 _) = Core.Rel.rprodMap P (𝟙 _) ≫ K)
        (hs : Core.Rel.graph (fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P =
          (Core.Rel.rprodMap P (𝟙 _) ≫ Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P)
        (he : e ≤ e ≫ P) (hsel : S° ≤ (K ≫ Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P) :
        (Rel.Lang.foldDen (V := B.arr) (E := B) (𝟙 _ ⊓ e° ≫ e) S°)° ≤ P ≫ O := by
      have hf : Rel.Lang.foldDen (V := B.arr) (E := B) (𝟙 _ ⊓ e° ≫ e) S° ≤
          Rel.Lang.foldDen (V := B.arr) (E := B) (𝟙 _ ⊓ e° ≫ e)
            (K ≫ Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2]) ≫ P := by
        refine Rel.Lang.foldDen_le_comp ?_ ?_
        · rintro w ⟨_, -, m, -, hw⟩
          obtain ⟨v, hv, hPv⟩ := he m w hw
          exact ⟨v, ⟨v, rfl, m, hv, hv⟩, hPv⟩
        · intro v u x w hS hG
          exact aopA6_6b_SortConcrete.selectProviso' P K S hK hs hsel (v, x) w ⟨(u, x), ⟨hS, rfl⟩, hG⟩
      intro xs w h
      obtain ⟨u, hu, hPu⟩ := hf w xs h
      rw [← hO] at hu
      obtain rfl : w = u := hOid w u hu
      exact ⟨w, (congrFun (congrFun hP xs) w).mp hPu, hu⟩
    lean theorem sortRec' {B : Obj} (S : _root_.Rel (List B.El) (List B.El × B.El))
        (e : _root_.Rel Obj.one.El (List B.El)) :
        (Rel.Lang.foldDen (V := B.arr) (E := B) (𝟙 _ ⊓ e° ≫ e) S°)° =
          (e° ≫ Rel.Lang.nilDen (A := Obj.one) (B := B)) ⊔
            (S ≫ Core.Rel.rprodMap (Rel.Lang.foldDen (V := B.arr) (E := B) (𝟙 _ ⊓ e° ≫ e) S°)° (𝟙 _)) ≫
              Core.Rel.graph fun p : List B.El × B.El => p.1 ++ [p.2] := by
      refine Core.Rel.ext fun w xs => ?_
      obtain ⟨l, rfl⟩ : ∃ l, xs = List.reverse l := ⟨xs.reverse, (List.reverse_reverse xs).symm⟩
      cases l with
      | nil =>
        show Rel.Lang.foldDen (V := B.arr) (E := B) _ _ [] w ↔ _
        rw [Rel.Lang.foldDen_empty]
        simp only [List.reverse_nil, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.inter_apply,
          Core.Rel.graph, Function.flip_def, Rel.Lang.nilDen]
        constructor
        · rintro ⟨_, -, m, -, hw⟩
          exact Or.inl ⟨m, hw, trivial⟩
        · rintro (⟨m, hw, -⟩ | ⟨_, -, h⟩)
          · exact ⟨w, rfl, m, hw, hw⟩
          · exact absurd h (by simp)
      | cons a L =>
        rw [List.reverse_cons]
        show Rel.Lang.foldDen (V := B.arr) (E := B) _ _ (L.reverse ++ [a]) w ↔ _
        rw [Rel.Lang.foldDen_snoc]
        simp only [Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.graph, Core.Rel.rprodMap,
          Function.flip_def, Rel.Lang.nilDen, Prod.exists]
        constructor
        · rintro ⟨u, hu, hS⟩
          exact Or.inr ⟨L.reverse, a, ⟨u, a, hS, hu, rfl⟩, rfl⟩
        · rintro (⟨m, -, h⟩ | ⟨L', x', ⟨u, y, hS, hf, rfl⟩, h⟩)
          · exact absurd h (by simp)
          · obtain ⟨rfl, rfl⟩ := List.append_inj' h.symm rfl |>.imp id fun h => (List.cons.inj h).1
            exact ⟨u, hf, hS⟩


end Rel.Programs
