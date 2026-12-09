import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA6_6e_Quicksort

/-! # Laws of freyd §6.6 (`AOP/A6_6e_Quicksort.lean`), in Rel -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA6_6e_Quicksort where
    -- p.154 join(x,a,y) = x ⧺ [a] ⧺ y, on the left-nested triple `([α]×α)×[α]`
    join : ([A]×A)×[A] ⟶ [A] ≜ (snoc×𝟙)cat
    -- p.155 check'(R): (x,a,y) with b R a for every b in x and a R b for every b in y (R a parameter, not only ≤)
    check'(R : A ⟶ A) : ([A]×A)×[A] ⟶ ([A]×A)×[A] ≜ dom(π₁⟨π₂,π₁⟩cor(R°/∋)) ∩ dom(⟨π₁π₂,π₂⟩cor(R/∋))
    -- p.378 join_perm
    theorem joinPerm : join perm = ((perm×𝟙)×perm) join perm by Rel.Lang.Tm.joinPerm_den
    -- `perm.rel`'s seed `𝟙 ∩ nil°nil` and `permDen`'s `nil` have one range, so `foldDen_iff` carries `permDen_iff` over
    lean theorem permIff {B : Obj} (xs ys : List B.El) : perm.rel xs ys ↔ xs.Perm ys := by
      refine Iff.trans ?_ (Rel.Lang.permDen_iff xs ys)
      unfold perm.rel Rel.Lang.permDen
      rw [Rel.Lang.foldDen_iff, Rel.Lang.foldDen_iff]
      refine exists_congr fun l => exists_congr fun hl =>
        and_congr ?_ (and_congr_left' (forall₂_congr fun t ht => ?_))
      · simp [Rel.Lang.nilDen, Core.Rel.graph, Core.Rel.inter_apply, Core.Rel.comp_apply]
      · simp [Core.Rel.graph, Core.Rel.comp_apply, Core.Rel.rprodMap, Core.Rel.rpair]
    lean theorem joinPerm' {B : Obj} :
        aopA6_6e_Quicksort.join.rel (X0 := B) ≫ perm.rel =
          (Core.Rel.rprodMap (Core.Rel.rprodMap perm.rel (𝟙 _)) perm.rel ≫ aopA6_6e_Quicksort.join.rel) ≫
            perm.rel := by
      refine Core.Rel.ext fun ⟨⟨x, a⟩, y⟩ z => ?_
      delta aopA6_6e_Quicksort.join.rel
      simp only [Core.Rel.comp_apply, Core.Rel.rprodMap, Core.Rel.rpair,
        Core.Rel.graph, Prod.exists, aopA6_6e_Quicksort.permIff, exists_eq_left, exists_and_left, and_assoc,
        exists_eq_left']
      rw [show x ++ [a] ++ y = x ++ a :: y by simp, Rel.Lang.joinPerm_core]
      constructor
      · rintro ⟨x', y', hx, hy, h⟩
        exact ⟨x' ++ a :: y', ⟨x', hx, y', hy, by simp⟩, h⟩
      · rintro ⟨b, ⟨x', hx, y', hy, rfl⟩, h⟩
        exact ⟨x', y', hx, hy, by simpa using h⟩
    -- p.155 check'_perm
    theorem checkPerm(R : A ⟶ A) : check'(R) ((perm×𝟙)×perm) = ((perm×𝟙)×perm) check'(R) by Rel.Lang.Tm.checkPerm_den  -- Freyd.Alg.RelSet.Sort.check'_perm, 06-recursive.typ:390
    -- p.155 base(a) = ([], a, [])
    base : A ⟶ ([A]×A)×[A] ≜ ⟨⟨nil,𝟙⟩,nil⟩
    theorem splitBase(R : A ⟶ A) : base ⊑ τ elems perm join° check'(R) by Rel.Lang.Tm.splitBase_den  -- Freyd.Alg.RelSet.Sort.split_base, 06-recursive.typ:422
    -- `check'(R)` at a point, the reading `checkPerm'` and `splitBase'` share (as `Tm.checkT_den` for the Tm forms)
    lean theorem check'Iff {B : Obj} (R : _root_.Rel B.El B.El) (p q : (List B.El × B.El) × List B.El) :
        check'.rel R p q ↔ p = q ∧ (∀ c ∈ p.1.1, R c p.1.2) ∧ (∀ c ∈ p.2, R p.1.2 c) := by
      obtain ⟨⟨x, a⟩, y⟩ := p
      delta aopA6_6e_Quicksort.check'.rel
      simp [Core.Rel.comp_apply, Core.Rel.graph, Core.Rel.rpair, Core.Rel.inter_apply, Function.flip_def,
        Rel.Lang.memDen]
      constructor
      · rintro ⟨⟨rfl, ⟨-, h1, -⟩, -, -⟩, -, ⟨-, h2, -⟩, -, -⟩
        exact ⟨rfl, fun c hc => Classical.byContradiction fun hn => h1 c hc hn hc,
          fun c hc => Classical.byContradiction fun hn => h2 c hc hn hc⟩
      · rintro ⟨rfl, h1, h2⟩
        have f1 : ∀ c, Rel.Lang.listMem B.El x c → ¬R c a → ¬Rel.Lang.listMem B.El x c := fun c hc hn => absurd (h1 c hc) hn
        have f2 : ∀ c, Rel.Lang.listMem B.El y c → ¬R a c → ¬Rel.Lang.listMem B.El y c := fun c hc hn => absurd (h2 c hc) hn
        exact ⟨⟨rfl, ⟨rfl, f1, f1⟩, f1, rfl⟩, rfl, ⟨rfl, f2, f2⟩, f2, rfl⟩
    lean theorem checkPerm' {B : Obj} (R : _root_.Rel B.El B.El) :
        check'.rel R ≫ Core.Rel.rprodMap (Core.Rel.rprodMap perm.rel (𝟙 B.El)) perm.rel =
          Core.Rel.rprodMap (Core.Rel.rprodMap perm.rel (𝟙 B.El)) perm.rel ≫ check'.rel R := by
      refine Core.Rel.ext fun p q => ?_
      simp only [Core.Rel.comp_apply, aopA6_6e_Quicksort.check'Iff, Core.Rel.rprodMap, aopA6_6e_Quicksort.permIff]
      constructor
      · rintro ⟨_, ⟨rfl, h1, h2⟩, ⟨hx, ha⟩, hy⟩
        exact ⟨q, ⟨⟨hx, ha⟩, hy⟩, rfl, fun c hc => ha ▸ h1 c (hx.mem_iff.2 hc), fun c hc => ha ▸ h2 c (hy.mem_iff.2 hc)⟩
      · rintro ⟨_, ⟨⟨hx, ha⟩, hy⟩, rfl, h1, h2⟩
        exact ⟨p, ⟨rfl, fun c hc => ha ▸ h1 c (hx.mem_iff.1 hc), fun c hc => ha ▸ h2 c (hy.mem_iff.1 hc)⟩, ⟨hx, ha⟩, hy⟩
    -- `τ elems` is the singleton array `[a]`, as `Prim.den_tau` reads `τ`
    lean theorem splitBase' {B : Obj} (R : _root_.Rel B.El B.El) :
        base.rel (X0 := B) ≤ Core.Rel.graph (fun a => [a]) ≫ perm.rel ≫ join.rel° ≫ check'.rel R := fun a q h => by
      obtain rfl : q = (([], a), []) := by
        delta aopA6_6e_Quicksort.base.rel at h
        simpa [Rel.Lang.nilDen, Core.Rel.rpair, Core.Rel.graph, Prod.ext_iff, eq_comm] using h
      refine ⟨[a], rfl, [a], (aopA6_6e_Quicksort.permIff _ _).2 (List.Perm.refl _), (([], a), []), ?_,
        (aopA6_6e_Quicksort.check'Iff _ _ _).2 ⟨rfl, by simp, by simp⟩⟩
      delta aopA6_6e_Quicksort.join.rel
      exact ⟨([a], []), ⟨⟨([], a), rfl, rfl⟩, rfl⟩, rfl⟩

-- not ported: flatten_ordered (06-recursive.typ:354), quicksort (342): element ∀ over `tree A` (`flatten`, `inordered`, `check`, `fork` are folds over the recursive datatype `tree A ::= null | fork(tree A, A, tree A)`, which rel does not have)
-- not ported: check_flatten (366), split_proviso (401): `flatten`/`check`/`fork` are over `tree A`
-- not ported: split_step (434): host `List`/`Nat`/`Decidable` (step by `if R a b`), `embed`/`list⁺` object
-- not ported: split_cata (411): `embed ⦇base, step⦈` is a fold on the non-empty list `list⁺ A`, which rel does not have

-- not ported: qsort_rec (445): `X = (⦇nil, split°⦈)° flatten` is a fold over `tree A`, which rel does not have

end Rel.Programs
