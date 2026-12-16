import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.PermConv

/-! The meanings of the rows a Lean-prelude definition runs as (`Prim.isDef`), stated as that definition, in the
    simp set `rel_den`: a program's `den` then meets the definition where its run term holds the row. Not in the
    prelude module itself, whose declarations are Rel only (`progLinter`). -/

namespace Rel.Prelude
open Rel Rel.Prog

variable {A : Obj}

/-- `perm = bagify bagify°`: the arrays `perm` relates are those with one bag (`permDen_iff`, `bagify_perm`); the
    bridge by which a `perm` step of B&dM §6.6 is a law of the surjective map `bagify`. -/
@[rel law] theorem permBag : (perm : A.L ⟶ A.L) = bagify ≫ bagify° := by
  unfold perm snoc cat
  rw [Prog.snocRow, Prog.catRow]
  unfold nil
  rw [Prog.nilGraph]
  simp only [rel_den, rel_hom]
  refine Eq.trans ?_ ((Core.Rel.ext fun xs ys => Lang.permDen_iff xs ys).trans Lang.bagify_perm.symm)
  refine Core.Rel.ext fun xs ys => ?_
  unfold Lang.permDen
  rw [Lang.foldDen_iff, Lang.foldDen_iff]
  simp [Lang.nilDen, Core.Rel.graph, Function.flip_def]

/-- `perm ∋ = ∋`: a permutation has the members of the array (B&dM p.155 `b inlist x ⟺ b inlist perm(x)`); pointwise
    as `snocBagify`, since the list `∋` does not factor through `bagify` (`List.Perm.mem_iff`). -/
@[rel law] theorem permMem : (perm : A.L ⟶ A.L) ≫ «∋» = «∋» := by
  rw [permBag]
  change (Lang.bagifyDen ≫ Lang.bagifyDen°) ≫ _ = _
  rw [Lang.bagify_perm]
  exact Core.Rel.ext fun xs a => ⟨fun ⟨_, hp, h⟩ => (hp.mem_iff (a := a)).2 h, fun h => ⟨xs, List.Perm.refl _, h⟩⟩

/-- The row `sum` at `long` is the fold `sum`: a call to `sum` runs as the row, so its `den` meets `sumAt`. -/
@[rel_den] theorem sumAt_long : Lang.sumAt Obj.long = sum := by
  rw [Lang.sumAt, Lang.sumDen_fold (by decide)]; unfold sum; simp only [rel_den, rel_hom]
  funext xs w; apply propext; rw [Lang.foldDen_start, Lang.foldDen_start]
  refine exists_congr fun v => and_congr_left' ?_
  simp [Singleton.singleton, lit]; rfl

/-- The row `τ` then `setify` is `τ` (`Λ 𝟙`): a call to `τ` runs as the row, so its `den` meets the row's singleton.
    Stated at `τ`'s body, which the `den` simp unfolds. -/
theorem tau_den : Relation.Comp (Core.Rel.graph fun a : A.El => ([a] : (Obj.arr A).El))
    (Relation.Comp (Lang.lamDen (Lang.memDen (A := A))) (flip Lang.elemsDen)) = Relation.Comp (Lang.lamDen (@Eq A.El)) (flip Lang.elemsDen) := by
  funext a s; apply propext
  constructor
  · rintro ⟨_, h1, h⟩; cases h1
    exact (Lang.lamSet_iff _ _ _).2 fun b => ((Lang.lamSet_iff _ _ _).1 h b).trans (List.mem_singleton.trans eq_comm)
  · intro h
    exact ⟨[a], rfl, (Lang.lamSet_iff _ _ _).2 fun b => ((Lang.lamSet_iff _ _ _).1 h b).trans (List.mem_singleton.trans eq_comm).symm⟩

/-- `tau_den` as a simproc: its `graph` binder type `Obj.El ?A` does not unify with the reduced
`List …` simp meets, so `A` is read off `memDen` instead. -/
simproc [rel_den] tauDen (Relation.Comp _ _) :=
  fun e => do
    let_expr Relation.Comp _ _ _ g r := e | return .continue
    unless g.isAppOf ``Core.Rel.graph do return .continue
    let_expr Relation.Comp _ _ _ l _ := r | return .continue
    let_expr Lang.lamDen _ _ m := l | return .continue
    let_expr Lang.memDen A := m | return .continue
    let pf ← Lean.Meta.mkAppOptM ``tau_den #[A]
    let some (_, lhs, rhs) := (← Lean.Meta.inferType pf).eq? | return .continue
    unless ← Lean.Meta.isDefEq lhs e do return .continue
    return .visit { expr := rhs, proof? := pf }

end Rel.Prelude
