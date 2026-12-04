module

public import Rel.Lang.PlanSoundRowNative
public import Rel.Lang.RowB.UncatB

@[expose] public section

/-! # `RowSound` of the split rows: `uncat`, `prefix`, `suffix` -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

/-! ## `uncat` (`Tab.uncat`, `uncatB`) -/

private theorem growsUncat {I} [FunsClosed I] (B : Obj) (n : Nat) (X : Cols) : Grows I (uncatB B n X) := by
  change Grows I (funV n X [] fun n X _ => uncatBody B n X)
  exact Grows.funV fun n X _ => Grows.uncatBody B n X

private theorem pushesUncatBody (B : Obj) (n : Nat) (X : Cols) : Pushes 2 (uncatBody B n X) := by
  unfold uncatBody
  have hz := Nat.zero_le
  refine Pushes.bind (k := 0) (l := 2) ?_ fun ⟨m, lo, hi, f⟩ => ?_
  · unfold arrCol
    split
    · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
    · exact Pushes.throw _
  dsimp only
  refine Pushes.typedBind (Typed.uncatBoundB (hz n) (hz m)) fun _ => ?_
  refine Pushes.typedBind (Typed.mapB (hz n) (hz hi) (hz lo)) fun w1 => ?_
  -- `wordsB`'s `lit` and `canonT` are the two counted pushes
  refine Pushes.bind (k := 1) (l := 1) ?_ fun w2 => ?_
  · unfold wordsB
    exact Pushes.bind (k := 1) (l := 0) (Pushes.lit _) fun _ => Pushes.typed (Typed.constB (m := 0))
  refine Pushes.typedBind (Typed.mapB (hz n) (hz w1) (hz w2)) fun w3 => ?_
  refine Pushes.typedBind (Typed.expandB (m := 0) (hz _) (hz _)) fun ⟨T, G, u⟩ => ?_
  dsimp only
  exact Pushes.typedBind Typed.gatherB fun sG => Pushes.typedBind (Typed.mapB (hz T) (hz sG) (hz u)) fun mid =>
    Pushes.typedBind (Typed.gatherCols (ix := G) (hz T) n X (hz n) fun a _ => hz a) fun _ =>
    Pushes.typedBind (Typed.repathAny _ _ _) fun _ => Pushes.typedBind Typed.gatherB fun _ =>
    Pushes.typedBind (Typed.repathAny _ _ _) fun _ => Pushes.canonT _

private theorem typedUncat {m : Nat} (B : Obj) (n : Nat) (X : Cols) :
    Typed m (fun U => AllGe m U.regs) (uncatB B n X) := by
  change Typed m _ (funV n X [] fun n X _ => uncatBody B n X)
  exact typedFunV (fun _ _ _ hn hx _ => Typed.uncatBody B hn hx) fun n X _ => pushesUncatBody B n X

/-- The `uncat` arm of `rowB`: `uncatB` at an array source, else a throw. -/
private theorem argB_uncat {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.uncat, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E B xs, argB σ D (.arr E) B (.prim r) xs = known r.sym D.dom >>= fun p => uncatB E p.1 p.2 := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E B xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun _ => growsUncat _ _ _
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => (typedUncat _ _ _).mono fun _ _ => trivial
       · exact Typed.throw _)
    | skip

theorem rowSound_uncat {r : Prim} {es : List Lean.Expr} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.uncat, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "uncat" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_uncat h
  intro A B xs hx
  exact rowSound_ofValsWF (C := fun E _ => .arr E) (T := fun E _ => .prod (.arr E) (.arr E)) (g := Tab.uncat)
    (bld := fun E _ n X => uncatB E n X) hs rfl rfl rowOK_uncat Tab.uncat_wf hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs)
    (fun hU hv hcs _ hn hx hfo hkk => uncatB_builds h63 hU hv hcs hn hx hfo hkk) xs hx

end Rel.Lang.Plan
