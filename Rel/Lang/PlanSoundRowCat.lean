module

public import Rel.Lang.PlanSoundRowNative
public import Rel.Lang.RowB.CatTabB

@[expose] public section

/-! # `RowSound` of `cat`: `coreflB`, then `catTabB` (as `snoc`) -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

theorem typed_catTabBAny {m : Nat} (B : Obj) (P : TabB) :
    Typed m (fun U => AllGe m U.regs) (catTabB B P) := by
  unfold catTabB
  refine Typed.funTNS (fun Us hU => ?_) (fun Us n fg U s' hr => ?_)
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩ <;> try exact Typed.throw _
    have hP1 : AllGe m P1.regs := fun a ha => hU a (by simp [ha])
    have hn1 : m ≤ P1.n := hP1 _ (by simp [TabB.regs])
    have hv : AllGe m (Cols.regs P1.val) := fun a ha => hP1 a (by simp [TabB.regs, Cols.regs_append, ha])
    exact (Typed.arrCol _ _ (fun a ha => hv a (by
        rw [← List.take_append_drop 1 P1.val, Cols.regs_append]; exact List.mem_append_left _ ha))).bind fun x hx =>
      (Typed.arrCol _ _ (fun a ha => hv a (by
        rw [← List.take_append_drop 1 P1.val, Cols.regs_append]; exact List.mem_append_right _ ha))).bind fun y hy =>
      (typed_cellCatB B hn1 hx hy).bind fun cc _ => (Typed.canonTAny _).mono fun _ _ => trivial
  · rcases Us with _ | ⟨P1, _ | ⟨_, _⟩⟩
    · exact Pushes.ns (Pushes.throw _) hr
    · have zg : ∀ cs, AllGe 0 (Cols.regs cs) := fun _ _ _ => Nat.zero_le _
      have hp : Pushes 2 (do
          canonT ⟨P1.n, P1.key,
            [← cellCatB B P1.n (← arrCol "cat" (P1.val.take 1)) (← arrCol "cat" (P1.val.drop 1))]⟩) :=
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol _ _ (zg _))) fun x =>
        Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol _ _ (zg _))) fun y =>
        (pushes_cellCatB B P1.n x y).bind fun cc => Pushes.canonT _
      exact Pushes.ns hp hr
    · exact Pushes.ns (Pushes.throw _) hr

/-- The `cat` arm of `rowB`: `coreflB`, then `catTabB`, at an array target. -/
private theorem argB_cat {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.cat, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D A E xs, argB σ D A (.arr E) (.prim r) xs =
      known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= catTabB E := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D A E xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun _ => (Grows.coreflB _ _).bind fun _ => grows_catTabB _ _
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ =>
             (Typed.coreflBAny _ _).bind fun _ _ => (typed_catTabBAny _ _).mono fun _ _ => trivial
       · exact Typed.throw _)
    | skip

theorem rowSound_cat {r : Prim} {es : List Lean.Expr} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.cat, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "cat" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_cat h
  intro A B xs hx
  exact rowSound_after (C := fun E _ => .prod (.arr E) (.arr E)) (T := fun E _ => .arr E)
    (f := fun _ _ _ P => Tab.cat P) (bld := fun E _ P => catTabB E P) h63 hs rfl rfl rowOK_cat Tab.cat_wf hG hT
    (fun σ D E _ xs => hb σ D _ E xs)
    (fun hU hw hk hv _ hP hfo hkk => catTabB_builds hc h63 hU hw hk hv hP hfo hkk) xs hx

end Rel.Lang.Plan
