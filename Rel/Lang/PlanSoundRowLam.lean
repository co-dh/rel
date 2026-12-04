module

public import Rel.Lang.PlanSoundRowNative
public import Rel.Lang.RowB.Unelems
public import Rel.Lang.PlanSpecCorefl

@[expose] public section

/-! # `RowSound` of the rows built through `lamB`: `τ`

Where the plan canonicalises a table the `rowGens` entry does not, the claimed table is the plan's own composite. -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

private theorem growsLamB {I : Array Fun × Array Fun → Prop} [FunsClosed I] (b : Obj) (n : Nat) (X : Cols)
    (R : TabB) : Grows I (lamB b n X R) :=
  Grows.funV fun n X Ts => (lamB_body b).1 n X Ts

/-! ## `τ` (`Tab.tau`: `lamB` of the coreflexive of the keys) -/

private theorem argB_tau {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.tau, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D A B xs, argB σ D A B (.prim r) xs =
      known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= fun R => lamB A p.1 p.2 R := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D A B xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  · cases D.dom
    · exact Grows.throw _
    · exact (Grows.pure _).bind fun _ => (Grows.coreflB _ _).bind fun _ => growsLamB _ _ _ _
  · cases D.dom
    · exact Typed.throw _
    · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => (Typed.coreflBAny _ _).bind fun _ _ =>
        Typed.lamBAny _ _ _ _

theorem rowSound_tau {r : Prim} {es : List Lean.Expr} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.tau, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "τ" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_tau h
  intro A B xs hx
  refine rowSound_ofValsWF (C := fun E _ => E) (T := fun E _ => .arr E) (g := Tab.tau)
    (bld := fun E _ n X => coreflB n X >>= fun R => lamB E n X R) hs rfl rfl rowOK_tau Tab.tau_wf hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs) (fun hU hv hcs _ hn hx hfo hkk => ?_) xs hx
  unfold Tab.tau at hU
  obtain ⟨D, hD, hlam⟩ := except_bind_ok hU
  unfold Tab.lam at hlam
  obtain ⟨rc, hrc, hl⟩ := except_bind_ok hlam
  simp only [Tab.idU, Tab.dom, Functor.map, Except.map] at hD
  split at hD; · cases hD
  rename_i dv hdv
  obtain ⟨mD, vD⟩ := dv
  cases hD
  obtain ⟨z, hz, hzs⟩ := zMax_ok _
  rw [bind_assoc]
  refine coreflB_builds _ h63 hcs hx hn hdv hz
    (fun es vs p k g f _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) hfo ?_
  intro fg2 Db ys ⟨e1, he1⟩ hE1 ho2 hDbk hDbv hrD
  have ex : ∀ {R : Array Val}, Extends R (R ++ ys) := fun hv => by
    rwa [Array.getElem?_append_left (Array.getElem?_eq_some_iff.1 hv).1]
  refine lamB_builds_of hc h63 hcs (ColsOf.shape _ hcs hDbk) (ColsOf.shape _ hcs hDbv) hl (ex hn)
    (mapM_extends ex hx) hrD hrc ho2 fun fg3 V ys' ⟨e2, he2⟩ hE2 ho3 v1 v2 hV => ?_
  rw [Array.append_assoc]
  exact hkk fg3 V _ ⟨e1 ++ e2, by rw [he2, he1, Array.append_assoc]⟩ (hE1.trans hE2) ho3 v1 v2
    (Array.append_assoc .. ▸ hV)

end Rel.Lang.Plan
