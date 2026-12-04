module

public import Rel.Lang.PlanSoundRowNative
public import Rel.Lang.RowB.Unelems
public import Rel.Lang.PlanSpecCorefl

@[expose] public section

/-! # `RowSound` of the rows built through `lamB`: `τ`, `setify`, `unelems`

Where the plan canonicalises a table the `rowGens` entry does not, the claimed table is the plan's own composite. -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel
open scoped Rel.Core.Rel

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

/-! ## `setify`, `unelems` (`lamB` of `∋`, then the meet with the coreflexive)

`lamB` canonicalises `∋`'s table before `lamOf`, so the claimed table is `lam`, not the `lamOf` of `Tab.setify`. -/

/-- `lam` of `∋` denotes `Λ(∋)`, as `Tab.setify` does. -/
private theorem lamMem_den {B : Obj} {n : USize} {X : Vals (.arr B) n} {M : Tab (.arr B) B}
    {T : Tab (.arr B) (.arr B)} (hM : Tab.mem X = .ok M) (h : Tab.lam X M = .ok T) (hw : Vals.WF X)
    (xs ys : List B.El) :
    T.Holds xs ys ↔ (∃ i, X.row i = xs) ∧ Lang.lamDen (fun xs b => b ∈ xs : Core.Rel (Obj.El (.arr B)) (Obj.El B)) xs ys := by
  unfold Tab.lam at h
  obtain ⟨rc, hrc, hl⟩ := except_bind_ok h
  have wM := Tab.mem_wf hM hw
  rw [Tab.lamOf_den hrc hl hw (Tab.canon_wf hrc wM) wM, Lang.lamDen_iff, Lang.lamDen_iff]
  have hm' : (∃ i, X.row i = xs) → ∀ b, M.Holds xs b ↔ b ∈ xs := fun hX b =>
    (Tab.mem_holds hM hw xs b).trans (and_iff_right hX)
  constructor
  · rintro ⟨hX, hp, hm⟩
    exact ⟨hX, hp, fun b => (hm b).trans (hm' hX b)⟩
  · rintro ⟨hX, hp, hm⟩
    exact ⟨hX, hp, fun b => (hm b).trans (hm' hX b).symm⟩

private theorem argB_setify {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.setify, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E B xs, argB σ D (.arr E) B (.prim r) xs =
      known r.sym D.dom >>= fun p => memB E p.1 p.2 >>= fun M => lamB E p.1 p.2 M := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E B xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  · split
    · cases D.dom
      · exact Grows.throw _
      · exact (Grows.pure _).bind fun _ => (Grows.memB _ _ _).bind fun _ => growsLamB _ _ _ _
    · exact Grows.throw _
  · split
    · cases D.dom
      · exact Typed.throw _
      · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => (Typed.memBAny _ _ _).bind fun _ _ =>
          Typed.lamBAny _ _ _ _
    · exact Typed.throw _

theorem rowSound_setify {r : Prim} {es : List Lean.Expr} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.setify, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "setify" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_setify h
  intro A B xs hx
  refine rowSound_ofValsAs (C := fun E _ => .arr E) (T := fun E _ => .arr E)
    (g := fun X => Tab.mem X >>= fun M => Tab.lam X M)
    (bld := fun E _ n X => memB E n X >>= fun M => lamB E n X M) (fun os ho K hK => ?_) (fun hU hv => ?_) hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs) (fun hU hv hcs _ hn hx hfo hkk => ?_) xs hx
  · have hf : rowDens.find? (·.1.sym == "setify") = some ⟨RowCode.setify, fun σ _ =>
        Lang.lamDen (memDen (A := σ₁ σ))⟩ := rfl
    unfold Prim.den
    simp only [List.map_nil]
    rw [hs, hf, ho]
    cases os
    all_goals
      dsimp only
      rw [dif_pos ⟨rfl, rfl⟩]
      refine GenK.ofVals_row_sound (fun _ X t wX ht xs ys => ?_) K hK
      obtain ⟨M, hM, ht⟩ := GenK.bind_ok ht
      exact lamMem_den hM ht wX xs ys
  · obtain ⟨M, hM, hl⟩ := GenK.bind_ok hU
    exact Tab.lam_wf hl hv (Tab.mem_wf hM hv)
  · obtain ⟨M, hM, hlam⟩ := except_bind_ok hU
    unfold Tab.lam at hlam
    obtain ⟨rc, hrc, hl⟩ := except_bind_ok hlam
    rw [bind_assoc]
    refine memB_builds h63 hM hcs hn hx hv (fun _ _ => canOK_total _) hfo ?_
    intro fg2 Mb ys ⟨e1, he1⟩ hE1 ho2 hMk hMv hrM
    have ex : ∀ {R : Array Val}, Extends R (R ++ ys) := fun hv => by
      rwa [Array.getElem?_append_left (Array.getElem?_eq_some_iff.1 hv).1]
    refine lamB_builds_of hc h63 hcs hMk hMv hl (ex hn) (mapM_extends ex hx) hrM hrc ho2
      fun fg3 V ys' ⟨e2, he2⟩ hE2 ho3 v1 v2 hV => ?_
    rw [Array.append_assoc]
    exact hkk fg3 V _ ⟨e1 ++ e2, by rw [he2, he1, Array.append_assoc]⟩ (hE1.trans hE2) ho3 v1 v2
      (Array.append_assoc .. ▸ hV)

/-- `tabUnelems` unfolded: `Λ(∋)` met with `idU X`, both `Tab.WF`, and every cell of the meet ascending. -/
private theorem tabUnelems_parts {B : Obj} {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.set B)}
    (h : tabUnelems X = .ok T) (hX : Vals.WF X) :
    ∃ M S I u k m lo hi f, Tab.mem X = .ok M ∧ Tab.lam X M = .ok S ∧ Tab.idU X = .ok I ∧ S.WF ∧ I.WF ∧
      S.inter I = .ok ⟨u, k, ⟨m, lo, hi, f⟩⟩ ∧ T = ⟨u, k, ⟨m, lo, hi, f⟩⟩ ∧
      ∀ i, (sliceRows lo hi i (ValsB.row f)).Pairwise B.lt := by
  unfold tabUnelems at h
  obtain ⟨M, hM, h⟩ := except_bind_ok h
  obtain ⟨S, hS, h⟩ := except_bind_ok h
  obtain ⟨I, hI, h⟩ := except_bind_ok h
  obtain ⟨⟨u, k, ⟨m, lo, hi, f⟩⟩, hU, h⟩ := except_bind_ok h
  cases h
  have wS := Tab.lam_wf hS hX (Tab.mem_wf hM hX); have wI := Tab.idU_wf hI hX
  refine ⟨M, S, I, u, k, m, lo, hi, f, hM, hS, hI, wS, wI, hU, rfl, fun i => ?_⟩
  obtain ⟨hs, -⟩ := (Tab.inter_holds hU wS wI _ _).1 ⟨i, rfl, rfl⟩
  exact ((Lang.lamDen_iff _ _ _).1 ((lamMem_den hM hS hX _ _).1 hs).2).1

private theorem tabUnelems_wf {B : Obj} {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.set B)}
    (h : tabUnelems X = .ok t) (hX : Vals.WF X) : t.WF := by
  obtain ⟨M, S, I, u, k, m, lo, hi, f, -, -, -, wS, wI, hU, rfl, hasc⟩ := tabUnelems_parts h hX
  have wU := Tab.inter_wf hU wS wI
  exact ⟨wU.1, wU.2.1, wU.2.2.1, wU.2.2.2.1, wU.2.2.2.2, fun i _ => hasc i⟩

private theorem tabUnelems_holds {B : Obj} {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.set B)}
    (h : tabUnelems X = .ok T) (hX : Vals.WF X) (l : List B.El) (s : (Obj.set B).El) :
    T.Holds l s ↔ (∃ i, X.row i = l) ∧ l = s.1 := by
  obtain ⟨M, S, I, u, k, m, lo, hi, f, hM, hS, hI, wS, wI, hU, rfl, hasc⟩ := tabUnelems_parts h hX
  have hr : ∀ i, (Obj.setRd B (sliceRows lo hi i (ValsB.row f))).1 = sliceRows lo hi i (ValsB.row f) := fun i => by
    unfold Obj.setRd; rw [dif_pos (hasc i)]; rfl
  constructor
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨hs, hi'⟩ := (Tab.inter_holds hU wS wI _ _).1 ⟨i, rfl, rfl⟩
    exact ⟨((lamMem_den hM hS hX _ _).1 hs).1, ((Tab.idU_holds hI hX _ _).1 hi').1.trans (hr i).symm⟩
  · rintro ⟨⟨j, hj⟩, rfl⟩
    have hs : S.Holds s.1 s.1 :=
      (lamMem_den hM hS hX _ _).2 ⟨⟨j, hj⟩, (Lang.lamDen_iff _ _ _).2 ⟨Obj.set_sorted s, fun _ => Iff.rfl⟩⟩
    obtain ⟨i, e1, e2⟩ := (Tab.inter_holds hU wS wI _ _).2 ⟨hs, (Tab.idU_holds hI hX _ _).2 ⟨rfl, j, hj⟩⟩
    exact ⟨i, e1, Subtype.ext ((hr i).trans e2)⟩

private theorem argB_unelems {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.unelems, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E B xs, argB σ D (.arr E) B (.prim r) xs = known r.sym D.dom >>= fun p =>
      memB E p.1 p.2 >>= fun M => lamB E p.1 p.2 M >>= fun L => coreflB p.1 p.2 >>= fun C => interB L C := by
  have ti : ∀ m (L C : TabB), Typed m (fun _ => True) (interB L C) := fun m L C =>
    (Typed.selectBAny (fun _ _ _ _ ha hb hc => Typed.mapB ha hb hc) L C).mono fun _ _ => trivial
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E B xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  · split
    · cases D.dom
      · exact Grows.throw _
      · exact (Grows.pure _).bind fun _ => (Grows.memB _ _ _).bind fun _ => (growsLamB _ _ _ _).bind fun _ =>
          (Grows.coreflB _ _).bind fun _ => Grows.interB _ _
    · exact Grows.throw _
  · split
    · cases D.dom
      · exact Typed.throw _
      · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => (Typed.memBAny _ _ _).bind fun _ _ =>
          (Typed.lamBAny _ _ _ _).bind fun _ _ => (Typed.coreflBAny _ _).bind fun _ _ => ti _ _ _
    · exact Typed.throw _

theorem rowSound_unelems {r : Prim} {es : List Lean.Expr} (hT : TagOff) (hc : CatOff)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h : kernRows.lookup r.sym = some (``Tab.unelems, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "unelems" := by grind
  obtain ⟨hG, hTy, hb⟩ := argB_unelems h
  intro A B xs hx
  refine rowSound_ofValsAs (C := fun E _ => .arr E) (T := fun E _ => .set E) (g := tabUnelems)
    (bld := fun E _ n X => memB E n X >>= fun M => lamB E n X M >>= fun L => coreflB n X >>= fun C => interB L C)
    (fun os ho K hK => ?_) tabUnelems_wf hG hTy
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs)
    (fun hU hv hcs _ hn hx hfo hkk => unelems_builds hT hc h63 hU hv hcs hn hx hfo hkk) xs hx
  have hf : rowDens.find? (·.1.sym == "unelems") = some ⟨RowCode.unelems, fun _ _ => elemsDen°⟩ := rfl
  unfold Prim.den
  simp only [List.map_nil]
  rw [hs, hf, ho]
  cases os
  all_goals
    dsimp only
    rw [dif_pos ⟨rfl, rfl⟩]
    exact GenK.ofVals_row_sound (fun _ X t wX ht => tabUnelems_holds ht wX) K hK

end Rel.Lang.Plan
