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

/-! ## `prefix`, `suffix` (`uncat` then a projection of its splits) -/

/-- The `prefix`/`suffix` arm of `rowB`: `uncatB` then `projT`, `left` picking the side. -/
private theorem argB_affix {r : Prim} {es : List Lean.Expr} (left : Bool)
    (h : kernRows.lookup r.sym = some (if left then ``Tab.prefix else ``Tab.suffix, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E B xs, argB σ D (.arr E) B (.prim r) xs =
      known r.sym D.dom >>= fun p => uncatB E p.1 p.2 >>= projT (.arr E) (.arr E) left := by
  cases left <;> simp only [Bool.false_eq_true, if_true, if_false] at h <;>
  · refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E B xs => ?_⟩ <;>
      rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
    all_goals try simp only [show (``Tab.suffix == ``Tab.prefix) = false by simp]
    all_goals first
      | (split
         · cases D.dom
           · exact Grows.throw _
           · exact (Grows.pure _).bind fun _ => (growsUncat _ _ _).bind fun _ => Grows.projT _ _ _ _
         · exact Grows.throw _)
      | (split
         · cases D.dom
           · exact Typed.throw _
           · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ =>
               (typedUncat _ _ _).bind fun _ hU => (Typed.projT _ _ _ hU).mono fun _ _ => trivial
         · exact Typed.throw _)
      | skip

/-- `uncatB` then the projection `left` builds the composite of `Tab.uncat` with that projection `So` of its splits. -/
private theorem affixB_builds {I : Array Fun × Array Fun → Prop} [FunsClosed I] {E : Obj} {nv : USize}
    {X : Vals (.arr E) nv} {u : Tab (.arr E) (.prod (.arr E) (.arr E))} {So : Tab (.prod (.arr E) (.arr E)) (.arr E)}
    {U : Tab (.arr E) (.arr E)} {left : Bool} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hu : Tab.uncat X = .ok u) (hSo : if left then Tab.outl u.val = .ok So else Tab.outr u.val = .ok So)
    (hcm : u.comp So = .ok U) (hwf : Vals.WF X) (hcs : ColsOf (.arr E) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf (.arr E) W.key → ColsOf (.arr E) W.val → TabHolds W U (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' ((uncatB E n cs >>= projT (.arr E) (.arr E) left) >>= kk) rs out := by
  rw [bind_assoc]
  refine uncatB_builds h63 hu hwf hcs hn hx hfo fun fg2 W ys ⟨e1, he1⟩ hE1 ho ck cv hW => ?_
  have huW := Tab.uncat_wf hu hwf
  obtain ⟨z, hz, hzs⟩ := zMax_ok u.n
  have hk : ∀ (fg3 : Array Fun × Array Fun) (V : TabB) (ys' : Array Val), (∃ e, fg3.1 = fg2.1 ++ e) → GExt I fg2 fg3 →
      Ordered fg3.1 → ColsOf (.arr E) V.key → ColsOf (.arr E) V.val → TabHolds V U (rs ++ ys ++ ys') →
      ∃ fg', Builds abiOf I fg3 fg' (kk V) (rs ++ ys ++ ys') out := fun fg3 V ys' ⟨e2, he2⟩ hE2 ho3 v1 v2 hV => by
    have ea : rs ++ ys ++ ys' = rs ++ (ys ++ ys') := Array.append_assoc ..
    rw [ea]
    exact hkk fg3 V _ ⟨e1 ++ e2, by rw [he2, he1, Array.append_assoc]⟩ (hE1.trans hE2) ho3 v1 v2 (ea ▸ hV)
  cases left
  · have hSW := Tab.outr_wf hSo huW.2
    exact projT_right_builds hc h63 ck cv hW huW hSo hz
      (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2)
      (Tab.compWith_eq_from (bound := Tab.blockRows) hcm huW hSW) ho hk
  · have hSW := Tab.outl_wf hSo huW.2
    exact projT_left_builds hc h63 ck cv hW huW hSo hz
      (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2)
      (Tab.compWith_eq_from (bound := Tab.blockRows) hcm huW hSW) ho hk

theorem rowSound_prefix {r : Prim} {es : List Lean.Expr} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.prefix, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "prefix" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_affix true h
  intro A B xs hx
  refine rowSound_ofValsWF (C := fun E _ => .arr E) (T := fun E _ => .arr E) (g := Tab.prefix)
    (bld := fun E _ n X => uncatB E n X >>= projT (.arr E) (.arr E) true) hs rfl rfl rowOK_prefix Tab.prefix_wf hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs) (fun hU hv hcs _ hn hx hfo hkk => ?_) xs hx
  obtain ⟨u, hu, hU⟩ := except_bind_ok hU
  obtain ⟨So, hSo, hcm⟩ := except_bind_ok hU
  exact affixB_builds (left := true) hc h63 hu hSo hcm hv hcs hn hx hfo hkk

theorem rowSound_suffix {r : Prim} {es : List Lean.Expr} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.suffix, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "suffix" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_affix false h
  intro A B xs hx
  refine rowSound_ofValsWF (C := fun E _ => .arr E) (T := fun E _ => .arr E) (g := Tab.suffix)
    (bld := fun E _ n X => uncatB E n X >>= projT (.arr E) (.arr E) false) hs rfl rfl rowOK_suffix Tab.suffix_wf hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs) (fun hU hv hcs _ hn hx hfo hkk => ?_) xs hx
  obtain ⟨u, hu, hU⟩ := except_bind_ok hU
  obtain ⟨So, hSo, hcm⟩ := except_bind_ok hU
  exact affixB_builds (left := false) hc h63 hu hSo hcm hv hcs hn hx hfo hkk

end Rel.Lang.Plan
