module

public import Rel.Lang.PlanSound

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

private theorem kernRows_mem {s : String} {c : Lean.Name} {es : List Lean.Expr}
    (h : kernRows.lookup s = some (c, es)) : (s, (c, es)) ∈ kernRows := by
  obtain ⟨pre, post, he, _⟩ := List.lookup_eq_some_iff.1 h
  simp [he]

private theorem argB_copyArray {r : Prim} {c : Lean.Name} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (c, es))
    (hc : c = ``Tab.elems ∨ c = ``Tab.nonEmptyToList)
    (σ : Vars) (D : Dom) (A B : Obj) (xs : List Res) :
    argB σ D A B (.prim r) xs = known r.sym D.dom >>= fun p => pure ⟨p.1, p.2, p.2⟩ := by
  rcases hc with rfl | rfl <;> rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]

private theorem rowSound_copyArray {r : Prim} {s : String} {c : Lean.Name} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (c, es))
    (hc : c = ``Tab.elems ∨ c = ``Tab.nonEmptyToList) (hs : r.sym = s)
    {C : Obj → Obj} {g : {E : Obj} → {n : USize} → Vals (C E) n → Except String (Tab (C E) (.arr E))}
    (hr : rowGens.lookup s = some (fun os _ =>
      some ⟨C (os.getD 0 .long), .arr (os.getD 0 .long), GenK.ofVals _ _ g⟩))
    (ht : rowArity s = 0) (hOK : RowOK s)
    (hwf : ∀ {E n} {v : Vals (C E) n} {U}, g v = .ok U → Vals.WF v → U.WF)
    (hcols : ∀ {E cs}, ColsOf (C E) cs → ColsOf (.arr E) cs)
    (hregs : ∀ {E n} {v : Vals (C E) n} {U}, g v = .ok U →
      tabVals U = .size n :: (v.regVals ++ v.regVals)) : RowSound r := by
  intro A B xs _
  have hb σ D := argB_copyArray h hc σ D A B xs
  refine ⟨fun Γ _ σ _ => ⟨fun D => ?_, fun m D => ?_⟩,
    fun _ _ K => if xs.isEmpty then (primGen r A B []).runE K else .error "unexpected relation arguments", ?_⟩
  · rw [hb]; cases D.dom <;> first | exact Grows.throw _ | exact Grows.pure _
  · rw [hb]; cases D.dom <;> first | exact Typed.throw _ | exact Typed.pure trivial
  intro Γ _ σ ρ θ base _ _ K _ _ _ hK U hU
  cases xs with
  | cons => cases hU
  | nil =>
    change (primGen r A B []).runE K = .ok U at hU
    have hR := (hOK r A B [] hs (by simp [ht]) (by simp)).2 [] (by trivial) K hK
    have hrep := (GenK.reps_iff _ _ _).1 hR U hU
    change (Rel.tab (.ok U)).Reps K (Prim.den r A B []) at hrep
    unfold primGen at hU
    rw [hs, hr, ht] at hU
    cases ho : r.objs A B [] with
    | none => simp [List.map_nil, ho, Rel.Rel.runE] at hU
    | some os =>
      simp only [List.length_nil, ne_eq, not_true_eq_false, if_false, List.map_nil, ho] at hU
      split at hU
      · next he =>
        obtain ⟨rfl, rfl⟩ := he
        simp only [GenK.ofVals, Rel.Rel.runE] at hU
        rcases hd : K.dom with _ | ⟨n, v⟩
        · rw [hd] at hU; cases hU
        rw [hd] at hU
        have hw := hK.1
        rw [hd] at hw
        refine ⟨hwf hU hw, hrep, fun {D rs fg kk out} _ hD hfo _ hkk => ?_⟩
        have hside := hD.1
        rw [hd] at hside
        rcases hc : D.dom with _ | ⟨i, cs⟩
        · rw [hc] at hside; exact False.elim hside
        rw [hc] at hside
        obtain ⟨hn, hcs, hread⟩ := hside
        show ∃ fg', Builds abiOf _ fg fg' (argB σ D _ _ (.prim r) [] >>= kk) rs out
        rw [hb, hc]
        simp only [known, pure_bind]
        obtain ⟨fg', hk⟩ := hkk fg ⟨i, cs, cs⟩ #[] ⟨#[], by simp⟩ (GExt.refl _) hfo hcs (hcols hcs) (by
          simp [TabHolds, TabB.regs, Cols.regs_append, hregs hU, hn, List.mapM_append, hread])
        exact ⟨fg', by simpa using hk⟩
      · cases hU

theorem rowSound_elems {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.elems, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "elems" := by grind
  intro A B xs hx
  refine rowSound_copyArray h (.inl rfl) hs (C := Obj.set) (g := Tab.elems)
    rfl rfl rowOK_elems Tab.elems_wf (fun h => h) ?_ xs hx
  rintro E n ⟨m, lo, hi, f⟩ U hU
  cases hU
  rfl

theorem rowSound_nonEmptyToList {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.nonEmptyToList, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "toList" := by grind
  intro A B xs hx
  refine rowSound_copyArray h (.inr rfl) hs (C := Obj.nonEmpty) (g := Tab.nonEmptyToList)
    rfl rfl rowOK_toList Tab.nonEmptyToList_wf (fun h => h) ?_ xs hx
  rintro E n ⟨m, lo, hi, f⟩ U hU
  cases hU
  rfl

private theorem Grows.arrCol {I} [FunsClosed I] (w : String) (X : Cols) : Grows I (Plan.arrCol w X) := by
  unfold Plan.arrCol
  split
  · exact Grows.pure _
  · exact Grows.throw _

private theorem typedFunV {m n : Nat} {X : Cols} {Ts : List TabB}
    {b : Nat → Cols → List TabB → Bld TabB}
    (ht : ∀ n X Ts, m ≤ n → AllGe m (Cols.regs X) → AllGe m (Ts.flatMap TabB.regs) →
      Typed m (fun _ => True) (b n X Ts))
    (hp : ∀ n X Ts, Pushes 2 (b n X Ts)) :
    Typed m (fun U => AllGe m U.regs) (funV n X Ts b) := by
  unfold funV
  refine Typed.funTNS ?_ ?_
  · rintro (_ | ⟨T, Us⟩) h
    · exact Typed.throw _
    · exact ht T.n T.key Us (h _ (by simp [TabB.regs]))
        (fun a ha => h a (by simp [TabB.regs, Cols.regs_append, ha]))
        (fun a ha => h a (List.mem_append_right _ ha))
  · rintro (_ | ⟨T, Us⟩) n fg U s' h
    · exact Pushes.ns (Pushes.throw _) h
    · exact Pushes.ns (hp T.n T.key Us) h

private def nonEmptyGuard (m : Nat) : Bld Unit := do
  let b ← lit (.size (2 ^ 63))
  let ok ← call1 (kernel% USize.decLt) #[m, b]
  guard ok "toNonEmpty: a payload of m rows, past 2^63" #[m]

private def nonEmptyBody (n : Nat) (X : Cols) : Bld TabB := do
  let (m, lo, hi, _) ← arrCol "toNonEmpty" X
  nonEmptyGuard m
  let mask ← mapB .lt n lo hi
  let (k, sel) ← whereB n mask
  let Y ← gatherCols k sel n X
  pure ⟨k, Y, Y⟩

private theorem growsToNonEmptyBody {I} [FunsClosed I] (n : Nat) (X : Cols) :
    Grows I (nonEmptyBody n X) := by
  unfold nonEmptyBody nonEmptyGuard
  refine (Grows.arrCol _ _).bind fun ⟨m, lo, hi, _⟩ => ?_
  dsimp only
  exact ((Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => Grows.guard _ _ _).bind
    fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.whereB _ _).bind fun ⟨k, sel⟩ =>
      (Grows.gatherCols k sel n X).bind fun Y => Grows.pure (⟨k, Y, Y⟩ : TabB)

private theorem typedNonEmptyGuard {m l : Nat} (hl : m ≤ l) :
    Typed m (fun _ => True) (nonEmptyGuard l) := by
  unfold nonEmptyGuard
  refine (Typed.lit _).bind fun b hb => (Typed.call1 (args := #[l, b]) ?_).bind fun ok hok => ?_
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
  · exact Typed.guard hok (by simpa)

private theorem typedToNonEmptyBody {m n : Nat} {X : Cols} (hn : m ≤ n)
    (hX : AllGe m (Cols.regs X)) : Typed m (fun _ => True) (nonEmptyBody n X) := by
  unfold nonEmptyBody
  refine (Typed.arrCol _ X hX).bind fun ⟨l, lo, hi, _⟩ ⟨hl, hlo, hhi, _⟩ => ?_
  dsimp only
  refine (typedNonEmptyGuard hl).bind fun _ _ => (Typed.mapB hn hlo hhi).bind fun _ hc =>
    (Typed.whereB hn hc).bind fun ⟨k, sel⟩ ⟨hk, hs⟩ => ?_
  exact (Typed.gatherCols (ix := sel) hk n X hn hX).bind fun Y _ =>
    Typed.pure (Q := fun _ : TabB => True) (x := ⟨k, Y, Y⟩) trivial

private theorem pushesNonEmptyBody (n : Nat) (X : Cols) : Pushes 2 (nonEmptyBody n X) := by
  unfold nonEmptyBody
  refine Pushes.bind (k := 0) (l := 2) ?_ fun ⟨l, lo, hi, _⟩ => ?_
  · unfold arrCol
    split
    · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
    · exact Pushes.throw _
  dsimp only
  refine Pushes.bind (k := 2) (l := 0) ?_ fun _ => ?_
  · unfold nonEmptyGuard
    simp only [bind_assoc]
    refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun b => ?_
    exact Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _) fun c =>
      Pushes.typed (Typed.guard (Nat.zero_le c) fun _ _ => Nat.zero_le _)
  · have hz := Nat.zero_le
    refine Pushes.typed ((Typed.mapB (hz n) (hz lo) (hz hi)).bind fun _ hc =>
      (Typed.whereB (hz n) hc).bind fun ⟨k, sel⟩ ⟨hk, hs⟩ => ?_)
    exact (Typed.gatherCols (ix := sel) hk n X (hz _) (fun a _ => hz a)).bind fun Y _ =>
      Typed.pure (Q := fun _ : TabB => True) (x := ⟨k, Y, Y⟩) trivial

private theorem typedToNonEmpty {m : Nat} (n : Nat) (X : Cols) :
    Typed m (fun _ => True) (toNonEmptyB n X) := by
  change Typed m _ (funV n X [] fun n X _ => nonEmptyBody n X)
  exact (typedFunV (fun _ _ _ hn hx _ => typedToNonEmptyBody hn hx)
    (fun n X _ => pushesNonEmptyBody n X)).mono fun _ _ => trivial

end Rel.Lang.Plan
