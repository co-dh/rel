module

public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.ToNonEmptyB
public import Rel.Lang.RowB.MapFoldB
public import Rel.Lang.RowB.AtIxB
public import Rel.Lang.RowB.ConsB
public import Rel.Lang.RowB.ZipB
public import Rel.Lang.PlanSpecCorefl

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

theorem kernRows_mem {s : String} {c : Lean.Name} {es : List Lean.Expr}
    (h : kernRows.lookup s = some (c, es)) : (s, (c, es)) ∈ kernRows := by
  obtain ⟨pre, post, he, _⟩ := List.lookup_eq_some_iff.1 h
  simp [he]

private theorem argB_copyArray {r : Prim} {c : Lean.Name} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (c, es))
    (hc : c = ``Tab.elems ∨ c = ``Tab.nonEmptyToList)
    (σ : Vars) (D : Dom) (A B : Obj) (xs : List Res) :
    argB σ D A B (.prim r) xs = known r.sym D.dom >>= fun p => pure ⟨p.1, p.2, p.2⟩ := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]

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
  intro Γ _ σ ω ρ θ base _ _ K _ _ _ hK U hU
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

theorem typedFunV{m n : Nat} {X : Cols} {Ts : List TabB}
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
    refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun b => ?_
    exact Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _) fun c =>
      Pushes.typed (Typed.guard (Nat.zero_le c) fun _ _ => Nat.zero_le _)
  · have hz := Nat.zero_le
    refine Pushes.typed (Q := fun _ => True) ((Typed.mapB (hz n) (hz lo) (hz hi)).bind fun _ hc =>
      (Typed.whereB (hz n) hc).bind fun ⟨k, sel⟩ ⟨hk, hs⟩ => ?_)
    exact (Typed.gatherCols (ix := sel) hk n X (hz _) (fun a _ => hz a)).bind fun Y _ =>
      Typed.pure (Q := fun _ : TabB => True) (x := ⟨k, Y, Y⟩) trivial

private theorem typedToNonEmpty {m : Nat} (n : Nat) (X : Cols) :
    Typed m (fun _ => True) (toNonEmptyB n X) := by
  change Typed m _ (funV n X [] fun n X _ => nonEmptyBody n X)
  exact (typedFunV (fun _ _ _ hn hx _ => typedToNonEmptyBody hn hx)
    (fun n X _ => pushesNonEmptyBody n X)).mono fun _ _ => trivial


/-- A row of no relation whose claimed table is `g` on the domain in demand, at the objects `C E F ⟶ T E F` (a row of
    one object ignores `F`) that `r.objs` picks: `g` keeps `WF` and represents the row (`hrep`), its recipe `bld E F`
    builds it. `g` need not be the table the `rowGens` entry runs: it may be the plan's own composite. -/
theorem rowSound_ofValsAs {r : Prim} {C T : Obj → Obj → Obj}
    {g : {E F : Obj} → {n : USize} → Vals (C E F) n → Except String (Tab (C E F) (T E F))}
    {bld : Obj → Obj → Nat → Cols → Bld TabB}
    (hrep : ∀ os, r.objs (C (os.getD 0 .long) (os.getD 1 .long)) (T (os.getD 0 .long) (os.getD 1 .long)) [] = some os →
      ∀ K, K.WF → (GenK.ofVals _ _ (g (E := os.getD 0 .long) (F := os.getD 1 .long))).Reps K (Prim.den r _ _ []))
    (hwf : ∀ {E F n} {v : Vals (C E F) n} {U}, g v = .ok U → Vals.WF v → U.WF)
    (hG : ∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs))
    (hT : ∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs))
    (hb : ∀ σ D E F xs (n : USize) (v : Vals (C E F) n) (U), g v = .ok U →
      argB σ D (C E F) (T E F) (.prim r) xs = known r.sym D.dom >>= fun p => bld E F p.1 p.2)
    (hB : ∀ {Γ E F nv} {v : Vals (C E F) nv} {U cs n fg rs kk out}, g v = .ok U → Vals.WF v → ColsOf (C E F) cs →
      (∃ c, ColsOf (T E F) c) → rs[n]? = some (.size nv) → (Cols.regs cs).mapM (fun i => rs[i]?) = some v.regVals → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf (C E F) W.key → ColsOf (T E F) W.val →
        TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (bld E F n cs >>= kk) rs out) : RowSound r := by
  intro A B xs _
  refine ⟨fun Γ _ σ _ => ⟨fun D => hG Γ σ D A B xs, fun m D => hT m σ D A B xs⟩,
    fun _ _ K => if xs.isEmpty then (match r.objs A B [] with
      | none => Rel.tab (.error "the row is not at its objects")
      | some os => if h : C (os.getD 0 .long) (os.getD 1 .long) = A ∧ T (os.getD 0 .long) (os.getD 1 .long) = B then
          h.1 ▸ h.2 ▸ GenK.ofVals _ _ g
        else .tab (.error "the row is not at its objects")).runE K
      else .error "unexpected relation arguments", ?_⟩
  intro Γ _ σ ω ρ θ base _ _ K _ _ hBc hK U hU
  cases xs with
  | cons => cases hU
  | nil =>
    simp only [List.isEmpty_nil, if_true] at hU
    cases ho : r.objs A B [] with
    | none => simp [ho, Rel.Rel.runE] at hU
    | some os =>
      simp only [ho] at hU
      split at hU
      · next he =>
        obtain ⟨rfl, rfl⟩ := he
        have hR := (GenK.reps_iff _ _ _).1 (hrep os ho K hK) U hU
        change (Rel.tab (.ok U)).Reps K (Prim.den r _ _ []) at hR
        simp only [GenK.ofVals, Rel.Rel.runE] at hU
        rcases hd : K.dom with _ | ⟨n, v⟩
        · rw [hd] at hU; cases hU
        rw [hd] at hU
        have hw := hK.1
        rw [hd] at hw
        refine ⟨hwf hU hw, hR, fun {D rs fg kk out} _ hD hfo _ hkk => ?_⟩
        have hside := hD.1
        rw [hd] at hside
        rcases hc : D.dom with _ | ⟨i, cs⟩
        · rw [hc] at hside; exact False.elim hside
        rw [hc] at hside
        obtain ⟨hn, hcs, hread⟩ := hside
        show ∃ fg', Builds abiOf _ fg fg' (argB σ D _ _ (.prim r) [] >>= kk) rs out
        rw [hb _ _ _ _ _ _ _ _ hU, hc]
        simp only [known, pure_bind]
        exact hB hU hw hcs hBc hn hread hfo hkk
      · cases hU

/-- `rowSound_copyArray` for a row whose recipe `bld E F` builds `GenK.ofVals g` on the domain in demand, `g` the
    `rowGens` entry: its `Grows` and `Typed` at every object, and the builder lemma of `bld E F`. The builder lemma is
    also given the values' `WF`. -/
theorem rowSound_ofValsWF {r : Prim} {s : String} {C T : Obj → Obj → Obj}
    {g : {E F : Obj} → {n : USize} → Vals (C E F) n → Except String (Tab (C E F) (T E F))}
    {bld : Obj → Obj → Nat → Cols → Bld TabB} (hs : r.sym = s)
    (hr : rowGens.lookup s = some (fun os _ => some ⟨C (os.getD 0 .long) (os.getD 1 .long),
      T (os.getD 0 .long) (os.getD 1 .long), GenK.ofVals _ _ g⟩))
    (ht : rowArity s = 0) (hOK : RowOK s)
    (hwf : ∀ {E F n} {v : Vals (C E F) n} {U}, g v = .ok U → Vals.WF v → U.WF)
    (hG : ∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs))
    (hT : ∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs))
    (hb : ∀ σ D E F xs (n : USize) (v : Vals (C E F) n) (U), g v = .ok U →
      argB σ D (C E F) (T E F) (.prim r) xs = known r.sym D.dom >>= fun p => bld E F p.1 p.2)
    (hB : ∀ {Γ E F nv} {v : Vals (C E F) nv} {U cs n fg rs kk out}, g v = .ok U → Vals.WF v → ColsOf (C E F) cs →
      (∃ c, ColsOf (T E F) c) → rs[n]? = some (.size nv) → (Cols.regs cs).mapM (fun i => rs[i]?) = some v.regVals → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf (C E F) W.key → ColsOf (T E F) W.val →
        TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (bld E F n cs >>= kk) rs out) : RowSound r := by
  refine rowSound_ofValsAs (C := C) (T := T) (g := g) (bld := bld) (fun os ho K hK => ?_) hwf hG hT hb hB
  have hR := (hOK r _ _ [] hs (by simp [ht]) (by simp)).2 [] (by trivial) K hK
  unfold primGen at hR
  rw [hs, hr, ht] at hR
  simp only [List.length_nil, ne_eq, not_true_eq_false, if_false, List.map_nil, ho] at hR
  rwa [dif_pos ⟨trivial, trivial⟩] at hR

/-- `rowSound_ofValsWF` for a builder lemma that holds at any values. -/
theorem rowSound_ofVals {r : Prim} {s : String} {C T : Obj → Obj → Obj}
    {g : {E F : Obj} → {n : USize} → Vals (C E F) n → Except String (Tab (C E F) (T E F))}
    {bld : Obj → Obj → Nat → Cols → Bld TabB} (hs : r.sym = s)
    (hr : rowGens.lookup s = some (fun os _ => some ⟨C (os.getD 0 .long) (os.getD 1 .long),
      T (os.getD 0 .long) (os.getD 1 .long), GenK.ofVals _ _ g⟩))
    (ht : rowArity s = 0) (hOK : RowOK s)
    (hwf : ∀ {E F n} {v : Vals (C E F) n} {U}, g v = .ok U → Vals.WF v → U.WF)
    (hG : ∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs))
    (hT : ∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs))
    (hb : ∀ σ D E F xs (n : USize) (v : Vals (C E F) n) (U), g v = .ok U →
      argB σ D (C E F) (T E F) (.prim r) xs = known r.sym D.dom >>= fun p => bld E F p.1 p.2)
    (hB : ∀ {Γ E F nv} {v : Vals (C E F) nv} {U cs n fg rs kk out}, g v = .ok U → ColsOf (C E F) cs →
      (∃ c, ColsOf (T E F) c) → rs[n]? = some (.size nv) → (Cols.regs cs).mapM (fun i => rs[i]?) = some v.regVals → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf (C E F) W.key → ColsOf (T E F) W.val →
        TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (bld E F n cs >>= kk) rs out) : RowSound r :=
  rowSound_ofValsWF hs hr ht hOK hwf hG hT hb fun hU _ => hB hU

theorem Pushes.typedBind{α β : Type} {Q : α → Prop} {l : Nat} {b : Bld α} {f : α → Bld β}
    (hb : Typed 0 Q b) (hf : ∀ a, Pushes l (f a)) : Pushes l (b >>= f) := by
  simpa using Pushes.bind (k := 0) (Pushes.typed hb) hf

/-- `unconsB`'s recipe at any domain registers: its body runs on fresh parameters (`typedFunV`). -/
private theorem typedUncons {m : Nat} (B : Obj) (left : Bool) (n : Nat) (X : Cols) :
    Typed m (fun _ => True) (unconsB B left n X) := by
  unfold unconsB
  have hz := Nat.zero_le
  refine (typedFunV (fun n X _ hn hX _ => ?_) fun n X _ => ?_).mono fun _ _ => trivial
  · refine Typed.mono (Q := fun U : TabB => AllGe m U.regs) ((Typed.arrCol _ X hX).bind fun r hr => ?_) fun _ _ => trivial
    obtain ⟨mm, lo, hi, f⟩ := r
    obtain ⟨h1, h2, h3, h4⟩ := hr
    dsimp only
    refine (Typed.sumBoundB hn h1).bind fun _ _ => (Typed.mapB hn h2 h3).bind fun c hc =>
      (Typed.whereB hn hc).bind fun r hr => ?_
    obtain ⟨M, sel⟩ := r
    obtain ⟨hM, -⟩ := hr
    refine (Typed.gatherCols hM n X hn hX).bind fun _ _ => ?_
    split
    · exact Typed.gatherB.bind fun sM hsM => (Typed.gatherCols hM mm f h1 h4).bind fun _ _ =>
        (Typed.repathAny _ _ _).bind fun _ _ => Typed.wordsB.bind fun w hw => (Typed.mapB hM hsM hw).bind fun _ _ =>
        Typed.gatherB.bind fun _ _ => (Typed.repathAny _ _ _).bind fun _ _ => Typed.canonTAny _
    · exact Typed.gatherB.bind fun e he => Typed.wordsB.bind fun w hw => (Typed.mapB hM he hw).bind fun _ _ =>
        Typed.gatherB.bind fun _ _ => (Typed.repathAny _ _ _).bind fun _ _ => (Typed.gatherCols hM mm f h1 h4).bind
        fun _ _ => (Typed.repathAny _ _ _).bind fun _ _ => Typed.canonTAny _
  · refine Pushes.bind (k := 0) (l := 2) ?_ fun r => ?_
    · unfold arrCol
      split
      · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
      · exact Pushes.throw _
    obtain ⟨mm, lo, hi, f⟩ := r
    dsimp only
    refine Pushes.typedBind (Typed.sumBoundB (hz n) (hz mm)) fun _ => ?_
    refine Pushes.typedBind (Typed.mapB (hz n) (hz lo) (hz hi)) fun c => ?_
    refine Pushes.bind (k := 1) (l := 1) (Pushes.whereB _ _) fun r => ?_
    obtain ⟨M, sel⟩ := r
    refine Pushes.typedBind (Typed.gatherCols (ix := sel) (hz M) n X (hz n) fun a _ => hz a) fun _ => ?_
    split
    · exact Pushes.typedBind Typed.gatherB fun sM => Pushes.typedBind (Typed.gatherCols (ix := sM) (hz M) mm f
        (hz _) fun a _ => hz a) fun _ => Pushes.typedBind (Typed.repathAny _ _ _) fun _ =>
        Pushes.typedBind Typed.wordsB fun w => Pushes.typedBind (Typed.mapB (hz M) (hz sM) (hz w)) fun _ =>
        Pushes.typedBind Typed.gatherB fun _ => Pushes.typedBind (Typed.repathAny _ _ _) fun _ => Pushes.canonT _
    · exact Pushes.typedBind Typed.gatherB fun e => Pushes.typedBind Typed.wordsB fun w =>
        Pushes.typedBind (Typed.mapB (hz M) (hz e) (hz w)) fun _ => Pushes.typedBind Typed.gatherB fun _ =>
        Pushes.typedBind (Typed.repathAny _ _ _) fun _ => Pushes.typedBind (Typed.gatherCols (hz M) mm f
        (hz _) fun a _ => hz a) fun _ => Pushes.typedBind (Typed.repathAny _ _ _) fun _ => Pushes.canonT _

/-- The `uncons`/`unsnoc` arm of `rowB`: `unconsB` at an array source, else a throw. -/
private theorem argB_uncons {r : Prim} {c : Lean.Name} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (c, es)) {left : Bool}
    (hc : c = ``Tab.uncons ∧ left = true ∨ c = ``Tab.unsnoc ∧ left = false) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E B xs, argB σ D (.arr E) B (.prim r) xs =
      known r.sym D.dom >>= fun p => unconsB E left p.1 p.2 := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E B xs => ?_⟩ <;>
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun _ => Grows.unconsB _ _ _ _
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => typedUncons _ _ _ _
       · exact Typed.throw _)
    | skip
  have e : (``Tab.unsnoc == ``Tab.uncons) = false := by simp
  simp only [e]

theorem rowSound_uncons {r : Prim} {es : List Lean.Expr} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.uncons, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "uncons" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_uncons h (.inl ⟨rfl, rfl⟩)
  intro A B xs hx
  exact rowSound_ofValsWF (C := fun E _ => .arr E) (T := fun E _ => .prod E (.arr E)) (g := Tab.uncons)
    (bld := fun E _ n X => unconsB E true n X) hs rfl rfl rowOK_uncons Tab.uncons_wf hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs) (fun hU _ hcs _ hn hx hfo hkk => unconsB_builds h63 hU hcs hn hx hfo hkk) xs hx

theorem rowSound_unsnoc {r : Prim} {es : List Lean.Expr} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.unsnoc, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "unsnoc" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_uncons h (.inr ⟨rfl, rfl⟩)
  intro A B xs hx
  exact rowSound_ofValsWF (C := fun E _ => .arr E) (T := fun E _ => .prod (.arr E) E) (g := Tab.unsnoc)
    (bld := fun E _ n X => unconsB E false n X) hs rfl rfl rowOK_unsnoc Tab.unsnoc_wf hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs) (fun hU _ hcs _ hn hx hfo hkk => unsnocB_builds h63 hU hcs hn hx hfo hkk) xs hx

/-! ## `toNonEmpty` (`Tab.toNonEmpty`, `toNonEmptyB`) -/

private theorem growsToNonEmpty {I} [FunsClosed I] (n : Nat) (X : Cols) : Grows I (toNonEmptyB n X) := by
  change Grows I (funV n X [] fun n X _ => nonEmptyBody n X)
  exact Grows.funV fun n X _ => growsToNonEmptyBody n X

/-- The `toNonEmpty` arm of `rowB`: `toNonEmptyB` at an array source, else a throw. -/
private theorem argB_toNonEmpty {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.toNonEmpty, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E B xs, argB σ D (.arr E) B (.prim r) xs = known r.sym D.dom >>= fun p => toNonEmptyB p.1 p.2 := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E B xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun p => growsToNonEmpty p.1 p.2
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun p _ => typedToNonEmpty p.1 p.2
       · exact Typed.throw _)
    | skip

theorem rowSound_toNonEmpty {r : Prim} {es : List Lean.Expr} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.toNonEmpty, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "toNonEmpty" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_toNonEmpty h
  intro A B xs hx
  exact rowSound_ofValsWF (C := fun E _ => .arr E) (T := fun E _ => .nonEmpty E) (g := Tab.toNonEmpty)
    (bld := fun _ _ n X => toNonEmptyB n X) hs rfl rfl rowOK_toNonEmpty Tab.toNonEmpty_wf hG hT
    (fun σ D E _ xs _ _ _ _ => hb σ D E _ xs)
    (fun hU _ hcs _ hn hx hfo hkk => toNonEmptyB_builds h63 hU hcs hn hx hfo hkk) xs hx

/-! ## `nil` (`Tab.nil`, `nilB`) -/

private theorem typedNil {m : Nat} (B : Obj) (n : Nat) (X : Cols) : Typed m (fun _ => True) (nilB B n X) := by
  unfold nilB
  have hz := Nat.zero_le
  refine (typedFunV (fun n X _ hn _ _ => ?_) fun n X _ => ?_).mono fun _ _ => trivial
  · exact Typed.wordsB.bind fun c hc => (Typed.mapB hn hc hc).bind fun _ _ => (Typed.lit _).bind fun _ h0 =>
      (Typed.noneB h0 B ".e").bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial
  · refine Pushes.typedBind Typed.wordsB fun c => Pushes.typedBind (Typed.mapB (hz n) (hz c) (hz c)) fun _ => ?_
    exact Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun z0 =>
      Pushes.typedBind (Typed.noneB (hz z0) B ".e") fun _ => Pushes.canonT _

/-- The `nil` arm of `rowB`: `nilB` at an array target, else a throw. -/
private theorem argB_nil {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``GenK.nil, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D A E xs, argB σ D A (.arr E) (.prim r) xs = known r.sym D.dom >>= fun p => nilB E p.1 p.2 := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D A E xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun _ => grows_nilB _ _ _
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => typedNil _ _ _
       · exact Typed.throw _)
    | skip

theorem rowSound_nil {r : Prim} {es : List Lean.Expr} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``GenK.nil, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "nil" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_nil h
  intro A B xs hx
  exact rowSound_ofValsWF (C := fun E _ => E) (T := fun _ F => .arr F) (g := Tab.nil)
    (bld := fun _ F n X => nilB F n X) hs rfl rfl rowOK_nil Tab.nil_wf hG hT
    (fun σ D E F xs _ _ _ _ => hb σ D E F xs)
    (fun hU _ hcs hBc hn hx hfo hkk => nilB_builds h63 hU hcs (ColsOf.arr_inv hBc) hn hx hfo hkk) xs hx

/-! ## `at` (`Tab.atIx`, `atIxB`) -/

private theorem growsAtIx {I} [FunsClosed I] (B : Obj) (n : Nat) (X : Cols) : Grows I (atIxB B n X) := by
  unfold atIxB
  refine Grows.funV fun n X _ => (Grows.arrCol _ _).bind fun ⟨m, lo, hi, f⟩ => ?_
  dsimp only
  refine (Grows.col1 _).bind fun k => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
    (Grows.guard _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind
    fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind
    fun _ => (Grows.whereB _ _).bind fun ⟨M, sel⟩ => ?_
  exact (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun ix =>
    (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind
    fun _ => Grows.canonT _

private theorem typedAtIx {m : Nat} (B : Obj) (n : Nat) (X : Cols) : Typed m (fun _ => True) (atIxB B n X) := by
  unfold atIxB
  have hz := Nat.zero_le
  refine (typedFunV (fun n X _ hn hX _ => ?_) fun n X _ => ?_).mono fun _ _ => trivial
  · have h1 : AllGe m (Cols.regs (X.take 1)) := fun a ha => hX a (by
      rw [← List.take_append_drop 1 X, Cols.regs_append]; exact List.mem_append_left _ ha)
    have h2 : AllGe m (Cols.regs (X.drop 1)) := fun a ha => hX a (by
      rw [← List.take_append_drop 1 X, Cols.regs_append]; exact List.mem_append_right _ ha)
    refine (Typed.arrCol _ _ h1).bind fun ⟨l, lo, hi, f⟩ ⟨hl, hlo, hhi, hf⟩ => ?_
    dsimp only
    refine (Typed.col1 h2).bind fun k hk => (Typed.lit _).bind fun b hb =>
      (Typed.call1 (args := #[l, b]) (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind
      fun ok hok => (Typed.guard hok (by simpa)).bind fun _ _ => (Typed.mapB hn hhi hlo).bind fun w hw =>
      (Typed.mapB hn hk hw).bind fun u hu => (Typed.mapB hn hk hk).bind fun v hv => (Typed.mapB hn hu hv).bind
      fun c hc => (Typed.whereB hn hc).bind fun ⟨M, sel⟩ ⟨hM, hs⟩ => ?_
    exact (Typed.mapB hn hlo hk).bind fun _ _ => Typed.gatherB.bind fun ix hix =>
      (Typed.gatherCols hM n X hn hX).bind fun _ _ => (Typed.gatherCols hM l f hl hf).bind fun _ _ =>
      (Typed.repathAny _ _ _).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial
  · refine Pushes.bind (k := 0) (l := 2) ?_ fun ⟨l, lo, hi, f⟩ => ?_
    · unfold arrCol
      split
      · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
      · exact Pushes.throw _
    dsimp only
    refine Pushes.bind (k := 0) (l := 2) ?_ fun k => ?_
    · unfold col1
      split
      · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
      · exact Pushes.throw _
    refine Pushes.typedBind (Typed.lit _) fun b => Pushes.typedBind (Typed.call1 (args := #[l, b]) fun _ _ => hz _)
      fun ok => Pushes.typedBind (Typed.guard (hz ok) fun _ _ => hz _) fun _ =>
      Pushes.typedBind (Typed.mapB (hz n) (hz hi) (hz lo)) fun w => Pushes.typedBind (Typed.mapB (hz n) (hz k) (hz w))
      fun u => Pushes.typedBind (Typed.mapB (hz n) (hz k) (hz k)) fun v =>
      Pushes.typedBind (Typed.mapB (hz n) (hz u) (hz v)) fun c => ?_
    refine Pushes.bind (k := 1) (l := 1) (Pushes.whereB _ _) fun ⟨M, sel⟩ => ?_
    exact Pushes.typedBind (Typed.mapB (hz n) (hz lo) (hz k)) fun _ => Pushes.typedBind Typed.gatherB fun ix =>
      Pushes.typedBind (Typed.gatherCols (ix := sel) (hz M) n X (hz n) fun a _ => hz a) fun _ =>
      Pushes.typedBind (Typed.gatherCols (ix := ix) (hz M) l f (hz l) fun a _ => hz a) fun _ =>
      Pushes.typedBind (Typed.repathAny _ _ _) fun _ => Pushes.canonT _

/-- The `at` arm of `rowB`: `atIxB` at an (array, `i64`) source, else a throw. -/
private theorem argB_atIx {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.atRow, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E B xs, argB σ D (.prod (.arr E) .long) B (.prim r) xs =
      known r.sym D.dom >>= fun p => atIxB E p.1 p.2 := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E B xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun _ => growsAtIx _ _ _
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => typedAtIx _ _ _
       · exact Typed.throw _)
    | skip

theorem rowSound_at {r : Prim} {es : List Lean.Expr} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.atRow, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "at" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_atIx h
  intro A B xs hx
  refine rowSound_ofValsWF (C := fun E N => .prod (.arr E) N) (T := fun E _ => E) (g := Tab.atRow)
    (bld := fun E _ n X => atIxB E n X) hs rfl rfl rowOK_at ?_ hG hT ?_ ?_ xs hx
  · -- only an `i64` index object has a table, `Tab.atIx`
    intro E N n v U hU hv
    unfold Tab.atRow at hU
    dsimp only at hU
    split at hU
    · exact Tab.atIx_wf hU hv
    · cases hU
  · intro σ D E N xs n v U hU
    unfold Tab.atRow at hU
    dsimp only at hU
    split at hU
    · exact hb σ D E _ xs
    · cases hU
  · intro Γ E N nv v U cs n fg rs kk out hU _ hcs _ hn hx hfo hkk
    unfold Tab.atRow at hU
    dsimp only at hU
    split at hU
    · exact atIxB_builds h63 hU hcs hn hx hfo hkk
    · cases hU

/-! ## Rows composed after the keys (`GenK.after`): `snoc`, `cons`, `zip` -/

/-- `rowSound_ofValsWF` at `GenK.after f`: the recipe is `coreflB` of the context's values (`Tab.idU`), then the row's
    builder `bld`, whose lemma is stated at any table. -/
theorem rowSound_after {r : Prim} {s : String} {C T : Obj → Obj → Obj}
    {f : (E F : Obj) → {K : Obj} → Tab K (C E F) → Except String (Tab K (T E F))}
    {bld : Obj → Obj → TabB → Bld TabB} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hs : r.sym = s)
    (hr : rowGens.lookup s = some (fun os _ => some ⟨C (os.getD 0 .long) (os.getD 1 .long),
      T (os.getD 0 .long) (os.getD 1 .long), GenK.after _ _ (fun P => f _ _ P)⟩))
    (ht : rowArity s = 0) (hOK : RowOK s)
    (hwf : ∀ {E F K} {P : Tab K (C E F)} {U}, f E F P = .ok U → P.WF → U.WF)
    (hG : ∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs))
    (hT : ∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs))
    (hb : ∀ σ D E F xs, argB σ D (C E F) (T E F) (.prim r) xs =
      known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= bld E F)
    (hB : ∀ {Γ E F K} {Pv : Tab K (C E F)} {U P fg rs kk out}, f E F Pv = .ok U → Pv.WF → ColsOf K P.key →
      ColsOf (C E F) P.val → (∃ c, ColsOf (T E F) c) → TabHolds P Pv rs → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf K W.key → ColsOf (T E F) W.val →
        TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (bld E F P >>= kk) rs out) : RowSound r := by
  refine rowSound_ofValsWF (C := C) (T := T) (g := fun {E F _} v => Tab.idU v >>= fun D => f E F D)
    (bld := fun E F n cs => coreflB n cs >>= bld E F) hs hr ht hOK ?_ hG hT (fun σ D E F xs _ _ _ _ => hb σ D E F xs) ?_
  · intro E F n v U hU hv
    obtain ⟨D, hD, hU⟩ := GenK.bind_ok hU
    exact hwf hU (Tab.idU_wf hD hv)
  · intro Γ E F nv v U cs n fg rs kk out hU hv hcs hBc hn hx hfo hkk
    obtain ⟨D, hD, hU⟩ := GenK.bind_ok hU
    obtain ⟨z, hz, hzs⟩ := zMax_ok nv
    rw [bind_assoc]
    refine coreflB_dom_builds (R := (⟨nv, v, v⟩ : Tab (C E F) (C E F))) h63 hcs hx hn hD hz
      (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) hfo fun fg2 W ys he hE ho s1 s2 hW => ?_
    refine hB hU (Tab.idU_wf hD hv) (ColsOf.shape _ hcs s1) (ColsOf.shape _ hcs s2) hBc hW ho
      fun fg3 W' ys' he' hE' ho' c1 c2 hW' => ?_
    obtain ⟨e, he⟩ := he
    obtain ⟨e', he'⟩ := he'
    rw [Array.append_assoc]
    exact hkk fg3 W' (ys ++ ys') ⟨e ++ e', by rw [he', he, Array.append_assoc]⟩ (hE.trans hE') ho' c1 c2
      (by simpa only [Array.append_assoc] using hW')

/-- The `snoc` arm of `rowB`: `coreflB`, then `snocB`, at an array target. -/
private theorem argB_snoc {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.snoc, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D A E xs, argB σ D A (.arr E) (.prim r) xs =
      known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= snocB E := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D A E xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun _ => (Grows.coreflB _ _).bind fun _ => grows_snocB _ _
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ =>
             (Typed.coreflBAny _ _).bind fun _ _ => (typed_snocBAny _ _).mono fun _ _ => trivial
       · exact Typed.throw _)
    | skip

theorem rowSound_snoc {r : Prim} {es : List Lean.Expr} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.snoc, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "snoc" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_snoc h
  intro A B xs hx
  exact rowSound_after (C := fun E _ => .prod (.arr E) E) (T := fun E _ => .arr E) (f := fun _ _ _ P => Tab.snoc P)
    (bld := fun E _ P => snocB E P) h63 hs rfl rfl rowOK_snoc Tab.snoc_wf hG hT (fun σ D E _ xs => hb σ D _ E xs)
    (fun hU hw hk hv _ hP hfo hkk => snocB_builds hc h63 hU hw hk hv hP hfo hkk) xs hx

/-- The `cons` arm of `rowB`: `coreflB`, then `consB`, at an array target. -/
private theorem argB_cons {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.cons, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D A E xs, argB σ D A (.arr E) (.prim r) xs =
      known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= consB E := by
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D A E xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals first
    | (split
       · cases D.dom
         · exact Grows.throw _
         · exact (Grows.pure _).bind fun _ => (Grows.coreflB _ _).bind fun _ => grows_consB _ _
       · exact Grows.throw _)
    | (split
       · cases D.dom
         · exact Typed.throw _
         · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ =>
             (Typed.coreflBAny _ _).bind fun _ _ => (typed_consBAny _ _).mono fun _ _ => trivial
       · exact Typed.throw _)
    | skip

theorem rowSound_cons {r : Prim} {es : List Lean.Expr} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.cons, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "cons" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_cons h
  intro A B xs hx
  exact rowSound_after (C := fun E _ => .prod E (.arr E)) (T := fun E _ => .arr E) (f := fun _ _ _ P => Tab.cons P)
    (bld := fun E _ P => consB E P) h63 hs rfl rfl rowOK_cons Tab.cons_wf hG hT (fun σ D E _ xs => hb σ D _ E xs)
    (fun hU hw hk hv _ hP hfo hkk => consB_builds hc h63 hU hw hk hv hP hfo hkk) xs hx

/-- The `zip` arm of `rowB`: `coreflB`, then `zipB`, where the target pairs the source's element objects. -/
private theorem argB_zip {r : Prim} {es : List Lean.Expr}
    (h : kernRows.lookup r.sym = some (``Tab.zip, es)) :
    (∀ Γ σ D A B xs, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧
    (∀ m σ D A B xs, Typed m (fun _ => True) (argB σ D A B (.prim r) xs)) ∧
    ∀ σ D E F xs, argB σ D (.prod (.arr E) (.arr F)) (.arr (.prod E F)) (.prim r) xs =
      known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= zipB E F := by
  have hg : ∀ (Γ : Slots) (D : Dom) (a b : Obj), Grows (Slots.Ok Γ)
      (known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= zipB a b) := fun Γ D a b => by
    cases D.dom
    · exact Grows.throw _
    · exact (Grows.pure _).bind fun _ => (Grows.coreflB _ _).bind fun _ => grows_zipB _ _ _
  have ht : ∀ (m : Nat) (D : Dom) (a b : Obj), Typed m (fun _ => True)
      (known r.sym D.dom >>= fun p => coreflB p.1 p.2 >>= zipB a b) := fun m D a b => by
    cases D.dom
    · exact Typed.throw _
    · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ =>
        (Typed.coreflBAny _ _).bind fun _ _ => (typed_zipBAny _ _ _).mono fun _ _ => trivial
  refine ⟨fun Γ σ D A B xs => ?_, fun m σ D A B xs => ?_, fun σ D E F xs => ?_⟩ <;>
    rw [argB.eq_4] <;> delta rowB <;> simp [h, beq_iff_eq]
  all_goals split
  all_goals first
    | exact Grows.throw _
    | exact Typed.throw _
    | skip
  all_goals split
  all_goals first
    | exact hg _ _ _ _
    | exact ht _ _ _ _
    | exact (Grows.throw _).bind fun _ => hg _ _ _ _
    | exact (Typed.throw (Q := fun _ => True) _).bind fun _ _ => ht _ _ _ _
    | skip

theorem rowSound_zip {r : Prim} {es : List Lean.Expr} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (h : kernRows.lookup r.sym = some (``Tab.zip, es)) : RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "zip" := by grind
  obtain ⟨hG, hT, hb⟩ := argB_zip h
  intro A B xs hx
  exact rowSound_after (C := fun E F => .prod (.arr E) (.arr F)) (T := fun E F => .arr (.prod E F))
    (f := fun _ _ _ P => Tab.zip P) (bld := fun E F P => zipB E F P) h63 hs rfl rfl rowOK_zip Tab.zip_wf hG hT
    (fun σ D E F xs => hb σ D E F xs)
    (fun hU hw hk hv _ hP hfo hkk => zipB_builds h63 hU hw hk hv hP hfo hkk) xs hx

end Rel.Lang.Plan
