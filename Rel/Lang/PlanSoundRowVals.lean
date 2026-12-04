module

public import Rel.Lang.PlanSoundRowNative
public import Rel.Lang.RowB.MixOpB
public import Rel.Lang.RowB.ArithOpB

@[expose] public section

/-! The rows whose recipe is `onValsB`: the glue (`onVals_builds`, `rowSound_onVals`) once, then per row the bare
    recipe's `Grows`, `Typed` on parameters, `Pushes 2`, and its builder lemma. -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

/-- A bare builder lemma, run as the plan function `funV` (`funV1_builds`). -/
theorem onVals_builds {I : Array Fun × Array Fun → Prop} [FunsClosed I] {C E : Obj} {nv : USize} {X : Vals C nv}
    {u : Tab C E} {bare : Nat → Cols → Bld TabB} {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun}
    {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hcs : ColsOf C cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hfo : Ordered fg.1)
    (hG : ∀ n X, Grows I (bare n X))
    (hT : ∀ m n X, m ≤ n → AllGe m (Cols.regs X) → Typed m (fun _ => True) (bare n X))
    (hB : ∀ {cs n fg rs} {kk : TabB → Bld (Array Nat)} {out}, ColsOf C cs → rs[n]? = some (.size nv) →
      (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt I fg fg2 → Ordered fg2.1 → ColsOf C U.key → ColsOf E U.val →
        TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) →
      ∃ fg', Builds abiOf I fg fg' (bare n cs >>= kk) rs out)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf C U.key → ColsOf E U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (funV n cs [] (fun n X _ => bare n X) >>= kk) rs out := by
  refine funV1_builds (P := fun U => ColsOf C U.key ∧ ColsOf E U.val) (o := (tabVals u).toArray) hx hn hfo
    (fun n X _ => hG n X) ?_ ?_ ?_ ?_ ?_
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk u.key
    have h2 := ColsOf.regs_length hv u.val
    simp [TabB.regs, Cols.regs_append, tabVals] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' _ hr
    exact hT _ _ _ (Nat.le_refl _) fun a h => by rw [hr, List.mem_range'_1] at h; omega
  · intro cs' hs hr
    have hcs' : ColsOf C cs' := ColsOf.shape _ hcs hs
    have hlx := ColsOf.regs_length hcs X
    let pv : Array Val := (Val.size nv :: X.regVals).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs cs').mapM (fun i => (rs ++ pv)[i]?) = some X.regVals := by
      have := mapM_range_append (rs.push (.size nv)) X.regVals
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++ X.regVals.toArray = rs ++ pv by simp [pv]]
        at this
    refine hB hcs' hn' hxr hfo fun fg2 U ys _ _ _ hk hv h => ?_
    refine ⟨fg2, Builds.answerRegs ⟨hk, hv⟩ (tabsRegs_eq _) fun _ => reads_of ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simpa [TabHolds] using h
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by unfold TabHolds tabVals; simpa using hr)

/-- `rowSound_ofVals` for a row whose arm of `rowB` is `onValsB r.sym D (bare A B)` at every object. -/
theorem rowSound_onVals {r : Prim} {s : String} {C T : Obj → Obj → Obj}
    {g : {E F : Obj} → {n : USize} → Vals (C E F) n → Except String (Tab (C E F) (T E F))}
    {bare : Obj → Obj → Nat → Cols → Bld TabB} (hs : r.sym = s)
    (hr : rowGens.lookup s = some (fun os _ => some ⟨C (os.getD 0 .long) (os.getD 1 .long),
      T (os.getD 0 .long) (os.getD 1 .long), GenK.ofVals _ _ g⟩))
    (ht : rowArity s = 0) (hOK : RowOK s)
    (hwf : ∀ {E F n} {v : Vals (C E F) n} {U}, g v = .ok U → Vals.WF v → U.WF)
    (harg : ∀ σ D A B xs, argB σ D A B (.prim r) xs = onValsB r.sym D (bare A B))
    (hG : ∀ (I : Array Fun × Array Fun → Prop) [FunsClosed I] A B n X, Grows I (bare A B n X))
    (hT : ∀ m A B n X, m ≤ n → AllGe m (Cols.regs X) → Typed m (fun _ => True) (bare A B n X))
    (hp : ∀ A B n X, Pushes 2 (bare A B n X))
    (hB : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] {E F nv} {v : Vals (C E F) nv} {U cs n fg rs}
      {kk : TabB → Bld (Array Nat)} {out}, g v = .ok U → ColsOf (C E F) cs → rs[n]? = some (.size nv) →
      (Cols.regs cs).mapM (fun i => rs[i]?) = some v.regVals → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt I fg fg2 → Ordered fg2.1 → ColsOf (C E F) W.key → ColsOf (T E F) W.val →
        TabHolds W U (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf I fg fg' (bare (C E F) (T E F) n cs >>= kk) rs out) : RowSound r := by
  have e : ∀ σ D A B xs, argB σ D A B (.prim r) xs =
      known r.sym D.dom >>= fun p => funV p.1 p.2 [] (fun n X _ => bare A B n X) := harg
  intro A B xs hx
  refine rowSound_ofVals (C := C) (T := T) (g := g)
    (bld := fun E F n X => funV n X [] fun n X _ => bare (C E F) (T E F) n X) hs hr ht hOK hwf ?_ ?_
    (fun σ D E F xs _ _ _ _ => e σ D _ _ xs) ?_ xs hx
  · intro Γ σ D A B xs
    rw [e]
    cases D.dom
    · exact Grows.throw _
    · exact (Grows.pure _).bind fun p => Grows.funV fun n X _ => hG _ A B n X
  · intro m σ D A B xs
    rw [e]
    cases D.dom
    · exact Typed.throw _
    · exact (Typed.pure (Q := fun _ => True) trivial).bind fun p _ =>
        (typedFunV (fun n X _ hn hX _ => hT m A B n X hn hX) fun n X _ => hp A B n X).mono fun _ _ => trivial
  · intro Γ E F nv v U cs n fg rs kk out hU hcs _ hn hx hfo hkk
    exact onVals_builds hcs hn hx hfo (fun n X => hG _ _ _ n X) (fun m n X => hT m _ _ n X)
      (fun hcs hn hx hfo hkk => hB hU hcs hn hx hfo hkk) hkk

theorem Pushes.mapB (o : Kernel.Op) (n a b : Nat) (t s : QAtomicType) (pre post : List (Kernel.Op × UInt64)) :
    Pushes 2 (Plan.mapB o n a b t s pre post) := by
  unfold Plan.mapB
  have hz := Nat.zero_le
  refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun c0 => Pushes.bind (k := 1) (l := 0) (Pushes.lit _) fun c1 => ?_
  refine Pushes.typed (Q := fun _ => True) ((Typed.lit _).bind fun c2 _ => (Typed.lit _).bind fun c3 _ =>
    (Typed.ctorB (m := 0) (fun _ _ => hz _) (fun _ _ => hz _) _).bind fun _ _ =>
    (Typed.srcB (hz _) (hz _)).bind fun _ _ => (Typed.srcB (hz _) (hz _)).bind fun _ _ =>
    (Typed.listB fun _ _ => hz _).bind fun _ _ => (Typed.lit _).bind fun _ _ => (Typed.lit _).bind fun _ _ =>
    (Typed.callK fun _ _ => hz _).bind fun _ _ => (Typed.nth (fun _ _ => hz _) _ _).mono fun _ _ => trivial)

private theorem pushesCol1 {α : Type} {X : Cols} {f : Nat → Bld α} (hf : ∀ a, Pushes 2 (f a)) :
    Pushes 2 (Plan.col1 X >>= f) := by
  refine Pushes.bind (k := 0) (l := 2) ?_ hf
  unfold Plan.col1
  split
  · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
  · exact Pushes.throw _

/-! ## `mix` (`Tab.mixOp`, `mixOpB`) -/

private theorem growsMix {I} [FunsClosed I] (A B : Obj) (n : Nat) (X : Cols) : Grows I (mixOpB A B n X) := by
  unfold mixOpB
  split
  · exact (Grows.col1 _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.pure _
  · exact Grows.throw _

private theorem typedMix {m : Nat} (A B : Obj) (n : Nat) (X : Cols) (hn : m ≤ n) (hX : AllGe m (Cols.regs X)) :
    Typed m (fun _ => True) (mixOpB A B n X) := by
  unfold mixOpB
  split
  · exact (Typed.col1 hX).bind fun e he => (Typed.mapB hn he he).bind fun _ _ =>
      Typed.pure (Q := fun _ => True) trivial
  · exact Typed.throw _

private theorem pushesMix (A B : Obj) (n : Nat) (X : Cols) : Pushes 2 (mixOpB A B n X) := by
  unfold mixOpB
  split
  · exact pushesCol1 fun e => Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ =>
      Pushes.typed (Typed.pure (Q := fun _ => True) trivial)
  · exact Pushes.throw _

theorem rowSound_mix {r : Prim} {es : List Lean.Expr} (h : kernRows.lookup r.sym = some (``Tab.mixOp, es)) :
    RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "mix" := by grind
  intro A B xs hx
  refine rowSound_onVals (C := fun E _ => E) (T := fun E _ => E) (g := Tab.mixOp) (bare := mixOpB)
    hs rfl rfl rowOK_mix Tab.mixOp_wf ?_ (fun I _ => growsMix) (fun _ => typedMix) pushesMix ?_ xs hx
  · intro σ D A B xs
    rw [argB.eq_4]; delta rowB; simp [h, beq_iff_eq]
  · intro I _ E F nv v U cs n fg rs kk out hU hcs hn hx hfo hkk
    cases E with
    | atom t =>
      cases t <;> first
        | exact mixOpB_builds hU hcs hn hx hfo hkk
        | cases hU
    | _ => cases hU

/-! ## The arithmetic rows (`Tab.arithOp`, `arithOpB`) -/

/-- What `ap` preserves, `fverbBy`'s composition of `ap`s has. -/
private theorem fverbBy_ind {α : Type} {P : α → Prop} {ap : Kernel.Op → α → α → Except String α} {k : UInt8} {x y r : α}
    (hap : ∀ o a b r, P a → P b → ap o a b = .ok r → P r) (hx : P x) (hy : P y) (h : fverbBy ap k x y = .ok r) : P r := by
  have fold : ∀ (c : List (Kernel.Op × UInt64)) (q : α), P q → c.foldlM (fun q p => ap p.1 q q) q = .ok r → P r := by
    intro c
    induction c with
    | nil => intro q hq h; cases h; exact hq
    | cons p c ih =>
      intro q hq h
      rw [List.foldlM_cons] at h
      obtain ⟨q', h1, h2⟩ := Except.bind_eq_ok'.1 h
      exact ih q' (hap _ _ _ _ hq hq h1) h2
  unfold fverbBy at h
  split at h
  · obtain ⟨q, h1, h2⟩ := Except.bind_eq_ok'.1 h
    exact fold _ q (hap _ _ _ _ hx hy h1) h2
  · split at h
    · obtain ⟨q, h1, h⟩ := Except.bind_eq_ok'.1 h
      obtain ⟨f, h2, h⟩ := Except.bind_eq_ok'.1 h
      obtain ⟨w, h3, h4⟩ := Except.bind_eq_ok'.1 h
      have hq := hap _ _ _ _ hx hy h1
      have hf := hap _ _ _ _ hq hq h2
      exact hap _ _ _ _ hx (hap _ _ _ _ hy hf h3) h4
    · cases h

/-- A builder of binds, `if`s and the primitives: the goals left are its other builders' `Grows`. -/
local macro "gr" : tactic => `(tactic| repeat' first
  | (with_reducible refine Grows.bind ?_ (fun _ => ?_))
  | (with_reducible exact Grows.pure _) | (with_reducible exact Grows.throw _)
  | (with_reducible exact Grows.mapB _ _ _ _ _ _ _ _) | (with_reducible exact Grows.lit _)
  | (with_reducible exact Grows.call1 _ _) | (with_reducible exact Grows.callK _ _)
  | (with_reducible exact Grows.nth _ _ _) | (with_reducible exact Grows.ctorB _ _ _)
  | (with_reducible exact Grows.projB _ _ _ _) | (with_reducible exact Grows.srcB _ _)
  | (with_reducible exact Grows.listB _) | (with_reducible exact Grows.wordsB _ _)
  | (with_reducible exact Grows.scanB _ _ _ _ _) | (with_reducible exact Grows.whereB _ _)
  | (with_reducible exact Grows.keepB _ _) | (with_reducible exact Grows.emit rfl _)
  | (with_reducible refine Grows.ite ?_ ?_) | (with_reducible refine Grows.mapM (fun _ => ?_) _)
  | split | exact Grows.throw _ | dsimp only)

private theorem growsStep {I} [FunsClosed I] (t : QAtomicType) (k : UInt8) (n a b : Nat) :
    Grows I (stepB t k n a b) := by
  have wide : ∀ x, Grows I (wideB t n x) := fun x => by unfold wideB; gr
  have verb : ∀ r, fverbBy (fun o (x y : Bld Nat) => pure do mapB o n (← x) (← y)) k (wideB t n a) (wideB t n b) = .ok r →
      Grows I r := fun r h => by
    refine fverbBy_ind (P := fun c => Grows I c) (fun o x y r hx hy h => ?_) (wide a) (wide b) h
    cases h
    exact hx.bind fun _ => hy.bind fun _ => Grows.mapB _ _ _ _ _ _ _ _
  unfold stepB
  split
  · gr
  all_goals first
    | exact Grows.throw _
    | (dsimp only
       split
       · refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
         gr
       · unfold ofExc
         split
         · next r h => rw [pure_bind]; refine (verb r h).bind fun _ => ?_; gr
         · next e _ =>
             have thr : ∀ f : Bld Nat → Bld (Nat × Nat), (throw e : Bld (Bld Nat)) >>= f = throw e := fun _ => rfl
             rw [thr]; exact Grows.throw _)

private theorem growsFailAt {I} [FunsClosed I] (n flag : Nat) (msg : String) (ws : List Nat) :
    Grows I (failAtB n flag msg ws) := by
  unfold failAtB
  gr
  refine (?_ : Grows I (Plan.ite _ _ _)).bind fun _ => Grows.pure _
  gr
  refine (?_ : Grows I (Plan.emit _ _)).bind fun _ => Grows.pure _
  gr

private theorem growsArithOvf {I} [FunsClosed I] (n a b keep : Nat) : Grows I (arithOvfB n a b keep) := by
  unfold arithOvfB; gr

private theorem growsPairCols {I} [FunsClosed I] (s : String) (X : Cols) : Grows I (pairCols s X) := by
  unfold pairCols; split <;> first | exact Grows.pure _ | exact Grows.throw _

private theorem growsArith (s : String) {I} [FunsClosed I] (A B : Obj) (n : Nat) (X : Cols) :
    Grows I (arithOpB s A B n X) := by
  unfold arithOpB
  repeat' first
    | (with_reducible exact growsPairCols _ _) | (with_reducible exact growsStep _ _ _ _ _)
    | (with_reducible exact growsFailAt _ _ _ _) | (with_reducible exact growsArithOvf _ _ _ _)
    | (with_reducible refine Grows.bind ?_ (fun _ => ?_))
    | (with_reducible exact Grows.pure _) | (with_reducible exact Grows.throw _)
    | (with_reducible exact Grows.mapB _ _ _ _ _ _ _ _) | (with_reducible exact Grows.lit _)
    | (with_reducible exact Grows.callK _ _) | (with_reducible exact Grows.nth _ _ _)
    | (with_reducible exact Grows.ctorB _ _ _) | (with_reducible exact Grows.srcB _ _)
    | (with_reducible exact Grows.listB _) | (with_reducible exact Grows.keepB _ _)
    | split | exact Grows.throw _ | dsimp only

end Rel.Lang.Plan
