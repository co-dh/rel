module

public import Rel.Lang.PlanSoundRowNative
public import Rel.Lang.RowB.MixOpB
public import Rel.Lang.RowB.ArithOpB
public import Rel.Lang.RowB.SuccOpB
public import Rel.Lang.RowB.CastB
public import Rel.Lang.RowB.FloatOpB
public import Rel.Lang.RowB.CmpOpB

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

private theorem typedPairCols {m : Nat} (s : String) (X : Cols) (h : AllGe m (Cols.regs X)) :
    Typed m (fun p => m ≤ p.1 ∧ m ≤ p.2) (pairCols s X) := by
  unfold pairCols
  rcases X with _ | ⟨c0, _ | ⟨c1, r⟩⟩
  · exact Typed.throw _
  · cases c0 <;> exact Typed.throw _
  · cases c0 <;> cases c1 <;> first
      | exact Typed.throw _
      | exact Typed.pure ⟨h _ (by simp [Cols.regs, Col.regs]), h _ (by simp [Cols.regs, Col.regs])⟩

/-- A builder of binds, `if`s, `match`es and the primitives is `Typed`, its reads being earlier results or parameters;
    the extra rules are its other builders. -/
local macro "ge" : tactic => `(tactic| first
  | assumption | exact Nat.zero_le _ | exact And.left (by assumption) | exact And.right (by assumption))

local macro "ty" : tactic => `(tactic| repeat' first
  | (with_reducible apply Typed.bind) | (with_reducible intro _ _)
  | (with_reducible exact Typed.mapB (by ge) (by ge) (by ge))
  | (with_reducible exact Typed.wordsB) | (with_reducible exact Typed.lit _)
  | (with_reducible exact Typed.pure trivial)
  | (with_reducible exact Typed.pure ⟨by ge, by ge⟩)
  | (with_reducible_and_instances exact Typed.throw _)
  | split | dsimp only)

/-- `stepB`'s float verb run on builders is `Typed`. -/
private theorem typedVerb {m : Nat} {t : QAtomicType} {k : UInt8} {n a b : Nat} (hn : m ≤ n) (ha : m ≤ a)
    (hb : m ≤ b) {r : Bld Nat}
    (h : fverbBy (fun o (x y : Bld Nat) => pure do mapB o n (← x) (← y)) k (wideB t n a) (wideB t n b) = .ok r) :
    Typed m (fun r => m ≤ r) r := by
  have wide : ∀ x, m ≤ x → Typed m (fun r => m ≤ r) (wideB t n x) := fun x hx => by
    unfold wideB; split
    · exact Typed.pure hx
    · exact Typed.mapB hn hx hx
  refine fverbBy_ind (P := fun c => Typed m (fun r => m ≤ r) c) (fun o x y r hx hy h => ?_) (wide a ha) (wide b hb) h
  cases h
  exact hx.bind fun _ h1 => hy.bind fun _ h2 => Typed.mapB hn h1 h2

private theorem typedStep {m : Nat} (t : QAtomicType) (k : UInt8) {n a b : Nat} (hn : m ≤ n) (ha : m ≤ a)
    (hb : m ≤ b) : Typed m (fun p => m ≤ p.1 ∧ m ≤ p.2) (stepB t k n a b) := by
  unfold stepB
  split
  · ty
  all_goals first
    | exact Typed.throw _
    | (dsimp only
       split
       · refine (Typed.mapB hn ha hb).bind fun _ _ => ?_
         ty
       · unfold ofExc
         split
         · next r h => rw [pure_bind]; refine (typedVerb hn ha hb h).bind fun _ _ => ?_; ty
         · next e _ =>
             have thr : ∀ f : Bld Nat → Bld (Nat × Nat), (throw e : Bld (Bld Nat)) >>= f = throw e := fun _ => rfl
             rw [thr]; exact Typed.throw _)

private theorem typedFailAt {m n flag : Nat} (msg : String) {ws : List Nat} (hn : m ≤ n) (hf : m ≤ flag)
    (hws : ∀ w ∈ ws, m ≤ w) : Typed m (fun _ => True) (failAtB n flag msg ws) := by
  unfold failAtB
  refine (Typed.whereB hn hf).bind fun p hp => ?_
  obtain ⟨r, q⟩ := p
  obtain ⟨hr, -⟩ := hp
  dsimp only at hr ⊢
  refine (Typed.lit _).bind fun z hz => (Typed.call1 (by simp; omega)).bind fun c hc => ?_
  refine (?_ : Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.ite _ _ _)).bind fun _ _ => Typed.pure (Q := fun _ => True) trivial
  refine Typed.ite hc (Typed.pure (by simp)) ?_
  refine Typed.wordsB.bind fun z hz => ?_
  refine (Typed.scanB hn (fun s h => by cases h; exact hz) (fun a h => by simp at h; rcases h with rfl | rfl <;> assumption)).bind
    fun sc hsc => (Typed.nth hsc _ _).bind fun P hP => Typed.wordsB.bind fun one hone =>
    (Typed.mapB hn hP hone).bind fun e he => (Typed.mapB hn hf he).bind fun fst hfst => ?_
  refine (Typed.mapM (Q := fun r => m ≤ r) fun w hw => ?_).bind fun xs hxs => ?_
  · refine (Typed.mapB hn (hws w hw) hfst).bind fun y hy => ?_
    refine (Typed.scanB hn (fun s h => by cases h; exact hz) (fun a h => by simp at h; rcases h with rfl | rfl <;> assumption)).bind
      fun sc hsc => (Typed.nth hsc _ _).bind fun fo hfo => Typed.projB hfo _ _ _
  · refine Typed.bind (Q := fun _ => True) ?_ (fun _ _ => Typed.pure (by simp))
    refine (?_ : Typed m (fun _ => True) (Plan.emit _ _ >>= fun _ => Pure.pure PUnit.unit))
    refine (Typed.emit (fun fs a ha hlt => ?_) 0).bind fun _ _ => Typed.pure trivial
    simp [reads] at ha
    exact absurd (hxs a ha) (by omega)

private theorem typedArithOvf {m n a b keep : Nat} (hn : m ≤ n) (ha : m ≤ a) (hb : m ≤ b) (hk : m ≤ keep) :
    Typed m (fun r => m ≤ r) (arithOvfB n a b keep) := by
  unfold arithOvfB
  refine (Typed.mapB hn hb hb).bind fun z hz => ?_
  refine (Typed.mapB hn ha ha).bind fun x hx => (Typed.mapB hn hb hb).bind fun y hy =>
    (Typed.mapB hn hx hy).bind fun u hu => ?_
  exact (Typed.mapB hn hk hk).bind fun v hv => (Typed.mapB hn hz hz).bind fun w hw =>
    (Typed.mapB hn hv hw).bind fun q hq => Typed.mapB hn hu hq

/-- `ty` with `arithOpB`'s builders. -/
local macro "tyA" : tactic => `(tactic| repeat' first
  | simp only [AllGe, List.mem_toArray, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  | (with_reducible apply And.intro) | ge
  | (with_reducible apply Typed.bind) | (with_reducible intro _ _)
  | (with_reducible exact Typed.mapB (by ge) (by ge) (by ge))
  | (with_reducible exact Typed.lit _)
  | (with_reducible exact Typed.ctorB (by simp) (by simp) _)
  | (with_reducible apply Typed.srcB) | (with_reducible apply Typed.listB) | (with_reducible apply Typed.callK)
  | (with_reducible apply Typed.nth) | (with_reducible apply typedStep) | (with_reducible apply typedArithOvf)
  | (with_reducible apply typedFailAt)
  | (with_reducible exact Typed.pure trivial)
  | (with_reducible_and_instances exact Typed.throw _)
  | split | dsimp only)

/-- `keepB` of the values `X` against one answer column. -/
private theorem typedKeepCol {m n w f : Nat} {X : Cols} {u : QAtomicType} (hn : m ≤ n) (hX : AllGe m (Cols.regs X))
    (hw : m ≤ w) (hf : m ≤ f) : Typed m (fun _ => True) (keepB ⟨n, X, [.atom "" u w]⟩ f) := by
  refine (Typed.keepB (fun x hx => ?_) hf).mono fun _ _ => trivial
  simp [TabB.regs, Cols.regs_append, Cols.regs, Col.regs] at hx
  rcases hx with rfl | hx | rfl
  · exact hn
  · exact hX _ hx
  · exact hw

private theorem typedArith {m : Nat} (s : String) (A B : Obj) {n : Nat} {X : Cols} (hn : m ≤ n)
    (hX : AllGe m (Cols.regs X)) : Typed m (fun _ => True) (arithOpB s A B n X) := by
  have keep : ∀ (u : QAtomicType) (w f : Nat), m ≤ w → m ≤ f →
      Typed m (fun _ => True) (keepB ⟨n, X, [.atom "" u w]⟩ f) := fun _ _ _ hw hf => typedKeepCol hn hX hw hf
  unfold arithOpB
  split
  · split
    · refine (typedPairCols s X hX).bind fun ⟨a, b⟩ ⟨ha, hb⟩ => (typedStep _ _ hn ha hb).bind fun ⟨w, f⟩ ⟨hw, hf⟩ => ?_
      dsimp only
      split
      · refine (typedArithOvf hn ha hb hf).bind fun _ hv => (typedFailAt _ hn hv ?_).bind fun _ _ => keep _ _ _ hw hf
        intro x h; simp at h; rcases h with rfl | rfl <;> assumption
      · exact keep _ _ _ hw hf
    · exact Typed.throw _
  · split
    · refine (typedPairCols s X hX).bind fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
      dsimp only
      split
      · exact (Typed.mapB hn ha hb).bind fun _ _ => Typed.pure (Q := fun _ => True) trivial
      · simp only [pure_bind]
        tyA
    · exact Typed.throw _
  · exact Typed.throw _
  · exact Typed.throw _

private theorem pushesStep (t : QAtomicType) (k : UInt8) (n a b : Nat) : Pushes 2 (stepB t k n a b) := by
  have z := Nat.zero_le
  unfold stepB
  split
  · refine Pushes.typedBind (Typed.wordsB (m := 0)) fun _ => Pushes.typedBind (Typed.wordsB (m := 0)) fun _ => ?_
    dsimp only
    refine Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ => Pushes.typed (Q := fun _ => True) ?_
    tyA
  all_goals first
    | exact Pushes.throw _
    | (dsimp only
       split
       · refine Pushes.typedBind (Typed.mapB (m := 0) (z _) (z _) (z _)) fun _ => ?_
         exact Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ =>
           Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
       · unfold ofExc
         split
         · next r h =>
             rw [pure_bind]
             refine Pushes.typedBind (typedVerb (z _) (z _) (z _) h) fun _ =>
               Pushes.typedBind (Typed.mapB (m := 0) (z _) (z _) (z _)) fun _ => ?_
             exact Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ =>
               Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
         · next e _ =>
             have thr : ∀ f : Bld Nat → Bld (Nat × Nat), (throw e : Bld (Bld Nat)) >>= f = throw e := fun _ => rfl
             rw [thr]; exact Pushes.throw _)

private theorem pushesArith (s : String) (A B : Obj) (n : Nat) (X : Cols) : Pushes 2 (arithOpB s A B n X) := by
  have z := Nat.zero_le
  have hX : AllGe 0 (Cols.regs X) := fun _ _ => z _
  unfold arithOpB
  split
  · split
    · refine Pushes.typedBind (typedPairCols s X hX) fun ⟨a, b⟩ => ?_
      dsimp only
      refine Pushes.bind (k := 2) (l := 0) (pushesStep _ _ _ _ _) fun ⟨w, f⟩ => Pushes.typed (Q := fun _ => True) ?_
      dsimp only
      have keep : ∀ u : QAtomicType, Typed 0 (fun _ => True) (keepB ⟨n, X, [.atom "" u w]⟩ f) := fun _ =>
        typedKeepCol (z _) hX (z _) (z _)
      split
      · exact (typedArithOvf (z _) (z _) (z _) (z _)).bind fun _ _ =>
          (typedFailAt _ (z _) (z _) fun _ _ => z _).bind fun _ _ => keep _
      · exact keep _
    · exact Pushes.throw _
  · split
    · refine Pushes.typedBind (typedPairCols s X hX) fun ⟨a, b⟩ => ?_
      dsimp only
      split
      · exact Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ =>
          Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
      · simp only [pure_bind]
        refine Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ => Pushes.typed (Q := fun _ => True) ?_
        tyA
    · exact Pushes.throw _
  · exact Pushes.throw _
  · exact Pushes.throw _

theorem rowSound_arith {r : Prim} {es : List Lean.Expr} (h : kernRows.lookup r.sym = some (``Tab.arithOp, es)) :
    RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym ∈ arithOps.map (·.1) := by grind
  have hs' := hs
  simp [arithOps] at hs'
  intro A B xs hx
  refine rowSound_onVals (s := r.sym) (C := fun E _ => .prod E E) (T := fun E _ => E)
    (g := fun v => Tab.arithOp r.sym v) (bare := arithOpB r.sym) rfl ?_ ?_ (rowOK_arith hs)
    (fun h hv => Tab.arithOp_wf h hv) ?_ (fun I _ => growsArith r.sym) (fun _ A B n X hn hX => typedArith _ A B hn hX)
    (pushesArith r.sym) ?_ xs hx
  · repeat' rcases hs' with hs' | hs'
    all_goals rw [hs']; rfl
  · repeat' rcases hs' with hs' | hs'
    all_goals rw [hs']; rfl
  · intro σ D A B xs
    rw [argB.eq_4]; delta rowB; simp [h, beq_iff_eq]
  · intro I _ E F nv v U cs n fg rs kk out hU hcs hn hx hfo hkk
    exact arithOpB_builds hU hcs hn hx hfo hkk

/-! ## `succ` (`Tab.succOp`, `succOpB`) -/

private theorem growsSucc {I} [FunsClosed I] (A B : Obj) (n : Nat) (X : Cols) : Grows I (succOpB A B n X) := by
  unfold succOpB
  split
  · exact (Grows.col1 _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (growsFailAt _ _ _ _).bind fun _ =>
      (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.pure _
  · exact Grows.throw _

private theorem typedSucc {m : Nat} (A B : Obj) {n : Nat} {X : Cols} (hn : m ≤ n) (hX : AllGe m (Cols.regs X)) :
    Typed m (fun _ => True) (succOpB A B n X) := by
  unfold succOpB
  split
  · refine (Typed.col1 hX).bind fun e he => (Typed.mapB hn he he).bind fun f hf =>
      (typedFailAt _ hn hf ?_).bind fun _ _ => (Typed.mapB hn he he).bind fun g hg =>
      (Typed.mapB hn he hg).bind fun _ _ => Typed.pure (Q := fun _ => True) trivial
    intro x h; simp at h; subst h; exact he
  · exact Typed.throw _

private theorem pushesSucc (A B : Obj) (n : Nat) (X : Cols) : Pushes 2 (succOpB A B n X) := by
  have z := Nat.zero_le
  unfold succOpB
  split
  · refine pushesCol1 fun e => Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun f =>
      Pushes.typed (Q := fun _ => True) ?_
    exact (typedFailAt _ (z _) (z _) fun _ _ => z _).bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
      (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => Typed.pure (Q := fun _ => True) trivial
  · exact Pushes.throw _

theorem rowSound_succ {r : Prim} {es : List Lean.Expr} (h : kernRows.lookup r.sym = some (``Tab.succOp, es)) :
    RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "succ" := by grind
  intro A B xs hx
  refine rowSound_onVals (C := fun E _ => E) (T := fun E _ => E) (g := fun v => Tab.succOp v) (bare := succOpB)
    hs rfl rfl rowOK_succ (fun h hv => Tab.succOp_wf h hv) ?_ (fun I _ => growsSucc)
    (fun _ A B n X hn hX => typedSucc A B hn hX) pushesSucc ?_ xs hx
  · intro σ D A B xs
    rw [argB.eq_4]; delta rowB; simp [h, beq_iff_eq]
  · intro I _ E F nv v U cs n fg rs kk out hU hcs hn hx hfo hkk
    cases E with
    | atom t =>
      cases t <;> first
        | exact succOpB_builds hU hcs hn hx hfo hkk
        | cases hU
    | _ => cases hU

/-! ## The cast row `$` (`Tab.cast`, `castB`) -/

private theorem growsCast {I} [FunsClosed I] (A B : Obj) (n : Nat) (X : Cols) : Grows I (castB A B n X) := by
  unfold castB
  split
  · dsimp only
    split
    · rw [pure_bind]
      exact (Grows.col1 _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.keepB _ _
    · exact (Grows.throw _).bind fun _ => (Grows.col1 _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.keepB _ _
  · exact Grows.throw _

private theorem typedCast {m : Nat} (A B : Obj) {n : Nat} {X : Cols} (hn : m ≤ n) (hX : AllGe m (Cols.regs X)) :
    Typed m (fun _ => True) (castB A B n X) := by
  unfold castB
  split
  · dsimp only
    split
    · rw [pure_bind]
      exact (Typed.col1 hX).bind fun x hx => (Typed.mapB hn hx hx).bind fun w hw => Typed.wordsB.bind fun z hz =>
        (Typed.mapB hn hw hz).bind fun f hf => typedKeepCol hn hX hw hf
    · exact (Typed.throw (Q := fun _ => True) _).bind fun _ _ => (Typed.col1 hX).bind fun x hx =>
        (Typed.mapB hn hx hx).bind fun w hw => Typed.wordsB.bind fun z hz =>
        (Typed.mapB hn hw hz).bind fun f hf => typedKeepCol hn hX hw hf
  · exact Typed.throw _

private theorem pushesCast (A B : Obj) (n : Nat) (X : Cols) : Pushes 2 (castB A B n X) := by
  have z := Nat.zero_le
  have hX : AllGe 0 (Cols.regs X) := fun _ _ => z _
  unfold castB
  split
  · dsimp only
    split
    · rw [pure_bind]
      refine pushesCol1 fun x => Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun w =>
        Pushes.typed (Q := fun _ => True) ?_
      exact Typed.wordsB.bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
        typedKeepCol (z _) hX (z _) (z _)
    · exact (Pushes.throw (k := 2) _).bind (l := 0) fun _ => Pushes.typed (Q := fun _ => True)
        ((Typed.col1 hX).bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => Typed.wordsB.bind fun _ _ =>
          (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => typedKeepCol (z _) hX (z _) (z _))
  · exact Pushes.throw _

theorem rowSound_cast {r : Prim} {es : List Lean.Expr} (h : kernRows.lookup r.sym = some (``Tab.cast, es)) :
    RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym = "$" := by grind
  intro A B xs hx
  refine rowSound_onVals (C := fun E _ => E) (T := fun _ F => F) (g := fun v => Tab.cast v) (bare := castB)
    hs rfl rfl rowOK_cast (fun h hv => Tab.cast_wf h hv) ?_ (fun I _ => growsCast)
    (fun _ A B n X hn hX => typedCast A B hn hX) pushesCast ?_ xs hx
  · intro σ D A B xs
    rw [argB.eq_4]; delta rowB; simp [h, beq_iff_eq]
  · intro I _ E F nv v U cs n fg rs kk out hU hcs hn hx hfo hkk
    cases E with
    | atom s =>
      cases F with
      | atom t => exact castB_builds hU hcs hn hx hfo hkk
      | _ => cases hU
    | _ => cases hU

/-! ## The float rows (`Tab.floatOp`, `floatOpB`) -/

private theorem growsFloat (s : String) {I} [FunsClosed I] (A B : Obj) (n : Nat) (X : Cols) :
    Grows I (floatOpB s A B n X) := by
  unfold floatOpB
  dsimp only
  repeat' first
    | (with_reducible exact Grows.pure _) | (with_reducible exact Grows.throw _)
    | (with_reducible exact Grows.col1 _) | (with_reducible exact Grows.mapB _ _ _ _ _ _ _ _)
    | (with_reducible exact Grows.keepB _ _)
    | (with_reducible refine Grows.bind ?_ (fun _ => ?_))
    | split | exact Grows.throw _ | dsimp only

private theorem typedFloat {m : Nat} (s : String) (A B : Obj) {n : Nat} {X : Cols} (hn : m ≤ n)
    (hX : AllGe m (Cols.regs X)) : Typed m (fun _ => True) (floatOpB s A B n X) := by
  unfold floatOpB
  dsimp only
  split
  · split
    · exact (Typed.col1 hX).bind fun x hx => (Typed.mapB hn hx hx).bind fun w hw =>
        (Typed.mapB hn hw hw).bind fun f hf => typedKeepCol hn hX hw hf
    · exact Typed.throw _
  · split
    · split
      · rename_i hp
        simp only [Prod.mk.injEq] at hp
        have reg : ∀ {i a b x}, X[i]? = some (Col.atom a b x) → m ≤ x := fun h =>
          hX _ (Cols.regs_mem (List.mem_of_getElem? h) _ (by simp [Col.regs]))
        have hx := reg hp.1
        have hy := reg hp.2
        exact (Typed.mapB hn hx hy).bind fun w hw => (Typed.mapB hn hw hw).bind fun f hf => typedKeepCol hn hX hw hf
      · exact Typed.throw _
    · exact Typed.throw _
  · exact Typed.throw _
  · exact Typed.throw _

private theorem pushesFloat (s : String) (A B : Obj) (n : Nat) (X : Cols) : Pushes 2 (floatOpB s A B n X) := by
  have z := Nat.zero_le
  have hX : AllGe 0 (Cols.regs X) := fun _ _ => z _
  have tail : ∀ (u : QAtomicType) (w : Nat), Typed 0 (fun _ => True)
      (mapB .first n w w .u1 .i64 [] [(.ne, nulWord)] >>= fun f => keepB ⟨n, X, [.atom "" u w]⟩ f) := fun u w =>
    (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => typedKeepCol (z _) hX (z _) (z _)
  unfold floatOpB
  dsimp only
  split
  · split
    · exact pushesCol1 fun _ => Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ =>
        Pushes.typed (tail _ _)
    · exact Pushes.throw _
  · split
    · split
      · exact Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ => Pushes.typed (tail _ _)
      · exact Pushes.throw _
    · exact Pushes.throw _
  · exact Pushes.throw _
  · exact Pushes.throw _

theorem rowSound_float {r : Prim} {es : List Lean.Expr} (h : kernRows.lookup r.sym = some (``Tab.floatOp, es)) :
    RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym ∈ floatOps.map (·.1) := by grind
  have hs' := hs
  simp [floatOps] at hs'
  intro A B xs hx
  -- a verb reading one operand runs from `E`, one reading two from `E×E`
  have hrow : ∃ C : Obj → Obj → Obj,
      rowGens.lookup r.sym = some (fun os _ => some ⟨C (os.getD 0 .long) (os.getD 1 .long), os.getD 1 .long,
        GenK.ofVals _ _ (fun v => Tab.floatOp r.sym v)⟩) ∧ rowArity r.sym = 0 := by
    repeat' rcases hs' with hs' | hs'
    all_goals first
      | exact ⟨fun E _ => E, by rw [hs']; rfl, by rw [hs']; rfl⟩
      | exact ⟨fun E _ => .prod E E, by rw [hs']; rfl, by rw [hs']; rfl⟩
  obtain ⟨C, hr, ht⟩ := hrow
  refine rowSound_onVals (s := r.sym) (C := C) (T := fun _ F => F)
    (g := fun v => Tab.floatOp r.sym v) (bare := floatOpB r.sym) rfl hr ht (rowOK_float hs)
    (fun h hv => Tab.floatOp_wf h hv) ?_ (fun I _ => growsFloat r.sym) (fun _ A B n X hn hX => typedFloat _ A B hn hX)
    (pushesFloat r.sym) ?_ xs hx
  · intro σ D A B xs
    rw [argB.eq_4]; delta rowB; simp [h]
  · intro I _ E F nv v U cs n fg rs kk out hU hcs hn hx hfo hkk
    exact floatOpB_builds hU hcs hn hx hfo hkk

/-! ## The order rows (`Tab.cmpOp`, `cmpOpB`) -/

private theorem growsWide {I} [FunsClosed I] (t : QAtomicType) (n a : Nat) : Grows I (wideB t n a) := by
  unfold wideB; gr

private theorem typedWide {m : Nat} (t : QAtomicType) {n a : Nat} (hn : m ≤ n) (ha : m ≤ a) :
    Typed m (fun r => m ≤ r) (wideB t n a) := by
  unfold wideB; split
  · exact Typed.pure ha
  · exact Typed.mapB hn ha ha

private theorem growsCmpOp (s : String) {I} [FunsClosed I] (A B : Obj) (n : Nat) (X : Cols) :
    Grows I (cmpOpB s A B n X) := by
  unfold cmpOpB
  split
  · split
    · refine (growsPairCols _ _).bind fun _ => ?_
      refine Grows.bind (by unfold ofExc; split <;> first | exact Grows.pure _ | exact Grows.throw _) fun _ => ?_
      exact (growsWide _ _ _).bind fun _ => (growsWide _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind
        fun _ => Grows.keepB _ _
    · exact Grows.throw _
  · exact Grows.throw _
  · exact Grows.throw _

private theorem typedOfExc {α : Type} {m : Nat} (e : Except String α) :
    Typed m (fun _ => True) (ofExc e) := by
  unfold ofExc; split
  · exact Typed.pure trivial
  · exact Typed.throw _

private theorem typedCmpOp {m : Nat} (s : String) (A B : Obj) {n : Nat} {X : Cols} (hn : m ≤ n)
    (hX : AllGe m (Cols.regs X)) : Typed m (fun _ => True) (cmpOpB s A B n X) := by
  have hR : AllGe m (TabB.regs ⟨n, X, X⟩) := fun a ha => by
    simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact hn
    · exact hX a ha
    · exact hX a ha
  unfold cmpOpB
  split
  · split
    · refine (typedPairCols s X hX).bind fun ⟨a, c⟩ ⟨ha, hc⟩ => (typedOfExc _).bind fun _ _ => ?_
      exact (typedWide _ hn ha).bind fun _ hx => (typedWide _ hn hc).bind fun _ hy =>
        (Typed.mapB hn hx hy).bind fun _ hf => (Typed.keepB hR hf).mono fun _ _ => trivial
    · exact Typed.throw _
  · exact Typed.throw _
  · exact Typed.throw _

private theorem pushesCmpOp (s : String) (A B : Obj) (n : Nat) (X : Cols) : Pushes 2 (cmpOpB s A B n X) := by
  have z := Nat.zero_le
  have hX : AllGe 0 (Cols.regs X) := fun _ _ => z _
  unfold cmpOpB
  split
  · split
    · refine Pushes.typedBind (typedPairCols s X hX) fun ⟨a, c⟩ => Pushes.typedBind (typedOfExc _) fun _ => ?_
      refine Pushes.typedBind (typedWide _ (z _) (z _)) fun _ =>
        Pushes.typedBind (typedWide _ (z _) (z _)) fun _ => ?_
      exact Pushes.bind (k := 2) (l := 0) (Pushes.mapB _ _ _ _ _ _ _ _) fun _ =>
        Pushes.typed ((Typed.keepB (fun _ _ => z _) (z _)).mono (Q' := fun _ => True) fun _ _ => trivial)
    · exact Pushes.throw _
  · exact Pushes.throw _
  · exact Pushes.throw _

theorem rowSound_cmpOp {r : Prim} {es : List Lean.Expr} (h : kernRows.lookup r.sym = some (``Tab.cmpOp, es)) :
    RowSound r := by
  have hm := kernRows_mem h
  simp [kernRows, List.mem_map, List.mem_append] at hm
  have hs : r.sym ∈ cmpOps.map (·.1) := by grind
  have hs' := hs
  simp [cmpOps] at hs'
  intro A B xs hx
  refine rowSound_onVals (s := r.sym) (C := fun E _ => .prod E E) (T := fun E _ => .prod E E)
    (g := fun v => Tab.cmpOp r.sym v) (bare := cmpOpB r.sym) rfl ?_ ?_ (rowOK_cmp hs)
    (fun h hv => Tab.cmpOp_wf h hv) ?_ (fun I _ => growsCmpOp r.sym) (fun _ A B n X hn hX => typedCmpOp _ A B hn hX)
    (pushesCmpOp r.sym) ?_ xs hx
  · repeat' rcases hs' with hs' | hs'
    all_goals rw [hs']; rfl
  · repeat' rcases hs' with hs' | hs'
    all_goals rw [hs']; rfl
  · intro σ D A B xs
    rw [argB.eq_4]; delta rowB; simp [h, beq_iff_eq]
  · intro I _ E F nv v U cs n fg rs kk out hU hcs hn hx hfo hkk
    exact cmpOpB_builds hU hcs hn hx hfo hkk

end Rel.Lang.Plan
