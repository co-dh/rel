module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

def PureRun {α : Type} (Q : α → Prop) (b : Bld α) : Prop :=
  ∀ is n fs gs pre, ∃ x is' n', b.run (is, n, fs, gs, pre) = .ok (x, is', n', fs, gs, pre) ∧ Q x

def failAtElse (n flag : Nat) (msg : String) (ws : List Nat) : Bld (Array Nat) := do
  let z ← wordsB n 0
  let P ← nth (← scanB .add .i64 n (some z) [z, flag]) 0 "kscan"
  let first ← mapB .and n flag (← mapB .eq n P (← wordsB n 1))
  let xs ← ws.mapM fun w => do
    let fold ← nth (← scanB .add .i64 n (some z) [z, ← mapB .mul n w first]) 1 "kscan"
    projB fold 1 0 .u64
  discard <| emit (.fail msg xs.toArray) 0
  pure #[]

-- Upstream dependency from piece 02b-failAtElse-grows
private theorem Grows.failAtElse {I : Array Fun × Array Fun → Prop} [FunsClosed I] (n flag : Nat) (msg : String) (ws : List Nat) :
    Grows I (failAtElse n flag msg ws) := by
  unfold Rel.Lang.Plan.failAtElse
  simp only [discard, Functor.discard]
  refine Grows.bind (Grows.wordsB n 0) fun z =>
    Grows.bind (Grows.scanB .add .i64 n (some z) [z, flag]) fun scan =>
      Grows.bind (Grows.nth scan 0 "kscan") fun P =>
        Grows.bind (Grows.wordsB n 1) fun w1 =>
          Grows.bind (Grows.mapB .eq n P w1 .i64 .i64 [] []) fun eqVal =>
            Grows.bind (Grows.mapB .and n flag eqVal .i64 .i64 [] []) fun first =>
              Grows.bind (Grows.mapM (fun w =>
                Grows.bind (Grows.mapB .mul n w first .i64 .i64 [] []) fun mulVal =>
                  Grows.bind (Grows.scanB .add .i64 n (some z) [z, mulVal]) fun scan2 =>
                    Grows.bind (Grows.nth scan2 1 "kscan") fun fold =>
                      Grows.projB fold 1 0 .u64) ws) fun xs =>
                Grows.bind (Grows.bind (Grows.emit rfl 0) fun _ => Grows.pure PUnit.unit) fun _ => Grows.pure _

private theorem pure_pure {α : Type} (a : α) (Q : α → Prop) (h : Q a) : PureRun Q (pure a) := by
  intro is n fs gs pre
  refine ⟨a, is, n, StateT.run_pure a (is, n, fs, gs, pre), h⟩

private theorem bind_run {α β : Type} (Qb : α → Prop) (Q : β → Prop) (b : Bld α) (f : α → Bld β)
    (hb : PureRun Qb b) (hf : ∀ x, Qb x → PureRun Q (f x)) :
    PureRun Q (b >>= f) := by
  intro is n fs gs pre
  obtain ⟨x, is1, n1, hb2, hx⟩ := hb is n fs gs pre
  obtain ⟨y, is2, n2, hf2, hy⟩ := hf x hx is1 n1 fs gs pre
  refine ⟨y, is2, n2, ?_, hy⟩
  rw [StateT.run_bind, hb2]
  show Except.ok (x, (is1, n1, fs, gs, pre)) >>= (fun p => StateT.run (f p.fst) p.snd) =
      Except.ok (y, (is2, n2, fs, gs, pre))
  simp [ok_bind, hf2]

private theorem emit_size (i : Instr) (nres : Nat) :
    PureRun (fun r => r.size = nres) (emit i nres) := by
  intro is n fs gs pre
  refine ⟨(List.range' n nres).toArray, is.push i, n + nres, ?_, ?_⟩
  · exact emit_ok i nres is n fs gs pre
  · simp

private theorem emit1_true (i : Instr) : PureRun (fun _ => True) (emit1 i) := by
  intro is n fs gs pre
  refine ⟨n, is.push i, n + 1, ?_, trivial⟩
  rw [emit1, StateT.run_modifyGet]
  rfl

private theorem call1_true (k : Kernel) (args : Array Nat) (h : k.res.size = 1) :
    PureRun (fun _ => True) (call1 k args) := by
  intro is n fs gs pre
  refine ⟨n, is.push (.call k.sym args), n + 1, ?_, trivial⟩
  rw [call1]
  simp [h]
  rw [emit1, StateT.run_modifyGet]
  rfl

private theorem get?_inRange {α : Type} (a : Array α) (i : Nat) (h : i < a.size) : a[i]? = some a[i] := by
  simp [h]

private theorem nth_true (rs : Array Nat) (i : Nat) (who : String) (h : rs[i]? = some r) :
    PureRun (fun _ => True) (nth rs i who) := by
  intro is n fs gs pre
  refine ⟨r, is, n, ?_, trivial⟩
  rw [nth, h]
  simp [StateT.run_pure]
  rfl

private theorem ctorB_true (tag : Nat) (objs scal : Array Nat) : PureRun (fun _ => True) (ctorB tag objs scal) := by
  intro is n fs gs pre
  refine ⟨n, is.push (.ctor tag objs scal), n + 1, ?_, trivial⟩
  rw [ctorB, emit1, StateT.run_modifyGet]
  rfl

private theorem projB_true (x tag i : Nat) (t : Ty) : PureRun (fun _ => True) (projB x tag i t) := by
  intro is n fs gs pre
  refine ⟨n, is.push (.proj x tag i t), n + 1, ?_, trivial⟩
  rw [projB, emit1, StateT.run_modifyGet]
  rfl

private theorem constB_true (n fill : Nat) : PureRun (fun _ => True) (constB n fill) := by
  have hsc : (kernel% kscatter).res.size = 1 := by decide
  let rest := fun e => (lit (Reg.put Kernel.Op.last)) >>= fun a =>
      (lit (.size 0)) >>= fun b => call1 (kernel% kscatter) #[a, b, e, e, n, fill]
  exact bind_run (fun _ => True) (fun _ => True) (lit (Reg.put (wordsFoR #[]))) rest
    (emit1_true (.lit (Reg.put (wordsFoR #[])))) (fun e _ =>
      let rest2 := fun a => (lit (.size 0)) >>= fun b => call1 (kernel% kscatter) #[a, b, e, e, n, fill]
      bind_run (fun _ => True) (fun _ => True) (lit (Reg.put Kernel.Op.last)) rest2
        (emit1_true (.lit (Reg.put Kernel.Op.last))) (fun a _ =>
          bind_run (fun _ => True) (fun _ => True) (lit (.size 0))
            (fun b => call1 (kernel% kscatter) #[a, b, e, e, n, fill])
            (emit1_true (.lit (.size 0))) (fun b _ => call1_true (kernel% kscatter) #[a, b, e, e, n, fill] hsc)))

private theorem wordsB_true (n : Nat) (w : UInt64) : PureRun (fun _ => True) (wordsB n w) := by
  exact bind_run (fun _ => True) (fun _ => True) (lit (.u64 w)) (fun w' => constB n w')
    (emit1_true (.lit (.u64 w))) (fun w' _ => constB_true n w')

private theorem foldlM_append_one {α β : Type} (g : β → α → Bld β) (init : β) (xs : List α) (a : α) :
    List.foldlM g init (xs ++ [a]) = (List.foldlM g init xs) >>= (fun r => g r a) := by
  induction xs with
  | nil => simp [List.foldlM]
  | cons b l ih =>
    simp [List.foldlM]

private theorem foldrM_cons {α β : Type} (f : α → β → Bld β) (init : β) (a : α) (l : List α) :
    List.foldrM f init (a :: l) = (List.foldrM f init l) >>= (fun r => f a r) := by
  simp only [List.foldrM]
  rw [List.reverse_cons]
  rw [foldlM_append_one]

private theorem foldrM_true {α β : Type} (f : α → β → Bld β) (h : ∀ x l, PureRun (fun _ => True) (f x l))
    (init : β) (l : List α) : PureRun (fun _ => True) (List.foldrM f init l) := by
  induction l with
  | nil =>
    intro is n fs gs pre
    refine ⟨init, is, n, ?_, trivial⟩
    · simp only [List.foldrM]
      rfl
  | cons a l ih =>
    have hred := foldrM_cons f init a l
    rw [hred]
    exact bind_run (fun _ => True) (fun _ => True) (List.foldrM f init l) (fun r => f a r)
      ih (fun r _ => h a r)

private theorem listB_true (rs : List Nat) : PureRun (fun _ => True) (listB rs) := by
  exact bind_run (fun _ => True) (fun _ => True) (ctorB 0 #[] #[])
    (fun init => List.foldrM (fun x l => ctorB 1 #[x, l] #[]) init rs)
    (ctorB_true 0 #[] #[])
    (fun init _ => foldrM_true (fun x l => ctorB 1 #[x, l] #[]) (fun x l => ctorB_true 1 #[x, l] #[]) init rs)

private theorem callK_size (k : Kernel) (args : Array Nat) :
    PureRun (fun r => r.size = k.res.size) (callK k args) := by
  exact emit_size (.call k.sym args) k.res.size

private theorem mapM_true {α β : Type} (f : α → Bld β) (hf : ∀ x, PureRun (fun _ => True) (f x))
    (l : List α) : PureRun (fun _ => True) (l.mapM f) := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact pure_pure ([] : List β) (fun _ => True) trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    apply bind_run (b := f a) (f := fun x => l.mapM f >>= fun xs => pure (x :: xs)) (hb := hf a)
    intro x _
    apply bind_run (b := l.mapM f) (f := fun xs => pure (x :: xs)) (hb := ih)
    intro xs _
    exact pure_pure (x :: xs) (fun _ => True) trivial

-- Upstream dependency from piece 02a-failAtElse-runs
private theorem failAtElse_pureRun (n flag : Nat) (msg : String) (ws : List Nat) :
    PureRun (fun r => r.size = 0) (failAtElse n flag msg ws) := by
  have srcB_true (n x : Nat) : PureRun (fun _ => True) (srcB n x) := by
    unfold srcB
    exact ctorB_true 0 #[n, x] #[]
  have scanB_size (op : Kernel.Op) (t : QAtomicType) (n : Nat) (seg : Option Nat) (es : List Nat) :
      PureRun (fun r => r.size = 2) (scanB op t n seg es) := by
    cases seg with
    | none =>
      unfold scanB
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (ctorB 0 #[] #[]) _
        (ctorB_true 0 #[] #[]) fun g _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (Reg.put op)) _
        (emit1_true (.lit (Reg.put op))) fun l1 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (.bit false)) _
        (emit1_true (.lit (.bit false))) fun l2 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (Reg.put t)) _
        (emit1_true (.lit (Reg.put t))) fun l3 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (Reg.put t)) _
        (emit1_true (.lit (Reg.put t))) fun l4 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (es.mapM (srcB n)) _
        (mapM_true (srcB n) (fun x => srcB_true n x) es) fun m _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (listB m) _
        (listB_true m) fun l5 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (listB []) _
        (listB_true []) fun l6 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (listB []) _
        (listB_true []) fun l7 _ => ?_
      exact callK_size (kernel% kscan) #[l1, l2, l3, l4, n, g, l5, l6, l7]
    | some s =>
      unfold scanB
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (ctorB 1 #[s] #[]) _
        (ctorB_true 1 #[s] #[]) fun g _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (Reg.put op)) _
        (emit1_true (.lit (Reg.put op))) fun l1 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (.bit false)) _
        (emit1_true (.lit (.bit false))) fun l2 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (Reg.put t)) _
        (emit1_true (.lit (Reg.put t))) fun l3 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (lit (Reg.put t)) _
        (emit1_true (.lit (Reg.put t))) fun l4 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (es.mapM (srcB n)) _
        (mapM_true (srcB n) (fun x => srcB_true n x) es) fun m _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (listB m) _
        (listB_true m) fun l5 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (listB []) _
        (listB_true []) fun l6 _ => ?_
      refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 2) (listB []) _
        (listB_true []) fun l7 _ => ?_
      exact callK_size (kernel% kscan) #[l1, l2, l3, l4, n, g, l5, l6, l7]
  have mapB_true (op : Kernel.Op) (n a b : Nat) (t s : QAtomicType)
      (pre post : List (Kernel.Op × UInt64)) : PureRun (fun x => True) (mapB op n a b t s pre post) := by
    unfold mapB
    refine bind_run (fun _ => True) (fun _ => True) (emit1 (.lit (Reg.put op))) _
      (emit1_true (.lit (Reg.put op))) fun l1 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (emit1 (.lit (.bit false))) _
      (emit1_true (.lit (.bit false))) fun l2 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (emit1 (.lit (Reg.put s))) _
      (emit1_true (.lit (Reg.put s))) fun l3 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (emit1 (.lit (Reg.put t))) _
      (emit1_true (.lit (Reg.put t))) fun l4 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (ctorB 0 #[] #[]) _
      (ctorB_true 0 #[] #[]) fun l5 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (srcB n a) _
      (srcB_true n a) fun l7 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (srcB n b) _
      (srcB_true n b) fun l8 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (listB [l7, l8]) _
      (listB_true [l7, l8]) fun l6 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (emit1 (.lit (Reg.put pre))) _
      (emit1_true (.lit (Reg.put pre))) fun l9 _ => ?_
    refine bind_run (fun _ => True) (fun _ => True) (emit1 (.lit (Reg.put post))) _
      (emit1_true (.lit (Reg.put post))) fun l10 _ => ?_
    refine bind_run (fun r : Array Nat => r.size = 2) (fun _ => True)
      (callK (kernel% kscan) #[l1, l2, l3, l4, n, l5, l6, l9, l10]) _
      (callK_size (kernel% kscan) #[l1, l2, l3, l4, n, l5, l6, l9, l10])
      fun r hsize => nth_true r 0 "kscan" (get?_inRange r 0 (by rw [hsize]; decide))
  -- per-word helper
  let word (z first w : Nat) : Bld Nat := do
    let fold ← nth (← scanB .add .i64 n (some z) [z, ← mapB .mul n w first]) 1 "kscan"
    projB fold 1 0 .u64
  have word_true (z first w : Nat) : PureRun (fun _ => True) (word z first w) := by
    refine bind_run (fun _ => True) (fun _ => True) (mapB .mul n w first .i64 .i64 [] []) _
      (mapB_true .mul n w first .i64 .i64 [] []) fun mulres _ => ?_
    refine bind_run (fun r : Array Nat => r.size = 2) (fun _ => True) (scanB .add .i64 n (some z) [z, mulres]) _
      (scanB_size .add .i64 n (some z) [z, mulres]) fun rs hsize => ?_
    refine bind_run (fun _ => True) (fun _ => True) (nth rs 1 "kscan") _
      (nth_true rs 1 "kscan" (get?_inRange rs 1 (by rw [hsize]; decide))) fun fold _ => ?_
    exact projB_true fold 1 0 .u64
  unfold failAtElse
  refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 0) (wordsB n 0) _
    (wordsB_true n 0) fun z _ => ?_
  refine bind_run (fun r : Array Nat => r.size = 2) (fun r : Array Nat => r.size = 0) (scanB .add .i64 n (some z) [z, flag]) _
    (scanB_size .add .i64 n (some z) [z, flag]) fun rs hsize => ?_
  refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 0) (nth rs 0 "kscan") _
    (nth_true rs 0 "kscan" (get?_inRange rs 0 (by rw [hsize]; decide))) fun P _ => ?_
  refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 0) (wordsB n 1) _
    (wordsB_true n 1) fun w1 _ => ?_
  refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 0) (mapB .eq n P w1) _
    (mapB_true .eq n P w1 .i64 .i64 [] []) fun eqres _ => ?_
  refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 0) (mapB .and n flag eqres) _
    (mapB_true .and n flag eqres .i64 .i64 [] []) fun first _ => ?_
  refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 0) (ws.mapM (fun w => word z first w)) _
    (mapM_true (fun w => word z first w) (fun w => word_true z first w) ws) fun xs _ => ?_
  refine bind_run (fun _ => True) (fun r : Array Nat => r.size = 0) (discard (emit (.fail msg xs.toArray) 0)) _
    ?hbdisc (fun _ _ => pure_pure (#[] : Array Nat) (fun r : Array Nat => r.size = 0) (by decide))
  · rw [discard_eq]
    refine bind_run (fun r : Array Nat => r.size = 0) (fun _ => True) (emit (.fail msg xs.toArray) 0) _
      (emit_size (.fail msg xs.toArray) 0) fun _ _ => pure_pure () (fun _ => True) trivial

-- Upstream dependency from piece 02a-failAtElse-runs
private theorem Runs.failAtElse {I : Array Fun × Array Fun → Prop} [FunsClosed I] (n flag : Nat) (msg : String) (ws : List Nat) :
    Runs I (fun r => r.size = 0) (failAtElse n flag msg ws) := by
  intro s
  obtain ⟨x, is', n', hrun, hx⟩ :=
    failAtElse_pureRun n flag msg ws s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  refine ⟨x, (is', n', s.2.2.1, s.2.2.2.1, s.2.2.2.2), hrun, ?_, ?_, hx⟩
  · exact GExt.refl (s.2.2.1, s.2.2.2.1)
  · rfl

/-- **`failAtB` builds when no row is flagged** (`whereCol nv fc = .ok (0, sel)`): `whereB` returns `0`,
    `USize.decEq 0 0` takes the `pure #[]` branch of `ite`, and the `else` block (`ws.mapM ...`, `emit .fail`)
    runs cleanly without executing (`Runs` + `Builds.ite_true`). -/
theorem failAtB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n flag : Nat} {msg : String}
    {ws : List Nat} {nv : USize} {fc sel : Enc} {kk : Unit → Bld (Array Nat)} {out : Array Val}
    (hn : rs[n]? = some (.size nv)) (hf : rs[flag]? = some (Reg.put fc))
    (hwh : whereCol nv fc = .ok (0, sel)) (hW : WhereAgree nv 0 fc sel)
    (hkk : ∀ R, Extends rs R → ∃ fg', Builds abiOf I fg fg' (kk ()) R out) :
    ∃ fg', Builds abiOf I fg fg' (failAtB n flag msg ws >>= kk) rs out := by
  obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f1, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
    hrt⟩ := hW
  unfold failAtB
  simp only [bind_assoc, discard, Functor.discard]
  refine Builds.bind2F (Free.whereB _ _) (whereB_builds hn (by simp [hf, enc_get_put]) hz2 hp2 hf2 hK2 hix2 hs2
    hzr hone2 hcut hg2 hrt) fun r _ R1 hr1 _ hE1 => ?_
  refine Builds.litF (v := .size 0) fun c0 R2 hc0 hE2 => ?_
  refine decEq_buildsE (hE2 hr1) hc0 fun eq R3 heq hE3 => ?_
  change ∃ fg', Builds abiOf I fg fg'
    (Functor.mapConst PUnit.unit (Plan.ite eq (Pure.pure #[]) (failAtElse n flag msg ws)) >>= kk) R3 out
  have hmap : Functor.mapConst PUnit.unit (Plan.ite eq (Pure.pure #[]) (failAtElse n flag msg ws)) >>= kk =
      (Plan.ite eq (Pure.pure #[]) (failAtElse n flag msg ws)) >>= fun _ => kk () := by
    rw [show Functor.mapConst PUnit.unit (Plan.ite eq (Pure.pure #[]) (failAtElse n flag msg ws)) =
          (Plan.ite eq (Pure.pure #[]) (failAtElse n flag msg ws)) >>= fun _ => pure () from rfl, bind_assoc]
    congr 1
  rw [hmap]
  obtain ⟨re, je, n', he, hs⟩ :=
    failAtElse_pureRun n flag msg ws #[] R3.size fg.1 fg.2 (fun _ => pure none)
  have ht : Builds abiOf I fg fg (Pure.pure #[]) R3 #[] := Builds.pure fun _ => by simp <;> rfl
  refine Builds.bindF (Free.ite _ _ _)
    (Builds.ite_true (by simpa using heq) ht he hs.symm ⟨⟨#[], by simp⟩, GExt.refl _⟩)
    fun _ _ _ => ?_
  exact hkk _ (fun h => get_app (hE3 (hE2 (hE1 h))))

end Rel.Lang.Plan
