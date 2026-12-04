module

public import Rel.Lang.PlanSound
public import Rel.Lang.RowB.CellsMapBody
public import Rel.Lang.PreludeRows

@[expose] public section

/-! # Q5.1: `rowB`'s fused arms (`RowSound`)

Per arm: the dispatch (`rowB` at the exact `kernRows.lookup` form), its node's `Grows`/`Typed`, then `rowSound_<op>`. -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-! ## `asc` (`Tab.asc`, `ascB`) -/

/-- `rowB` at a row `kernRows` sends to `Tab.asc`, at an `i64` source and one relation: `ascB` of its closed table. -/
theorem rowB_asc {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.asc, l)) (B : Obj)
    (D : Dom) (x : Dom → Bld TabB) : rowB r .long B D [x] = (x {} >>= ascB B) := by
  unfold rowB; simp only [hl]
  rw [if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.floatOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cast) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.ymd) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.arithOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.succOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.mixOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.atRow) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cmpOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``GenK.cmpRel) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.map) = true by simp),
    if_pos (show ((``Tab.asc : Lean.Name) == ``Tab.asc) = true by simp)]

/-- … and anywhere else it throws. -/
theorem rowB_asc_throw {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.asc, l))
    {A B : Obj} (D : Dom) (xs : List (Dom → Bld TabB)) (h : ¬ (A = .long ∧ xs.length = 1)) (st) :
    ∃ e, (rowB r A B D xs).run st = .error e := by
  unfold rowB; simp only [hl]
  rw [if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.floatOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cast) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.ymd) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.arithOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.succOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.mixOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.atRow) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cmpOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``GenK.cmpRel) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.map) = true by simp),
    if_pos (show ((``Tab.asc : Lean.Name) == ``Tab.asc) = true by simp)]
  split
  · exact absurd ⟨rfl, rfl⟩ h
  · exact ⟨_, rfl⟩

theorem Grows.ascB (B : Obj) (P : TabB) : Grows I (Plan.ascB B P) := by
  unfold Plan.ascB; split
  · exact Grows.throw _
  · simp only [pure_bind]
    refine (Grows.wordsB _ _).bind fun _ => ?_
    refine (Grows.canonT _).bind fun _ => ?_
    exact Grows.posB.bind fun _ => Grows.pure _

/-- `ascB` on a table anywhere: `wordsB` and `posB` read only `P.n` and literals, `canonT` its table as parameters. -/
theorem Typed.ascBAny {m : Nat} (B : Obj) (P : TabB) : Typed m (fun _ => True) (Plan.ascB B P) := by
  unfold Plan.ascB; split
  · exact Typed.throw _
  · simp only [pure_bind]
    refine Typed.wordsB.bind fun _ _ => ?_
    refine (Typed.canonTAny _).bind fun _ _ => ?_
    exact Typed.posB.bind fun _ _ => Typed.pure trivial

/-- **The asc arm's node grows the state and is typed** where its relation's is. -/
theorem argB_asc_grows {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.asc, l))
    {A B : Obj} (xs : List Res) (hxs : ∀ x ∈ xs, NodeSound x.2.2) (Γ : Slots)
    (hs : ((Tm.prim r : Tm A B).args xs).SlotsOk Γ) (σ : Vars) (hg : VarsGrow Γ σ) :
    (∀ D, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧ ∀ m D, Typed m (fun _ => True) (argB σ D A B (.prim r) xs) := by
  by_cases h : A = .long ∧ xs.length = 1
  · obtain ⟨rfl, h1⟩ := h
    obtain ⟨⟨C, E, x⟩, rfl⟩ := List.length_eq_one_iff.1 h1
    have gx := (hxs _ (List.mem_singleton_self _)).1 Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ hg
    have e : ∀ D, argB σ D .long B (.prim r) [⟨C, E, x⟩] = (tabB σ {} x >>= ascB B) := fun D => by
      rw [argB.eq_4]; exact rowB_asc hl B D _
    refine ⟨fun D => ?_, fun m D => ?_⟩ <;> rw [e]
    · refine Grows.bind ?_ fun P => Grows.ascB B P
      rw [tabB]; exact Grows.funT fun _ => gx.1 {}
    · exact (Typed.tabB (gx.2 m {})).bind fun P _ => Typed.ascBAny B P
  · have e : ∀ D st, ∃ e, (argB σ D A B (.prim r) xs).run st = .error e := fun D st => by
      rw [argB.eq_4]; refine rowB_asc_throw hl D _ ?_ st
      intro h'; exact h ⟨h'.1, by simpa using h'.2⟩
    refine ⟨fun D s x s' hr => ?_, fun m D is n fs gs pre x s' _ hr => ?_⟩
    · obtain ⟨_, he⟩ := e D s; rw [he] at hr; cases hr
    · obtain ⟨_, he⟩ := e D _; rw [he] at hr; cases hr

/-- **`ascB`'s zero key is `Tab.asc`'s**: `colConst n 0` (`wordsB`'s `kscatter`) answers `Arr.zeros .i64 n`'s `Enc`, both
    `wordsFoR` of `n` zero words (`colMap_enc`; `raw_scatter` for the scatter). -/
theorem colConst_zeros {n : USize} {z : Arr .i64 n} (h : Arr.zeros .i64 n = .ok z) : colConst n 0 = .ok z.enc := by
  unfold Arr.zeros colArr at h
  split at h
  · rename_i o ho
    cases h
    obtain ⟨he, -, -, hs, hw⟩ := colMap_enc ho
    obtain ⟨_, _, hc⟩ := colConst_ok n 0
    obtain ⟨hfo, -⟩ := Verify.raw_scatter 0 .pos .pos n 0 _ rfl hc
    have h8 : USize.ofNat32 8 (by decide) = 8 := USize.toNat_inj.mp (by simp)
    have hz : Enc.raw .i64 n o = Array.replicate n.toNat 0 := Array.ext (by simp [hs]) fun i h1 _ => by
      obtain ⟨_, _, _, _, -, -, -, hc', hr⟩ := hw i (by simpa [hs] using h1)
      simp [chain, Op.eval] at hc'
      simp [Array.getElem?_eq_getElem h1] at hr
      simp [hr, ← hc']
    rw [hc, hfo, colConst_raw hc]
    change _ = Except.ok o
    rw [he, hz]
    simp [wordsFoR, h8]
  · cases h

/-! ## `map` (`Tab.map`, `cellsMapB`) -/

/-- `rowB` at a row `kernRows` sends to `Tab.map`, at array objects and one relation: `x` run on the elements in demand
    (`ran(∋)`), then `cellsMapB`. -/
theorem rowB_map {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.map, l)) (a b : Obj)
    (D : Dom) (x : Dom → Bld TabB) : rowB r (.arr a) (.arr b) D [x] = (known r.sym D.dom >>= fun p =>
      memB a p.1 p.2 >>= fun M => nubB M.n M.val >>= fun k => x { dom := some k } >>= cellsMapB a b p.1 p.2) := by
  unfold rowB; simp only [hl]
  rw [if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.floatOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.cast) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.ymd) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.arithOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.succOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.mixOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.atRow) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.cmpOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``GenK.cmpRel) = true by simp),
    if_pos (show ((``Tab.map : Lean.Name) == ``Tab.map) = true by simp)]

/-- … and anywhere else it throws. -/
theorem rowB_map_throw {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.map, l))
    {A B : Obj} (D : Dom) (xs : List (Dom → Bld TabB)) (h : ¬ ∃ a b, A = .arr a ∧ B = .arr b ∧ xs.length = 1) (st) :
    ∃ e, (rowB r A B D xs).run st = .error e := by
  unfold rowB; simp only [hl]
  rw [if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.floatOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.cast) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.ymd) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.arithOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.succOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.mixOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.atRow) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``Tab.cmpOp) = true by simp),
    if_neg (show ¬ ((``Tab.map : Lean.Name) == ``GenK.cmpRel) = true by simp),
    if_pos (show ((``Tab.map : Lean.Name) == ``Tab.map) = true by simp)]
  split
  · exact absurd ⟨_, _, rfl, rfl, rfl⟩ h
  · exact ⟨_, rfl⟩

theorem Grows.cellsMapB (A B : Obj) (n : Nat) (X : Cols) (R : TabB) : Grows I (Plan.cellsMapB A B n X R) := by
  unfold Plan.cellsMapB
  refine Grows.funV fun n X Ts => ?_
  rcases Ts with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> dsimp only <;> first | exact Grows.throw _ | exact Grows.cellsMapBody (I := I) A B n X v

/-- `cellsMapBody` pushes its `posB` and its `decEq`: never spliced. -/
theorem Pushes.cellsMapBody (A B : Obj) (n : Nat) (X : Cols) (R : TabB) :
    Pushes 2 (Plan.cellsMapBody A B n X R) := by
  unfold Plan.cellsMapBody
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol (m := 0) "F" X fun a _ => z a)) fun r => ?_
  obtain ⟨mm, lo, hi, f⟩ := r
  dsimp only
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.cellsBoundB (lv := 0) (z _) (z _))) fun _ => ?_
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.mapB (m := 0) (z _) (z _) (z _))) fun w => ?_
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.expandB (m := 0) (z _) (z _))) fun r => ?_
  obtain ⟨T, G, u⟩ := r
  dsimp only
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.gatherB (m := 0))) fun _ => ?_
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.mapB (m := 0) (z _) (z _) (z _))) fun ix => ?_
  refine Pushes.bind (k := 0) (l := 2)
    (Pushes.typed (Typed.gatherCols (m := 0) (ix := ix) (z _) mm f (z _) fun a _ => z a)) fun v => ?_
  refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun p => ?_
  refine Pushes.bind (k := 0) (l := 1) (Pushes.typed
    (Typed.compBAny (m := 0) _ _)) fun C => ?_
  refine Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _) fun c => Pushes.typed (Q := fun _ => True) ?_
  refine (Typed.andB (m := 0) (z _) ((Typed.nubBAny (m := 0) _ _).bind fun k _ => Typed.call1 fun _ _ => z _)).bind
    fun fn _ => ?_
  refine (Typed.repath (m := 0) B ".e" _ (fun a _ => z a)).bind fun _ _ => ?_
  refine (Typed.iteT (z _) ?_ ((Typed.coreflBAny _ _).bind fun _ _ => Typed.mapFoldBAny A B _ _)).mono fun _ _ => trivial
  refine (Typed.prefixB (lv := 0) (z _) (z _)).bind fun pl _ => ?_
  refine (Typed.cellsLayB (m := 0) (z _) (z _) (z _)).bind fun ⟨_, _⟩ _ => ?_
  exact (Typed.repath (m := 0) B ".e" _ (fun a _ => z a)).bind fun _ _ => Typed.canonTAny _

/-- `cellsMapB` at any argument registers: its body runs on fresh parameters. -/
theorem Typed.cellsMapBAny {m : Nat} (A B : Obj) (n : Nat) (X : Cols) (R : TabB) :
    Typed m (fun _ => True) (Plan.cellsMapB A B n X R) := by
  unfold Plan.cellsMapB Plan.funV
  refine (Typed.funTNS (fun Us hU => ?_) fun Us n' fg U s' h => ?_).mono fun _ _ => trivial
  · rcases Us with _ | ⟨T, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> dsimp only <;> try exact Typed.throw _
    refine (Typed.cellsMapBody A B (hU _ (by simp [TabB.regs])) (fun a ha => hU a (by simp [TabB.regs, Cols.regs_append, ha]))
      fun a ha => hU a ?_).mono fun _ _ => trivial
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact .inr ha
  · rcases Us with _ | ⟨T, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h <;> try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (Pushes.cellsMapBody A B T.n T.key v) h

/-- **The map arm's node grows the state and is typed** where its relation's is. -/
theorem argB_map_grows {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.map, l))
    {A B : Obj} (xs : List Res) (hxs : ∀ x ∈ xs, NodeSound x.2.2) (Γ : Slots)
    (hs : ((Tm.prim r : Tm A B).args xs).SlotsOk Γ) (σ : Vars) (hg : VarsGrow Γ σ) :
    (∀ D, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧ ∀ m D, Typed m (fun _ => True) (argB σ D A B (.prim r) xs) := by
  by_cases h : ∃ a b, A = .arr a ∧ B = .arr b ∧ xs.length = 1
  · obtain ⟨a, b, rfl, rfl, h1⟩ := h
    obtain ⟨⟨C, E, x⟩, rfl⟩ := List.length_eq_one_iff.1 h1
    have gx := (hxs _ (List.mem_singleton_self _)).1 Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ hg
    have e : ∀ D, argB σ D (.arr a) (.arr b) (.prim r) [⟨C, E, x⟩] = (known r.sym D.dom >>= fun p =>
        memB a p.1 p.2 >>= fun M => nubB M.n M.val >>= fun k =>
          tabB σ { dom := some k } x >>= cellsMapB a b p.1 p.2) := fun D => by
      rw [argB.eq_4]; exact rowB_map hl a b D _
    refine ⟨fun D => ?_, fun m D => ?_⟩ <;> rw [e]
    · refine Grows.bind (by cases D.dom <;> first | exact Grows.throw _ | exact Grows.pure _) fun p => ?_
      refine (Grows.memB _ _ _).bind fun M => (Grows.nubB _ _).bind fun k => ?_
      refine Grows.bind ?_ fun R => Grows.cellsMapB a b p.1 p.2 R
      rw [tabB]; exact Grows.funT fun _ => gx.1 _
    · refine Typed.bind (Q := fun _ => True)
        (by cases D.dom <;> first | exact Typed.throw _ | exact Typed.pure trivial) fun p _ => ?_
      refine (Typed.memBAny _ _ _).bind fun M _ => (Typed.nubBAny _ _).bind fun k _ => ?_
      exact (Typed.tabB (gx.2 _ _)).bind fun R _ => Typed.cellsMapBAny a b p.1 p.2 R
  · have e : ∀ D st, ∃ e, (argB σ D A B (.prim r) xs).run st = .error e := fun D st => by
      rw [argB.eq_4]; refine rowB_map_throw hl D _ ?_ st
      intro ⟨a, b, hA, hB, hn⟩; exact h ⟨a, b, hA, hB, by simpa using hn⟩
    refine ⟨fun D s x s' hr => ?_, fun m D is n fs gs pre x s' _ hr => ?_⟩
    · obtain ⟨_, he⟩ := e D s; rw [he] at hr; cases hr
    · obtain ⟨_, he⟩ := e D _; rw [he] at hr; cases hr

/-- **The map arm** (`F(R)`): `memB`'s elements, `nubB`'d into the operand's context, the operand's table, then
    `cellsMapB`, `tabCellsMap` (`tabCellsMap_holds`). Elsewhere than at one relation of the element objects the table
    claimed is an error, as the code's is. -/
theorem rowSound_map {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.map, l))
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : RowSound r := by
  intro A B xs hxs
  have gr := argB_map_grows (A := A) (B := B) hl xs hxs
  by_cases h : ∃ (a b : Obj) (x : Tm a b), A = .arr a ∧ B = .arr b ∧ xs = [⟨a, b, x⟩]
  case neg =>
    refine ⟨gr, fun _ _ _ => .error "F: not one relation on the elements", fun _ _ _ _ _ _ _ _ _ => ?_⟩
    intro K _ _ _ _ _ hU
    cases hU
  obtain ⟨a, b, x, rfl, rfl, rfl⟩ := h
  obtain ⟨Tx, bTx⟩ := (hxs _ (List.mem_singleton_self _)).2
  refine ⟨gr, fun dem θ K => match K.dom with
    | none => .error "L: domain unknown"
    | some ⟨_, X⟩ => do
      let k ← (← Tab.mem X).ran
      tabCellsMap (← Tx dem θ ⟨some ⟨k.n, k.key⟩, none, none⟩) X, ?_⟩
  intro Γ hs σ ω ρ θ R0 hg hσ K hok hA hB hK u hu
  have bx : BldSound Γ R0 (PlanOk σ ω · x) (fun D => tabB σ D x) (x.den ρ) (Tx σ.dem θ) :=
    bTx Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ ω ρ θ R0 hg hσ
  rw [planOk_args σ _ _ (List.cons_ne_nil _ _), List.map_cons, List.map_nil, SpineOk] at hok
  obtain ⟨hr, -, hx⟩ := hok
  have hrs : rowShapes r K.shape = [(true, false, false)] := by
    unfold rowShapes; rw [hl]; simp
  have hox : PlanOk σ ω (true, false, false) x := hx _ (List.mem_singleton_self _) _ (by rw [hrs]; simp)
  have hsym : r.sym = "L" := by
    have : (r.sym, (``Tab.map, l)) ∈ kernRows := by
      obtain ⟨pre, post, he, _⟩ := List.lookup_eq_some_iff.1 hl
      simp [he]
    simp [kernRows, List.mem_map, List.mem_append] at this
    grind
  have hrow : r = mapRow := by
    have e : prims.filter (fun p => p.sym == "L") = [mapRow] := rfl
    have : r ∈ prims.filter (fun p => p.sym == "L") := List.mem_filter.2 ⟨hr, by simp [hsym]⟩
    rw [e] at this
    exact List.mem_singleton.1 this
  rcases hd : K.dom with _ | ⟨n, X⟩
  · simp only [hd] at hu; cases hu
  simp only [hd] at hu
  have wX : Vals.WF X := by have := hK.1; rw [hd] at this; exact this
  obtain ⟨M, hM, hu⟩ := GenK.bind_ok hu
  obtain ⟨P, hP, hu⟩ := GenK.bind_ok hu
  obtain ⟨Rv, hRv, hmap⟩ := GenK.bind_ok hu
  have wM := Tab.mem_wf hM wX
  obtain ⟨d, hdn, rfl⟩ : ∃ d, Vals.nub M.val = .ok d ∧ P = ⟨d.1, d.2, d.2⟩ := by
    unfold Tab.ran at hP
    cases hn : Vals.nub M.val with
    | error e => rw [hn] at hP; cases hP
    | ok d => rw [hn] at hP; exact ⟨d, rfl, (Except.ok.inj hP).symm⟩
  have kP : (⟨some ⟨d.1, d.2⟩, none, none⟩ : Known a a).WF := ⟨(Tab.ran_wf hP wM).1, trivial, trivial⟩
  have hBb : ∃ c, ColsOf b c := ColsOf.arr_inv hB
  obtain ⟨wR, rR, bR⟩ := bx (K := ⟨some ⟨d.1, d.2⟩, none, none⟩) hox (ColsOf.arr_inv hA) hBb kP Rv hRv
  refine ⟨tabCellsMap_wf hmap wR wX, ?_, ?_⟩
  · intro xs ys hxx _ _
    have hi := (GenK.side_some hd xs).1 hxx
    have ha := (GenK.reps_iff _ _ _).1 rR Rv rfl
    have hPT : ∀ v ∈ xs, ∀ y, Rv.Holds v y ↔ x.den ρ v y := fun v hm y => by
      obtain ⟨j, hj, -⟩ := (Tab.ran_holds hP wM.2 v v).2 ⟨rfl, xs, (Tab.mem_holds hM wX xs v).2 ⟨hi, hm⟩⟩
      exact ha v y ((GenK.side_some rfl v).2 ⟨j, hj⟩) rfl trivial
    have e : (((Tm.prim r : Tm (.arr a) (.arr b)).args [⟨a, b, x⟩]).den ρ) = mapDen (x.den ρ) := by
      subst hrow
      refine Eq.trans ?_ (Prim.den_mapRow (x.den ρ))
      simp [Tm.args, Tm.den, Tm.argDen]
    rw [e]
    refine ((tabCellsMap_holds hmap wR wX xs ys).trans ?_).trans (mapDen_iff _ _ _).symm
    rw [and_iff_right hi]
    exact and_congr_right fun _ => forall_congr' fun s => forall_congr' fun hs => forall_congr' fun hs' =>
      hPT _ (List.getElem_mem hs) _
  intro D rs fg kk out hR0 hD hfo hI hkk
  have hside := hD.1
  rw [hd] at hside
  rcases hDd : D.dom with _ | ⟨i, cs⟩
  · rw [hDd] at hside; exact False.elim hside
  rw [hDd] at hside
  obtain ⟨hn, hcs, hread⟩ := hside
  have eb : argB σ D (.arr a) (.arr b) (.prim r) [⟨a, b, x⟩] = (known r.sym D.dom >>= fun p =>
      memB a p.1 p.2 >>= fun M => nubB M.n M.val >>= fun k =>
        tabB σ { dom := some k } x >>= cellsMapB a b p.1 p.2) := by
    rw [argB.eq_4]; exact rowB_map hl a b D _
  show ∃ fg', Builds abiOf _ fg fg' (argB σ D _ _ (.prim r) [⟨a, b, x⟩] >>= kk) rs out
  rw [eb, hDd]
  simp only [known, pure_bind, bind_assoc]
  refine memB_builds h63 hM hcs hn hread wX (fun P _ => CanPre.total P) hfo
    fun fg1 U ys1 he1 hE1 ho1 c1 c2 hU => ?_
  have e1 : U.regs = U.n :: (Cols.regs U.key ++ Cols.regs U.val) := by simp [TabB.regs, Cols.regs_append]
  rw [e1] at hU
  obtain ⟨hn1, hkv⟩ := mapM_get_cons hU
  obtain ⟨-, hv1⟩ := mapM_split (ColsOf.regs_length c1 M.key) hkv
  obtain ⟨z, hz, hzs⟩ := zMax_ok M.n
  refine nubB_builds a h63 c2 hv1 hn1 hdn hz
    (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) ho1
    fun fg2 k cs' ys2 he2 hE2 ho2 hsh hr2 => ?_
  obtain ⟨a1, a2⟩ := mapM_get_cons hr2
  have hI2 : Slots.Ok Γ fg2 := hE2.2.2 (hE1.2.2 hI)
  refine bR (D := { dom := some (k, cs') }) (rs := rs ++ ys1 ++ ys2) (fun h => get_app (get_app (hR0 h)))
    ⟨⟨a1, ColsOf.shape a c2 hsh, a2⟩, trivial, trivial⟩ ho2 hI2 fun fg3 W ys3 he3 hE3 ho3 w1 w2 hW => ?_
  have up : ∀ {j : Nat} {v : Val}, rs[j]? = some v → (rs ++ ys1 ++ ys2 ++ ys3)[j]? = some v :=
    fun h => get_app (get_app (get_app h))
  refine cellsMapB_builds hc h63 hmap wR wX hcs w1 w2 hBb (up hn) (mapM_extends up hread) hW ho3 (hE3.2.2 hI2)
    fun fg4 V ys4 he4 hE4 ho4 v1 v2 hV => ?_
  have ea : rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 = rs ++ (ys1 ++ ys2 ++ ys3 ++ ys4) := by simp [Array.append_assoc]
  obtain ⟨e1', he1⟩ := he1
  obtain ⟨e2', he2⟩ := he2
  obtain ⟨e3', he3⟩ := he3
  obtain ⟨e4', he4⟩ := he4
  rw [ea]
  exact hkk fg4 V _ ⟨e1' ++ e2' ++ e3' ++ e4', by rw [he4, he3, he2, he1]; simp [Array.append_assoc]⟩
    (((hE1.trans hE2).trans hE3).trans hE4) ho4 v1 v2 (ea ▸ hV)

end Rel.Lang.Plan
