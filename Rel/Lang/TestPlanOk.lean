import Rel.Lang.PlanSoundTop
import Rel.Lang.RowB.MapFoldB
import Rel.Lang.RowB.CellsMapBody

/-! `PlanOk` is satisfiable on every `Tm` constructor and every row of `prims`: a premise no plan satisfies makes the
    soundness theorem vacuous there. The check at the end reads both lists from the environment. -/

open Rel Rel.Lang Rel.Lang.Plan

namespace Rel.Lang.TestPlanOk

/-- Some context accepts `t`. -/
def Sat {A B : Obj} (t : Tm A B) : Prop := ∃ σ ω s, PlanOk σ ω s t

/-- One variable, bound off demand and accepted everywhere: the leaf of every instance below. -/
abbrev σ0 : Vars := [(0, false, fun A B _ => zeroB A B)]
abbrev ω0 : Uses := fun _ _ _ _ => True

theorem var0 (A B : Obj) (s : Plan.Shape) : PlanOk σ0 ω0 s (.var 0 : Tm A B) := by
  rw [PlanOk]; simp [ω0, List.lookup]

/-! ### The rows -/

/-- The variables of an object a row signature can unify (`OExp.unify`); `none` on any other form. -/
def flat : OExp → Option (List String)
  | .var _ n => some [n]
  | .prod a b | .sum a b => do pure ((← flat a) ++ (← flat b)).eraseDups
  | .list a | .set a | .nonEmpty a => flat a
  | _ => none

-- `OExp.vars` is well-founded, so the kernel cannot run it; `flat` is its structural reading
theorem flat_vars : (o : OExp) → ∀ l, flat o = some l → o.vars = l
  | .var .., l, h => by simp only [flat, Option.some.injEq] at h; simp [OExp.vars, h]
  | .prod a b, l, h | .sum a b, l, h => by
    cases ha : flat a <;> cases hb : flat b <;> simp [flat, ha, hb] at h
    simp [OExp.vars, flat_vars a _ ha, flat_vars b _ hb, h]
  | .list a, l, h | .set a, l, h | .nonEmpty a, l, h => by
    simp only [flat] at h; simp [OExp.vars, flat_vars a l h]
  | .name .., _, h | .each .., _, h | .app .., _, h | .fix .., _, h => by simp [flat] at h

def sides (r : Prim) : List OExp := (r.sig.1.flatMap fun ((x, y), _) => [x, y]) ++ [r.sig.2.1, r.sig.2.2]

def rowVars (r : Prim) : List String :=
  ((r.sig.1.flatMap fun ((x, y), _) => (flat x).getD [] ++ (flat y).getD []) ++ (flat r.sig.2.1).getD [] ++
    (flat r.sig.2.2).getD []).eraseDups

theorem vars_eq (r : Prim) (h : ∀ o ∈ sides r, (flat o).isSome) : r.vars = rowVars r := by
  have key : ∀ o ∈ sides r, o.vars = (flat o).getD [] := fun o ho => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (h o ho)
    rw [hl, flat_vars o l hl]; rfl
  have e : (r.sig.1.flatMap fun ((x, y), _) => x.vars ++ y.vars) =
      r.sig.1.flatMap fun ((x, y), _) => (flat x).getD [] ++ (flat y).getD [] := by
    simp only [List.flatMap]
    congr 1
    refine List.map_congr_left fun ⟨⟨x, y⟩, f⟩ hp => ?_
    show x.vars ++ y.vars = _
    rw [key x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hp, by simp⟩)),
      key y (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hp, by simp⟩))]
  unfold Prim.vars rowVars
  rw [e, key _ (List.mem_append_right _ (by simp)), key _ (List.mem_append_right _ (by simp))]

/-- An object of the row's signature, each variable the row's first number type, else `i64`. -/
def rowObj (r : Prim) (o : OExp) : Obj :=
  OExp.at (rowVars r) ((rowVars r).map fun v => .atom (((r.num.lookup v).bind List.head?).getD .i64)) o

/-- The row's arguments, each the variable `0` at its parameter's objects; a pair test is at `X×Y ⟶ X×Y`. -/
def rowArgs (r : Prim) : List Res :=
  r.sig.1.map fun ((x, y), fm) =>
    let (x, y) := if fm == some true then (OExp.prod x y, OExp.prod x y) else (x, y)
    ⟨rowObj r x, rowObj r y, .var 0⟩

/-- The row `r` given its relations. -/
def rowTm (r : Prim) : Tm (rowObj r r.sig.2.1) (rowObj r r.sig.2.2) :=
  (Tm.prim r : Tm (rowObj r r.sig.2.1) (rowObj r r.sig.2.2)).args (rowArgs r)

theorem spineOk_args (s : Plan.Shape) : ∀ (xs : List Res) {A B : Obj} (f : Tm A B) (acc : List (Res × (Plan.Shape → Prop))),
    SpineOk σ0 ω0 s f (xs.map (fun x => (x, fun s' => PlanOk σ0 ω0 s' x.2.2)) ++ acc) →
      SpineOk σ0 ω0 s (f.args xs) acc
  | [], _, _, _, _, h => h
  | x :: xs, _, _, f, acc, h => spineOk_args s xs (.arg f x.2.2) acc (by rw [SpineOk]; exact h)

-- names a row the two proofs below fail on
/-- info: [] -/
#guard_msgs in
#eval (prims.filter fun r => !((sides r).all (fun o => (flat o).isSome) && (r.objs (rowObj r r.sig.2.1)
  (rowObj r r.sig.2.2) ((rowArgs r).map fun x => (x.1, x.2.1))).isSome)).map (·.sym)

theorem rows_sig : ∀ r ∈ prims, ∀ o ∈ sides r, (flat o).isSome := by decide +kernel

theorem rows_typed : ∀ r ∈ prims, (r.objs (rowObj r r.sig.2.1) (rowObj r r.sig.2.2)
    ((rowArgs r).map fun x => (x.1, x.2.1))).isSome = true := by
  intro r hr
  have e := vars_eq r (rows_sig r hr)
  unfold Prim.objs
  rw [e]
  clear e
  revert r
  decide +kernel

/-- A signature pattern at laid-out objects is laid out. -/
theorem at_cols (vs : List String) (σ : List Obj) (h : ∀ n, ∃ c, ColsOf (σ.getD n .long) c) :
    (o : OExp) → ∃ c, ColsOf (o.at vs σ) c
  | .var _ _ => by simp only [OExp.at]; exact h _
  | .name .. | .each .. | .app .. | .fix .. => by simp only [OExp.at]; exact ⟨_, "", 0, rfl⟩
  | .prod a b => by simp only [OExp.at]; exact ColsOf.prod_mk (at_cols vs σ h a) (at_cols vs σ h b)
  | .sum a b => by
    obtain ⟨x, hx⟩ := at_cols vs σ h a
    obtain ⟨y, hy⟩ := at_cols vs σ h b
    simp only [OExp.at]
    cases hb : Obj.band (a.at vs σ) (b.at vs σ) with
    | some t => exact ⟨[.atom "" t 0], by simp only [ColsOf, hb]; exact ⟨"", 0, rfl⟩⟩
    | none => exact ⟨[.sum "" 0 x y], by simp only [ColsOf, hb]; exact ⟨_, _, _, _, rfl, hx, hy⟩⟩
  | .list a | .set a | .nonEmpty a => by
    obtain ⟨x, hx⟩ := at_cols vs σ h a
    simp only [OExp.at]
    exact ⟨[.arr "" 0 0 0 x], _, _, _, _, _, rfl, hx⟩

theorem rowObj_cols (r : Prim) (o : OExp) : ∃ c, ColsOf (rowObj r o) c := by
  refine at_cols _ _ (fun n => ?_) o
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (rowVars r)[n]? <;> exact ⟨_, "", 0, rfl⟩

/-- Every row of `prims`, given variables, is accepted. -/
theorem rows : ∀ r ∈ prims, Sat (rowTm r) := by
  intro r hr
  have ht := rows_typed r hr
  have hc : ∀ x ∈ rowArgs r, (∃ c, ColsOf x.1 c) ∧ ∃ c, ColsOf x.2.1 c := fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨rowObj_cols _ _, rowObj_cols _ _⟩
  have hv : ∀ x ∈ rowArgs r, ∀ s, PlanOk σ0 ω0 s x.2.2 := fun x hx s => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact var0 _ _ s
  refine ⟨σ0, ω0, .none, ?_⟩
  unfold rowTm
  generalize rowObj r r.sig.2.1 = A, rowObj r r.sig.2.2 = B, rowArgs r = xs at ht hc hv ⊢
  have head : ∀ s, SpineOk σ0 ω0 s (.prim r : Tm A B) (xs.map fun x => (x, fun s' => PlanOk σ0 ω0 s' x.2.2)) := by
    intro s
    rw [SpineOk]
    refine ⟨hr, ⟨by simpa [List.map_map, Function.comp_def] using ht, fun p hp => ?_⟩, fun p hp s' _ => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact hc x hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact hv x hx s'
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, z, rfl⟩
  · show PlanOk σ0 ω0 .none (.prim r : Tm A B)
    rw [PlanOk]; exact ⟨hr, by simpa using ht⟩
  · have e : (Tm.prim r : Tm A B).args (ys.concat z) = .arg ((Tm.prim r : Tm A B).args ys) z.2.2 := by
      simp [Tm.args, List.concat_eq_append]
    rw [e, PlanOk]
    exact spineOk_args _ ys _ _ (by simpa [List.concat_eq_append] using head .none)

/-! ### The constructors: one theorem `Sat (.c …)` each, its binders objects only (so it is not vacuous) -/

private abbrev i : Obj := .atom .i64
private theorem cols : ∃ c, ColsOf i c :=
  ⟨[.atom "" .i64 0], by exact ⟨_, _, rfl⟩⟩
private theorem none_i : ∃ y, Vals.none i = .ok y := by simp only [Vals.none]; exact Arr.zeros_ok rfl
private theorem zero_ok : ∃ Z : Tab i i, Tab.zero = .ok Z := by
  obtain ⟨y, h⟩ := none_i
  exact ⟨⟨0, y, y⟩, by unfold Tab.zero; rw [h]; rfl⟩

-- a body that does not read the variable `1` it binds: the one under it is `var0`
private theorem under (b : Bool) (v) (ω : Uses) (h : ∀ A B s, ω 0 A B s) (A B : Obj) (s : Plan.Shape) :
    PlanOk ((1, b, v) :: σ0) ω s (.var 0 : Tm A B) := by
  rw [PlanOk]; exact ⟨by simp [List.lookup], h A B s⟩

theorem c_var (A B : Obj) : Sat (.var 0 : Tm A B) := ⟨_, _, .none, var0 A B _⟩
theorem c_zero : Sat (.zero : Tm i i) := ⟨σ0, ω0, .none, by rw [PlanOk]; exact zero_ok⟩
theorem c_val : Sat (.val zero_ok.choose) :=
  ⟨σ0, ω0, .none, by rw [PlanOk]; trivial⟩
theorem c_uni : Sat (.uni none_i.choose : Tm i i) := ⟨σ0, ω0, .none, by rw [PlanOk]; trivial⟩
theorem c_id (A : Obj) : Sat (.id : Tm A A) := ⟨σ0, ω0, (true, false, false), by rw [PlanOk]; exact .inl rfl⟩
theorem c_outl (A B : Obj) : Sat (.outl : Tm (.prod A B) A) := ⟨σ0, ω0, (true, false, false), by rw [PlanOk]⟩
theorem c_outr (A B : Obj) : Sat (.outr : Tm (.prod A B) B) := ⟨σ0, ω0, (true, false, false), by rw [PlanOk]⟩
theorem c_mem (B : Obj) : Sat (.mem : Tm (.arr B) B) := ⟨σ0, ω0, (true, false, false), by rw [PlanOk]⟩
theorem c_inl (A B : Obj) : Sat (.inl : Tm A (.sum A B)) := ⟨σ0, ω0, (true, false, false), by rw [PlanOk]⟩
theorem c_inr (A B : Obj) : Sat (.inr : Tm B (.sum A B)) := ⟨σ0, ω0, (true, false, false), by rw [PlanOk]⟩
theorem c_alpha : Sat (.alpha (.sum .one (.X 0) rfl) rfl) := ⟨σ0, ω0, .none, by rw [PlanOk]; trivial⟩

theorem c_top (A B : Obj) : Sat (.top (.var 0) : Tm A B) :=
  ⟨σ0, ω0, (true, false, false), by rw [PlanOk]; exact ⟨rfl, var0 _ _ _⟩⟩
theorem c_lam (A B : Obj) : Sat (.lam (.var 0 : Tm A B)) :=
  ⟨σ0, ω0, (true, false, false), by rw [PlanOk]; exact ⟨rfl, var0 _ _ _⟩⟩
theorem c_conv (A B : Obj) : Sat (.conv (.var 0 : Tm A B)) :=
  ⟨σ0, ω0, .none, by simp [PlanOk, var0]⟩
theorem c_join (A B : Obj) : Sat (.join (.var 0) (.var 0) : Tm A B) :=
  ⟨σ0, ω0, .none, by rw [PlanOk]; exact ⟨var0 _ _ _, var0 _ _ _⟩⟩
theorem c_meet (A B : Obj) : Sat (.meet (.var 0) (.var 0) : Tm A B) := ⟨σ0, ω0, .none, by simp [PlanOk, var0]⟩
theorem c_diff (A B : Obj) : Sat (.diff (.var 0) (.var 0) : Tm A B) := ⟨σ0, ω0, .none, by simp [PlanOk, var0]⟩
theorem c_pair (A B C : Obj) : Sat (.pair (.var 0 : Tm A B) (.var 0 : Tm A C)) :=
  ⟨σ0, ω0, .none, by simp [PlanOk, var0]⟩
theorem c_comp : Sat (.comp (.var 0 : Tm i i) (.var 0 : Tm i i)) :=
  ⟨σ0, ω0, .none, by simp [PlanOk, var0, cols]⟩
theorem c_ldiv : Sat (.ldiv (.var 0 : Tm i i) (.var 0 : Tm i i) (.var 0) (.var 0)) :=
  ⟨σ0, ω0, .none, by simp [PlanOk, var0, cols]⟩
theorem c_rdiv : Sat (.rdiv (.var 0 : Tm i i) (.var 0 : Tm i i) (.var 0) (.var 0)) :=
  ⟨σ0, ω0, .none, by simp [PlanOk, var0, cols]⟩
theorem c_call (B : Obj) : Sat (.call [] .anonymous none [] (.mem : Tm (.arr B) B)) :=
  ⟨σ0, ω0, (true, false, false), by simp [PlanOk, Lean.Name.slot?]⟩
theorem c_arg : Sat (.arg (.call [0] .anonymous none [] (.var 0 : Tm i i))
    (.var 0 : Tm i i)) := by
  refine ⟨σ0, ω0, .none, ?_⟩
  rw [PlanOk, SpineOk]
  refine ⟨fun p hp hd => ?_, fun bs hb => ?_⟩
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨var0 _ _ _, cols, cols⟩
  · rw [PlanOk]
    match bs, hb with
    | e :: rest, ⟨he, _⟩ =>
      have e1 : e.1 = 0 := by rcases he with rfl | ⟨_, t, rfl⟩ <;> rfl
      obtain ⟨j, v⟩ := e
      subst e1
      refine ⟨by simp [List.lookup], ?_⟩
      simp only [Uses.args, Uses.bind, if_true, and_self]
      exact fun _ => var0 _ _ _
theorem c_nu (A B : Obj) : Sat (.nu 1 (.var 0) (.var 0) : Tm A B) := by
  refine ⟨σ0, ω0, .none, ?_⟩
  rw [PlanOk]
  exact ⟨rfl, var0 _ _ _, fun X => under _ _ _ (fun _ _ _ => by simp [Uses.bind, ω0]) _ _ _⟩
theorem c_mu : Sat (.mu 1 "" 0 (.var 0) : Tm i i) := by
  refine ⟨σ0, ω0, .none, ?_⟩
  rw [PlanOk]
  refine ⟨rfl, zero_ok, ?_, fun X => under _ _ _ (fun _ _ _ => by simp [Uses.bind, ω0]) _ _ _⟩
  exact Nat.lt_of_lt_of_le (by decide) USize.le_size
theorem c_hylo : Sat (.hylo 1 "" (.var 0) : Tm i i) := by
  refine ⟨σ0, ω0, (true, false, false), ?_⟩
  rw [PlanOk]
  have e : (Tm.var 0 : Tm i i).kids 1 i = some .zero := rfl
  refine ⟨rfl, rfl, zero_ok, zero_ok, by rw [e]; rfl, ?_, fun X => ?_⟩
  · rw [e]; simp only [Option.getD_some]; rw [PlanOk]; exact zero_ok
  · exact under _ _ _ (fun _ _ _ => by simp [Uses.bind, ω0]) _ _ _

private abbrev ii : Obj := .prod i i

-- the fold's step reads `S = var 0 : ii ⟶ i`, which `σ0` builds as `zeroB`
private theorem runs_tab0 (D : Dom) :
    Runs (fun _ => True) (fun T => ColsOf ii T.key ∧ ColsOf i T.val) (tabB σ0 D (.var 0 : Tm ii i)) := by
  obtain ⟨c, hc⟩ := cols
  obtain ⟨y, hy⟩ := none_i
  have hy2 : Vals.none ii = .ok (y, y) := by simp only [Vals.none] at hy ⊢; rw [hy]; rfl
  have e : nodeB σ0 D (.var 0 : Tm ii i) = zeroB ii i := by rw [nodeB]; rfl
  have hc2 : ColsOf ii (c ++ c) := ⟨c, c, rfl, hc, hc⟩
  rw [tabB, e]
  exact (Runs.funT (Ts := []) (fun _ _ => Runs.zeroB hc2 hc hy2 hy)
    fun _ _ _ => (Typed.zeroB ii i).mono fun _ _ => trivial).mono
    fun V ⟨U, ⟨hk, hv⟩, e1, e2⟩ => ⟨ColsOf.shape _ hk e1, ColsOf.shape _ hv e2⟩

-- a fold's round over `i` builds wherever its step runs on the state's sides
private theorem branchOk (left : Bool) {step : TabB → TabB → Bld TabB}
    (hstep : ∀ Q el, ColsOf (.arr i) Q.key → ColsOf i Q.val → ColsOf (.arr i) el.key → ColsOf i el.val →
      Runs (fun _ => True) (fun U => ColsOf (.arr i) U.key ∧ ColsOf i U.val) (step Q el)) :
    FoldBranchOk i i left step := by
  intro R Q O hRk hRv hQk hQv hOk hOv m fg _
  obtain ⟨re, st, he, -, -, hs⟩ := runs_foldElse left hstep hRk hRv hQk hQv hOk hOv rfl rfl rfl rfl rfl rfl
    (#[], m, fg.1, fg.2, fun _ => Pure.pure none)
  exact ⟨re, st, he, hs⟩

theorem c_fold : Sat (.fold (.var 0) (.var 0) : Tm (.arr i) i) := by
  refine ⟨σ0, ω0, (true, false, false), ?_⟩
  rw [PlanOk]
  refine ⟨rfl, var0 _ _ _, var0 _ _ _, branchOk true fun Q el hQk hQv hElk hElv => ?_⟩
  exact (runs_pairB (.arr i) i i hQk hQv hElk hElv).bind fun p ⟨hpk, hpv⟩ =>
    Runs.compTB_closed hpk hpv (runs_tab0 _) _
theorem c_foldr : Sat (.foldr (.var 0) (.var 0) : Tm (.arr i) i) := by
  refine ⟨σ0, ω0, (true, false, false), ?_⟩
  rw [PlanOk]
  refine ⟨rfl, var0 _ _ _, var0 _ _ _, branchOk false fun Q el hQk hQv hElk hElv => ?_⟩
  exact (runs_pairB (.arr i) i i hElk hElv hQk hQv).bind fun p ⟨hpk, hpv⟩ =>
    Runs.compTB_closed hpk hpv (runs_tab0 _) _

/-! ### The check -/

-- deleting `rows` fails here
example : ∀ r ∈ prims, Sat (rowTm r) := rows

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.inductInfo tm) := env.find? ``Rel.Lang.Tm | throwError "PlanOk check: `Rel.Lang.Tm` is not an inductive"
  let found ← env.constants.map₂.foldlM (init := ([] : List (Name × Name))) fun acc n info => do
    let .thmInfo th := info | return acc
    forallTelescope th.type fun xs body => do
      unless body.isAppOf ``Sat do return acc
      let some c := body.appArg!.getAppFn.constName? | return acc
      unless tm.ctors.contains c do return acc
      for x in xs do
        unless (← inferType x).isConstOf ``Rel.Obj do throwError "PlanOk check: {n} has a premise that is not an object"
      let axs ← collectAxioms n
      let bad := axs.filter fun a => !(#[``propext, ``Quot.sound, ``Classical.choice].contains a)
      unless bad.isEmpty do throwError "PlanOk check: {n} depends on {bad}"
      return (c, n) :: acc
  -- `rows` proves `Sat (rowTm r)` for every row, so `prim` needs no theorem of its own
  let missing := tm.ctors.filter fun c => c != ``Rel.Lang.Tm.prim && !(found.map (·.1)).contains c
  unless missing.isEmpty do throwError "PlanOk check: no satisfiability theorem for the constructor(s) {missing}"
  let twice := found.filter fun p => (found.filter (·.1 == p.1)).length > 1
  unless twice.isEmpty do throwError "PlanOk check: more than one theorem for {twice}"

end Rel.Lang.TestPlanOk
