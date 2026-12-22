module

public import Rel.Lang.Plan
public import Rel.Lang.GenSound
public meta import Lean.Elab.Command
public meta import Lean.Meta.Match.MatchEqs
public meta import Lean.Meta.Tactic.Cbv

@[expose] public section

/-! The table a program emits means its source table (`Defs.emit_tab`): the emitted table is the source's, planned once
    (`Defs.planAt`, `Defs.tests`) and its closed parts numbered as slot entries (`Code.program`). Each step keeps every
    entry's meaning in both directions, so the emitted table's own meaning (`Defs.den`), the valuation `n.proof.sound`
    is stated at, reads the source table the definitions' `d.den` ask for. -/

namespace Rel.Lang

variable {cd : CallDem}

/-- Planning a table keeps its bodies `Tm.WF`, whatever reads it. -/
theorem Defs.planAt_WF : ∀ {D : Defs}, D.WF → D.planAt.WF
  | [], _ => nofun
  | e :: ds, hW => by
    obtain ⟨he, hd⟩ := List.forall_mem_cons.1 hW
    simp only [Defs.planAt]
    have hP := Defs.planAt_WF hd
    exact List.forall_mem_cons.2 ⟨Tm.closeOne_WF _ (Tm.openDiv_den hP _ (e.t.planOpen_den hP he).2).2, hP⟩

/-- **Planning a table changes no meaning, read either way**: `δ` reads each entry of `D` as its body exactly where it
    reads the planned one so, by `Tm.planOpen_den` and
    `Tm.openDiv_den` against the entries after it (`Defs.planAt_den` is `mpr`). -/
theorem Defs.planAt_tab {δ : Callee} : ∀ {D : Defs}, D.WF → (Callee.Tab δ D.planAt ↔ Callee.Tab δ D)
  | [], _ => Iff.rfl
  | e :: ds, hW => by
    refine ⟨fun h => ?_, fun h => (Defs.planAt_den hW h).2⟩
    simp only [Defs.planAt] at h
    obtain ⟨he, hds⟩ := List.forall_mem_cons.1 h
    obtain ⟨hWe, hWd⟩ := List.forall_mem_cons.1 hW
    have ho := e.t.planOpen_den (Defs.planAt_WF hWd) hWe
    exact List.forall_mem_cons.2 ⟨fun ss => (he ss).trans ((Tm.closeOne_den _ _).trans
      (((Tm.openDiv_den (Defs.planAt_WF hWd) _ ho.2).1 ⟨(Val.args e.ks ss).v, δ⟩ hds).trans (ho.1 _ hds))),
      (Defs.planAt_tab hWd).1 hds⟩

/-- `Defs.tests` likewise: each body on its own (`Tm.tests_den`). -/
theorem Defs.tests_tab {δ : Callee} {D : Defs} (hW : D.WF) : Callee.Tab δ (D.tests cd) ↔ Callee.Tab δ D := by
  refine ⟨fun h e he ss => ?_, fun h => (Defs.tests_den hW h).2⟩
  exact (h _ (List.mem_map.2 ⟨e, he, rfl⟩) ss).trans ((Tm.tests_den e.t (hW e he)).1 _)

/-- `t` with each call `m` has a body for read as that body: a program's slots put back (`Defs.slots`), so `Tm.number`
    is undone. `hd`: `t` heads a spine, whose head numbering keeps (`Tm.numberWrap`). -/
def Tm.unslot (m : Calls fun A B => Option (Tm A B)) (hd : Bool) : {A B : Obj} → Tm A B → Tm A B
  | A, B, .call c cv os => if hd then .call c cv os else (m c os A B).getD (.call c cv os)
  | _, _, .conv R => .conv (R.unslot m hd)
  | _, _, .arg f x => .arg (f.unslot m true) (x.unslot m false)
  | _, _, .top V => .top (V.unslot m false)
  | _, _, .comp R S => .comp (R.unslot m false) (S.unslot m false)
  | _, _, .meet R S => .meet (R.unslot m false) (S.unslot m false)
  | _, _, .join R S => .join (R.unslot m false) (S.unslot m false)
  | _, _, .diff R S => .diff (R.unslot m false) (S.unslot m false)
  | _, _, .pair R S => .pair (R.unslot m false) (S.unslot m false)
  | _, _, .ldiv R S U V => .ldiv (R.unslot m false) (S.unslot m false) (U.unslot m false) (V.unslot m false)
  | _, _, .rdiv R S U V => .rdiv (R.unslot m false) (S.unslot m false) (U.unslot m false) (V.unslot m false)
  | _, _, .lam R => .lam (R.unslot m false)
  | _, _, .foldr e S => .foldr (e.unslot m false) (S.unslot m false)
  | _, _, .fold e S => .fold (e.unslot m false) (S.unslot m false)
  | _, _, .nu k S b => .nu k (S.unslot m false) (b.unslot m false)
  | _, _, .mu k w n b => .mu k w n (b.unslot m false)
  | _, _, .hylo k w b => .hylo k w (b.unslot m false)
  | _, _, .val R => .val R
  | _, _, .uni U => .uni U
  | _, _, .zero => .zero
  | _, _, .id => .id
  | _, _, .outl => .outl
  | _, _, .outr => .outr
  | _, _, .mem => .mem
  | _, _, .inl => .inl
  | _, _, .inr => .inr
  | _, _, .alpha F h => .alpha F h
  | _, _, .prim r => .prim r
  | _, _, .var k => .var k
  | _, _, .pi R k hA hB => .pi R k hA hB

/-- **Reading a call as its body keeps the meaning** where `δ` gives the call that body's meaning at every valuation
    (`hm`: the body has no free variable), and a spine head's meaning under its later arguments. -/
theorem Tm.unslot_den {δ : Callee} {m : Calls fun A B => Option (Tm A B)}
    (hm : ∀ c os A B b, m c os A B = some b → ∀ ρ : Val, ρ.δ = δ → b.den ρ = δ c os [] A B) {A B : Obj} (t : Tm A B) :
    ∀ (hd : Bool) (ρ : Val), ρ.δ = δ → (t.unslot m hd).den ρ = t.den ρ ∧
      (hd = true → ∀ ss, (t.unslot m hd).argDen ρ ss = t.argDen ρ ss) := by
  induction t with
  | @call A B c cv os =>
    rintro (_ | _) ρ hρ
    · refine ⟨?_, nofun⟩
      simp only [Tm.unslot, Bool.false_eq_true, if_false]
      cases e : m c os A B with
      | none => rfl
      | some b => simp only [Option.getD_some, hm _ _ _ _ _ e ρ hρ, Tm.den, hρ]
    · simp [Tm.unslot]
  | conv R ih =>
    intro hd ρ hρ
    exact ⟨by simp only [Tm.unslot, Tm.den, (ih hd ρ hρ).1],
      fun h ss => by simp only [Tm.unslot, Tm.argDen, (ih hd ρ hρ).2 h ss]⟩
  | arg f x ihf ihx =>
    intro hd ρ hρ
    have hx := (ihx false ρ hρ).1; have hf := (ihf true ρ hρ).2 rfl
    exact ⟨by simp only [Tm.unslot, Tm.den, hx, hf], fun _ ss => by simp only [Tm.unslot, Tm.argDen, hx, hf]⟩
  | top V ih | lam V ih =>
    intro hd ρ hρ
    exact ⟨by simp only [Tm.unslot, Tm.den, (ih false ρ hρ).1], fun _ _ => by simp only [Tm.unslot, Tm.argDen]⟩
  | comp R S ihR ihS | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS
  | foldr R S ihR ihS | fold R S ihR ihS =>
    intro hd ρ hρ
    exact ⟨by simp only [Tm.unslot, Tm.den, (ihR false ρ hρ).1, (ihS false ρ hρ).1],
      fun _ _ => by simp only [Tm.unslot, Tm.argDen]⟩
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    intro hd ρ hρ
    exact ⟨by simp only [Tm.unslot, Tm.den, (ihR false ρ hρ).1, (ihS false ρ hρ).1, (ihU false ρ hρ).1,
      (ihV false ρ hρ).1], fun _ _ => by simp only [Tm.unslot, Tm.argDen]⟩
  | nu k S b ihS ihb =>
    intro hd ρ hρ
    exact ⟨by simp only [Tm.unslot, Tm.den, (ihS false ρ hρ).1, fun X => (ihb false (ρ.bind k X) hρ).1],
      fun _ _ => by simp only [Tm.unslot, Tm.argDen]⟩
  | mu k w n b ih | hylo k w b ih =>
    intro hd ρ hρ
    exact ⟨by simp only [Tm.unslot, Tm.den, fun X => (ih false (ρ.bind k X) hρ).1],
      fun _ _ => by simp only [Tm.unslot, Tm.argDen]⟩
  | _ => intro hd ρ _; exact ⟨by simp only [Tm.unslot], fun _ _ => by simp only [Tm.unslot]⟩

/-- Each slot entry's body, its own slots put back: `none` at a definition's key, whose calls stay calls. -/
def Defs.slots (D : Defs) : Calls fun A B => Option (Tm A B) := D.read (fun _ _ => none) fun e m =>
  if e.c.slot?.isSome && e.ks.isEmpty && e.t.fv.isEmpty then some (e.t.unslot m false) else none

theorem Defs.slots_den {δ : Callee} {D : Defs} (hD : Callee.Tab δ D) (c : Lean.Name) (os : List Obj) (A B : Obj) :
    ∀ b : Tm A B, Defs.slots D c os A B = some b → ∀ ρ : Val, ρ.δ = δ → b.den ρ = δ c os [] A B := by
  refine Defs.read_ind (z := fun _ _ => none) (fun c os A B (o : Option (Tm A B)) => ∀ b, o = some b →
    ∀ ρ : Val, ρ.δ = δ → b.den ρ = δ c os [] A B) (fun _ _ _ _ _ h => by cases h) (fun e he m ih b h ρ hρ => ?_)
    c os A B
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    rw [(e.t.unslot_den (δ := δ) (fun c os A B b h => ih c os A B b h) false ρ hρ).1, hD e he []]
    exact (e.t.den_congr (fun _ _ _ _ => true) ρ _ e.t.callAll_true (fun _ _ _ _ _ _ => by rw [hρ])
      fun i hi => by simp [hc.2] at hi).1
  · cases h

/-- The definitions' entries of a numbered table, each slot put back in the bodies that read it. -/
def Defs.unslot (D : Defs) : Defs :=
  (D.filter (·.c.slot?.isNone)).map fun e => ⟨e.c, e.os, e.ks, e.A, e.B, e.t.unslot (Defs.slots D) false⟩

/-- **Numbering changes no meaning**: where `δ` reads the numbered table entry by entry, it reads it so with its slots
    put back. -/
theorem Defs.unslot_tab {δ : Callee} {D : Defs} (hD : Callee.Tab δ D) : Callee.Tab δ D.unslot := by
  intro e' he' ss
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  exact (hD e (List.mem_filter.1 he).1 ss).trans
    (e.t.unslot_den (Defs.slots_den hD) false ⟨(Val.args e.ks ss).v, δ⟩ rfl).1.symm

/-- Each body that is a call of a derived entry (`Entry.cut`) as that entry's body with the arguments put back,
    oldest entry first: a derived entry is older than its caller and undone before it, so every round of the cut is. -/
def Defs.unpart : Defs → Defs
  | [] => []
  | e :: ds => let ds' := Defs.unpart ds
    ⟨e.c, e.os, e.ks, e.A, e.B, e.t.unfold (ds'.filter (·.c.part?.isSome)) fun _ {_ _} _ _ => true⟩ :: ds'

/-- **Cutting changes no meaning**, by `Tm.unfold_den` against the entries after it. -/
theorem Defs.unpart_tab {δ : Callee} : ∀ {D : Defs}, Callee.Tab δ D → Callee.Tab δ D.unpart
  | [], h => h
  | e :: ds, h => by
    obtain ⟨he, hds⟩ := List.forall_mem_cons.1 h
    have hds' := Defs.unpart_tab hds
    refine List.forall_mem_cons.2 ⟨fun ss => (he ss).trans ?_, hds'⟩
    exact (Tm.unfold_den (D := (Defs.unpart ds).filter (·.c.part?.isSome)) (ok := fun _ {_ _} _ _ => true)
      ⟨(Val.args e.ks ss).v, δ⟩ (fun e' h' => hds' e' (List.mem_filter.1 h').1) e.t).symm

/-- The table a numbered one was made from: slots put back, then cut parts, the derived entries left out. -/
def Defs.unnumber (D : Defs) : Defs := D.unslot.unpart.filter (·.c.part?.isNone)

/-- **The table a program emits means its source table**: `N` the emitted table (`Defs.wf`: each key once, each body's
    calls among the entries after it), `S` the source's, whose bodies are `Tm.WF`, `h` that `N` with its slots and cut parts put
    back is `S` planned. `N`'s own meaning then reads `S` and the planned `S` entry by entry, the premises of each `d.den`. -/
theorem Defs.emit_tab {N S : Defs} (hN : Defs.wf N = true) (hS : S.WF) (h : N.unnumber = S.planAt.tests cd) :
    Callee.Tab (Defs.den N) S.planAt ∧ Callee.Tab (Defs.den N) S :=
  have hU : Callee.Tab (Defs.den N) N.unnumber := fun e he =>
    Defs.unpart_tab (Defs.unslot_tab (Defs.den_get hN)) e (List.mem_filter.1 he).1
  have hT := (Defs.tests_tab (Defs.planAt_WF hS)).1 (h ▸ hU)
  ⟨hT, (Defs.planAt_tab hS).1 hT⟩

/-! ### The planner's functions whose match has no equation lemmas

A match on a term at a fixed index (`Tm (.arr X) _`) gets none, so `cbv` cannot take it. Each such function is stated
here by views at general indices, which do. -/

/-- `Λ(S)` read as `S`. -/
def Tm.lam? : {A B : Obj} → Tm A B → Option ((X : Obj) × Tm A X)
  | _, _, .lam S => some ⟨_, S⟩
  | _, _, _ => none

/-- `t` is `∋`. -/
def Tm.isMem : {A B : Obj} → Tm A B → Bool
  | _, _, .mem => true
  | _, _, _ => false

/-- `∋ ≫ X` read as `X`. -/
def Tm.memComp? : {A B : Obj} → Tm A B → Option ((X : Obj) × Tm X B)
  | _, _, .comp M X => if M.isMem then some ⟨_, X⟩ else none
  | _, _, _ => none

/-- `r°` read as the row `r`. -/
def Tm.convPrim? : {A B : Obj} → Tm A B → Option Prim
  | _, _, .conv R => match R with | .prim r => some r | _ => none
  | _, _, _ => none

@[cbv_eval] theorem Tm.fuseLam_view {A B C : Obj} (t : Tm A B) (u : Tm B C) : Tm.fuseLam t u =
    match t.lam? with
    | some ⟨X, S⟩ => match u.lam? with
      | some ⟨D, V⟩ => match V.memComp? with
        | some ⟨Y, R⟩ => if h : (Y = X ∧ C = .arr D) ∧ X.flat then h.1.2 ▸ .lam (.comp S (h.1.1 ▸ R)) else .comp t u
        | none => .comp t u
      | none => .comp t u
    | none => .comp t u := by
  cases B <;> cases t <;> try rfl
  rename_i X S
  cases u <;> try rfl
  rename_i V
  cases V <;> try rfl
  rename_i M R
  cases M <;> try rfl
  show (if X.flat then _ else _) = dite _ _ _
  by_cases h : X.flat
  · rw [if_pos h, dif_pos ⟨⟨rfl, rfl⟩, h⟩]
  · rw [if_neg h, dif_neg fun e => h e.2]

@[cbv_eval] theorem Tm.setComp_view {A B C : Obj} (t : Tm A B) (u : Tm B C) : Tm.setComp t u =
    match t.lam? with
    | some ⟨X, S⟩ => match u.convPrim? with
      | some r =>
        if h : B = .arr X ∧ C = .set X ∧ r.sym = elemsRow.sym ∧ r.objs C (.arr X) [] = elemsRow.objs C (.arr X) [] then
          h.2.1 ▸ .comp (.lam S) (.prim setifyRow) else Tm.fuseLam t u
      | none => Tm.fuseLam t u
    | none => Tm.fuseLam t u := by
  cases B <;> cases t <;> try rfl
  rename_i X S
  cases u <;> try rfl
  rename_i R
  cases R <;> try rfl
  show dite _ _ _ = dite _ _ _
  split
  · next h => rw [dif_pos ⟨rfl, h⟩]
  · next h => rw [dif_neg fun e => h e.2]; rfl

/-- `t` is `π₂`; `t` is `π₁`. -/
def Tm.isOutr : {A B : Obj} → Tm A B → Bool
  | _, _, .outr => true
  | _, _, _ => false
@[inherit_doc Tm.isOutr] def Tm.isOutl : {A B : Obj} → Tm A B → Bool
  | _, _, .outl => true
  | _, _, _ => false

/-- The term `Tm.testMeet` finds, its certificate left out: all that `Tm.testOne` keeps. -/
def Tm.testMeetT (cd : CallDem) (side : Bool) : {A B : Obj} → Tm A B → Option (Tm A B)
  | A, B, .meet l r =>
    if r.isOutr then match l.headOf with
      | some ⟨M, h, t, _⟩ => if h.isOutl then (t.testCor cd).bind fun u => if e : A = .prod M B then some (e ▸ u.1) else none
        else none
      | none => none
    else if side && r.divs && !l.divs then some (.comp (.pair .id l) (.comp (r.test cd) .outr)) else none
  | _, _, _ => none

@[cbv_eval] theorem Tm.testOne_view (cd : CallDem) {A B : Obj} (side : Bool) (t : Tm A B) :
    t.testOne cd side = (t.testMeetT cd side).getD t := by
  have he {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a : α) :
      (if c then some a else none).map f = if c then some (f a) else none := by split <;> rfl
  have : (t.testMeet cd side).map (·.1) = t.testMeetT cd side := by
    -- the match reads `A` first
    cases A <;> cases t <;> try rfl
    all_goals rename_i l r; cases r <;> try exact he _ _ _
    -- not `simp`: it asks for the equations of `Tm.testMeet`'s match, which do not exist
    rw [Tm.testMeet.eq_1, Tm.testMeetT.eq_1]
    generalize l.headOf = o
    rcases o with _ | ⟨M, h, t, hl, wl⟩
    · rfl
    · cases h <;> try rfl
      show Option.map _ (Option.map _ (t.testCor cd)) = (t.testCor cd).bind _
      cases t.testCor cd
      · rfl
      · rename_i u; show some u.1 = dite _ _ _; rw [dif_pos rfl]
  rw [← this]; unfold Tm.testOne; cases t.testMeet cd side <;> rfl

-- the comparison `Defs.read` is stated with: core's on names does not reduce in an importing module (`nameEq`)
attribute [local instance 10000] instDecidableEqName_rel

/-! `cbv` reads a table entry by entry by these: `Defs.dem` and `Defs.slots` unfold to a list of held values applied to
the key, and where that list rewrites, `cbv` types the application by `Calls` not unfolded and keeps a loose variable. -/

@[cbv_eval] theorem Defs.dem_nil (c : Lean.Name) (os : List Obj) (A B : Obj) (bs : List Bool) (lz : Bool) :
    Defs.dem [] c os A B bs lz = false := rfl

@[cbv_eval] theorem Defs.dem_cons (e : Entry) (ds : Defs) (c : Lean.Name) (os : List Obj) (A B : Obj) (bs : List Bool) (lz : Bool) :
    Defs.dem (e :: ds) c os A B bs lz =
      if e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B then e.t.dem (Dem.args (Defs.dem ds) e.ks bs) [] lz
      else Defs.dem ds c os A B bs lz := by
  simp only [Defs.dem, Held.dem, Held.all, Held.push, Held.find]
  by_cases h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [and_self, dif_pos, if_pos, Entry.demFn]
    cases e.ks <;> cases lz <;> rfl
  · simp only [dif_neg h, if_neg h]

@[cbv_eval] theorem Defs.slots_nil (c : Lean.Name) (os : List Obj) (A B : Obj) : Defs.slots [] c os A B = none := rfl

@[cbv_eval] theorem Defs.slots_cons (e : Entry) (ds : Defs) (c : Lean.Name) (os : List Obj) (A B : Obj) :
    Defs.slots (e :: ds) c os A B =
      if h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B then
        h.2.2.1 ▸ h.2.2.2 ▸ if e.c.slot?.isSome && e.ks.isEmpty && e.t.fv.isEmpty then some (e.t.unslot (Defs.slots ds) false) else none
      else Defs.slots ds c os A B := by
  rw [Defs.slots, Defs.read_cons]
  by_cases h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp only [and_self, dif_pos]; rfl
  · simp only [dif_neg h]; rfl

attribute [cbv_opaque] Defs.dem Defs.slots

-- `cbv` evaluates arguments first: a literal's column is data no term pass reads, so it stays as written
attribute [cbv_opaque] Gen.atom Gen.range Gen.opt Gen.pairV Gen.arrV Gen.setV Gen.nonEmptyV Gen.vecV Gen.bagV Gen.sumV
  Gen.optV Gen.oneV Gen.relV

open Lean Meta Sym.Simp in
/-- The object arguments of a table read as their values, by reflexivity, before `cbv` rewrites under them: the read
    has type `(fun _ _ => T) A B` (`Calls`), where `cbv`'s own congruence proof for an argument `A` keeps a loose
    variable. -/
meta def objArgs : Simproc := fun e => do
  let as := e.getAppArgs
  let as' ← as.mapM fun a => do
    unless (← inferType a).isConstOf ``Obj do return a
    return match ← Sym.Simp.simp a with | .step a' .. => a' | .rfl .. => a
  if as' == as then return .rfl
  let e' ← Sym.share (mkAppN e.getAppFn as')
  return .step e' (← Sym.mkEqRefl e')

cbv_simproc ↓ demObjs (Dem.cd _ _ _ _ _) := objArgs
cbv_simproc ↓ slotObjs (Defs.slots _ _ _ _ _) := objArgs
-- an entry rebuilt from another's fields: `cbv` rewrites no field a later one's type names
cbv_simproc ↓ entryObjs (Entry.mk _ _ _ _ _ _) := objArgs

/-- Terms of two constructors are not equal, whatever their objects. -/
theorem Tm.idx_ne {A B A' B' : Obj} {s : Tm A B} {t : Tm A' B'} (h : s ≍ t) (hA : A = A') (hB : B = B')
    (hn : s.ctorIdx ≠ t.ctorIdx) : False := by subst hA hB h; exact hn rfl

open Lean Meta in
/-- `e`, an equation of a function under side conditions (its match's catch-all), at each constructor of the values the
    conditions are on, with the conditions proved. `cbv` proves no condition: without these it unfolds the function and
    generates its match's equations, which Lean names per module, in every importer. `plain`: the other equations. -/
meta def leafEqns (e : Name) (plain : List Name) : MetaM (Array Name) := do
  let info ← getConstInfo e
  let (xs, _, body) ← forallMetaTelescope info.type
  let hs ← xs.filterM fun x => do isProp (← inferType x)
  -- the values some condition compares
  let vs ← hs.foldlM (init := #[]) fun vs h => do
    forallTelescope (← inferType h) fun ys _ => ys.foldlM (init := vs) fun vs y => do
      let t ← inferType y
      let some l := (t.eq?.map (·.2.1)) <|> (t.heq?.map (·.2.1)) | return vs
      return if xs.contains l && !vs.contains l then vs.push l else vs
  let rec go (nm : String) (out : Array Name) : List Lean.Expr → MetaM (Array Name)
    | v :: vs => do
      if ← v.mvarId!.isAssigned then return ← go nm out vs
      let .const I ls := (← whnf (← inferType v)).getAppFn | go nm out vs
      let .inductInfo i ← getConstInfo I | go nm out vs
      i.ctors.foldlM (init := out) fun out c => withoutModifyingMCtx do
        let k := mkConst c ls
        let (as, _, _) ← forallMetaTelescope (← inferType k)
        if ← isDefEq v (mkAppN k as) then go s!"{nm}_{c.getString!}" out vs else return out
    | [] => do
      let some (_, l, _) := body.eq? | throwError "{e} is no equation"
      let l ← instantiateMVars l
      let covered ← plain.anyM fun p => withoutModifyingMCtx do
        let (_, _, b) ← forallMetaTelescope (← getConstInfo p).type
        let some (_, l', _) := b.eq? | return false
        withReducible <| isDefEq l' l
      if covered then return out
      let n := e.str s!"at{nm}"
      -- the free indices as variables, which `subst` can take, before the conditions are proved
      let r ← abstractMVars (← instantiateMVars (mkAppN (mkConst e (info.levelParams.map mkLevelParam))
        (xs.extract 0 (xs.size - hs.size))))
      let pf ← lambdaTelescope r.expr fun ys p => do
        let (gs, _, _) ← forallMetaBoundedTelescope (← inferType p) hs.size
        for g in gs do
          let (rest, _) ← try Elab.runTactic g.mvarId! (← `(tactic|
              (intros; rename_i h; first
                | exact Bool.noConfusion ‹true = false›
                | (refine Tm.idx_ne (by first | exact h | exact heq_of_eq h) ?_ ?_ (Nat.ne_of_beq_eq_false rfl) <;>
                    first | rfl | assumption))))
            catch x => throwError "{e} at {l}: {g.mvarId!}\n{x.toMessageData}"
          unless rest.isEmpty do throwError "{e} at {l}: a side condition is left"
        mkLambdaFVars ys (← instantiateMVars (mkAppN p gs))
      addDecl <| .thmDecl { name := n, levelParams := info.levelParams, type := ← inferType pf, value := pf }
      return out.push n
  go "" #[] vs.toList

open Lean Meta in
/-- `leafEqns` of every conditional equation of `f`, for `cbv` to rewrite by. -/
meta def addLeafEqns (f : Name) : MetaM Unit := do
  let (cond, plain) ← ((← getEqnsFor? f).getD #[]).toList.partitionM fun e => do
    forallTelescope (← getConstInfo e).type fun xs _ => xs.anyM fun x => do isProp (← inferType x)
  for e in cond do for n in ← leafEqns e plain do Attribute.add n `cbv_eval (← `(attr| cbv_eval))

-- the two whose match is the whole of `Tm`: 3 s of equations each, every other's under 0.2 s
run_meta addLeafEqns ``Tm.planAt
run_meta addLeafEqns ``Tm.tests
run_meta addLeafEqns ``Tm.opens

-- the equation lemmas `cbv` rewrites the planner by, generated here once: an importer would generate them per module
open Lean Meta in
run_meta do
  let env ← getEnv
  -- the three `cbv` takes by their `cbv_eval` views: their own matches have no equations
  let mut seen : NameSet := .ofList [``Tm.fuseLam, ``Tm.setComp, ``Tm.testOne]
  let mut todo := [``Defs.planAt, ``Defs.tests, ``Defs.dem, ``Defs.unslot, ``Defs.slots, ``Tm.unslot, ``Tm.plan, ``Tm.lam?,
    ``Tm.isMem, ``Tm.memComp?, ``Tm.convPrim?, ``Tm.isOutr, ``Tm.isOutl, ``Tm.testMeetT]
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | continue
    unless i.isDefinition do continue
    if ← isProp i.type then continue
    if ← isMatcher c then continue
    -- followed through the equations' statements, as `cbv` is: a recursion's body names its compiled auxiliaries
    let es := ((← getEqnsFor? c).getD #[]) ++ (← getUnfoldEqnFor? c (nonRec := true)).toArray
    for e in es do todo := (← getConstInfo e).type.getUsedConstants.toList ++ todo

/-- **A program's run is its definition's relation**: `nt` a term the program runs under its emitted table `N`, `t` it
    with the slots put back, a term meaning `X` wherever the calls read the table `P`. `N`'s own meaning reads `P`
    (`Defs.emit_tab`), so the table the run returns is `WF` and is `X`, with no premise on a valuation. -/
theorem Code.run_rep {N P : Defs} (hN : Defs.wf N = true) (hg : ∀ e ∈ N, e.t.GenHyp) (hP : Callee.Tab (Defs.den N) P)
    {A B : Obj} {nt t : Tm A B} (hn : nt.GenHyp) (ht : nt.unslot N.slots false = t) {X : _root_.Rel A.El B.El}
    (hd : ∀ ρ : Val, Callee.Tab ρ.δ P → t.den ρ = X) {T : Tab A B}
    (h : (nt.gen (Code.ofDefs N hN)).runE {} = .ok T) : T.WF ∧ Rep.rep T = X := by
  have hs := Code.ofDefs_sound N hN hg
  have e : nt.den (Val.empty (Defs.den N)) = X :=
    ((nt.unslot_den (Defs.slots_den (Defs.den_get hN)) false _ rfl).1.symm.trans (by rw [ht])).trans (hd _ hP)
  exact Rel.Rel.runE_empty (fun K hK => e ▸ Tm.gen_sound nt _ _ hn hs K hK) (nt.gen_wf _ hs.2) h

end Rel.Lang
