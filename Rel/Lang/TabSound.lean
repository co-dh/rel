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

/-- The entries that are no slot, each body with the slots `m` reads put back. -/
def Defs.unslotBy (m : Calls fun A B => Option (Tm A B)) : Defs → Defs
  | [] => []
  | ⟨c, os, ks, A, B, t⟩ :: ds => if c.slot?.isNone then ⟨c, os, ks, A, B, t.unslot m false⟩ :: Defs.unslotBy m ds else Defs.unslotBy m ds

/-- The definitions' entries of a numbered table, each slot put back in the bodies that read it. -/
def Defs.unslot (D : Defs) : Defs := D.unslotBy (Defs.slots D)

/-- **Numbering changes no meaning**: where `δ` reads the numbered table entry by entry, it reads it so with its slots
    put back. -/
theorem Defs.unslot_tab {δ : Callee} {D : Defs} (hD : Callee.Tab δ D) : Callee.Tab δ D.unslot := by
  suffices h : ∀ {E : Defs}, Callee.Tab δ E → Callee.Tab δ (E.unslotBy (Defs.slots D)) from h hD
  intro E hE
  induction E with
  | nil => exact hE
  | cons e ds ih =>
    obtain ⟨he, hds⟩ := List.forall_mem_cons.1 hE
    simp only [Defs.unslotBy]; split
    · exact List.forall_mem_cons.2 ⟨fun ss => (he ss).trans
        (e.t.unslot_den (Defs.slots_den hD) false ⟨(Val.args e.ks ss).v, δ⟩ rfl).1.symm, ih hds⟩
    · exact ih hds

/-- Each body that is a call of a derived entry (`Entry.cut`) as that entry's body with the arguments put back,
    oldest entry first: a derived entry is older than its caller and undone before it, so every round of the cut is. -/
def Defs.unpart : Defs → Defs
  | [] => []
  | ⟨c, os, ks, A, B, t⟩ :: ds => let ds' := Defs.unpart ds
    ⟨c, os, ks, A, B, t.unfold (ds'.filter (·.c.part?.isSome)) fun _ {_ _} _ _ => true⟩ :: ds'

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

/-- `R ≫ S` with the chain `R` nested right onto `S`. -/
def Tm.compR : {A B C : Obj} → Tm A B → Tm B C → Tm A C
  | _, _, _, .comp R S, T => R.compR (S.compR T)
  | _, _, _, R, T => .comp R T

theorem Tm.compR_den (ρ : Val) {A B C : Obj} (R : Tm A B) (T : Tm B C) :
    (R.compR T).den ρ = (Tm.comp R T).den ρ := by
  induction R with
  | comp R S ihR ihS => simp only [Tm.compR, ihR, ihS, Tm.den, Relation.comp_assoc]
  | _ => simp only [Tm.compR]

/-- `t` with every chain nested right: two bracketings of one composition (`Tm.Assoc`) are one term, as
    `Code.sharePre` nests a shared run of first factors left. -/
def Tm.nestR : {A B : Obj} → Tm A B → Tm A B
  | _, _, .comp R S => R.nestR.compR S.nestR
  | _, _, .conv R => .conv R.nestR
  | _, _, .arg f x => .arg f.nestR x.nestR
  | _, _, .top V => .top V.nestR
  | _, _, .meet R S => .meet R.nestR S.nestR
  | _, _, .join R S => .join R.nestR S.nestR
  | _, _, .diff R S => .diff R.nestR S.nestR
  | _, _, .pair R S => .pair R.nestR S.nestR
  | _, _, .ldiv R S U V => .ldiv R.nestR S.nestR U.nestR V.nestR
  | _, _, .rdiv R S U V => .rdiv R.nestR S.nestR U.nestR V.nestR
  | _, _, .lam R => .lam R.nestR
  | _, _, .foldr e S => .foldr e.nestR S.nestR
  | _, _, .fold e S => .fold e.nestR S.nestR
  | _, _, .nu k S b => .nu k S.nestR b.nestR
  | _, _, .mu k w n b => .mu k w n b.nestR
  | _, _, .hylo k w b => .hylo k w b.nestR
  | _, _, .call c cv os => .call c cv os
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

/-- A chain heads no spine, so `argDen` reads neither bracketing of one (`𝟘`). -/
theorem Tm.compR_argDen (ρ : Val) {A B C : Obj} (R : Tm A B) (T : Tm B C)
    (ss : List ((C D : Obj) × _root_.Rel C.El D.El)) :
    (R.compR T).argDen ρ ss = (Tm.comp R T).argDen ρ ss := by
  induction R with
  | comp R S ihR ihS => simp only [Tm.compR, ihR, Tm.argDen]
  | _ => simp only [Tm.compR]

theorem Tm.nestR_den {A B : Obj} (t : Tm A B) :
    ∀ ρ : Val, t.nestR.den ρ = t.den ρ ∧ ∀ ss, t.nestR.argDen ρ ss = t.argDen ρ ss := by
  induction t with
  | comp R S ihR ihS =>
    intro ρ
    exact ⟨by simp only [Tm.nestR, Tm.compR_den, Tm.den, (ihR ρ).1, (ihS ρ).1],
      fun ss => by simp only [Tm.nestR, Tm.compR_argDen, Tm.argDen]⟩
  | conv R ih =>
    intro ρ
    exact ⟨by simp only [Tm.nestR, Tm.den, (ih ρ).1], fun ss => by simp only [Tm.nestR, Tm.argDen, (ih ρ).2]⟩
  | arg f x ihf ihx =>
    intro ρ
    exact ⟨by simp only [Tm.nestR, Tm.den, (ihx ρ).1, (ihf ρ).2],
      fun ss => by simp only [Tm.nestR, Tm.argDen, (ihx ρ).1, (ihf ρ).2]⟩
  | top V ih | lam V ih => intro ρ; exact ⟨by simp only [Tm.nestR, Tm.den, (ih ρ).1], fun _ => by simp only [Tm.nestR, Tm.argDen]⟩
  | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS | foldr R S ihR ihS | fold R S ihR ihS =>
    intro ρ; exact ⟨by simp only [Tm.nestR, Tm.den, (ihR ρ).1, (ihS ρ).1], fun _ => by simp only [Tm.nestR, Tm.argDen]⟩
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    intro ρ
    exact ⟨by simp only [Tm.nestR, Tm.den, (ihR ρ).1, (ihS ρ).1, (ihU ρ).1, (ihV ρ).1],
      fun _ => by simp only [Tm.nestR, Tm.argDen]⟩
  | nu k S b ihS ihb =>
    intro ρ
    exact ⟨by simp only [Tm.nestR, Tm.den, (ihS ρ).1, fun X => (ihb (ρ.bind k X)).1],
      fun _ => by simp only [Tm.nestR, Tm.argDen]⟩
  | mu k w n b ih | hylo k w b ih =>
    intro ρ; exact ⟨by simp only [Tm.nestR, Tm.den, fun X => (ih (ρ.bind k X)).1], fun _ => by simp only [Tm.nestR, Tm.argDen]⟩
  | _ => intro ρ; exact ⟨by simp only [Tm.nestR], fun _ => by simp only [Tm.nestR]⟩

/-- Each body's chains nested right (`Tm.nestR`). -/
def Defs.nestR : Defs → Defs
  | [] => []
  | ⟨c, os, ks, A, B, t⟩ :: ds => ⟨c, os, ks, A, B, t.nestR⟩ :: Defs.nestR ds

theorem Defs.nestR_tab {δ : Callee} : ∀ {D : Defs}, Callee.Tab δ D.nestR ↔ Callee.Tab δ D
  | [] => Iff.rfl
  | e :: ds => by
    simp only [Defs.nestR, Callee.Tab, List.forall_mem_cons]
    exact and_congr (forall_congr' fun ss => by simp only [Callee.Has, (e.t.nestR_den _).1]) Defs.nestR_tab

/-- **The table a program emits means its source table**: `N` the emitted table (`Defs.wf`: each key once, each body's
    calls among the entries after it), `S` the source's, whose bodies are `Tm.WF`, `h` that `N` with its slots and cut
    parts put back is `S` planned, up to bracketing. `N`'s own meaning then reads `S` and the planned `S` entry by
    entry, the premises of each `d.den`. -/
theorem Defs.emit_tab {N S : Defs} (hN : Defs.wf N = true) (hS : S.WF) (h : N.unnumber.nestR = (S.planAt.tests cd).nestR) :
    Callee.Tab (Defs.den N) S.planAt ∧ Callee.Tab (Defs.den N) S :=
  have hU : Callee.Tab (Defs.den N) N.unnumber := fun e he =>
    Defs.unpart_tab (Defs.unslot_tab (Defs.den_get hN)) e (List.mem_filter.1 he).1
  have hT := (Defs.tests_tab (Defs.planAt_WF hS)).1 (Defs.nestR_tab.1 (h ▸ Defs.nestR_tab.2 hU))
  ⟨hT, (Defs.planAt_tab hS).1 hT⟩

-- the comparison `Defs.read` is stated with: core's on names does not reduce in an importing module (`nameEq`)
attribute [local instance 10000] instDecidableEqName_rel

/-! `cbv` reads a table entry by entry by these: `Defs.dem` and `Defs.slots` unfold to a list of held values applied to
the key, and where that list rewrites, `cbv` types the application by `Calls` not unfolded and keeps a loose variable. -/

@[cbv_eval] theorem Defs.dem_nil (c : Lean.Name) (os : List Obj) (A B : Obj) (bs : List Bool) (lz : Bool) :
    Defs.dem [] c os A B bs lz = false := rfl

theorem Defs.dem_cons (e : Entry) (ds : Defs) (c : Lean.Name) (os : List Obj) (A B : Obj) (bs : List Bool) (lz : Bool) :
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

theorem Defs.slots_cons (e : Entry) (ds : Defs) (c : Lean.Name) (os : List Obj) (A B : Obj) :
    Defs.slots (e :: ds) c os A B =
      if h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B then
        h.2.2.1 ▸ h.2.2.2 ▸ if e.c.slot?.isSome && e.ks.isEmpty && e.t.fv.isEmpty then some (e.t.unslot (Defs.slots ds) false) else none
      else Defs.slots ds c os A B := by
  rw [Defs.slots, Defs.read_cons]
  by_cases h : e.c = c ∧ e.os = os ∧ e.A = A ∧ e.B = B
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp only [and_self, dif_pos]; rfl
  · simp only [dif_neg h]; rfl

/-! At a literal entry, so that its objects are values and no projection: an equation whose term names an object twice
(`uni`, `id`) matches only there. A hit is its own equation: no name compared and no cast on the body. -/

@[cbv_eval] theorem Defs.dem_miss (c' c : Lean.Name) (os' os : List Obj) (ks : List Nat) (A' B' A B : Obj) (t : Tm A' B')
    (ds : Defs) (bs : List Bool) (lz : Bool) : Defs.dem (⟨c', os', ks, A', B', t⟩ :: ds) c os A B bs lz =
      if c' = c ∧ os' = os ∧ A' = A ∧ B' = B then t.dem (Dem.args (Defs.dem ds) ks bs) [] lz
      else Defs.dem ds c os A B bs lz := Defs.dem_cons ..

@[cbv_eval] theorem Defs.dem_hit (c : Lean.Name) (os : List Obj) (ks : List Nat) (A B : Obj) (t : Tm A B) (ds : Defs)
    (bs : List Bool) (lz : Bool) :
    Defs.dem (⟨c, os, ks, A, B, t⟩ :: ds) c os A B bs lz = t.dem (Dem.args (Defs.dem ds) ks bs) [] lz := by
  rw [Defs.dem_cons, if_pos ⟨rfl, rfl, rfl, rfl⟩]

@[cbv_eval] theorem Defs.slots_miss (c' c : Lean.Name) (os' os : List Obj) (ks : List Nat) (A' B' A B : Obj)
    (t : Tm A' B') (ds : Defs) : Defs.slots (⟨c', os', ks, A', B', t⟩ :: ds) c os A B =
      if h : c' = c ∧ os' = os ∧ A' = A ∧ B' = B then
        h.2.2.1 ▸ h.2.2.2 ▸ if c'.slot?.isSome && ks.isEmpty && t.fv.isEmpty then some (t.unslot (Defs.slots ds) false) else none
      else Defs.slots ds c os A B := Defs.slots_cons ..

@[cbv_eval] theorem Defs.slots_hit (c : Lean.Name) (os : List Obj) (ks : List Nat) (A B : Obj) (t : Tm A B) (ds : Defs) :
    Defs.slots (⟨c, os, ks, A, B, t⟩ :: ds) c os A B =
      if c.slot?.isSome && ks.isEmpty && t.fv.isEmpty then some (t.unslot (Defs.slots ds) false) else none := by
  rw [Defs.slots_cons, dif_pos ⟨rfl, rfl, rfl, rfl⟩]

@[cbv_eval] theorem Defs.find?_miss (c' c : Lean.Name) (os' os : List Obj) (ks : List Nat) (A' B' A B : Obj)
    (t : Tm A' B') (ds : Defs) : Defs.find? (⟨c', os', ks, A', B', t⟩ :: ds) c os A B =
      if h : c' = c ∧ os' = os ∧ A' = A ∧ B' = B then some (ks, h.2.2.1 ▸ h.2.2.2 ▸ t, ds)
      else Defs.find? ds c os A B := by rw [Defs.find?]

@[cbv_eval] theorem Defs.find?_hit (c : Lean.Name) (os : List Obj) (ks : List Nat) (A B : Obj) (t : Tm A B) (ds : Defs) :
    Defs.find? (⟨c, os, ks, A, B, t⟩ :: ds) c os A B = some (ks, t, ds) := by
  rw [Defs.find?, dif_pos ⟨rfl, rfl, rfl, rfl⟩]

@[cbv_eval] theorem Defs.planAt_cons (c : Lean.Name) (os : List Obj) (ks : List Nat) (A B : Obj) (t : Tm A B) (ds : Defs) :
    Defs.planAt (⟨c, os, ks, A, B, t⟩ :: ds) = (fun ds' : Defs =>
      ⟨c, os, ks, A, B, ((t.planOpen ds').openDiv ds').closeOne ds'.dem⟩ :: ds') ds.planAt := by rw [Defs.planAt]

/-- One entry planned against the value `V` of the entries after it: a table's plan entry by entry, each its own lemma. -/
theorem Defs.planAt_step (c : Lean.Name) (os : List Obj) (ks : List Nat) (A B : Obj) (t : Tm A B) (ds V : Defs) (b : Tm A B)
    (h : ds.planAt = V) (hb : ((t.planOpen V).openDiv V).closeOne V.dem = b) :
    Defs.planAt (⟨c, os, ks, A, B, t⟩ :: ds) = ⟨c, os, ks, A, B, b⟩ :: V := by subst h hb; rw [Defs.planAt]

@[cbv_eval] theorem Defs.tests_cons (cd : CallDem) (c : Lean.Name) (os : List Obj) (ks : List Nat) (A B : Obj)
    (t : Tm A B) (ds : Defs) : Defs.tests cd (⟨c, os, ks, A, B, t⟩ :: ds) = ⟨c, os, ks, A, B, t.tests cd⟩ :: ds.tests cd := by
  rw [Defs.tests, List.map_cons]; rfl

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

open Lean Meta Sym.Simp Tactic.Cbv in
/-- A match on values reduced by its constructors. `cbv` first asks for the match's equations, which Lean names per
    module, so every importer generates them (seconds), and which it cannot look up at an indexed type anyway: their
    implicit objects are marked inaccessible, a mark the lookup reads as another term. -/
meta def reduceMatch : Simproc := fun e => do
  let some f := e.getAppFn.constName? | return .rfl
  let some i ← getMatcherInfo? f | return .rfl
  if i.numDiscrs == 0 then return .rfl
  ((simpAppArgRange · (i.numParams + 1) (i.numParams + 1 + i.numDiscrs)) >> reduceRecMatcher) e

cbv_simproc ↓ reduceMatches (_) := reduceMatch

/-- `Tm.unfold`, its capture test a `Bool`: `cbv` evaluates nothing under the `∀` its body states the test with, and runs
    its decision by `whnf`, which computes `b.bv` again for each variable. -/
@[cbv_eval] theorem Tm.unfold_eval (D : Defs) (ok : List Nat → {A B : Obj} → Tm A B → List ((C D : Obj) × Tm C D) → Bool)
    {A B : Obj} (t : Tm A B) : t.unfold D ok = match t.spine with
      | (.call c _ os, xs) => match D.find? c os A B with
        | some (ks, b, _) => if (ks.length == xs.length && ok ks b xs && xs.all fun y => y.2.2.fv.all fun i => !b.bv.contains i) = true
            then b.subst (Subst.args ks xs) false else t
        | none => t
      | _ => t := by
  have h (ks : List Nat) {A B : Obj} (b : Tm A B) (xs : List ((C D : Obj) × Tm C D)) :
      (ks.length = xs.length ∧ ok ks b xs ∧ ∀ y ∈ xs, ∀ i ∈ y.2.2.fv, i ∉ b.bv) =
        ((ks.length == xs.length && ok ks b xs && xs.all fun y => y.2.2.fv.all fun i => !b.bv.contains i) = true) := by
    simp [and_assoc]
  unfold Tm.unfold
  obtain ⟨u, xs⟩ := t.spine
  cases u <;> try rfl
  next c _ os =>
    dsimp only
    cases D.find? c os A B with
    | none => rfl
    | some k => exact if_congr (h ..).to_iff rfl rfl

open Lean Meta Sym.Simp in
/-- `(f a).1` with `a` evaluated, for an `f` that returns a term with its evidence about `a` (`Tm.closeProd`): the
    evidence's type names `a`, so `cbv`, which rewrites no argument a type names, would match on `a` unevaluated. The
    term's own type does not name `a`. -/
meta def fstArgs : Simproc := fun e => do
  let .app _ c := e | return .rfl
  let f := c.getAppFn
  let as := c.getAppArgs
  let rec named (β : Lean.Expr) (k : Nat := 0) : Bool := match β with
    | .forallE _ α β _ => α.hasLooseBVar k || named β (k + 1)
    | _ => false
  let mut ty ← inferType f
  for (a, i) in as.zipIdx do
    let .forallE n α β _ ← whnfD ty | return .rfl
    ty := β.instantiate1 a
    -- an argument a later one's type names (an object) stays
    if α.isSort || (← isProp α) || named β then continue
    let .step a' h .. ← simp a | continue
    let g ← withLocalDeclD n α fun x => do mkLambdaFVars #[x] (← mkAppM ``PSigma.fst #[mkAppN f (as.setIfInBounds i x)])
    return .step (← Sym.shareCommon (g.beta #[a'])) (← mkCongrArg g h)
  return .rfl

cbv_simproc ↓ fstArg (PSigma.fst _) := fstArgs

open Lean Meta Sym.Simp in
/-- A numeral of `USize` as the emitter prints it. -/
meta def usizeLit : Simproc := fun e => do
  let (``OfNat.ofNat, #[_, n, _]) := e.getAppFnArgs | return .rfl
  let e' ← Sym.shareCommon (mkApp (mkConst ``USize.ofNat) n)
  return .step e' (← mkEqRefl e')

cbv_simproc ↓ usizeLits ((OfNat.ofNat _ : USize)) := usizeLit

-- the equation lemmas `cbv` rewrites the planner by, generated here once: an importer would generate them per module
open Lean Meta in
run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``Defs.planAt, ``Defs.tests, ``Defs.dem, ``Defs.unnumber, ``Defs.nestR, ``Defs.slots, ``Tm.unslot, ``Tm.plan]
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
