module

public import Rel.Lang.Plan

-- exposed: `#rel_compile`'s kernel reduces `Tm.lifts` on a read term
@[expose] public section

/-! The body of a family `fam fun i => t` as one term over the index (`Tm.famBody`): the lift of `t`'s plan, else of
    `t`. Its one premise is `Tm.lifts`, a test on `t`'s nodes, so a kernel that checks it runs neither `Tm.plan` nor
    `Tm.lift`; its meaning (`Tm.famBody_den`) cites `Tm.lift_den` and `Tm.plan_den`. -/

namespace Rel.Lang

mutual
/-- Whether `t` lifts to a family over `I` (`Tm.lift_isSome`): every open spine's row commutes with keying at its
    objects (`Tm.liftsRow`) or is `ran`, `dom`; any other node lifts with its parts. -/
def Tm.lifts (I : Obj) : {A B : Obj} → Tm A B → Bool
  | _, _, .top V => V.lifts I
  | _, _, .conv R | _, _, .lam R => R.lifts I
  | _, _, .mu _ _ _ b | _, _, .hylo _ _ b => b.lifts I
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S
  | _, _, .fold R S | _, _, .foldr R S | _, _, .nu _ R S => R.lifts I && S.lifts I
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.lifts I && S.lifts I && U.lifts I && V.lifts I
  | _, _, .arg (C := C) (D := D) f x => (Tm.arg f x).fv.isEmpty ||
      x.lifts I && ((Tm.liftRanDom I f (.zero : Tm I (.prod C D))).isSome || f.liftsRow I [(C, D)])
  | _, _, _ => true

/-- Whether a spine of a row, its later arguments at `ps`, runs at the keyed objects (`Tm.liftRow`). -/
def Tm.liftsRow (I : Obj) (ps : List (Obj × Obj)) : {A B : Obj} → Tm A B → Bool
  | A, B, .prim r => r.keyed I A B ps
  | _, _, .arg (C := C) (D := D) f x => f.liftsRow I ((C, D) :: ps) && x.lifts I
  | _, _, _ => false
end

variable {cd : CallDem}

/-- `Tm.liftRanDom` reads the row alone: whether it applies does not depend on the argument's family. -/
theorem Tm.liftRanDom_isSome (I : Obj) {A B C D : Obj} (f : Tm A B) (l l' : Tm I (.prod C D)) :
    (Tm.liftRanDom I f l).isSome = (Tm.liftRanDom I f l').isSome := by
  unfold Tm.liftRanDom; split
  · split
    · rfl
    · split <;> rfl
  · rfl

/-- A row's argument that lifts has a keyed argument. -/
theorem Tm.keyArg_some {I C D : Obj} {x : Tm C D} {l : Tm I (.prod C D)} (hl : x.lift cd I = some l)
    (hk : ∀ l, ∃ k, x.liftK cd I l = some k) : ∃ a, Tm.keyArg cd (x.lift cd I) (x.liftK cd I) = some a := by
  obtain ⟨k, hk⟩ := hk l
  rw [hl]; simp only [Tm.keyArg, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  split
  · exact ⟨_, by rw [hk]; rfl⟩
  · exact ⟨_, rfl⟩

/-- **`Tm.lifts` decides `Tm.lift`**: with it a term has a lift and a keyed form, and a row's spine a keyed spine. -/
theorem Tm.lifts_spec (I : Obj) {A B : Obj} (t : Tm A B) :
    (t.lifts I = true → (∃ l, t.lift cd I = some l) ∧ ∀ l, ∃ k, t.liftK cd I l = some k) ∧
    ∀ ps, t.liftsRow I ps = true → ∃ f, t.liftRow cd I ps = some f := by
  induction t with
  | prim r =>
    exact ⟨fun _ => ⟨⟨_, rfl⟩, fun l => by unfold Tm.liftK; split <;> exact ⟨_, rfl⟩⟩, fun ps h => by
      simp only [Tm.liftsRow] at h; exact ⟨_, by simp only [Tm.liftRow, h, if_true] <;> rfl⟩⟩
  | comp R S ihR ihS =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts, Bool.and_eq_true] at h
    obtain ⟨⟨R', hR⟩, kR⟩ := ihR.1 h.1; obtain ⟨⟨S', hS⟩, kS⟩ := ihS.1 h.2
    obtain ⟨KR, hKR⟩ := kR R'; obtain ⟨KS, hKS⟩ := kS S'
    refine ⟨⟨_, by simp only [Tm.lift, hR, hS, hKS, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩, fun l => ?_⟩
    unfold Tm.liftK; split
    · exact ⟨_, rfl⟩
    · exact ⟨_, by simp only [hR, hS, hKR, hKS, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩
  | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts, Bool.and_eq_true] at h
    obtain ⟨⟨R', hR⟩, kR⟩ := ihR.1 h.1; obtain ⟨⟨S', hS⟩, kS⟩ := ihS.1 h.2
    obtain ⟨KR, hKR⟩ := kR R'; obtain ⟨KS, hKS⟩ := kS S'
    refine ⟨?_, fun l => ?_⟩
    · simp only [Tm.lift, hR, hS, hKR, hKS, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)
    unfold Tm.liftK; split
    · exact ⟨_, rfl⟩
    · exact ⟨_, by simp only [hR, hS, hKR, hKS, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩
  | fold R S ihR ihS | foldr R S ihR ihS =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts, Bool.and_eq_true] at h
    obtain ⟨⟨R', hR⟩, -⟩ := ihR.1 h.1; obtain ⟨⟨S', hS⟩, kS⟩ := ihS.1 h.2
    obtain ⟨KS, hKS⟩ := kS S'
    refine ⟨⟨_, by simp only [Tm.lift, hR, hS, hKS, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩, fun l => ?_⟩
    unfold Tm.liftK; split
    · exact ⟨_, rfl⟩
    · exact ⟨_, by simp only [hR, hS, hKS, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩
  | nu _ R S ihR ihS =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts, Bool.and_eq_true] at h
    obtain ⟨⟨R', hR⟩, -⟩ := ihR.1 h.1; obtain ⟨⟨S', hS⟩, -⟩ := ihS.1 h.2
    exact ⟨⟨_, by simp only [Tm.lift, hR, hS, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩, fun l => by
      unfold Tm.liftK; split <;> exact ⟨_, rfl⟩⟩
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨⟨R', hR⟩, -⟩ := ihR.1 h1; obtain ⟨⟨S', hS⟩, -⟩ := ihS.1 h2
    obtain ⟨⟨U', hU⟩, -⟩ := ihU.1 h3; obtain ⟨⟨V', hV⟩, -⟩ := ihV.1 h4
    exact ⟨⟨_, by simp only [Tm.lift, hR, hS, hU, hV, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩, fun l => by
      unfold Tm.liftK; split <;> exact ⟨_, rfl⟩⟩
  | conv R ih | hylo _ _ R ih =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts] at h
    obtain ⟨⟨R', hR⟩, -⟩ := ih.1 h
    exact ⟨⟨_, by simp only [Tm.lift, hR, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩, fun l => by
      unfold Tm.liftK; split <;> exact ⟨_, rfl⟩⟩
  | top R ih | lam R ih =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts] at h
    obtain ⟨⟨R', hR⟩, kR⟩ := ih.1 h
    obtain ⟨KR, hKR⟩ := kR R'
    refine ⟨⟨_, by simp only [Tm.lift, hR, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩, fun l => ?_⟩
    unfold Tm.liftK; split
    · exact ⟨_, rfl⟩
    · exact ⟨_, by simp only [hR, hKR, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩
  | mu _ _ _ R ih =>
    refine ⟨fun h => ?_, fun _ h => by simp [Tm.liftsRow] at h⟩
    simp only [Tm.lifts] at h
    obtain ⟨⟨R', hR⟩, -⟩ := ih.1 h
    refine ⟨⟨_, by simp only [Tm.lift, hR, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩, fun l => ?_⟩
    unfold Tm.liftK; split
    · exact ⟨_, rfl⟩
    · dsimp only; split <;> exact ⟨_, rfl⟩
  | arg f x ihf ihx =>
    refine ⟨fun h => ⟨?_, fun l => ?_⟩, fun ps h => ?_⟩
    · simp only [Tm.lifts, Bool.or_eq_true, Bool.and_eq_true] at h
      rw [Tm.lift]; split
      · exact ⟨_, rfl⟩
      · next hc =>
        obtain ⟨hx, hf⟩ := h.resolve_left hc
        obtain ⟨⟨x', hl⟩, kx⟩ := ihx.1 hx
        obtain ⟨a, ha⟩ := Tm.keyArg_some hl kx
        simp only [ha]; simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        split
        · exact ⟨_, rfl⟩
        · next hn =>
          rcases hf with hf | hf
          · rw [Tm.liftRanDom_isSome I f _ x', hn] at hf; cases hf
          · obtain ⟨f', hf'⟩ := ihf.2 _ hf; exact ⟨_, by rw [hf']; rfl⟩
    · unfold Tm.liftK; split
      · exact ⟨_, rfl⟩
      · dsimp only; split
        · exact ⟨_, rfl⟩
        · split
          · exact ⟨_, rfl⟩
          · split <;> exact ⟨_, rfl⟩
    · simp only [Tm.liftsRow, Bool.and_eq_true] at h
      obtain ⟨⟨x', hl⟩, kx⟩ := ihx.1 h.2
      obtain ⟨a, ha⟩ := Tm.keyArg_some hl kx
      obtain ⟨f', hf⟩ := ihf.2 _ h.1
      exact ⟨_, by simp only [Tm.liftRow, hf, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;> rfl⟩
  | _ =>
    exact ⟨fun _ => ⟨⟨_, rfl⟩, fun l => by unfold Tm.liftK; split <;> exact ⟨_, rfl⟩⟩, fun _ h => by simp [Tm.liftsRow] at h⟩

/-- `t` with the calls a universe is built of (`U × V = ⟨π₁ U, π₂ V⟩`) read in `D` (`Tm.expand`). -/
def Tm.uniIn (D : Defs) : {X Y : Obj} → Tm X Y → Tm X Y
  | _, _, .pair P Q => .pair (P.uniIn D) (Q.uniIn D)
  | _, _, .comp P Q => .comp (P.uniIn D) (Q.uniIn D)
  | _, _, .call c cv os => Tm.expand D (.call c cv os)
  | _, _, t => t

theorem Tm.uniIn_den (ρ : Val) {D : Defs} (hD : Callee.Tab ρ.δ D) {X Y : Obj} (t : Tm X Y) :
    (t.uniIn D).den ρ = t.den ρ := by
  induction t with
  | pair P Q ihP ihQ | comp P Q ihP ihQ => simp only [Tm.uniIn, Tm.den, ihP, ihQ]
  | call c cv os => simp only [Tm.uniIn, Tm.expand, Tm.unfold_den ρ hD]
  | _ => rfl

/-- `t` is a universe as the plan reads one (`Tm.uniRun`), built of `uni`, `π₁`, `π₂`, so `Tm.WF` (`Tm.uniOnly_WF`). -/
def Tm.uniOnly : {A B : Obj} → Tm A B → Bool
  | _, _, .pair P Q | _, _, .comp P Q => P.uniOnly && Q.uniOnly
  | _, _, .uni _ | _, _, .outl | _, _, .outr => true
  | _, _, _ => false

theorem Tm.uniOnly_WF {A B : Obj} (t : Tm A B) (h : t.uniOnly = true) : t.WF := by
  induction t with
  | pair P Q ihP ihQ | comp P Q ihP ihQ => simp only [Tm.uniOnly, Bool.and_eq_true] at h; exact ⟨ihP h.1, ihQ h.2⟩
  | uni _ | outl | outr => trivial
  | _ => cases h

def Tm.isUniRun {A B : Obj} (t : Tm A B) : Bool :=
  t.uniOnly && if h : A = B then (h ▸ t : Tm B B).uniRun.isSome else false

/-- The entries of `D` that are universes, each read against those after it. -/
def Defs.unis : Defs → Defs
  | [] => []
  | e :: D => let U := Defs.unis D; let b := e.t.uniIn U
    if b.isUniRun = true then ⟨e.c, e.os, e.ks, e.A, e.B, b⟩ :: U else U

/-- The universes of a table are `WF` and `δ` reads them wherever it reads the table. -/
theorem Defs.unis_den {δ : Callee} : ∀ {D : Defs}, (Defs.unis D).WF ∧ (Callee.Tab δ D → Callee.Tab δ (Defs.unis D))
  | [] => ⟨nofun, fun _ => nofun⟩
  | e :: D => by
    obtain ⟨hW, hT⟩ := Defs.unis_den (δ := δ) (D := D)
    have tl (hD : Callee.Tab δ (e :: D)) := hT fun e' h => hD e' (List.mem_cons_of_mem _ h)
    simp only [Defs.unis]; split
    · next h =>
      refine ⟨fun e' h' => ?_, fun hD e' h' => ?_⟩ <;> rcases List.mem_cons.1 h' with rfl | h'
      · exact Tm.uniOnly_WF _ (Bool.and_eq_true .. ▸ h).1
      · exact hW e' h'
      · intro ss
        exact (hD e List.mem_cons_self ss).trans (Tm.uniIn_den ⟨(Val.args e.ks ss).v, δ⟩ (tl hD) e.t).symm
      · exact tl hD e' h'
    · exact ⟨hW, tl⟩

/-- A table of one more call: its entry, its callee's table, the rest. -/
theorem Callee.Tab.call {δ : Callee} {e : Entry} {sub D : Defs} (h : Callee.Has δ e ∧ Callee.Tab δ sub) (hD : Callee.Tab δ D) :
    Callee.Tab δ (e :: (sub ++ D)) := fun e' h' => by
  rcases List.mem_cons.1 h' with rfl | h'
  · exact h.1
  · exact (List.mem_append.1 h').elim (h.2 e') (hD e')

/-- `t` planned as a family's body, `T` the table of the calls it reads: of their bodies only the universes are put in
    for the call (`Defs.unis`), since a universe framing a division is what the plan cuts it to (`Tm.cutComp`); every
    other call stays a node, its demand read in `T`. -/
def Tm.famPlan (T : Defs) {A B : Obj} (t : Tm A B) : Tm A B :=
  ((t.planAt T.unis T.dem false).tests T.dem).closeOne T.dem

theorem Tm.famPlan_WF {T : Defs} {A B : Obj} (t : Tm A B) (ht : t.WF) : (t.famPlan T).WF :=
  Tm.closeOne_WF _ (Tm.tests_den _ (t.planAt_WF (Defs.unis_den (δ := Callee.none)).1 ht false)).2

theorem Tm.famPlan_den {T : Defs} {A B : Obj} (t : Tm A B) (ht : t.WF) (ρ : Val) (hl : Callee.Tab ρ.δ T) :
    (t.famPlan T).den ρ = t.den ρ :=
  have hU := Defs.unis_den (δ := ρ.δ) (D := T)
  ((Tm.closeOne_den ρ _).trans ((Tm.tests_den _ (t.planAt_WF hU.1 ht false)).1 ρ)).trans
    (t.planAt_den hU.1 ht false ρ (hU.2 hl)).1

/-- **The body of `fam fun i => t`**, `T` the table of the calls `t` reads: the lift of `t` planned (`Tm.famPlan`: a
    rewrite reading neighbours, a division cut to its universes, sees them unlifted), else `t`'s own lift. `h` holds by
    `t.lifts` wherever `t` itself lifts, so its check runs no plan. -/
def Tm.famBody (T : Defs) (I : Obj) {A B : Obj} (t : Tm A B)
    (h : (t.lifts I || (t.famPlan T).lifts I) = true) : Tm I (.prod A B) :=
  match hp : (t.famPlan T).lift T.dem I with
  | some l => l
  | none => (t.lift T.dem I).get (by
      rcases Bool.or_eq_true .. ▸ h with h | h
      · obtain ⟨l, hl⟩ := ((Tm.lifts_spec I t).1 h).1; rw [hl]; rfl
      · obtain ⟨l, hl⟩ := ((Tm.lifts_spec (cd := T.dem) I (t.famPlan T)).1 h).1; rw [hl] at hp; cases hp)

/-- `Tm.famBody` is the lift of `t` or of its plan. -/
theorem Tm.famBody_eq {T : Defs} {I : Obj} {A B : Obj} {t : Tm A B} (h : (t.lifts I || (t.famPlan T).lifts I) = true) :
    (t.famPlan T).lift T.dem I = some (t.famBody T I h) ∨ t.lift T.dem I = some (t.famBody T I h) := by
  unfold Tm.famBody; split
  · next hp => exact .inl hp
  · exact .inr (Option.some_get _).symm

/-- **A family's body means the family of `t`'s meanings at the fibres**, wherever `t` is `WF` and `ρ` reads `T`. -/
theorem Tm.famBody_den (T : Defs) (I : Obj) {A B : Obj} (t : Tm A B) (ht : t.WF)
    (h : (t.lifts I || (t.famPlan T).lifts I) = true) (ρ : Val) (hl : Callee.Tab ρ.δ T) :
    (t.famBody T I h).den ρ = fun i p => t.den (ρ.fib I i) p.1 p.2 := by
  rcases Tm.famBody_eq h with e | e
  · rw [Tm.lift_den ρ _ e]; funext i p; rw [Tm.famPlan_den t ht (ρ.fib I i) hl]
  · exact Tm.lift_den ρ _ e

/-- A family's body is `WF` where `t` is. -/
theorem Tm.famBody_WF (T : Defs) (I : Obj) {A B : Obj} (t : Tm A B) (ht : t.WF)
    (h : (t.lifts I || (t.famPlan T).lifts I) = true) : (t.famBody T I h).WF := by
  rcases Tm.famBody_eq h with e | e
  · exact Tm.lift_WF I _ (t.famPlan_WF ht) e
  · exact Tm.lift_WF I _ ht e

end Rel.Lang
