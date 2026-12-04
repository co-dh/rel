module

public import Rel.Lang.PlanSpecFix
public import Rel.Lang.PlanSpecLit
public import Rel.Lang.GenKFix
public import Rel.Lang.GenKFold
public import Rel.Lang.PlanSpecPackB
public import Rel.Lang.PlanSpecNone
public import Rel.Lang.PlanSpecBlocks
public import Rel.Run.Lang.TmGen
public import Rel.Lang.PlanSpecUnion
public import Rel.Lang.Den
public import Rel.RepSetOps
public import Rel.Lang.PlanSpecDiv
public import Rel.Lang.PlanSpecLdivSel
public import Rel.Lang.PlanSpecInj
public import Rel.Lang.PlanSpecLam
public import Rel.RepBits
public import Rel.RepTabDiv
public import Rel.RepTabComp
public import Rel.RepWF
public import Rel.RepStruct
public import Rel.Lang.GenSound

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # The native plan of a term builds a table of its meaning (PLAN-THM-E14)

`tabB σ D t` is the plan's table of `t` in the context `D`. `NodeSound t` states it against `t.den`, the one
specification `Tm.gen_sound` states the code against too: the plan's tables and the code's differ off the pairs `D`
admits in both directions (`memo` forces a child at `{}`, `GenK.diff` cuts to `K`, `muLin` against `Tab.mu`), so
neither implementation is the other's reference. Like `gen_sound`, a table represents the meaning on the pairs `K`
admits (`Rel.Reps` at `K`).

Each arm reasons from a successful table run, inverting it to obtain the operand and kernel results it used.
The kernel facts required by the `*_builds` lemmas (`CatOff`, `UnionPre`, ...) are supplied separately. -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel
open scoped Rel.Core.Rel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- The registers `rs` hold, at the side `d` of a plan context, the values `k` a `Known` has of that side. -/
def SideHolds (A : Obj) (rs : Array Val) : Option (Nat × Cols) → Option ((n : USize) × Vals A n) → Prop
  | none, none => True
  | some (i, X), some ⟨n, x⟩ => rs[i]? = some (.size n) ∧ ColsOf A X ∧ (Cols.regs X).mapM (fun j => rs[j]?) = some x.regVals
  | _, _ => False

/-- The plan context `D` is the code context `K` in the registers `rs`: each known side's count and columns, and the
    pairs a meet hands down. -/
def DomHolds {A B : Obj} (D : Dom) (K : Known A B) (rs : Array Val) : Prop :=
  SideHolds A rs D.dom K.dom ∧ SideHolds B rs D.ran K.ran ∧ match D.pairs, K.pairs with
    | none, none => True
    | some T, some p => ColsOf A T.key ∧ ColsOf B T.val ∧ TabHolds T p rs
    | _, _ => False

theorem SideHolds.mono {A : Obj} {rs R : Array Val} (m : Extends rs R) :
    ∀ {d : Option (Nat × Cols)} {k : Option ((n : USize) × Vals A n)}, SideHolds A rs d k → SideHolds A R d k
  | none, none, _ => trivial
  | some _, some _, ⟨h1, h2, h3⟩ => ⟨m h1, h2, mapM_extends m h3⟩
  | some _, none, h => h.elim
  | none, some _, h => h.elim

theorem DomHolds.mono {A B : Obj} {D : Dom} {K : Known A B} {rs R : Array Val} (m : Extends rs R)
    (h : DomHolds D K rs) : DomHolds D K R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.mono m, h2.mono m, ?_⟩
  revert h3
  cases D.pairs <;> cases K.pairs <;> first | exact id | exact fun ⟨a, b, c⟩ => ⟨a, b, mapM_extends m c⟩

/-- Which of its sides and pairs a context knows: all `nodeB` reads of `D` before it builds (`known`, `D.dom <|> D.ran`),
    and what `DomHolds` makes a plan context share with the `Known` it holds. -/
abbrev Shape := Bool × Bool × Bool

def Dom.shape (D : Dom) : Shape := (D.dom.isSome, D.ran.isSome, D.pairs.isSome)

def _root_.Rel.Known.shape {A B : Obj} (K : Known A B) : Shape := (K.dom.isSome, K.ran.isSome, K.pairs.isSome)

theorem DomHolds.shape {A B : Obj} {D : Dom} {K : Known A B} {rs : Array Val} (h : DomHolds D K rs) :
    D.shape = K.shape := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Dom.shape, Rel.Known.shape, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · revert h1; cases D.dom <;> cases K.dom <;> simp [SideHolds]
  · revert h2; cases D.ran <;> cases K.ran <;> simp [SideHolds]
  · revert h3; cases D.pairs <;> cases K.pairs <;> simp

/-- The program's slot table: the objects and the body of the closed part each global slot `k` computes. -/
abbrev Slots := Nat → Option Res

/-- **Every shared call of `t` agrees with the slot table `Γ`**: a `.call [] c _ _ b` whose `c.slot?` is `k` has
    `Γ k = ⟨A, B, b⟩`, so every use of global `k` is of one closed part. Structural, as `Tm.fv`, so each arm unfolds it;
    a call's body is entered (its closed build runs the slots inside it). -/
def _root_.Rel.Lang.Tm.SlotsOk (Γ : Slots) : {A B : Obj} → Tm A B → Prop
  | A, B, .call ks c _ _ b => (ks = [] → ∀ k, c.slot? = some k → Γ k = some ⟨A, B, b⟩) ∧ b.SlotsOk Γ
  | _, _, .top R | _, _, .conv R | _, _, .lam R | _, _, .mu _ _ _ R | _, _, .hylo _ _ R => R.SlotsOk Γ
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S
  | _, _, .foldr R S | _, _, .fold R S | _, _, .arg R S | _, _, .nu _ R S => R.SlotsOk Γ ∧ S.SlotsOk Γ
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.SlotsOk Γ ∧ S.SlotsOk Γ ∧ U.SlotsOk Γ ∧ V.SlotsOk Γ
  -- every leaf listed: a wildcard makes the equation lemmas of this 40-constructor family slow to build
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr
  | _, _, .mem | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ | _, _, .var .. => True

/-- **The states a build passes**: functions appended, or slot `k` (empty before) filled by the closed build
    (`closedB`) of `Γ k`'s body run from an earlier such state, or marked with that build's failure. The run is
    recorded, not a table function, so a later use reads the global's registers off the run that wrote them; its
    `GExt` is recorded so `erase` needs no `Grows` of every slot. -/
inductive Slots.Ok (Γ : Slots) : Array Fun × Array Fun → Prop
  | nil (F : Array Fun) : Slots.Ok Γ (F, #[])
  | funs {F G : Array Fun} (a : Array Fun) : Slots.Ok Γ (F, G) → Slots.Ok Γ (F ++ a, G)
  | built {fg0 fg1 : Array Fun × Array Fun} {k n : Nat} {A B : Obj} {b : Tm A B} {shape : TabB} {rs : List Nat}
      {body : Array Instr} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre} :
      Slots.Ok Γ fg0 → Slots.Ok Γ fg1 → Ordered fg0.1 → Γ k = some ⟨A, B, b⟩ → (shapeB A B).run st = .ok (shape, st') →
      (closedB k shape (tabB [] {} b)).run (#[], 0, fg0.1, fg0.2, fun _ => Pure.pure none) =
        .ok (rs, body, n, fg1.1, fg1.2, fun _ => Pure.pure none) →
      GExt (fun _ => True) fg0 fg1 →
      (∀ F, fg1.2[k]? = some F → F.res = #[] ∧ F.failure? = none) →
      Slots.Ok Γ (fg1.1, (fg1.2 ++ Array.replicate (k + 1 - fg1.2.size) default).modify k fun _ =>
        ⟨#[], body.toList, rs.toArray⟩)
  | failed {fg : Array Fun × Array Fun} {k : Nat} {A B : Obj} {b : Tm A B} {shape : TabB} {e : BErr}
      {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre} :
      Slots.Ok Γ fg → Ordered fg.1 → Γ k = some ⟨A, B, b⟩ → (shapeB A B).run st = .ok (shape, st') →
      (closedB k shape (tabB [] {} b)).run (#[], 0, fg.1, fg.2, fun _ => Pure.pure none) = .error e →
      (∀ F, fg.2[k]? = some F → F.res = #[] ∧ F.failure? = none) →
      Slots.Ok Γ (fg.1, (fg.2 ++ Array.replicate (k + 1 - fg.2.size) default).modify k fun _ => failedSlot e)

instance (Γ : Slots) : FunsClosed (Slots.Ok Γ) := ⟨fun a h => .funs a h⟩

/-- A slot of globals filled at `k` (`shareB`'s write) is the filler at `k`, and elsewhere what was there or unbuilt. -/
theorem Slots.fill_get {G : Array Fun} {k j : Nat} {F F' : Fun}
    (h : ((G ++ Array.replicate (k + 1 - G.size) default).modify k fun _ => F)[j]? = some F') :
    (k = j ∧ F' = F) ∨ (G[j]? = some F' ∨ F' = default) := by
  rw [Array.getElem?_modify] at h
  by_cases hkj : k = j
  · subst hkj; rw [if_pos rfl] at h; left
    cases e : (G ++ Array.replicate (k + 1 - G.size) default)[k]? <;> simp_all
  · rw [if_neg hkj, Array.getElem?_append] at h; right
    split at h
    · exact Or.inl (by simpa using h)
    · simp only [Array.getElem?_replicate] at h; split at h <;> simp_all

theorem Slots.fill_self {G : Array Fun} {k : Nat} {F : Fun} :
    ((G ++ Array.replicate (k + 1 - G.size) default).modify k fun _ => F)[k]? = some F := by
  rw [Array.getElem?_modify, if_pos rfl, Array.getElem?_eq_getElem (by simp; omega)]; rfl

theorem Slots.fill_keep {G : Array Fun} {k j : Nat} {F F' : Fun} (hjk : j ≠ k) (h : G[k]? = some F') :
    ((G ++ Array.replicate (j + 1 - G.size) default).modify j fun _ => F)[k]? = some F' := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
  rw [Array.getElem?_modify, if_neg hjk, Array.getElem?_append_left hi, h]

/-- The closed build answers at least the table's count register (`tabsRegs` starts each table with its `n`). -/
theorem closedB_ne {k : Nat} {shape : TabB} {glob : Bld TabB} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {rs : List Nat} (h : (closedB k shape glob).run st = .ok (rs, st')) : rs ≠ [] := by
  simp only [closedB, StateT.run_bind] at h
  obtain ⟨⟨U, s1⟩, -, h⟩ := bind_ok h
  obtain ⟨⟨r, s2⟩, -, h⟩ := bind_ok h
  obtain ⟨⟨cr, s3⟩, -, h⟩ := bind_ok h
  split at h
  · simp [tabsRegs, List.mapM_cons, List.mapM_nil] at h
    rcases e : (regsOf (U.key ++ U.val)).run s3 with _ | ⟨r', s'⟩ <;> rw [e] at h <;> cases h
    simp
  · rw [StateT.run_bind] at h
    obtain ⟨_, h1, -⟩ := bind_ok h
    cases h1

/-- **A built slot is a recorded closed build** (`Slots.Ok.built`), whose end state `fg1` lies below the current
    one: the functions extend `fg1`'s and the globals are a `GExt` of them. -/
theorem Slots.Ok.built_inv {Γ : Slots} {fg : Array Fun × Array Fun} {k : Nat} {F : Fun} (h : Slots.Ok Γ fg)
    (hk : fg.2[k]? = some F) (hF : F.res ≠ #[]) :
    ∃ (A B : Obj) (b : Tm A B) (shape : TabB) (st st' : Array Instr × Nat × Array Fun × Array Fun × Pre)
      (fg0 fg1 : Array Fun × Array Fun) (rs : List Nat) (body : Array Instr) (n : Nat),
      Γ k = some ⟨A, B, b⟩ ∧ Ordered fg0.1 ∧ Slots.Ok Γ fg0 ∧ (shapeB A B).run st = .ok (shape, st') ∧
      (closedB k shape (tabB [] {} b)).run (#[], 0, fg0.1, fg0.2, fun _ => Pure.pure none) =
        .ok (rs, body, n, fg1.1, fg1.2, fun _ => Pure.pure none) ∧
      F = ⟨#[], body.toList, rs.toArray⟩ ∧ (∃ a, fg.1 = fg1.1 ++ a) ∧ GExt (fun _ => True) fg1 fg := by
  induction h generalizing F with
  | nil => simp at hk
  | @funs F0 G a _ ih =>
    obtain ⟨A, B, b, shape, st, st', fg0, fg1, rs, body, n, hΓ, ho, h0, hs, hc, hF', ⟨a', ha⟩, hg⟩ := ih hk hF
    refine ⟨A, B, b, shape, st, st', fg0, fg1, rs, body, n, hΓ, ho, h0, hs, hc, hF', ⟨a' ++ a, ?_⟩,
      hg.trans (GExt.funs ⟨a, rfl⟩ rfl)⟩
    change F0 = _ at ha; change F0 ++ a = _; rw [ha, Array.append_assoc]
  | built h0 _ ho hΓ hs hc _ hkc _ ih1 =>
    rcases Slots.fill_get hk with ⟨rfl, rfl⟩ | hk | rfl
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, hΓ, ho, h0, hs, hc, rfl, ⟨#[], by simp⟩,
        GExt.fill _ hkc fun _ => trivial⟩
    · obtain ⟨A, B, b, shape, st, st', fg0, fg1, rs, body, n, hΓ, ho, h0, hs, hc, hF', ha, hg⟩ := ih1 hk hF
      exact ⟨A, B, b, shape, st, st', fg0, fg1, rs, body, n, hΓ, ho, h0, hs, hc, hF', ha,
        hg.trans (GExt.fill _ hkc fun _ => trivial)⟩
    · exact absurd rfl hF
  | failed _ _ _ _ _ hkc ih =>
    rcases Slots.fill_get hk with ⟨rfl, rfl⟩ | hk | rfl
    · exact absurd rfl hF
    · obtain ⟨A, B, b, shape, st, st', fg0, fg1, rs, body, n, hΓ, ho, h0, hs, hc, hF', ha, hg⟩ := ih hk hF
      exact ⟨A, B, b, shape, st, st', fg0, fg1, rs, body, n, hΓ, ho, h0, hs, hc, hF', ha,
        hg.trans (GExt.fill _ hkc fun _ => trivial)⟩
    · exact absurd rfl hF

/-- **A failed slot is a recorded failing closed build**: a slot marked failed was written by `Slots.Ok.failed`. -/
theorem Slots.Ok.failed_inv {Γ : Slots} {fg : Array Fun × Array Fun} {k : Nat} {F : Fun} (h : Slots.Ok Γ fg)
    (hk : fg.2[k]? = some F) (hF : F.failure?.isSome) :
    ∃ (A B : Obj) (b : Tm A B) (shape : TabB) (st st' : Array Instr × Nat × Array Fun × Array Fun × Pre)
      (fg0 : Array Fun × Array Fun) (e : BErr),
      Γ k = some ⟨A, B, b⟩ ∧ Ordered fg0.1 ∧ Slots.Ok Γ fg0 ∧ (shapeB A B).run st = .ok (shape, st') ∧
      (closedB k shape (tabB [] {} b)).run (#[], 0, fg0.1, fg0.2, fun _ => Pure.pure none) = .error e ∧
      F = failedSlot e := by
  induction h generalizing F with
  | nil => simp at hk
  | funs _ _ ih => exact ih hk hF
  | built _ _ _ _ _ hc _ _ _ ih1 =>
    rcases Slots.fill_get hk with ⟨rfl, rfl⟩ | hk | rfl
    · obtain ⟨a, l, he⟩ := List.exists_cons_of_ne_nil (closedB_ne hc)
      simp [Fun.failure?, he] at hF
    · exact ih1 hk hF
    · exact absurd hF (by decide)
  | failed h0 ho hΓ hs hc _ ih =>
    rcases Slots.fill_get hk with ⟨rfl, rfl⟩ | hk | rfl
    · exact ⟨_, _, _, _, _, _, _, _, hΓ, ho, h0, hs, hc, rfl⟩
    · exact ih hk hF
    · exact absurd hF (by decide)

/-- **A slot `Γ` does not name stays empty**: only `Slots.Ok.built`/`failed` at a slot of `Γ` write one. -/
theorem Slots.Ok.none_empty {Γ : Slots} {fg : Array Fun × Array Fun} {k : Nat} {F : Fun} (h : Slots.Ok Γ fg)
    (hΓ : Γ k = none) (hk : fg.2[k]? = some F) : F.res = #[] ∧ F.failure? = none := by
  induction h generalizing F with
  | nil => simp at hk
  | funs _ _ ih => exact ih hk
  | built _ _ _ hΓ' _ _ _ _ _ ih1 =>
    rcases Slots.fill_get hk with ⟨rfl, rfl⟩ | hk | rfl
    · rw [hΓ] at hΓ'; cases hΓ'
    · exact ih1 hk
    · exact ⟨rfl, rfl⟩
  | failed _ _ hΓ' _ _ _ ih =>
    rcases Slots.fill_get hk with ⟨rfl, rfl⟩ | hk | rfl
    · rw [hΓ] at hΓ'; cases hΓ'
    · exact ih hk
    · exact ⟨rfl, rfl⟩

/-- **A state whose slot `k` is empty is a state of the build that never names `k`**: a fill at `k` would have left
    it non-empty, and each recorded run below it kept `k` empty (its `GExt` keeps a non-empty slot). -/
theorem Slots.Ok.erase {Γ : Slots} {fg : Array Fun × Array Fun} {k : Nat} (h : Slots.Ok Γ fg)
    (hk : ∀ F, fg.2[k]? = some F → F.res = #[] ∧ F.failure? = none) :
    Slots.Ok (fun j => if j = k then none else Γ j) fg := by
  induction h with
  | nil F => exact .nil F
  | funs a _ ih => exact .funs a (ih hk)
  | @built fg0 fg1 j n A B b shape rs body st st' _ _ ho hΓ hs hc hge hkc ih0 ih1 =>
    by_cases hjk : j = k
    · subst hjk
      exact absurd (by simpa using (hk _ Slots.fill_self).1) (closedB_ne hc)
    · have hk1 : ∀ F, fg1.2[k]? = some F → F.res = #[] ∧ F.failure? = none :=
        fun F e => hk F (Slots.fill_keep hjk e)
      have hk0 : ∀ F, fg0.2[k]? = some F → F.res = #[] ∧ F.failure? = none := fun F e => by
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 e
        rcases hge.2.1 k hi with h | h
        · exact h
        · exact hk1 _ h
      exact .built (ih0 hk0) (ih1 hk1) ho ((if_neg hjk).trans hΓ) hs hc hge hkc
  | @failed fg j A B b shape er st st' _ ho hΓ hs hc hkc ih =>
    by_cases hjk : j = k
    · subst hjk
      have h2 := (hk _ Slots.fill_self).2
      cases hl : er.lazy <;> simp [failedSlot, Fun.failure?, hl] at h2
    · exact .failed (ih fun F e => hk F (Slots.fill_keep hjk e)) ho ((if_neg hjk).trans hΓ) hs hc hkc

/-- **A term no larger than slot `k`'s body calls no slot `k`**: a call of slot `k` has the body `b` as a strict
    subterm. -/
theorem _root_.Rel.Lang.Tm.SlotsOk.erase {Γ : Slots} {k : Nat} {A B C E : Obj} {b : Tm A B} {t : Tm C E}
    (h : t.SlotsOk Γ) (hΓ : Γ k = some ⟨A, B, b⟩) (hs : t.size ≤ b.size) :
    t.SlotsOk (fun j => if j = k then none else Γ j) := by
  induction t with
  | call ks c cv os b' ih =>
    simp only [Tm.SlotsOk, Tm.size] at h hs ⊢
    refine ⟨fun hks j hj => ?_, ih h.2 (by omega)⟩
    by_cases hjk : j = k
    · subst hjk
      have e := hΓ.symm.trans (h.1 hks _ hj)
      cases e; omega
    · exact (if_neg hjk).trans (h.1 hks j hj)
  | _ =>
    simp only [Tm.SlotsOk, Tm.size] at h hs ⊢ <;>
    first
      | trivial
      | (rename_i ih; exact ih h (by omega))
      | (rename_i ih1 ih2; exact ⟨ih1 h.1 (by omega), ih2 h.2 (by omega)⟩)
      | (rename_i ih1 ih2 ih3 ih4;
          exact ⟨ih1 h.1 (by omega), ih2 h.2.1 (by omega), ih3 h.2.2.1 (by omega), ih4 h.2.2.2 (by omega)⟩)

/-- **The plan builder `b` builds the successful table `T K` of `R`**: for every `K` whose shape it accepts (`ok`),
    if `T K` returns a table `X`, then `X` is `Tab.WF` and represents `R` on the pairs `K` admits. The builder `b D`
    builds `X` (registers `W`, sides of `A` and `B`) in every context `D` and registers `rs` holding `K`, whatever
    `kk` continues on it. `T` is fixed before
    `D`, `rs` and `kk`: an operand's context and registers are made by the builder before it. `rs` extends the base
    `R0`: a bound variable's builder answers registers fixed below it. The state starts `Slots.Ok Γ`, and every
    state the build passes keeps them so (`GExt (Slots.Ok Γ)`): what a shared call's use reads its global by. -/
def BldSound {A B : Obj} (Γ : Slots) (R0 : Array Val) (ok : Shape → Prop) (b : Dom → Bld TabB)
    (R : Core.Rel A.El B.El) (T : Known A B → Except String (Tab A B)) : Prop :=
  ∀ {K : Known A B}, ok K.shape → (∃ c, ColsOf A c) → (∃ c, ColsOf B c) → K.WF →
    ∀ X : Tab A B, T K = .ok X → X.WF ∧ (Rel.tab (.ok X)).Reps K R ∧
    ∀ {D : Dom} {rs : Array Val} {fg : Array Fun × Array Fun} {kk : TabB → Bld (Array Nat)} {out : Array Val},
    Extends R0 rs → DomHolds D K rs → Ordered fg.1 → Slots.Ok Γ fg →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf B W.val → TabHolds W X (rs ++ ys) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (b D >>= kk) rs out

theorem BldSound.mono {A B : Obj} {Γ : Slots} {R0 R1 : Array Val} {ok : Shape → Prop} {b : Dom → Bld TabB}
    {R : Core.Rel A.El B.El} {T : Known A B → Except String (Tab A B)} (m : Extends R0 R1)
    (h : BldSound Γ R0 ok b R T) : BldSound Γ R1 ok b R T := fun hok hA hB hK X e =>
  let ⟨w, r, bX⟩ := h hok hA hB hK X e
  ⟨w, r, fun hR => bX fun h => hR (m h)⟩

/-- The tables the variables read, each a function of the context it is read in: what a term's table is a function
    of (`NodeSound`), as the code `Tm.gen` emits is of its environment's. -/
abbrev Tabs := Nat → (A B : Obj) → Known A B → Except String (Tab A B)

/-- `θ` with the variable `k` bound to the table `X` of `A ⟶ B` in every context (`Val.bind` of the tables). -/
def Tabs.bind (θ : Tabs) (k : Nat) {A B : Obj} (X : Tab A B) : Tabs := fun j A' B' K =>
  if h : j = k ∧ A = A' ∧ B = B' then .ok (h.2.1 ▸ h.2.2 ▸ X) else θ j A' B' K

theorem Tabs.bind_self (θ : Tabs) (k : Nat) {A B : Obj} (X : Tab A B) (K : Known A B) :
    θ.bind k X k A B K = .ok X := by simp [Tabs.bind]

theorem Tabs.bind_ne {θ : Tabs} {k j : Nat} {A B : Obj} {X : Tab A B} (h : j ≠ k) : θ.bind k X j = θ j := by
  funext A' B' K; simp [Tabs.bind, h]

/-- `D`'s sides are columns of `A`, `B`: the `ColsOf` part of `DomHolds`. -/
def _root_.Rel.Lang.Plan.Dom.Cols (A B : Obj) (D : Dom) : Prop :=
  (∀ p, D.dom = some p → ColsOf A p.2) ∧ (∀ p, D.ran = some p → ColsOf B p.2) ∧
  ∀ T, D.pairs = some T → ColsOf A T.key ∧ ColsOf B T.val

/-- The builder `b` of `A ⟶ B` runs, from every state, in every context of shape `s` on columns of `A`, `B` (one on
    other columns makes it throw): where it is not refused (`loopVar` is at objects not its own). -/
def BldOk (A B : Obj) (b : Dom → Bld TabB) (s : Shape) : Prop :=
  ∀ D : Dom, D.shape = s → D.Cols A B → ∀ st, ∃ x st', (b D).run st = .ok (x, st')

/-- **Each variable's builder grows the state and reads no register it is not typed for** (`funT_builds` closes over
    it): what a node's `Grows` and `Typed` need of `σ`. -/
def VarsGrow (Γ : Slots) (σ : Vars) : Prop :=
  ∀ k d (b : (A B : Obj) → Dom → Bld TabB), σ.lookup k = some (d, b) → ∀ A B,
    (∀ D, Grows (Slots.Ok Γ) (b A B D)) ∧ ∀ m D, Typed m (fun _ => True) (b A B D)

/-- The shapes of context each variable is accepted at, at each pair of objects. -/
abbrev Uses := Nat → Obj → Obj → Shape → Prop

def Uses.bind (ω : Uses) (k : Nat) (ok : Obj → Obj → Shape → Prop) : Uses := fun j => if j = k then ok else ω j

/-- **The σ-invariant**: each variable's builder builds, at every shape `ω` accepts it at, the table `θ` gives the
    variable, which represents the meaning `ρ` gives it, from registers extending `R0`. -/
def VarsSound (Γ : Slots) (σ : Vars) (ω : Uses) (ρ : Rel.Lang.Val) (θ : Tabs) (R0 : Array Val) : Prop :=
  ∀ k d (b : (A B : Obj) → Dom → Bld TabB), σ.lookup k = some (d, b) → ∀ A B,
    BldSound Γ R0 (ω k A B) (b A B) (ρ k A B) (θ k A B)

theorem VarsSound.mono {Γ : Slots} {σ : Vars} {ω : Uses} {ρ : Rel.Lang.Val} {θ : Tabs} {R0 R1 : Array Val}
    (m : Extends R0 R1) (h : VarsSound Γ σ ω ρ θ R0) : VarsSound Γ σ ω ρ θ R1 :=
  fun k d b hl A B => BldSound.mono m (@h k d b hl A B)

/-- A fixed point's variable answers only at its own objects. -/
theorem loopVar_run {A B A' B' : Obj} {X : TabB} {D : Dom} {st : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {x : TabB} {st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    (h : (loopVar A B X A' B' D).run st = .ok (x, st')) : A' = A ∧ B' = B := by
  unfold loopVar at h; split at h
  · assumption
  · cases h

/-- Binding a fixed point's variable keeps `VarsGrow`: `loopVar` is `pure` or a refusal. -/
theorem VarsGrow.loop {Γ : Slots} {σ : Vars} {k : Nat} {A B : Obj} (hG : VarsGrow Γ σ) (X : TabB) :
    VarsGrow Γ ((k, false, loopVar A B X) :: σ) := by
  intro j d b hl A' B'
  by_cases hj : j = k
  · subst hj
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    by_cases h : A' = A ∧ B' = B
    · have e : ∀ D, loopVar A B X A' B' D = pure X := fun D => if_pos h
      exact ⟨fun D => e D ▸ Grows.pure X, fun m D => e D ▸ Typed.pure trivial⟩
    · exact ⟨fun D s x s' hr => absurd (loopVar_run hr) h,
        fun m D is n fs gs pre x s' _ hr => absurd (loopVar_run hr) h⟩
  · have hl' : σ.lookup j = some (d, b) := by simpa [List.lookup, show (j == k) = false by simpa using hj] using hl
    exact hG j d b hl' A' B'

/-- **Binding a fixed point's variable keeps `VarsSound`**: `X'` holding the `WF` table `X` in registers `rs` above
    `R0`, the variable's builder answers `X'` at its own objects, with table `X` of meaning `rep X`. -/
theorem VarsSound.loop {Γ : Slots} {σ : Vars} {ω : Uses} {ρ : Rel.Lang.Val} {θ : Tabs} {R0 rs : Array Val} {k : Nat}
    {A B : Obj} {X : Tab A B} {X' : TabB} (hσ : VarsSound Γ σ ω ρ θ R0) (hR : Extends R0 rs) (wX : X.WF)
    (hk : ColsOf A X'.key) (hv : ColsOf B X'.val) (hX : TabHolds X' X rs) :
    VarsSound Γ ((k, false, loopVar A B X') :: σ) (ω.bind k fun A' B' _ => A' = A ∧ B' = B) (ρ.bind k (rep X))
      (θ.bind k X) rs := by
  intro j d b hl A' B'
  by_cases hj : j = k
  · subst hj
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    rw [show ω.bind j (fun A' B' _ => A' = A ∧ B' = B) j = fun A' B' _ => A' = A ∧ B' = B from if_pos rfl]
    by_cases h : A' = A ∧ B' = B
    · obtain ⟨rfl, rfl⟩ := h
      rename_i K
      intro _ _ _ _ Y hY
      rw [Tabs.bind_self] at hY
      cases hY
      refine ⟨wX, fun x y _ _ _ => by simp [Val.bind], fun {D rs' fg kk out} hR' _ hfo _ hkk => ?_⟩
      have e : loopVar A' B' X' A' B' D = pure X' := by simp [loopVar]
      rw [e, pure_bind]
      obtain ⟨fg', hB⟩ := hkk fg X' #[] ⟨#[], by simp⟩ (GExt.refl _) hfo hk hv
        (by rw [Array.append_empty]; exact mapM_extends hR' hX)
      exact ⟨fg', by rw [Array.append_empty] at hB; exact hB⟩
    · intro hok; exact absurd hok h
  · have hl' : σ.lookup j = some (d, b) := by simpa [List.lookup, show (j == k) = false by simpa using hj] using hl
    rw [Val.bind_ne hj, Tabs.bind_ne hj, show ω.bind k (fun A' B' _ => A' = A ∧ B' = B) j = ω j from if_neg hj]
    exact BldSound.mono hR (@hσ j d b hl' A' B')

/-- Every table is held by some registers: its values after any `rs`, read in columns of `A`, `B`. -/
theorem TabHolds.exists {A B : Obj} (X : Tab A B) (rs : Array Val) (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) :
    ∃ X' : TabB, ColsOf A X'.key ∧ ColsOf B X'.val ∧ TabHolds X' X (rs ++ (tabVals X).toArray) := by
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cB, hcB⟩ := hB
  obtain ⟨V, -, hk, hv, hr⟩ := tabsAt_one ⟨0, cA, cB⟩ (List.range' rs.size (TabB.regs ⟨0, cA, cB⟩).length) (by simp)
  refine ⟨V, ColsOf.shape A hcA hk, ColsOf.shape B hcB hv, ?_⟩
  unfold TabHolds; rw [hr, TabB.regs_length (T := ⟨0, cA, cB⟩) hcA hcB X]; exact mapM_range_append rs (tabVals X)

/-- The shape of a closed context `{}`, and of `boundOf`'s (both sides and the pairs known). -/
def Shape.none : Shape := (false, false, false)

/-- A fold's round builds at every state of its types, from every counter and `Ordered` functions, answering as many
    registers as the state has: `ite` builds the step branch also in the round that takes the nil branch. -/
def FoldBranchOk (E V : Obj) (left : Bool) (step : TabB → TabB → Bld TabB) : Prop :=
  ∀ (R Q O : TabB), ColsOf (.arr E) R.key → ColsOf (.arr E) R.val → ColsOf (.arr E) Q.key →
    ColsOf V Q.val → ColsOf (.arr E) O.key → ColsOf V O.val →
    ∀ (m : Nat) (fg : Array Fun × Array Fun), Ordered fg.1 →
      ∃ re st, (foldElse (peelB E left) step R Q O).run (#[], m, fg.1, fg.2, fun _ => Pure.pure none) = .ok (re, st) ∧
        re.size = (R.regs ++ Q.regs ++ O.regs).length

/-- The spine `f` given its later relations `xs` (`argB`'s list) as one term: `arg` keeps `A B`, so no new syntax. -/
def _root_.Rel.Lang.Tm.args {A B : Obj} (f : Tm A B) (xs : List Res) : Tm A B := xs.foldl (fun g x => .arg g x.2.2) f

/-- `argB`'s `at_`: a call argument of `C ⟶ E` read at other objects is `zeroB` (`Val.bind`'s `𝟘`). -/
def argAt (C E : Obj) (b : Dom → Bld TabB) : (A B : Obj) → Dom → Bld TabB :=
  fun A' B' D' => if C = A' ∧ E = B' then b D' else zeroB A' B'

/-- The bindings `argB` may give the argument `x` at `k`: built at each use (`x` on demand, its demand bit; or closed,
    whose build fell back to it), or a table `t` built once, closed. -/
def ArgBound (σ : Vars) (k : Nat) {C E : Obj} (x : Tm C E) (e : Nat × Bool × ((A B : Obj) → Dom → Bld TabB)) : Prop :=
  e = (k, x.dem σ.dem [], argAt C E (tabB σ · x)) ∨
    x.dem σ.dem [] = false ∧ ∃ t, e = (k, false, argAt C E fun _ => pure t)

/-- **What `argB`'s `mapM` answers** for the arguments `xs` at `ks`: one `ArgBound` per pair of `ks.zip xs`. -/
def ArgsBound (σ : Vars) : List Nat → List Res → Vars → Prop
  | k :: ks, ⟨_, _, x⟩ :: xs, e :: bs => ArgBound σ k x e ∧ ArgsBound σ ks xs bs
  | _ :: _, _ :: _, [] => False
  | [], _, bs | _ :: _, [], bs => bs = []

/-- `θ` with `k` bound to the table function `T` of `C ⟶ E`, and `Tab.zero` at other objects (`argAt`). -/
def Tabs.bindT (θ : Tabs) (k : Nat) {C E : Obj} (T : Known C E → Except String (Tab C E)) : Tabs := fun j A' B' K =>
  if j = k then (if h : C = A' ∧ E = B' then (h.1 ▸ h.2 ▸ T) K else Tab.zero) else θ j A' B' K

/-- The shapes of the contexts `rowB` builds a row's relation in, the row in a context of shape `s`. -/
def rowShapes (r : Prim) (s : Shape) : List Shape :=
  match (kernRows.lookup r.sym).map (·.1) with
  | none => []
  | some c =>
    if c == ``Tab.asc || c == ``Tab.sums then [.none]
    else if c == ``GenK.cmpRel then [(s.1, false, false), (s.2.1, false, false)]
    else if c == ``GenK.dom then [(s.1 || s.2.1, false, false)]
    else if c == ``GenK.ran then [(false, s.1 || s.2.1, false)]
    else [(true, false, false)]

/-- What a call body's variables are accepted at: an argument on demand where its own plan (`p.2`) is; a closed one,
    and a use at other objects (`zeroB`), at every shape. The first of repeated `ks` wins, as in `Vars`. -/
def Uses.args (dem : Dem) : List Nat → List (Res × (Shape → Prop)) → Uses
  | k :: ks, (⟨C, E, x⟩, p) :: xs =>
      (Uses.args dem ks xs).bind k fun A' B' s' => if C = A' ∧ E = B' then x.dem dem [] = true → p s' else True
  | [], _ | _ :: _, [] => fun _ _ _ _ => True

mutual
/-- **The plan of `t` in a context of shape `s` is not refused**: the build-time conditions under which `nodeB` throws
    no `BErr` — a variable bound and accepted (`ω`), a leaf on demand given its domain, `𝟘` laid out at its objects —
    read off the term, children at the shapes `nodeB` hands them. -/
def PlanOk : Vars → Uses → Shape → {A B : Obj} → Tm A B → Prop
  | _, _, _, A, B, .zero => ∃ Z : Tab A B, Tab.zero = .ok Z
  | σ, ω, s, A, B, .var k => (σ.lookup k).isSome ∧ ω k A B s
  | σ, ω, s, _, _, .join R S => PlanOk σ ω s R ∧ PlanOk σ ω s S
  | σ, ω, s, _, _, .diff R S => PlanOk σ ω s R ∧ (S.dem σ.dem [] true = true → PlanOk σ ω (true, true, true) S) ∧
      (S.dem σ.dem [] true = false → PlanOk σ ω s S)
  | _, _, s, _, _, .conv .inl => s.1 = true
  | _, _, s, _, _, .conv .inr => s.1 = true
  | σ, ω, s, _, _, .conv R => PlanOk σ ω (s.2.1, s.1, s.2.2) R
  | σ, ω, _, _, _, .ldiv (A := A) R S UB UC => (∃ c, ColsOf A c) ∧
      PlanOk σ ω .none R ∧ PlanOk σ ω .none S ∧ PlanOk σ ω .none UB ∧ PlanOk σ ω .none UC
  | σ, ω, _, _, _, .rdiv (C := C) R S UA UB => (∃ c, ColsOf C c) ∧
      PlanOk σ ω .none R ∧ PlanOk σ ω .none S ∧ PlanOk σ ω .none UA ∧ PlanOk σ ω .none UB
  -- `bothB`'s two orders: `S` first, `R` at its `boundOf`, where `R` alone runs on demand
  | σ, ω, s, _, _, .meet R S =>
      ((R.dem σ.dem [] true && !S.dem σ.dem [] true) = true → PlanOk σ ω s S ∧ PlanOk σ ω (true, true, true) R) ∧
      ((R.dem σ.dem [] true && !S.dem σ.dem [] true) = false → PlanOk σ ω s R ∧
        (S.dem σ.dem [] true = true → PlanOk σ ω (true, true, true) S) ∧ (S.dem σ.dem [] true = false → PlanOk σ ω s S))
  -- `bothB` again, each operand at a context knowing only a domain: `D`'s, or the first operand's (`domOf`)
  | σ, ω, s, _, _, .pair R S =>
      ((R.dem σ.dem [] true && !S.dem σ.dem [] true) = true →
        PlanOk σ ω (s.1, false, false) S ∧ PlanOk σ ω (true, false, false) R) ∧
      ((R.dem σ.dem [] true && !S.dem σ.dem [] true) = false → PlanOk σ ω (s.1, false, false) R ∧
        (S.dem σ.dem [] true = true → PlanOk σ ω (true, false, false) S) ∧
        (S.dem σ.dem [] true = false → PlanOk σ ω (s.1, false, false) S))
  -- the order `nodeB` tries first, and `compTB`'s closed `S`: a plan that needs a fallback is refused here
  | σ, ω, s, _, _, .comp (B := B) R S => (∃ c, ColsOf B c) ∧
      ((R.dem σ.dem [] && !s.1 && s.2.1) = true → PlanOk σ ω (false, s.2.1, false) S ∧ PlanOk σ ω (s.1, true, false) R) ∧
      ((R.dem σ.dem [] && !s.1 && s.2.1) = false → PlanOk σ ω (s.1, false, false) R ∧
        (S.dem σ.dem [] = true → PlanOk σ ω (true, s.2.1, false) S) ∧ (S.dem σ.dem [] = false → PlanOk σ ω .none S))
  -- a fixed point's body positive in its variable (`Tm.GenHyp`'s condition), so its meaning is monotone there
  | σ, ω, _, A, B, .nu k S b => b.pol true k = true ∧ PlanOk σ ω .none S ∧
      ∀ X, PlanOk ((k, false, loopVar A B X) :: σ) (ω.bind k fun A' B' _ => A' = A ∧ B' = B) .none b
  | σ, ω, _, A, B, .mu k _ cap b => b.pol true k = true ∧ (∃ Z : Tab A B, Tab.zero = .ok Z) ∧ cap - 1 < USize.size ∧
      ∀ X, PlanOk ((k, false, loopVar A B X) :: σ) (ω.bind k fun A' B' _ => A' = A ∧ B' = B) .none b
  | σ, ω, s, A, B, .hylo k _ b =>
      let ch := (b.kids k A).getD .zero
      have := Tm.size_kids k A b
      s.1 = true ∧ b.pol true k = true ∧ (∃ Z : Tab A A, Tab.zero = .ok Z) ∧ (∃ Z : Tab A B, Tab.zero = .ok Z) ∧
        (b.kids k A).isSome = true ∧ PlanOk σ ω (ch.dem σ.dem [], false, false) ch ∧
        ∀ X, let σ' : Vars := (k, false, loopVar A B X) :: σ
             PlanOk σ' (ω.bind k fun A' B' _ => A' = A ∧ B' = B) (b.dem σ'.dem [], false, false) b
  | σ, ω, s, _, _, .top V => s.1 = true ∧ PlanOk σ ω .none V
  | σ, ω, s, _, _, .lam R => s.1 = true ∧ PlanOk σ ω (true, false, false) R
  | σ, ω, s, _, _, .fold (E := E) (V := V) e S =>
      s.1 = true ∧ PlanOk σ ω .none e ∧ PlanOk σ ω (S.dem σ.dem [], false, false) S ∧
        FoldBranchOk E V true (fun P el => do compTB (← pairB (.arr E) V E P el) (tabB σ · S) (S.dem σ.dem []))
  | σ, ω, s, _, _, .foldr (E := E) (V := V) e S =>
      s.1 = true ∧ PlanOk σ ω .none e ∧ PlanOk σ ω (S.dem σ.dem [], false, false) S ∧
        FoldBranchOk E V false (fun P el => do compTB (← pairB (.arr E) E V el P) (tabB σ · S) (S.dem σ.dem []))
  | σ, ω, s, _, _, .call ks c cv os b =>
      -- a shared call reads its slot's closed build, made in the context `{}` whatever `s` is
      -- under no variable every `ω` serves, so the one `Uses.args` gives no argument
      if ks.isEmpty && c.slot?.isSome then PlanOk [] (fun _ _ _ _ => True) .none b
      else PlanOk [] (fun _ _ _ _ => True) s b
  | σ, ω, s, _, _, .arg f x => SpineOk σ ω s f [(⟨_, _, x⟩, fun s' => PlanOk σ ω s' x)]
  -- a leaf on demand reads a side its context must know; a closed leaf and a row given no relation, nothing
  | _, _, s, _, _, .mem | _, _, s, _, _, .inl | _, _, s, _, _, .inr | _, _, s, _, _, .outl | _, _, s, _, _, .outr => s.1 = true
  | _, _, s, _, _, .id => s.1 = true ∨ s.2.1 = true
  | _, _, _, _, _, .val _ | _, _, _, _, _, .uni _ | _, _, _, _, _, .alpha .. => True
  | _, _, _, A, B, .prim r => r ∈ prims ∧ (r.objs A B []).isSome
termination_by _ _ _ _ _ t => t.size
decreasing_by all_goals simp only [Tm.size] <;> omega

/-- `PlanOk` of the spine `f` given its later relations `xs`, each with its own `PlanOk`. A call: a closed argument's
    plan accepted at `{}` with its objects laid out, the body's under every binding `argB` may answer (as `nu`'s
    `∀ X`), an argument on demand accepted where the body uses it (`Uses.args`); the fallback of a closed argument to
    its use sites is not needed. -/
def SpineOk : Vars → Uses → Shape → {A B : Obj} → Tm A B → List (Res × (Shape → Prop)) → Prop
  | σ, ω, s, _, _, .arg f x, xs => SpineOk σ ω s f ((⟨_, _, x⟩, fun s' => PlanOk σ ω s' x) :: xs)
  | σ, _, s, _, _, .call ks _ _ _ b, xs =>
      (∀ p ∈ ks.zip xs, p.2.1.2.2.dem σ.dem [] = false →
        p.2.2 .none ∧ (∃ c, ColsOf p.2.1.1 c) ∧ ∃ c, ColsOf p.2.1.2.1 c) ∧
      ∀ bs, ArgsBound σ ks (xs.map (·.1)) bs → PlanOk bs (Uses.args σ.dem ks xs) s b
  | σ, _, s, A, B, t, xs =>
      match t with
      -- a row's relation carries its own plan, at the shapes the row builds it in; its objects, which the row's own
      -- sides may hide (`dom`'s `B`), are laid out as a call argument's are
      | .prim r => r ∈ prims ∧ ((r.objs A B (xs.map fun x => (x.1.1, x.1.2.1))).isSome ∧
          ∀ p ∈ xs, (∃ c, ColsOf p.1.1 c) ∧ ∃ c, ColsOf p.1.2.1 c) ∧ ∀ p ∈ xs, ∀ s' ∈ rowShapes r s, p.2 s'
      | _ => BldOk A B (fun D => argB σ D A B t (xs.map (·.1))) s
termination_by _ _ _ _ _ t _ => t.size
decreasing_by all_goals simp only [Tm.size] <;> omega
end

variable {ω : Uses}

/-- **A term's plan is sound**: its node grows the state and is typed where the variables' builders are, and there
    is one table function `T` of the variables' demand bits `σ.dem` (`−` reads them), their tables `θ` and the context
    `K` (as `Tm.gen`'s code is of its environment), chosen before `σ`'s builders and the registers, such that under
    every σ-invariant, if `T σ.dem θ K` returns a table, `tabB σ D t` builds that table of `t.den ρ` wherever the plan
    is accepted. `T` is the `Tab` operator the `GenK` code runs, with no condition on `ColsOf`, registers or the plan:
    `T K = .error` claims nothing, so every such guard silently shrinks the theorem. Both hold at every slot table `Γ`
    `t`'s shared calls agree with (`Tm.SlotsOk`), `T` chosen before `Γ`. -/
def NodeSound {A B : Obj} (t : Tm A B) : Prop :=
  (∀ Γ, t.SlotsOk Γ → ∀ σ, VarsGrow Γ σ →
    (∀ D, Grows (Slots.Ok Γ) (nodeB σ D t)) ∧ ∀ m D, Typed m (fun _ => True) (nodeB σ D t)) ∧
  ∃ T : Dem → Tabs → Known A B → Except String (Tab A B), ∀ Γ, t.SlotsOk Γ → ∀ σ ω ρ θ R0, VarsGrow Γ σ →
    VarsSound Γ σ ω ρ θ R0 → BldSound Γ R0 (PlanOk σ ω · t) (fun D => tabB σ D t) (t.den ρ) (T σ.dem θ)

/-- **`NodeSound` of the spine `f` given its later relations `xs`** (`argB`, the term `f.args xs`): what a row, an
    `arg` and a call are proved by, since their plans are not built from their `Tm` children's. -/
def ArgSound {A B : Obj} (f : Tm A B) (xs : List Res) : Prop :=
  (∀ Γ, (f.args xs).SlotsOk Γ → ∀ σ, VarsGrow Γ σ →
    (∀ D, Grows (Slots.Ok Γ) (argB σ D A B f xs)) ∧ ∀ m D, Typed m (fun _ => True) (argB σ D A B f xs)) ∧
  ∃ T : Dem → Tabs → Known A B → Except String (Tab A B), ∀ Γ, (f.args xs).SlotsOk Γ → ∀ σ ω ρ θ R0, VarsGrow Γ σ →
    VarsSound Γ σ ω ρ θ R0 → BldSound Γ R0 (PlanOk σ ω · (f.args xs)) (fun D => argB σ D A B f xs)
      ((f.args xs).den ρ) (T σ.dem θ)

/-- The current plan refuses `α` until its fixed-point column has a recipe. -/
theorem nodeSound_alpha {A : Obj} (F : Lang.PF Obj true) (h : A = F.app fun _ => .fix F) :
    NodeSound (.alpha F h) := by
  refine ⟨fun _ _ σ _ => ⟨fun D => ?_, fun m D => ?_⟩,
    fun _ _ _ => .error "α: the column of a `fix F` side is laid out (FIXF-7), but its run (cat plus one row) is not built yet",
    fun _ _ _ _ _ _ _ _ _ => ?_⟩
  · rw [nodeB]
    exact Grows.throw _
  · rw [nodeB]
    exact Typed.throw _
  · intro K _ _ _ _ U e
    cases e

/-- `funTab0_builds` with the answer's sides read as sides of `A`, `B` (`ColsOf`) instead of a fixed shape: a body's
    builder lemma hands its continuation `ColsOf`, and a fixed shape is not known before the body runs. -/
theorem funTab0C_builds {A C : Obj} {b : List TabB → Bld TabB} {Y : Tab A C}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hfo : Ordered fg.1) (hb : ∀ Ts', Grows I (b Ts')) (hT : Typed rs.size (fun _ => True) (b []))
    (hB : ∀ (kt : TabB → Bld (Array Nat)) (ot : Array Val), (∀ (fg2 : Array Fun × Array Fun) (W : TabB)
      (Rn : Array Val), Extends rs Rn → ColsOf A W.key → ColsOf C W.val →
      TabHolds W Y Rn → Builds abiOf I fg2 fg2 (kt W) Rn ot) → ∃ fg', Builds abiOf I fg fg' (b [] >>= kt) rs ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (funT [] b >>= kk) rs out := by
  let P : TabB → Prop := fun W => ColsOf A W.key ∧ ColsOf C W.val
  let o : Array Val := (tabVals Y).toArray
  obtain ⟨fg1, hB'⟩ := hB (answerRegs P) o fun fg2 W Rn _ hsk hsv hW =>
    Builds.answerRegs (P := P) ⟨hsk, hsv⟩ (tabsRegs_eq _) fun _ => by simpa [o] using reads_of hW
  obtain ⟨⟨a1, ha1⟩, hb1, hB1⟩ := hB'
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := 0) (rs := rs) (by simpa using hT)
  have e : rs ++ (#[] : Array Val) = rs := Array.append_empty
  refine funT_builds (P := P) (Us := []) (ctys := ctys) (o := o) (pv := #[]) (tabsRegs_eq []) (fun _ => by simp; rfl)
    rfl (by simpa only [e] using hB1 #[]) hfo hb
    (fun U body xs R rtys h _ hR hy is => hcl U body _ R rtys (by simpa using h) hR hy is) ?_
  intro U' ⟨hsk', hsv'⟩ fg2 Rr V' ys he hf ho' hRr hV'
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U'
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : Rr.toList.length = ([U'].flatMap TabB.regs).length := by
    have h1 := mapM_ok_size (hRr "")
    simp only [o, List.size_toArray] at h1
    simp [h1, TabB.regs_length hsk' hsv' Y]
  obtain ⟨V'', f1, f2, -, f4, f5⟩ := u4 Rr.toList [] hl
  rw [List.append_nil] at f1
  obtain rfl : V' = V'' := by
    have := pure_inj (hV'.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hRr "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e1', he1⟩ := he
  exact hkk fg2 V' ys ⟨a1 ++ e1', by rw [he1, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e1', he1⟩ hf)) ho'
    (ColsOf.shape A hsk' f4) (ColsOf.shape C hsv' f5) (by simpa [o] using hread)

/-- **The `𝟘` arm**: `nodeB`'s `zeroB A B` builds `Tab.zero`, which holds no pair. -/
theorem bldSound_zero {Γ : Slots} {A B : Obj} {σ : Vars} {ρ : Rel.Lang.Val} {R0 : Array Val} :
    BldSound Γ R0 (PlanOk σ ω · (.zero : Tm A B)) (fun D => tabB σ D (.zero : Tm A B)) ((Tm.zero : Tm A B).den ρ)
      (fun _ => Tab.zero) := by
  have hn : ∀ D, nodeB σ D (.zero : Tm A B) = zeroB A B := fun D => by rw [nodeB]
  intro K _ ⟨cA, hcA⟩ ⟨cB, hcB⟩ _ Z hZ
  refine ⟨Tab.zero_wf hZ, fun x y _ _ _ => Tab.zero_holds hZ x y, fun {D rs fg kk out} _ _ hfo _ hkk => ?_⟩
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D .zero >>= kk) rs out
  rw [tabB, hn]
  exact funTab0C_builds hfo (fun _ => Grows.zeroB A B) ((Typed.zeroB A B).mono fun _ _ => trivial)
    (fun kt ot hk => zeroB_builds hZ hcA hcB fun U ys hk1 hk2 hU => ⟨fg, hk fg U (rs ++ ys) get_app hk1 hk2 hU⟩) hkk

/-- **The `𝟘` arm** (`bldSound_zero`). -/
theorem nodeSound_zero {A B : Obj} : NodeSound (.zero : Tm A B) := by
  have hn : ∀ σ D, nodeB σ D (.zero : Tm A B) = zeroB A B := fun σ D => by rw [nodeB]
  exact ⟨fun _ _ σ _ => ⟨fun D => hn σ D ▸ Grows.zeroB A B, fun m D => hn σ D ▸ (Typed.zeroB A B).mono fun _ _ => trivial⟩,
    fun _ _ _ => Tab.zero, fun _ _ _ _ _ _ _ _ _ => bldSound_zero⟩

/-- **The variable arm**: the builder `σ` binds `k` to builds the table `θ` gives `k` (σ-invariant) wherever it is
    not refused; an unbound variable is refused (`PlanOk`), and its node's build throws, so it grows nothing and types
    vacuously. -/
theorem nodeSound_var {A B : Obj} (k : Nat) : NodeSound (.var k : Tm A B) := by
  refine ⟨fun Γ _ σ hg => ?_, fun _ θ => θ k A B, fun Γ _ σ ω ρ θ R0 hg hσ => ?_⟩
  · cases hl : σ.lookup k with
    | none =>
      refine ⟨fun D s x s' h => ?_, fun m D is n fs gs pre x s' _ h => ?_⟩
      · rw [nodeB] at h; simp [hl] at h; cases h
      · rw [nodeB] at h; simp [hl] at h; cases h
    | some p =>
      obtain ⟨d, b⟩ := p
      obtain ⟨hG, hT⟩ := hg k d b hl A B
      have hn : ∀ D, nodeB σ D (.var k : Tm A B) = b A B D := fun D => by rw [nodeB]; simp [hl]
      exact ⟨fun D => hn D ▸ hG D, fun m D => hn D ▸ hT m D⟩
  intro K hok hA hB hK X eX
  rw [PlanOk] at hok
  obtain ⟨hsome, hok⟩ := hok
  obtain ⟨⟨d, b⟩, hl⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hG, hT⟩ := hg k d b hl A B
  obtain ⟨hW, hX, hbX⟩ := hσ k d b hl A B hok hA hB hK X eX
  refine ⟨hW, hX, fun {D rs fg kk out} hR hD hfo hI hkk => ?_⟩
  have hn : nodeB σ D (.var k : Tm A B) = b A B D := by rw [nodeB]; simp [hl]
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.var k) >>= kk) rs out
  rw [tabB, hn]
  exact funTab0C_builds hfo (fun _ => hG D) (hT _ D)
    (fun kt ot hk => hbX hR hD hfo hI fun fg2 W ys _ _ _ c1 c2 hW => ⟨fg2, hk fg2 W (rs ++ ys) get_app c1 c2 hW⟩) hkk

/-- **A leaf on demand** (`𝟙`, `π₁`, `π₂`, ...): `nodeB` reads the side `o D` of its context (`known`) and runs `f` on
    it; the table is `g` of the side `oK K` the code context holds there, which `DomHolds` puts in `o D`'s registers.
    When `g` succeeds on the known side, its result is well formed, represents the meaning and is built by `f`. -/
theorem nodeSound_leaf {A B C : Obj} {t : Tm A B} {w : String} (o : Dom → Option (Nat × Cols))
    (oK : Known A B → Option ((n : USize) × Vals C n)) (f : Nat → Cols → Bld TabB)
    (g : {n : USize} → Vals C n → Except String (Tab A B))
    (hn : ∀ σ D, nodeB σ D t = known w (o D) >>= fun p => f p.1 p.2)
    (hD : ∀ {D : Dom} {K : Known A B} {rs : Array Val}, DomHolds D K rs → SideHolds C rs (o D) (oK K))
    (hW : ∀ {K : Known A B} {c}, K.WF → oK K = some c → Vals.WF c.2)
    (hwf : ∀ {n : USize} (x : Vals C n) U, Vals.WF x → g x = .ok U → U.WF)
    (hrep : ∀ ρ (K : Known A B) {n : USize} (x : Vals C n) U, K.WF → oK K = some ⟨n, x⟩ → g x = .ok U →
      (Rel.tab (.ok U)).Reps K (t.den ρ))
    (hG : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] n X, Grows I (f n X)) (hTy : ∀ m n X, Typed m (fun _ => True) (f n X))
    (hf : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] {n : Nat} {nv : USize} {x : Vals C nv} {cs : Cols} {rs : Array Val}
      {U : Tab A B} {fg : Array Fun × Array Fun} {kk : TabB → Bld (Array Nat)} {out : Array Val},
      rs[n]? = some (.size nv) → ColsOf C cs → (∃ c, ColsOf B c) →
      (Cols.regs cs).mapM (fun i => rs[i]?) = some x.regVals →
      Vals.WF x → g x = .ok U → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt I fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf B W.val → TabHolds W U (rs ++ ys) →
        ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf I fg fg' (f n cs >>= kk) rs out) :
    NodeSound t := by
  have hG' : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] σ D, Grows I (nodeB σ D t) := fun σ D => by
    rw [hn]; refine Grows.bind ?_ fun p => hG p.1 p.2
    cases o D <;> first | exact Grows.throw _ | exact Grows.pure _
  have hTy' : ∀ σ m D, Typed m (fun _ => True) (nodeB σ D t) := fun σ m D => by
    rw [hn]; refine Typed.bind (Q := fun _ => True) ?_ fun p _ => hTy m p.1 p.2
    cases o D <;> first | exact Typed.throw _ | exact Typed.pure trivial
  refine ⟨fun _ _ σ _ => ⟨hG' σ, hTy' σ⟩, fun _ _ K => (oK K).elim (.error w) fun c => g c.2,
    fun _ _ σ ω ρ θ R0 _ _ => ?_⟩
  intro K _ _ hB hK U hU
  dsimp only at hU
  rcases ex : oK K with _ | ⟨nv, x⟩
  · rw [ex] at hU
    cases hU
  rw [ex] at hU
  have wx : Vals.WF x := hW hK ex
  refine ⟨hwf x U wx hU, hrep ρ K x U hK ex hU,
    fun {D rs fg kk out} _ hDK hfo _ hkk => ?_⟩
  have hsd := hD hDK
  rw [ex] at hsd
  revert hsd
  rcases e : o D with _ | ⟨i, cs⟩
  · exact False.elim
  intro ⟨h1, h2, h3⟩
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D t >>= kk) rs out
  rw [tabB]
  refine funTab0C_builds hfo (fun _ => hG' σ D) (hTy' σ _ D) (fun kt ot hk => ?_) hkk
  rw [hn, e]
  simp only [known, pure_bind]
  exact hf h1 h2 hB h3 wx hU hfo fun fg2 W ys _ _ _ c1 c2 hW' => ⟨fg2, hk fg2 W (rs ++ ys) get_app c1 c2 hW'⟩

/-- **`ConvPre` holds** of every table: the `max` scan over `kseen`'s groups (`zMax_ok`), as `canOK_total`. -/
theorem convPre_total {A B : Obj} (R : Tab A B) : ConvPre R := by
  obtain ⟨z, hz, hr⟩ := zMax_ok R.n
  exact ⟨z, hz, fun _ _ _ _ g _ _ _ hks => hr g (kseen_g hks).1 (kseen_g hks).2⟩

/-- **`InterPre` holds** of every pair: `zMax_ok` and `kseen_g` at the concatenation, as `selPre_total`. -/
theorem interPre_total {A B : Obj} (R S : Tab A B) : InterPre R S := by
  refine ⟨fun C _ _ => (zMax_ok C.n).imp fun _ h => h.1, fun C _ es vs p k g f z _ hz _ _ hks => ?_⟩
  obtain ⟨z', hz', hr⟩ := zMax_ok C.n
  obtain rfl := Except.ok.inj (hz.symm.trans hz')
  exact hr g (kseen_g hks).1 (kseen_g hks).2

/-- The mask `colMap .lt` of `0`/`1` flags holds `0`/`1` words and no null (`inter`'s `keep`), so `whereCol_agree`
    applies, as `notKeep_total` for `diff`'s. -/
theorem interKeep_total (m : USize) (mn mx bits : Enc) (K : USize) (sel : Enc) (hk : colMap .lt m mn mx = .ok bits)
    (hf : Tab.Flags01 m mn mx) (hw : whereCol m bits = .ok (K, sel)) : WhereAgree m K bits sel := by
  obtain ⟨hs, hv⟩ := colMap_get hk
  refine whereCol_agree hs (colMap_closed (op := .lt) (by lockstep) hk).2.2 (fun i hi => ?_) hw
  obtain ⟨v, hv, hi'⟩ := hv i hi
  rcases (hf i hi).1 with h1 | h1 <;> rcases (hf i hi).2 with h2 | h2 <;>
    simp only [Rel.Kernel.Op.eval, h1, h2, Except.ok.injEq] at hv <;> subst hv <;> simp [hi'] <;> decide

/-- **`canon`'s count plus 2 does not wrap**: `canon` answers below `2^63` rows (`Tab.canon_n_lt`, `Tab.canon_n_le`),
    and `h63` puts `USize.size` at `2^64`. -/
theorem canon_n_add2 {A B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {W T : Tab A B} (hW : W.WF)
    (h : W.canon = .ok T) : (T.n + 2).toNat = T.n.toNat + 2 := by
  have h1 := Tab.canon_n_le h hW
  have h2 := Tab.canon_n_lt h
  have hs : 2 ^ 63 < USize.size := h63 ▸ (2 ^ 63 : USize).toNat_lt_size
  have hU : USize.size = 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hp : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (a := 2) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **A `compSel` that answers ran `compGroups`**, whose guard is `CompBitsPre` (`compGroups_lt`). -/
theorem compSel_pre {A B C : Obj} {R : Tab A B} {S : Tab B C} {b : Nat} {U : Tab A C} (h : R.compSel b S = .ok U) :
    CompBitsPre R S := by
  unfold Tab.compSel Tab.compSelM at h
  cases hg : R.compGroups S with
  | error e => rw [hg] at h; nomatch h
  | ok x => exact compGroups_lt hg

/-- **The `∪` arm**: both operands built at `D`, then `unionB` (`unionB_builds`), using `CatOff`, the platform
    bound and `unionPre_total`. The node's body is `Typed` wherever its operands are. -/
theorem nodeSound_join {A B : Obj} (R S : Tm A B) (ihR : NodeSound R) (ihS : NodeSound S) (hc : CatOff)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hTy : ∀ σ, (∀ m D, Typed m (fun _ => True) (nodeB σ D R)) → (∀ m D, Typed m (fun _ => True) (nodeB σ D S)) →
      ∀ m D, Typed m (fun _ => True) (nodeB σ D (.join R S))) : NodeSound (.join R S) := by
  obtain ⟨gtR, TR, bR⟩ := ihR
  obtain ⟨gtS, TS, bS⟩ := ihS
  have hn : ∀ σ D, nodeB σ D (.join R S) = (do unionB (← tabB σ D R) (← tabB σ D S)) := fun σ D => by rw [nodeB]
  have hG : ∀ Γ, Tm.SlotsOk Γ (.join R S) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.join R S)) :=
    fun Γ hs σ hg D => by
    rw [hn]
    exact Grows.bind (by rw [tabB]; exact Grows.funT fun _ => (gtR Γ hs.1 σ hg).1 D) fun r =>
      Grows.bind (by rw [tabB]; exact Grows.funT fun _ => (gtS Γ hs.2 σ hg).1 D) fun s => Grows.unionB r s
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy σ (gtR Γ hs.1 σ hg).2 (gtS Γ hs.2 σ hg).2⟩, fun δ θ K => do (← TR δ θ K).union (← TS δ θ K),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  replace hTy := hTy σ (gtR Γ hs.1 σ hg).2 (gtS Γ hs.2 σ hg).2
  replace hG := hG Γ hs σ hg
  intro K hok hA hB hK U hU
  rw [PlanOk] at hok
  obtain ⟨oR, oS⟩ := hok
  obtain ⟨XR, eR, hU⟩ := GenK.bind_ok hU
  obtain ⟨XS, eS, hU⟩ := GenK.bind_ok hU
  obtain ⟨wR, rR, bXR⟩ := bR Γ hs.1 σ ω ρ θ R0 hg hσ oR hA hB hK XR eR
  obtain ⟨wS, rS, bXS⟩ := bS Γ hs.2 σ ω ρ θ R0 hg hσ oS hA hB hK XS eS
  refine ⟨Tab.union_wf hU wR wS, fun x y h1 h2 h3 =>
    (Tab.union_holds hU wR wS x y).trans (or_congr (rR x y h1 h2 h3) (rS x y h1 h2 h3)),
    fun {D rs fg kk out} hR0 hD hfo hI hkk => ?_⟩
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.join R S) >>= kk) rs out
  rw [tabB]
  refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
  rw [hn, bind_assoc]
  refine bXR hR0 hD hfo hI fun fg2 W1 ys1 _ hE1 ho1 c1 c2 hW1 => ?_
  rw [bind_assoc]
  refine bXS (fun h => get_app (hR0 h)) (hD.mono get_app) ho1 (hE1.2.2 hI) fun fg3 W2 ys2 _ _ ho2 d1 d2 hW2 => ?_
  exact unionB_builds hc h63 A B c1 c2 d1 d2 (mapM_get_app hW1) hW2 hU (unionPre_total XR XS) ho2
    fun fg4 W ys _ _ _ s1 s2 hW => ⟨fg4, hk fg4 W _ (fun h => get_app (get_app (get_app h)))
      (ColsOf.shape A c1 s1) (ColsOf.shape B c2 s2) hW⟩

private theorem except_map_ok {α β : Type} {f : α → β} {x : Except String α} {b : β}
    (h : f <$> x = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => nomatch h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

/-- `GenK.bound {} X`: the context `boundOf` makes of an uncut table, its two sides' nubs and `X` as the pairs. -/
theorem bound_empty {A B : Obj} {X : Tab A B} {dm lm : USize} {d : Vals A dm} {l : Vals B lm}
    (hd : Vals.nub X.key = .ok ⟨dm, d⟩) (hl : Vals.nub X.val = .ok ⟨lm, l⟩) :
    GenK.bound {} X = .ok (X, ⟨some ⟨dm, d⟩, some ⟨lm, l⟩, some X⟩) := by
  simp [GenK.bound, GenK.cut, Tab.dom, Tab.ran, hd, hl]; rfl

/-! ### `Typed` of a node whose children's tables may be the enclosing scope's -/

/-- `tabB` is typed where its node is: its `funT []` splices a body that answers a variable's table, registers of the
    enclosing scope, so nothing is claimed of the answer (`funTOf`, every register below `m` captured). -/
theorem Typed.tabB {σ : Vars} {D : Dom} {A B : Obj} {t : Tm A B} {m : Nat}
    (h : Typed m (fun _ => True) (nodeB σ D t)) : Typed m (fun _ => True) (tabB σ D t) := by
  rw [Plan.tabB]
  refine (Typed.funTOf (S := List.range m) (Ts := []) (fun a ha => by simp at ha) fun _ _ =>
    h.mono fun U _ a _ => ?_).mono fun _ _ => trivial
  by_cases ha : m ≤ a
  · exact .inl ha
  · exact .inr (List.mem_range.2 (by omega))

/-! ### `nubB`, `canonT`, `boundOf` on a table anywhere, also below `m`

`nubBoundB`'s `guard` reads the count `n` untyped, after its `decLt` call typed it: `TypedE m n` carries that across
the instructions (`TypedE.bindT`). The nub itself is a plan function never spliced (`Pushes.nubBody`), so its `apply`
types the operands (`Typed.funTNS`). -/

theorem guard_run (c : Nat) (msg : String) (as : Array Nat) (is : Array Instr) (n : Nat) (fs gs : Array Fun) (pre : Pre) :
    (Plan.guard c msg as).run (is, n, fs, gs, pre) =
      .ok ((), (is.push (.ite c [] #[] [.fail msg as] #[]), n, fs, gs, pre)) := rfl

/-- `guard` on a bit above `m` leaves `D` open: its `fail` reads `as`, typing none of them. -/
theorem TypedE.guard {m c : Nat} {D : Nat → Prop} {msg : String} {as : Array Nat} (hc : m ≤ c)
    (has : ∀ a ∈ as, m ≤ a ∨ D a) :
    TypedE m D false (fun _ : Unit => True) (Plan.guard c msg as) := fun is n fs gs pre x s' hm h => by
  rw [guard_run] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  refine ⟨#[.ite c [] #[] [.fail msg as] #[]], #[], rfl, by simp, by simp, trivial,
    fun y a ha hlt => .inl ⟨rfl, ?_⟩, fun h => by cases h⟩
  simp [readsB, reads] at ha
  rcases ha with rfl | ⟨ha, -⟩
  · omega
  · exact (has a ha).resolve_left (by omega)

/-- `Typed.call1Of` closing `D`, all of them the call's arguments: the kernel's declaration types them. -/
theorem TypedE.call1Of {m : Nat} {D : Nat → Prop} {k : Kernel} {args : Array Nat}
    (h : ∀ fs, ∀ a ∈ args, a < m → ∃ t, useTy fs a (.call k.sym args) = some t) (hd : ∀ d, D d → d ∈ args) :
    TypedE m D true (fun r => m ≤ r) (Plan.call1 k args) := fun is n fs gs pre x s' hm hr => by
  by_cases hk : k.res.size = 1
  · have e : (Plan.call1 k args).run (is, n, fs, gs, pre) =
        .ok (n, (is.push (.call k.sym args), n + 1, fs, gs, pre)) := by
      unfold Plan.call1; simp [hk]; rfl
    rw [e] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
    refine ⟨#[.call k.sym args], #[], rfl, by simp, by simp, hm, fun y a ha hlt => .inr ?_, fun _ d hD hlt y => ?_⟩
    · simp only [readsB, List.append_nil] at ha
      obtain ⟨t, ht⟩ := h (fs ++ y) a (by simp [reads] at ha; exact Array.mem_def.2 ha.1) hlt
      exact ⟨t, by show (useTy _ a _ <|> none) = some t; rw [ht]; rfl⟩
    · obtain ⟨t, ht⟩ := h (fs ++ y) d (hd d hD) hlt
      exact ⟨t, by show (useTy _ d _ <|> none) = some t; rw [ht]; rfl⟩
  · unfold Plan.call1 at hr
    simp [hk, throwThe, MonadExceptOf.throw, MonadExcept.throw, Functor.map, Except.map, err_bind_eq] at hr

/-- `Typed.nubBoundB` at a count anywhere: its `decLt` call types `n`, which the `guard`'s `fail` then reads. -/
theorem Typed.nubBoundBAny {m : Nat} (n : Nat) : Typed m (fun _ => True) (Plan.nubBoundB n) := by
  unfold Plan.nubBoundB
  refine TypedE.typed (D := (· = n)) ((Typed.lit _).toE.bind fun l hl =>
    (TypedE.call1Of ?_ fun d hd => by simp [show d = n from hd]).bindT fun g hg =>
    TypedE.guard hg fun a ha => .inr (by simpa using ha))
  intro fs a ha _
  obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem (l := [n, l]) (by simpa using ha)
  simp only [List.length_cons, List.length_nil] at hjl
  simp only [useTy, hj, Option.bind_some]
  rcases j with _ | _ | j <;> first | exact absurd hjl (by omega) | exact ⟨_, by with_unfolding_all rfl⟩

/-- `ascSeenB` pushes its `listB`'s first `ctor` (or the `apply` of its plan function). -/
theorem Pushes.ascSeenB (n : Nat) (cs : Cols) : Pushes 1 (Plan.ascSeenB n cs) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  unfold Plan.ascSeenB
  refine (Pushes.bind (k := 1) (l := 0) (Pushes.funV fun n' X _ => ?_) fun T => Pushes.typed (Q := fun _ => True) ?_).le
    (by omega)
  · refine Pushes.bind (k := 1) (l := 0) ?_ fun r => Pushes.typed (Q := fun _ => True) ?_
    · unfold Plan.ascSeenB.ascSeenOnB
      refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.keysL (m := 0) (z n') X fun a _ => z a))
        fun ks => ?_
      refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapM (m := 0) (Q := fun r => 0 ≤ r)
        (f := fun p : Nat × Nat => match p with | (k, e) => Plan.ctorB 0 #[k, e] #[]) fun p _ => by
          rcases p with ⟨k, e⟩; exact Typed.ctorB (fun a _ => z a) (fun a _ => z a) 0)) fun els => ?_
      refine Pushes.bind (k := 1) (l := 0) ?_ fun l => Pushes.typed (Q := fun _ => True) ?_
      · unfold Plan.listB
        exact Pushes.bind (k := 1) (l := 0) (Pushes.emit1 _) fun l0 => Pushes.typed (Typed.foldrM (m := 0)
          (P := fun r => 0 ≤ r) _ (fun x _ l _ => Typed.ctorB (fun a _ => z a) (fun a _ => z a) 1) l0 (z _))
      · exact (Typed.callK fun a _ => z a).bind fun sp hsp => (Typed.nth hsp 0 "kasc").bind fun s0 hs0 =>
          (Typed.sortedB _ s0 hs0 (fun _ _ => ⟨z _, z _⟩)).bind fun sorted hsorted =>
          (Typed.seenB (z n') hsorted).bind fun r _ => (Typed.nth hsp 1 "kasc").bind fun _ _ => Typed.pure trivial
    · obtain ⟨k, g, f, p⟩ := r
      exact Typed.pure trivial
  · split
    · exact Typed.pure (Q := fun _ => True) trivial
    · exact Typed.throw _

/-- The body `nubB` hands `funV` pushes `ascSeenB`'s instruction and its `gatherB` call: never spliced. -/
theorem Pushes.nubBody (n : Nat) (cs : Cols) : Pushes 2 (do
      let (k, _, f, p) ← Plan.ascSeenB n cs
      Pure.pure ⟨k, ← Plan.gatherCols k (← Plan.gatherB k f n p) n cs, []⟩ : Bld TabB) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  refine Pushes.bind (k := 1) (l := 1) (Pushes.ascSeenB n cs) fun r => ?_
  obtain ⟨k, g, f, p⟩ := r
  dsimp only
  exact (Pushes.bind (l := 0) (Pushes.call1 _ _) fun q => Pushes.typed
    ((Typed.gatherCols (m := 0) (ix := q) (z _) n cs (z _) fun a _ => z a).bind fun _ _ =>
      Typed.pure (Q := fun _ => True) trivial)).le (by omega)

/-- `Typed.nubB` on a count and columns anywhere: the answer is new registers. -/
theorem Typed.nubBAny {m : Nat} (n : Nat) (cs : Cols) :
    Typed m (fun r : Nat × Cols => m ≤ r.1 ∧ AllGe m (Cols.regs r.2)) (Plan.nubB n cs) := by
  unfold Plan.nubB Plan.nubFunB Plan.funV
  refine (Typed.nubBoundBAny n).bind fun _ _ => (Typed.funTNS (fun Us hU => ?_) fun Us n' fg U s' h => ?_).bind
    fun T hT => Typed.pure ⟨hT _ (by simp [TabB.regs]), fun a ha => hT a (by simp [TabB.regs, Cols.regs_append, ha])⟩
  · rcases Us with _ | ⟨T, Us⟩
    · exact Typed.throw _
    · exact (Typed.nubBody T.key (hU _ (by simp [TabB.regs]))
        fun a ha => hU a (by simp [TabB.regs, Cols.regs_append, ha])).mono fun _ _ => trivial
  · rcases Us with _ | ⟨T, Us⟩ <;> dsimp only at h
    · exact Pushes.ns (Pushes.throw _) h
    · exact Pushes.ns (Pushes.nubBody T.n T.key) h

/-- `Typed.canonT` on a table anywhere. -/
theorem Typed.canonTAny {m : Nat} (T : TabB) : Typed m (fun U => AllGe m U.regs) (Plan.canonT T) := by
  unfold Plan.canonT
  refine (Typed.nubBAny T.n (T.key ++ T.val)).bind fun r hr => ?_
  obtain ⟨k, cs⟩ := r
  refine Typed.pure fun a ha => ?_
  simp [TabB.regs] at ha
  rcases ha with rfl | ha
  · exact hr.1
  · exact hr.2 a ha

theorem Typed.boundOfAny {m : Nat} (T : TabB) : Typed m (fun _ => True) (Plan.boundOf T) := by
  unfold Plan.boundOf Plan.domOf
  exact (Typed.nubBAny _ _).bind fun _ _ => (Typed.nubBAny _ _).bind fun _ _ => Typed.pure trivial

/-- `bldSound_sel`'s node grows the state where its operands and `fin` do. -/
theorem Grows.selNode {σ : Vars} {A B : Obj} {R S : Tm A B} (d : Bool) (fin : TabB → TabB → Bld TabB)
    (gR : ∀ D, Grows I (nodeB σ D R)) (gS : ∀ D, Grows I (nodeB σ D S)) (gf : ∀ r s, Grows I (fin r s)) (D : Dom) :
    Grows I (do
      let r ← Plan.tabB σ D R; fin r (← Plan.tabB σ (← if d then Plan.boundOf r else Pure.pure D) S)) := by
  refine Grows.bind (by rw [Plan.tabB]; exact Grows.funT fun _ => gR D) fun r => Grows.bind ?_ fun D' =>
    Grows.bind (by rw [Plan.tabB]; exact Grows.funT fun _ => gS D') fun s => gf r s
  split
  · unfold Plan.boundOf Plan.domOf
    exact (Grows.nubB _ _).bind fun _ => (Grows.nubB _ _).bind fun _ => Grows.pure _
  · exact Grows.pure _

/-- `bldSound_sel`'s node is typed where its operands and `fin` are, on tables anywhere (`Typed.tabB`). -/
theorem Typed.selNode {σ : Vars} {A B : Obj} {R S : Tm A B} (d : Bool) (fin : TabB → TabB → Bld TabB)
    (hR : ∀ m D, Typed m (fun _ => True) (nodeB σ D R)) (hS : ∀ m D, Typed m (fun _ => True) (nodeB σ D S))
    (hf : ∀ m r s, Typed m (fun _ => True) (fin r s)) (m : Nat) (D : Dom) :
    Typed m (fun _ => True) (do
      let r ← Plan.tabB σ D R; fin r (← Plan.tabB σ (← if d then Plan.boundOf r else Pure.pure D) S)) := by
  refine (Typed.tabB (hR m D)).bind fun r _ => Typed.bind (Q := fun _ => True) ?_ fun D' _ =>
    (Typed.tabB (hS m D')).bind fun s _ => hf m r s
  split
  · exact Typed.boundOfAny r
  · exact Typed.pure trivial

/-- **A node that builds `R` at `D`, then `S` at `boundOf` of `R`'s table where `d` (`GenK.bound {}`: the node does not
    cut `R` to `K`), else at `D`, then `fin` of the two** (`−`, and `∩` in either order), `fin` building `op`, whose
    pairs are `R`'s where `ψ` of `S`'s holds (`boundOf`'s kernel facts by `zMax_ok`). `S`'s table represents `S` on
    `R`'s pairs, all `op` reads of it. The successful run yields both nubs when `S` runs on demand. -/
theorem bldSound_sel {Γ : Slots} {A B : Obj} {R S t : Tm A B} {σ : Vars} {ρ : Rel.Lang.Val} {R0 : Array Val}
    {TR TS : Known A B → Except String (Tab A B)} (d : Bool) (fin : TabB → TabB → Bld TabB)
    (op : Tab A B → Tab A B → Except String (Tab A B)) (ψ : Prop → Prop)
    (hok : ∀ {s}, PlanOk σ ω s t → PlanOk σ ω s R ∧ (d = true → PlanOk σ ω (true, true, true) S) ∧
      (d = false → PlanOk σ ω s S))
    (hn : ∀ D, nodeB σ D t = (do let r ← tabB σ D R; fin r (← tabB σ (← if d then boundOf r else pure D) S)))
    (bR : BldSound Γ R0 (PlanOk σ ω · R) (fun D => tabB σ D R) (R.den ρ) TR)
    (bS : BldSound Γ R0 (PlanOk σ ω · S) (fun D => tabB σ D S) (S.den ρ) TS)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hwf : ∀ {X Y U}, op X Y = .ok U → X.WF → Y.WF → U.WF)
    (hhold : ∀ {X Y U}, op X Y = .ok U → X.WF → Y.WF → ∀ x y, U.Holds x y ↔ X.Holds x y ∧ ψ (Y.Holds x y))
    (hden : ∀ x y, t.den ρ x y ↔ R.den ρ x y ∧ ψ (S.den ρ x y))
    (hfin : ∀ {X Y U : Tab A B} {W1 W2 : TabB} {rs : Array Val} {fg : Array Fun × Array Fun}
      {kt : TabB → Bld (Array Nat)} {ot : Array Val}, op X Y = .ok U → X.WF → Y.WF → ColsOf A W1.key →
      ColsOf B W1.val → ColsOf A W2.key → ColsOf B W2.val → TabHolds W1 X rs → TabHolds W2 Y rs → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt (Slots.Ok Γ) fg fg2 →
        Ordered fg2.1 → ColsOf A W.key → ColsOf B W.val → TabHolds W U (rs ++ ys) →
        ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kt W) (rs ++ ys) ot) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (fin W1 W2 >>= kt) rs ot)
    (hG : ∀ D, Grows (Slots.Ok Γ) (nodeB σ D t)) (hTy : ∀ m D, Typed m (fun _ => True) (nodeB σ D t)) :
    BldSound Γ R0 (PlanOk σ ω · t) (fun D => tabB σ D t) (t.den ρ)
      (fun K => do let X ← TR K; op X (← TS (← if d then Prod.snd <$> GenK.bound {} X else pure K))) := by
  intro K hok' hA hB hK U hU
  obtain ⟨oR, oSt, oSf⟩ := hok hok'
  obtain ⟨XR, eR, hU⟩ := GenK.bind_ok hU
  obtain ⟨KS, eKS, hU⟩ := GenK.bind_ok hU
  obtain ⟨XS, eS, hU⟩ := GenK.bind_ok hU
  obtain ⟨wR, rR, bXR⟩ := bR oR hA hB hK XR eR
  have hbound : d = true → ∃ (dm : USize) (dv : Vals A dm) (lm : USize) (lv : Vals B lm),
      Vals.nub XR.key = .ok ⟨dm, dv⟩ ∧ Vals.nub XR.val = .ok ⟨lm, lv⟩ ∧
      KS = ⟨some ⟨dm, dv⟩, some ⟨lm, lv⟩, some XR⟩ := by
    intro hd
    subst d
    simp only [↓reduceIte] at eKS
    obtain ⟨⟨T, Kb⟩, hb, e⟩ := except_map_ok eKS
    subst KS
    have hb' : (do
      let d ← XR.dom
      let l ← XR.ran
      pure (XR, (⟨some ⟨d.n, d.key⟩, some ⟨l.n, l.key⟩, some XR⟩ : Known A B))) = .ok (T, Kb) := hb
    obtain ⟨D, hD, hb'⟩ := GenK.bind_ok hb'
    obtain ⟨L, hL, hb'⟩ := GenK.bind_ok hb'
    cases hb'
    unfold Tab.dom at hD
    unfold Tab.ran at hL
    obtain ⟨⟨dm, dv⟩, hdk, hD⟩ := except_map_ok hD
    obtain ⟨⟨lm, lv⟩, hdl, hL⟩ := except_map_ok hL
    cases hD
    cases hL
    exact ⟨dm, dv, lm, lv, hdk, hdl, rfl⟩
  -- `S` represents its meaning on `XR`'s pairs inside `K`.
  have hctx : PlanOk σ ω KS.shape S ∧ KS.WF ∧
      ∀ x y, K.den.1 x x → K.den.2 y y → K.on x y → XR.Holds x y → KS.den.1 x x ∧ KS.den.2 y y ∧ KS.on x y := by
    cases d with
    | true =>
      obtain ⟨dm, dv, lm, lv, hdk, hdl, rfl⟩ := hbound rfl
      refine ⟨oSt rfl, ⟨Vals.nub_wf hdk wR.1, Vals.nub_wf hdl wR.2, wR⟩, fun x y _ _ _ ⟨i, hx, hy⟩ => ?_⟩
      obtain ⟨j, hj⟩ := (Vals.nub_rows hdk wR.1 x).2 ⟨i, hx⟩
      obtain ⟨j', hj'⟩ := (Vals.nub_rows hdl wR.2 y).2 ⟨i, hy⟩
      exact ⟨⟨j, hj.symm, hj.symm⟩, ⟨j', hj'.symm, hj'.symm⟩, ⟨i, hx, hy⟩⟩
    | false =>
      obtain rfl : KS = K := (Except.ok.inj eKS).symm
      exact ⟨oSf rfl, hK, fun x y h1 h2 h3 _ => ⟨h1, h2, h3⟩⟩
  obtain ⟨oS, wKS, hKS⟩ := hctx
  obtain ⟨wS, rS, bXS⟩ := bS oS hA hB wKS XS eS
  refine ⟨hwf hU wR wS, fun x y h1 h2 h3 => ?_,
    fun {D rs fg kk out} hR0 hD hfo hI hkk => ?_⟩
  · show U.Holds x y ↔ t.den ρ x y
    rw [hhold hU wR wS, hden, ← rR x y h1 h2 h3]
    refine and_congr_right fun hxy => ?_
    obtain ⟨k1, k2, k3⟩ := hKS x y h1 h2 h3 hxy
    rw [show XS.Holds x y ↔ S.den ρ x y from rS x y k1 k2 k3]
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D t >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
    rw [hn]; simp only [bind_assoc]
    refine bXR hR0 hD hfo hI fun fg1 W1 ys1 _ hE1 ho1 c1 c2 hW1 => ?_
    -- `S`'s table in its context, then `diffB` of the two
    have fin : ∀ (D' : Dom) (ys2 : Array Val) (fg2 : Array Fun × Array Fun), Ordered fg2.1 → Slots.Ok Γ fg2 →
        DomHolds D' KS ((rs ++ ys1) ++ ys2) →
        ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (tabB σ D' S >>= fun s => fin W1 s >>= kt) ((rs ++ ys1) ++ ys2) ot :=
      fun D' ys2 fg2 ho2 hI2 hD' => bXS (fun h => get_app (get_app (hR0 h))) hD' ho2 hI2
        fun fg3 W2 ys3 _ _ ho3 d1 d2 hW2 => hfin hU wR wS c1 c2 d1 d2 (mapM_get_app (mapM_get_app hW1)) hW2 ho3
          fun fg4 W ys _ _ _ s1 s2 hW => ⟨fg4, hk fg4 W _ (fun h => get_app (get_app (get_app (get_app h)))) s1 s2 hW⟩
    cases d with
    | false =>
      obtain rfl : KS = K := (Except.ok.inj eKS).symm
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      obtain ⟨fg', hB'⟩ := fin D #[] fg1 ho1 (hE1.2.2 hI) (by rw [Array.append_empty]; exact hD.mono get_app)
      exact ⟨fg', by rw [Array.append_empty] at hB'; exact hB'⟩
    | true =>
      obtain ⟨dm, dv, lm, lv, hdk, hdl, rfl⟩ := hbound rfl
      obtain ⟨z, hz, hzs⟩ := zMax_ok XR.n
      have hsc : ∀ {C : Obj} (x : Vals C XR.n) es vs p k g f,
          ValsB.cols x = .ok es → kasc XR.n es = .ok (vs, p) →
          kseen XR.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
          ∃ r, kscan .max false .i64 .i64 XR.n (some z) [(XR.n, z), (XR.n, g)] [] [] = .ok r :=
        fun _ _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2
      have e1 : W1.regs = W1.n :: (Cols.regs W1.key ++ Cols.regs W1.val) := by simp [TabB.regs, Cols.regs_append]
      have h1 := hW1
      rw [TabHolds, e1, tabVals] at h1
      obtain ⟨hn1, hkv⟩ := mapM_get_cons h1
      obtain ⟨hx1, hy1⟩ := mapM_split (ColsOf.regs_length c1 XR.key) hkv
      simp only [↓reduceIte]
      exact boundOf_builds A B h63 c1 c2 hn1 hx1 hy1 hdk hdl hz (hsc XR.key) (hsc XR.val) ho1
        fun fg2 k1 cc1 k2 cc2 ys2 _ hE2 ho2 s1 s2 r1 r2 => by
          obtain ⟨a1, a2⟩ := mapM_get_cons r1
          obtain ⟨b1, b2⟩ := mapM_get_cons r2
          exact fin _ ys2 fg2 ho2 (hE2.2.2 (hE1.2.2 hI)) ⟨⟨a1, ColsOf.shape A c1 s1, a2⟩, ⟨b1, ColsOf.shape B c2 s2, b2⟩,
            ⟨c1, c2, mapM_get_app hW1⟩⟩

/-- **The `−` arm**: `bldSound_sel` at the demand bit of `S`, with `diffB`, `Tab.diff` and `¬`. The node's body is
    `Typed` wherever its operands are. -/
theorem nodeSound_diff {A B : Obj} (R S : Tm A B) (ihR : NodeSound R) (ihS : NodeSound S) (hT : TagOff)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hTy : ∀ σ, (∀ m D, Typed m (fun _ => True) (nodeB σ D R)) → (∀ m D, Typed m (fun _ => True) (nodeB σ D S)) →
      ∀ m D, Typed m (fun _ => True) (nodeB σ D (.diff R S))) : NodeSound (.diff R S) := by
  obtain ⟨gtR, TR, bR⟩ := ihR
  obtain ⟨gtS, TS, bS⟩ := ihS
  have hG : ∀ Γ, Tm.SlotsOk Γ (.diff R S) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.diff R S)) :=
    fun Γ hs σ hg D => by
    rw [nodeB]
    exact Grows.selNode _ diffB (gtR Γ hs.1 σ hg).1 (gtS Γ hs.2 σ hg).1
      (fun r s => by rw [diffB]; exact Grows.selectB (fun m _ mx => Grows.mapB .not m mx mx _ _ _ _) r s) D
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy σ (gtR Γ hs.1 σ hg).2 (gtS Γ hs.2 σ hg).2⟩,
    fun δ θ K => do
      let X ← TR δ θ K; X.diff (← TS δ θ (← if S.dem δ [] true then Prod.snd <$> GenK.bound {} X else pure K)),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  exact bldSound_sel _ diffB Tab.diff Not (fun h => by rw [PlanOk] at h; exact h) (fun D => by rw [nodeB])
    (bR Γ hs.1 σ ω ρ θ R0 hg hσ) (bS Γ hs.2 σ ω ρ θ R0 hg hσ) h63 (fun hU wX wY => Tab.diff_wf hU wX wY)
    (fun hU wX wY => Tab.diff_holds hU wX wY) (fun _ _ => Iff.rfl)
    (@fun X Y _ _ _ _ _ _ _ hU _ _ c1 c2 d1 d2 h1 h2 ho hk => diffB_builds hT h63 A B c1 c2 d1 d2 h1 h2 hU
      (selPre_total X Y).1 (selPre_total X Y).2.1 (selPre_total X Y).2.2 ho fun fg4 W ys e1 e2 e3 s1 s2 hW =>
        hk fg4 W ys e1 e2 e3 (ColsOf.shape A c1 s1) (ColsOf.shape B c2 s2) hW)
    (hG Γ hs σ hg) (hTy σ (gtR Γ hs.1 σ hg).2 (gtS Γ hs.2 σ hg).2)

/-- A table's registers read with its sides swapped hold its converse's sides (`Tab.conv` before `canon`). -/
theorem TabHolds.swap {A B : Obj} {T : TabB} {X : Tab A B} {rs : Array Val} (hk : ColsOf A T.key)
    (h : TabHolds T X rs) : TabHolds ⟨T.n, T.val, T.key⟩ (⟨X.n, X.val, X.key⟩ : Tab B A) rs := by
  simp only [TabHolds, tabVals, TabB.regs, Cols.regs_append] at h ⊢
  obtain ⟨hn, hx⟩ := mapM_get_cons h
  obtain ⟨h1, h2⟩ := mapM_split (ColsOf.regs_length hk X.key) hx
  simp only [List.mapM_cons, hn, List.mapM_append, h2, h1]
  rfl

/-- `R°`'s plan context, `D` with its sides and pairs turned over, holds `R°`'s code context turned over
    (`Known.WF.conv`'s). -/
theorem DomHolds.conv {A B : Obj} {D : Dom} {K : Known B A} {rs : Array Val} (h : DomHolds D K rs) :
    DomHolds ⟨D.ran, D.dom, D.pairs.map fun p => ⟨p.n, p.val, p.key⟩⟩
      (⟨K.ran, K.dom, K.pairs.map fun p => ⟨p.n, p.val, p.key⟩⟩ : Known A B) rs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  revert h3
  cases D.pairs <;> cases K.pairs <;> first | exact id | exact fun ⟨a, b, c⟩ => ⟨b, a, TabHolds.swap a c⟩

/-- **The `°` arm** (`R` neither `inl` nor `inr`, which `nodeB` matches first): `R` built in the context turned over
    (`DomHolds.conv`), then `canonT` of its table swapped (`convT_builds`), whose table is `Tab.conv` of `R`'s
    (`convPre_total`). The body is `Typed` wherever `R` is, including when `R`'s table lies below `m` (`Typed.canonTAny`). -/
theorem nodeSound_conv {A B : Obj} (R : Tm A B) (ih : NodeSound R)
    (hi : ∀ C, B = A.sum C → R.conv ≍ (Tm.inl (A := A) (B := C)).conv → False)
    (hr : ∀ C, B = C.sum A → R.conv ≍ (Tm.inr (A := C) (B := A)).conv → False)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.conv R) := by
  obtain ⟨gtR, TR, bR⟩ := ih
  have hn : ∀ σ (D : Dom), nodeB σ D (.conv R) = (do
      let r ← tabB σ ⟨D.ran, D.dom, D.pairs.map fun p => ⟨p.n, p.val, p.key⟩⟩ R; canonT ⟨r.n, r.val, r.key⟩) :=
    fun σ D => nodeB.eq_15 σ D _ _ R hi hr
  have hG : ∀ Γ, Tm.SlotsOk Γ (.conv R) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.conv R)) :=
    fun Γ hs σ hg D => by
    rw [hn]; exact Grows.bind (by rw [tabB]; exact Grows.funT fun _ => (gtR Γ hs σ hg).1 _) fun r => Grows.canonT _
  have hTy : ∀ σ, (∀ m D, Typed m (fun _ => True) (nodeB σ D R)) →
      ∀ m D, Typed m (fun _ => True) (nodeB σ D (.conv R)) := fun σ hR m D => by
    rw [hn]; exact (Typed.tabB (hR m _)).bind fun r _ => (Typed.canonTAny _).mono fun _ _ => trivial
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy σ (gtR Γ hs σ hg).2⟩,
    fun δ θ K => TR δ θ ⟨K.ran, K.dom, K.pairs.map fun p => ⟨p.n, p.val, p.key⟩⟩ >>= Tab.conv,
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  replace hTy := hTy σ (gtR Γ hs σ hg).2
  replace hG := hG Γ hs σ hg
  intro K hok hB hA hK U hU
  obtain ⟨XR, eR, hU⟩ := GenK.bind_ok hU
  have hok' : PlanOk σ ω (K.shape.2.1, K.shape.1, K.shape.2.2) R := by
    rw [← PlanOk.eq_7 σ ω K.shape _ _ R hi hr]; exact hok
  have hsh : (⟨K.ran, K.dom, K.pairs.map fun p => ⟨p.n, p.val, p.key⟩⟩ : Known A B).shape =
      (K.shape.2.1, K.shape.1, K.shape.2.2) := by
    simp [Rel.Known.shape]
  obtain ⟨wR, rR, bXR⟩ := bR Γ hs σ ω ρ θ R0 hg hσ (hsh ▸ hok') hA hB hK.conv XR eR
  obtain ⟨z, hz, hsc⟩ := convPre_total XR
  refine ⟨Tab.conv_wf hU wR, fun x y h1 h2 h3 => (Tab.conv_holds hU wR x y).trans (rR y x h2 h1 ?_),
    fun {D rs fg kk out} hR0 hD hfo hI hkk => ?_⟩
  · revert h3; obtain ⟨_, _, _ | p⟩ := K <;> first | exact id | exact fun ⟨i, e1, e2⟩ => ⟨i, e2, e1⟩
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.conv R) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
    rw [hn, bind_assoc]
    refine bXR hR0 hD.conv hfo hI fun fg2 W ys _ _ ho c1 c2 hW => ?_
    exact convT_builds h63 c1 c2 hW hU hz hsc ho fun fg3 V ys2 _ _ _ s1 s2 hV =>
      ⟨fg3, hk fg3 V _ (fun h => get_app (get_app h)) (ColsOf.shape B c2 s1) (ColsOf.shape A c1 s2) hV⟩

/-- **Every `°` node**: `inl°`, `inr°` by their own arms (`hInl`, `hInr`), every other operand by `nodeSound_conv`. -/
theorem nodeSound_convAll {A B : Obj} (R : Tm A B) (ih : NodeSound R)
    (hInl : ∀ {A B : Obj}, NodeSound (Tm.inl (A := A) (B := B)).conv)
    (hInr : ∀ {A B : Obj}, NodeSound (Tm.inr (A := A) (B := B)).conv)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.conv R) := by
  by_cases hi : ∀ C, B = A.sum C → R.conv ≍ (Tm.inl (A := A) (B := C)).conv → False
  · by_cases hr : ∀ C, B = C.sum A → R.conv ≍ (Tm.inr (A := C) (B := A)).conv → False
    · exact nodeSound_conv R ih hi hr h63
    obtain ⟨C, hC⟩ := Classical.not_forall.1 hr
    obtain ⟨rfl, hC⟩ := Classical.not_imp.1 hC
    obtain ⟨e, -⟩ := Classical.not_imp.1 hC
    cases eq_of_heq e
    exact hInr
  obtain ⟨C, hC⟩ := Classical.not_forall.1 hi
  obtain ⟨rfl, hC⟩ := Classical.not_imp.1 hC
  obtain ⟨e, -⟩ := Classical.not_imp.1 hC
  cases eq_of_heq e
  exact hInl

/-- A child built closed (`{}`, `nodeB`'s divisions and fixed points) holds its meaning exactly: `Reps` at the empty
    context admits every pair, and `DomHolds {} {}` holds in every registers. -/
theorem bldSound_top {Γ : Slots} {O P : Obj} {R0 : Array Val} {σ : Vars} {T : Tm O P} {ρ : Rel.Lang.Val}
    {F : Known O P → Except String (Tab O P)}
    (bT : BldSound Γ R0 (PlanOk σ ω · T) (fun D => tabB σ D T) (T.den ρ) F) (ok : PlanOk σ ω .none T)
    (hO : ∃ c, ColsOf O c) (hP : ∃ c, ColsOf P c) {X : Tab O P} (e : F {} = .ok X) :
    X.WF ∧ rep X = T.den ρ ∧ ∀ {rs : Array Val} {fg : Array Fun × Array Fun}
      {kk : TabB → Bld (Array Nat)} {out : Array Val}, Extends R0 rs → Ordered fg.1 → Slots.Ok Γ fg →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf O W.key → ColsOf P W.val → TabHolds W X (rs ++ ys) →
        ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (tabB σ {} T >>= kk) rs out := by
  obtain ⟨w, r, b⟩ := bT (K := {}) ok hO hP ⟨trivial, trivial, trivial⟩ X e
  exact ⟨w, funext fun x => funext fun y => propext (r x y (by simp [Rel.Known.den, Rel.Core.Rel.id])
    (by simp [Rel.Known.den, Rel.Core.Rel.id]) (by simp [Rel.Known.on])),
    fun hR hfo hI hkk => b (D := {}) hR ⟨trivial, trivial, trivial⟩ hfo hI hkk⟩

/-- `canonT_builds`' kernel facts hold of every table (`zMax_ok`, `kseen_g`). -/
theorem CanPre.total {A B : Obj} (P : Tab A B) : CanPre P :=
  let ⟨z, hz, hzs⟩ := zMax_ok P.n
  ⟨z, hz, fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2⟩

theorem Grows.rdivB (R S UA UB : TabB) : Grows I (Plan.rdivB R S UA UB) := by
  unfold Plan.rdivB Plan.convB
  refine (Grows.canonT _).bind fun Sc => (Grows.canonT _).bind fun Rc => Grows.bind ?_ fun _ => Grows.canonT _
  rw [ldivSelB_eq]
  exact Grows.funT4 (Grows.ldivSelBody Grows.ldivOfB _) Sc Rc UB UA

/-- **The right division arm**: the four operands built closed, then `rdivB` (`rdivB_builds` over
    `ldivSelB_builds`). The successful run supplies the two converses, the left division and the final converse.
    The guarded selector supplies the row bounds needed by the division builder. -/
theorem nodeSound_rdiv {A B C : Obj} (R : Tm A C) (S : Tm B C) (UA : Tm A A) (UB : Tm B B)
    (iR : NodeSound R) (iS : NodeSound S) (iA : NodeSound UA) (iB : NodeSound UB)
    (hT : TagOff) (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (hbits : Tab.bitsMax < 2 ^ 32) :
    NodeSound (.rdiv R S UA UB) := by
  obtain ⟨gtR, TR, bR⟩ := iR
  obtain ⟨gtS, TS, bS⟩ := iS
  obtain ⟨gtA, TA, bA⟩ := iA
  obtain ⟨gtB, TB, bB⟩ := iB
  have hn : ∀ σ D, nodeB σ D (.rdiv R S UA UB) =
      (do rdivB (← tabB σ {} R) (← tabB σ {} S) (← tabB σ {} UA) (← tabB σ {} UB)) := fun σ D => by rw [nodeB]
  have gt : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] σ {O P : Obj} (T : Tm O P), (∀ D, Grows I (nodeB σ D T)) → Grows I (tabB σ {} T) := fun σ _ _ T g => by
    rw [tabB]; exact Grows.funT fun _ => g {}
  have hG : ∀ Γ, Tm.SlotsOk Γ (.rdiv R S UA UB) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.rdiv R S UA UB)) :=
    fun Γ hs σ hg D => by
    rw [hn]
    exact Grows.bind (gt σ R (gtR Γ hs.1 σ hg).1) fun r => Grows.bind (gt σ S (gtS Γ hs.2.1 σ hg).1) fun s =>
      Grows.bind (gt σ UA (gtA Γ hs.2.2.1 σ hg).1) fun a => Grows.bind (gt σ UB (gtB Γ hs.2.2.2 σ hg).1) fun b => Grows.rdivB r s a b
  -- the operands' tables may lie below `m`: the two `convB` are `canonT` anywhere (`Typed.canonTAny`), and
  -- `funT4`'s body is never spliced (`Pushes.ldivSelBody`)
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.rdiv R S UA UB) → ∀ σ, VarsGrow Γ σ → ∀ m D, Typed m (fun _ => True) (nodeB σ D (.rdiv R S UA UB)) :=
    fun Γ hs σ hg m D => by
    have h0 : ∀ l : List Nat, AllGe 0 l := fun l a _ => Nat.zero_le a
    rw [hn]
    refine (Typed.tabB ((gtR Γ hs.1 σ hg).2 m {})).bind fun r _ => (Typed.tabB ((gtS Γ hs.2.1 σ hg).2 m {})).bind fun s _ =>
      (Typed.tabB ((gtA Γ hs.2.2.1 σ hg).2 m {})).bind fun ua _ => (Typed.tabB ((gtB Γ hs.2.2.2 σ hg).2 m {})).bind fun ub _ => ?_
    unfold Plan.rdivB Plan.convB
    refine (Typed.canonTAny _).bind fun sc _ => (Typed.canonTAny _).bind fun rc _ => ?_
    rw [ldivSelB_eq]
    refine (Typed.bind (Typed.funT4 (fun hR hS hB hC => (Typed.ldivSelBody _ (fun hR hS hB hC =>
      (Typed.ldivOfB hR hS hB hC).mono fun _ _ => trivial) (fun R S B C n fg U s' h => Pushes.ns (Pushes.ldivOfB R S B C) h)
      hR hS hB hC).mono fun _ _ => trivial) fun R S B C n fg U s' h => Pushes.ns (Pushes.ldivSelBody
      (fun R S B C => (Typed.ldivOfB (h0 _) (h0 _) (h0 _) (h0 _)).mono fun _ _ => trivial) Pushes.ldivOfB _ R S B C) h)
      fun L _ => Typed.canonTAny _).mono fun _ _ => trivial
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩,
    fun δ θ _ => do
      let r ← TR δ θ {}; let s ← TS δ θ {}; let a ← TA δ θ {}; let b ← TB δ θ {}
      (← Tab.ldivSel Tab.ldivOf Tab.bitsMax (← s.conv) (← r.conv) b a).conv,
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  replace hTy := hTy Γ hs σ hg
  replace hG := hG Γ hs σ hg
  intro K hok hA hB _ U hU
  rw [PlanOk] at hok
  obtain ⟨hC, oR, oS, oA, oB⟩ := hok
  obtain ⟨XR, fR, hU⟩ := GenK.bind_ok hU
  obtain ⟨XS, fS, hU⟩ := GenK.bind_ok hU
  obtain ⟨XA, fA, hU⟩ := GenK.bind_ok hU
  obtain ⟨XB, fB, hU⟩ := GenK.bind_ok hU
  obtain ⟨wR, eR, bXR⟩ := bldSound_top (bR Γ hs.1 σ ω ρ θ R0 hg hσ) oR hA hC fR
  obtain ⟨wS, eS, bXS⟩ := bldSound_top (bS Γ hs.2.1 σ ω ρ θ R0 hg hσ) oS hB hC fS
  obtain ⟨wA, eA, bXA⟩ := bldSound_top (bA Γ hs.2.2.1 σ ω ρ θ R0 hg hσ) oA hA hA fA
  obtain ⟨wB, eB, bXB⟩ := bldSound_top (bB Γ hs.2.2.2 σ ω ρ θ R0 hg hσ) oB hB hB fB
  obtain ⟨Sc, hSc, h⟩ := GenK.bind_ok hU
  obtain ⟨Rc, hRc, h⟩ := GenK.bind_ok h
  obtain ⟨L, hLd, hU'⟩ := GenK.bind_ok h
  have wSc := Tab.conv_wf hSc wS
  have wRc := Tab.conv_wf hRc wR
  have wL := Tab.ldivSel_wf (fun h => Tab.ldivOf_wf h wSc wRc wB wA) hLd wSc wRc wB wA
  refine ⟨Tab.conv_wf hU' wL, fun a b _ _ _ => ?_, fun {D rs fg kk out} hR0 _ hfo hI hkk => ?_⟩
  · have e1 : Sc.Holds = (S.den ρ)° := funext fun c => funext fun b => propext
      ((Tab.conv_holds hSc wS c b).trans (by rw [← eS]; rfl))
    have e2 : Rc.Holds = (R.den ρ)° := funext fun c => funext fun a => propext
      ((Tab.conv_holds hRc wR c a).trans (by rw [← eR]; rfl))
    show U.Holds a b ↔ _
    rw [Tab.conv_holds hU' wL, Tab.ldivSel_holdsBy (fun h b c => Tab.ldivOf_holds ⟨_, hSc, wS.2, wS.1⟩
      ⟨_, hRc, wR.2, wR.1⟩ h wSc wRc wB wA b c) hLd wSc wRc wB wA, e1, e2]
    show _ ↔ Lang.ldivDen _ _ (UB.den ρ) (UA.den ρ) b a
    rw [← eB, ← eA]; rfl
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.rdiv R S UA UB) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
    rw [hn]; simp only [bind_assoc]
    refine bXR hR0 hfo hI fun fg1 W1 ys1 _ hE1 ho1 c1 c2 h1 => ?_
    refine bXS (fun h => get_app (hR0 h)) ho1 (hE1.2.2 hI) fun fg2 W2 ys2 _ hE2 ho2 d1 d2 h2 => ?_
    refine bXA (fun h => get_app (get_app (hR0 h))) ho2 (hE2.2.2 (hE1.2.2 hI)) fun fg3 W3 ys3 _ hE3 ho3 a1 a2 h3 => ?_
    refine bXB (fun h => get_app (get_app (get_app (hR0 h)))) ho3 (hE3.2.2 (hE2.2.2 (hE1.2.2 hI))) fun fg4 W4 ys4 _ hE4 ho4 b1 b2 h4 => ?_
    exact rdivB_builds (ldivSelB_builds_of hT hc h63 h64 hbits C B A
      (Tot := fun r _ ub _ => r.WF ∧ ub.WF) (ldivOfSpec hT h63 C B A)
      (fun _ _ _ _ h => ⟨h.1, h.2, trivial⟩) Grows.ldivOfB
      (fun hR hS hB hC => (Typed.ldivOfB hR hS hB hC).mono fun _ _ => trivial) Pushes.ldivOfB Runs.ldivOfB)
      h63 c1 c2 d1 d2 a1 a2 b1 b2
      (mapM_get_app (mapM_get_app (mapM_get_app h1))) (mapM_get_app (mapM_get_app h2)) (mapM_get_app h3) h4
      hU (convPre_total XS) (convPre_total XR) (fun _ _ hSc _ => ⟨Tab.conv_wf hSc wS, wB⟩)
      (fun _ _ L _ _ _ => convPre_total L) ho4 fun fg5 W ys _ _ _ s1 s2 hW => ⟨fg5, hk fg5 W _
        (fun h => get_app (get_app (get_app (get_app (get_app h))))) (ColsOf.shape A c1 s1) (ColsOf.shape B d1 s2) hW⟩

/-- **The left division arm**: the four operands built closed, then `ldivSelB ldivB` (`ldivSelB_builds` over
    `ldivB_builds`), whose table is `R\S` within `UB`, `UC` (`ldivSel_holdsBy`, `ldiv_holds`). -/
theorem nodeSound_ldiv {A B C : Obj} (R : Tm A B) (S : Tm A C) (UB : Tm B B) (UC : Tm C C)
    (iR : NodeSound R) (iS : NodeSound S) (iB : NodeSound UB) (iC : NodeSound UC)
    (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (hbits : Tab.bitsMax < 2 ^ 32) :
    NodeSound (.ldiv R S UB UC) := by
  obtain ⟨gtR, TR, bR⟩ := iR
  obtain ⟨gtS, TS, bS⟩ := iS
  obtain ⟨gtB, TB, bB⟩ := iB
  obtain ⟨gtC, TC, bC⟩ := iC
  have hn : ∀ σ D, nodeB σ D (.ldiv R S UB UC) = (do
      ldivSelB ldivB Tab.bitsMax (← tabB σ {} R) (← tabB σ {} S) (← tabB σ {} UB) (← tabB σ {} UC)) :=
    fun σ D => by rw [nodeB]
  have gt : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] σ {O P : Obj} (T : Tm O P), (∀ D, Grows I (nodeB σ D T)) → Grows I (tabB σ {} T) := fun σ _ _ T g => by
    rw [tabB]; exact Grows.funT fun _ => g {}
  have hG : ∀ Γ, Tm.SlotsOk Γ (.ldiv R S UB UC) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.ldiv R S UB UC)) :=
    fun Γ hs σ hg D => by
    rw [hn]
    exact Grows.bind (gt σ R (gtR Γ hs.1 σ hg).1) fun r => Grows.bind (gt σ S (gtS Γ hs.2.1 σ hg).1) fun s =>
      Grows.bind (gt σ UB (gtB Γ hs.2.2.1 σ hg).1) fun b => Grows.bind (gt σ UC (gtC Γ hs.2.2.2 σ hg).1) fun c => by
        rw [ldivSelB_eq]; exact Grows.funT4 (Grows.ldivSelBody Grows.ldivB _) _ _ _ _
  -- the operands' tables may lie below `m` (a variable's): `funT4`'s body is never spliced (`Pushes.ldivSelBody`)
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.ldiv R S UB UC) → ∀ σ, VarsGrow Γ σ → ∀ m D, Typed m (fun _ => True) (nodeB σ D (.ldiv R S UB UC)) :=
    fun Γ hs σ hg m D => by
    have h0 : ∀ l : List Nat, AllGe 0 l := fun l a _ => Nat.zero_le a
    rw [hn]
    refine (Typed.tabB ((gtR Γ hs.1 σ hg).2 m {})).bind fun r _ => (Typed.tabB ((gtS Γ hs.2.1 σ hg).2 m {})).bind fun s _ =>
      (Typed.tabB ((gtB Γ hs.2.2.1 σ hg).2 m {})).bind fun ub _ => (Typed.tabB ((gtC Γ hs.2.2.2 σ hg).2 m {})).bind fun uc _ => ?_
    rw [ldivSelB_eq]
    refine (Typed.funT4 (fun hR hS hB hC => (Typed.ldivSelBody _ (fun hR hS hB hC =>
      (Typed.ldivB hR hS hB hC).mono fun _ _ => trivial) (fun R S B C n fg U s' h => Pushes.ns (Pushes.ldivB R S B C) h)
      hR hS hB hC).mono fun _ _ => trivial) fun R S B C n fg U s' h => Pushes.ns (Pushes.ldivSelBody
      (fun R S B C => (Typed.ldivB (h0 _) (h0 _) (h0 _) (h0 _)).mono fun _ _ => trivial) Pushes.ldivB _ R S B C) h).mono
      fun _ _ => trivial
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩,
    fun δ θ _ => do Tab.ldivSel Tab.ldiv Tab.bitsMax (← TR δ θ {}) (← TS δ θ {}) (← TB δ θ {}) (← TC δ θ {}),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  replace hTy := hTy Γ hs σ hg
  replace hG := hG Γ hs σ hg
  intro K hok hB hC _ U hU
  rw [PlanOk] at hok
  obtain ⟨hA, oR, oS, oB, oC⟩ := hok
  obtain ⟨XR, fR, hU⟩ := GenK.bind_ok hU
  obtain ⟨XS, fS, hU⟩ := GenK.bind_ok hU
  obtain ⟨XB, fB, hU⟩ := GenK.bind_ok hU
  obtain ⟨XC, fC, hU⟩ := GenK.bind_ok hU
  obtain ⟨wR, eR, bXR⟩ := bldSound_top (bR Γ hs.1 σ ω ρ θ R0 hg hσ) oR hA hB fR
  obtain ⟨wS, eS, bXS⟩ := bldSound_top (bS Γ hs.2.1 σ ω ρ θ R0 hg hσ) oS hA hC fS
  obtain ⟨wB, eB, bXB⟩ := bldSound_top (bB Γ hs.2.2.1 σ ω ρ θ R0 hg hσ) oB hB hB fB
  obtain ⟨wC, eC, bXC⟩ := bldSound_top (bC Γ hs.2.2.2 σ ω ρ θ R0 hg hσ) oC hC hC fC
  refine ⟨Tab.ldivSel_wf (fun h => Tab.ldiv_wf h wR wS wB wC) hU wR wS wB wC, fun b c _ _ _ => ?_,
    fun {D rs fg kk out} hR0 _ hfo hI hkk => ?_⟩
  · show U.Holds b c ↔ _
    rw [Tab.ldivSel_holdsBy (fun h b c => Tab.ldiv_holds h wR wS wB wC b c) hU wR wS wB wC]
    show _ ↔ Lang.ldivDen (R.den ρ) (S.den ρ) (UB.den ρ) (UC.den ρ) b c
    rw [← eR, ← eS, ← eB, ← eC]; rfl
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.ldiv R S UB UC) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
    rw [hn]; simp only [bind_assoc]
    refine bXR hR0 hfo hI fun fg1 W1 ys1 _ hE1 ho1 c1 c2 h1 => ?_
    refine bXS (fun h => get_app (hR0 h)) ho1 (hE1.2.2 hI) fun fg2 W2 ys2 _ hE2 ho2 d1 d2 h2 => ?_
    refine bXB (fun h => get_app (get_app (hR0 h))) ho2 (hE2.2.2 (hE1.2.2 hI)) fun fg3 W3 ys3 _ hE3 ho3 a1 a2 h3 => ?_
    refine bXC (fun h => get_app (get_app (get_app (hR0 h)))) ho3 (hE3.2.2 (hE2.2.2 (hE1.2.2 hI))) fun fg4 W4 ys4 _ hE4 ho4 b1 b2 h4 => ?_
    exact ldivSelB_builds_of hT hT.catOff h63 h64 hbits A B C (Td := fun r s _ _ => CanPre r ∧ CanPre s)
      (Tot := fun r s ub _ => r.WF ∧ ub.WF ∧ CanPre r ∧ CanPre s)
      (fun hRk hRv hSk hSv hbk hbv hck hcv hR hS hB hC hU ⟨cR, cS⟩ hfo hkk => ldivB_builds (ldivOfSpec hT h63 A B C)
        h63 hRk hRv hSk hSv hbk hbv hck hcv hR hS hB hC hU cR cS hfo hkk)
      (fun _ _ _ _ h => h) Grows.ldivB (fun hR hS hB hC => (Typed.ldivB hR hS hB hC).mono fun _ _ => trivial)
      Pushes.ldivB Runs.ldivB c1 c2 d1 d2 a1 a2 b1 b2
      (mapM_get_app (mapM_get_app (mapM_get_app h1))) (mapM_get_app (mapM_get_app h2)) (mapM_get_app h3) h4
      hU ⟨wR, wB, CanPre.total XR, CanPre.total XS⟩ ho4 fun fg5 W ys _ _ _ s1 s2 hW => ⟨fg5, hk fg5 W _
        (fun h => get_app (get_app (get_app (get_app (get_app h))))) (ColsOf.shape B c2 s1) (ColsOf.shape C d2 s2) hW⟩


theorem Grows.nuB {f : TabB → Bld TabB} (hf : ∀ T, Grows I (f T)) (top : TabB) : Grows I (Plan.nuB f top) := by
  rw [nuB_eq]
  have hGs : ∀ Ts, Grows I (nuStep f Ts) := by
    intro Ts; rcases Ts with _ | ⟨T1, _ | ⟨T2, Ts⟩⟩ <;> try exact Grows.throw _
    exact (hf T1).bind fun F => (Grows.interB T1 F).bind fun _ => Grows.pure _
  exact (Grows.canonT top).bind fun T => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => by
    rw [fixB_eq]; exact Grows.funT fun Xs => Grows.fixBody hGs (fun T => Grows.packT T _) Xs

theorem Grows.muB {f : TabB → Bld TabB} (hf : ∀ T, Grows I (f T)) (msg : String) (k : Nat) (Z : TabB) :
    Grows I (Plan.muB msg k f Z) := by
  rw [muB_eq, fixB_eq]
  have hGs : ∀ Ts, Grows I (muStep f Ts) := by
    intro Ts; rcases Ts with _ | ⟨T1, _ | ⟨T2, Ts⟩⟩ <;> try exact Grows.throw _
    exact (hf T1).bind fun F => (Grows.unionB T1 F).bind fun _ => Grows.pure _
  exact Grows.funT fun Xs => Grows.fixBody hGs (fun T => Grows.packT T _) Xs

theorem Grows.sizeB (c : Nat) : Grows I (Plan.sizeB c) := by
  unfold Plan.sizeB
  dsimp only
  split
  · exact (Grows.pure _).bind fun _ => Grows.lit _
  · exact (Grows.throw _).bind fun _ => Grows.lit _

/-! ### `Typed` of a node whose children's tables may be the enclosing scope's -/

/-- `selectB` on tables anywhere, also below `m`: its body is never spliced (`Pushes.selBody`), so the `apply` types the
    operands (`Typed.funTNS`). -/
theorem Typed.selectBAny {m : Nat} {keep : Nat → Nat → Nat → Bld Nat}
    (hkeep : ∀ lv a b c, lv ≤ a → lv ≤ b → lv ≤ c → Typed lv (fun r => lv ≤ r) (keep a b c)) (R S : TabB) :
    Typed m (fun U => AllGe m U.regs) (Plan.selectB keep R S) := by
  rw [selectB_eq]
  refine Typed.funTNS (fun Us hU => ?_) fun Us n fg U s' h => ?_
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
    exact (Typed.selBody (hkeep m) (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))).mono
      fun _ _ => trivial
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> dsimp only at h <;> try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (Pushes.selBody (fun a b c => hkeep 0 a b c (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) _ _) h

/-- `unionB` on tables anywhere, also below `m`: its body pushes `catB`'s call and `canonT`'s, so it is never spliced
    and the `apply` types the operands (`Typed.funTNS`). -/
theorem Typed.unionBAny {m : Nat} (R S : TabB) : Typed m (fun U => AllGe m U.regs) (Plan.unionB R S) := by
  have h0 : ∀ l : List Nat, AllGe 0 l := fun l a _ => Nat.zero_le a
  unfold Plan.unionB
  refine Typed.funTNS (fun Us hU => ?_) fun Us n fg U s' h => ?_
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
    exact (Typed.unionBody (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))).mono fun _ _ => trivial
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> dsimp only at h <;> try exact Pushes.ns (Pushes.throw _) h
    refine Pushes.ns ((Pushes.bind (k := 1) (l := 1) (Pushes.catB _ _) fun p => ?_).le (by omega)) h
    obtain ⟨n, off⟩ := p
    exact ((Pushes.typed ((Typed.concatBOf (S := []) (Col.sizes R1.key + 1) n R1.n S1.n off R1.key S1.key
      (Nat.lt_succ_self _) (.inl (Nat.zero_le _)) (Nat.zero_le _) (Nat.zero_le _) (h0 _) (h0 _)))).bind fun _ =>
      (Pushes.typed ((Typed.concatBOf (S := []) (Col.sizes R1.val + 1) n R1.n S1.n off R1.val S1.val
      (Nat.lt_succ_self _) (.inl (Nat.zero_le _)) (Nat.zero_le _) (Nat.zero_le _) (h0 _) (h0 _)))).bind fun _ =>
      Pushes.canonT _).le (by omega)

/-- A fixed point's binder writes its variable's demand bit `false`, whatever builder it binds. -/
theorem Vars.dem_loop {σ : Vars} {k : Nat} {b : (A B : Obj) → Dom → Bld TabB} :
    Vars.dem ((k, false, b) :: σ) = σ.dem.bind k false := by
  funext j; by_cases h : j = k
  · subst h; simp [Vars.dem, Dem.bind, List.lookup]
  · simp [Vars.dem, Dem.bind, List.lookup, h, show (j == k) = false by simpa using h]

/-- **A fixed point's body, as a function of its variable's table**: the variable bound to `X` held in `X'`
    (`loopVar`), the body builds `Tb (σ.dem.bind k false) (θ.bind k X) {}`, a `WF` table of `b`'s meaning at
    `rep X`, above `R0`. -/
theorem bodySound {Γ : Slots} {A B : Obj} {k : Nat} {b : Tm A B} {σ : Vars} {ρ : Rel.Lang.Val} {θ : Tabs} {R0 : Array Val}
    {Tb : Dem → Tabs → Known A B → Except String (Tab A B)}
    (bb : ∀ σ ω ρ θ R0, VarsGrow Γ σ → VarsSound Γ σ ω ρ θ R0 →
      BldSound Γ R0 (PlanOk σ ω · b) (fun D => tabB σ D b) (b.den ρ) (Tb σ.dem θ))
    (hg : VarsGrow Γ σ) (hσ : VarsSound Γ σ ω ρ θ R0) (ob : ∀ X, PlanOk ((k, false, loopVar A B X) :: σ) (ω.bind k fun A' B' _ => A' = A ∧ B' = B) .none b)
    (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) :
    (∀ X F : Tab A B, X.WF → Tb (σ.dem.bind k false) (θ.bind k X) {} = .ok F →
      F.WF ∧ rep F = b.den (ρ.bind k (rep X))) ∧
    TabSpec (Slots.Ok Γ) R0 A B (fun X => Tb (σ.dem.bind k false) (θ.bind k X) {})
      (fun X' => tabB ((k, false, loopVar A B X') :: σ) {} b) := by
  refine ⟨fun X F wX hF => ?_, fun {X S X' fg rs kk out} hR hk hv hX wX hS hfo hIg hkk => ?_⟩
  · obtain ⟨X', hk, hv, hX⟩ := TabHolds.exists X R0 hA hB
    have hF' := hF
    rw [← Vars.dem_loop (σ := σ) (b := loopVar A B X')] at hF'
    obtain ⟨wF, eF, -⟩ := bldSound_top (bb ((k, false, loopVar A B X') :: σ) _ (ρ.bind k (rep X)) (θ.bind k X)
      _ (hg.loop X') (hσ.loop get_app wX hk hv hX)) (ob X') hA hB hF'
    exact ⟨wF, eF⟩
  · have hS' := hS
    rw [← Vars.dem_loop (σ := σ) (b := loopVar A B X')] at hS'
    obtain ⟨-, -, bF⟩ := bldSound_top (bb ((k, false, loopVar A B X') :: σ) _ (ρ.bind k (rep X)) (θ.bind k X)
      rs (hg.loop X') (hσ.loop hR wX hk hv hX)) (ob X') hA hB hS'
    exact bF (fun h => h) hfo hIg hkk

/-- The body table represents the body at the current round, and every successful body run is well formed. -/
private theorem bodyTab_sound {A B : Obj} {f : Tab A B → Except String (Tab A B)}
    {Φ : Core.Rel A.El B.El → Core.Rel A.El B.El}
    (hF : ∀ X F, X.WF → f X = .ok F → F.WF ∧ rep F = Φ (rep X)) :
    (∀ X, X.WF → ∀ K : Known A B, K.WF → (Rel.tab (f X)).Reps K (Φ (rep X))) ∧
    (∀ X, X.WF → (Rel.tab (f X)).Wf) := by
  constructor
  · intro X wX K _
    rw [GenK.reps_iff]
    intro F h
    have e := (hF X F wX h).2
    exact fun x y _ _ _ => by rw [e]
  · intro X wX
    cases h : f X with
    | error _ => trivial
    | ok F => exact (hF X F wX h).1

/-- **The `ν` arm**: `S` built closed, then `nuB` (`nuB_builds`) whose rounds are the body built with its variable
    bound to the round's table (`bodySound`); its table is `Tab.nu` of the body's table function, which holds `νX : S ∩
    b` (`GenK.nu_sound`, `b` positive in `X` by `PlanOk`). Its premises: the kernel facts of `∩` and `canon` (`TagOff`,
    `2^63`; `WhereAgree` is `interKeep_total`, `InterPre` `interPre_total`, `CanOK` `canOK_total`, `T.n + 2`
    `canon_n_add2`). A successful round uses the body's result through `bodySound` and is typed by `Typed.tabB`
    and `Typed.selectBAny`. -/
theorem nodeSound_nu {A B : Obj} (k : Nat) (S b : Tm A B) (iS : NodeSound S) (ib : NodeSound b)
    (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.nu k S b) := by
  obtain ⟨gtS, TS, bS⟩ := iS
  obtain ⟨gtb, Tb, bb⟩ := ib
  have hn : ∀ σ D, nodeB σ D (.nu k S b) =
      (do nuB (fun X => tabB ((k, false, loopVar A B X) :: σ) {} b) (← tabB σ {} S)) := fun σ D => by rw [nodeB]
  have gF : ∀ Γ, Tm.SlotsOk Γ b → ∀ σ, VarsGrow Γ σ → ∀ T, Grows (Slots.Ok Γ) (tabB ((k, false, loopVar A B T) :: σ) {} b) := fun Γ hs σ hg T => by
    rw [tabB]; exact Grows.funT fun _ => (gtb Γ hs _ (hg.loop T)).1 {}
  have hG : ∀ Γ, Tm.SlotsOk Γ (.nu k S b) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.nu k S b)) := fun Γ hs σ hg D => by
    rw [hn]
    exact Grows.bind (by rw [tabB]; exact Grows.funT fun _ => (gtS Γ hs.1 σ hg).1 {}) fun top => Grows.nuB (gF Γ hs.2 σ hg) top
  -- `canonT top` is above `m` wherever `top` lies (`Typed.canonTAny`), so `funT [T]` holds; each round's table is
  -- above `m` by `interB` (`Typed.selectBAny`)
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.nu k S b) → ∀ σ, VarsGrow Γ σ → ∀ m D, Typed m (fun _ => True) (nodeB σ D (.nu k S b)) := fun Γ hs σ hg m D => by
    rw [hn]
    refine (Typed.tabB ((gtS Γ hs.1 σ hg).2 m {})).bind fun top _ => ?_
    rw [nuB_eq]
    refine (Typed.canonTAny top).bind fun T hT => (Typed.lit _).bind fun l hl =>
      (Typed.call1 fun a ha => ?_).bind fun c _ => ?_
    · simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hT.tabN
      · exact hl
    rw [fixB_eq]
    exact (Typed.funT (by simpa using hT) fun Us hU => Typed.fixBody (Typed.nuStep fun T _ =>
      (Typed.tabB ((gtb Γ hs.2 _ (hg.loop T)).2 m {})).bind fun W _ => Typed.selectBAny (keepSpec_inter (I := fun _ => True)).2.2.1 T W)
      (fun T h => Typed.packT h) hU).mono fun _ _ => trivial
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩, fun δ θ _ => TS δ θ {} >>= Tab.nu (fun X => Tb (δ.bind k false) (θ.bind k X) {}),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  intro K hok hA hB hK Y hY
  rw [PlanOk] at hok
  obtain ⟨pol, oS, ob⟩ := hok
  obtain ⟨XS, fS, hY⟩ := GenK.bind_ok hY
  obtain ⟨wS, eS, bXS⟩ := bldSound_top (bS Γ hs.1 σ ω ρ θ R0 hg hσ) oS hA hB fS
  obtain ⟨hF, hFS⟩ := bodySound (bb Γ hs.2) hg hσ ob hA hB
  have hFW := fun X F wX h => (hF X F wX h).1
  obtain ⟨hrep, hwf⟩ := bodyTab_sound (f := fun X => Tb (σ.dem.bind k false) (θ.bind k X) {})
    (Φ := fun X => b.den (ρ.bind k X)) hF
  refine ⟨Tab.nu_wf (fun X t h wX => hFW X t wX h) hY wS, ?_, fun {D rs fg kk out} hR0 _ hfo hI hkk => ?_⟩
  · have h := GenK.nu_sound (S := .tab (.ok XS)) (φ := fun X => .tab (Tb (σ.dem.bind k false) (θ.bind k X) {})) (TS := S.den ρ)
      (Φ := fun X => b.den (ρ.bind k X)) (fun _ _ x y _ _ _ => by rw [eS]) wS
      hrep hwf (fun X Y hXY => Tm.den_mono pol hXY) K hK
    have e : GenK.nu A B (.tab (.ok XS)) (fun X => .tab (Tb (σ.dem.bind k false) (θ.bind k X) {})) = .tab (.ok Y) := by
      simp only [GenK.nu, Rel.runE.eq_1]; exact congrArg _ hY
    rw [e] at h; exact h
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.nu k S b) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG Γ hs σ hg D) (hTy Γ hs σ hg _ D) (fun kt ot hk => ?_) hkk
    rw [hn, bind_assoc]
    refine bXS hR0 hfo hI fun fg1 W1 ys1 _ hf1 ho1 c1 c2 h1 => ?_
    exact nuB_builds h63 hFS hFW (gF Γ hs.2 σ hg)
      (fun m T _ => (Typed.tabB ((gtb Γ hs.2 _ (hg.loop T)).2 m {})).bind fun W _ =>
        Typed.selectBAny (keepSpec_inter (I := fun _ => True)).2.2.1 T W) (packT_tabSpecWF h63) (fun T => Grows.packT T _)
      (fun m T h => Typed.packT h) (binSpec_inter hT h63 interKeep_total A B) (fun X F _ _ => interPre_total X F)
      (fun h => get_app (hR0 h)) wS c1 c2 h1 (canOK_total XS) (fun T h => canon_n_add2 h63 wS h) hY ho1 (hf1.2.2 hI) fun fg2 W ys _ _ _ s1 s2 hW' =>
        ⟨fg2, hk fg2 W _ (fun h => get_app (get_app h)) (ColsOf.shape A c1 s1) (ColsOf.shape B c2 s2) hW'⟩

/-- **The `μ` arm**: the round cap `cap - 1` a `size` literal (`PlanOk`: it fits), `𝟘` built closed
    (`bldSound_zero`), then `muB` (`muB_builds`) whose rounds are the body built with its variable bound to the
    round's table (`bodySound`); its table is `Tab.mu` of the body's table function, which holds `μX : b`
    (`GenK.mu_sound`, `b` positive in `X` by `PlanOk`). Its premises: the kernel facts of `∪` (`CatOff`, `2^63`),
    `UnionPre` (`unionPre_total`). A successful round uses the body's result through `bodySound` and is typed by
    `Typed.tabB` and `Typed.unionBAny`. -/
theorem nodeSound_mu {A B : Obj} (k : Nat) (w : String) (cap : Nat) (b : Tm A B) (ib : NodeSound b)
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.mu k w cap b) := by
  obtain ⟨gtb, Tb, bb⟩ := ib
  have hn : ∀ σ D, nodeB σ D (.mu k w cap b) = (do
      muB (Tab.capMsg w cap) (← sizeB (cap - 1)) (fun X => tabB ((k, false, loopVar A B X) :: σ) {} b)
        (← tabB σ {} (.zero : Tm A B))) := fun σ D => by rw [nodeB]
  have gF : ∀ Γ, Tm.SlotsOk Γ b → ∀ σ, VarsGrow Γ σ → ∀ T, Grows (Slots.Ok Γ) (tabB ((k, false, loopVar A B T) :: σ) {} b) := fun Γ hs σ hg T => by
    rw [tabB]; exact Grows.funT fun _ => (gtb Γ hs _ (hg.loop T)).1 {}
  have gZ : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] σ, Grows I (tabB σ {} (.zero : Tm A B)) := fun σ => by
    have e : nodeB σ {} (.zero : Tm A B) = zeroB A B := by rw [nodeB]
    rw [tabB]; exact Grows.funT fun _ => e ▸ Grows.zeroB A B
  have hG : ∀ Γ, Tm.SlotsOk Γ (.mu k w cap b) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.mu k w cap b)) := fun Γ hs σ hg D => by
    rw [hn]
    exact (Grows.sizeB _).bind fun c => (gZ σ).bind fun Z => Grows.muB (gF Γ hs σ hg) _ c Z
  -- `𝟘`'s table is above `m`, so `funT [Z]` holds; each round's table is above `m` by `unionB` (`Typed.unionBAny`)
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.mu k w cap b) → ∀ σ, VarsGrow Γ σ → ∀ m D, Typed m (fun _ => True) (nodeB σ D (.mu k w cap b)) := fun Γ hs σ hg m D => by
    have hsz : Typed m (fun _ => True) (sizeB (cap - 1)) := by
      unfold Plan.sizeB; dsimp only; split
      · exact (Typed.pure (Q := fun _ => True) trivial).bind fun _ _ => (Typed.lit _).mono fun _ _ => trivial
      · exact (Typed.throw (Q := fun _ => True) _).bind fun _ _ => (Typed.lit _).mono fun _ _ => trivial
    have hZ : Typed m (fun T => AllGe m T.regs) (tabB σ {} (.zero : Tm A B)) := by
      have e : nodeB σ {} (.zero : Tm A B) = zeroB A B := by rw [nodeB]
      rw [tabB]; exact Typed.funT (by simp [AllGe]) fun _ _ => e ▸ Typed.zeroB A B
    rw [hn]
    refine hsz.bind fun c _ => hZ.bind fun Z hZ' => ?_
    rw [muB_eq, fixB_eq]
    exact (Typed.funT (by simpa using hZ') fun Us hU => Typed.fixBody (Typed.muStep fun T _ =>
      (Typed.tabB ((gtb Γ hs _ (hg.loop T)).2 m {})).bind fun W _ => Typed.unionBAny T W) (fun T h => Typed.packT h) hU).mono
      fun _ _ => trivial
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩, fun δ θ _ => Tab.mu w cap (fun X => Tb (δ.bind k false) (θ.bind k X) {}),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  intro K hok hA hB hK Y hY
  rw [PlanOk] at hok
  obtain ⟨pol, _, hcap, ob⟩ := hok
  have hinit : Tab.mu w cap (fun X => Tb (σ.dem.bind k false) (θ.bind k X) {}) = .ok Y := hY
  unfold Tab.mu at hinit
  obtain ⟨Z0, fZ, -⟩ := GenK.bind_ok hinit
  obtain ⟨-, -, bZ⟩ := bldSound_top (bldSound_zero (σ := σ) (ω := ω) (ρ := ρ) (R0 := R0))
    (by rw [PlanOk]; exact ⟨Z0, fZ⟩) hA hB fZ
  obtain ⟨hF, hFS⟩ := bodySound (bb Γ hs) hg hσ ob hA hB
  have hFW := fun X F wX h => (hF X F wX h).1
  obtain ⟨hrep, hwf⟩ := bodyTab_sound (f := fun X => Tb (σ.dem.bind k false) (θ.bind k X) {})
    (Φ := fun X => b.den (ρ.bind k X)) hF
  refine ⟨Tab.mu_wf (fun X t h wX => hFW X t wX h) hY, ?_, fun {D rs fg kk out} hR0 _ hfo hI hkk => ?_⟩
  · have h := GenK.mu_sound (w := w) (cap := cap) (lin := false) (φ := fun X => .tab (Tb (σ.dem.bind k false) (θ.bind k X) {}))
      (Φ := fun X => b.den (ρ.bind k X))
      hrep hwf (fun X Y hXY => Tm.den_mono pol hXY) (fun h => absurd h Bool.false_ne_true) K hK
    have e : GenK.mu A B w cap false (fun X => .tab (Tb (σ.dem.bind k false) (θ.bind k X) {})) = .tab (.ok Y) := by
      simp only [GenK.mu, Rel.runE.eq_1, cond_false]; exact congrArg _ hY
    rw [e] at h; exact h
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.mu k w cap b) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG Γ hs σ hg D) (hTy Γ hs σ hg _ D) (fun kt ot hk => ?_) hkk
    have hsz : sizeB (cap - 1) = lit (.size (cap - 1).toUSize) := by simp [sizeB, hcap]
    rw [hn, hsz]; simp only [bind_assoc]
    obtain ⟨fg', hB'⟩ : ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (tabB σ {} (.zero : Tm A B) >>= fun Z =>
        muB (Tab.capMsg w cap) rs.size (fun X => tabB ((k, false, loopVar A B X) :: σ) {} b) Z >>= kt)
        (rs.push (.size (cap - 1).toUSize)) ot :=
      bZ (fun h => get_push (hR0 h)) hfo hI fun fg1 W1 ys1 _ hf1 ho1 c1 c2 h1 =>
        muB_builds hFS hFW (gF Γ hs σ hg)
          (fun m T _ => (Typed.tabB ((gtb Γ hs _ (hg.loop T)).2 m {})).bind fun W _ => Typed.unionBAny T W)
          (packT_tabSpecWF h63) (fun T => Grows.packT T _)
          (fun m T h => Typed.packT h) (binSpec_union hc h63 A B)
          (fun X F _ _ => unionPre_total X F)
          (fun h => get_app (get_push (hR0 h))) c1 c2 fZ h1 (get_app (Array.getElem?_push_size ..))
          (USize.toNat_ofNat_of_lt' hcap) hY ho1 (hf1.2.2 hI) fun fg2 W ys _ _ _ s1 s2 hW' =>
            ⟨fg2, hk fg2 W _ (fun h => get_app (get_app (get_push h))) (ColsOf.shape A c1 s1)
              (ColsOf.shape B c2 s2) hW'⟩
    exact ⟨fg', Builds.lit hB'⟩

/-- The mask `colMap .lt` of `0`/`1` flags holds `0`/`1` words and no null (`inter`'s `keep`), as `notKeep_total`. -/
theorem ltKeep_total (m : USize) (mn mx bits : Enc) (K : USize) (sel : Enc) (hk : colMap .lt m mn mx = .ok bits)
    (hf : Tab.Flags01 m mn mx) (hw : whereCol m bits = .ok (K, sel)) : WhereAgree m K bits sel := by
  obtain ⟨hs, hv⟩ := colMap_get hk
  refine whereCol_agree hs (colMap_closed (op := .lt) (by lockstep) hk).2.2 (fun i hi => ?_) hw
  obtain ⟨v, hv, hi'⟩ := hv i hi
  rcases (hf i hi).1 with h1 | h1 <;> rcases (hf i hi).2 with h | h <;>
    simp only [Rel.Kernel.Op.eval, h1, h, Except.ok.injEq] at hv <;> subst hv <;> simp [hi'] <;> decide

/-- **The `∩` arm**: `bothB`'s two orders, each `bldSound_sel` at `interB`, `Tab.inter`: where `R` alone runs on
    demand, `S` at `D` then `R` at its `boundOf`, else `R` at `D` then `S` at its `boundOf` where `S` runs on demand,
    else at `D`. -/
theorem nodeSound_meet {A B : Obj} (R S : Tm A B) (ihR : NodeSound R) (ihS : NodeSound S) (hT : TagOff)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.meet R S) := by
  obtain ⟨gtR, TR, bR⟩ := ihR
  obtain ⟨gtS, TS, bS⟩ := ihS
  have hn1 : ∀ σ D, (R.dem σ.dem [] true && !S.dem σ.dem [] true) = true → nodeB σ D (.meet R S) =
      (do let r ← tabB σ D S; (fun s r => interB r s) r (← tabB σ (← if true then boundOf r else pure D) R)) :=
    fun σ D h => by rw [nodeB]; simp [bothB, h, bind_assoc]
  have hn2 : ∀ σ D, (R.dem σ.dem [] true && !S.dem σ.dem [] true) = false → nodeB σ D (.meet R S) =
      (do let r ← tabB σ D R; interB r (← tabB σ (← if S.dem σ.dem [] true then boundOf r else pure D) S)) :=
    fun σ D h => by rw [nodeB]; simp [bothB, h, bind_assoc]
  have gI : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] r s, Grows I (interB r s) := fun r s => by
    rw [interB]; exact Grows.selectB (fun m mn mx => Grows.mapB .lt m mn mx _ _ _ _) r s
  have tI : ∀ m r s, Typed m (fun _ => True) (interB r s) := fun m r s => by
    rw [interB]; exact (Typed.selectBAny (fun _ _ _ _ ha hb hc => Typed.mapB ha hb hc) r s).mono fun _ _ => trivial
  have hG : ∀ Γ, Tm.SlotsOk Γ (.meet R S) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.meet R S)) :=
    fun Γ hs σ hg D => by
    cases h : (R.dem σ.dem [] true && !S.dem σ.dem [] true)
    · rw [hn2 σ D h]; exact Grows.selNode _ _ (gtR Γ hs.1 σ hg).1 (gtS Γ hs.2 σ hg).1 gI D
    · rw [hn1 σ D h]; exact Grows.selNode _ _ (gtS Γ hs.2 σ hg).1 (gtR Γ hs.1 σ hg).1 (fun s r => gI r s) D
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.meet R S) → ∀ σ, VarsGrow Γ σ → ∀ m D, Typed m (fun _ => True) (nodeB σ D (.meet R S)) :=
    fun Γ hs σ hg m D => by
    cases h : (R.dem σ.dem [] true && !S.dem σ.dem [] true)
    · rw [hn2 σ D h]; exact Typed.selNode _ _ (gtR Γ hs.1 σ hg).2 (gtS Γ hs.2 σ hg).2 tI m D
    · rw [hn1 σ D h]; exact Typed.selNode _ _ (gtS Γ hs.2 σ hg).2 (gtR Γ hs.1 σ hg).2 (fun m s r => tI m r s) m D
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩, fun δ θ K =>
    if R.dem δ [] true && !S.dem δ [] true then do
      let Y ← TS δ θ K; (← TR δ θ (← if true then Prod.snd <$> GenK.bound {} Y else pure K)).inter Y
    else do
      let X ← TR δ θ K; X.inter (← TS δ θ (← if S.dem δ [] true then Prod.snd <$> GenK.bound {} X else pure K)),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  cases h : (R.dem σ.dem [] true && !S.dem σ.dem [] true)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact bldSound_sel _ interB Tab.inter id (fun o => by rw [PlanOk] at o; exact o.2 h) (fun D => hn2 σ D h)
      (bR Γ hs.1 σ ω ρ θ R0 hg hσ) (bS Γ hs.2 σ ω ρ θ R0 hg hσ) h63
      (fun hU wX wY => Tab.inter_wf hU wX wY) (fun hU wX wY => Tab.inter_holds hU wX wY) (fun _ _ => Iff.rfl)
      (@fun X Y _ _ _ _ _ _ _ hU _ _ c1 c2 d1 d2 h1 h2 ho hk => interB_builds hT h63 A B c1 c2 d1 d2 h1 h2 hU
        (selPre_total X Y).1 (selPre_total X Y).2.1 ltKeep_total ho fun fg4 W ys e1 e2 e3 s1 s2 hW =>
          hk fg4 W ys e1 e2 e3 (ColsOf.shape A c1 s1) (ColsOf.shape B c2 s2) hW)
      (fun D => hG Γ hs σ hg D) (hTy Γ hs σ hg)
  · simp only [h, ↓reduceIte]
    exact bldSound_sel true (fun s r => interB r s) (fun Y X => X.inter Y) id
      (fun o => by rw [PlanOk] at o; exact ⟨(o.1 h).1, fun _ => (o.1 h).2, fun e => nomatch e⟩)
      (fun D => hn1 σ D h) (bS Γ hs.2 σ ω ρ θ R0 hg hσ) (bR Γ hs.1 σ ω ρ θ R0 hg hσ) h63
      (fun hU wX wY => Tab.inter_wf hU wY wX)
      (fun hU wX wY x y => (Tab.inter_holds hU wY wX x y).trans and_comm) (fun _ _ => and_comm)
      (@fun X Y _ _ _ _ _ _ _ hU _ _ c1 c2 d1 d2 h1 h2 ho hk => interB_builds hT h63 A B d1 d2 c1 c2 h2 h1 hU
        (selPre_total Y X).1 (selPre_total Y X).2.1 ltKeep_total ho fun fg4 W ys e1 e2 e3 s1 s2 hW =>
          hk fg4 W ys e1 e2 e3 (ColsOf.shape A d1 s1) (ColsOf.shape B d2 s2) hW)
      (fun D => hG Γ hs σ hg D) (hTy Γ hs σ hg)

/-- `bldSound_dom`'s node grows the state where its operands and `fin` do. -/
theorem Grows.domNode {σ : Vars} {A B1 B2 : Obj} {R : Tm A B1} {S : Tm A B2} (d : Bool)
    (fin : TabB → TabB → Bld TabB) (gR : ∀ D, Grows I (nodeB σ D R)) (gS : ∀ D, Grows I (nodeB σ D S))
    (gf : ∀ r s, Grows I (fin r s)) (D : Dom) :
    Grows I (do
      let r ← Plan.tabB σ { dom := D.dom } R
      fin r (← Plan.tabB σ (← if d then (do let p ← domOf r; Pure.pure { dom := some p }) else
        Pure.pure { dom := D.dom }) S)) := by
  refine Grows.bind (by rw [Plan.tabB]; exact Grows.funT fun _ => gR _) fun r => Grows.bind ?_ fun D' =>
    Grows.bind (by rw [Plan.tabB]; exact Grows.funT fun _ => gS D') fun s => gf r s
  split
  · exact (Grows.nubB _ _).bind fun _ => Grows.pure _
  · exact Grows.pure _

/-- `bldSound_dom`'s node is typed where its operands and `fin` are, on tables anywhere (`Typed.tabB`). -/
theorem Typed.domNode {σ : Vars} {A B1 B2 : Obj} {R : Tm A B1} {S : Tm A B2} (d : Bool)
    (fin : TabB → TabB → Bld TabB) (hR : ∀ m D, Typed m (fun _ => True) (nodeB σ D R))
    (hS : ∀ m D, Typed m (fun _ => True) (nodeB σ D S)) (hf : ∀ m r s, Typed m (fun _ => True) (fin r s))
    (m : Nat) (D : Dom) :
    Typed m (fun _ => True) (do
      let r ← Plan.tabB σ { dom := D.dom } R
      fin r (← Plan.tabB σ (← if d then (do let p ← domOf r; Pure.pure { dom := some p }) else
        Pure.pure { dom := D.dom }) S)) := by
  refine (Typed.tabB (hR m _)).bind fun r _ => Typed.bind (Q := fun _ => True) ?_ fun D' _ =>
    (Typed.tabB (hS m D')).bind fun s _ => hf m r s
  split
  · exact (Typed.nubBAny _ _).bind fun _ _ => Typed.pure trivial
  · exact Typed.pure trivial

/-- **A node that builds `R` at `D`'s domain, then `S` at the domain of `R`'s table (`domOf`) where `d`, else at `D`'s
    domain, then `fin` of the two** (`⟨,⟩` in either order), `fin` building `op`, which reads `S`'s table only on
    `R`'s domain (`hhold`). The successful run yields the nub of `R`'s keys when `S` runs on demand. -/
theorem bldSound_dom {Γ : Slots} {A B1 B2 B3 : Obj} {R : Tm A B1} {S : Tm A B2} {t : Tm A B3} {σ : Vars} {ρ : Rel.Lang.Val}
    {R0 : Array Val} {TR : Known A B1 → Except String (Tab A B1)} {TS : Known A B2 → Except String (Tab A B2)}
    (d : Bool) (fin : TabB → TabB → Bld TabB) (op : Tab A B1 → Tab A B2 → Except String (Tab A B3))
    (hok : ∀ {s : Shape}, PlanOk σ ω s t → PlanOk σ ω (s.1, false, false) R ∧
      (d = true → PlanOk σ ω (true, false, false) S) ∧ (d = false → PlanOk σ ω (s.1, false, false) S))
    (hn : ∀ D, nodeB σ D t = (do
      let r ← tabB σ { dom := D.dom } R
      fin r (← tabB σ (← if d then (do let p ← domOf r; pure { dom := some p }) else pure { dom := D.dom }) S)))
    (bR : BldSound Γ R0 (PlanOk σ ω · R) (fun D => tabB σ D R) (R.den ρ) TR)
    (bS : BldSound Γ R0 (PlanOk σ ω · S) (fun D => tabB σ D S) (S.den ρ) TS)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hB12 : (∃ c, ColsOf B3 c) → (∃ c, ColsOf B1 c) ∧ ∃ c, ColsOf B2 c)
    (hwf : ∀ {X Y U}, op X Y = .ok U → X.WF → Y.WF → U.WF)
    (hhold : ∀ {X Y U}, op X Y = .ok U → X.WF → Y.WF → ∀ x, (∀ b, X.Holds x b ↔ R.den ρ x b) →
      ((∃ b, X.Holds x b) → ∀ c, Y.Holds x c ↔ S.den ρ x c) → ∀ q, U.Holds x q ↔ t.den ρ x q)
    (hfin : ∀ {X Y U} {W1 W2 : TabB} {rs : Array Val} {fg : Array Fun × Array Fun}
      {kt : TabB → Bld (Array Nat)} {ot : Array Val}, op X Y = .ok U → X.WF → Y.WF → ColsOf A W1.key →
      ColsOf B1 W1.val → ColsOf A W2.key → ColsOf B2 W2.val → TabHolds W1 X rs → TabHolds W2 Y rs → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt (Slots.Ok Γ) fg fg2 →
        Ordered fg2.1 → ColsOf A W.key → ColsOf B3 W.val → TabHolds W U (rs ++ ys) →
        ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kt W) (rs ++ ys) ot) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (fin W1 W2 >>= kt) rs ot)
    (hG : ∀ D, Grows (Slots.Ok Γ) (nodeB σ D t)) (hTy : ∀ m D, Typed m (fun _ => True) (nodeB σ D t)) :
    BldSound Γ R0 (PlanOk σ ω · t) (fun D => tabB σ D t) (t.den ρ)
      (fun K => do
        let X ← TR { dom := K.dom }
        op X (← TS (← if d then (fun p => ({ dom := some p } : Known A B2)) <$> Vals.nub X.key else
          pure { dom := K.dom }))) := by
  intro K hok' hA hB3 hK U hU
  obtain ⟨oR, oSt, oSf⟩ := hok hok'
  obtain ⟨XR, eR, hU⟩ := GenK.bind_ok hU
  obtain ⟨KS, eKS, hU⟩ := GenK.bind_ok hU
  obtain ⟨XS, eS, hU⟩ := GenK.bind_ok hU
  obtain ⟨wR, rR, bXR⟩ := bR (K := { dom := K.dom }) oR hA (hB12 hB3).1 hK.dom XR eR
  have hdom : d = true → ∃ (dm : USize) (dv : Vals A dm), Vals.nub XR.key = .ok ⟨dm, dv⟩ ∧ KS = { dom := some ⟨dm, dv⟩ } := by
    intro hd
    subst d
    simp only [↓reduceIte] at eKS
    obtain ⟨⟨dm, dv⟩, hdk, e⟩ := except_map_ok eKS
    exact ⟨dm, dv, hdk, e.symm⟩
  -- The context for `S` holds `XR`'s domain inside `K`'s.
  have hctx : PlanOk σ ω KS.shape S ∧ KS.WF ∧ KS.ran = none ∧ KS.pairs = none ∧
      ∀ x, K.den.1 x x → (∃ b, XR.Holds x b) → KS.den.1 x x := by
    cases d with
    | true =>
      obtain ⟨dm, dv, hdk, rfl⟩ := hdom rfl
      refine ⟨oSt rfl, ⟨Vals.nub_wf hdk wR.1, trivial, trivial⟩, rfl, rfl, fun x _ ⟨b, i, hx, _⟩ => ?_⟩
      obtain ⟨j, hj⟩ := (Vals.nub_rows hdk wR.1 x).2 ⟨i, hx⟩
      exact ⟨j, hj.symm, hj.symm⟩
    | false =>
      obtain rfl : KS = { dom := K.dom } := (Except.ok.inj eKS).symm
      exact ⟨oSf rfl, hK.dom, rfl, rfl, fun x h _ => h⟩
  obtain ⟨oS, wKS, hKr, hKp, hKS⟩ := hctx
  obtain ⟨wS, rS, bXS⟩ := bS oS hA (hB12 hB3).2 wKS XS eS
  refine ⟨hwf hU wR wS, fun x q h1 _ _ => ?_, fun {D rs fg kk out} hR0 hD hfo hI hkk => ?_⟩
  · exact hhold hU wR wS x (fun b => rR x b h1 (by simp [Rel.Known.den, Core.Rel.id]) trivial)
      (fun hx c => rS x c (hKS x h1 hx) (by simp [Rel.Known.den, hKr, Core.Rel.id]) (by simp [Rel.Known.on, hKp])) q
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D t >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
    rw [hn]; simp only [bind_assoc]
    refine bXR hR0 ⟨hD.1, trivial, trivial⟩ hfo hI fun fg1 W1 ys1 _ hE1 ho1 c1 c2 hW1 => ?_
    have fin' : ∀ (D' : Dom) (ys2 : Array Val) (fg2 : Array Fun × Array Fun), Ordered fg2.1 → Slots.Ok Γ fg2 →
        DomHolds D' KS ((rs ++ ys1) ++ ys2) →
        ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (tabB σ D' S >>= fun s => fin W1 s >>= kt) ((rs ++ ys1) ++ ys2) ot :=
      fun D' ys2 fg2 ho2 hI2 hD' => bXS (fun h => get_app (get_app (hR0 h))) hD' ho2 hI2
        fun fg3 W2 ys3 _ _ ho3 d1 d2 hW2 => hfin hU wR wS c1 c2 d1 d2 (mapM_get_app (mapM_get_app hW1)) hW2 ho3
          fun fg4 W ys _ _ _ s1 s2 hW => ⟨fg4, hk fg4 W _ (fun h => get_app (get_app (get_app (get_app h)))) s1 s2 hW⟩
    cases d with
    | false =>
      obtain rfl : KS = { dom := K.dom } := (Except.ok.inj eKS).symm
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      obtain ⟨fg', hB'⟩ := fin' { dom := D.dom } #[] fg1 ho1 (hE1.2.2 hI)
        (by rw [Array.append_empty]; exact ⟨hD.1.mono get_app, trivial, trivial⟩)
      exact ⟨fg', by rw [Array.append_empty] at hB'; exact hB'⟩
    | true =>
      obtain ⟨dm, dv, hdk, rfl⟩ := hdom rfl
      obtain ⟨z, hz, hzs⟩ := zMax_ok XR.n
      have e1 : W1.regs = W1.n :: (Cols.regs W1.key ++ Cols.regs W1.val) := by simp [TabB.regs, Cols.regs_append]
      have h1 := hW1
      rw [TabHolds, e1, tabVals] at h1
      obtain ⟨hn1, hkv⟩ := mapM_get_cons h1
      obtain ⟨hx1, -⟩ := mapM_split (ColsOf.regs_length c1 XR.key) hkv
      simp only [↓reduceIte, domOf, bind_assoc, pure_bind]
      exact nubB_builds A h63 c1 hx1 hn1 hdk hz
        (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) ho1
        fun fg2 k cs' ys2 _ hE2 ho2 hsh hr => by
          obtain ⟨a1, a2⟩ := mapM_get_cons hr
          exact fin' _ ys2 fg2 ho2 (hE2.2.2 (hE1.2.2 hI)) ⟨⟨a1, ColsOf.shape A c1 hsh, a2⟩, trivial, trivial⟩

theorem Grows.pairB (A B C : Obj) (R S : TabB) : Grows I (Plan.pairB A B C R S) := by
  unfold Plan.pairB
  exact (Grows.repath _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ =>
    (show Grows I (Plan.compB _ _) by
      rw [Plan.compB, compWithB_eq]; exact Grows.funT fun Us => Grows.compWithBody _ Us).bind fun _ =>
    (Grows.repath _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ =>
    Grows.pure _

/-- **The `⟨,⟩` arm**: `bothB`'s two orders, each `bldSound_dom` at `pairB`, `Tab.pair`: where `R` alone runs on
    demand, `S` at `D`'s domain then `R` at its `domOf`, else `R` first, `S` at its `domOf` where `S` runs on demand.
    `hPT` gives typing for `pairB` on tables anywhere, including below `m`. The proof uses it for the `repath` and
    `compB` calls on the first operand's table. -/
theorem nodeSound_pair {A B C : Obj} (R : Tm A B) (S : Tm A C) (ihR : NodeSound R) (ihS : NodeSound S)
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hPT : ∀ m r s, Typed m (fun _ => True) (pairB A B C r s)) : NodeSound (.pair R S) := by
  obtain ⟨gtR, TR, bR⟩ := ihR
  obtain ⟨gtS, TS, bS⟩ := ihS
  have hn1 : ∀ σ D, (R.dem σ.dem [] true && !S.dem σ.dem [] true) = true → nodeB σ D (.pair R S) =
      (do
        let r ← tabB σ { dom := D.dom } S
        (fun s r => pairB A B C r s) r (← tabB σ (← if true then (do let p ← domOf r; pure { dom := some p })
          else pure { dom := D.dom }) R)) :=
    fun σ D h => by rw [nodeB]; simp [bothB, h, bind_assoc]
  have hn2 : ∀ σ D, (R.dem σ.dem [] true && !S.dem σ.dem [] true) = false → nodeB σ D (.pair R S) =
      (do
        let r ← tabB σ { dom := D.dom } R
        pairB A B C r (← tabB σ (← if S.dem σ.dem [] true then (do let p ← domOf r; pure { dom := some p })
          else pure { dom := D.dom }) S)) :=
    fun σ D h => by rw [nodeB]; simp [bothB, h, bind_assoc]
  have hG : ∀ Γ, Tm.SlotsOk Γ (.pair R S) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.pair R S)) :=
    fun Γ hs σ hg D => by
    cases h : (R.dem σ.dem [] true && !S.dem σ.dem [] true)
    · rw [hn2 σ D h]; exact Grows.domNode _ _ (gtR Γ hs.1 σ hg).1 (gtS Γ hs.2 σ hg).1 (Grows.pairB A B C) D
    · rw [hn1 σ D h]; exact Grows.domNode _ _ (gtS Γ hs.2 σ hg).1 (gtR Γ hs.1 σ hg).1 (fun s r => Grows.pairB A B C r s) D
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.pair R S) → ∀ σ, VarsGrow Γ σ → ∀ m D, Typed m (fun _ => True) (nodeB σ D (.pair R S)) :=
    fun Γ hs σ hg m D => by
    cases h : (R.dem σ.dem [] true && !S.dem σ.dem [] true)
    · rw [hn2 σ D h]; exact Typed.domNode _ _ (gtR Γ hs.1 σ hg).2 (gtS Γ hs.2 σ hg).2 hPT m D
    · rw [hn1 σ D h]; exact Typed.domNode _ _ (gtS Γ hs.2 σ hg).2 (gtR Γ hs.1 σ hg).2 (fun m s r => hPT m r s) m D
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩, fun δ θ K =>
    if R.dem δ [] true && !S.dem δ [] true then do
      let Y ← TS δ θ { dom := K.dom }
      (← TR δ θ (← if true then (fun p => ({ dom := some p } : Known A B)) <$> Vals.nub Y.key else
        pure { dom := K.dom })).pair Y
    else do
      let X ← TR δ θ { dom := K.dom }
      X.pair (← TS δ θ (← if S.dem δ [] true then
        (fun p => ({ dom := some p } : Known A C)) <$> Vals.nub X.key else pure { dom := K.dom })),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  -- `@`: the expected `BldSound` would otherwise be unfolded and its `{K}` introduced before the tables unify
  cases h : (R.dem σ.dem [] true && !S.dem σ.dem [] true)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    refine @bldSound_dom ω Γ A B C (.prod B C) R S (.pair R S) σ ρ R0 (TR σ.dem θ) (TS σ.dem θ) _ (pairB A B C) Tab.pair
      (fun o => by rw [PlanOk] at o; exact o.2 h) (fun D => hn2 σ D h)
      (bR Γ hs.1 σ ω ρ θ R0 hg hσ) (bS Γ hs.2 σ ω ρ θ R0 hg hσ) h63 ColsOf.prod_inv
      (fun hU wX wY => Tab.pair_wf hU wX wY)
      (fun hU wX wY x hX hY q => (Tab.pair_holds hU wX wY x q).trans
        ⟨fun ⟨a, b⟩ => ⟨(hX _).1 a, (hY ⟨_, a⟩ _).1 b⟩,
          fun ⟨a, b⟩ => ⟨(hX _).2 a, (hY ⟨_, (hX _).2 a⟩ _).2 b⟩⟩)
      (fun hU wX wY c1 c2 d1 d2 h1 h2 ho hk => pairB_builds hc h63 wX wY c1 c2 d1 d2 h1 h2 hU ho hk)
      (hG Γ hs σ hg) (hTy Γ hs σ hg)
  · simp only [h, ↓reduceIte]
    refine @bldSound_dom ω Γ A C B (.prod B C) S R (.pair R S) σ ρ R0 (TS σ.dem θ) (TR σ.dem θ) true
      (fun s r => pairB A B C r s) (fun Y X => X.pair Y)
      (fun o => by rw [PlanOk] at o; exact ⟨(o.1 h).1, fun _ => (o.1 h).2, fun e => nomatch e⟩)
      (fun D => hn1 σ D h) (bS Γ hs.2 σ ω ρ θ R0 hg hσ) (bR Γ hs.1 σ ω ρ θ R0 hg hσ) h63 (fun h => (ColsOf.prod_inv h).symm)
      (fun hU wX wY => Tab.pair_wf hU wY wX)
      (fun hU wX wY x hX hY q => (Tab.pair_holds hU wY wX x q).trans
        ⟨fun ⟨a, b⟩ => ⟨(hY ⟨_, b⟩ _).1 a, (hX _).1 b⟩,
          fun ⟨a, b⟩ => ⟨(hY ⟨_, (hX _).2 b⟩ _).2 a, (hX _).2 b⟩⟩)
      (fun hU wX wY c1 c2 d1 d2 h1 h2 ho hk => pairB_builds hc h63 wY wX d1 d2 c1 c2 h2 h1 hU ho hk)
      (hG Γ hs σ hg) (hTy Γ hs σ hg)

theorem Grows.tryCatch {α : Type} {b : Bld α} {h : BErr → Bld α} (hb : Grows I b) (hh : ∀ e, Grows I (h e)) :
    Grows I (tryCatchThe BErr b h) := fun s x s' hr => by
  have e : (tryCatchThe BErr b h).run s = tryCatchThe BErr (b.run s) fun e => (h e).run s := rfl
  rw [e] at hr
  cases hb' : b.run s with
  | ok p => rw [hb'] at hr; exact hb s x s' (hb'.trans hr)
  | error err => rw [hb'] at hr; exact hh err s x s' hr

theorem Typed.tryCatch {α : Type} {m : Nat} {Q : α → Prop} {b : Bld α} {h : BErr → Bld α} (hb : Typed m Q b)
    (hh : ∀ e, Typed m Q (h e)) : Typed m Q (tryCatchThe BErr b h) := fun is n fs gs pre x s' hm hr => by
  have e : (tryCatchThe BErr b h).run (is, n, fs, gs, pre) =
      tryCatchThe BErr (b.run (is, n, fs, gs, pre)) fun e => (h e).run (is, n, fs, gs, pre) := rfl
  rw [e] at hr
  cases hb' : b.run (is, n, fs, gs, pre) with
  | ok p => rw [hb'] at hr; exact hb is n fs gs pre x s' hm (hb'.trans hr)
  | error err => rw [hb'] at hr; exact hh err is n fs gs pre x s' hm hr

theorem Grows.compSelB (bits : Nat) (R S : TabB) : Grows I (Plan.compSelB bits R S) := by
  rw [compSelB_eq]
  exact Grows.funT fun Us => by
    rcases Us with _ | ⟨R, _ | ⟨S, _ | _⟩⟩ <;> first | exact Grows.throw _ | exact Grows.compSelBody _ _ _

/-- `compSelBody` pushes a `lit` and a `call1` before its `iteT`: never spliced. -/
theorem Pushes.compSelBody (bits : Nat) (R S : TabB) : Pushes 2 (Plan.compSelBody bits R S) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  unfold Plan.compSelBody
  refine Pushes.bind (k := 0) (l := 2)
    (Pushes.typed (Typed.groupsB (m := 0) (fun a _ => z a) (fun a _ => z a))) fun x => ?_
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.prefixB (lv := 0) (z _) (z _))) fun q => ?_
  obtain ⟨_, T⟩ := q
  refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun _ => ?_
  refine (Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _) fun _ => ?_).le (by omega)
  refine Pushes.typed ((Typed.lit _).bind fun _ _ => (Typed.call1 fun a _ => z a).bind fun _ _ =>
    (Typed.call1 fun a _ => z a).bind fun big _ => (Typed.andB (z big) ?_).bind fun win _ =>
      Typed.iteT (z win) Typed.compBitsB (Typed.compGroupsT (fun a _ => z a) (fun a _ => z a) (fun a _ => z a)
        fun _ _ _ hR hS hx => Typed.compFromWithB hR hS hx))
  exact (Typed.codeB _ (z _) fun a _ => z a).bind fun a ha => (Typed.codeB _ (z _) fun a _ => z a).bind fun b hb =>
    Typed.bitsWinB (z _) (z _) ha.1 hb.1

/-- `compSelB` on tables anywhere: a plan function never spliced (`Pushes.compSelBody`), its answer fresh. -/
theorem Typed.compSelBAny {m : Nat} (bits : Nat) (R S : TabB) :
    Typed m (fun U => AllGe m U.regs) (Plan.compSelB bits R S) := by
  rw [compSelB_eq]
  refine Typed.funTNS (fun Us hU => ?_) fun Us n fg U s' h => ?_
  · rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> try exact Typed.throw _
    exact (Typed.compSelBody bits (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))).mono
      fun _ _ => trivial
  · rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h <;> try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (Pushes.compSelBody _ _ _) h

theorem Grows.compTB {s : Dom → Bld TabB} (hs : ∀ d, Grows I (s d)) (R : TabB) (ds : Bool)
    (ran : Option (Nat × Cols)) : Grows I (Plan.compTB R s ds ran) := by
  unfold Plan.compTB
  refine Grows.bind ?_ fun _ => Grows.compSelB _ _ _
  split
  · exact (Grows.nubB _ _).bind fun _ => hs _
  · exact Grows.tryCatch (hs _) fun e => Grows.tryCatch ((Grows.nubB _ _).bind fun _ => hs _) fun _ => Grows.throw e

/-- `compTB` is typed where `s` and `compSelB` are, on tables anywhere. -/
theorem Typed.compTB {m : Nat} {s : Dom → Bld TabB} (hs : ∀ d, Typed m (fun _ => True) (s d))
    (hc : ∀ r s', Typed m (fun _ => True) (Plan.compSelB Tab.bitsMax r s')) (R : TabB) (ds : Bool)
    (ran : Option (Nat × Cols)) : Typed m (fun _ => True) (Plan.compTB R s ds ran) := by
  unfold Plan.compTB
  refine Typed.bind (Q := fun _ => True) ?_ fun s' _ => hc R s'
  split
  · exact (Typed.nubBAny _ _).bind fun _ _ => hs _
  · exact Typed.tryCatch (hs _) fun e =>
      Typed.tryCatch ((Typed.nubBAny _ _).bind fun _ _ => hs _) fun _ => Typed.throw e

/-- `Option.isNone` as `nodeB`'s `≫` reads it, against the `Shape` bit `isSome`. -/
theorem isNone_not_isSome {α : Type} (o : Option α) : o.isNone = !o.isSome := by cases o <;> rfl

/-- **`R ≫ S`, `R` first** (`rFirst`, the order `nodeB` tries first off `R.dem ∧ D` knowing only its range): `R` at
    `D`'s domain, then `compTB`: `S` at the nub of `R`'s range and `D`'s range where `S` runs on demand, else closed
    (`compTB`'s fallback to the nub is not taken: `PlanOk` asks `S` closed), then `compSelB` (`compTB_builds`). -/
theorem bldSound_compR {Γ : Slots} {A B C : Obj} {R : Tm A B} {S : Tm B C} {σ : Vars} {ρ : Rel.Lang.Val} {R0 : Array Val}
    {TR : Known A B → Except String (Tab A B)} {TS : Known B C → Except String (Tab B C)}
    (bR : BldSound Γ R0 (PlanOk σ ω · R) (fun D => tabB σ D R) (R.den ρ) TR)
    (bS : BldSound Γ R0 (PlanOk σ ω · S) (fun D => tabB σ D S) (S.den ρ) TS)
    (hsel : CompSelSpec (Slots.Ok Γ) A B C (CompSelTot A B C) Tab.bitsMax) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hG : ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.comp R S))) (hTy : ∀ m D, Typed m (fun _ => True) (nodeB σ D (.comp R S))) :
    BldSound Γ R0 (fun s => PlanOk σ ω s (.comp R S) ∧ (R.dem σ.dem [] && !s.1 && s.2.1) = false)
      (fun D => tabB σ D (.comp R S)) ((Tm.comp R S).den ρ)
      (fun K => do
        let X ← TR { dom := K.dom }
        X.compSel Tab.bitsMax (← TS (← if S.dem σ.dem [] then
          (fun p => ({ dom := some p, ran := K.ran } : Known B C)) <$> Vals.nub X.val else pure {}))) := by
  intro K ⟨hok, hc⟩ hA hB hK U hU
  rw [PlanOk] at hok
  obtain ⟨hBc, hok⟩ := hok
  obtain ⟨oR, oSt, oSf⟩ := hok.2 hc
  obtain ⟨XR, eR, hU⟩ := GenK.bind_ok hU
  obtain ⟨KS, eKS, hU⟩ := GenK.bind_ok hU
  obtain ⟨XS, eS, hU⟩ := GenK.bind_ok hU
  obtain ⟨wR, rR, bXR⟩ := bR (K := { dom := K.dom }) oR hA hBc hK.dom XR eR
  have hran : S.dem σ.dem [] = true → ∃ (lm : USize) (lv : Vals B lm),
      Vals.nub XR.val = .ok ⟨lm, lv⟩ ∧ KS = { dom := some ⟨lm, lv⟩, ran := K.ran } := by
    intro hd
    rw [if_pos hd] at eKS
    obtain ⟨⟨lm, lv⟩, hdl, e⟩ := except_map_ok eKS
    exact ⟨lm, lv, hdl, e.symm⟩
  have hclosed : S.dem σ.dem [] = false → KS = {} := fun hd =>
    (Except.ok.inj (by simpa only [hd, Bool.false_eq_true, ↓reduceIte] using eKS)).symm
  -- `S` is built closed or at the nub of `XR`'s range with `K`'s range.
  have hctx : PlanOk σ ω KS.shape S ∧ KS.WF ∧ (∀ b, (∃ x, XR.Holds x b) → KS.den.1 b b) ∧
      (∀ c, K.den.2 c c → KS.den.2 c c) ∧ KS.pairs = none := by
    cases hd : S.dem σ.dem [] with
    | true =>
      obtain ⟨lm, lv, hdl, rfl⟩ := hran hd
      refine ⟨oSt hd, ⟨Vals.nub_wf hdl wR.2, hK.2.1, trivial⟩, fun b ⟨x, i, _, hy⟩ => ?_, fun c h => h, rfl⟩
      obtain ⟨j, hj⟩ := (Vals.nub_rows hdl wR.2 b).2 ⟨i, hy⟩
      exact ⟨j, hj.symm, hj.symm⟩
    | false =>
      obtain rfl := hclosed hd
      exact ⟨oSf hd, Rel.Known.wf_empty, fun b _ => (by simp [Rel.Known.den, Core.Rel.id]),
        fun c _ => (by simp [Rel.Known.den, Core.Rel.id]), rfl⟩
  obtain ⟨oS, wKS, hKS, hKSr, hKSp⟩ := hctx
  obtain ⟨wS, rS, bXS⟩ := bS oS hBc hB wKS XS eS
  have hpre := compSel_pre hU
  refine ⟨Tab.compSel_wf hU wR wS, fun x c h1 h2 _ => ?_, fun {D rs fg kk out} hR0 hD hfo hI hkk => ?_⟩
  · have rR' : ∀ b, XR.Holds x b ↔ R.den ρ x b := fun b =>
      rR x b h1 (by simp [Rel.Known.den, Core.Rel.id]) trivial
    have rS' : ∀ b, (∃ x, XR.Holds x b) → (XS.Holds b c ↔ S.den ρ b c) := fun b hb =>
      rS b c (hKS b hb) (hKSr c h2) (by simp [Rel.Known.on, hKSp])
    show U.Holds x c ↔ _
    rw [Tab.compSel_holds hU wR wS]
    exact ⟨fun ⟨b, p, q⟩ => ⟨b, (rR' b).1 p, (rS' b ⟨x, p⟩).1 q⟩,
      fun ⟨b, p, q⟩ => ⟨b, (rR' b).2 p, (rS' b ⟨x, (rR' b).2 p⟩).2 q⟩⟩
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.comp R S) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
    have hcD : (R.dem σ.dem [] && D.dom.isNone && D.ran.isSome) = false := by
      have e1 : D.dom.isSome = K.dom.isSome := congrArg Prod.fst hD.shape
      have e2 : D.ran.isSome = K.ran.isSome := congrArg (fun s : Shape => s.2.1) hD.shape
      rw [isNone_not_isSome, e1, e2]; exact hc
    rw [nodeB, if_neg (by simp [hcD])]
    suffices h : ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg'
        ((do compTB (← tabB σ { dom := D.dom } R) (tabB σ · S) (S.dem σ.dem []) D.ran) >>= kt) rs ot by
      obtain ⟨fg', h⟩ := h; exact ⟨fg', Builds.tryCatch h⟩
    rw [bind_assoc]
    refine bXR hR0 ⟨hD.1, trivial, trivial⟩ hfo hI fun fg1 W1 ys1 _ hE1 ho1 c1 c2 hW1 => ?_
    refine compTB_builds hsel h63 (D := fun d rs' => Extends R0 rs' ∧ DomHolds d KS rs')
      (fun ⟨he, hd⟩ ho hIs hk => bXS he hd ho hIs hk) c1 c2 hW1 ?_ hU ⟨wR, wS, hpre⟩ ho1 (hE1.2.2 hI)
      fun fg2 W ys _ _ _ s1 s2 hW => ⟨fg2, hk fg2 W _ (fun h => get_app (get_app h)) s1 s2 hW⟩
    cases hd : S.dem σ.dem []
    · obtain rfl := hclosed hd
      exact ⟨fun h => get_app (hR0 h), trivial, trivial, trivial⟩
    · obtain ⟨lm, lv, hdl, rfl⟩ := hran hd
      exact ⟨lm, lv, hdl, fun k cs' ys hcs hr => ⟨fun h => get_app (get_app (hR0 h)),
        ⟨(mapM_get_cons hr).1, hcs, (mapM_get_cons hr).2⟩, hD.2.1.mono fun h => get_app (get_app h), trivial⟩⟩

/-- **`R ≫ S`, `S` first** (`sFirst`, tried first where `R` runs on demand and `D` knows only its range): `S` at
    `D`'s range, then `R` at `D`'s domain and the nub of `S`'s domain (`domOf`), then `compSelB`. -/
theorem bldSound_compS {Γ : Slots} {A B C : Obj} {R : Tm A B} {S : Tm B C} {σ : Vars} {ρ : Rel.Lang.Val} {R0 : Array Val}
    {TR : Known A B → Except String (Tab A B)} {TS : Known B C → Except String (Tab B C)}
    (bR : BldSound Γ R0 (PlanOk σ ω · R) (fun D => tabB σ D R) (R.den ρ) TR)
    (bS : BldSound Γ R0 (PlanOk σ ω · S) (fun D => tabB σ D S) (S.den ρ) TS)
    (hsel : CompSelSpec (Slots.Ok Γ) A B C (CompSelTot A B C) Tab.bitsMax) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hG : ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.comp R S))) (hTy : ∀ m D, Typed m (fun _ => True) (nodeB σ D (.comp R S))) :
    BldSound Γ R0 (fun s => PlanOk σ ω s (.comp R S) ∧ (R.dem σ.dem [] && !s.1 && s.2.1) = true)
      (fun D => tabB σ D (.comp R S)) ((Tm.comp R S).den ρ)
      (fun K => do
        let Y ← TS { ran := K.ran }
        (← TR (← (fun p => ({ dom := K.dom, ran := some p } : Known A B)) <$> Vals.nub Y.key)).compSel
          Tab.bitsMax Y) := by
  intro K ⟨hok, hc⟩ hA hB hK U hU
  rw [PlanOk] at hok
  obtain ⟨hBc, hok⟩ := hok
  obtain ⟨oS, oR⟩ := hok.1 hc
  obtain ⟨XS, eS, hU⟩ := GenK.bind_ok hU
  obtain ⟨KR, eKR, hU⟩ := GenK.bind_ok hU
  obtain ⟨⟨dm, dv⟩, hdk, e⟩ := except_map_ok eKR
  subst KR
  obtain ⟨XR, eR, hU⟩ := GenK.bind_ok hU
  obtain ⟨wS, rS, bXS⟩ := bS (K := { ran := K.ran }) oS hBc hB ⟨trivial, hK.2.1, trivial⟩ XS eS
  obtain ⟨wR, rR, bXR⟩ := bR (K := { dom := K.dom, ran := some ⟨dm, dv⟩ }) oR hA hBc
    ⟨hK.1, Vals.nub_wf hdk wS.1, trivial⟩ XR eR
  obtain ⟨z, hz, hzs⟩ := zMax_ok XS.n
  have hpre := compSel_pre hU
  refine ⟨Tab.compSel_wf hU wR wS, fun x c h1 h2 _ => ?_, fun {D rs fg kk out} hR0 hD hfo hI hkk => ?_⟩
  · have rS' : ∀ b, XS.Holds b c ↔ S.den ρ b c := fun b =>
      rS b c (by simp [Rel.Known.den, Core.Rel.id]) h2 trivial
    have rR' : ∀ b, (∃ c', XS.Holds b c') → (XR.Holds x b ↔ R.den ρ x b) := fun b ⟨_, i, hb, _⟩ => by
      obtain ⟨j, hj⟩ := (Vals.nub_rows hdk wS.1 b).2 ⟨i, hb⟩
      exact rR x b h1 ⟨j, hj.symm, hj.symm⟩ trivial
    show U.Holds x c ↔ _
    rw [Tab.compSel_holds hU wR wS]
    exact ⟨fun ⟨b, p, q⟩ => ⟨b, (rR' b ⟨c, q⟩).1 p, (rS' b).1 q⟩,
      fun ⟨b, p, q⟩ => ⟨b, (rR' b ⟨c, (rS' b).2 q⟩).2 p, (rS' b).2 q⟩⟩
  · show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.comp R S) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk => ?_) hkk
    have hcD : (R.dem σ.dem [] && D.dom.isNone && D.ran.isSome) = true := by
      have e1 : D.dom.isSome = K.dom.isSome := congrArg Prod.fst hD.shape
      have e2 : D.ran.isSome = K.ran.isSome := congrArg (fun s : Shape => s.2.1) hD.shape
      rw [isNone_not_isSome, e1, e2]; exact hc
    rw [nodeB, if_pos hcD]
    suffices h : ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' ((do
        let s ← tabB σ { ran := D.ran } S
        compSelB Tab.bitsMax (← tabB σ { dom := D.dom, ran := some (← domOf s) } R) s) >>= kt) rs ot by
      obtain ⟨fg', h⟩ := h; exact ⟨fg', Builds.tryCatch h⟩
    simp only [bind_assoc]
    refine bXS hR0 ⟨trivial, hD.2.1, trivial⟩ hfo hI fun fg1 W1 ys1 _ hE1 ho1 c1 c2 hW1 => ?_
    have e1 : W1.regs = W1.n :: (Cols.regs W1.key ++ Cols.regs W1.val) := by simp [TabB.regs, Cols.regs_append]
    have h1 := hW1
    rw [TabHolds, e1, tabVals] at h1
    obtain ⟨hn1, hkv⟩ := mapM_get_cons h1
    obtain ⟨hx1, -⟩ := mapM_split (ColsOf.regs_length c1 XS.key) hkv
    simp only [domOf]
    exact nubB_builds B h63 c1 hx1 hn1 hdk hz (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) ho1
      fun fg2 k cs' ys2 _ hE2 ho2 hsh hr => by
        obtain ⟨a1, a2⟩ := mapM_get_cons hr
        exact bXR (fun h => get_app (get_app (hR0 h)))
          ⟨hD.1.mono fun h => get_app (get_app h), ⟨a1, ColsOf.shape B c1 hsh, a2⟩, trivial⟩ ho2 (hE2.2.2 (hE1.2.2 hI))
          fun fg3 W2 ys3 _ _ ho3 d1 d2 hW2 => hsel d1 d2 c1 c2 hW2 (mapM_get_app (mapM_get_app hW1)) hU
            ⟨wR, wS, hpre⟩ ho3 fun fg4 W ys _ _ _ s1 s2 hW => ⟨fg4, hk fg4 W _
              (fun h => get_app (get_app (get_app (get_app h)))) (ColsOf.shape A d1 s1) (ColsOf.shape C c2 s2) hW⟩

/-- **The `≫` arm**: the order `nodeB` tries first (`bldSound_compS` where `R` runs on demand and the context knows
    only its range, else `bldSound_compR`); `PlanOk` requires the first order. The successful run yields `CompBitsPre`
    and the nub used in that order. `hCT` gives typing for `compSelB` on tables anywhere. -/
theorem nodeSound_comp {A B C : Obj} (R : Tm A B) (S : Tm B C) (ihR : NodeSound R) (ihS : NodeSound S)
    (hT : TagOff) (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (hbits : Tab.bitsMax < 2 ^ 32)
    (hCT : ∀ m r s, Typed m (fun _ => True) (compSelB Tab.bitsMax r s)) : NodeSound (.comp R S) := by
  obtain ⟨gtR, TR, bR⟩ := ihR
  obtain ⟨gtS, TS, bS⟩ := ihS
  have hsel : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I], CompSelSpec I A B C (CompSelTot A B C) Tab.bitsMax :=
    compSelB_builds hT hc h63 h64 hbits A B C (packT_tabSpecWF h63 (A := A) (B := C))
  have hG : ∀ Γ, Tm.SlotsOk Γ (.comp R S) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.comp R S)) :=
    fun Γ hs σ hg D => by
    have gT : ∀ D, Grows (Slots.Ok Γ) (tabB σ D R) := fun D => by rw [tabB]; exact Grows.funT fun _ => (gtR Γ hs.1 σ hg).1 D
    have gS : ∀ D, Grows (Slots.Ok Γ) (tabB σ D S) := fun D => by rw [tabB]; exact Grows.funT fun _ => (gtS Γ hs.2 σ hg).1 D
    have gr := (gT { dom := D.dom }).bind fun r => Grows.compTB gS r (S.dem σ.dem []) D.ran
    have gs := (gS { ran := D.ran }).bind fun s => (Grows.nubB s.n s.key).bind fun p =>
      (gT { dom := D.dom, ran := some p }).bind fun r => Grows.compSelB Tab.bitsMax r s
    rw [nodeB]
    split
    · exact Grows.tryCatch gs fun e => Grows.tryCatch gr fun _ => Grows.throw e
    · exact Grows.tryCatch gr fun e => Grows.tryCatch gs fun _ => Grows.throw e
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.comp R S) → ∀ σ, VarsGrow Γ σ → ∀ m D, Typed m (fun _ => True) (nodeB σ D (.comp R S)) :=
    fun Γ hs σ hg m D => by
    have tr := (Typed.tabB ((gtR Γ hs.1 σ hg).2 m { dom := D.dom })).bind fun r _ =>
      Typed.compTB (fun d => Typed.tabB ((gtS Γ hs.2 σ hg).2 m d)) (hCT m) r (S.dem σ.dem []) D.ran
    have ts := (Typed.tabB ((gtS Γ hs.2 σ hg).2 m { ran := D.ran })).bind fun s _ =>
      (Typed.nubBAny (m := m) s.n s.key).bind fun p _ =>
      (Typed.tabB ((gtR Γ hs.1 σ hg).2 m { dom := D.dom, ran := some p })).bind fun r _ => hCT m r s
    rw [nodeB]
    split
    · exact Typed.tryCatch ts fun e => Typed.tryCatch tr fun _ => Typed.throw e
    · exact Typed.tryCatch tr fun e => Typed.tryCatch ts fun _ => Typed.throw e
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩, fun δ θ K =>
    if R.dem δ [] && !K.dom.isSome && K.ran.isSome then do
      let Y ← TS δ θ { ran := K.ran }
      (← TR δ θ (← (fun p => ({ dom := K.dom, ran := some p } : Known A B)) <$> Vals.nub Y.key)).compSel
        Tab.bitsMax Y
    else do
      let X ← TR δ θ { dom := K.dom }
      X.compSel Tab.bitsMax (← TS δ θ (← if S.dem δ [] then
        (fun p => ({ dom := some p, ran := K.ran } : Known B C)) <$> Vals.nub X.val else pure {})),
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  intro K hok hA hB hK X hX
  cases h : (R.dem σ.dem [] && !K.dom.isSome && K.ran.isSome)
  · refine bldSound_compR (bR Γ hs.1 σ ω ρ θ R0 hg hσ) (bS Γ hs.2 σ ω ρ θ R0 hg hσ) hsel h63
      (hG Γ hs σ hg) (hTy Γ hs σ hg) (K := K) ⟨hok, h⟩ hA hB hK X ?_
    simpa only [h, Bool.false_eq_true, ↓reduceIte] using hX
  · refine bldSound_compS (bR Γ hs.1 σ ω ρ θ R0 hg hσ) (bS Γ hs.2 σ ω ρ θ R0 hg hσ) hsel h63
      (hG Γ hs σ hg) (hTy Γ hs σ hg) (K := K) ⟨hok, h⟩ hA hB hK X ?_
    simpa only [h, ↓reduceIte] using hX

/-! ### Leaves on demand -/

/-- `coreflB` on a count and columns anywhere: `nubB`'s answer, paired. -/
theorem Typed.coreflBAny {m : Nat} (n : Nat) (cs : Cols) : Typed m (fun _ => True) (Plan.coreflB n cs) := by
  unfold Plan.coreflB; exact (Typed.nubBAny n cs).bind fun _ _ => Typed.pure trivial

/-- **The `𝟙` arm**: `coreflB` of the side the context knows first (`D.dom <|> D.ran`), `Tab.idU` of it
    (`coreflB_dom_builds`, nub kernel facts by `zMax_ok`). -/
theorem nodeSound_id {A : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (.id : Tm A A) := by
  refine nodeSound_leaf (w := "𝟙") (fun D => D.dom <|> D.ran) (fun K => K.dom <|> K.ran) Plan.coreflB
    (fun x => Tab.idU x) (fun σ D => by rw [nodeB])
    (fun {D K rs} h => ?_) (fun {K c} hK e => ?_) (fun x U wx h => Tab.idU_wf h wx)
    (fun ρ K n x U hK e h => ?_) (fun n X => Grows.coreflB n X) (fun m n X => Typed.coreflBAny n X) ?_
  · show SideHolds A rs (D.dom <|> D.ran) (K.dom <|> K.ran)
    obtain ⟨h1, h2, -⟩ := h
    revert h1 h2
    generalize D.dom = a; generalize K.dom = b
    cases a <;> cases b <;> intro h1 h2 <;> first | exact h2 | exact h1 | exact h1.elim
  · have e' : (K.dom <|> K.ran) = some c := e
    have := hK.side; rw [e'] at this; exact this
  · have e' : (K.dom <|> K.ran) = some ⟨n, x⟩ := e
    refine (GenK.reps_iff _ _ _).1 (GenK.id_sound K hK) U ?_
    simp only [GenK.id, Rel.Rel.runE, e', Option.elim]; exact h
  · intro _ _ n nv x cs rs U fg kk out hn hcs _ hx _ hU hfo hkk
    obtain ⟨z, hz, hzs⟩ := zMax_ok nv
    exact coreflB_dom_builds (R := ⟨nv, x, x⟩) h63 hcs hx hn hU hz
      (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) hfo
      fun fg2 W ys he hf ho s1 s2 hW => hkk fg2 W ys he hf ho (ColsOf.shape A hcs s1) (ColsOf.shape A hcs s2) hW

/-- **A leaf on demand reading its domain** (`π₁`, `π₂`, `∋`, `inl`, `inr`, `inl°`, `inr°`): `nodeSound_leaf` at
    `D.dom`, `K.dom`, the code `ofVals` (its table `g` of the known domain). -/
theorem nodeSound_dom {A B : Obj} {t : Tm A B} {w : String} (f : Nat → Cols → Bld TabB)
    (g : {n : USize} → Vals A n → Except String (Tab A B))
    (hn : ∀ σ D, nodeB σ D t = known w D.dom >>= fun p => f p.1 p.2)
    (hwf : ∀ {n : USize} (x : Vals A n) U, Vals.WF x → g x = .ok U → U.WF)
    (hrep : ∀ ρ {n : USize} (x : Vals A n) U, Vals.WF x → g x = .ok U →
      ∀ a b, rep U a b ↔ (∃ i, x.row i = a) ∧ t.den ρ a b)
    (hG : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] n X, Grows I (f n X)) (hTy : ∀ m n X, Typed m (fun _ => True) (f n X))
    (hf : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] {n : Nat} {nv : USize} {x : Vals A nv} {cs : Cols} {rs : Array Val} {U : Tab A B}
      {fg : Array Fun × Array Fun} {kk : TabB → Bld (Array Nat)} {out : Array Val},
      rs[n]? = some (.size nv) → ColsOf A cs → (∃ c, ColsOf B c) →
      (Cols.regs cs).mapM (fun i => rs[i]?) = some x.regVals →
      Vals.WF x → g x = .ok U → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt I fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf B W.val → TabHolds W U (rs ++ ys) →
        ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf I fg fg' (f n cs >>= kk) rs out) :
    NodeSound t := by
  refine nodeSound_leaf (C := A) (w := w) (fun D => D.dom) (fun K => K.dom) f g hn
    (fun h => h.1) (fun {K c} hK e => ?_) hwf (fun ρ K n x U hK e h => ?_) hG hTy hf
  · have e' : K.dom = some c := e
    have := hK.1; rw [e'] at this; exact this
  · have e' : K.dom = some ⟨n, x⟩ := e
    have wx : Vals.WF x := by have := hK.1; rw [e'] at this; exact this
    exact fun a b ha _ _ => (hrep ρ x U wx h a b).trans (and_iff_right ((GenK.side_some e' a).1 ha))

/-- `repath` on columns anywhere: it emits nothing (`Typed.repath` with no claim on the answer's registers). -/
theorem Typed.repathAny {m : Nat} (A : Obj) :
    ∀ (pre : String) (cs : Cols), Typed m (fun _ => True) (Plan.repath A pre cs) := by
  match A with
  | .prod a b =>
    intro pre cs; simp only [Plan.repath]
    exact (Typed.repathAny a _ _).bind fun _ _ => (Typed.repathAny b _ _).bind fun _ _ => Typed.pure trivial
  | .arr b | .set b | .nonEmpty b =>
    intro pre cs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Typed.throw _ | exact (Typed.repathAny b _ _).bind fun _ _ => Typed.pure trivial
  | .sum a b =>
    intro pre cs
    rcases hb : Obj.band a b with _ | t <;>
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;>
      simp only [Plan.repath, hb] <;> first | exact Typed.throw _ | exact Typed.pure trivial |
        exact (Typed.repathAny a _ _).bind fun _ _ => (Typed.repathAny b _ _).bind fun _ _ => Typed.pure trivial
  | .atom _ | .one | .fix _ =>
    intro pre cs
    rcases cs with _ | ⟨⟨p, t', e⟩ | ⟨p, m', lo, hi, f⟩ | ⟨p, tag, x, y⟩, _ | ⟨d, cs⟩⟩ <;> simp only [Plan.repath] <;>
      first | exact Typed.throw _ | exact Typed.pure trivial

/-- `pairB` on tables anywhere: its `compB` is a plan function never spliced (`Pushes.compFromWithB`), so the
    answer, `compB`'s columns repathed, is fresh. -/
theorem Typed.pairBAny {m : Nat} (A B C : Obj) (R S : TabB) :
    Typed m (fun U => AllGe m U.regs) (Plan.pairB A B C R S) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  have hc : ∀ R S, Typed m (fun U => AllGe m U.regs) (Plan.compB R S) := fun R S => by
    rw [Plan.compB, compWithB_eq]
    refine Typed.funTNS (fun Us hU => (Typed.compWithBody hU).mono fun _ _ => trivial) fun Us n fg U s' h => ?_
    rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> dsimp only [Plan.compWithBody] at h <;>
      try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (Pushes.bind (k := 0) (l := 2)
      (Pushes.typed (Typed.groupsB (m := 0) (fun a _ => z a) (fun a _ => z a))) fun x => Pushes.compFromWithB _ _ _ x) h
  unfold Plan.pairB
  refine (Typed.repathAny A _ _).bind fun _ _ => (Typed.repathAny B _ _).bind fun _ _ => (hc _ S).bind fun T hT => ?_
  have hk : AllGe m (Cols.regs T.key) := fun a ha => hT a (by simp [TabB.regs, Cols.regs_append, ha])
  have hv : AllGe m (Cols.regs T.val) := fun a ha => hT a (by simp [TabB.regs, Cols.regs_append, ha])
  refine (Typed.repath A _ _ (AllGe.sub hk fun c hc => List.mem_of_mem_take hc)).bind fun x hx =>
    (Typed.repath B _ _ (AllGe.sub hk fun c hc => List.mem_of_mem_drop hc)).bind fun y hy =>
      (Typed.repath C _ _ hv).bind fun w hw => Typed.pure fun a ha => ?_
  simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha | ha
  · exact hT _ (by simp [TabB.regs])
  · exact hx a ha
  · exact hy a ha
  · exact hw a ha

theorem Grows.nulsB (n : Nat) : Grows I (Plan.nulsB n) := by
  unfold Plan.nulsB
  exact (Grows.wordsB _ _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ =>
    Grows.gatherB _ _ _ _

theorem Typed.nulsB {m : Nat} (n : Nat) : Typed m (fun r => m ≤ r) (Plan.nulsB n) := by
  unfold Plan.nulsB
  exact Typed.wordsB.bind fun _ _ => (Typed.lit _).bind fun _ _ => (Typed.lit _).bind fun _ _ =>
    Typed.gatherB

/-- The left injection into a band sum writes one flagged null per source row. -/
theorem nodeSound_inl_band {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (Tm.inl (A := .one) (B := .atom t)) := by
  refine nodeSound_dom (w := "inl") (injB .one (.atom t) false) (fun x => inlBandTable hb x)
    (fun σ D => by rw [nodeB]) (fun _ _ _ h => inlBandTable_wf h)
    (fun _ _ _ _ _ h a b => inlBandTable_holds h a b) ?_ ?_ ?_
  · intro _ _ n X
    unfold injB
    simp only [hb, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
    exact (Grows.nulsB n).bind fun r => Grows.canonT ⟨n, X, [.atom "" t r]⟩
  · intro m n X
    unfold injB
    simp only [hb, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
    exact (Typed.nulsB n).bind fun r _ => (Typed.canonTAny ⟨n, X, [.atom "" t r]⟩).mono fun _ _ => trivial
  · intro _ _ n nv x cs rs U fg kk out hn hcs _ hx _ hU hfo hkk
    exact injB_inl_band_builds hb h63 hU hcs hn CanPre.total hfo hkk

/-- The right injection into a band sum reuses the source column, then canonicalizes the pairs. -/
theorem nodeSound_inr_band {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (Tm.inr (A := .one) (B := .atom t)) := by
  refine nodeSound_dom (w := "inr") (injB .one (.atom t) true) (fun x => Tab.inr x)
    (fun σ D => by rw [nodeB]) (fun x U wx h => Tab.inr_wf h wx)
    (fun ρ n x U wx h a b => Tab.inr_holds h wx a b) ?_ ?_ ?_
  · intro _ _ n X
    unfold injB
    simp only [hb, if_true]
    exact (Grows.repath (.atom t) "" X).bind fun _ => Grows.canonT _
  · intro m n X
    unfold injB
    simp only [hb, if_true]
    exact (Typed.repathAny (.atom t) "" X).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial
  · intro _ _ n nv x cs rs U fg kk out hn hcs _ hx _ hU hfo hkk
    exact injB_inr_band_builds hb h63 hU hcs hn hx (fun P _ => CanPre.total P) hfo hkk

/-- **The literal arm**: `litSide` of both sides, `canonT` of the columns `colsOf` selects; the table is `Tab.canon R`
    once `checkLiteral` reads each side back from the registers `litSide` emits and finds its cells owned. -/
theorem nodeSound_val {A B : Obj} (R : Tab A B) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (.val R) := by
  have hn : ∀ σ D, nodeB σ D (.val R) = (litSide R.key >>= fun k => litSide R.val >>= fun v =>
      lit (.size R.n) >>= fun n => colsOf A k >>= fun ck => colsOf B v >>= fun cv => canonT ⟨n, ck, cv⟩) :=
    fun σ D => by rw [nodeB]
  have hG : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] σ D, Grows I (nodeB σ D (.val R)) := fun σ D => by
    rw [hn]; exact (Grows.litSide _).bind fun _ => (Grows.litSide _).bind fun _ => (Grows.lit _).bind fun _ =>
      (Grows.colsOf _ _).bind fun _ => (Grows.colsOf _ _).bind fun _ => Grows.canonT _
  have hTy : ∀ σ m D, Typed m (fun _ => True) (nodeB σ D (.val R)) := fun σ m D => by
    rw [hn]; exact (Typed.litSide _).bind fun _ _ => (Typed.litSide _).bind fun _ _ =>
      ((Typed.lit _).mono fun _ _ => trivial).bind fun _ _ => (Typed.colsOf _ _).bind fun _ _ =>
      (Typed.colsOf _ _).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial
  refine ⟨fun _ _ σ _ => ⟨hG σ, hTy σ⟩,
    fun _ _ _ => checkLiteral R.key >>= fun _ => checkLiteral R.val >>= fun _ => R.canon, fun _ _ σ ω ρ θ R0 _ _ => ?_⟩
  intro K _ _ _ hK X hX
  obtain ⟨u1, h1, hX⟩ := except_bind_ok hX
  obtain ⟨u2, h2, hX⟩ := except_bind_ok hX
  obtain ⟨lk, wk⟩ := checkLiteral_ok h1
  obtain ⟨lv, wv⟩ := checkLiteral_ok h2
  have wR : R.WF := ⟨wk, wv⟩
  refine ⟨Tab.canon_wf hX wR, ?_, fun {D rs fg kk out} _ _ hfo hI hkk => ?_⟩
  · have h := GenK.val_sound (R, true) (fun _ => wR) K hK
    simp only [GenK.val, GenK.const, ↓reduceIte, hX] at h
    rw [Tm.den]; exact h
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.val R) >>= kk) rs out
  rw [tabB]
  refine funTab0C_builds hfo (fun _ => hG σ D) (hTy σ _ D) (fun kt ot hk => ?_) hkk
  rw [hn]
  simp only [bind_assoc]
  refine litSide_builds lk fun s1 R1 e1 c1 => litSide_builds lv fun s2 R2 e2 c2 => Builds.litExists ?_
  refine (c1.mono fun h => get_push (e2 h)).builds fun k R3 e3 hk3 rk => ?_
  refine (c2.mono fun h => e3 (get_push h)).builds fun v R4 e4 hv4 rv => ?_
  obtain ⟨z, hz, hzs⟩ := zMax_ok R.n
  refine canonT_builds (T := ⟨R2.size, k, v⟩) h63 hk3 hv4 ?_ hX hz
    (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) hfo
    fun fg2 W ys _ _ _ s1 s2 hW => ⟨fg2, hk fg2 W _ (fun h => get_app (e4 (e3 (get_push (e2 (e1 h))))))
      (ColsOf.shape A hk3 s1) (ColsOf.shape B hv4 s2) hW⟩
  have hn' : R4[R2.size]? = some (.size R.n) := e4 (e3 (by simp))
  simp only [TabB.regs, Cols.regs_append, List.mapM_cons, hn', List.mapM_append, mapM_extends e4 rk, rv]
  rfl

/-- **The universe arm**: `coreflB` of the columns `colsOf` selects from `litSide U`; the table is `Tab.idU U` once
    `checkLiteral` reads `U` back from the registers `litSide` emits and finds its cells owned. -/
theorem nodeSound_uni {A : Obj} {m : USize} (U : Vals A m) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.uni U) := by
  have hn : ∀ σ D, nodeB σ D (.uni U) = (lit (.size m) >>= fun n => litSide U >>= fun s =>
      colsOf A s >>= fun cs => coreflB n cs) := fun σ D => by rw [nodeB]
  have hG : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I] σ D, Grows I (nodeB σ D (.uni U)) := fun σ D => by
    rw [hn]; exact (Grows.lit _).bind fun _ => (Grows.litSide _).bind fun _ => (Grows.colsOf _ _).bind fun _ =>
      Grows.coreflB _ _
  have hTy : ∀ σ m D, Typed m (fun _ => True) (nodeB σ D (.uni U)) := fun σ m D => by
    rw [hn]; exact ((Typed.lit _).mono fun _ _ => trivial).bind fun _ _ => (Typed.litSide _).bind fun _ _ =>
      (Typed.colsOf _ _).bind fun _ _ => Typed.coreflBAny _ _
  refine ⟨fun _ _ σ _ => ⟨hG σ, hTy σ⟩, fun _ _ _ => checkLiteral U >>= fun _ => Tab.idU U, fun _ _ σ ω ρ θ R0 _ _ => ?_⟩
  intro K _ _ _ hK X hX
  obtain ⟨u, h1, hX⟩ := except_bind_ok hX
  obtain ⟨lu, wu⟩ := checkLiteral_ok h1
  refine ⟨Tab.idU_wf hX wu, ?_, fun {D rs fg kk out} _ _ hfo hI hkk => ?_⟩
  · have h := GenK.uni_sound (U, true) (fun _ => wu) K hK
    simp only [GenK.uni, GenK.const, ↓reduceIte, hX] at h
    rw [Tm.den]; exact h
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.uni U) >>= kk) rs out
  rw [tabB]
  refine funTab0C_builds hfo (fun _ => hG σ D) (hTy σ _ D) (fun kt ot hk => ?_) hkk
  rw [hn]
  simp only [bind_assoc]
  refine Builds.litExists (litSide_builds lu fun s R1 e1 c1 => c1.builds fun cs R2 e2 hc rc => ?_)
  obtain ⟨z, hz, hzs⟩ := zMax_ok m
  exact coreflB_dom_builds (R := ⟨m, U, U⟩) h63 hc rc (e2 (e1 (by simp))) hX hz
    (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) hfo
    fun fg2 W ys _ _ _ s1 s2 hW => ⟨fg2, hk fg2 W _ (fun h => get_app (e2 (e1 (get_push h))))
      (ColsOf.shape A hc s1) (ColsOf.shape A hc s2) hW⟩
private theorem Grows.zerosB (n : Nat) (A : Obj) : ∀ p, Grows I (Plan.zerosB n A p) := by
  match A with
  | .atom t =>
    intro p
    cases t <;> simp only [Plan.zerosB] <;>
      first | exact Grows.throw _ | exact (Grows.nulsB n).bind fun _ => Grows.pure _
  | .prod a b =>
    intro p
    exact (Grows.zerosB n a _).bind fun _ => (Grows.zerosB n b _).bind fun _ => Grows.pure _
  | .arr b | .set b =>
    intro p
    exact (Grows.lit _).bind fun z => (Grows.nulsB n).bind fun _ => (Grows.nulsB n).bind fun _ =>
      (Grows.noneB z b _).bind fun _ => Grows.pure _
  | .nonEmpty b =>
    intro p
    unfold Plan.zerosB
    split
    · exact Grows.throw _
    · exact (Grows.lit _).bind fun _ => (Grows.nulsB n).bind fun _ => (Grows.nulsB n).bind fun _ =>
        (Grows.defaultColsB b _ _).bind fun _ => Grows.pure _
  | .one => intro p; exact Grows.pure _
  | .fix _ => intro p; exact Grows.throw _
  | .sum a b =>
    intro p
    unfold Plan.zerosB
    split
    · exact (Grows.nulsB n).bind fun _ => Grows.pure _
    · exact (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.zerosB n a _).bind fun _ => (Grows.zerosB n b _).bind fun _ => Grows.pure _

private theorem Typed.zerosBAny {m : Nat} (n : Nat) (A : Obj) : ∀ p,
    Typed m (fun _ => True) (Plan.zerosB n A p) := by
  match A with
  | .atom t =>
    intro p
    cases t <;> simp only [Plan.zerosB] <;>
      first | exact Typed.throw _ | exact (Typed.nulsB n).bind fun _ _ => Typed.pure trivial
  | .prod a b =>
    intro p
    exact (Typed.zerosBAny n a _).bind fun _ _ => (Typed.zerosBAny n b _).bind fun _ _ => Typed.pure trivial
  | .arr b | .set b =>
    intro p
    exact (Typed.lit _).bind fun _ hz => (Typed.nulsB n).bind fun _ _ => (Typed.nulsB n).bind fun _ _ =>
      (Typed.noneB hz b _).bind fun _ _ => Typed.pure trivial
  | .nonEmpty b =>
    intro p
    unfold Plan.zerosB
    split
    · exact Typed.throw _
    · exact (Typed.lit _).bind fun _ _ => (Typed.nulsB n).bind fun _ _ => (Typed.nulsB n).bind fun _ _ =>
        (Typed.defaultColsB b _ _).bind fun _ _ => Typed.pure trivial
  | .one => intro p; exact Typed.pure trivial
  | .fix _ => intro p; exact Typed.throw _
  | .sum a b =>
    intro p
    unfold Plan.zerosB
    split
    · exact (Typed.nulsB n).bind fun _ _ => Typed.pure trivial
    · exact Typed.posB.bind fun _ ha => Typed.posB.bind fun _ hb => (Typed.mapBAny ha hb).bind fun _ _ =>
        (Typed.zerosBAny n a _).bind fun _ _ => (Typed.zerosBAny n b _).bind fun _ _ => Typed.pure trivial

/-- The dense left injection builds its tag and inactive right payload, then canonicalizes the pairs. -/
theorem nodeSound_inl_dense {A B : Obj} (hb : Obj.band A B = none)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (Tm.inl (A := A) (B := B)) := by
  refine nodeSound_dom (w := "inl") (injB A B false) (fun x => Tab.inl x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.inl_wf h wx) (fun ρ n x U wx h a b => Tab.inl_holds h wx a b) ?_ ?_ ?_
  · intro _ _ n X
    unfold injB
    simp only [hb, Bool.false_eq_true, if_false]
    exact (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.repath A ".l" X).bind fun _ => (Grows.zerosB n B ".r").bind fun _ => Grows.canonT _
  · intro m n X
    unfold injB
    simp only [hb, Bool.false_eq_true, if_false]
    exact Typed.posB.bind fun _ ha => Typed.posB.bind fun _ hb => (Typed.mapBAny ha hb).bind fun _ _ =>
      (Typed.repathAny A ".l" X).bind fun _ _ =>
      (Typed.zerosBAny n B ".r").bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial
  · intro _ _ n nv x cs rs U fg kk out hn hcs hB hx _ hU hfo hkk
    obtain ⟨_, hc⟩ := (ColsOf.sum_inv hb hB).2
    exact injB_inl_dense_builds hb h63 hU hcs hc hn hx CanPre.total hfo hkk

/-- The dense right injection builds its tag and inactive left payload, then canonicalizes the pairs. -/
theorem nodeSound_inr_dense {A B : Obj} (hb : Obj.band A B = none)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (Tm.inr (A := A) (B := B)) := by
  refine nodeSound_dom (w := "inr") (injB A B true) (fun x => Tab.inr x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.inr_wf h wx) (fun ρ n x U wx h a b => Tab.inr_holds h wx a b) ?_ ?_ ?_
  · intro _ _ n X
    unfold injB
    simp only [hb, if_true]
    exact (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.zerosB n A ".l").bind fun _ => (Grows.repath B ".r" X).bind fun _ => Grows.canonT _
  · intro m n X
    unfold injB
    simp only [hb, if_true]
    exact Typed.posB.bind fun _ ha => Typed.posB.bind fun _ hb => (Typed.mapBAny ha hb).bind fun _ _ =>
      (Typed.zerosBAny n A ".l").bind fun _ _ =>
      (Typed.repathAny B ".r" X).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial
  · intro _ _ n nv x cs rs U fg kk out hn hcs hB hx _ hU hfo hkk
    obtain ⟨_, hc⟩ := (ColsOf.sum_inv hb hB).1
    exact injB_inr_dense_builds hb h63 hU hcs hc hn hx CanPre.total hfo hkk

/-- **The `π₁` arm**: `canonT` of the known pairs beside their first components (`repath` of the first side's columns),
    `Tab.outl` (`canonT_builds`, nub kernel facts by `zMax_ok`). -/
theorem nodeSound_outl {A B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.outl : Tm (.prod A B) A) := by
  refine nodeSound_dom (w := "π₁") (fun n X => do canonT ⟨n, X, ← repath A "" (X.take (objWidth A))⟩)
    (fun x => Tab.outl x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.outl_wf h wx) (fun ρ n x U wx h a b => Tab.outl_holds h wx a b)
    (fun n X => (Grows.repath _ _ _).bind fun _ => Grows.canonT _)
    (fun m n X => (Typed.repathAny _ _ _).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial) ?_
  intro _ _ n nv x cs rs U fg kk out hn ⟨c1, c2, e, h1, h2⟩ _ hx _ hU hfo hkk
  subst e
  have ht : (c1 ++ c2).take (objWidth A) = c1 := by simp [← ColsOf.length_eq h1]
  obtain ⟨c1', e1, g1, r1⟩ := repath_eq A (pre := "") h1
  obtain ⟨hx1, hx2⟩ := mapM_split (ColsOf.regs_length h1 x.1)
    (show _ = some (x.1.regVals ++ x.2.regVals) by rw [← Cols.regs_append]; exact hx)
  obtain ⟨z, hz, hzs⟩ := zMax_ok nv
  dsimp only; rw [ht, e1, pure_bind]
  refine canonT_builds (R := ⟨nv, x, x.1⟩) (T := ⟨n, c1 ++ c2, c1'⟩) h63 ⟨c1, c2, rfl, h1, h2⟩ g1 ?_ hU hz
    (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) hfo
    fun fg2 W ys he hf ho s1 s2 hW => hkk fg2 W ys he hf ho (ColsOf.shape (.prod A B) ⟨c1, c2, rfl, h1, h2⟩ s1)
      (ColsOf.shape A g1 s2) hW
  simp only [TabB.regs, Cols.regs_append, r1, List.mapM_cons, hn, List.mapM_append, hx1, hx2]
  rfl

/-- **The `π₂` arm**: `nodeSound_outl` at the second side (`Tab.outr`). -/
theorem nodeSound_outr {A B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.outr : Tm (.prod A B) B) := by
  refine nodeSound_dom (w := "π₂") (fun n X => do canonT ⟨n, X, ← repath B "" (X.drop (objWidth A))⟩)
    (fun x => Tab.outr x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.outr_wf h wx) (fun ρ n x U wx h a b => Tab.outr_holds h wx a b)
    (fun n X => (Grows.repath _ _ _).bind fun _ => Grows.canonT _)
    (fun m n X => (Typed.repathAny _ _ _).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial) ?_
  intro _ _ n nv x cs rs U fg kk out hn ⟨c1, c2, e, h1, h2⟩ _ hx _ hU hfo hkk
  subst e
  have ht : (c1 ++ c2).drop (objWidth A) = c2 := by simp [← ColsOf.length_eq h1]
  obtain ⟨c2', e2, g2, r2⟩ := repath_eq B (pre := "") h2
  obtain ⟨hx1, hx2⟩ := mapM_split (ColsOf.regs_length h1 x.1)
    (show _ = some (x.1.regVals ++ x.2.regVals) by rw [← Cols.regs_append]; exact hx)
  obtain ⟨z, hz, hzs⟩ := zMax_ok nv
  dsimp only; rw [ht, e2, pure_bind]
  refine canonT_builds (R := ⟨nv, x, x.2⟩) (T := ⟨n, c1 ++ c2, c2'⟩) h63 ⟨c1, c2, rfl, h1, h2⟩ g2 ?_ hU hz
    (fun _ _ _ _ _ _ _ _ hks => hzs _ (kseen_g hks).1 (kseen_g hks).2) hfo
    fun fg2 W ys he hf ho s1 s2 hW => hkk fg2 W ys he hf ho (ColsOf.shape (.prod A B) ⟨c1, c2, rfl, h1, h2⟩ s1)
      (ColsOf.shape B g2 s2) hW
  simp only [TabB.regs, Cols.regs_append, r2, List.mapM_cons, hn, List.mapM_append, hx1, hx2]
  rfl

/-- `arrCol` answers an array column's parts: registers among the column's. -/
theorem Typed.arrCol {m : Nat} (w : String) (X : Cols) (hX : AllGe m (Cols.regs X)) :
    Typed m (fun r : Nat × Nat × Nat × Cols => m ≤ r.1 ∧ m ≤ r.2.1 ∧ m ≤ r.2.2.1 ∧ AllGe m (Cols.regs r.2.2.2))
      (Plan.arrCol w X) := by
  unfold Plan.arrCol; split
  · exact Typed.pure ⟨hX _ (by simp [Cols.regs, Col.regs]), hX _ (by simp [Cols.regs, Col.regs]),
      hX _ (by simp [Cols.regs, Col.regs]), fun a ha => hX a (by simp [Cols.regs, Col.regs, ha])⟩
  · exact Typed.throw _

/-- `memB`'s body after `cellsBoundB`: typed where its count and columns are. -/
theorem Typed.memTail {m : Nat} (B : Obj) {n mm lo hi : Nat} {f X : Cols} (hn : m ≤ n) (hmm : m ≤ mm)
    (hlo : m ≤ lo) (hhi : m ≤ hi) (hf : AllGe m (Cols.regs f)) (hX : AllGe m (Cols.regs X)) :
    Typed m (fun _ => True) (do
      let (T, G, u) ← Plan.expandB n (← Plan.mapB .sub n hi lo)
      Plan.canonT ⟨T, ← Plan.gatherCols T G n X,
        ← Plan.repath B "" (← Plan.gatherCols T (← Plan.mapB .add T (← Plan.gatherB T G n lo) u) mm f)⟩ : Bld TabB) :=
  (Typed.mapB hn hhi hlo).bind fun w hw => (Typed.expandB hn hw).bind fun r hr => by
    obtain ⟨T, G, u⟩ := r
    obtain ⟨hT, -, hu⟩ := hr
    exact (Typed.gatherCols hT n X hn hX).bind fun _ _ => Typed.gatherB.bind fun g hg =>
      (Typed.mapB hT hg hu).bind fun a _ => (Typed.gatherCols hT mm f hmm hf).bind fun _ _ =>
        (Typed.repathAny B _ _).bind fun _ _ => (Typed.canonTAny _).mono fun _ _ => trivial

/-- `memB`'s body pushes its `gatherB` and its `canonT`: never spliced. -/
theorem Pushes.memBody (B : Obj) (n : Nat) (X : Cols) : Pushes 2 (do
    let (mm, lo, hi, f) ← Plan.arrCol "∋" X
    Plan.cellsBoundB "mem" n mm
    let (T, G, u) ← Plan.expandB n (← Plan.mapB .sub n hi lo)
    Plan.canonT ⟨T, ← Plan.gatherCols T G n X,
      ← Plan.repath B "" (← Plan.gatherCols T (← Plan.mapB .add T (← Plan.gatherB T G n lo) u) mm f)⟩ : Bld TabB) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol (m := 0) "∋" X fun a _ => z a)) fun r => ?_
  obtain ⟨mm, lo, hi, f⟩ := r
  dsimp only
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.cellsBoundB (lv := 0) (z _) (z _))) fun _ => ?_
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.mapB (m := 0) (z _) (z _) (z _))) fun w => ?_
  refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.expandB (m := 0) (z _) (z _))) fun r => ?_
  obtain ⟨T, G, u⟩ := r
  dsimp only
  refine Pushes.bind (k := 0) (l := 2)
    (Pushes.typed (Typed.gatherCols (m := 0) (ix := G) (z _) n X (z _) fun a _ => z a)) fun _ => ?_
  refine Pushes.bind (k := 1) (l := 1) (Pushes.call1 _ _) fun g => ?_
  refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.mapB (m := 0) (z _) (z _) (z _))) fun a => ?_
  refine Pushes.bind (k := 0) (l := 1)
    (Pushes.typed (Typed.gatherCols (m := 0) (ix := a) (z _) mm f (z _) fun a _ => z a)) fun _ => ?_
  exact Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.repathAny (m := 0) B _ _)) fun _ => Pushes.canonT _

/-- `memB` on cells anywhere: a plan function never spliced (`Pushes.memBody`), its body typed on its parameters. -/
theorem Typed.memBAny {m : Nat} (B : Obj) (n : Nat) (X : Cols) : Typed m (fun _ => True) (Plan.memB B n X) := by
  unfold Plan.memB Plan.funV
  refine (Typed.funTNS (fun Us hU => ?_) fun Us n' fg U s' h => ?_).mono fun _ _ => trivial
  · rcases Us with _ | ⟨T, Us⟩
    · exact Typed.throw _
    · have hX : AllGe m (Cols.regs T.key) := fun a ha => hU a (by simp [TabB.regs, Cols.regs_append, ha])
      refine (Typed.arrCol _ T.key hX).bind fun r hr => ?_
      obtain ⟨mm, lo, hi, f⟩ := r
      obtain ⟨h1, h2, h3, h4⟩ := hr
      exact (Typed.cellsBoundB (hU _ (by simp [TabB.regs])) h1).bind fun _ _ =>
        Typed.memTail B (hU _ (by simp [TabB.regs])) h1 h2 h3 h4 hX
  · rcases Us with _ | ⟨T, Us⟩ <;> dsimp only at h
    · exact Pushes.ns (Pushes.throw _) h
    · exact Pushes.ns (Pushes.memBody B T.n T.key) h

theorem Grows.memB (B : Obj) (n : Nat) (X : Cols) : Grows I (Plan.memB B n X) := by
  unfold Plan.memB
  refine Grows.funV fun n X _ => ?_
  refine Grows.bind ?_ fun r => ?_
  · unfold Plan.arrCol; split
    · exact Grows.pure _
    · exact Grows.throw _
  obtain ⟨mm, lo, hi, f⟩ := r
  dsimp only
  refine (Grows.cellsBoundB _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.expandB _ _).bind fun r => ?_
  obtain ⟨T, G, u⟩ := r
  exact (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
      (Grows.repath _ _ _).bind fun _ => Grows.canonT _

/-- **The `∋` arm**: `memB` on the known cells, `Tab.mem` (`memB_builds`, with `CanPre.total` for `canon`). -/
theorem nodeSound_mem {B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.mem : Tm (.arr B) B) :=
  nodeSound_dom (w := "∋") (memB B) (fun x => Tab.mem x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.mem_wf h wx)
    (fun ρ n x U wx h a b => Tab.mem_holds h wx a b) (Grows.memB B) (fun m => Typed.memBAny B)
    fun hn hcs _ hx wx hU hfo hkk => memB_builds h63 hU hcs hn hx wx (fun P _ => CanPre.total P) hfo hkk

/-- `whereB` opens with a `lit`; the rest is typed at `0`. -/
theorem Pushes.whereB (n keep : Nat) : Pushes 1 (Plan.whereB n keep) := by
  unfold Plan.whereB
  refine Pushes.bind (k := 1) (l := 0) (Pushes.lit _) fun u => Pushes.typed (Q := fun _ : Nat × Nat => True) ?_
  have hu : 0 ≤ u := Nat.zero_le _
  have hn : 0 ≤ n := Nat.zero_le _
  have hk : 0 ≤ keep := Nat.zero_le _
  refine (Typed.constB.bind fun z hz =>
    (Typed.scanB hn (fun s hs => by cases hs; exact hz) (by intro a ha; simp at ha <;> omega)).bind fun ps hps =>
    (Typed.nth hps 0 "kscan").bind fun p hp => (Typed.nth hps 1 "kscan").bind fun fo hfo =>
    (Typed.lit _).bind fun s0 hs0 => (Typed.call1 (by simp <;> omega)).bind fun em hem =>
    (Typed.ite hem ((Typed.lit _).bind fun x hx => Typed.pure (by simp <;> omega))
      ((Typed.projB hfo 1 0 .u64).bind fun x hx => Typed.pure (by simp <;> omega))).bind fun ib hib =>
    (Typed.nth hib 0 "if").bind fun ib0 hib0 => (Typed.call1 (by simp <;> omega)).bind fun r hr =>
    (Typed.scanB hn (fun s hs => by cases hs) (by intro a ha; simp at ha <;> omega)).bind fun is hi =>
    (Typed.nth hi 0 "kscan").bind fun ix hix => (Typed.lit _).bind fun s1 hs1 =>
    (Typed.call1 (by simp <;> omega)).bind fun r1 hr1 => (Typed.lit _).bind fun l0 hl0 =>
    (Typed.lit _).bind fun l1 hl1 => (Typed.lit _).bind fun l2 hl2 =>
    (Typed.call1 (by simp <;> omega)).bind fun ix1 hix1 => (Typed.lit _).bind fun u2 hu2 =>
    Typed.constB.bind fun zr hzr => (Typed.lit _).bind fun u3 hu3 => Typed.constB.bind fun on hon =>
    (Typed.scanB hr (fun s hs => by cases hs; exact hzr) (by intro a ha; simp at ha <;> omega)).bind fun cs hcs =>
    (Typed.nth hcs 0 "kscan").bind fun cut hcut => (Typed.call1 (by simp <;> omega)).bind fun w hw =>
    Typed.pure (Q := fun _ : Nat × Nat => True) trivial)

/-- `injConvBody` pushes at least two instructions (band: two `lit`s first; else `whereB`'s `lit` and `canonT`): never
    spliced. -/
theorem Pushes.injConvBody (A B : Obj) (s : Bool) (n : Nat) (X : Cols) : Pushes 2 (Plan.injConvBody A B s n X) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  unfold Plan.injConvBody
  split
  · refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.lit (m := 0) _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.lit (m := 0) _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.lit (m := 0) _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1)
      (Pushes.typed (Typed.ctorB (m := 0) (fun _ _ => z _) (fun _ _ => z _) 0)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.srcB (m := 0) (z _) (z _))) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.listB (m := 0) fun _ _ => z _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.lit (m := 0) _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.lit (m := 0) _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.callK (m := 0) fun _ _ => z _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.nth (m := 0) (fun _ _ => z _) 0 _)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.whereB (m := 0) (z _) (z _))) fun r => ?_
    obtain ⟨M, sel⟩ := r
    refine Pushes.bind (k := 0) (l := 1)
      (Pushes.typed (Typed.gatherCols (m := 0) (ix := sel) (z _) n _ (z _) fun a _ => z a)) fun K => ?_
    refine Pushes.bind (k := 0) (l := 1) (Pushes.typed (Q := fun _ : Cols => True) ?_) fun _ => Pushes.canonT _
    split
    · exact Typed.repathAny (m := 0) _ _ _
    · exact Typed.pure trivial
  · exact Pushes.throw _
  · refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Q := fun _ : Nat => True) ?_) fun _ => ?_
    · split
      · exact Typed.pure trivial
      · exact (Typed.mapB (m := 0) (z _) (z _) (z _)).mono fun _ _ => trivial
    refine Pushes.bind (k := 1) (l := 1) (Pushes.whereB _ _) fun r => ?_
    obtain ⟨M, sel⟩ := r
    refine Pushes.bind (k := 0) (l := 1)
      (Pushes.typed (Typed.gatherCols (m := 0) (ix := sel) (z _) n _ (z _) fun a _ => z a)) fun _ => ?_
    refine Pushes.bind (k := 0) (l := 1)
      (Pushes.typed (Typed.gatherCols (m := 0) (ix := sel) (z _) n _ (z _) fun a _ => z a)) fun _ => ?_
    exact Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.repathAny (m := 0) _ _ _)) fun _ => Pushes.canonT _
  · exact Pushes.throw _

/-- `injConvB` on values anywhere: a plan function never spliced (`Pushes.injConvBody`), its body typed on its
    parameters (`Typed.injConvBody`). -/
theorem Typed.injConvBAny {m : Nat} (A B : Obj) (s : Bool) (n : Nat) (X : Cols) :
    Typed m (fun _ => True) (Plan.injConvB A B s n X) := by
  unfold Plan.injConvB Plan.funV
  refine (Typed.funTNS (fun Us hU => ?_) fun Us n' fg U s' h => ?_).mono fun _ _ => trivial
  · rcases Us with _ | ⟨T, Us⟩
    · exact Typed.throw _
    · exact (Typed.injConvBody A B s (hU _ (by simp [TabB.regs]))
        fun a ha => hU a (by simp [TabB.regs, Cols.regs_append, ha])).mono fun _ _ => trivial
  · rcases Us with _ | ⟨T, Us⟩ <;> dsimp only at h
    · exact Pushes.ns (Pushes.throw _) h
    · exact Pushes.ns (Pushes.injConvBody A B s T.n T.key) h

/-- **`inl`**: a band sum is `1 + t` (`Obj.band_some`), the rest dense. -/
theorem nodeSound_inl {A B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.inl : Tm A (.sum A B)) := by
  cases hb : Obj.band A B with
  | none => exact nodeSound_inl_dense hb h63
  | some t =>
    obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    exact nodeSound_inl_band hb h63

/-- **`inr`**: as `nodeSound_inl`. -/
theorem nodeSound_inr {A B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.inr : Tm B (.sum A B)) := by
  cases hb : Obj.band A B with
  | none => exact nodeSound_inr_dense hb h63
  | some t =>
    obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    exact nodeSound_inr_band hb h63

/-- A `u1` column's words read at `i64` are `n` words, each `0` or `1`. -/
theorem u1_raw {nv : USize} (tag : Arr .u1 nv) : (Enc.raw .i64 nv tag.enc).size = nv.toNat ∧
    ∀ i < nv.toNat, (Enc.raw .i64 nv tag.enc)[i]?.getD 0 = 0 ∨ (Enc.raw .i64 nv tag.enc)[i]?.getD 0 = 1 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rcases Rel.raw_size_or (n := nv) tag.enc with h | h
    · exact h
    · by_cases h0 : nv.toNat = 0
      · omega
      · obtain ⟨a, ha, -⟩ := Arr.get_u1 tag ⟨0, by omega⟩
        have := (Array.getElem?_eq_some_iff.1 ha).1
        omega
  · obtain ⟨a, ha, hab⟩ := Arr.get_u1 tag ⟨i, hi⟩
    rw [ha, Option.getD_some]
    split at hab <;> simp [hab]

/-- **The dense `inl°` arm**: `injConvB … false` (`injConvB_inl_builds`); the mask `colMap .not` of the tag holds `0`/`1`
    words (`notKeep_total`). -/
theorem nodeSound_inl_conv_dense {A B : Obj} (hb : Obj.band A B = none) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (Tm.inl (A := A) (B := B)).conv :=
  nodeSound_dom (w := "inl°") (injConvB A B false) (fun x => Tab.inlConv x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.inlConv_wf h wx) (fun ρ n x U wx h a b => Tab.inlConv_holds h wx a b)
    (Grows.injConvB A B false) (fun m => Typed.injConvBAny A B false)
    fun hn hcs _ hx _ hU hfo hkk => injConvB_inl_builds hb h63 hU hcs hn hx
      (fun tag _ _ bits K sel _ hbits hw => notKeep_total _ tag.enc tag.enc bits K sel hbits
        (fun G hG => ⟨(u1_raw tag).2 G hG, (u1_raw tag).2 G hG⟩) hw)
      (fun P _ => CanPre.total P) hfo hkk

/-- **The dense `inr°` arm**: `injConvB … true` (`injConvB_inr_builds`); the mask is the tag, `0`/`1` words. -/
theorem nodeSound_inr_conv_dense {A B : Obj} (hb : Obj.band A B = none) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (Tm.inr (A := A) (B := B)).conv :=
  nodeSound_dom (w := "inr°") (injConvB A B true) (fun x => Tab.inrConv x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.inrConv_wf h wx) (fun ρ n x U wx h a b => Tab.inrConv_holds h wx a b)
    (Grows.injConvB A B true) (fun m => Typed.injConvBAny A B true)
    fun hn hcs _ hx _ hU hfo hkk => injConvB_inr_builds hb h63 hU hcs hn hx
      (fun tag _ _ K sel _ hw => whereCol_agree (u1_raw tag).1 tag.plain
        (fun i hi => by rcases (u1_raw tag).2 i hi with h | h <;> simp [h]) hw)
      (fun P _ => CanPre.total P) hfo hkk

/-- **The band `inl°` arm**: `injConvB … false` builds the plan's own chain (`inlConvBandTable`,
    `injConvBody_inlBand_builds`), whose rows are `inl°`'s (`inlConvBandTable_holds`). -/
theorem nodeSound_inl_conv_band {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (Tm.inl (A := .one) (B := .atom t)).conv :=
  nodeSound_dom (w := "inl°") (injConvB .one (.atom t) false) (fun x => inlConvBandTable x) (fun σ D => by rw [nodeB])
    (fun x U wx h => (inlConvBandTable_holds h wx).1) (fun ρ n x U wx h a b => (inlConvBandTable_holds h wx).2 a b)
    (Grows.injConvB .one (.atom t) false) (fun m => Typed.injConvBAny .one (.atom t) false)
    fun hn hcs _ hx _ hU hfo hkk => injConvB_builds_of hcs hn hx hfo (fun _ _ _ _ _ hX' hn' hx' hkk' =>
      injConvBody_inlBand_builds hb h63 hU hX' hn' hx' (fun P => CanPre.total P) hfo hkk') hkk

/-- **The band `inr°` arm**: `injConvB … true` builds `Tab.inrConv` itself (`injConvBody_inrBand_builds`). -/
theorem nodeSound_inr_conv_band {t : QAtomicType} (hb : Obj.band .one (.atom t) = some t)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (Tm.inr (A := .one) (B := .atom t)).conv :=
  nodeSound_dom (w := "inr°") (injConvB .one (.atom t) true) (fun x => Tab.inrConv x) (fun σ D => by rw [nodeB])
    (fun x U wx h => Tab.inrConv_wf h wx) (fun ρ n x U wx h a b => Tab.inrConv_holds h wx a b)
    (Grows.injConvB .one (.atom t) true) (fun m => Typed.injConvBAny .one (.atom t) true)
    fun hn hcs _ hx _ hU hfo hkk => injConvB_builds_of hcs hn hx hfo (fun _ _ _ _ _ hX' hn' hx' hkk' =>
      injConvBody_inrBand_builds hb h63 hU hX' hn' hx' (fun P => CanPre.total P) hfo hkk') hkk

/-- **`inl°`**: dense by `nodeSound_inl_conv_dense`; a band sum is `1 + t` (`Obj.band_some`), `nodeSound_inl_conv_band`. -/
theorem nodeSound_inl_conv {A B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (Tm.inl (A := A) (B := B)).conv := by
  cases hb : Obj.band A B with
  | none => exact nodeSound_inl_conv_dense hb h63
  | some t =>
    obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    exact nodeSound_inl_conv_band hb h63

/-- **`inr°`**: as `nodeSound_inl_conv`. -/
theorem nodeSound_inr_conv {A B : Obj} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (Tm.inr (A := A) (B := B)).conv := by
  cases hb : Obj.band A B with
  | none => exact nodeSound_inr_conv_dense hb h63
  | some t =>
    obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    exact nodeSound_inr_conv_band hb h63

/-- **`crossB`'s three kernel calls answer where `Vals.cross` did**: its `T = n · m` rows (`crossIx_ok`) make `m ≠ 0`
    wherever a row exists, so `div` and `mod` by the constant `m` never divide by `0`. -/
theorem cross_kscan_ok {A B : Obj} {n m Tv : USize} {x : Vals A n} {y : Vals B m} {x' : Vals A Tv} {y' : Vals B Tv}
    (h : Vals.cross x y = .ok ⟨Tv, x', y'⟩) : ∃ k d r f1 f2, colConst Tv m.toUInt64 = .ok k ∧
      kscan .div false .i64 .i64 Tv none [(Tv, .pos), (Tv, k)] [] [] = .ok (d, f1) ∧
      kscan .mod false .i64 .i64 Tv none [(Tv, .pos), (Tv, k)] [] [] = .ok (r, f2) := by
  have hT : Tv.toNat = n.toNat * m.toNat := by
    unfold Vals.cross at h
    simp only [expandNote] at h
    split at h
    · nomatch h
    cases hc : crossIx n m with
    | error e => rw [hc] at h; nomatch h
    | ok c =>
      obtain ⟨T, iR, iS⟩ := c
      rw [hc] at h
      replace h : (ValsB.gather T iR x >>= fun a => ValsB.gather T iS y >>= fun b =>
        pure (f := Except String) (Sigma.mk (β := fun T => Vals A T × Vals B T) T (a, b))) = .ok ⟨Tv, x', y'⟩ := h
      cases hx : ValsB.gather T iR x with
      | error e => rw [hx] at h; nomatch h
      | ok gx =>
        cases hy : ValsB.gather T iS y with
        | error e => rw [hx, hy] at h; nomatch h
        | ok gy => rw [hx, hy] at h; cases h; exact (crossIx_ok hc).1
  obtain ⟨md, pk, hk⟩ := colConst_ok Tv m.toUInt64
  have hkr := colConst_raw hk
  have hkN := (colConst_plain hk).2
  have hop : ∀ op : Rel.Kernel.Op, (op = .div ∨ op = .mod) → ∀ i < Tv.toNat, ∀ a,
      ∃ v, op.eval a (((Enc.foR md pk).raw .i64 Tv)[i]?.getD 0) = .ok v := by
    intro op hop i hi a
    have hm : m.toUInt64 ≠ 0 := fun e => by
      have : m.toNat = 0 := by simpa using congrArg UInt64.toNat e
      rw [this, Nat.mul_zero] at hT; omega
    rw [hkr, Array.getElem?_replicate, if_pos hi, Option.getD_some]
    rcases hop with rfl | rfl <;> simp [Op.eval, hm]
  have hs : ∀ e ∈ [(.pos : Enc), .foR md pk], (e.raw .i64 Tv).size = Tv.toNat := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl)
    · simp [Enc.raw]
    · rw [hkr]; simp
  have hp : ∀ e ∈ [(.pos : Enc), .foR md pk], hasNul e = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl)
    · rfl
    · exact hkN
  obtain ⟨⟨d, f1⟩, hd⟩ := kscan_ok (op := .div) (rev := false) (s := .i64) (t := .i64) (n := Tv) (seg := none)
    (c := .pos) (cs := [.foR md pk]) (fun _ h => by cases h) hs hp (Rel.Verify.kscanStream_ne (by decide) _ _ _) rfl
    (fun e he => by simp at he; subst he; exact hop .div (.inl rfl))
  obtain ⟨⟨r, f2⟩, hr⟩ := kscan_ok (op := .mod) (rev := false) (s := .i64) (t := .i64) (n := Tv) (seg := none)
    (c := .pos) (cs := [.foR md pk]) (fun _ h => by cases h) hs hp (Rel.Verify.kscanStream_ne (by decide) _ _ _) rfl
    (fun e he => by simp at he; subst he; exact hop .mod (.inr rfl))
  exact ⟨_, d, r, f1, f2, hk, hd, hr⟩

/-- `topBody` pushes `crossB`'s first `lit` and `canonT`'s: never spliced. -/
theorem Pushes.topBody (n : Nat) (X : Cols) (v : TabB) : Pushes 2 (Plan.topBody n X v) := by
  unfold Plan.topBody
  exact Pushes.bind (k := 1) (l := 1) (Pushes.crossB _ _ _ _) fun ⟨_, _, _⟩ => Pushes.canonT _

theorem Typed.topBody {m n : Nat} {X : Cols} {v : TabB} (hn : m ≤ n) (hX : AllGe m (Cols.regs X))
    (hv : AllGe m v.regs) : Typed m (fun U => AllGe m U.regs) (Plan.topBody n X v) := by
  unfold Plan.topBody
  exact (Typed.crossB hn (hv _ (by simp [TabB.regs])) hX
    fun a ha => hv a (by simp [TabB.regs, Cols.regs_append, ha])).bind fun ⟨_, _, _⟩ _ => Typed.canonTAny _

theorem Grows.topBody (n : Nat) (X : Cols) (v : TabB) : Grows I (Plan.topBody n X v) := by
  unfold Plan.topBody
  exact (Grows.crossB _ _ _ _).bind fun ⟨_, _, _⟩ => Grows.canonT _

theorem Grows.topB (n : Nat) (X : Cols) (v : TabB) : Grows I (Plan.topB n X v) := by
  unfold Plan.topB
  refine Grows.funV fun n X Ts => ?_
  rcases Ts with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> first | exact Grows.throw _ | exact Grows.topBody n X v

/-- `topB` on values and a table anywhere: a plan function never spliced (`Pushes.topBody`), its body typed on its
    parameters (`Typed.topBody`). -/
theorem Typed.topBAny {m : Nat} (n : Nat) (X : Cols) (v : TabB) : Typed m (fun _ => True) (Plan.topB n X v) := by
  unfold Plan.topB Plan.funV
  refine (Typed.funTNS (fun Us hU => ?_) fun Us n' fg U s' h => ?_).mono fun _ _ => trivial
  · rcases Us with _ | ⟨T, _ | ⟨W, _ | ⟨_, _⟩⟩⟩ <;> try exact Typed.throw _
    exact (Typed.topBody (hU _ (by simp [TabB.regs])) (fun a ha => hU a (by simp [TabB.regs, Cols.regs_append, ha]))
      fun a ha => hU a (by simp [ha])).mono fun _ _ => trivial
  · rcases Us with _ | ⟨T, _ | ⟨W, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at h <;> try exact Pushes.ns (Pushes.throw _) h
    exact Pushes.ns (Pushes.topBody _ _ _) h

/-- **`⊤`'s node is typed where `V`'s is**: `tabB` of `V` (`Typed.tabB`), then `topB` (`Typed.topBAny`), whose plan
    function reads the domain's registers and `V`'s only as parameters. -/
theorem Typed.topAny {A B : Obj} {V : Tm B B} {σ : Vars} (hV : ∀ m D, Typed m (fun _ => True) (nodeB σ D V))
    (m : Nat) (D : Dom) : Typed m (fun _ => True) (nodeB σ D (.top V : Tm A B)) := by
  rw [nodeB]
  refine Typed.bind (Q := fun _ => True) ?_ fun ⟨n, X⟩ _ => (Typed.tabB (hV m {})).bind fun v _ => Typed.topBAny n X v
  cases D.dom <;> first | exact Typed.throw _ | exact Typed.pure trivial

/-- **The `⊤` arm**: `V` built closed (`bldSound_top`), then `topB`'s plan function (`funVR_builds`) on the known
    domain and `V`'s table: `crossB` (`crossB_cross_builds`), `canonT` (`canonT_builds`): `Tab.top` of the domain and
    `V`'s values, `⊤ ≫ V` there (`Tab.top_val_holds`). The successful run yields the cross and canon results, and
    `cross_kscan_ok` supplies the three kernel answers. -/
theorem nodeSound_top {A B : Obj} (V : Tm B B) (ih : NodeSound V) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    NodeSound (.top V : Tm A B) := by
  obtain ⟨gtV, TV, bV⟩ := ih
  have hn : ∀ σ D, nodeB σ D (.top V : Tm A B) = (do
      let (n, X) ← known "⊤" D.dom
      topB n X (← tabB σ {} V)) := fun σ D => by rw [nodeB]
  have hG : ∀ Γ, Tm.SlotsOk Γ (.top V : Tm A B) → ∀ σ, VarsGrow Γ σ → ∀ D, Grows (Slots.Ok Γ) (nodeB σ D (.top V : Tm A B)) :=
    fun Γ hs σ hg D => by
    rw [hn]
    refine Grows.bind ?_ fun p => Grows.bind (by rw [tabB]; exact Grows.funT fun _ => (gtV Γ hs σ hg).1 {}) fun v =>
      Grows.topB _ _ _
    cases D.dom <;> first | exact Grows.throw _ | exact Grows.pure _
  have hTy : ∀ Γ, Tm.SlotsOk Γ (.top V : Tm A B) → ∀ σ, VarsGrow Γ σ → ∀ m D,
      Typed m (fun _ => True) (nodeB σ D (.top V : Tm A B)) := fun Γ hs σ hg => Typed.topAny (gtV Γ hs σ hg).2
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩,
    fun δ θ K => K.dom.elim (.error "⊤") fun c => TV δ θ {} >>= fun XV => Tab.top c.2 XV.val,
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  replace hTy := hTy Γ hs σ hg
  replace hG := hG Γ hs σ hg
  intro K hok hA hB hK U hU'
  rw [PlanOk] at hok
  obtain ⟨_, okV⟩ := hok
  dsimp only at hU'
  rcases ex : K.dom with _ | ⟨nv, xK⟩
  · rw [ex] at hU'
    cases hU'
  rw [ex] at hU'
  obtain ⟨XV, eV, hU'⟩ := GenK.bind_ok hU'
  obtain ⟨wV, rV, bXV⟩ := bldSound_top (bV Γ hs σ ω ρ θ R0 hg hσ) okV hB hB eV
  have wx : Vals.WF xK := by have := hK.1; rw [ex] at this; exact this
  obtain ⟨⟨Tv, x', y'⟩, hc, hU⟩ := GenK.bind_ok (show Tab.top xK XV.val = .ok U from hU')
  obtain ⟨k, d, r, f1, f2, hk, hd, hr⟩ := cross_kscan_ok hc
  refine ⟨Tab.cross_wf hU' wx wV.2, fun a b ha _ _ => ?_,
    fun {D rs fg kk out} hR0 hDK hfo hI hkk => ?_⟩
  · refine (Tab.top_val_holds hU' wx wV a b).trans ((and_iff_right ((GenK.side_some ex a).1 ha)).trans ?_)
    show _ ↔ (Core.Rel.top ≫ V.den ρ) a b
    rw [← rV]; rfl
  have hsd := hDK.1
  rw [ex] at hsd
  revert hsd
  rcases e : D.dom with _ | ⟨i, cs⟩
  · exact False.elim
  intro ⟨h1, h2, h3⟩
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.top V) >>= kk) rs out
  rw [tabB]
  refine funTab0C_builds hfo (fun _ => hG D) (hTy _ D) (fun kt ot hk' => ?_) hkk
  rw [hn, e]
  simp only [known, pure_bind, bind_assoc]
  refine bXV hR0 hfo hI fun fg2 W ys he hf ho c1 c2 hW => ?_
  obtain ⟨z, hz, hsc⟩ := CanPre.total (⟨Tv, x', y'⟩ : Tab A B)
  have hlx : (Cols.regs cs).length = xK.regVals.length := ColsOf.regs_length h2 xK
  have hlW := omapM_length hW
  unfold topB
  refine funVR_builds (P := fun U => ColsOf A U.key ∧ ColsOf B U.val)
    (o := (Val.size U.n :: (U.key.regVals ++ U.val.regVals)).toArray) (mapM_get_app h3) (get_app h1) hW ho
    (fun n X Ts => by rcases Ts with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> first | exact Grows.throw _ | exact Grows.topBody n X v)
    ?_ ?_ ?_ ?_ ?_
  · rintro U5 ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk U.key
    have h2 := ColsOf.regs_length hv U.val
    simp [TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' R' hsX hsK hsV hrX hrR
    exact (Typed.topBody (Nat.le_refl _) (fun a h => by rw [hrX, List.mem_range'_1] at h; omega)
      fun a h => by rw [hrR, List.mem_range'_1] at h; omega).mono fun _ _ => trivial
  · intro cs' R' hsX hsK hsV hrX hrR
    have hX' : ColsOf A cs' := ColsOf.shape _ h2 hsX
    have hRk' : ColsOf B R'.key := ColsOf.shape _ c1 hsK
    have hRv' : ColsOf B R'.val := ColsOf.shape _ c2 hsV
    obtain ⟨hnr, hxr, hRr⟩ := lamV_reads (rs ++ ys) (.size nv) xK.regVals (tabVals XV)
    rw [hlx] at hrX
    rw [hlx, hlW] at hrR
    rw [← hrX] at hxr
    rw [← hrR] at hRr
    obtain ⟨hn2, -, hy2⟩ := TabB.regs_read hRk' hRr
    show ∃ fg1, Builds abiOf _ fg2 fg1 (topBody (rs ++ ys).size cs' R' >>= answerRegs _) _ _
    unfold topBody
    simp only [bind_assoc]
    refine crossB_cross_builds hc h63 hnr hn2 hk hd hr hX' hRv' hxr hy2 ho
      fun fg3 T xs' ys' R he3 hf3 ho3 s1 s2 hR hreg => ?_
    refine canonT_builds (R := ⟨Tv, x', y'⟩) (T := ⟨T, xs', ys'⟩) h63 (ColsOf.shape A hX' s1) (ColsOf.shape B hRv' s2)
      (by simpa only [TabB.regs, Cols.regs_append] using hreg) hU hz hsc ho3
      fun fg4 U' ys4 he4 hf4 ho4 t1 t2 hU4 => ?_
    exact ⟨fg4, Builds.answerRegs ⟨ColsOf.shape A hX' (t1.trans s1), ColsOf.shape B hRv' (t2.trans s2)⟩
      (by rw [tabsRegs_eq]) (fun who => by simpa using reads_of (who := who) hU4)⟩
  · intro fg5 V ys5 he5 hf5 ho5 ⟨hk5, hv5⟩ hr5
    exact ⟨fg5, hk' fg5 V _ (fun h => get_app (get_app h)) hk5 hv5 (by simpa using hr5)⟩

theorem Typed.lamBAny {m : Nat} (B : Obj) (n : Nat) (cs : Cols) (R : TabB) :
    Typed m (fun _ => True) (lamB B n cs R) := by
  unfold lamB Plan.funV
  refine (Typed.funTNS (fun Ts h => ?_) (fun Ts n fg U s' h => ?_)).mono fun _ _ => trivial
  · cases Ts with
    | nil => exact Typed.throw _
    | cons T Ts =>
      refine ((lamB_body (I := fun _ => True) B).2 m T.n T.key Ts ?_ ?_ ?_).mono fun _ _ => trivial
      · exact h T.n (by simp [TabB.regs])
      · exact fun a ha => h a (by simp [TabB.regs, Cols.regs_append, ha])
      · exact fun a ha => h a (List.mem_append_right _ ha)
  · cases Ts with
    | nil => exact Pushes.ns (Pushes.throw _) h
    | cons T Ts => exact Pushes.ns (Pushes.lamBody B T.n T.key Ts) h

/-- The lambda arm builds the operand on the known domain and collects each key's values in canonical order. -/
theorem nodeSound_lam {A B : Obj} (R : Tm A B) (ih : NodeSound R) (hc : CatOff)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound (.lam R) := by
  obtain ⟨gtR, TR, bR⟩ := ih
  have hG (Γ) (hs : Tm.SlotsOk Γ (.lam R)) (σ) (hg : VarsGrow Γ σ) (D : Dom) :
      Grows (Slots.Ok Γ) (nodeB σ D (.lam R)) := by
    rw [nodeB]
    refine Grows.bind ?_ fun ⟨n, X⟩ => Grows.bind ?_ fun W => Grows.funV (lamB_body B).1
    · cases D.dom <;> first | exact Grows.throw _ | exact Grows.pure _
    · rw [tabB]
      exact Grows.funT fun _ => (gtR Γ hs σ hg).1 _
  have hTy (Γ) (hs : Tm.SlotsOk Γ (.lam R)) (σ) (hg : VarsGrow Γ σ) (m : Nat) (D : Dom) : Typed m (fun _ => True) (nodeB σ D (.lam R)) := by
    rw [nodeB]
    refine Typed.bind (Q := fun _ => True) ?_ fun ⟨n, X⟩ _ =>
      (Typed.tabB ((gtR Γ hs σ hg).2 m _)).bind fun W _ => Typed.lamBAny B n X W
    cases D.dom <;> first | exact Typed.throw _ | exact Typed.pure trivial
  refine ⟨fun Γ hs σ hg => ⟨hG Γ hs σ hg, hTy Γ hs σ hg⟩,
    fun δ θ K => K.dom.elim (.error "Λ") fun c => TR δ θ ⟨some c, none, none⟩ >>= Tab.lam c.2,
    fun Γ hs σ ω ρ θ R0 hg hσ => ?_⟩
  intro K hok hA ⟨cols, hcB⟩ hK U hU
  rw [PlanOk] at hok
  obtain ⟨_, hok⟩ := hok
  dsimp only at hU
  rcases eD : K.dom with _ | ⟨nv, x⟩
  · rw [eD] at hU
    cases hU
  rw [eD] at hU
  obtain ⟨X, eX, hU⟩ := GenK.bind_ok hU
  have wx : Vals.WF x := by have h := hK.1; rw [eD] at h; exact h
  obtain ⟨_, _, _, _, f, _, hf⟩ := hcB
  obtain ⟨wX, rX, bX⟩ := bR Γ hs σ ω ρ θ R0 hg hσ (K := ⟨some ⟨nv, x⟩, none, none⟩)
    hok hA ⟨f, hf⟩ ⟨wx, trivial, trivial⟩ X eX
  refine ⟨Tab.lam_wf hU wx wX, fun a ys ha _ _ => ?_, fun {D rs fg kk out} hR0 hDK hfo hI hkk => ?_⟩
  · have ha' := (GenK.side_some eD a).1 ha
    show U.Holds a ys ↔ lamDen (R.den ρ) a ys
    exact (Tab.lam_den hU wx wX a ys).trans ((and_iff_right ha').trans
      ((lamDen_iff _ _ _).trans ((and_congr Iff.rfl (forall_congr' fun b =>
        iff_congr Iff.rfl (rX a b ((GenK.side_some rfl a).2 ha') rfl trivial))).trans (lamDen_iff _ _ _).symm)))
  · have hs := hDK.1
    rw [eD] at hs
    revert hs
    rcases e : D.dom with _ | ⟨n, cs⟩
    · exact False.elim
    intro ⟨hn, hcs, hx⟩
    show ∃ fg', Builds abiOf _ fg fg' (tabB σ D (.lam R) >>= kk) rs out
    rw [tabB]
    refine funTab0C_builds hfo (fun _ => hG Γ hs σ hg D) (hTy Γ hs σ hg _ D) (fun kt ot hk => ?_) hkk
    rw [nodeB, e]
    simp only [known, pure_bind, bind_assoc]
    refine bX hR0 (D := ⟨some (n, cs), none, none⟩) ⟨⟨hn, hcs, hx⟩, trivial, trivial⟩ hfo hI
      fun fg2 W ys _ _ ho hwk hwv hW => ?_
    obtain ⟨r, hr, hU⟩ := GenK.bind_ok (show Tab.lam x X = .ok U from hU)
    exact lamB_builds_of hc h63 hcs hwk hwv hU (get_app hn) (mapM_get_app hx) hW hr ho
      fun fg3 V ys' _ _ _ hvk hvv hV => ⟨fg3, hk fg3 V _ (fun h => get_app (get_app h)) hvk hvv hV⟩

theorem colsAtom_run {s : Side} {p : String} {t : QAtomicType} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {cs : Cols} (h : (colsAtom s p t).run st = .ok (cs, st')) : ∃ p e, cs = [.atom p t e] := by
  simp only [colsAtom] at h
  split at h
  · rw [StateT.run_bind] at h
    obtain ⟨⟨e, st1⟩, -, h⟩ := bind_ok h
    cases h; exact ⟨p, e, rfl⟩
  · split at h
    · cases h; exact ⟨p, _, rfl⟩
    · cases h

/-- A successful `colsOf A` lays out columns of `A`. -/
theorem colsOf_run : ∀ (A : Obj) {s : Side} {p : String} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {cs : Cols}, (colsOf A s p).run st = .ok (cs, st') → ColsOf A cs
  | .atom t, s, p, st, st', cs, h => colsAtom_run h
  | .prod a b, s, p, st, st', cs, h => by
    simp only [colsOf] at h
    rw [StateT.run_bind] at h
    obtain ⟨⟨c1, st1⟩, h1, h⟩ := bind_ok h
    rw [StateT.run_bind] at h
    obtain ⟨⟨c2, st2⟩, h2, h⟩ := bind_ok h
    cases h
    simp only [ColsOf]
    exact ⟨c1, c2, rfl, colsOf_run a h1, colsOf_run b h2⟩
  | .one, s, p, st, st', cs, h => by simp only [colsOf] at h; cases h; rfl
  | .fix _, s, p, st, st', cs, h => by simp only [colsOf] at h; cases h
  | .sum a b, s, p, st, st', cs, h => by
    simp only [colsOf] at h
    simp only [ColsOf]
    split at h <;> rename_i hb <;> simp only [hb]
    · exact colsAtom_run h
    · split at h
      · rw [StateT.run_bind] at h
        obtain ⟨⟨c1, st1⟩, h1, h⟩ := bind_ok h
        rw [StateT.run_bind] at h
        obtain ⟨⟨c2, st2⟩, h2, h⟩ := bind_ok h
        cases h
        exact ⟨p, _, c1, c2, rfl, colsOf_run a h1, colsOf_run b h2⟩
      · cases h
  | .arr b, s, p, st, st', cs, h | .set b, s, p, st, st', cs, h | .nonEmpty b, s, p, st, st', cs, h => by
    simp only [colsOf] at h
    simp only [ColsOf]
    split at h
    · split at h
      · rw [StateT.run_bind] at h
        obtain ⟨⟨c1, st1⟩, h1, h⟩ := bind_ok h
        cases h
        exact ⟨p, _, _, _, c1, rfl, colsOf_run b h1⟩
      · cases h
    · cases h
termination_by A => sizeOf A

/-- `shapeCols` lays out columns of its object. -/
theorem shapeCols_colsOf : ∀ (A : Obj) {p : String} {cs : Cols}, shapeCols A p = some cs → ColsOf A cs
  | .atom t, p, cs, h => by simp only [shapeCols, Option.some.injEq] at h; exact ⟨p, 0, h.symm⟩
  | .prod a b, p, cs, h => by
    cases h1 : shapeCols a (p ++ ".1") with
    | none => simp [shapeCols, h1] at h
    | some c1 =>
      cases h2 : shapeCols b (p ++ ".2") with
      | none => simp [shapeCols, h1, h2] at h
      | some c2 =>
        have e : c1 ++ c2 = cs := by simpa [shapeCols, h1, h2] using h
        subst cs
        exact ⟨c1, c2, rfl, shapeCols_colsOf a h1, shapeCols_colsOf b h2⟩
  | .arr b, p, cs, h | .set b, p, cs, h | .nonEmpty b, p, cs, h => by
    cases hf : shapeCols b (p ++ ".e") with
    | none => simp [shapeCols, hf] at h
    | some f =>
      have e : [.arr p 0 0 0 f] = cs := by simpa [shapeCols, hf] using h
      subst cs
      exact ⟨p, 0, 0, 0, f, rfl, shapeCols_colsOf b hf⟩
  | .one, p, cs, h => by simp only [shapeCols, Option.some.injEq] at h; exact h.symm
  | .fix _, p, cs, h => by simp [shapeCols] at h
  | .sum a b, p, cs, h => by
    simp only [ColsOf]
    cases hb : Obj.band a b with
    | some t => exact ⟨p, 0, by simpa [shapeCols, hb] using h.symm⟩
    | none =>
      cases hx : shapeCols a (p ++ ".l") with
      | none => simp [shapeCols, hb, hx] at h
      | some x =>
        cases hy : shapeCols b (p ++ ".r") with
        | none => simp [shapeCols, hb, hx, hy] at h
        | some y =>
          have e : [.sum p 0 x y] = cs := by simpa [shapeCols, hb, hx, hy] using h
          subst cs
          exact ⟨p, 0, x, y, rfl, shapeCols_colsOf a hx, shapeCols_colsOf b hy⟩

/-- `shapeCols` fails only where `ColsOf` is `False` (a `fix F` side). -/
theorem shapeCols_of_colsOf : ∀ (A : Obj) {p : String} {c : Cols}, ColsOf A c → ∃ c', shapeCols A p = some c'
  | .atom _, _, _, _ | .one, _, _, _ => ⟨_, rfl⟩
  | .prod a b, p, _, ⟨_, _, _, h1, h2⟩ => by
    obtain ⟨d1, e1⟩ := shapeCols_of_colsOf a (p := p ++ ".1") h1
    obtain ⟨d2, e2⟩ := shapeCols_of_colsOf b (p := p ++ ".2") h2
    exact ⟨d1 ++ d2, by simp [shapeCols, e1, e2]⟩
  | .arr b, p, _, ⟨_, _, _, _, _, _, hf⟩ | .set b, p, _, ⟨_, _, _, _, _, _, hf⟩
  | .nonEmpty b, p, _, ⟨_, _, _, _, _, _, hf⟩ => by
    obtain ⟨d, e⟩ := shapeCols_of_colsOf b (p := p ++ ".e") hf
    exact ⟨[.arr p 0 0 0 d], by simp [shapeCols, e]⟩
  | .fix _, _, _, h => h.elim
  | .sum a b, p, _, h => by
    simp only [ColsOf] at h
    cases hb : Obj.band a b with
    | some t => exact ⟨[.atom p t 0], by simp [shapeCols, hb]⟩
    | none =>
      simp only [hb] at h
      obtain ⟨_, _, _, _, _, ha, hb'⟩ := h
      obtain ⟨d1, e1⟩ := shapeCols_of_colsOf a (p := p ++ ".l") ha
      obtain ⟨d2, e2⟩ := shapeCols_of_colsOf b (p := p ++ ".r") hb'
      exact ⟨[.sum p 0 d1 d2], by simp [shapeCols, hb, e1, e2]⟩

/-- `shareB`'s shape is columns of its objects, so a global's table read back in it is a table of `A ⟶ B`, and the
    shape test `Cols.shapeEq cs (U.key ++ U.val)` holds by `ColsOf.shapeEq`. -/
theorem shapeB_colsOf {A B : Obj} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre} {shape : TabB}
    (h : (shapeB A B).run st = .ok (shape, st')) : ColsOf A shape.key ∧ ColsOf B shape.val := by
  unfold shapeB at h
  split at h
  · rename_i hk hv; cases h; exact ⟨shapeCols_colsOf A hk, shapeCols_colsOf B hv⟩
  · cases h

/-- **`shapeB` succeeds on every pair of objects with columns** (`ColsOf`, so no `fix F`), answering their columns. -/
theorem shapeB_pure {A B : Obj} (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) :
    ∃ shape, shapeB A B = Pure.pure shape ∧ ColsOf A shape.key ∧ ColsOf B shape.val := by
  obtain ⟨ka, hka⟩ := shapeCols_of_colsOf A (p := "") hA.choose_spec
  obtain ⟨vb, hvb⟩ := shapeCols_of_colsOf B (p := "") hB.choose_spec
  exact ⟨⟨0, ka, vb⟩, by unfold shapeB; rw [hka, hvb], shapeCols_colsOf A hka, shapeCols_colsOf B hvb⟩

mutual
/-- `withRegs cs` keeps the state and takes exactly `cs`'s register count off the front of `rs`, whatever the
    registers: what `closedB`'s shape test reads. -/
theorem withRegs_run : ∀ (cs : Cols) (rs : List Nat) {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {x : Cols × List Nat}, (withRegs cs rs).run st = .ok (x, st') →
      st' = st ∧ rs.length = (Cols.regs cs).length + x.2.length
  | [], rs, st, st', x, h => by
    simp only [withRegs] at h; cases h; simp [Cols.regs]
  | c :: cs, rs, st, st', x, h => by
    simp only [withRegs, StateT.run_bind] at h
    obtain ⟨⟨⟨c', r1⟩, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨⟨cs', r2⟩, s2⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨rfl, e1⟩ := withReg_run c rs h1; obtain ⟨rfl, e2⟩ := withRegs_run cs r1 h2; refine ⟨rfl, ?_⟩
    simp only [Cols.regs, List.length_append] at e1 e2 ⊢; omega
theorem withReg_run : ∀ (c : Col) (rs : List Nat) {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {x : Col × List Nat}, (withReg c rs).run st = .ok (x, st') →
      st' = st ∧ rs.length = (Col.regs c).length + x.2.length
  | .atom p t e, r :: rs, st, st', x, h => by simp only [withReg] at h; cases h; simp [Col.regs]; omega
  | .arr p m lo hi f, a :: b :: d :: rs, st, st', x, h => by
    simp only [withReg, StateT.run_bind] at h
    obtain ⟨⟨⟨f', r1⟩, s1⟩, h1, h⟩ := bind_ok h
    cases h
    obtain ⟨rfl, e1⟩ := withRegs_run f rs h1; refine ⟨rfl, ?_⟩
    simp only [Col.regs, List.length_append, List.length_cons, List.length_nil] at e1 ⊢; omega
  | .sum p tag x y, a :: rs, st, st', z, h => by
    simp only [withReg, StateT.run_bind] at h
    obtain ⟨⟨⟨x', r1⟩, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨⟨y', r2⟩, s2⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨rfl, e1⟩ := withRegs_run x rs h1; obtain ⟨rfl, e2⟩ := withRegs_run y r1 h2; refine ⟨rfl, ?_⟩
    simp only [Col.regs, List.length_append, List.length_cons, List.length_nil] at e1 e2 ⊢; omega
  | .atom .., [], _, _, _, h | .arr .., [], _, _, _, h | .arr .., [_], _, _, _, h | .arr .., [_, _], _, _, _, h
  | .sum .., [], _, _, _, h => by
    simp [withReg, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, StateT.run, StateT.lift] at h
end

/-- **A successful closed build is `glob`'s table, answered as is**: `glob`'s run, whose end state the build keeps,
    gives `U`; the answer is `U`'s registers, as many as `shape`'s (the shape test passed). -/
theorem closedB_ok {k : Nat} {shape : TabB} {glob : Bld TabB} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {rs : List Nat} (h : (closedB k shape glob).run st = .ok (rs, st')) :
    ∃ U, glob.run st = .ok (U, st') ∧ rs = U.regs ∧ U.regs.length = shape.regs.length := by
  simp only [closedB, StateT.run_bind] at h
  obtain ⟨⟨U, s1⟩, h1, h⟩ := bind_ok h
  rw [regsOf_eq] at h
  obtain ⟨⟨r, s2⟩, h2, h⟩ := bind_ok h
  cases h2
  obtain ⟨⟨⟨cs, rest⟩, s3⟩, h3, h⟩ := bind_ok h
  obtain ⟨rfl, hl⟩ := withRegs_run _ _ h3
  split at h
  · rename_i hc
    rw [tabsRegs_eq] at h; cases h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨rfl, -⟩ := hc
    refine ⟨U, h1, by simp, ?_⟩
    simp only [TabB.regs, List.length_cons, List.length_nil] at hl ⊢; omega
  · rw [StateT.run_bind] at h
    obtain ⟨_, h1, -⟩ := bind_ok h
    cases h1

theorem Grows.closedB {k : Nat} {shape : TabB} {glob : Bld TabB} (hg : Grows I glob) :
    Grows I (Plan.closedB k shape glob) := by
  unfold Plan.closedB
  refine hg.bind fun U => (Grows.of_pure (regsOf_eq _)).bind fun _ => (Grows.withRegs _ _).bind fun _ => ?_
  dsimp only; split
  · exact (Grows.pure _).bind fun _ => Grows.tabsRegs _
  · exact (Grows.throw (I := I) _).bind fun _ => Grows.tabsRegs _

theorem Grows.shapeB (A B : Obj) : Grows I (Plan.shapeB A B) := by
  unfold Plan.shapeB
  split
  · exact Grows.pure _
  · exact Grows.throw _

/-- **A first closed build leaves its own slot empty**: run from a state whose slot `k` is empty, the closed build of
    `Γ k`'s body fills no slot `k` — it is a build of the slot table without `k` (`Slots.Ok.erase`, `Tm.SlotsOk.erase`),
    whose states keep `k` empty (`Slots.Ok.none_empty`). -/
theorem closedB_empty {Γ : Slots} {k n : Nat} {A B : Obj} {b : Tm A B} {shape : TabB}
    {fg fg1 : Array Fun × Array Fun} {pre : Pre} {rs : List Nat} {body : Array Instr} (hΓ : Γ k = some ⟨A, B, b⟩)
    (ih : NodeSound b) (hb : b.SlotsOk Γ) (ho : Ordered fg.1) (hI : Slots.Ok Γ fg)
    (hk : ∀ F, fg.2[k]? = some F → F.res = #[] ∧ F.failure? = none)
    (hr : (closedB k shape (tabB [] {} b)).run (#[], 0, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok (rs, body, n, fg1.1, fg1.2, pre)) :
    ∀ F, fg1.2[k]? = some F → F.res = #[] ∧ F.failure? = none := by
  have hg : Grows (Slots.Ok fun j => if j = k then none else Γ j) (tabB [] {} b) := by
    rw [tabB]
    exact Grows.funT fun _ => ((ih.1 _ (Tm.SlotsOk.erase hb hΓ (Nat.le_refl _)) [] fun _ _ _ h => by simp at h).1 {})
  obtain ⟨-, -, -, hG, -⟩ := Grows.closedB hg _ _ _ hr ho (by simp [Instr.callsB])
  exact fun F e => Slots.Ok.none_empty (hG.2.2 (hI.erase hk)) (if_pos rfl) e

/-- **The open risk of `shareB`**: after a successful closed build the use reads the filled slot back as one table,
    since the answer has as many registers as `shape` (`closedB_ok`). -/
theorem closedB_use {k : Nat} {shape : TabB} {glob : Bld TabB} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {rs : List Nat} (h : (closedB k shape glob).run st = .ok (rs, st')) (n : Nat) :
    ∃ V, tabsAt [shape] (List.range' n rs.length) = Pure.pure ([V], []) ∧ V.regs = List.range' n rs.length ∧
      Cols.shape V.key = Cols.shape shape.key ∧ Cols.shape V.val = Cols.shape shape.val := by
  obtain ⟨U, -, rfl, hl⟩ := closedB_ok h
  obtain ⟨V, h1, h2, h3, h4⟩ := tabsAt_one shape (List.range' n U.regs.length) (by simpa using hl)
  exact ⟨V, h1, h4, h2, h3⟩

theorem closedB_bind (k : Nat) (shape : TabB) (glob : Bld TabB) :
    closedB k shape glob = glob >>= fun U => closedB k shape (Pure.pure U) := by
  simp only [closedB, pure_bind]

/-- **`closedB`'s tail on a table of the objects**: the test passes (`ColsOf.shapeEq`), the answer is its registers. -/
theorem closedB_pure {A B : Obj} {k : Nat} {shape W : TabB} (hs : ColsOf A shape.key ∧ ColsOf B shape.val)
    (hk : ColsOf A W.key) (hv : ColsOf B W.val) : closedB k shape (Pure.pure W) = Pure.pure W.regs := by
  have hS : ColsOf (.prod A B) (shape.key ++ shape.val) := ⟨_, _, rfl, hs.1, hs.2⟩
  have hW : ColsOf (.prod A B) (W.key ++ W.val) := ⟨_, _, rfl, hk, hv⟩
  obtain ⟨cs, e, hc, -, -⟩ := withRegs_colsOf _ hS (Cols.regs (W.key ++ W.val)) [] (ColsOf.shapeEq _ hW hS).2
  rw [List.append_nil] at e
  simp only [closedB, pure_bind, regsOf_eq, e, List.isEmpty_nil, (ColsOf.shapeEq _ hc hW).1, Bool.and_self,
    tabsRegs_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- `closedB`'s tail builds: the registers of `glob`'s table `W`, holding `X`, are the answer. -/
theorem closedB_tail_builds {A B : Obj} {k : Nat} {shape W : TabB}
    {X : Tab A B} {fg : Array Fun × Array Fun} {ys : Array Val} (hs : ColsOf A shape.key ∧ ColsOf B shape.val)
    (hk : ColsOf A W.key) (hv : ColsOf B W.val) (hW : TabHolds W X ys) :
    Builds abiOf I fg fg (List.toArray <$> closedB k shape (Pure.pure W)) ys (tabVals X).toArray := by
  rw [closedB_pure hs hk hv, map_pure]
  exact Builds.pure fun _ => reads_of hW

/-- **The closed build of a sound closed term builds its table**, from every state of the build (`shareB`'s three
    branches read it): the term's builder at the context `{}` (`bldSound_top`), then `closedB`'s tail. -/
theorem closedB_builds {Γ : Slots} {k : Nat} {A B : Obj} {σ : Vars} {b : Tm A B} {ρ : Rel.Lang.Val}
    {F : Known A B → Except String (Tab A B)} {shape : TabB} {fg : Array Fun × Array Fun} {X : Tab A B}
    (bT : BldSound Γ #[] (PlanOk σ ω · b) (fun D => tabB σ D b) (b.den ρ) F) (ok : PlanOk σ ω .none b)
    (hA : ∃ c, ColsOf A c) (hB : ∃ c, ColsOf B c) (e : F {} = .ok X)
    (hs : ColsOf A shape.key ∧ ColsOf B shape.val) (ho : Ordered fg.1) (hI : Slots.Ok Γ fg) :
    ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (List.toArray <$> closedB k shape (tabB σ {} b)) #[]
      (tabVals X).toArray := by
  rw [closedB_bind, map_bind]
  exact (bldSound_top bT ok hA hB e).2.2 (rs := #[]) (fun h => h) ho hI fun fg2 W ys _ _ _ hk hv hW =>
    ⟨fg2, closedB_tail_builds hs hk hv hW⟩

/-- **A successful `shareB` run, by the state of slot `k` after `shapeB`**: built, the use reads it (`.global k`, then
    `tabsAt`); failed, `inl`; empty, the closed build either succeeds, fills the slot and the use answers its one table
    (`closedB_use`: the try block's handler never sees a failure of the use), or fails with `e`, marked, then `inl`. -/
theorem shareB_run {k : Nat} {A B : Obj} {inl glob : Bld TabB} {s s' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {x : TabB} (h : (shareB k A B inl glob).run s = .ok (x, s')) :
    ∃ shape is n fs gs pre, (shapeB A B).run s = .ok (shape, is, n, fs, gs, pre) ∧
      ((∃ F, gs[k]? = some F ∧ F.res ≠ #[] ∧ ∃ rest, (tabsAt [shape] (List.range' n F.res.size)).run
          (is.push (.global k), n + F.res.size, fs, gs, pre) = .ok (([x], rest), s')) ∨
       ((∀ F, gs[k]? = some F → F.res = #[]) ∧ (∃ F, gs[k]? = some F ∧ F.failure?.isSome) ∧
          inl.run (is, n, fs, gs, pre) = .ok (x, s')) ∨
       ((∀ F, gs[k]? = some F → F.res = #[] ∧ F.failure? = none) ∧
         ((∃ rs body m fs1 gs1 pre1,
            (closedB k shape glob).run (#[], 0, fs, gs, fun _ => Pure.pure none) = .ok (rs, body, m, fs1, gs1, pre1) ∧
            tabsAt [shape] (List.range' n rs.length) = Pure.pure ([x], []) ∧
            s' = (is.push (.global k), n + rs.length, fs1, (gs1 ++ Array.replicate (k + 1 - gs1.size) default).modify k
              fun _ => ⟨#[], body.toList, rs.toArray⟩, pre)) ∨
          (∃ e, (closedB k shape glob).run (#[], 0, fs, gs, fun _ => Pure.pure none) = .error e ∧
            inl.run (is, n, fs, (gs ++ Array.replicate (k + 1 - gs.size) default).modify k fun _ => failedSlot e, pre) =
              .ok (x, s'))))) := by
  unfold Plan.shareB at h
  rw [StateT.run_bind] at h
  obtain ⟨⟨shape, is, n, fs, gs, pre⟩, hs, h⟩ := bind_ok h
  refine ⟨shape, is, n, fs, gs, pre, hs, ?_⟩
  dsimp only at h
  rw [StateT.run_bind, StateT.run_get] at h
  simp only [pure_bind] at h
  split at h
  · rename_i hbuilt
    left
    change StateT.run _ (is, n, fs, gs, pre) = _ at h
    rw [StateT.run_bind, StateT.run_get] at h
    simp only [pure_bind] at h
    split at h
    · rename_i F hF
      refine ⟨F, hF, fun e => by simp [hF, e] at hbuilt, ?_⟩
      change StateT.run _ (is, n, fs, gs, pre) = _ at h
      rw [StateT.run_bind, emit_run] at h
      simp only [ok_bind] at h
      rw [StateT.run_bind] at h
      obtain ⟨⟨⟨Us, rest⟩, s2⟩, h2, h⟩ := bind_ok h
      dsimp only at h
      split at h
      · cases h; exact ⟨rest, h2⟩
      · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Functor.map, Except.map])
    · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Functor.map, Except.map])
  · rename_i hb
    split at h
    · rename_i hf
      right; left
      obtain ⟨F, e⟩ : ∃ F, gs[k]? = some F := by cases e : gs[k]? <;> simp_all
      exact ⟨fun F' e' => by simpa [e'] using hb, ⟨F, e, by simpa [e] using hf⟩, h⟩
    · rename_i hf
      right; right
      refine ⟨fun F e => ⟨by simpa [e] using hb, by simpa [e] using hf⟩, ?_⟩
      change StateT.run (tryCatchThe BErr _ _) (is, n, fs, gs, pre) = _ at h
      rw [show ∀ (b : Bld TabB) (hd : BErr → Bld TabB) st, (tryCatchThe BErr b hd).run st =
        tryCatchThe BErr (b.run st) (fun e => (hd e).run st) from fun _ _ _ => rfl] at h
      rw [StateT.run_bind, StateT.run_get] at h
      simp only [pure_bind, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self] at h
      cases hc : StateT.run (closedB k shape glob) (#[], 0, fs, gs, fun _ => Pure.pure none) with
      | error e =>
        right
        rw [hc] at h
        simp only [tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, StateT.run_modify] at h
        exact ⟨e, rfl, by simpa using h⟩
      | ok r =>
        left
        obtain ⟨rs, body, m, fs1, gs1, pre1⟩ := r
        obtain ⟨V, hV, -⟩ := closedB_use hc n
        rw [hc] at h
        simp only [ok_bind, pure_bind, StateT.run_set, StateT.run_get, Slots.fill_self, StateT.run_bind, emit_run,
          List.size_toArray, hV, StateT.run_pure] at h
        simp only [tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        cases h
        exact ⟨rs, body, m, fs1, gs1, pre1, rfl, hV, rfl⟩

/-- **`shareB` grows by `Slots.Ok Γ`**: a fill is `Slots.Ok.built` (its slot was empty before and after the closed
    build, `closedB_empty`), a mark `Slots.Ok.failed`; the use pushes `.global k`. -/
theorem Grows.shareB {Γ : Slots} {k : Nat} {A B : Obj} {b : Tm A B} {inl : Bld TabB} (hΓ : Γ k = some ⟨A, B, b⟩)
    (ih : NodeSound b) (hb : b.SlotsOk Γ) (hi : Grows (Slots.Ok Γ) inl) :
    Grows (Slots.Ok Γ) (shareB k A B inl (tabB [] {} b)) := by
  have hg : Grows (Slots.Ok Γ) (tabB [] {} b) := by
    rw [tabB]; exact Grows.funT fun _ => (ih.1 Γ hb [] fun _ _ _ h => by simp at h).1 {}
  intro s x s' h
  obtain ⟨shape, is, n, fs, gs, pre, hs, hr⟩ := shareB_run h
  refine (Grows.shapeB A B s shape _ hs).trans ?_
  rcases hr with ⟨F, -, -, rest, ht⟩ | ⟨-, -, hl⟩ | ⟨hk, ⟨rs, body, m, fs1, gs1, pre1, hc, -, rfl⟩ | ⟨e, hc, hl⟩⟩
  · exact (GStep.push is n fs gs pre (.global k) _ (by simp [Instr.calls])).trans (Grows.tabsAt _ _ _ _ _ ht)
  · exact hi _ _ _ hl
  · intro ho hcs
    obtain ⟨o1, -, ⟨a, ha⟩, hG, hp⟩ := Grows.closedB (k := k) (shape := shape) hg _ _ _ hc ho (by simp [Instr.callsB])
    subst hp
    simp only at o1 ha hG
    refine ⟨o1, fun j hj => ?_, ⟨a, ha⟩, ⟨by simp; have := hG.1; simp only at this; omega, fun i hi => ?_,
      fun h0 => .built h0 (hG.2.2 h0) ho hΓ hs hc ⟨hG.1, hG.2.1, fun _ => trivial⟩ (closedB_empty hΓ ih hb ho h0 hk hc)⟩, rfl⟩
    · simp only [Array.toList_push, callsB_append, Instr.callsB, Instr.calls, List.append_nil] at hj
      have := hcs j hj; simp only at this; rw [ha, Array.size_append]; omega
    · by_cases hik : i = k
      · subst hik; exact Or.inl (hk _ (Array.getElem?_eq_getElem hi))
      · rcases hG.2.1 i hi with e | e
        · exact Or.inl e
        · exact Or.inr (Slots.fill_keep (Ne.symm hik) e)
  · refine GStep.trans (s₁ := (is, n, fs, (gs ++ Array.replicate (k + 1 - gs.size) default).modify k
      fun _ => failedSlot e, pre)) (fun ho hcs => ⟨ho, hcs, ⟨#[], by simp⟩, ?_, rfl⟩) (hi _ _ _ hl)
    exact GExt.fill (fg := (fs, gs)) _ hk fun h0 => Slots.Ok.failed h0 ho hΓ hs hc hk

theorem Typed.shapeB {m : Nat} (A B : Obj) : Typed m (fun _ => True) (Plan.shapeB A B) := by
  unfold Plan.shapeB
  split
  · exact Typed.pure trivial
  · exact Typed.throw _

/-- `Typed.bind` on one run: a `Typed` run of `b` to `s1`, then steps from `s1` that `Typed` accepts. -/
theorem Typed.run_trans {α : Type} {m : Nat} {Q : α → Prop} {b : Bld α} {is is1 is' : Array Instr} {n n1 n' : Nat}
    {fs fs1 fs' gs gs1 gs' : Array Fun} {pre pre1 pre' : Pre} {a : α} (hb : Typed m Q b) (hm : m ≤ n)
    (h1 : b.run (is, n, fs, gs, pre) = .ok (a, is1, n1, fs1, gs1, pre1))
    (h2 : ∃ js fa, is' = is1 ++ js ∧ fs' = fs1 ++ fa ∧ n1 ≤ n' ∧
      ∀ y, ∀ a ∈ readsB m js.toList, a < m → ∃ t, useTyB (fs' ++ y) a js.toList = some t) :
    ∃ js fa, is' = is ++ js ∧ fs' = fs ++ fa ∧ n ≤ n' ∧
      ∀ y, ∀ a ∈ readsB m js.toList, a < m → ∃ t, useTyB (fs' ++ y) a js.toList = some t := by
  let c : Bld Unit := fun st =>
    if st.1 = is1 ∧ st.2.1 = n1 ∧ st.2.2.1 = fs1 ∧ st.2.2.2.1 = gs1 then .ok ((), is', n', fs', gs', pre') else .error { msg := "" }
  have hc : Typed m (fun _ => True) c := fun is2 n2 fs2 gs2 pre2 x s2 _ h => by
    simp only [c, StateT.run] at h
    split at h
    · rename_i e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; cases h
      obtain ⟨js, fa, e1, e2, l, t⟩ := h2
      exact ⟨js, fa, e1, e2, l, trivial, t⟩
    · cases h
  obtain ⟨js, fa, e1, e2, l, -, t⟩ := (hb.bind fun _ _ => hc) is n fs gs pre () (is', n', fs', gs', pre') hm
    (by rw [StateT.run_bind, h1]; exact if_pos ⟨rfl, rfl, rfl, rfl⟩)
  exact ⟨js, fa, e1, e2, l, t⟩

theorem Typed.tabsAt {m : Nat} (Ts : List TabB) (rs : List Nat) (h : AllGe m rs) :
    Typed m (fun _ => True) (Plan.tabsAt Ts rs) := by
  unfold Plan.tabsAt
  refine (Typed.foldlM (P := fun p : List TabB × List Nat => AllGe m p.2) Ts (fun T _ ⟨Us, rs⟩ hp => ?_) _ h).mono
    fun _ _ => trivial
  match rs with
  | n :: rs => exact (Typed.withRegs _ rs fun a ha => hp a (by simp [ha])).bind fun _ h1 => Typed.pure h1.2
  | [] => exact Typed.throw _

/-- **`shareB` is `Typed` where `inl` is**: the closed build runs in a block of its own (only its functions stay), and
    the use pushes `.global k`, which reads no register. -/
theorem Typed.shareB {m k : Nat} {A B : Obj} {inl glob : Bld TabB} (hi : Typed m (fun _ => True) inl)
    (hg : Typed 0 (fun _ => True) glob) : Typed m (fun _ => True) (shareB k A B inl glob) :=
    fun is0 n0 fs0 gs0 pre0 x s' hm h => by
  obtain ⟨shape, is, n, fs, gs, pre, hs, hr⟩ := shareB_run h
  obtain ⟨-, -, -, -, l0, -, -⟩ := Typed.shapeB (m := m) A B _ _ _ _ _ _ _ hm hs
  simp only at l0
  obtain ⟨is', n', fs', gs', pre'⟩ := s'
  suffices H : ∃ js fa, is' = is0 ++ js ∧ fs' = fs0 ++ fa ∧ n0 ≤ n' ∧
      ∀ y, ∀ a ∈ readsB m js.toList, a < m → ∃ t, useTyB (fs' ++ y) a js.toList = some t from
    let ⟨js, fa, e1, e2, l, t⟩ := H; ⟨js, fa, e1, e2, l, trivial, t⟩
  refine Typed.run_trans (gs' := gs') (pre' := pre') (Typed.shapeB A B) hm hs ?_
  rcases hr with ⟨F, -, -, rest, ht⟩ | ⟨-, -, hl⟩ | ⟨-, ⟨rs, body, m', fs1, gs1, pre1, hc, -, he⟩ | ⟨e, hc, hl⟩⟩
  · obtain ⟨js, fa, e1, e2, l, -, t⟩ := ((Typed.emitGe (m := m) (i := .global k) (by simp [reads]) F.res.size).bind
      fun r hr => Typed.tabsAt [shape] r.toList fun a ha => hr a (by simpa using ha)) is n fs gs pre _ _ (by omega)
      (by rw [StateT.run_bind, emit_run]; exact ht)
    exact ⟨js, fa, e1, e2, l, t⟩
  · obtain ⟨js, fa, e1, e2, l, -, t⟩ := hi is n fs gs pre x _ (by omega) hl
    exact ⟨js, fa, e1, e2, l, t⟩
  · obtain ⟨U, hU, -⟩ := closedB_ok hc
    obtain ⟨-, fa, -, e2, -, -, -⟩ := hg _ _ _ _ _ _ _ (Nat.zero_le _) hU
    simp only at e2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    refine ⟨#[.global k], fa, by simp, e2, by omega, fun y a ha => ?_⟩
    simp [readsB, reads] at ha
  · obtain ⟨js, fa, e1, e2, l, -, t⟩ := hi is n fs _ pre x _ (by omega) hl
    exact ⟨js, fa, e1, e2, l, t⟩

/-- `shareB` at a built slot `k` reads its global (`.global k`) as one table of `shape`. -/
theorem shareB_built {k n : Nat} {A B : Obj} {inl glob : Bld TabB} {shape V : TabB} {F : Fun} {is : Array Instr}
    {fs gs : Array Fun} {pre : Pre} (hsh : shapeB A B = Pure.pure shape) (hk : gs[k]? = some F) (hF : F.res ≠ #[])
    (hV : tabsAt [shape] (List.range' n F.res.size) = Pure.pure ([V], [])) :
    (shareB k A B inl glob).run (is, n, fs, gs, pre) = .ok (V, is.push (.global k), n + F.res.size, fs, gs, pre) := by
  unfold Plan.shareB
  rw [hsh, pure_bind]
  dsimp only
  rw [StateT.run_bind, StateT.run_get]
  simp only [pure_bind]
  rw [if_pos (by simp [hk, hF])]
  change StateT.run _ (is, n, fs, gs, pre) = _
  rw [StateT.run_bind, StateT.run_get]
  simp only [pure_bind, hk]
  change StateT.run _ (is, n, fs, gs, pre) = _
  rw [StateT.run_bind, emit_run]
  simp only [ok_bind, hV]
  rfl

/-- `shareB` at an empty slot `k` whose closed build succeeds: the global filled, then read as in `shareB_built`. -/
theorem shareB_first {k n m : Nat} {A B : Obj} {inl glob : Bld TabB} {shape V : TabB} {is body : Array Instr}
    {fs gs fs1 gs1 : Array Fun} {pre pre1 : Pre} {l : List Nat} (hsh : shapeB A B = Pure.pure shape)
    (hk : ∀ F, gs[k]? = some F → F.res = #[] ∧ F.failure? = none)
    (hc : (closedB k shape glob).run (#[], 0, fs, gs, fun _ => Pure.pure none) = .ok (l, body, m, fs1, gs1, pre1))
    (hV : tabsAt [shape] (List.range' n l.length) = Pure.pure ([V], [])) :
    (shareB k A B inl glob).run (is, n, fs, gs, pre) = .ok (V, is.push (.global k), n + l.length, fs1,
      (gs1 ++ Array.replicate (k + 1 - gs1.size) default).modify k fun _ => ⟨#[], body.toList, l.toArray⟩, pre) := by
  have h1 : (gs[k]?.any fun F => !F.res.isEmpty) = false := by
    cases e : gs[k]? with | none => rfl | some F => simp [(hk F e).1]
  have h2 : (gs[k]?.any fun F => F.failure?.isSome) = false := by
    cases e : gs[k]? with | none => rfl | some F => simp [(hk F e).2]
  unfold Plan.shareB
  rw [hsh, pure_bind]
  dsimp only
  rw [StateT.run_bind, StateT.run_get]
  simp only [pure_bind]
  rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)]
  change StateT.run (tryCatchThe BErr _ _) (is, n, fs, gs, pre) = _
  rw [show ∀ (b : Bld TabB) (hd : BErr → Bld TabB) st, (tryCatchThe BErr b hd).run st =
    tryCatchThe BErr (b.run st) (fun e => (hd e).run st) from fun _ _ _ => rfl]
  rw [StateT.run_bind, StateT.run_get]
  simp only [pure_bind, StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, hc, ok_bind, StateT.run_set,
    StateT.run_get, Slots.fill_self, emit_run, List.size_toArray, hV, StateT.run_pure]
  simp only [tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch]
  rfl

omit [FunsClosed I] in
/-- A closed build that `Builds` its answer runs to the end state `Builds` names, answering as many registers. -/
theorem Builds.toArray_run {fg fg' : Array Fun × Array Fun} {x : Bld (List Nat)} {v : Array Val}
    (h : Builds abiOf I fg fg' (List.toArray <$> x) #[] v) :
    ∃ l js n, x.run (#[], 0, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok (l, js, n, fg'.1, fg'.2, fun _ => Pure.pure none) ∧ l.length = v.size := by
  obtain ⟨F', G'⟩ := fg'
  obtain ⟨js, xs, r, hr, -, hm⟩ := h.2.2 #[]
  rw [StateT.run_map] at hr
  cases hx : x.run (#[], 0, fg.1, fg.2, fun _ => Pure.pure none) with
  | error e => simp [hx, Functor.map, Except.map] at hr
  | ok p =>
    obtain ⟨l, js', n, fs'', gs'', pre''⟩ := p
    simp only [Array.size_empty, hx, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -, -, rfl, rfl, rfl⟩ := hr
    refine ⟨l, js', n, rfl, ?_⟩
    have := mapM_ok_size (hm "")
    simp at this; omega

/-- **A shared call's build** (`shareB`) builds its body's closed table `F {}`, whatever the context: built, the slot's
    global is read back (`Builds.global_get` over the recorded closed build, by run determinism against
    `closedB_builds`); empty, the closed build fills it first (`Builds.global`); marked failed, impossible, since the
    closed build succeeds. -/
theorem bldSound_shareB {Γ : Slots} {k : Nat} {A B : Obj} {b : Tm A B} {ρ : Rel.Lang.Val}
    {F : Known A B → Except String (Tab A B)} (hΓ : Γ k = some ⟨A, B, b⟩) (ih : NodeSound b) (hb : b.SlotsOk Γ)
    (bT : BldSound Γ #[] (PlanOk [] (fun _ _ _ _ => True) · b) (fun D => tabB [] D b) (b.den ρ) F) :
    BldSound Γ #[] (fun _ => PlanOk [] (fun _ _ _ _ => True) .none b) (fun D => shareB k A B (tabB [] D b) (tabB [] {} b)) (b.den ρ)
      (fun _ => F {}) := by
  intro K hok hA hB _ X e
  obtain ⟨wX, rX, -⟩ := bldSound_top bT hok hA hB e
  refine ⟨wX, fun x y _ _ _ => by rw [rX], fun {D rs fg kk out} _ _ hfo hI hkk => ?_⟩
  obtain ⟨shape, hsh, hs⟩ := shapeB_pure hA hB
  have hsr : ∀ st, (shapeB A B).run st = .ok (shape, st) := fun st => by rw [hsh]; rfl
  have hv : (tabVals X).toArray ≠ #[] := by simp [tabVals]
  obtain ⟨fs, gs⟩ := fg
  by_cases hbuilt : ∃ Fk, gs[k]? = some Fk ∧ Fk.res ≠ #[]
  · obtain ⟨Fk, hk, hF⟩ := hbuilt
    obtain ⟨A', B', b', shape', st, st', fg0, fg1, l, body, n, hΓ', ho0, hI0, hs', hc, rfl, ha, hg1⟩ :=
      hI.built_inv hk hF
    rw [hΓ] at hΓ'; cases hΓ'
    rw [hsr] at hs'; cases hs'
    obtain ⟨fgB, hB⟩ := closedB_builds (k := k) bT hok hA hB e hs ho0 hI0
    obtain ⟨l', js', n', hr', hl⟩ := Builds.toArray_run hB
    obtain ⟨fs1, gs1⟩ := fg1
    obtain ⟨fsB, gsB⟩ := fgB
    rw [hc] at hr'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hr'
    obtain ⟨V, hV, hVr, hVk, hVv⟩ := closedB_use hc rs.size
    have hW : TabHolds V X (rs ++ (tabVals X).toArray) := by
      unfold TabHolds; rw [hVr, hl, List.size_toArray]; exact mapM_range_append rs (tabVals X)
    obtain ⟨fg', hK⟩ := hkk (fs, gs) V _ ⟨#[], by simp⟩ (GExt.refl _) hfo (ColsOf.shape A hs.1 hVk)
      (ColsOf.shape B hs.2 hVv) hW
    have hkG : k < gs.size := (Array.getElem?_eq_some_iff.1 hk).1
    have ek : gs[k] = ⟨#[], body.toList, l.toArray⟩ := Option.some.inj ((Array.getElem?_eq_getElem hkG).symm.trans hk)
    have hk' : fg'.2[k]? = some ⟨#[], body.toList, l.toArray⟩ := by
      rcases hK.2.1.2.1 k hkG with h | h <;> rw [ek] at h
      · exact absurd h.1 hF
      · exact h
    have g2 : GExt (fun _ => True) (fs, gs) fg' := ⟨hK.2.1.1, hK.2.1.2.1, fun _ => trivial⟩
    have g := hg1.trans g2
    have hpre : ∃ a, fg'.1 = fs1 ++ a := by
      obtain ⟨a1, h1⟩ := ha; obtain ⟨a2, h2⟩ := hK.1
      exact ⟨a1 ++ a2, by simp only at h1 h2; rw [h2, h1, Array.append_assoc]⟩
    have hres : (l.toArray).size = (tabVals X).toArray.size := by rw [List.size_toArray]; exact hl
    refine ⟨fg', Builds.congr (b' := Plan.emit (.global k) (tabVals X).toArray.size >>= fun _ => kk V)
      (fun is => ?_) (Builds.emit_bind (fun fs' gs' hE ws => ?_) hK)⟩
    · rw [StateT.run_bind, shareB_built hsh hk hF (by simpa using hV), StateT.run_bind, emit_run, hres]
      rfl
    · have hgk := Builds.global_get hB hv hc hpre ⟨g.1, g.2.1, fun _ => hK.2.1.2.2 hI⟩ hk' hE
      simp [runI, hgk, pure, Except.pure]
  by_cases hfail : ∃ Fk, gs[k]? = some Fk ∧ Fk.failure?.isSome
  · obtain ⟨Fk, hk, hF⟩ := hfail
    obtain ⟨A', B', b', shape', st, st', fg0, er, hΓ', ho0, hI0, hs', hc, -⟩ := hI.failed_inv hk hF
    rw [hΓ] at hΓ'; cases hΓ'
    rw [hsr] at hs'; cases hs'
    obtain ⟨fgB, hB⟩ := closedB_builds (k := k) bT hok hA hB e hs ho0 hI0
    obtain ⟨l', js', n', hr', -⟩ := Builds.toArray_run hB
    rw [hc] at hr'; cases hr'
  have hk : ∀ Fk, gs[k]? = some Fk → Fk.res = #[] ∧ Fk.failure? = none := fun Fk e =>
    ⟨Classical.byContradiction fun h => hbuilt ⟨Fk, e, h⟩, Option.not_isSome_iff_eq_none.1 fun h => hfail ⟨Fk, e, h⟩⟩
  have hg : Grows (Slots.Ok Γ) (tabB [] {} b) := by
    rw [tabB]; exact Grows.funT fun _ => (ih.1 Γ hb [] fun _ _ _ h => by simp at h).1 {}
  obtain ⟨fg1, hB⟩ := closedB_builds (k := k) bT hok hA hB e hs hfo hI
  obtain ⟨l, body, n, hc, hl⟩ := Builds.toArray_run hB
  obtain ⟨fs1, gs1⟩ := fg1
  obtain ⟨o1, -, hpre, hG1, -⟩ := Grows.closedB (k := k) (shape := shape) hg _ _ _ hc hfo (by simp [Instr.callsB])
  have hk1 := closedB_empty hΓ ih hb hfo hI hk hc
  have hbuilt1 : ∀ (l' : List Nat) (js' : Array Instr) n',
      (closedB k shape (tabB [] {} b)).run (#[], 0, fs, gs, fun _ => Pure.pure none) =
      .ok (l', js', n', fs1, gs1, fun _ => Pure.pure none) → Slots.Ok Γ (fs1, gs1) →
      Slots.Ok Γ (fs1, (gs1 ++ Array.replicate (k + 1 - gs1.size) default).modify k fun _ =>
        (⟨#[], js'.toList, l'.toArray⟩ : Fun)) := fun _ _ _ hr h1 =>
    .built hI h1 hfo hΓ (hsr (#[], 0, #[], #[], fun _ => Pure.pure none)) hr ⟨hG1.1, hG1.2.1, fun _ => trivial⟩ hk1
  let filled := (fs1, (gs1 ++ Array.replicate (k + 1 - gs1.size) default).modify k
    fun _ => (⟨#[], body.toList, l.toArray⟩ : Fun))
  have hgF : GExt (Slots.Ok Γ) (fs, gs) filled :=
    hG1.trans (GExt.fill (fg := (fs1, gs1)) _ hk1 (hbuilt1 l body n hc))
  obtain ⟨V, hV, hVr, hVk, hVv⟩ := closedB_use hc rs.size
  have hW : TabHolds V X (rs ++ (tabVals X).toArray) := by
    unfold TabHolds; rw [hVr, hl, List.size_toArray]; exact mapM_range_append rs (tabVals X)
  obtain ⟨fg', hK⟩ := hkk filled V _ hpre hgF o1 (ColsOf.shape A hs.1 hVk) (ColsOf.shape B hs.2 hVv) hW
  refine ⟨fg', Builds.congr (b' := do
      let (is, n, fs, gs, pre) ← get
      let (rs, body, _, fs, gs, _) ← (closedB k shape (tabB [] {} b)).run (#[], 0, fs, gs, fun _ => Pure.pure none)
      set (is, n, fs, (gs ++ Array.replicate (k + 1 - gs.size) default).modify k fun _ =>
        (⟨#[], body.toList, rs.toArray⟩ : Fun), pre)
      Plan.emit (.global k) (tabVals X).toArray.size >>= fun _ => kk V) (fun is => ?_)
    (Builds.global hB hv hk1 hbuilt1 fun l' js' n' hr' _ hread => ?_)⟩
  · rw [StateT.run_bind, shareB_first hsh hk hc hV]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, liftM, monadLift_self, hc,
      ok_bind, pure_bind, emit_run, hl, List.size_toArray]
  · rw [hc] at hr'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl, -⟩ := hr'
    exact Builds.emit_bind (fun fs' gs' hE ws => by simp [runI, hread fs' gs' fg' hK.1 hK.2.1 hE, pure, Except.pure])
      hK

/-! ### A spine given its later relations (`argB`): `arg`, a call with arguments -/

theorem _root_.Rel.Lang.Tm.args_append {A B : Obj} (f : Tm A B) (xs : List Res) (x : Res) :
    f.args (xs ++ [x]) = .arg (f.args xs) x.2.2 := by simp [Tm.args, List.foldl_append]

theorem _root_.Rel.Lang.Tm.slotsOk_args {Γ : Slots} {A B : Obj} (f : Tm A B) (xs : List Res) :
    (f.args xs).SlotsOk Γ ↔ f.SlotsOk Γ ∧ ∀ x ∈ xs, x.2.2.SlotsOk Γ := by
  induction xs generalizing f with
  | nil => simp [Tm.args]
  | cons x xs ih => rw [show f.args (x :: xs) = (Tm.arg f x.2.2).args xs from rfl, ih]; simp [Tm.SlotsOk, and_assoc]

theorem _root_.Rel.Lang.Tm.size_args {A B : Obj} (f : Tm A B) (xs : List Res) :
    f.size ≤ (f.args xs).size ∧ ∀ x ∈ xs, x.2.2.size < (f.args xs).size := by
  induction xs generalizing f with
  | nil => simp [Tm.args]
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (Tm.arg f x.2.2)
    rw [show f.args (x :: xs) = (Tm.arg f x.2.2).args xs from rfl]
    simp only [Tm.size] at h1
    exact ⟨by omega, fun y hy => (List.mem_cons.1 hy).elim (fun e => by subst e; omega) (h2 y)⟩

theorem _root_.Rel.Lang.Tm.argDen_args (ρ : Rel.Lang.Val) {A B : Obj} (f : Tm A B) (xs : List Res)
    (ys : List Rel.Lang.Sem) :
    (f.args xs).argDen ρ ys = f.argDen ρ (xs.map (fun x => ⟨_, _, x.2.2.den ρ⟩) ++ ys) := by
  induction xs generalizing f ys with
  | nil => rfl
  | cons x xs ih => exact (ih (.arg f x.2.2) ys).trans (by simp [Tm.argDen])

theorem _root_.Rel.Lang.Tm.den_args (ρ : Rel.Lang.Val) {A B : Obj} (f : Tm A B) {xs : List Res} (h : xs ≠ []) :
    (f.args xs).den ρ = f.argDen ρ (xs.map fun x => ⟨_, _, x.2.2.den ρ⟩) := by
  obtain ⟨ys, x, rfl⟩ := (List.eq_nil_or_concat xs).resolve_left h
  rw [List.concat_eq_append, Tm.args_append, Tm.den, Tm.argDen_args]; simp

theorem argB_args (σ : Vars) (D : Dom) {A B : Obj} (f : Tm A B) (xs ys : List Res) :
    argB σ D A B (f.args xs) ys = argB σ D A B f (xs ++ ys) := by
  induction xs generalizing f ys with
  | nil => rfl
  | cons x xs ih => exact (ih _ ys).trans (argB.eq_1 ..)

theorem spineOk_args (σ : Vars) (s : Shape) {A B : Obj} (f : Tm A B) (xs : List Res)
    (ys : List (Res × (Shape → Prop))) :
    SpineOk σ ω s (f.args xs) ys = SpineOk σ ω s f (xs.map (fun x => (x, fun s' => PlanOk σ ω s' x.2.2)) ++ ys) := by
  induction xs generalizing f ys with
  | nil => rfl
  | cons x xs ih => exact (ih _ ys).trans (by rw [SpineOk]; rfl)

theorem planOk_args (σ : Vars) (s : Shape) {A B : Obj} (f : Tm A B) {xs : List Res} (h : xs ≠ []) :
    PlanOk σ ω s (f.args xs) = SpineOk σ ω s f (xs.map fun x => (x, fun s' => PlanOk σ ω s' x.2.2)) := by
  obtain ⟨ys, x, rfl⟩ := (List.eq_nil_or_concat xs).resolve_left h
  rw [List.concat_eq_append, Tm.args_append, PlanOk, spineOk_args]; simp

/-- `argB`'s first arm: an `arg` hands its relation to the spine. -/
theorem argSound_arg {A B C E : Obj} {f : Tm A B} {x : Tm C E} {xs : List Res} (h : ArgSound f (⟨C, E, x⟩ :: xs)) :
    ArgSound (.arg f x) xs := by
  simp only [ArgSound, argB.eq_1]; exact h

/-- A row, an `arg` or a call is its spine given no relation, wrapped in `tabB`'s `funT` (`funTab0C_builds`). -/
theorem nodeSound_of_arg {A B : Obj} {t : Tm A B} (hn : ∀ σ D, nodeB σ D t = argB σ D A B t [])
    (h : ArgSound t []) : NodeSound t := by
  obtain ⟨gt, T, bT⟩ := h
  refine ⟨fun Γ hso σ hg => ⟨fun D => ?_, fun m D => ?_⟩, T, fun Γ hso σ ω ρ θ R0 hg hσ => ?_⟩
  · rw [hn]; exact (gt Γ hso σ hg).1 D
  · rw [hn]; exact (gt Γ hso σ hg).2 m D
  intro K hok hA hB hK U hU
  obtain ⟨wU, rU, bU⟩ := bT Γ hso σ ω ρ θ R0 hg hσ hok hA hB hK U hU
  refine ⟨wU, rU, fun {D rs fg kk out} hR0 hDK hfo hI hkk => ?_⟩
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D t >>= kk) rs out
  rw [tabB]
  exact funTab0C_builds hfo (fun _ => by rw [hn]; exact (gt Γ hso σ hg).1 D)
    (by rw [hn]; exact (gt Γ hso σ hg).2 _ D) (fun kt ot hk => by
      rw [hn]; exact bU hR0 hDK hfo hI fun fg2 W ys _ _ _ hwk hwv hW => ⟨fg2, hk fg2 W _ get_app hwk hwv hW⟩) hkk

/-- A spine whose `argB` always throws (no row and no call under its `arg`s) claims nothing. -/
theorem argSound_throw {A B : Obj} {f : Tm A B} {xs : List Res}
    (h : ∀ σ D st, ∃ e, (argB σ D A B f xs).run st = .error e) : ArgSound f xs := by
  refine ⟨fun Γ _ σ _ => ⟨fun D s x s' hr => ?_, fun m D is n fs gs pre x s' _ hr => ?_⟩,
    fun _ _ _ => .error "no row and no call", ?_⟩
  · obtain ⟨e, he⟩ := h σ D s; rw [he] at hr; cases hr
  · obtain ⟨e, he⟩ := h σ D _; rw [he] at hr; cases hr
  · intro Γ _ σ _ ρ θ R0 _ _ K _ _ _ _ X e; cases e

/-- One binding of `argB`'s `mapM`, the `attach` dropped. -/
def argEntry (σ : Vars) : Nat × Res → Bld (Nat × Bool × ((A B : Obj) → Dom → Bld TabB))
  | (k, ⟨C, E, x⟩) => if x.dem σ.dem [] then pure (k, true, argAt C E (tabB σ · x)) else
      tryCatchThe BErr (do let t ← tabB σ {} x; pure (k, false, argAt C E fun _ => pure t)) fun e =>
        if e.lazy then pure (k, false, argAt C E (tabB σ · x)) else throwThe BErr e

/-- `argB` of a call: its arguments bound by `argEntry`, then its body under them alone (a shared call given no
    relation is `shareB`'s, elsewhere). -/
theorem argB_call (σ : Vars) (D : Dom) {A B : Obj} (ks : List Nat) (c : Lean.Name) (cv : Option Lean.Name)
    (os : List Obj) (b : Tm A B) {xs : List Res} (hs : xs = [] → (ks.isEmpty && c.slot?.isSome) = false) :
    argB σ D A B (.call ks c cv os b) xs = (ks.zip xs).mapM (argEntry σ) >>= fun bs => tabB bs D b := by
  by_cases h : xs = [] ∧ ks = []
  · obtain ⟨rfl, rfl⟩ := h
    have := hs rfl
    cases hc : c.slot? with
    | none => rw [argB.eq_2, hc]; simp
    | some k => simp [hc] at this
  · rw [argB.eq_3 _ _ _ _ _ _ _ _ _ _ (fun h1 h2 => h ⟨h1, h2⟩),
      List.mapM_subtype (g := argEntry σ) (fun ⟨_, _, _, _⟩ _ => rfl), List.unattach_attach]

theorem tryCatch_run_ok {α : Type} {b : Bld α} {h : BErr → Bld α} {s : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {x : α} {s' : Array Instr × Nat × Array Fun × Array Fun × Pre} (hr : (tryCatchThe BErr b h).run s = .ok (x, s')) :
    b.run s = .ok (x, s') ∨ ∃ e, (h e).run s = .ok (x, s') := by
  have e : (tryCatchThe BErr b h).run s = tryCatchThe BErr (b.run s) fun e => (h e).run s := rfl
  rw [e] at hr
  cases hb' : b.run s with
  | ok p => rw [hb'] at hr; exact .inl hr
  | error err => rw [hb'] at hr; exact .inr ⟨err, hr⟩

theorem argEntry_bound {σ : Vars} {k : Nat} {C E : Obj} {x : Tm C E} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {e : Nat × Bool × ((A B : Obj) → Dom → Bld TabB)} (h : (argEntry σ (k, ⟨C, E, x⟩)).run st = .ok (e, st')) :
    ArgBound σ k x e := by
  simp only [argEntry] at h
  by_cases hd : x.dem σ.dem [] = true
  · rw [if_pos hd] at h; cases h; exact .inl (by rw [hd])
  · rw [if_neg hd] at h
    have hd' : x.dem σ.dem [] = false := by simpa using hd
    rcases tryCatch_run_ok h with h | ⟨err, h⟩
    · rw [StateT.run_bind] at h
      obtain ⟨⟨t, s1⟩, -, h⟩ := bind_ok h
      cases h; exact .inr ⟨hd', t, rfl⟩
    · split at h
      · cases h; exact .inl (by rw [hd'])
      · cases h

theorem argsBound_run {σ : Vars} : ∀ {ks : List Nat} {xs : List Res} {st st' : Array Instr × Nat × Array Fun × Array Fun × Pre}
    {bs : Vars}, ((ks.zip xs).mapM (argEntry σ)).run st = .ok (bs, st') → ArgsBound σ ks xs bs
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by
    simp only [List.zip_nil_left, List.zip_nil_right, List.mapM_nil] at h; cases h; rfl
  | k :: ks, ⟨C, E, x⟩ :: xs, st, st', bs, h => by
    rw [List.zip_cons_cons, List.mapM_cons, StateT.run_bind] at h
    obtain ⟨⟨e, s1⟩, h1, h⟩ := bind_ok h
    rw [StateT.run_bind] at h
    obtain ⟨⟨es, s2⟩, h2, h⟩ := bind_ok h
    cases h
    exact ⟨argEntry_bound h1, argsBound_run h2⟩

/-- A call body's demand bits are its arguments' (`Dem.args`), whichever binding `argB` answered. -/
theorem ArgsBound.dem {σ : Vars} : ∀ {ks : List Nat} {xs : List Res} {bs : Vars}, ArgsBound σ ks xs bs →
    Vars.dem bs = Dem.args ks (xs.map fun x => x.2.2.dem σ.dem [])
  | [], _, bs, h | _ :: _, [], bs, h => by
    have h' : bs = [] := h
    subst h'; funext j; simp [Vars.dem, Dem.args]
  | _ :: _, _ :: _, [], h => h.elim
  | k :: ks, ⟨C, E, x⟩ :: xs, ⟨e1, e2, e3⟩ :: bs, ⟨he, hb⟩ => by
    have ih := ArgsBound.dem hb
    have he1 : e1 = k ∧ e2 = x.dem σ.dem [] := by rcases he with h | ⟨hd, t, h⟩ <;> cases h <;> simp [*]
    obtain ⟨rfl, rfl⟩ := he1
    funext j
    by_cases hj : j = e1
    · subst hj; simp [Vars.dem, Dem.args, List.lookup]
    · have := congrFun ih j
      simp only [Vars.dem, Dem.args] at this
      have hb : (j == e1) = false := by simpa using hj
      simp [Vars.dem, Dem.args, List.lookup, hb, this]

/-- An argument's binding at objects not its own is `zeroB`, which grows and is typed. -/
theorem argAt_grows {Γ : Slots} {C E : Obj} {b : Dom → Bld TabB} (hb : ∀ D, Grows (Slots.Ok Γ) (b D))
    (ht : ∀ m D, Typed m (fun _ => True) (b D)) (A B : Obj) :
    (∀ D, Grows (Slots.Ok Γ) (argAt C E b A B D)) ∧ ∀ m D, Typed m (fun _ => True) (argAt C E b A B D) := by
  by_cases h : C = A ∧ E = B
  · have e : ∀ D, argAt C E b A B D = b D := fun D => if_pos h
    exact ⟨fun D => e D ▸ hb D, fun m D => e D ▸ ht m D⟩
  · have e : ∀ D, argAt C E b A B D = zeroB A B := fun D => if_neg h
    exact ⟨fun D => e D ▸ Grows.zeroB A B, fun m D => e D ▸ (Typed.zeroB A B).mono fun _ _ => trivial⟩

theorem VarsGrow.cons {Γ : Slots} {σ : Vars} {k : Nat} {d : Bool} {b : (A B : Obj) → Dom → Bld TabB}
    (hG : VarsGrow Γ σ) (hb : ∀ A B, (∀ D, Grows (Slots.Ok Γ) (b A B D)) ∧ ∀ m D, Typed m (fun _ => True) (b A B D)) :
    VarsGrow Γ ((k, d, b) :: σ) := by
  intro j d' b' hl A B
  by_cases hj : j = k
  · subst hj
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl; exact hb A B
  · have hl' : σ.lookup j = some (d', b') := by simpa [List.lookup, show (j == k) = false by simpa using hj] using hl
    exact hG j d' b' hl' A B

/-- A term's table grows and is typed where its node is (`tabB`'s `funT`). -/
theorem NodeSound.grows {Γ : Slots} {σ : Vars} {C E : Obj} {x : Tm C E} (hx : NodeSound x) (hs : x.SlotsOk Γ)
    (hg : VarsGrow Γ σ) : (∀ D, Grows (Slots.Ok Γ) (tabB σ D x)) ∧ ∀ m D, Typed m (fun _ => True) (tabB σ D x) :=
  ⟨fun D => by rw [Plan.tabB]; exact Grows.funT fun _ => (hx.1 Γ hs σ hg).1 D,
    fun m D => Typed.tabB ((hx.1 Γ hs σ hg).2 m D)⟩

theorem VarsGrow.args {Γ : Slots} {σ : Vars} (hg : VarsGrow Γ σ) :
    ∀ {ks : List Nat} {xs : List Res} {bs : Vars}, (∀ x ∈ xs, NodeSound x.2.2) → (∀ x ∈ xs, x.2.2.SlotsOk Γ) →
    ArgsBound σ ks xs bs → VarsGrow Γ bs
  | [], _, bs, _, _, h | _ :: _, [], bs, _, _, h => by
    have h' : bs = [] := h
    subst h'; intro k _ _ hk; simp at hk
  | _ :: _, _ :: _, [], _, _, h => h.elim
  | k :: ks, ⟨C, E, x⟩ :: xs, e :: bs, hx, hs, ⟨he, hb⟩ => by
    have ih := VarsGrow.args hg (fun y hy => hx y (.tail _ hy)) (fun y hy => hs y (.tail _ hy)) hb
    obtain ⟨g1, t1⟩ := (hx _ (.head _)).grows (hs _ (.head _)) hg
    rcases he with rfl | ⟨-, t, rfl⟩
    · exact ih.cons (argAt_grows g1 t1)
    · exact ih.cons (argAt_grows (fun _ => Grows.pure t) fun _ _ => Typed.pure trivial)

theorem argsB_grows {Γ : Slots} {σ : Vars} (hg : VarsGrow Γ σ) : ∀ {ks : List Nat} {xs : List Res},
    (∀ x ∈ xs, NodeSound x.2.2) → (∀ x ∈ xs, x.2.2.SlotsOk Γ) →
    Grows (Slots.Ok Γ) ((ks.zip xs).mapM (argEntry σ)) ∧ ∀ m, Typed m (fun _ => True) ((ks.zip xs).mapM (argEntry σ))
  | [], _, _, _ | _ :: _, [], _, _ => by simp only [List.zip_nil_left, List.zip_nil_right, List.mapM_nil];
                                         exact ⟨Grows.pure _, fun _ => Typed.pure trivial⟩
  | k :: ks, ⟨C, E, x⟩ :: xs, hx, hs => by
    obtain ⟨gr, tr⟩ := argsB_grows hg (ks := ks) (fun y hy => hx y (.tail _ hy)) (fun y hy => hs y (.tail _ hy))
    obtain ⟨g1, t1⟩ := (hx _ (.head _)).grows (hs _ (.head _)) hg
    have hE : Grows (Slots.Ok Γ) (argEntry σ (k, ⟨C, E, x⟩)) ∧ ∀ m, Typed m (fun _ => True) (argEntry σ (k, ⟨C, E, x⟩)) := by
      simp only [argEntry]
      split
      · exact ⟨Grows.pure _, fun _ => Typed.pure trivial⟩
      · refine ⟨Grows.tryCatch ((g1 {}).bind fun _ => Grows.pure _) fun e => ?_,
          fun m => Typed.tryCatch ((t1 m {}).bind fun _ _ => Typed.pure trivial) fun e => ?_⟩
        · split
          · exact Grows.pure _
          · exact Grows.throw _
        · split
          · exact Typed.pure trivial
          · exact Typed.throw _
    rw [List.zip_cons_cons, List.mapM_cons]
    exact ⟨hE.1.bind fun _ => gr.bind fun _ => Grows.pure _,
      fun m => (hE.2 m).bind fun _ _ => (tr m).bind fun _ _ => Typed.pure trivial⟩

/-- A variable bound to `zeroB` (an argument read at objects not its own) builds `Tab.zero`, of meaning `𝟘`. -/
theorem bldSound_zeroB {Γ : Slots} {A B : Obj} {R0 : Array Val} {ok : Shape → Prop} {ρ : Rel.Lang.Val} :
    BldSound Γ R0 ok (fun _ => zeroB A B) ((Tm.zero : Tm A B).den ρ) (fun _ => Tab.zero) := by
  intro K _ ⟨cA, hcA⟩ ⟨cB, hcB⟩ _ Z hZ
  exact ⟨Tab.zero_wf hZ, fun x y _ _ _ => Tab.zero_holds hZ x y, fun {D rs fg kk out} _ _ hfo _ hkk =>
    zeroB_builds hZ hcA hcB fun U ys hk1 hk2 hU => hkk fg U ys ⟨#[], by simp⟩ (GExt.refl _) hfo hk1 hk2 hU⟩

/-- A variable bound to a table `W` built before, holding `X`, answers `W` in every context. -/
theorem bldSound_pure {Γ : Slots} {R : Array Val} {ok : Shape → Prop} {C E : Obj} {W : TabB} {X : Tab C E}
    (wX : X.WF) (hk : ColsOf C W.key) (hv : ColsOf E W.val) (hX : TabHolds W X R) :
    BldSound Γ R ok (fun _ => pure W) (rep X) (fun _ => .ok X) := by
  intro K _ _ _ _ Y hY
  cases hY
  refine ⟨wX, fun x y _ _ _ => Iff.rfl, fun {D rs' fg kk out} hR' _ hfo _ hkk => ?_⟩
  rw [pure_bind]
  obtain ⟨fg', hB⟩ := hkk fg W #[] ⟨#[], by simp⟩ (GExt.refl _) hfo hk hv
    (by rw [Array.append_empty]; exact mapM_extends hR' hX)
  exact ⟨fg', by rw [Array.append_empty] at hB; exact hB⟩

/-- `argAt` of a builder sound where `ok` is sound at every objects, of `Val.bind`'s meaning and `Tabs.bindT`'s table,
    at other objects (`zeroB`) at every shape. -/
theorem bldSound_argAt {Γ : Slots} {R : Array Val} {ρ : Rel.Lang.Val} {θ : Tabs} {k : Nat} {C E : Obj}
    {ok : Shape → Prop} {b : Dom → Bld TabB} {X : Core.Rel C.El E.El} {T : Known C E → Except String (Tab C E)}
    (hb : BldSound Γ R ok b X T) (A B : Obj) :
    BldSound Γ R (fun s => if C = A ∧ E = B then ok s else True) (argAt C E b A B) (ρ.bind k X k A B)
      (θ.bindT k T k A B) := by
  by_cases h : C = A ∧ E = B
  · obtain ⟨rfl, rfl⟩ := h
    have e1 : argAt C E b C E = b := funext fun D => if_pos ⟨rfl, rfl⟩
    have e2 : ρ.bind k X k C E = X := by unfold Rel.Lang.Val.bind; rw [if_pos rfl, dif_pos ⟨rfl, rfl⟩]
    have e3 : θ.bindT k T k C E = T := funext fun K => by unfold Tabs.bindT; rw [if_pos rfl, dif_pos ⟨rfl, rfl⟩]
    rw [e1, e2, e3, show (fun s => if C = C ∧ E = E then ok s else True) = ok from funext fun _ => if_pos ⟨rfl, rfl⟩]
    exact hb
  · have e1 : argAt C E b A B = fun _ => zeroB A B := funext fun D => if_neg h
    have e2 : ρ.bind k X k A B = (Tm.zero : Tm A B).den ρ := by
      unfold Rel.Lang.Val.bind; rw [if_pos rfl, dif_neg h]; rfl
    have e3 : θ.bindT k T k A B = fun _ => Tab.zero := funext fun K => by
      unfold Tabs.bindT; rw [if_pos rfl, dif_neg h]
    rw [e1, e2, e3]; exact bldSound_zeroB (ok := fun s => if C = A ∧ E = B then ok s else True)

theorem VarsSound.cons {Γ : Slots} {σ : Vars} {ρ : Rel.Lang.Val} {θ : Tabs} {R : Array Val} {k : Nat} {d : Bool}
    {b : Dom → Bld TabB} {C E : Obj} {X : Core.Rel C.El E.El} {T : Known C E → Except String (Tab C E)}
    {ok : Shape → Prop} (h : VarsSound Γ σ ω ρ θ R)
    (hb : BldSound Γ R ok b X T) :
    VarsSound Γ ((k, d, argAt C E b) :: σ) (ω.bind k fun A B s => if C = A ∧ E = B then ok s else True) (ρ.bind k X)
      (θ.bindT k T) R := by
  intro j d' b' hl A B
  by_cases hj : j = k
  · subst hj
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    rw [show ω.bind j (fun A B s => if C = A ∧ E = B then ok s else True) j = fun A B s => if C = A ∧ E = B then ok s else True from
      if_pos rfl]
    exact bldSound_argAt (@hb) A B
  · have hl' : σ.lookup j = some (d', b') := by simpa [List.lookup, show (j == k) = false by simpa using hj] using hl
    have e : θ.bindT k T j A B = θ j A B := funext fun K => by simp [Tabs.bindT, hj]
    rw [Rel.Lang.Val.bind_ne hj, e, show ω.bind k (fun A B s => if C = A ∧ E = B then ok s else True) j = ω j from if_neg hj]; exact h j d' b' hl' A B

/-- **The arguments `xs` at `ks` bind sound variables**, `θ'` their tables: some binding `argB` may answer is
    `VarsSound` above `R0`, and `argEntry`'s `mapM` builds, from every state, one its continuation is run on. -/
def ArgsOk (Γ : Slots) (σ : Vars) (ρ : Rel.Lang.Val) (R0 : Array Val) (ks : List Nat) (xs : List Res) (θ' : Tabs)
    (ω' : Uses) :
    Prop :=
  (∃ bs R, Extends R0 R ∧ ArgsBound σ ks xs bs ∧
    VarsSound Γ bs ω' (Rel.Lang.Val.args ks (xs.map fun x => ⟨_, _, x.2.2.den ρ⟩)) θ' R) ∧
  ∀ {rs : Array Val} {fg : Array Fun × Array Fun} {cont : Vars → Bld (Array Nat)} {out : Array Val},
    Extends R0 rs → Ordered fg.1 → Slots.Ok Γ fg →
    (∀ (fg2 : Array Fun × Array Fun) (ys : Array Val) (bs : Vars), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ArgsBound σ ks xs bs →
      VarsSound Γ bs ω' (Rel.Lang.Val.args ks (xs.map fun x => ⟨_, _, x.2.2.den ρ⟩)) θ' (rs ++ ys) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (cont bs) (rs ++ ys) out) →
    ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' ((ks.zip xs).mapM (argEntry σ) >>= cont) rs out

theorem ArgsOk.nil {Γ : Slots} {σ : Vars} {ρ : Rel.Lang.Val} {R0 : Array Val} {ks : List Nat} {xs : List Res}
    (θ' : Tabs) (ω' : Uses) (h : ks = [] ∨ xs = []) : ArgsOk Γ σ ρ R0 ks xs θ' ω' := by
  have hz : ks.zip xs = [] := by rcases h with rfl | rfl <;> simp
  have hb : ArgsBound σ ks xs [] := by
    rcases h with rfl | rfl
    · rfl
    · cases ks <;> rfl
  have hv : ∀ R, VarsSound Γ [] ω' (Rel.Lang.Val.args ks (xs.map fun x => ⟨_, _, x.2.2.den ρ⟩)) θ' R :=
    fun _ _ _ _ hk => by simp at hk
  refine ⟨⟨[], R0, fun h => h, hb, hv R0⟩, fun {rs fg cont out} _ hfo _ hk => ?_⟩
  rw [hz, List.mapM_nil, pure_bind]
  obtain ⟨fg', hB⟩ := hk fg #[] [] ⟨#[], by simp⟩ (GExt.refl _) hfo hb (hv _)
  exact ⟨fg', by simpa using hB⟩

/-- **`VarsSound` of the environment `argB` builds** (`VarsSound.loop` for a list of lazy or forced tables): the
    tables `TA` of the arguments, fixed before the slot table and the registers, a forced one's at `{}`. -/
theorem VarsSound.args : ∀ (xs : List Res), (∀ x ∈ xs, NodeSound x.2.2) →
    ∃ TA : List Nat → Dem → Tabs → Except String Tabs, ∀ ks Γ, (∀ x ∈ xs, x.2.2.SlotsOk Γ) →
    ∀ σ ω ρ θ R0, VarsGrow Γ σ → VarsSound Γ σ ω ρ θ R0 →
    (∀ p ∈ ks.zip xs, p.2.2.2.dem σ.dem [] = false →
      PlanOk σ ω .none p.2.2.2 ∧ (∃ c, ColsOf p.2.1 c) ∧ ∃ c, ColsOf p.2.2.1 c) →
    ∀ θ', TA ks σ.dem θ = .ok θ' → ArgsOk Γ σ ρ R0 ks xs θ'
      (Uses.args σ.dem ks (xs.map fun x => (x, fun s' => PlanOk σ ω s' x.2.2)))
  | [], _ => ⟨fun _ _ _ => .ok fun j _ _ _ => .error s!"variable {j}: no argument",
      fun _ _ _ _ _ _ _ _ _ _ _ θ' _ => ArgsOk.nil θ' _ (.inr rfl)⟩
  | ⟨C, E, x⟩ :: xs, hx => by
    obtain ⟨-, Tx, bx⟩ := hx _ (.head _)
    obtain ⟨TA, hTA⟩ := VarsSound.args xs fun y hy => hx y (.tail _ hy)
    refine ⟨fun ks dem θ => match ks with
      | [] => .ok fun j _ _ _ => .error s!"variable {j}: no argument"
      | k :: ks => do
        let θr ← TA ks dem θ
        if x.dem dem [] then pure (θr.bindT k (Tx dem θ)) else do
          let X ← Tx dem θ {}
          pure (θr.bindT k fun _ => .ok X), ?_⟩
    intro ks Γ hs σ ω ρ θ R0 hg hσ hF θ' hθ
    cases ks with
    | nil => exact ArgsOk.nil θ' _ (.inl rfl)
    | cons k ks =>
    simp only at hθ
    obtain ⟨θr, hθr, hθ⟩ := bind_ok hθ
    obtain ⟨⟨bs, R, hR, hab, hvs⟩, cps⟩ := hTA ks Γ (fun y hy => hs y (.tail _ hy)) σ ω ρ θ R0 hg hσ
      (fun p hp => hF p (by rw [List.zip_cons_cons]; exact .tail _ hp))
      θr hθr
    have bxs : BldSound Γ R0 (PlanOk σ ω · x) (fun D => tabB σ D x) (x.den ρ) (Tx σ.dem θ) :=
      bx Γ (hs _ (.head _)) σ ω ρ θ R0 hg hσ
    have hm : (k, (⟨C, E, x⟩ : Res)) ∈ (k :: ks).zip (⟨C, E, x⟩ :: xs) := by rw [List.zip_cons_cons]; exact .head _
    by_cases hd : x.dem σ.dem [] = true
    · rw [if_pos hd] at hθ
      cases hθ
      have hlz : BldSound Γ R0 (fun s => x.dem σ.dem [] = true → PlanOk σ ω s x) (tabB σ · x) (x.den ρ) (Tx σ.dem θ) :=
        fun hok => bxs (hok hd)
      have hent : ArgBound σ k x (k, true, argAt C E (tabB σ · x)) := .inl (by rw [hd])
      refine ⟨⟨(k, true, argAt C E (tabB σ · x)) :: bs, R, hR, ⟨hent, hab⟩, by
          have h : BldSound Γ R (fun s => x.dem σ.dem [] = true → PlanOk σ ω s x) (tabB σ · x) (x.den ρ) (Tx σ.dem θ) :=
            BldSound.mono hR @hlz
          exact hvs.cons @h⟩,
        fun {rs fg cont out} hR0 hfo hI hk => ?_⟩
      rw [List.zip_cons_cons, List.mapM_cons]
      simp only [bind_assoc, pure_bind, argEntry, if_pos hd]
      exact cps hR0 hfo hI fun fg2 ys bs he hG ho hab hvs =>
        hk fg2 ys ((k, true, argAt C E (tabB σ · x)) :: bs) he hG ho ⟨hent, hab⟩
        (by
          have h : BldSound Γ (rs ++ ys) (fun s => x.dem σ.dem [] = true → PlanOk σ ω s x) (tabB σ · x) (x.den ρ)
              (Tx σ.dem θ) := BldSound.mono (fun h => get_app (hR0 h)) @hlz
          exact hvs.cons @h)
    · have hd' : x.dem σ.dem [] = false := by simpa using hd
      rw [if_neg hd] at hθ
      obtain ⟨X, hX, hθ⟩ := bind_ok hθ
      cases hθ
      obtain ⟨hok, hC, hE⟩ := hF _ hm hd'
      obtain ⟨wX, hrep, bX⟩ := bldSound_top bxs hok hC hE hX
      obtain ⟨W, hwk, hwv, hW⟩ := TabHolds.exists X R hC hE
      refine ⟨⟨(k, false, argAt C E fun _ => pure W) :: bs, R ++ (tabVals X).toArray, fun h => get_app (hR h), ⟨.inr ⟨hd', W, rfl⟩, hab⟩,
        by
          have h : BldSound Γ (R ++ (tabVals X).toArray) (fun s => x.dem σ.dem [] = true → PlanOk σ ω s x)
              (fun _ => pure W) (x.den ρ) (fun _ => .ok X) := by rw [← hrep]; exact @bldSound_pure _ _ _ _ _ _ _ wX hwk hwv hW
          exact (hvs.mono get_app).cons @h⟩,
        fun {rs fg cont out} hR0 hfo hI hk => ?_⟩
      rw [List.zip_cons_cons, List.mapM_cons]
      simp only [bind_assoc, pure_bind, argEntry, if_neg hd]
      obtain ⟨fg', hB⟩ := bX (rs := rs) (fg := fg) (out := out) (kk := fun t => (ks.zip xs).mapM (argEntry σ) >>= fun es =>
        cont ((k, false, argAt C E fun _ => pure t) :: es)) hR0 hfo hI fun fg2 W' ys he hG ho hk1 hk2 hW' => by
        obtain ⟨e1, h1⟩ := he
        refine cps (out := out) (fun h => get_app (hR0 h)) ho (hG.2.2 hI) fun fg3 ys2 bs he2 hG2 ho2 hab2 hvs2 => ?_
        obtain ⟨e2, h2⟩ := he2
        have := hk fg3 (ys ++ ys2) ((k, false, argAt C E fun _ => pure W') :: bs) ⟨e1 ++ e2, by rw [h2, h1, Array.append_assoc]⟩ (hG.trans hG2) ho2
          ⟨.inr ⟨hd', W', rfl⟩, hab2⟩ (by
            rw [← Array.append_assoc]
            have h : BldSound Γ (rs ++ ys ++ ys2) (fun s => x.dem σ.dem [] = true → PlanOk σ ω s x)
                (fun _ => pure W') (x.den ρ) (fun _ => .ok X) := by
              rw [← hrep]; exact @bldSound_pure _ _ _ _ _ _ _ wX hk1 hk2 (mapM_extends get_app hW')
            exact hvs2.cons @h)
        rw [← Array.append_assoc] at this
        exact this
      exact ⟨fg', Builds.tryCatch (by simpa only [bind_assoc, pure_bind] using hB)⟩

/-- `PlanOk` of a call given the relations `xs`: `SpineOk`'s call arm, or (no relation) the call arm's body. -/
theorem planOk_call {σ : Vars} {s : Shape} {A B : Obj} {ks : List Nat} {c : Lean.Name} {cv : Option Lean.Name}
    {os : List Obj} {b : Tm A B} {xs : List Res} (hs : xs = [] → (ks.isEmpty && c.slot?.isSome) = false)
    (h : PlanOk σ ω s ((Tm.call ks c cv os b).args xs)) :
    (∀ p ∈ ks.zip xs, p.2.2.2.dem σ.dem [] = false →
      PlanOk σ ω .none p.2.2.2 ∧ (∃ c, ColsOf p.2.1 c) ∧ ∃ c, ColsOf p.2.2.1 c) ∧
    ∀ bs, ArgsBound σ ks xs bs →
      PlanOk bs (Uses.args σ.dem ks (xs.map fun x => (x, fun s' => PlanOk σ ω s' x.2.2))) s b := by
  by_cases hxs : xs = []
  · subst hxs
    have h' : PlanOk [] (fun _ _ _ _ => True) s b := by
      rw [show (Tm.call ks c cv os b).args [] = .call ks c cv os b from rfl, PlanOk, hs rfl] at h; simpa using h
    refine ⟨by simp, fun bs hb => ?_⟩
    have : bs = [] := by cases ks <;> exact hb
    subst this
    rw [show Uses.args σ.dem ks (([] : List Res).map fun x => (x, fun s' => PlanOk σ ω s' x.2.2)) = fun _ _ _ _ => True by
      cases ks <;> simp [Uses.args]]
    exact h'
  · rw [planOk_args σ s _ hxs, SpineOk] at h
    obtain ⟨h1, h3⟩ := h
    have hz : ∀ p ∈ ks.zip xs, (p.1, (p.2, fun s' => PlanOk σ ω s' p.2.2.2)) ∈
        ks.zip (xs.map fun x => (x, fun s' => PlanOk σ ω s' x.2.2)) := fun p hp => by
      rw [List.zip_map_right]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    have e : ∀ l : List Res, (l.map fun x => (x, fun s' => PlanOk σ ω s' x.2.2)).map (·.1) = l :=
      fun l => by induction l <;> simp_all
    exact ⟨fun p hp hd => h1 _ (hz p hp) hd, fun bs hb => h3 bs (by rw [e]; exact hb)⟩

/-- **A call given the relations `xs`**: its arguments bound by `argB` (`VarsSound.args`), its body under them alone,
    of meaning `b.den (Val.args ks ·)` (a shared call given none is `shareB`'s, elsewhere). -/
theorem argSound_call {A B : Obj} (ks : List Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj)
    (b : Tm A B) (xs : List Res) (ib : NodeSound b) (hx : ∀ x ∈ xs, NodeSound x.2.2)
    (hs : xs = [] → (ks.isEmpty && c.slot?.isSome) = false) : ArgSound (.call ks c cv os b) xs := by
  obtain ⟨gb, Tb, bTb⟩ := ib
  obtain ⟨TA, hTA⟩ := VarsSound.args xs hx
  have hso : ∀ Γ, ((Tm.call ks c cv os b).args xs).SlotsOk Γ → b.SlotsOk Γ ∧ ∀ x ∈ xs, x.2.2.SlotsOk Γ :=
    fun Γ h => let h' := (Tm.slotsOk_args _ xs).1 h; ⟨h'.1.2, h'.2⟩
  refine ⟨fun Γ h σ hg => ⟨fun D => ?_, fun m D => ?_⟩,
    fun dem θ K => do Tb (Dem.args ks (xs.map fun x => x.2.2.dem dem [])) (← TA ks dem θ) K, ?_⟩
  · obtain ⟨gr, -⟩ := argsB_grows hg (ks := ks) hx (hso Γ h).2
    rw [argB_call σ D ks c cv os b hs]
    intro s y s' hr
    rw [StateT.run_bind] at hr
    obtain ⟨⟨bs, s1⟩, h1, h2⟩ := bind_ok hr
    have hgb := VarsGrow.args hg hx (hso Γ h).2 (argsBound_run h1)
    exact (gr s bs s1 h1).trans (((NodeSound.grows ⟨gb, Tb, bTb⟩ (hso Γ h).1 hgb).1 D) s1 y s' h2)
  · obtain ⟨-, tr⟩ := argsB_grows hg (ks := ks) hx (hso Γ h).2
    rw [argB_call σ D ks c cv os b hs]
    have ht : Typed m (ArgsBound σ ks xs) ((ks.zip xs).mapM (argEntry σ)) := fun is n fs gs pre y s' hm hr =>
      let ⟨js, fa, e1, e2, e3, _, e5⟩ := tr m is n fs gs pre y s' hm hr
      ⟨js, fa, e1, e2, e3, argsBound_run hr, e5⟩
    exact ht.bind fun bs hab =>
      (NodeSound.grows ⟨gb, Tb, bTb⟩ (hso Γ h).1 (VarsGrow.args hg hx (hso Γ h).2 hab)).2 m D
  · intro Γ h σ ω ρ θ R0 hg hσ K hok hA hB hK U hU
    obtain ⟨θ', hθ, hU⟩ := bind_ok hU
    have hsb := hso Γ h
    have hP := planOk_call hs hok
    obtain ⟨⟨bs0, R1, -, hab0, hvs0⟩, cps⟩ := hTA ks Γ hsb.2 σ ω ρ θ R0 hg hσ hP.1 θ' hθ
    have hden : ((Tm.call ks c cv os b).args xs).den ρ =
        b.den (Rel.Lang.Val.args ks (xs.map fun x => ⟨_, _, x.2.2.den ρ⟩)) := by
      by_cases hxs : xs = []
      · subst hxs; rfl
      · rw [Tm.den_args ρ _ hxs]; rfl
    obtain ⟨wU, rU, -⟩ := bTb Γ hsb.1 bs0 _ _ θ' R1 (VarsGrow.args hg hx hsb.2 hab0) hvs0 (hP.2 bs0 hab0) hA hB hK U
      (by rw [ArgsBound.dem hab0]; exact hU)
    refine ⟨wU, by rw [hden]; exact rU, fun {D rs fg kk out} hR0 hDK hfo hI hkk => ?_⟩
    show ∃ fg', Builds abiOf _ fg fg' (argB σ D A B (.call ks c cv os b) xs >>= kk) rs out
    rw [argB_call σ D ks c cv os b hs, bind_assoc]
    refine cps hR0 hfo hI fun fg2 ys bs he hG ho hab hvs => ?_
    obtain ⟨-, -, bB⟩ := bTb Γ hsb.1 bs _ _ θ' (rs ++ ys) (VarsGrow.args hg hx hsb.2 hab) hvs (hP.2 bs hab) hA hB hK U
      (by rw [ArgsBound.dem hab]; exact hU)
    refine bB (fun h => h) (DomHolds.mono get_app hDK) ho (hG.2.2 hI) fun fg3 W ys2 he2 hG2 ho2 hwk hwv hW => ?_
    obtain ⟨e1, h1⟩ := he
    obtain ⟨e2, h2⟩ := he2
    have := hkk fg3 W (ys ++ ys2) ⟨e1 ++ e2, by rw [h2, h1, Array.append_assoc]⟩ (hG.trans hG2) ho2 hwk hwv
      (by rw [← Array.append_assoc]; exact hW)
    rw [← Array.append_assoc] at this
    exact this

/-- **A shared call given no relation** (`shareB`): its table is its body's closed one (`bldSound_shareB`), under no
    variable, whatever the context. -/
theorem argSound_share {A B : Obj} (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (b : Tm A B) {k : Nat}
    (hc : c.slot? = some k) (ib : NodeSound b) : ArgSound (.call [] c cv os b) [] := by
  have hn : ∀ σ D, argB σ D A B (.call [] c cv os b) [] = shareB k A B (tabB [] D b) (tabB [] {} b) :=
    fun σ D => by rw [argB.eq_2, hc]
  have hso : ∀ Γ, (Tm.call [] c cv os b).SlotsOk Γ → Γ k = some ⟨A, B, b⟩ ∧ b.SlotsOk Γ :=
    fun Γ h => ⟨h.1 rfl k hc, h.2⟩
  have g0 : ∀ Γ, VarsGrow Γ [] := fun _ _ _ _ h => by simp at h
  obtain ⟨gb, Tb, bTb⟩ := ib
  refine ⟨fun Γ h σ _ => ⟨fun D => ?_, fun m D => ?_⟩, fun _ _ _ => Tb (Vars.dem []) (fun _ _ _ _ => .error "") {},
    fun Γ h σ ω ρ θ R0 _ _ K hok hA hB hK X e => ?_⟩
  · rw [hn]
    exact Grows.shareB (hso Γ h).1 ⟨gb, Tb, bTb⟩ (hso Γ h).2
      (by rw [tabB]; exact Grows.funT fun _ => (gb Γ (hso Γ h).2 [] (g0 Γ)).1 D)
  · rw [hn]
    exact Typed.shareB (Typed.tabB ((gb Γ (hso Γ h).2 [] (g0 Γ)).2 m D)) (Typed.tabB ((gb Γ (hso Γ h).2 [] (g0 Γ)).2 0 {}))
  · have hok' : PlanOk [] (fun _ _ _ _ => True) .none b := by
      rw [show (Tm.call [] c cv os b).args [] = .call [] c cv os b from rfl, PlanOk] at hok; simpa [hc] using hok
    obtain ⟨w, r, bld⟩ := bldSound_shareB (hso Γ h).1 ⟨gb, Tb, bTb⟩ (hso Γ h).2
      (bTb Γ (hso Γ h).2 [] (fun _ _ _ _ => True) (Rel.Lang.Val.args [] []) _ #[] (g0 Γ) fun _ _ _ h => by simp at h) hok' hA hB hK X e
    refine ⟨w, r, fun {D rs fg kk out} _ hDK hfo hI hkk => ?_⟩
    show ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (argB σ D A B (.call [] c cv os b) [] >>= kk) rs out
    rw [hn]
    exact bld (fun h => by simp at h) hDK hfo hI hkk

/-- A call of a shared slot with no arguments is sound if its body is sound. -/
theorem nodeSound_share {A B : Obj} (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (b : Tm A B) {k : Nat}
    (hc : c.slot? = some k) (ib : NodeSound b) : NodeSound (.call [] c cv os b) :=
  nodeSound_of_arg (fun σ D => by rw [nodeB]) (argSound_share c cv os b hc ib)

/-- The step child sees the current pair table's range when it runs on demand. -/
private def foldStepContext {A M V : Obj} (ds : Bool) (P : Tab A M) : Except String (Known M V) :=
  if ds then (fun d => { dom := some d }) <$> Vals.nub P.val else pure {}

private def foldStepTable {A M V : Obj} (ds : Bool) (TS : Known M V → Except String (Tab M V))
    (pair : Except String (Tab A M)) : Except String (Tab A V) := do
  let P ← pair
  let KS ← foldStepContext ds P
  P.compSel Tab.bitsMax (← TS KS)

/-- A successful round supplies the child result at its own context, including its build continuation. -/
private theorem foldStepComp_sound {Γ : Slots} {A M V : Obj} {S : Tm M V} {σ : Vars} {ρ : Rel.Lang.Val}
    {base : Array Val} {TS : Known M V → Except String (Tab M V)} {P : Tab A M} {Y : Tab A V}
    (bS : BldSound Γ base (PlanOk σ ω · S) (fun D => tabB σ D S) (S.den ρ) TS)
    (hok : PlanOk σ ω (S.dem σ.dem [], false, false) S) (hM : ∃ c, ColsOf M c) (hV : ∃ c, ColsOf V c)
    (hsel : CompSelSpec (Slots.Ok Γ) A M V (CompSelTot A M V) Tab.bitsMax)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (wP : P.WF)
    (hY : foldStepTable (S.dem σ.dem []) TS (.ok P) = .ok Y) :
    Y.WF ∧ (∀ a v, Y.Holds a v ↔ ∃ p, P.Holds a p ∧ S.den ρ p v) ∧
    ∀ {U : TabB} {rs out : Array Val} {fg : Array Fun × Array Fun} {kk : TabB → Bld (Array Nat)},
      Extends base rs → ColsOf A U.key → ColsOf M U.val → TabHolds U P rs → Ordered fg.1 → Slots.Ok Γ fg →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf V W.val →
        TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' (compTB U (tabB σ · S) (S.dem σ.dem []) >>= kk) rs out := by
  have hY' : (foldStepContext (S.dem σ.dem []) P >>= fun KS =>
      TS KS >>= fun X => P.compSel Tab.bitsMax X) = .ok Y := hY
  obtain ⟨KS, eKS, hY⟩ := GenK.bind_ok hY'
  obtain ⟨X, eX, hY⟩ := GenK.bind_ok hY
  have hbound : S.dem σ.dem [] = true → ∃ (n : _) (vs : Vals M n),
      Vals.nub P.val = .ok ⟨n, vs⟩ ∧ KS = { dom := some ⟨n, vs⟩ } := by
    intro hd
    simp only [foldStepContext, hd, if_true] at eKS
    obtain ⟨⟨n, vs⟩, hn, he⟩ := except_map_ok eKS
    exact ⟨n, vs, hn, he.symm⟩
  have hclosed : S.dem σ.dem [] = false → KS = {} := fun hd =>
    by simp [foldStepContext, hd] at eKS; exact (Except.ok.inj eKS).symm
  have hctx : KS.shape = (S.dem σ.dem [], false, false) ∧ KS.WF ∧
      (∀ a p, P.Holds a p → KS.den.1 p p) ∧ KS.ran = none ∧ KS.pairs = none := by
    cases hd : S.dem σ.dem [] with
    | true =>
      obtain ⟨n, vs, hn, rfl⟩ := hbound hd
      refine ⟨rfl, ⟨Vals.nub_wf hn wP.2, trivial, trivial⟩, ?_, rfl, rfl⟩
      rintro a p ⟨i, _, hi⟩
      obtain ⟨j, hj⟩ := (Vals.nub_rows hn wP.2 p).2 ⟨i, hi⟩
      exact ⟨j, hj.symm, hj.symm⟩
    | false =>
      obtain rfl := hclosed hd
      exact ⟨rfl, Known.wf_empty, fun _ _ _ => by simp [Rel.Known.den, Core.Rel.id], rfl, rfl⟩
  obtain ⟨eShape, wKS, hKS, hr, hp⟩ := hctx
  obtain ⟨wX, rX, bX⟩ := bS (eShape.symm ▸ hok) hM hV wKS X eX
  refine ⟨Tab.compSel_wf hY wP wX, fun a v => ?_, fun {U rs out fg kk} hbase hUk hUv hU hfo hIs hkk => ?_⟩
  · rw [Tab.compSel_holds hY wP wX]
    have h (p) (hp' : P.Holds a p) : X.Holds p v ↔ S.den ρ p v :=
      rX p v (hKS a p hp') (by simp [Rel.Known.den, hr, Core.Rel.id]) (by simp [Rel.Known.on, hp])
    exact ⟨fun ⟨p, hP, hX⟩ => ⟨p, hP, (h p hP).1 hX⟩, fun ⟨p, hP, hS⟩ => ⟨p, hP, (h p hP).2 hS⟩⟩
  · refine compTB_builds hsel h63 (D := fun d rs' => Extends base rs' ∧ DomHolds d KS rs')
      (fun ⟨he, hd⟩ ho hIs' hk => bX he hd ho hIs' hk) hUk hUv hU ?_ hY ⟨wP, wX, compSel_pre hY⟩ hfo hIs hkk
    cases hd : S.dem σ.dem []
    · obtain rfl := hclosed hd
      exact ⟨hbase, trivial, trivial, trivial⟩
    · obtain ⟨n, vs, hn, rfl⟩ := hbound hd
      exact ⟨n, vs, hn, fun k cs ys hc hs => ⟨fun h => get_app (hbase h),
        ⟨(mapM_get_cons hs).1, hc, (mapM_get_cons hs).2⟩, trivial, trivial⟩⟩

private theorem foldStep_pair_sound {Γ : Slots} {A L M V : Obj} {S : Tm (.prod L M) V} {σ : Vars}
    {ρ : Rel.Lang.Val} {base : Array Val} {TS : Known (.prod L M) V → Except String (Tab (.prod L M) V)}
    {P : Tab A L} {E : Tab A M} {Y : Tab A V}
    (bS : BldSound Γ base (PlanOk σ ω · S) (fun D => tabB σ D S) (S.den ρ) TS)
    (hok : PlanOk σ ω (S.dem σ.dem [], false, false) S) (hLM : ∃ c, ColsOf (.prod L M) c)
    (hV : ∃ c, ColsOf V c) (hsel : CompSelSpec (Slots.Ok Γ) A (.prod L M) V (CompSelTot A (.prod L M) V) Tab.bitsMax)
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (wP : P.WF) (wE : E.WF)
    (hY : foldStepTable (S.dem σ.dem []) TS (P.pair E) = .ok Y) :
    Y.WF ∧ (∀ a v, Y.Holds a v ↔ ∃ p e, P.Holds a p ∧ E.Holds a e ∧ S.den ρ (p, e) v) ∧
    ∀ {Q El : TabB} {rs out : Array Val} {fg : Array Fun × Array Fun} {kk : TabB → Bld (Array Nat)},
      Extends base rs → ColsOf A Q.key → ColsOf L Q.val → ColsOf A El.key → ColsOf M El.val →
      TabHolds Q P rs → TabHolds El E rs → Ordered fg.1 → Slots.Ok Γ fg →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
        GExt (Slots.Ok Γ) fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf V W.val →
        TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf (Slots.Ok Γ) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok Γ) fg fg' ((do compTB (← pairB A L M Q El) (tabB σ · S) (S.dem σ.dem [])) >>= kk) rs out := by
  obtain ⟨U, hU, hY'⟩ := GenK.bind_ok hY
  obtain ⟨wY, rY, bY⟩ := foldStepComp_sound bS hok hLM hV hsel h63 (Tab.pair_wf hU wP wE)
    (show foldStepTable (S.dem σ.dem []) TS (.ok U) = .ok Y from hY')
  refine ⟨wY, fun a v => (rY a v).trans ?_, fun {Q El rs out fg kk} hbase hQk hQv hEk hEv hQ hEl hfo hIs hkk => ?_⟩
  · exact ⟨fun ⟨⟨p, e⟩, h, hs⟩ => let ⟨hp, he⟩ := (Tab.pair_holds hU wP wE a (p, e)).1 h
        ⟨p, e, hp, he, hs⟩,
      fun ⟨p, e, hp, he, hs⟩ => ⟨(p, e), (Tab.pair_holds hU wP wE a (p, e)).2 ⟨hp, he⟩, hs⟩⟩
  · simp only [bind_assoc]
    refine pairB_builds hc h63 wP wE hQk hQv hEk hEv hQ hEl hU hfo ?_
    intro fg1 W ys he hf ho hWk hWv hW
    refine bY (fun h => get_app (hbase h)) hWk hWv hW ho (hf.2.2 hIs) ?_
    intro fg2 W' ys' he' hf' ho' hk hv hW'
    simpa only [Array.append_assoc] using hkk fg2 W' (ys ++ ys')
      (FExt.trans he he') (hf.trans hf') ho' hk hv (by simpa only [Array.append_assoc] using hW')

private theorem FoldBranchOk.runs {E V : Obj} {left : Bool} {step : TabB → TabB → Bld TabB}
    (hok : FoldBranchOk E V left step) (hg : ∀ R Q O, Grows I (foldElse (peelB E left) step R Q O))
    {R0 Q0 O0 : TabB} (hRk : ColsOf (.arr E) R0.key) (hRv : ColsOf (.arr E) R0.val)
    (hQk : ColsOf (.arr E) Q0.key) (hQv : ColsOf V Q0.val) (hOk : ColsOf (.arr E) O0.key)
    (hOv : ColsOf V O0.val) : FoldElseRuns I (peelB E left) step R0 Q0 O0 := by
  intro R Q O eRk eRv eQk eQv eOk eOv m fg hfo
  have cRk := ColsOf.shape _ hRk eRk
  have cRv := ColsOf.shape _ hRv eRv
  have cQk := ColsOf.shape _ hQk eQk
  have cQv := ColsOf.shape _ hQv eQv
  have cOk := ColsOf.shape _ hOk eOk
  have cOv := ColsOf.shape _ hOv eOv
  obtain ⟨r, ⟨js, n, fs', gs', pre'⟩, he, hs⟩ := hok R Q O cRk cRv cQk cQv cOk cOv m fg hfo
  obtain ⟨_, _, hf, hG, hp⟩ := hg R Q O _ _ _ he hfo (by simp [Instr.callsB])
  simp only at hp; subst hp
  exact ⟨r, js, n, (fs', gs'), he, by
    simpa only [List.length_append, TabB.regs_length_of_shape eRk eRv,
      TabB.regs_length_of_shape eQk eQv, TabB.regs_length_of_shape eOk eOv] using hs, hf, hG⟩

private def foldPeel (E : Obj) (left : Bool) :
    Tab (.arr E) (.arr E) → Except String (Tab (.arr E) E × Tab (.arr E) (.arr E)) :=
  if left then Tab.peelL else Tab.peelR

private def foldMeaning {E V : Obj} (left : Bool) (seed : Core.Rel V.El V.El)
    (St : V.El → E.El → V.El → Prop) : Core.Rel (Obj.arr E).El V.El :=
  if left then foldDen seed (fun p v => St p.1 p.2 v) else foldrDen seed (fun p v => St p.2 p.1 v)

private theorem foldRounds_sound {E V : Obj} {left : Bool}
    {step : Tab (.arr E) V → Tab (.arr E) E → Except String (Tab (.arr E) V)}
    {seed : Core.Rel V.El V.El} {St : V.El → E.El → V.El → Prop}
    {Ev : Tab V V} {nv : USize} {x : Vals (.arr E) nv}
    {I : Tab (.arr E) (.arr E)} {P Z Y : Tab (.arr E) V}
    (hstep : ∀ Q el T, step Q el = .ok T → Q.WF → el.WF →
      T.WF ∧ ∀ k w, T.Holds k w ↔ ∃ v a, Q.Holds k v ∧ el.Holds k a ∧ St v a w)
    (hx : Vals.WF x) (we : Ev.WF) (he : ∀ v, (∃ c, Ev.Holds c v) ↔ ∃ c, seed c v)
    (hi : Tab.idU x = .ok I) (hp : Tab.top x Ev.val = .ok P) (hz : Tab.zero = .ok Z)
    (hy : Tab.foldRounds (foldPeel E left) step (x.1 + 2).toNat I P Z = .ok Y) :
    Y.WF ∧ ∀ k v, (∃ i, x.row i = k) → (Y.Holds k v ↔ foldMeaning left seed St k v) := by
  have wi := Tab.idU_wf hi hx
  have wp := Tab.top_wf hp hx we.2
  have hz' := Tab.zero_wf hz
  have hfun k a b (ha : I.Holds k a) (hb : I.Holds k b) :=
    ((Tab.idU_holds hi hx k a).1 ha).1.symm.trans ((Tab.idU_holds hi hx k b).1 hb).1
  have hsub k v (hv : P.Holds k v) : ∃ r, I.Holds k r ∧ True :=
    ⟨k, (Tab.idU_holds hi hx k k).2 ⟨rfl, ((Tab.top_holds hp hx we.2 k v).1 hv).1⟩, trivial⟩
  have hws Q el T h wQ wel := (hstep Q el T h wQ wel).1
  have hrs Q el T h wQ wel := (hstep Q el T h wQ wel).2
  have hseed k v (hk : ∃ i, x.row i = k) : P.Holds k v ↔ ∃ c, seed c v := by
    have h := (Tab.top_val_holds hp hx we k v).trans (and_iff_right hk)
    exact h.trans (Iff.trans ⟨fun ⟨c, _, hc⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨c, trivial, hc⟩⟩ (he v))
  cases left with
  | false =>
    obtain ⟨wY, rY⟩ := Tab.foldRoundsR_holds (fun _ => St) (fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
      hws (fun Q el T h wQ wel _ _ => hrs Q el T h wQ wel) _ _ _ _ _ hy wi wp hz' hfun hsub
    refine ⟨wY, fun k v hk => (rY k v).trans ?_⟩
    simp only [Tab.zero_holds hz, false_or, foldMeaning, Bool.false_eq_true, if_false]
    rw [foldrDen_start]
    exact ⟨fun ⟨r, w, hr, hw, hv⟩ => ⟨w, (hseed k w hk).1 hw, ((Tab.idU_holds hi hx k r).1 hr).1 ▸ hv⟩,
      fun ⟨w, hw, hv⟩ => ⟨k, w, (Tab.idU_holds hi hx k k).2 ⟨rfl, hk⟩, (hseed k w hk).2 hw, hv⟩⟩
  | true =>
    obtain ⟨wY, rY⟩ := Tab.foldRoundsL_holds (fun _ => St) (fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
      hws (fun Q el T h wQ wel _ _ => hrs Q el T h wQ wel) _ _ _ _ _ hy wi wp hz' hfun hsub
    refine ⟨wY, fun k v hk => (rY k v).trans ?_⟩
    simp only [Tab.zero_holds hz, false_or, foldMeaning, if_true]
    rw [foldDen_start]
    exact ⟨fun ⟨r, w, hr, hw, hv⟩ => ⟨w, (hseed k w hk).1 hw, ((Tab.idU_holds hi hx k r).1 hr).1 ▸ hv⟩,
      fun ⟨w, hw, hv⟩ => ⟨k, w, (Tab.idU_holds hi hx k k).2 ⟨rfl, hk⟩, (hseed k w hk).2 hw, hv⟩⟩

theorem Grows.unconsB (B : Obj) (left : Bool) (n : Nat) (X : Cols) : Grows I (Plan.unconsB B left n X) := by
  unfold Plan.unconsB
  refine Grows.funV fun n X _ => ?_
  refine Grows.bind ?_ fun r => ?_
  · unfold Plan.arrCol; split
    · exact Grows.pure _
    · exact Grows.throw _
  obtain ⟨mm, lo, hi, f⟩ := r
  dsimp only
  refine (Grows.sumBoundB _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.whereB _ _).bind fun r => ?_
  obtain ⟨M, sel⟩ := r
  refine (Grows.gatherCols _ _ _ _).bind fun _ => ?_
  split
  · exact (Grows.gatherB _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
      (Grows.repath _ _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.gatherB _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ => Grows.canonT _
  · exact (Grows.gatherB _ _ _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
      (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ =>
      (Grows.gatherCols _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ => Grows.canonT _

theorem Typed.unconsB {m n : Nat} {X : Cols} (B : Obj) (left : Bool) (hn : m ≤ n) (hX : AllGe m (Cols.regs X)) :
    Typed m (fun U => AllGe m U.regs) (Plan.unconsB B left n X) := by
  unfold Plan.unconsB
  refine Typed.funV hn hX (fun a ha => by simp at ha) fun n X _ hn hX _ => ?_
  refine (Typed.arrCol _ X hX).bind fun r hr => ?_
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

theorem Grows.projT (A B : Obj) (left : Bool) (T : TabB) : Grows I (Plan.projT A B left T) := by
  unfold Plan.projT Plan.piB
  refine Grows.bind (by split <;> exact (Grows.repath _ _ _).bind fun _ => Grows.canonT _) fun P => ?_
  rw [compB, compWithB_eq]
  exact Grows.funT fun Us => Grows.compWithBody _ Us

theorem Typed.projT {m : Nat} (A B : Obj) (left : Bool) {T : TabB} (hT : AllGe m T.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.projT A B left T) := by
  unfold Plan.projT
  refine (show Typed m (fun U => AllGe m U.regs) (Plan.piB A B left T.n T.val) by
    unfold Plan.piB; split <;> exact (Typed.repathAny _ _ _).bind fun _ _ => Typed.canonTAny _).bind fun P hP => ?_
  rw [compB, compWithB_eq]
  exact Typed.funT (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact
    fun a ha => (List.mem_append.1 ha).elim (hT a) (hP a)) fun _ hU => Typed.compWithBody hU

theorem Grows.peelB (E : Obj) (left : Bool) (R : TabB) : Grows I (Plan.peelB E left R) := by
  unfold Plan.peelB
  refine (Grows.unconsB _ _ _ _).bind fun U => Grows.bind (by
    rw [compB, compWithB_eq]; exact Grows.funT fun Us => Grows.compWithBody _ Us) fun c => ?_
  split
  · exact (Grows.projT _ _ _ _).bind fun _ => (Grows.projT _ _ _ _).bind fun _ => Grows.pure _
  · exact (Grows.projT _ _ _ _).bind fun _ => (Grows.projT _ _ _ _).bind fun _ => Grows.pure _

theorem Typed.peelB {m : Nat} (E : Obj) (left : Bool) {R : TabB} (hR : AllGe m R.regs) :
    Typed m (fun p => AllGe m p.1.regs ∧ AllGe m p.2.regs) (Plan.peelB E left R) := by
  unfold Plan.peelB
  refine (Typed.unconsB E left (hR _ (by simp [TabB.regs]))
    fun a ha => hR a (by simp [TabB.regs, Cols.regs_append, ha])).bind fun U hU => ?_
  refine (show Typed m (fun U => AllGe m U.regs) (compB R U) by
    rw [compB, compWithB_eq]
    exact Typed.funT (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact
      fun a ha => (List.mem_append.1 ha).elim (hR a) (hU a)) fun _ hU => Typed.compWithBody hU).bind fun c hc => ?_
  split
  · exact (Typed.projT _ _ _ hc).bind fun _ ha => (Typed.projT _ _ _ hc).bind fun _ hb => Typed.pure ⟨ha, hb⟩
  · exact (Typed.projT _ _ _ hc).bind fun _ ha => (Typed.projT _ _ _ hc).bind fun _ hb => Typed.pure ⟨ha, hb⟩

private theorem foldElse_grows {peel : TabB → Bld (TabB × TabB)} {step : TabB → TabB → Bld TabB}
    (hp : ∀ R, Grows I (peel R)) (hs : ∀ P el, Grows I (step P el)) (R Q O : TabB) :
    Grows I (foldElse peel step R Q O) := by
  unfold foldElse diffB
  refine (hp R).bind fun ⟨el, R'⟩ => (hs Q el).bind fun S => (Grows.packT S _).bind fun S' =>
    (Grows.coreflB _ _).bind fun D => ?_
  have hcomp : ∀ {I : Array Fun × Array Fun → Prop} [FunsClosed I], Grows I (compB D Q) := by
    rw [compB, compWithB_eq]
    exact Grows.funT fun Us => Grows.compWithBody _ Us
  exact hcomp.bind fun C => (Grows.selectB (fun m _ mx => Grows.mapB .not m mx mx _ _ _ _) Q C).bind fun X =>
    (Grows.unionB O X).bind fun U => (Grows.packT U _).bind fun U' =>
      (Grows.tabsRegs [R', S', U']).bind fun _ => Grows.pure _

private theorem foldElse_typed {peel : TabB → Bld (TabB × TabB)} {step : TabB → TabB → Bld TabB}
    (hp : ∀ m R, AllGe m R.regs → Typed m (fun p => AllGe m p.1.regs ∧ AllGe m p.2.regs) (peel R))
    (hs : ∀ m P el, Typed m (fun U => AllGe m U.regs) (step P el))
    {m : Nat} {R Q O : TabB} (hr : AllGe m R.regs) (hq : AllGe m Q.regs) :
    Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a) (foldElse peel step R Q O) := by
  have hcomp (D : TabB) (hD : AllGe m D.regs) : Typed m (fun U => AllGe m U.regs) (compB D Q) := by
    rw [compB, compWithB_eq]
    exact Typed.funT (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact
      fun a ha => (List.mem_append.1 ha).elim (hD a) (hq a)) fun _ hU => Typed.compWithBody hU
  unfold foldElse diffB
  refine (hp m R hr).bind fun ⟨el, R'⟩ ⟨hEl, hR'⟩ =>
    (hs m Q el).bind fun S hS => (Typed.packT hS).bind fun S' hS' =>
    (Typed.coreflB el.key (hEl _ (by simp [TabB.regs]))
      fun a ha => hEl a (by simp [TabB.regs, Cols.regs_append, ha])).bind fun D hD => (hcomp D hD).bind fun C _ =>
    (Typed.selectBAny (fun _ _ _ _ ha _ hc => Typed.mapB ha hc hc) Q C).bind fun X _ =>
    (Typed.unionBAny O X).bind fun U hU => (Typed.packT hU).bind fun U' hU' => ?_
  rw [tabsRegs_eq, pure_bind]
  refine Typed.pure fun a h => ?_
  simp only [List.mem_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at h
  rcases h with h | h | h
  · exact hR' a h
  · exact hS' a h
  · exact hU' a h

private theorem foldStep_typed {m : Nat} {A L M V : Obj} {σ : Vars} {S : Tm (.prod L M) V}
    (hS : ∀ D, Typed m (fun _ => True) (nodeB σ D S))
    (hPair : ∀ r s, Typed m (fun _ => True) (pairB A L M r s))
    (hSel : ∀ r s, Typed m (fun U => AllGe m U.regs) (compSelB Tab.bitsMax r s))
    (P el : TabB) :
    Typed m (fun U => AllGe m U.regs)
      (do compTB (← pairB A L M P el) (tabB σ · S) (S.dem σ.dem [])) := by
  refine (hPair P el).bind fun W _ => ?_
  unfold compTB
  refine Typed.bind (Q := fun _ => True) ?_ fun S' _ => hSel W S'
  split
  · exact (Typed.nubBAny _ _).bind fun _ _ => Typed.tabB (hS _)
  · exact Typed.tryCatch (Typed.tabB (hS _)) fun e =>
      Typed.tryCatch ((Typed.nubBAny _ _).bind fun _ _ => Typed.tabB (hS _)) fun _ => Typed.throw e

private theorem foldB_typed {E V : Obj} {left : Bool} {step : TabB → TabB → Bld TabB} {m : Nat}
    (ht : ∀ m R Q O, AllGe m R.regs → AllGe m Q.regs → AllGe m O.regs →
      Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a) (foldElse (peelB E left) step R Q O))
    (n : Nat) (X : Cols) (ev : TabB) :
    Typed m (fun _ => True) (foldB E V left n X ev step) := by
  rw [foldB_eq]
  refine (Typed.funTNS (fun Us hU => ?_) (fun Us _ _ _ _ hr => ?_)).mono fun _ _ => trivial
  · rcases Us with _ | ⟨I, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> try exact Typed.throw _
    exact Typed.foldBody ht (fun a ha => hU a (by simp [ha])) (fun a ha => hU a (by simp [ha]))
  · rcases Us with _ | ⟨I, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> try exact Pushes.ns (Pushes.throw _) hr
    have z : ∀ n : Nat, 0 ≤ n := Nat.zero_le
    have zg : ∀ l, AllGe 0 l := fun _ a _ => z a
    have h : Pushes 2 (foldBody E V (peelB E left) step I S) := by
      unfold foldBody
      refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.arrCol _ _ (zg _))) fun ⟨a, _, _, _⟩ => ?_
      refine Pushes.bind (k := 0) (l := 2) (Pushes.typed (Typed.crossB (z _) (z _) (zg _) (zg _))) fun ⟨T, x, y⟩ => ?_
      refine Pushes.bind (k := 1) (l := 1) (Pushes.lit _) fun l => ?_
      exact Pushes.bind (k := 1) (l := 0) (Pushes.call1 _ _) fun _ =>
        (Pushes.typed (Typed.coreflB _ (z _) (zg _))).bind fun R =>
          (Pushes.typed (Typed.canonT ⟨T, x, y⟩ (zg _))).bind fun Q =>
          (Pushes.typed (Typed.zeroB (m := 0) _ _)).bind fun O =>
            Pushes.typed (Typed.foldRoundsB ht _ (zg R.regs) (zg Q.regs) (zg O.regs))
    exact Pushes.ns h hr

private theorem nodeSound_fold_of {E V : Obj} (t : Tm (.arr E) V) (seed : Tm V V) (left : Bool)
    (stepB : Vars → TabB → TabB → Bld TabB)
    (step : Dem → Tabs → Tab (.arr E) V → Tab (.arr E) E → Except String (Tab (.arr E) V))
    (St : Rel.Lang.Val → V.El → E.El → V.El → Prop)
    (iSeed : NodeSound seed) (hsd : ∀ Γ, t.SlotsOk Γ → seed.SlotsOk Γ)
    (hn : ∀ σ D, nodeB σ D t = (do
      let (n, X) ← known (if left then "fold" else "foldr") D.dom
      foldB E V left n X (← tabB σ {} seed) (stepB σ)))
    (hd : ∀ ρ, t.den ρ = foldMeaning left (seed.den ρ) (St ρ))
    (ha : ∀ σ ω s, PlanOk σ ω s t → PlanOk σ ω .none seed ∧ FoldBranchOk E V left (stepB σ))
    (hs : ∀ Γ, t.SlotsOk Γ → ∀ σ ω ρ θ base s, VarsGrow Γ σ → VarsSound Γ σ ω ρ θ base → PlanOk σ ω s t →
      (∃ c, ColsOf (.arr E) c) → (∃ c, ColsOf V c) →
      StepSpecFrom (Slots.Ok Γ) base (step σ.dem θ) (stepB σ) ∧
      ∀ P el T, step σ.dem θ P el = .ok T → P.WF → el.WF →
        T.WF ∧ ∀ k w, T.Holds k w ↔ ∃ v a, P.Holds k v ∧ el.Holds k a ∧ St ρ v a w)
    (hg : ∀ Γ, t.SlotsOk Γ → ∀ σ, VarsGrow Γ σ → ∀ R Q O, Grows (Slots.Ok Γ) (foldElse (peelB E left) (stepB σ) R Q O))
    (ht : ∀ Γ, t.SlotsOk Γ → ∀ σ, VarsGrow Γ σ → ∀ m R Q O, AllGe m R.regs → AllGe m Q.regs → AllGe m O.regs →
      Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a) (foldElse (peelB E left) (stepB σ) R Q O))
    (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : NodeSound t := by
  obtain ⟨gt, Te, be⟩ := iSeed
  have hG Γ (hs0 : t.SlotsOk Γ) σ (hσ : VarsGrow Γ σ) D : Grows (Slots.Ok Γ) (nodeB σ D t) := by
    rw [hn]
    refine Grows.bind ?_ fun ⟨n, X⟩ => Grows.bind ?_ fun ev => ?_
    · cases D.dom <;> first | exact Grows.throw _ | exact Grows.pure _
    · rw [tabB]; exact Grows.funT fun _ => (gt Γ (hsd Γ hs0) σ hσ).1 {}
    · rw [foldB_eq]
      exact Grows.funT fun Us => by
        rcases Us with _ | ⟨I, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;>
          first | exact Grows.throw _ | exact Grows.foldBody (hg Γ hs0 σ hσ) _ _
  have hTy Γ (hs0 : t.SlotsOk Γ) σ (hσ : VarsGrow Γ σ) m D : Typed m (fun _ => True) (nodeB σ D t) := by
    rw [hn]
    refine Typed.bind (Q := fun _ => True) ?_ fun ⟨n, X⟩ _ =>
      (Typed.tabB ((gt Γ (hsd Γ hs0) σ hσ).2 m {})).bind fun ev _ => foldB_typed (ht Γ hs0 σ hσ) n X ev
    cases D.dom <;> first | exact Typed.throw _ | exact Typed.pure trivial
  refine ⟨fun Γ hs0 σ hσ => ⟨hG Γ hs0 σ hσ, hTy Γ hs0 σ hσ⟩, fun δ θ K =>
    K.dom.elim (.error "fold: no domain") fun c => do
      let ev ← Te δ θ {}
      let I ← Tab.idU c.2
      let P ← Tab.top c.2 ev.val
      let Z ← Tab.zero
      Tab.foldRounds (foldPeel E left) (step δ θ) (c.2.1 + 2).toNat I P Z, ?_⟩
  intro Γ hs0 σ ω ρ θ base hσ hvs K hok hA hV hK Y hy
  obtain ⟨he, hbr⟩ := ha σ ω K.shape hok
  obtain ⟨hbStep, hStep⟩ := hs Γ hs0 σ ω ρ θ base K.shape hσ hvs hok hA hV
  have hPeel : PeelSpec (Slots.Ok Γ) (K := .arr E) (foldPeel E left) (peelB E left) := by
    cases left
    · exact peelR_spec hT.catOff h63
    · exact peelL_spec hT.catOff h63
  have wPeel : ∀ r p, foldPeel E left r = .ok p → r.WF → p.1.WF ∧ p.2.WF := by
    cases left
    · rintro r ⟨el, r'⟩ h w
      exact Tab.peelR_wf h w
    · rintro r ⟨el, r'⟩ h w
      exact Tab.peelL_wf h w
  have wStep P el T h wP wEl := (hStep P el T h wP wEl).1
  have hElse : FoldElseSpecFrom (Slots.Ok Γ) base (foldPeel E left) (step σ.dem θ) (peelB E left) (stepB σ) :=
    foldElse_builds_from hT h63 hPeel hbStep wPeel wStep
  dsimp only at hy
  rcases ex : K.dom with _ | ⟨nv, x⟩
  · rw [ex] at hy; cases hy
  rw [ex] at hy
  obtain ⟨Ev, eEv, hy⟩ := GenK.bind_ok hy
  obtain ⟨I, eI, hy⟩ := GenK.bind_ok hy
  obtain ⟨P, eP, hy⟩ := GenK.bind_ok hy
  obtain ⟨Z, eZ, hy⟩ := GenK.bind_ok hy
  have hx : Vals.WF x := by have h := hK.1; rw [ex] at h; exact h
  obtain ⟨we, re, bEv⟩ := bldSound_top (be Γ (hsd Γ hs0) σ ω ρ θ base hσ hvs) he hV hV eEv
  have he' v : (∃ c, Ev.Holds c v) ↔ ∃ c, seed.den ρ c v := by
    change (∃ c, rep Ev c v) ↔ _
    rw [re]
  obtain ⟨wY, rY⟩ := foldRounds_sound (seed := seed.den ρ) (St := St ρ) hStep hx we he' eI eP eZ hy
  refine ⟨wY, fun a v ha _ _ => ?_, fun {D rs fg kk out} hbase hDK hfo hI hkk => ?_⟩
  · simpa only [hd ρ] using rY a v ((GenK.side_some ex a).1 ha)
  have hsd := hDK.1
  rw [ex] at hsd
  revert hsd
  rcases eD : D.dom with _ | ⟨n, X⟩
  · exact False.elim
  intro ⟨hN, hX, hread⟩
  show ∃ fg', Builds abiOf _ fg fg' (tabB σ D t >>= kk) rs out
  rw [tabB]
  refine funTab0C_builds hfo (fun _ => hG Γ hs0 σ hσ D) (hTy Γ hs0 σ hσ _ D) (fun kt ot hk => ?_) hkk
  rw [hn, eD]
  simp only [known, pure_bind, bind_assoc]
  refine bEv hbase hfo hI fun fg1 ev ys _ hf1 ho ce1 ce2 hEv => ?_
  obtain ⟨⟨Tv, xv, yv⟩, hcross, hcanon⟩ := GenK.bind_ok eP
  obtain ⟨kc, div, mod, f1, f2, hkc, hdiv, hmod⟩ := cross_kscan_ok hcross
  obtain ⟨z1, hz1, hsc1⟩ := zMax_ok nv
  obtain ⟨z2, hz2, hsc2⟩ := CanPre.total (⟨Tv, xv, yv⟩ : Tab (.arr E) V)
  have hw := Vals.cross_wf hcross hx we.2
  exact foldB_builds_from hElse wPeel wStep (fun _ _ _ => hbr.runs (hg Γ hs0 σ hσ)) (hg Γ hs0 σ hσ) (ht Γ hs0 σ hσ)
    (fun h => get_app (hbase h)) h63 hX ce1 ce2 (get_app hN) (mapM_get_app hread) hEv hcross hkc hdiv hmod eI
    hz1 (fun _ _ _ _ g _ _ _ h => hsc1 g (kseen_g h).1 (kseen_g h).2) hcanon
    hz2 hsc2 hx hw eZ hy ho (hf1.2.2 hI)
    fun fg2 W ys' _ _ _ hWk hWv hW => ⟨fg2, hk fg2 W _ (fun h => get_app (get_app h)) hWk hWv hW⟩

/-- The left fold pairs the accumulator with the next element before building the step child. -/
theorem nodeSound_fold {E V : Obj} (e : Tm V V) (S : Tm (.prod V E) V)
    (ie : NodeSound e) (is : NodeSound S) (hT : TagOff)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64) (hbits : Tab.bitsMax < 2 ^ 32)
    : NodeSound (.fold e S) := by
  obtain ⟨gt, TS, bS⟩ := is
  refine nodeSound_fold_of (.fold e S) e true
    (fun σ P el => do compTB (← pairB (.arr E) V E P el) (tabB σ · S) (S.dem σ.dem []))
    (fun δ θ P el => foldStepTable (S.dem δ []) (TS δ θ) (P.pair el))
    (fun ρ v a w => S.den ρ (v, a) w) ie (fun _ h => h.1)
    (fun σ D => by rw [nodeB]; rfl) (fun ρ => by rw [Tm.den]; rfl)
    (fun σ ω s hok => by rw [PlanOk] at hok; exact ⟨hok.2.1, hok.2.2.2⟩) ?_ ?_ ?_ hT h63
  · intro Γ hs0 σ ω ρ θ base s hg hσ hok hA hV
    have hsel : CompSelSpec (Slots.Ok Γ) (.arr E) (.prod V E) V (CompSelTot (.arr E) (.prod V E) V) Tab.bitsMax :=
      compSelB_builds hT hT.catOff h63 h64 (bits := Tab.bitsMax) hbits (.arr E) (.prod V E) V (packT_tabSpecWF h63)
    have h P el Y hy wP wEl := foldStep_pair_sound (bS Γ hs0.2 σ ω ρ θ base hg hσ) (by rw [PlanOk] at hok; exact hok.2.2.1)
      (ColsOf.prod_mk hV (ColsOf.arr_inv hA)) hV hsel hT.catOff h63 wP wEl (P := P) (E := el) (Y := Y) hy
    exact ⟨fun {P el Y Q El fg rs kk out} hb hk hv hek hev hQ hEl wP wEl hy ho hIs hkk =>
      (h P el Y hy wP wEl).2.2 hb hk hv hek hev hQ hEl ho hIs hkk,
      fun P el Y hy wP wEl => ⟨(h P el Y hy wP wEl).1, (h P el Y hy wP wEl).2.1⟩⟩
  · intro Γ hs0 σ hg
    exact foldElse_grows (Grows.peelB E true) fun P el => (Grows.pairB _ _ _ P el).bind fun W =>
      Grows.compTB (fun D => by rw [tabB]; exact Grows.funT fun _ => (gt Γ hs0.2 σ hg).1 D) W _ _
  · intro Γ hs0 σ hg m R Q O hR hQ _
    exact foldElse_typed (fun _ _ hR => Typed.peelB E true hR) (fun m P el =>
      foldStep_typed (σ := σ) (S := S) ((gt Γ hs0.2 σ hg).2 m)
      (fun r s => (Typed.pairBAny _ _ _ r s).mono fun _ _ => trivial) (Typed.compSelBAny _) P el) hR hQ

/-- The right fold pairs the last element with the accumulator before building the step child. -/
theorem nodeSound_foldr {E V : Obj} (e : Tm V V) (S : Tm (.prod E V) V)
    (ie : NodeSound e) (is : NodeSound S) (hT : TagOff)
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (h64 : System.Platform.numBits = 64) (hbits : Tab.bitsMax < 2 ^ 32)
    : NodeSound (.foldr e S) := by
  obtain ⟨gt, TS, bS⟩ := is
  refine nodeSound_fold_of (.foldr e S) e false
    (fun σ P el => do compTB (← pairB (.arr E) E V el P) (tabB σ · S) (S.dem σ.dem []))
    (fun δ θ P el => foldStepTable (S.dem δ []) (TS δ θ) (el.pair P))
    (fun ρ v a w => S.den ρ (a, v) w) ie (fun _ h => h.1)
    (fun σ D => by rw [nodeB]; rfl) (fun ρ => by rw [Tm.den]; rfl)
    (fun σ ω s hok => by rw [PlanOk] at hok; exact ⟨hok.2.1, hok.2.2.2⟩) ?_ ?_ ?_ hT h63
  · intro Γ hs0 σ ω ρ θ base s hg hσ hok hA hV
    have hsel : CompSelSpec (Slots.Ok Γ) (.arr E) (.prod E V) V (CompSelTot (.arr E) (.prod E V) V) Tab.bitsMax :=
      compSelB_builds hT hT.catOff h63 h64 (bits := Tab.bitsMax) hbits (.arr E) (.prod E V) V (packT_tabSpecWF h63)
    have h P el Y hy wP wEl := foldStep_pair_sound (bS Γ hs0.2 σ ω ρ θ base hg hσ) (by rw [PlanOk] at hok; exact hok.2.2.1)
      (ColsOf.prod_mk (ColsOf.arr_inv hA) hV) hV hsel hT.catOff h63 wEl wP (P := el) (E := P) (Y := Y) hy
    refine ⟨fun {P el Y Q El fg rs kk out} hb hk hv hek hev hQ hEl wP wEl hy ho hIs hkk =>
      (h P el Y hy wP wEl).2.2 hb hek hev hk hv hEl hQ ho hIs hkk,
      fun P el Y hy wP wEl => ⟨(h P el Y hy wP wEl).1, fun k w => ((h P el Y hy wP wEl).2.1 k w).trans ?_⟩⟩
    exact ⟨fun ⟨a, v, ha, hv, hs⟩ => ⟨v, a, hv, ha, hs⟩, fun ⟨v, a, hv, ha, hs⟩ => ⟨a, v, ha, hv, hs⟩⟩
  · intro Γ hs0 σ hg
    exact foldElse_grows (Grows.peelB E false) fun P el => (Grows.pairB _ _ _ el P).bind fun W =>
      Grows.compTB (fun D => by rw [tabB]; exact Grows.funT fun _ => (gt Γ hs0.2 σ hg).1 D) W _ _
  · intro Γ hs0 σ hg m R Q O hR hQ _
    exact foldElse_typed (fun _ _ hR => Typed.peelB E false hR) (fun m P el =>
      foldStep_typed (σ := σ) (S := S) ((gt Γ hs0.2 σ hg).2 m)
      (fun r s => (Typed.pairBAny _ _ _ r s).mono fun _ _ => trivial) (Typed.compSelBAny _) el P) hR hQ

/-- **A row's plan given relations whose own plans are sound** (Q5.1: one per arm of `rowB`). -/
def RowSound (r : Prim) : Prop :=
  ∀ {A B : Obj} (xs : List Res), (∀ x ∈ xs, NodeSound x.2.2) → ArgSound (.prim r : Tm A B) xs

/-- **A spine given its later relations**, every term smaller than `n` sound: an `arg` hands its relation on, a call
    is `argSound_call`, a row `RowSound`, any other head throws. -/
theorem argSound_spine (hRow : ∀ r, RowSound r) {n : Nat} (ih : ∀ {C E : Obj} (u : Tm C E), u.size < n → NodeSound u) :
    ∀ {A B : Obj} (f : Tm A B) (xs : List Res), xs ≠ [] → (f.args xs).size ≤ n → ArgSound f xs := by
  intro A B f
  induction f with
  | arg f x ihf _ => intro xs _ hn; exact argSound_arg (ihf _ (List.cons_ne_nil _ _) hn)
  | call ks c cv os b _ =>
    intro xs hxs hn
    obtain ⟨h1, h2⟩ := Tm.size_args (Tm.call ks c cv os b) xs
    simp only [Tm.size] at h1
    exact argSound_call ks c cv os b xs (ih b (by omega)) (fun x hx => ih _ (by have := h2 x hx; omega))
      fun h => absurd h hxs
  | prim r => intro xs _ hn; exact hRow r xs fun x hx => ih _ (Nat.lt_of_lt_of_le ((Tm.size_args _ xs).2 x hx) hn)
  | _ =>
    intro xs _ _
    exact argSound_throw fun σ D st => ⟨_, by
      rw [argB.eq_5 _ _ _ _ _ _ (by intros; contradiction) (by intros; contradiction) (by intros; contradiction)
        (by intros; contradiction)]; rfl⟩

local macro "lt_size" : term => `(by simp only [Tm.size]; omega)

/-- **Every term's plan is sound, given the arms not yet proved** (each a named premise the next units discharge):
    strong induction on the size (`tabB`'s measure), since a spine's relations and a call's body are not its `Tm`
    children; the `𝟘`, variable, `≫`, `∪`, `∩`, `−`, `⟨,⟩`, `°`, division, `ν`, `μ`, `fold`, `foldr`, `arg` and
    call arms by their `nodeSound_*`/`argSound_*` (a shared call given no relation by `nodeSound_share`);
    a row's spine by `RowSound`. -/
theorem nodeSound_of_arms
    (hVal : ∀ {A B : Obj} (R : Tab A B), NodeSound (.val R))
    (hUni : ∀ {A : Obj} {m : USize} (U : Vals A m), NodeSound (.uni U))
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hT : TagOff) (h64 : System.Platform.numBits = 64) (hbits : Tab.bitsMax < 2 ^ 32)
    (hRow : ∀ r, RowSound r)
    (hHylo : ∀ {A B : Obj} (k : Nat) (w : String) (b : Tm A B),
      (∀ {C E : Obj} (u : Tm C E), u.size < (Tm.hylo k w b).size → NodeSound u) → NodeSound (.hylo k w b)) :
    ∀ {A B : Obj} (t : Tm A B), NodeSound t := by
  suffices H : ∀ n, ∀ {A B : Obj} (t : Tm A B), t.size < n → NodeSound t from fun {_ _} t => H _ t (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro A B t h; exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
  intro A B t ht
  have ih : ∀ {C E : Obj} (u : Tm C E), u.size < t.size → NodeSound u := fun u hu => ihn u (by omega)
  cases t with
  | val R => exact hVal R
  | uni U => exact hUni U
  | zero => exact nodeSound_zero
  | id => exact nodeSound_id h63
  | top V => exact nodeSound_top V (ih V lt_size) h63
  | outl => exact nodeSound_outl h63
  | outr => exact nodeSound_outr h63
  | comp R S =>
    exact nodeSound_comp R S (ih R lt_size) (ih S lt_size) hT hc h63 h64 hbits fun _ r s =>
      (Typed.compSelBAny _ r s).mono fun _ _ => trivial
  | conv R => exact nodeSound_convAll R (ih R lt_size) (nodeSound_inl_conv h63) (nodeSound_inr_conv h63) h63
  | meet R S => exact nodeSound_meet R S (ih R lt_size) (ih S lt_size) hT h63
  | join R S =>
    refine nodeSound_join R S (ih R lt_size) (ih S lt_size) hc h63 fun σ hR hS m D => ?_
    rw [nodeB]
    exact (Typed.tabB (hR m D)).bind fun r _ => (Typed.tabB (hS m D)).bind fun s _ =>
      (Typed.unionBAny r s).mono fun _ _ => trivial
  | diff R S =>
    refine nodeSound_diff R S (ih R lt_size) (ih S lt_size) hT h63 fun σ hR hS m D => ?_
    rw [nodeB]
    exact Typed.selNode _ diffB hR hS (fun m r s => by
      rw [diffB]; exact (Typed.selectBAny (fun _ _ _ _ ha _ hc => Typed.mapB ha hc hc) r s).mono fun _ _ => trivial) m D
  | ldiv R S UB UC =>
    exact nodeSound_ldiv R S UB UC (ih R lt_size) (ih S lt_size) (ih UB lt_size) (ih UC lt_size) hT h63 h64 hbits
  | rdiv R S UA UB =>
    exact nodeSound_rdiv R S UA UB (ih R lt_size) (ih S lt_size) (ih UA lt_size) (ih UB lt_size) hT hc h63 h64 hbits
  | pair R S =>
    exact nodeSound_pair R S (ih R lt_size) (ih S lt_size) hc h63 fun _ r s =>
      (Typed.pairBAny _ _ _ r s).mono fun _ _ => trivial
  | lam R => exact nodeSound_lam R (ih R lt_size) hc h63
  | mem => exact nodeSound_mem h63
  | inl => exact nodeSound_inl h63
  | inr => exact nodeSound_inr h63
  | alpha F h => exact nodeSound_alpha F h
  | prim r => exact nodeSound_of_arg (fun σ D => by rw [nodeB]) (hRow r [] fun _ h => nomatch h)
  | foldr e S => exact nodeSound_foldr e S (ih e lt_size) (ih S lt_size) hT h63 h64 hbits
  | fold e S => exact nodeSound_fold e S (ih e lt_size) (ih S lt_size) hT h63 h64 hbits
  | var k => exact nodeSound_var k
  | call ks c cv os b =>
    by_cases hs : (ks.isEmpty && c.slot?.isSome) = true
    · cases ks with
      | nil =>
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (by simpa using hs)
        exact nodeSound_share c cv os b hk (ih b lt_size)
      | cons => simp at hs
    · exact nodeSound_of_arg (fun σ D => by rw [nodeB])
        (argSound_call ks c cv os b [] (ih b lt_size) (fun _ h => nomatch h) fun _ => by simpa using hs)
  | arg f x =>
    exact nodeSound_of_arg (fun σ D => by rw [nodeB])
      (argSound_arg (argSound_spine hRow ih f [⟨_, _, x⟩] (List.cons_ne_nil _ _) (Nat.le_refl _)))
  | nu k S b => exact nodeSound_nu k S b (ih S lt_size) (ih b lt_size) hT h63
  | mu k w cap b => exact nodeSound_mu k w cap b (ih b lt_size) hc h63
  | hylo k w b => exact hHylo k w b ih

/-- The original whole-term statement, with the column premise retained for callers. -/
theorem nodeSound_of
    (hVal : ∀ {A B : Obj} (R : Tab A B), NodeSound (.val R))
    (hUni : ∀ {A : Obj} {m : USize} (U : Vals A m), NodeSound (.uni U))
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hT : TagOff) (h64 : System.Platform.numBits = 64) (hbits : Tab.bitsMax < 2 ^ 32)
    (hCols : ∀ O : Obj, ∃ c, ColsOf O c)
    (hRow : ∀ r, RowSound r)
    (hHylo : ∀ {A B : Obj} (k : Nat) (w : String) (b : Tm A B),
      (∀ {C E : Obj} (u : Tm C E), u.size < (Tm.hylo k w b).size → NodeSound u) → NodeSound (.hylo k w b)) :
    ∀ {A B : Obj} (t : Tm A B), NodeSound t :=
  nodeSound_of_arms hVal hUni hc h63 hT h64 hbits hRow hHylo

/-- A term whose every slot call `P` admits agrees with the slot table `Γ`, where `P k R` says `Γ k` is `R`:
    `Tm.GenHyp` asks `P` at every slot call, `Tm.SlotsOk` only at one with no parameters. -/
theorem _root_.Rel.Lang.Tm.GenHyp.slotsOk {P : {A B : Obj} → Nat → Tm A B → Prop} {Γ : Slots}
    (hP : ∀ {A B : Obj} (k : Nat) (R : Tm A B), P k R → Γ k = some ⟨A, B, R⟩) {A B : Obj} {t : Tm A B}
    (h : t.GenHyp P) : t.SlotsOk Γ := by
  induction t with
  | call ks c cv os b ih =>
    simp only [Tm.GenHyp, Tm.SlotsOk] at h ⊢
    exact ⟨fun _ k hk => hP k b (h.1 k hk), ih h.2⟩
  | _ =>
    simp only [Tm.GenHyp, Tm.SlotsOk] at h ⊢ <;>
    first
      | trivial
      | (rename_i ih; exact ih h)
      | (rename_i ih; exact ih h.2)
      | (rename_i ih1 ih2; exact ⟨ih1 h.1, ih2 h.2⟩)
      | (rename_i ih1 ih2; exact ⟨ih1 h.2.1, ih2 h.2.2⟩)
      | (rename_i ih1 ih2 ih3 ih4; exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2.1, ih4 h.2.2.2⟩)

/-- **A numbered term agrees with its share table**: every term `Code.program` numbers, from terms whose every shared
    part is closed, meets `Tm.SlotsOk` at the table it numbers (`Code.program_go`'s `Res.Slot`). -/
theorem _root_.Rel.Lang.Tm.slotsOk_number {ds : List Res} (h : ∀ d ∈ ds, d.2.2.GenHyp fun _ R => R.fv = []) :
    ∀ d ∈ (Code.program ds).1, d.2.2.SlotsOk ((Code.program ds).2[·]?) :=
  fun d hd => (Code.program_go ds h (#[], {}) fun _ h => nomatch h).2.2 d hd |>.slotsOk fun _ _ h => h

/-- **`NodeSound` of a numbered term, with no slot premise**: `Γ` is the program's share table (`Tm.slotsOk_number`)
    and the build starts with no global built (`Slots.Ok.nil`). -/
theorem NodeSound.start {ds : List Res} (h : ∀ d ∈ ds, d.2.2.GenHyp fun _ R => R.fv = []) {d : Res}
    (hd : d ∈ (Code.program ds).1) (hn : NodeSound d.2.2) :
    ∃ T : Dem → Tabs → Known d.1 d.2.1 → Except String (Tab d.1 d.2.1), ∀ σ ω ρ θ R0,
      VarsGrow ((Code.program ds).2[·]?) σ → VarsSound ((Code.program ds).2[·]?) σ ω ρ θ R0 →
      ∀ {K : Known d.1 d.2.1}, PlanOk σ ω K.shape d.2.2 → (∃ c, ColsOf d.1 c) → (∃ c, ColsOf d.2.1 c) → K.WF →
      ∀ X : Tab d.1 d.2.1, T σ.dem θ K = .ok X → X.WF ∧ (Rel.tab (.ok X)).Reps K (d.2.2.den ρ) ∧
      ∀ {D : Dom} {rs : Array Val} {F : Array Fun} {kk : TabB → Bld (Array Nat)} {out : Array Val},
      Extends R0 rs → DomHolds D K rs → Ordered F →
      (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = F ++ e) →
        GExt (Slots.Ok ((Code.program ds).2[·]?)) (F, #[]) fg2 → Ordered fg2.1 → ColsOf d.1 W.key →
        ColsOf d.2.1 W.val → TabHolds W X (rs ++ ys) →
        ∃ fg', Builds abiOf (Slots.Ok ((Code.program ds).2[·]?)) fg2 fg' (kk W) (rs ++ ys) out) →
      ∃ fg', Builds abiOf (Slots.Ok ((Code.program ds).2[·]?)) (F, #[]) fg' (tabB σ D d.2.2 >>= kk) rs out := by
  obtain ⟨T, hT⟩ := hn.2
  refine ⟨T, fun σ ω ρ θ R0 hg hv K hok hA hB hK X e => ?_⟩
  obtain ⟨w, r, b⟩ := hT _ (Tm.slotsOk_number h d hd) σ ω ρ θ R0 hg hv hok hA hB hK X e
  exact ⟨w, r, fun {_ _ F _ _} hR hD hF hk => b hR hD hF (.nil F) hk⟩

end Rel.Lang.Plan
