module

public import Rel.Lang.ConvSpec
public import Rel.Lang.Laws.LamTotal
public import Rel.Lang.Laws.Elems

@[expose] public section

/-! `Tm.plan` (den-functor design §1.1): every rewrite the run makes of a source term beyond reading it, as one pure
    function on terms, and `Tm.plan_den`: planning keeps the meaning, by one induction on `Tm`. A rewrite whose
    soundness needs more than the term's shape is not applied (decision 2): `plan` keeps that node homomorphic, so
    `Tm.WF`, the premise, is syntactic and `plan_den` holds at every valuation. -/

namespace Rel.Lang

open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- The demand `plan` pushes converses under: every variable closed, so `convTm` takes no variable as its own
    converse (`Tm.ConvOK`'s `var` clause holds at every valuation). -/
def Dem.closed : Dem := fun _ => false

/-- What `plan` asks of a term, by its shape alone: each row is the one `prims` lists under its name (so its converse
    row means its converse, `Prim.den_conv`), each call names no converse of its own, through every node. -/
def Tm.WF : {A B : Obj} → Tm A B → Prop
  | _, _, .prim r => Prim.find? r.sym = some r
  | _, _, .call _ _ cv _ b => cv = none ∧ b.WF
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S => R.WF ∧ S.WF
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.WF ∧ S.WF ∧ U.WF ∧ V.WF
  | _, _, .conv R | _, _, .lam R | _, _, .top R | _, _, .mu _ _ _ R | _, _, .hylo _ _ R => R.WF
  | _, _, .fold e S | _, _, .foldr e S | _, _, .nu _ e S => e.WF ∧ S.WF
  | _, _, .arg f x => f.WF ∧ x.WF
  | _, _, _ => True

/-- `(⊤ ≫ V) ≫ u = ⊤ ≫ (V ≫ u)` where `u` keeps `⊤`'s target, so the target `⊤` runs onto is `V ≫ u`, a
    coreflexive `u` written after `⊤` (`⊤ ≫ U`) its universe; `𝟙 ≫ u = u` inside. Any other `u`: the composition. -/
def Tm.topComp {A B C : Obj} (V : Tm B B) (u : Tm B C) : Tm A C :=
  if h : B = C then h ▸ Tm.top (A := A) (match V with | .id => h ▸ u | V => .comp V (h ▸ u)) else .comp (.top V) u

/-- `Λ(S) elems° = Λ(S) setify`: the run has no lazy `elems°`, and `Λ`'s array ascends, so `setify` only reads it
    as the set (`lamDen_setify`); else `Tm.fuseLam`. -/
def Tm.setComp : {A B C : Obj} → Tm A B → Tm B C → Tm A C
  | _, .arr X, C, .lam S, .conv (.prim r) =>
    if h : C = .set X ∧ r.sym = elemsRow.sym ∧ r.objs C (.arr X) [] = elemsRow.objs C (.arr X) [] then
      h.1 ▸ .comp (.lam S) (.prim setifyRow)
    else .comp (.lam S) (.conv (.prim r))
  | _, _, _, t, u => Tm.fuseLam t u

/-- `t ≫ u` as the run takes it: `𝟙 ≫ u = u`, `⊤`'s target absorbing `u` (`topComp`), `Λ(S) elems°` as `Λ(S) setify`
    (`Tm.setComp`), `Λ(S) E(∋ X) = Λ(S X)` (`Tm.fuseLam`), else the composition. -/
def Tm.compPlan {A B C : Obj} (t : Tm A B) (u : Tm B C) : Tm A C :=
  match B, t, u with
  | _, .id, u => u
  -- `⊤ ≫ (u ≫ w)`, `u` keeping `⊤`'s target: `(⊤ ≫ u) ≫ w`, so `u` is the target `⊤` runs onto
  | B, .top V, @Tm.comp _ D _ u w => if D = B then .comp (Tm.topComp V u) w else Tm.topComp V (.comp u w)
  | _, .top V, u => Tm.topComp V u
  | _, t, u => Tm.setComp t u

/-- `t ≫ (u ≫ w)` as `(t ≫ u) ≫ w` down `u`'s right spine, each step by `compPlan`: the run feeds a left operand's
    range to its right operand as the domain, which the left operand of a nested composition never sees; the Elab
    reader folds `≫` to the left the same way. -/
def Tm.compPlanL {A B : Obj} (t : Tm A B) : {C : Obj} → Tm B C → Tm A C
  | _, .comp u w => Tm.compPlan (Tm.compPlanL t u) w
  | _, u => Tm.compPlan t u

/-- `t` as its head and the arguments it is given, `t = xs.foldl arg h` (`Tm.spine_eq`). -/
def Tm.spine {A B : Obj} : Tm A B → Tm A B × List ((C D : Obj) × Tm C D)
  | .arg f x => let (h, xs) := f.spine; (h, xs ++ [⟨_, _, x⟩])
  | t => (t, [])

theorem Tm.spine_eq {A B : Obj} (t : Tm A B) : t = t.spine.2.foldl (fun f x => .arg f x.2.2) t.spine.1 := by
  induction t with
  | arg f x ihf => simp only [Tm.spine, List.foldl_append, List.foldl_cons, List.foldl_nil]; rw [← ihf]
  | _ => rfl

/-- A call given all its arguments, its body reading each at most once (`Tm.uses`), is its expansion: the body with
    the arguments put for its variables (rule L, `doc/finished/def-call-cite.zh.typ` §4), as the run copies an argument
    that recomputes nothing; a nullary call always. Any other term, or an argument reading a variable a binder of the
    body binds, is kept. -/
def Tm.expand {A B : Obj} (t : Tm A B) : Tm A B :=
  match t.spine with
  | (.call ks _ _ _ b, xs) =>
    if h : ks.length = xs.length ∧ ks.all (b.uses · ≤ 1) ∧ ∀ y ∈ xs, ∀ i ∈ y.2.2.fv, i ∉ b.bv then
      b.subst (Subst.args ks xs) false
    else t
  | _ => t

theorem Tm.expand_den (ρ : Val) {A B : Obj} (t : Tm A B) : t.expand.den ρ = t.den ρ := by
  unfold Tm.expand; split
  · next ks c cv os b xs e =>
    split
    · next h => conv => rhs; rw [t.spine_eq, e]
                exact (Tm.den_call ks c cv os b xs ρ h.2.2).symm
    · rfl
  · rfl

/-- `plan` at a node; `sp`: the node is a spine (the function of an `arg`), whose `argDen` the run reads, so only
    its parts are planned and a converse stays a node. -/
def Tm.planAt : Bool → {A B : Obj} → Tm A B → Tm A B
  | false, _, _, .comp R S => Tm.compPlanL (R.planAt false) (S.planAt false)
  | false, _, _, .conv R => match convTm Dem.closed [] R with
    | .ok u => u
    | .error _ => .conv (R.planAt false)
  | false, _, _, .meet R S => .meet (R.planAt false) (S.planAt false)
  | false, _, _, .join R S => .join (R.planAt false) (S.planAt false)
  | false, _, _, .diff R S => .diff (R.planAt false) (S.planAt false)
  | false, _, _, .pair R S => .pair (R.planAt false) (S.planAt false)
  | false, _, _, .ldiv R S U V => .ldiv (R.planAt false) (S.planAt false) (U.planAt false) (V.planAt false)
  | false, _, _, .rdiv R S U V => .rdiv (R.planAt false) (S.planAt false) (U.planAt false) (V.planAt false)
  | false, _, _, .top V => .top (V.planAt false)
  | false, _, _, .lam R => .lam (R.planAt false)
  | false, _, _, .fold e S => .fold (e.planAt false) (S.planAt false)
  | false, _, _, .foldr e S => .foldr (e.planAt false) (S.planAt false)
  | false, _, _, .nu k S b => .nu k (S.planAt false) (b.planAt false)
  | false, _, _, .mu k w n b => .mu k w n (b.planAt false)
  | false, _, _, .hylo k w b => .hylo k w (b.planAt false)
  | true, _, _, .conv R => .conv (R.planAt true)
  | false, _, _, .arg f x => Tm.expand (.arg (f.planAt true) (x.planAt false))
  | true, _, _, .arg f x => .arg (f.planAt true) (x.planAt false)
  | false, _, _, .call ks c cv os b => Tm.expand (.call ks c cv os (b.planAt false))
  | true, _, _, .call ks c cv os b => .call ks c cv os (b.planAt false)
  | _, _, _, t => t

/-- A closed coreflexive `g` with `g t = t` that bounds `t`'s source, read down `t`'s left spine, with the evidence:
    `R × S` of two closed operands behind `ran⟨dom R, ⊤(dom S)⟩`, the closed universe of `dom R × dom S`
    (`Tm.prodUni_dom_comp_den`), where the source writes `R × S` as the universe of a product (`Z.U × Z.U`). -/
def Tm.guard : {A B : Obj} → (t : Tm A B) → Option ((g : Tm A A) ×' ∀ ρ, g.den ρ ≫ t.den ρ = t.den ρ)
  | _, _, .comp R S => R.guard.map fun ⟨g, h⟩ => ⟨g, fun ρ => by
    show g.den ρ ≫ (R.den ρ ≫ S.den ρ) = R.den ρ ≫ S.den ρ; rw [← Relation.comp_assoc, h ρ]⟩
  | .prod _ _, _, .pair (.comp .outl R) (.comp .outr S) =>
    if R.dem Dem.empty [] || S.dem Dem.empty [] then none
    else some ⟨(Tm.dom R).prodUni (Tm.dom S), fun ρ => Tm.prodUni_dom_comp_den rfl rfl rfl ρ R S⟩
  | _, _, _ => none

/-- A term from the unit that needs keys runs at the unit's one key: `uni(1) ≫ t = t` (`Tm.uni_comp_den`), the
    universe the unit has whatever the source writes; any other runs behind its `Tm.guard`. -/
def Tm.closeOne {A B : Obj} (t : Tm A B) : Tm A B :=
  match A, t with
  | .one, t => if t.dem Dem.empty [] then .comp (.uni (m := 1) ()) t else t
  | _, t => if t.dem Dem.empty [] then (match t.guard with | some ⟨g, _⟩ => .comp g t | none => t) else t

theorem Tm.closeOne_den (ρ : Val) {A B : Obj} (t : Tm A B) : t.closeOne.den ρ = t.den ρ := by
  unfold Tm.closeOne; split
  · split
    · exact Tm.uni_comp_den _ (by simp) ρ _
    · rfl
  · split
    · match hg : t.guard with
      | none => rfl
      | some ⟨g, h⟩ => exact h ρ
    · rfl

/-- The term that runs for the source term `s`. -/
def Tm.plan {A B : Obj} (s : Tm A B) : Tm A B := (s.planAt false).closeOne

theorem Tm.WF.convOK (ρ : Val) {A B : Obj} {t : Tm A B} (h : t.WF) : t.ConvOK ρ Dem.closed := by
  induction t with
  | var k => intro hk; cases hk
  | prim r => exact List.mem_of_find?_eq_some h
  | call ks c cv os b => obtain ⟨rfl, -⟩ := h; trivial
  | comp _ _ ihR ihS | meet _ _ ihR ihS | join _ _ ihR ihS | diff _ _ ihR ihS | pair _ _ ihR ihS =>
    exact ⟨ihR h.1, ihS h.2⟩
  | arg _ _ ihf => exact ihf h.1
  | _ => trivial

theorem Tm.topComp_den (ρ : Val) {A B C : Obj} (V : Tm B B) (u : Tm B C) :
    (Tm.topComp (A := A) V u).den ρ = (Tm.top (A := A) V).den ρ ≫ u.den ρ := by
  unfold Tm.topComp; split
  · next h =>
    subst h
    show Top.top ≫ Tm.den ρ (match V with | .id => u | V => .comp V u) = (Top.top ≫ V.den ρ) ≫ u.den ρ
    split
    · show Top.top ≫ u.den ρ = (Top.top ≫ 𝟙 _) ≫ u.den ρ; rw [Relation.comp_eq]
    · exact Relation.comp_assoc.symm
  · rfl

theorem Tm.setComp_den (ρ : Val) {A B C : Obj} (t : Tm A B) (u : Tm B C) :
    (Tm.setComp t u).den ρ = (Tm.comp t u).den ρ := by
  cases B with
  | arr X =>
    cases t with
    | lam S =>
      cases u with
      | conv R =>
        cases R with
        | prim r =>
          show den ρ (dite _ _ _) = _
          split
          · next h =>
            obtain ⟨rfl, hs, ho⟩ := h
            show lamDen _ ≫ Prim.den setifyRow _ _ [] = lamDen _ ≫ (Prim.den _ _ _ [])°
            rw [Prim.den_of_sym (ss := []) hs ho, Prim.den_setify, Prim.den_elemsRow]; exact lamDen_setify _
          · rfl
        | _ => exact Eq.trans (by rfl) (Tm.fuseLam_den _ _ ρ)
      | _ => exact Eq.trans (by rfl) (Tm.fuseLam_den _ _ ρ)
    | _ => exact Eq.trans (by rfl) (Tm.fuseLam_den _ _ ρ)
  | _ => exact Eq.trans (by rfl) (Tm.fuseLam_den _ _ ρ)

theorem Tm.compPlan_den (ρ : Val) {A B C : Obj} (t : Tm A B) (u : Tm B C) :
    (Tm.compPlan t u).den ρ = t.den ρ ≫ u.den ρ := by
  unfold Tm.compPlan; split
  · exact Relation.eq_comp.symm
  · split
    · simp only [Tm.den, Tm.topComp_den]; exact Relation.comp_assoc
    · exact Tm.topComp_den ρ _ _
  · exact Tm.topComp_den ρ _ _
  · exact Tm.setComp_den ρ _ _

theorem Tm.compPlanL_den (ρ : Val) {A B C : Obj} (t : Tm A B) (u : Tm B C) :
    (Tm.compPlanL t u).den ρ = t.den ρ ≫ u.den ρ := by
  induction u generalizing A with
  | comp u w ihu _ => rw [Tm.compPlanL, Tm.compPlan_den, ihu t]; exact Relation.comp_assoc
  | _ => exact Tm.compPlan_den ρ _ _

/-- **Planning keeps the meaning**, of a term and, at a spine, of the row or call it applies: one induction on `Tm`,
    one case per constructor, each citing the law of its rewrite (`compPlanL_den`, `convTm_den`) or congruence. -/
theorem Tm.planAt_den {A B : Obj} (t : Tm A B) (h : t.WF) : ∀ (sp : Bool) (ρ : Val),
    (t.planAt sp).den ρ = t.den ρ ∧ (sp = true → ∀ ss, (t.planAt sp).argDen ρ ss = t.argDen ρ ss) := by
  induction t with
  | comp R S ihR ihS =>
    rintro (_ | _) ρ
    · exact ⟨by simp only [Tm.planAt, Tm.compPlanL_den, (ihR h.1 false ρ).1, (ihS h.2 false ρ).1, Tm.den], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | conv R ih =>
    rintro (_ | _) ρ
    · refine ⟨?_, nofun⟩
      simp only [Tm.planAt]; split
      · next u hu => exact ((convTm_den ρ R Dem.closed [] (Tm.WF.convOK (t := R) ρ h)).1 u hu).1
      · simp only [Tm.den, (ih h false ρ).1]
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ih h true ρ).1],
        fun _ ss => by simp only [Tm.planAt, Tm.argDen, (ih h true ρ).2 rfl ss]⟩
  | arg f x ihf ihx =>
    rintro (_ | _) ρ <;> have hf := ihf h.1 true ρ <;> have hx := (ihx h.2 false ρ).1
    · exact ⟨by simp only [Tm.planAt, Tm.expand_den, Tm.den, hf.2 rfl, hx], nofun⟩
    · exact ⟨by simp only [Tm.planAt, Tm.den, hf.2 rfl, hx], fun _ ss => by simp only [Tm.planAt, Tm.argDen, hf.2 rfl, hx]⟩
  | call ks c cv os b ih =>
    rintro (_ | _) ρ
    · exact ⟨by simp only [Tm.planAt, Tm.expand_den, Tm.den, (ih h.2 false _).1], nofun⟩
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ih h.2 false _).1],
        fun _ ss => by simp only [Tm.planAt, Tm.argDen, (ih h.2 false _).1]⟩
  | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS =>
    rintro (_ | _) ρ
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ihR h.1 false ρ).1, (ihS h.2 false ρ).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    rintro (_ | _) ρ
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ihR h.1 false ρ).1, (ihS h.2.1 false ρ).1, (ihU h.2.2.1 false ρ).1,
        (ihV h.2.2.2 false ρ).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | top V ih | lam V ih =>
    rintro (_ | _) ρ
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ih h false ρ).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | fold e S ihe ihS | foldr e S ihe ihS =>
    rintro (_ | _) ρ
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ihe h.1 false ρ).1, (ihS h.2 false ρ).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | nu k S b ihS ihb =>
    rintro (_ | _) ρ
    · refine ⟨?_, nofun⟩
      simp only [Tm.planAt, Tm.den, (ihS h.1 false ρ).1, fun X => (ihb h.2 false (ρ.bind k X)).1]
    · exact ⟨rfl, fun _ _ => rfl⟩
  | mu k w n b ih | hylo k w b ih =>
    rintro (_ | _) ρ
    · exact ⟨by simp only [Tm.planAt, Tm.den, fun X => (ih h false (ρ.bind k X)).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | _ => intro sp ρ; cases sp <;> exact ⟨rfl, fun _ _ => rfl⟩

/-- **`Tm.plan_den`**: the term that runs means the source term, at every valuation, wherever the source is `WF`. -/
theorem Tm.plan_den {A B : Obj} (s : Tm A B) (h : s.WF) (ρ : Val) : s.plan.den ρ = s.den ρ :=
  (Tm.closeOne_den ρ _).trans (s.planAt_den h false ρ).1

end Rel.Lang
