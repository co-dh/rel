module

public import Rel.Lang.Den
public import Rel.Run.Lang.Elab

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc
open scoped Rel.Core.Rel

/-! ### `convTm` read back: the converse it builds means the converse (§4.2) -/

/-- `t°` as `Proj` holds it: `Zπ₁°` or `Zπ₂°`. -/
noncomputable def Proj.den (ρ : Val) {B A₁ A₂ : Obj} : Proj B A₁ A₂ → _root_.Rel (Obj.El B) (Obj.El (.prod A₁ A₂))
  | .inl z => z.den ρ ≫ (graph Prod.fst)°
  | .inr z => z.den ρ ≫ (graph Prod.snd)°

theorem Proj.den_pre (ρ : Val) {C B A₁ A₂ : Obj} (p : Tm C B) (x : Proj B A₁ A₂) :
    (Proj.pre p x).den ρ = p.den ρ ≫ x.den ρ := by
  rcases x with z | z <;> exact Relation.comp_assoc

theorem Proj.den_meet (ρ : Val) {B A₁ A₂ : Obj} (x y : Proj B A₁ A₂) :
    (∀ u, Proj.meet x y = .inl u → u.den ρ = x.den ρ ⊓ y.den ρ) ∧
    (∀ z, Proj.meet x y = .inr z → z.den ρ = x.den ρ ⊓ y.den ρ) := by
  rcases x with x | x <;> rcases y with y | y
  · refine ⟨fun u hu => by simp only [Proj.meet, reduceCtorEq] at hu, fun z hz => ?_⟩
    simp only [Proj.meet, Sum.inr.injEq] at hz; subst hz; exact (Rep.meet_comp_conv_graph _ _ _).symm
  · refine ⟨fun u hu => ?_, fun z hz => by simp only [Proj.meet, reduceCtorEq] at hz⟩
    simp only [Proj.meet, Sum.inl.injEq] at hu; subst hu; exact (Core.Rel.rpair_eq_meet_proj _ _).symm
  · refine ⟨fun u hu => ?_, fun z hz => by simp only [Proj.meet, reduceCtorEq] at hz⟩
    simp only [Proj.meet, Sum.inl.injEq] at hu; subst hu
    exact (Core.Rel.rpair_eq_meet_proj _ _).symm.trans (funext fun _ => funext fun _ => propext and_comm)
  · refine ⟨fun u hu => by simp only [Proj.meet, reduceCtorEq] at hu, fun z hz => ?_⟩
    simp only [Proj.meet, Sum.inr.injEq] at hz; subst hz; exact (Rep.meet_comp_conv_graph _ _ _).symm

/-- `Proj.meet` across the two projections is a pair, no row's spine. -/
theorem Proj.meet_argDen {B A₁ A₂ : Obj} (x y : Proj B A₁ A₂) (t : Tm B (.prod A₁ A₂))
    (h : Proj.meet x y = .inl t) (ρ : Val) (ss : List Sem) : t.argDen ρ ss = ⊥ := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [Proj.meet, reduceCtorEq, Sum.inl.injEq] at h <;>
    subst h <;> rfl

/-- `Prim.den` read off: the row's meaning at the object variables `σ` its constant's type takes at `A ⟶ B`. -/
theorem Prim.den_iff {r : Prim} {x : (c : RowCode) × RowDen c} (e : rowDens.find? (·.1.sym == r.sym) = some x)
    {A B : Obj} {ss : List Sem} {a : A.El} {b : B.El} : Prim.den r A B ss a b ↔
      ∃ σ, r.objs A B (ss.map fun s => (s.1, s.2.1)) = some σ ∧
        ∃ h : (x.1.ty σ).1 = A ∧ (x.1.ty σ).2 = B, (h.1 ▸ h.2 ▸ x.2 σ ss) a b := by
  unfold Prim.den; rw [e]
  cases r.objs A B (ss.map fun s => (s.1, s.2.1)) with
  | none => exact ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => by cases h⟩
  | some σ =>
    by_cases h : (x.1.ty σ).1 = A ∧ (x.1.ty σ).2 = B
    · simp [h]
    · simp [h]

/-- `Prim.objs` of a row with a converse, computed: the variables its constant's type names, as `Prim.den_conv` reads them. -/
local macro "objs_simp" : tactic => `(tactic| simp [Prim.objs, Option.orElse, Prim.vars, OExp.vars, OExp.unify, List.eraseDups,
  List.eraseDupsBy, List.eraseDupsBy.loop, consRow, RowCode.cons,
  RowCode.uncons, RowCode.cat, RowCode.uncat, RowCode.snoc, RowCode.unsnoc, RowCode.elems, elemsRow, RowCode.toList, RowCode.toNonEmpty,
  RowCode.alphaNonEmpty, RowCode.alphaNonEmptyConv, toListRow, toNonEmptyRow, alphaNonEmpty, alphaNonEmptyConv, List.lookup, σ₁, σ₂])

/-- A row whose meaning of its one argument is a coreflexive (`dom`, `ran`) relates a value only to itself. -/
theorem Sem.one_corefl {X Y A : Obj} {D : _root_.Rel (Obj.El X) (Obj.El Y) → _root_.Rel (Obj.El A) (Obj.El A)} (hD : ∀ T a b, D T a b → a = b) :
    ∀ ss a b, Sem.one D ss a b → a = b := by
  intro ss a b h; unfold Sem.one at h; split at h
  · split at h
    · exact hD _ _ _ h
    · exact (h : False).elim
  · exact (h : False).elim

/-- `Tm.instObj` of the rows `dom`, `ran` given their argument: one bind, as of any constructor with one part. -/
theorem Tm.instObj_dom (ph : List Rel.QAtomicType) (σ : List Obj) {A B : Obj} (R : Tm A B) :
    (Tm.dom R).instObj ph σ = (do return Tm.dom (← R.instObj ph σ)) := rfl

mutual
/-- `Obj.inst` keeps every object where `σ` keeps every placeholder, `σ[k] = ph[k]` wherever `ph[k]` is read: the
    `σ` of `callTm` at a constant generic over none of its object variables. -/
theorem _root_.Rel.Obj.inst_self {ph : List Rel.QAtomicType} {σ : List Obj}
    (hσ : ∀ t k, ph.idxOf? t = some k → σ.getD k (.atom t) = .atom t) : ∀ X : Obj, X.inst ph σ = X
  | .atom t => by cases t <;> simp only [Obj.inst] <;> split <;> simp_all
  | .prod a b | .sum a b => by simp only [Obj.inst, Obj.inst_self hσ a, Obj.inst_self hσ b]
  | .arr b | .set b | .nonEmpty b | .bag b | .vec _ b => by simp only [Obj.inst, Obj.inst_self hσ b]
  | .one => rfl
  | .fix F => by simp only [Obj.inst, PF.inst_self hσ F]

/-- `Obj.inst_self` at the constants of `F`. -/
theorem PF.inst_self {ph : List Rel.QAtomicType} {σ : List Obj}
    (hσ : ∀ t k, ph.idxOf? t = some k → σ.getD k (.atom t) = .atom t) : ∀ {b : Bool} (F : PF Obj b), F.inst ph σ = F
  | _, .one | _, .X _ => rfl
  | _, .const A => by simp only [PF.inst, Obj.inst_self hσ A]
  | _, .sum f g _ | _, .prod f g _ => by simp only [PF.inst, PF.inst_self hσ f, PF.inst_self hσ g]
end

/-- **`Tm.instObj` at objects it keeps is the identity**: where `Obj.inst ph σ` keeps every object (`Obj.inst_self`),
    `t` at them is `t` under the cast of its type, every node `fixed` included; so `(t.instObj ph σ)`'s meaning is
    `t`'s under that cast (`Tm.den_cast`). -/
theorem Tm.instObj_self {ph : List Rel.QAtomicType} {σ : List Obj} (h : ∀ X : Obj, X.inst ph σ = X) {A B : Obj}
    (t : Tm A B) : t.instObj ph σ = .ok (cast (by rw [h A, h B]) t) := by
  -- every node, `fixed` ones included, is itself over the same parts: one congruence per constructor
  induction t <;> simp only [Tm.instObj, Tm.instObj.fixed, *, and_self, dite_true] <;>
    dsimp only [bind, Except.bind, pure, Except.pure] <;> refine congrArg Except.ok ?_ <;> rw [eq_cast_iff_heq] <;>
    congr <;> simp [h, cast_heq]

/-- **Every row of `prims` with a converse row (`conv`) means that row's converse**, at all objects and arguments:
    `convTm`'s `prim` case. The rows are enumerated from `prims`, so a row given a `conv` it does not mean fails here. -/
theorem Prim.den_conv : ∀ r ∈ prims, ∀ s r', r.conv = some s → Prim.find? s = some r' →
    ∀ A B ss, Prim.den r' B A ss = (Prim.den r A B ss)° := by
  -- one goal per row or mapped list, whatever the order of `prims`; a row with no converse (`floatOps`, `arithOps`, …)
  -- closes at `cases hs`
  simp only [prims, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_nil_iff,
    false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (try intro _ (_ : _ ∈ _)); intro s r' hs hr'; first | cases hs | simp at hs
  all_goals simp [Prim.find?, prims, consRow, mapRow, lengthRow,
    sumRow, flatRow, foldIRow, starRow, domRow, pullRow, ranRow, nilRow, estRow, frontRow, ascRow, iascRow, distinctRow, lastByRow, sumByRow, groupsRow, elemsRow, setifyRow,
    toListRow, toNonEmptyRow, alphaNonEmpty, alphaNonEmptyConv, bagifyRow, castRow, ymdRow, sumsRow, floatRow] at hr'
  all_goals subst hr'
  all_goals
    intro A B ss
    funext b a; apply propext; rw [recip_apply, Prim.den_iff rfl, Prim.den_iff rfl]
    constructor
    all_goals
      rintro ⟨σ, hσ, ⟨rfl, rfl⟩, h⟩
      -- the converse row lists the variables in its own order: one, two in order, or the two swapped (`inr`/`inr°`);
      -- a row that is its own converse (`dom`, `ran`) means a coreflexive, so its two ends are one
      first
        | exact ⟨[σ₁ σ], by objs_simp, ⟨rfl, rfl⟩, h⟩
        | exact ⟨[σ₁ σ, σ₂ σ], by objs_simp, ⟨rfl, rfl⟩, h⟩
        | exact ⟨[σ₂ σ, σ₁ σ], by objs_simp, ⟨rfl, rfl⟩, h⟩
        | (obtain rfl : b = a := by
             first
               | exact Sem.one_corefl (D := fun T => 𝟙 _ ⊓ T ≫ T°) (by intro _ _ _ h; exact And.left h) ss _ _ h
               | exact (Sem.one_corefl (D := fun T => 𝟙 _ ⊓ T ≫ T°) (by intro _ _ _ h; exact And.left h) ss _ _ h).symm
               | exact Sem.one_corefl (D := fun T => 𝟙 _ ⊓ T° ≫ T°°) (by intro _ _ _ h; exact And.left h) ss _ _ h
               | exact (Sem.one_corefl (D := fun T => 𝟙 _ ⊓ T° ≫ T°°) (by intro _ _ _ h; exact And.left h) ss _ _ h).symm
           exact ⟨σ, hσ, ⟨rfl, rfl⟩, h⟩)

/-- What `convTm_den` needs of `t` under `ρ`, `δ` at the nodes whose converse `convTm` takes as given: a variable
    `convTm` reaches (`δ k`, on demand) is its own converse, a call naming its own converse (`c° = c`) has a
    self-converse body, any other call a `ConvOK` body at every demand of its arguments, a row is one of `prims`
    (whose `conv` `Prim.den_conv` checks). A closed variable (`δ k = false`) is conversed whole: no premise. -/
def Tm.ConvOK (ρ : Val) (δ : Dem) : {A B : Obj} → Tm A B → Prop
  | A, B, .var k => δ k = true → ρ k B A = (ρ k A B)°
  | _, _, .prim r => r ∈ prims
  | _, _, .comp R S => R.ConvOK ρ δ ∧ S.ConvOK ρ δ
  | _, _, .meet R S => R.ConvOK ρ δ ∧ S.ConvOK ρ δ
  | _, _, .join R S => R.ConvOK ρ δ ∧ S.ConvOK ρ δ
  | _, _, .diff R S => R.ConvOK ρ δ ∧ S.ConvOK ρ δ
  | _, _, .pair R S => R.ConvOK ρ δ ∧ S.ConvOK ρ δ
  | _, _, .arg f x => f.ConvOK ρ δ ∧ x.ConvOK ρ δ
  -- a call that names its own converse (`c° = c`, a theorem) has a body that is its own converse under every
  -- binding of the arguments; any other call's converse is its body's, so the body must be `ConvOK` there
  | A, B, .call ks c (some c') _ b =>
    if c' = c then ∃ h : B = A, ∀ ss, ((h ▸ b : Tm A A).den (Val.args ks ss))° = (h ▸ b : Tm A A).den (Val.args ks ss)
    else ∀ ss ds, b.ConvOK (Val.args ks ss) (Dem.args ks ds)
  | _, _, _ => True

theorem convTm_of_false {A B : Obj} {t : Tm A B} {δ ds} (h : t.dem δ ds = false) : convTm δ ds t = .ok (.conv t) := by
  rw [convTm.eq_def, if_pos h]; rfl

theorem conv_false_den (ρ : Val) {A B : Obj} {t : Tm A B} {δ ds} (u : Tm B A) (hu : convTm δ ds t = .ok u) (h : t.dem δ ds = false) :
    u.den ρ = (t.den ρ)° ∧ (t.dem δ ds = true → ∀ ss, u.argDen ρ ss = (t.argDen ρ ss)°) := by
  rw [convTm_of_false h] at hu; cases hu
  exact ⟨rfl, fun h' => absurd (h.symm.trans h') Bool.false_ne_true⟩

/-- `⟨X,Y⟩° = π₁X° ∩ π₂Y°`: the converse `convTm` and `convProj` build for a pair. -/
theorem recip_rpair {α β γ : Type} (X : _root_.Rel γ α) (Y : _root_.Rel γ β) :
    (graph Prod.fst ≫ X° ⊓ graph Prod.snd ≫ Y°) = (rpair X Y)° :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨⟨_, e1, h1⟩, ⟨_, e2, h2⟩⟩ => ⟨e1 ▸ h1, e2 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩⟩

/-- `convArgTm` means the converse of the spine wherever `x'` means `x`'s: `r x°` by `Prim.convArg_ok`, else `(f x)°`. -/
theorem convArgTm_den (ρ : Val) {δ : Dem} {A B C D : Obj} (f : Tm A B) (x : Tm C D) (x' : Except String (Tm D C))
    (hf : f.ConvOK ρ δ) (hx : ∀ u, x' = .ok u → u.den ρ = (x.den ρ)°) :
    (convArgTm f x x').den ρ = ((Tm.arg f x).den ρ)° ∧
      ∀ ss, (convArgTm f x x').argDen ρ ss = ((Tm.arg f x).argDen ρ ss)° := by
  unfold convArgTm; split
  · next r u =>
    split
    · next hc =>
      have e : ∀ ss, Prim.den r B A (⟨D, C, u.den ρ⟩ :: ss) = (Prim.den r A B (⟨C, D, x.den ρ⟩ :: ss))° := fun ss => by
        rw [hx u rfl]; exact Prim.convArg_ok r hf hc A B C D (x.den ρ) ss
      exact ⟨e [], e⟩
    · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩

macro "noproj" : tactic => `(tactic| (intro A₁ A₂ h p hp; cases h <;> (dsimp only at hp; unfold convProj at hp; cases hp)))
macro "noconv" : tactic => `(tactic| (intro u hu; rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu))

theorem convTm_den (ρ : Val) : ∀ {A B : Obj} (t : Tm A B) (δ : Dem) (ds : List Bool), t.ConvOK ρ δ →
    (∀ u, convTm δ ds t = .ok u → u.den ρ = (t.den ρ)° ∧ (t.dem δ ds = true → ∀ ss, u.argDen ρ ss = (t.argDen ρ ss)°)) ∧
    (∀ A₁ A₂ (h : A = .prod A₁ A₂) p, convProj δ (h ▸ t) = .ok p → p.den ρ = ((h ▸ t).den ρ)°) := by
  intro A B t δ ds
  induction t generalizing ρ δ ds with
  | val _ | uni _ | zero | ldiv _ _ _ _ _ _ _ _ | rdiv _ _ _ _ _ _ _ _
  | nu _ _ _ _ _ | mu _ _ _ _ _ =>
    exact fun _ => ⟨fun u hu => conv_false_den ρ u hu rfl, by noproj⟩
  | top _ _ | lam _ _ | mem | pi _ _ _ _ | foldr _ _ _ _ | fold _ _ _ _
  | hylo _ _ _ _ => exact fun _ => ⟨by noconv, by noproj⟩
  -- an injection's or `α`'s converse is `conv` of it, which runs on demand (`Tm.dem`), and its converse it
  | inl | inr | alpha _ _ => exact fun _ => ⟨fun u hu => by
      rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu; exact ⟨rfl, fun _ _ => rfl⟩, by noproj⟩
  | conv R _ =>
    refine fun _ => ⟨fun u hu => ?_, by noproj⟩
    by_cases h : (Tm.conv R).dem δ ds = false
    · exact conv_false_den ρ u hu h
    · cases R <;> simp [Tm.dem] at h <;>
        (rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu; exact ⟨rfl, fun _ _ => rfl⟩)
  | id =>
    refine fun _ => ⟨fun u hu => ?_, by noproj⟩
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu
    exact ⟨funext fun _ => funext fun _ => propext ⟨Eq.symm, Eq.symm⟩, fun _ _ => rfl⟩
  | outl =>
    refine fun _ => ⟨by noconv, fun A₁ A₂ h p hp => ?_⟩
    cases h; dsimp only at hp ⊢; unfold convProj at hp; cases hp; exact Relation.eq_comp
  | outr =>
    refine fun _ => ⟨by noconv, fun A₁ A₂ h p hp => ?_⟩
    cases h; dsimp only at hp ⊢; unfold convProj at hp; cases hp; exact Relation.eq_comp
  | @var A B k =>
    refine fun hok => ⟨fun u hu => ?_, by noproj⟩
    by_cases hd : (Tm.var k : Tm A B).dem δ ds = false
    · exact conv_false_den ρ u hu hd
    rw [convTm.eq_def, if_neg hd] at hu; cases hu; exact ⟨hok (by simpa [Tm.dem] using hd), fun _ _ => rfl⟩
  | prim r =>
    refine fun hok => ⟨fun u hu => ?_, by noproj⟩
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; dsimp only at hu
    split at hu
    · rename_i r' hr'; cases hu
      cases hc : r.conv with
      | none => rw [hc] at hr'; cases hr'
      | some s =>
        rw [hc] at hr'
        have e := Prim.den_conv r hok s r' hc hr'
        exact ⟨e _ _ [], fun _ ss => e _ _ ss⟩
    -- no converse row: the lazy `r°` itself
    · cases hu; exact ⟨rfl, fun _ _ => rfl⟩
  | @call A B ks c cv os b ih =>
    refine fun hok => ⟨fun u hu => ?_, by noproj⟩
    by_cases hd : (Tm.call ks c cv os b : Tm A B).dem δ ds = false
    · exact conv_false_den ρ u hu hd
    rw [convTm.eq_def, if_neg hd] at hu; dsimp only at hu
    cases cv with
    | none => dsimp only at hu; cases hu
    | some c' =>
      dsimp only at hu
      by_cases e : c' = c
      · subst e
        rw [if_pos rfl] at hu
        by_cases h : B = A
        · subst h
          rw [dif_pos rfl] at hu; cases hu
          unfold Tm.ConvOK at hok; rw [if_pos rfl] at hok
          obtain ⟨_, hs⟩ := hok
          exact ⟨(hs []).symm, fun _ ss => (hs ss).symm⟩
        · rw [dif_neg h] at hu; cases hu
      · rw [if_neg e] at hu
        have hok' : ∀ ss, b.ConvOK (Val.args ks ss) (Dem.args ks ds) := by
          unfold Tm.ConvOK at hok; rw [if_neg e] at hok; exact fun ss => hok ss ds
        cases hb : convTm (Dem.args ks ds) [] b with
        | error l => simp only [hb] at hu; cases hu
        | ok u₁ =>
          simp only [hb] at hu; cases hu
          exact ⟨((ih (Val.args ks []) (Dem.args ks ds) [] (hok' [])).1 u₁ hb).1,
            fun _ ss => ((ih (Val.args ks ss) (Dem.args ks ds) [] (hok' ss)).1 u₁ hb).1⟩
  | arg f x ihf ihx =>
    refine fun hok => ⟨fun u hu => ?_, by noproj⟩
    by_cases hd : (Tm.arg f x).dem δ ds = false
    · exact conv_false_den ρ u hu hd
    rw [convTm.eq_def, if_neg hd] at hu; dsimp only at hu
    by_cases hd' : f.dem δ (x.dem δ [] :: ds) = true
    case neg => rw [if_neg hd'] at hu; cases hu
    rw [if_pos hd'] at hu
    cases hf : convTm δ (x.dem δ [] :: ds) f with
    | error l => simp only [hf] at hu; cases hu
    | ok f' =>
      -- `convTm`'s match on `f'` is dependent, so `split` cannot see it: case on `f'`, each branch's bind reduced
      simp only [hf] at hu
      cases f' <;> (have hu := Except.ok.inj hu; subst hu) <;>
        first
          | exact ⟨((ihf ρ δ (x.dem δ [] :: ds) hok.1).1 _ hf).2 hd' _, fun _ _ => ((ihf ρ δ (x.dem δ [] :: ds) hok.1).1 _ hf).2 hd' _⟩
          | exact (fun h => ⟨h.1, fun _ => h.2⟩) (convArgTm_den ρ f x _ hok.1 fun u hu => ((ihx ρ δ [] hok.2).1 u hu).1)
  | comp R S ihR ihS =>
    refine fun hok => ⟨fun u hu => ?_, fun A₁ A₂ h p hp => ?_⟩
    · by_cases hd : (Tm.comp R S).dem δ ds = false
      · exact conv_false_den ρ u hu hd
      rw [convTm.eq_def, if_neg hd] at hu
      cases hS : convTm δ [] S with
      | error l => simp only [hS] at hu; cases hu
      | ok s =>
        cases hR : convTm δ [] R with
        | error l => simp only [hS, hR] at hu; cases hu
        | ok r =>
          simp only [hS, hR] at hu; cases hu
          have hs : s.den ρ = (S.den ρ)° := ((ihS ρ δ [] hok.2).1 _ hS).1
          have hr : r.den ρ = (R.den ρ)° := ((ihR ρ δ [] hok.1).1 _ hR).1
          refine ⟨?_, fun _ _ => rfl⟩
          show s.den ρ ≫ r.den ρ = _; rw [hs, hr]; exact Relation.flip_comp.symm
    · cases h; dsimp only at hp ⊢; unfold convProj at hp
      cases hS : convTm δ [] S with
      | error l => simp only [hS] at hp; cases hp
      | ok s =>
        by_cases hl : s.lazyHead δ = true
        · rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_pos hl] at hp; cases hp
        cases hR : convProj δ R with
        | error l => rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_neg hl, hR] at hp; cases hp
        | ok x =>
          rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_neg hl, hR] at hp; cases hp
          have hs : s.den ρ = (S.den ρ)° := ((ihS ρ δ [] hok.2).1 _ hS).1
          rw [Proj.den_pre, hs, (ihR ρ δ [] hok.1).2 _ _ rfl x hR]; exact Relation.flip_comp.symm
  | join R S ihR ihS | diff R S ihR ihS =>
    refine fun hok => ⟨fun u hu => ?_, by noproj⟩
    -- `join` needs keys where either operand does, `diff` where `R` does (`Tm.dem`): the alternative of `hu`'s term
    first
      | (by_cases hd : (Tm.join R S).dem δ ds = false
         · exact conv_false_den ρ u hu hd
         rw [convTm.eq_def, if_neg hd] at hu)
      | (by_cases hd : (Tm.diff R S).dem δ ds = false
         · exact conv_false_den ρ u hu hd
         rw [convTm.eq_def, if_neg hd] at hu)
    cases hR : convTm δ [] R with
    | error l => simp only [hR] at hu; cases hu
    | ok r =>
      cases hS : convTm δ [] S with
      | error l => simp only [hS, hR] at hu; cases hu
      | ok s =>
        simp only [hS, hR] at hu; cases hu
        have hs : s.den ρ = (S.den ρ)° := ((ihS ρ δ [] hok.2).1 _ hS).1
        have hr : r.den ρ = (R.den ρ)° := ((ihR ρ δ [] hok.1).1 _ hR).1
        refine ⟨?_, fun _ _ => rfl⟩
        first
          | (show r.den ρ ⊔ s.den ρ = _; rw [hs, hr]; rfl)
          | (show sdiff (r.den ρ) (s.den ρ) = _; rw [hs, hr]; rfl)
  | @meet A' _ R S ihR ihS =>
    refine fun hok => ⟨fun u hu => ?_, fun A₁ A₂ h p hp => ?_⟩
    · by_cases hd : (Tm.meet R S).dem δ ds = false
      · exact conv_false_den ρ u hu hd
      rw [convTm.eq_def, if_neg hd] at hu
      cases hR : convTm δ [] R with
      | ok r =>
        cases hS : convTm δ [] S with
        | ok s =>
          simp only [hR, hS] at hu; cases hu
          have hs : s.den ρ = (S.den ρ)° := ((ihS ρ δ [] hok.2).1 _ hS).1
          have hr : r.den ρ = (R.den ρ)° := ((ihR ρ δ [] hok.1).1 _ hR).1
          refine ⟨?_, fun _ _ => rfl⟩
          show r.den ρ ⊓ s.den ρ = _; rw [hs, hr]; rfl
        | error l =>
          simp only [hR, hS] at hu
          clear hR hS hd
          cases A' with
          | prod A₁ A₂ =>
            dsimp only at hu
            cases hx : convProj δ R with
            | error _ => simp [hx] at hu
            | ok x =>
              cases hy : convProj δ S with
              | error _ => simp [hx, hy] at hu
              | ok y =>
                cases hm : Proj.meet x y with
                | inr _ => simp [hx, hy, hm] at hu
                | inl t =>
                  simp only [hx, hy, hm] at hu; cases hu
                  refine ⟨?_, fun _ => Proj.meet_argDen _ _ _ hm ρ⟩
                  rw [(Proj.den_meet ρ x y).1 _ hm, (ihR ρ δ [] hok.1).2 _ _ rfl x hx, (ihS ρ δ [] hok.2).2 _ _ rfl y hy]; rfl
          | _ => simp at hu
      | error l =>
        simp only [hR] at hu
        clear hR hd
        cases A' with
        | prod A₁ A₂ =>
          dsimp only at hu
          cases hx : convProj δ R with
          | error _ => simp [hx] at hu
          | ok x =>
            cases hy : convProj δ S with
            | error _ => simp [hx, hy] at hu
            | ok y =>
              cases hm : Proj.meet x y with
              | inr _ => simp [hx, hy, hm] at hu
              | inl t =>
                simp only [hx, hy, hm] at hu; cases hu
                refine ⟨?_, fun _ => Proj.meet_argDen _ _ _ hm ρ⟩
                rw [(Proj.den_meet ρ x y).1 _ hm, (ihR ρ δ [] hok.1).2 _ _ rfl x hx, (ihS ρ δ [] hok.2).2 _ _ rfl y hy]; rfl
        | _ => simp at hu
    · cases h; dsimp only at hp ⊢; unfold convProj at hp
      cases hx : convProj δ R with
      | error l => simp only [hx] at hp; cases hp
      | ok x =>
        cases hy : convProj δ S with
        | error l => simp only [hx, hy] at hp; cases hp
        | ok y =>
          cases hm : Proj.meet x y with
          | inl _ => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
          | inr z =>
            rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
            rw [(Proj.den_meet ρ x y).2 _ hm, (ihR ρ δ [] hok.1).2 _ _ rfl x hx, (ihS ρ δ [] hok.2).2 _ _ rfl y hy]; rfl
  | @pair A' _ _ R S ihR ihS =>
    refine fun hok => ⟨fun u hu => ?_, fun A₁ A₂ h p hp => ?_⟩
    · by_cases hd : (Tm.pair R S).dem δ ds = false
      · exact conv_false_den ρ u hu hd
      rw [convTm.eq_def, if_neg hd] at hu
      cases hR : convTm δ [] R with
      | ok r =>
        have hr := ((ihR ρ δ [] hok.1).1 _ hR).1
        cases hS : convTm δ [] S with
        | ok s =>
          have hs : s.den ρ = (S.den ρ)° := ((ihS ρ δ [] hok.2).1 _ hS).1
          simp only [hR, hS] at hu; cases hu
          refine ⟨?_, fun _ _ => rfl⟩
          show graph Prod.fst ≫ r.den ρ ⊓ graph Prod.snd ≫ s.den ρ = _; rw [hr, hs]; exact recip_rpair _ _
        | error l =>
          simp only [hR, hS] at hu; cases hu
          refine ⟨?_, fun _ _ => rfl⟩
          -- `⟨π₁R°,π₂⟩τ(S)π₁`: `(b,c) ↦ (a,c) ↦ a` with `a R b` and `a S c`
          simp only [pairTest, ↓Tm.dom_den, Tm.dom_den, Tm.den]
          show rpair (graph Prod.fst ≫ r.den ρ) (graph Prod.snd) ≫
            ((𝟙 _ ⊓ (graph Prod.snd ⊓ graph Prod.fst ≫ S.den ρ) ≫ (graph Prod.snd ⊓ graph Prod.fst ≫ S.den ρ)°) ≫
              graph Prod.fst) = _
          rw [hr]; funext q a; apply propext
          simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, graph, rpair, Prod.exists,
            Prod.mk.injEq]
          constructor
          · rintro ⟨a1, c1, ⟨⟨b, rfl, h1⟩, rfl⟩, a2, c2, ⟨⟨rfl, rfl⟩, w, ⟨rfl, x, rfl, h2⟩, -⟩, rfl⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨a, q.2, ⟨⟨q.1, rfl, h1⟩, rfl⟩, a, q.2, ⟨⟨rfl, rfl⟩, q.2, ⟨rfl, a, rfl, h2⟩, rfl, a, rfl, h2⟩, rfl⟩
      | error l =>
        cases hS : convTm δ [] S with
        | ok s =>
          have hs : s.den ρ = (S.den ρ)° := ((ihS ρ δ [] hok.2).1 _ hS).1
          simp only [hR, hS] at hu; cases hu
          refine ⟨?_, fun _ _ => rfl⟩
          -- `⟨π₁,π₂S°⟩ swap τ(R) swap π₂`: `(b,c) ↦ (b,a) ↦ (a,b) ↦ (b,a) ↦ a` with `a S c` and `a R b`
          simp only [pairTest, ↓Tm.dom_den, Tm.dom_den, Tm.den]
          show rpair (graph Prod.fst) (graph Prod.snd ≫ s.den ρ) ≫
            (rpair (graph Prod.snd) (graph Prod.fst) ≫
              ((𝟙 _ ⊓ (graph Prod.snd ⊓ graph Prod.fst ≫ R.den ρ) ≫ (graph Prod.snd ⊓ graph Prod.fst ≫ R.den ρ)°) ≫
                (rpair (graph Prod.snd) (graph Prod.fst) ≫ graph Prod.snd))) = _
          rw [hs]; funext q a; apply propext
          simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, graph, rpair, Prod.exists,
            Prod.mk.injEq]
          constructor
          · rintro ⟨b1, a1, ⟨rfl, c, rfl, h2⟩, a2, b2, ⟨rfl, rfl⟩, a3, b3, ⟨⟨rfl, rfl⟩, w, ⟨rfl, x, rfl, h1⟩, -⟩,
              b4, a4, ⟨rfl, rfl⟩, rfl⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨q.1, a, ⟨rfl, q.2, rfl, h2⟩, a, q.1, ⟨rfl, rfl⟩, a, q.1,
              ⟨⟨rfl, rfl⟩, q.1, ⟨rfl, a, rfl, h1⟩, rfl, a, rfl, h1⟩, q.1, a, ⟨rfl, rfl⟩, rfl⟩
        | error l' =>
          simp only [hR, hS] at hu
          clear hR hS hd
          cases A' with
          | prod A₁ A₂ =>
            dsimp only at hu
            cases hx : convProj δ R with
            | error _ => simp [hx] at hu
            | ok x =>
              cases hy : convProj δ S with
              | error _ => simp [hx, hy] at hu
              | ok y =>
                cases hm : Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
                | inr _ => simp [hx, hy, hm] at hu
                | inl t =>
                  simp only [hx, hy, hm] at hu; cases hu
                  refine ⟨?_, fun _ => Proj.meet_argDen _ _ _ hm ρ⟩
                  rw [(Proj.den_meet ρ _ _).1 _ hm, Proj.den_pre, Proj.den_pre, (ihR ρ δ [] hok.1).2 _ _ rfl x hx,
                    (ihS ρ δ [] hok.2).2 _ _ rfl y hy]
                  exact recip_rpair _ _
          | _ => simp at hu
    · cases h; dsimp only at hp ⊢; unfold convProj at hp
      cases hx : convProj δ R with
      | error l => simp only [hx] at hp; cases hp
      | ok x =>
        cases hy : convProj δ S with
        | error l => simp only [hx, hy] at hp; cases hp
        | ok y =>
          cases hm : Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
          | inl _ => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
          | inr z =>
            rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
            rw [(Proj.den_meet ρ _ _).2 _ hm, Proj.den_pre, Proj.den_pre, (ihR ρ δ [] hok.1).2 _ _ rfl x hx,
              (ihS ρ δ [] hok.2).2 _ _ rfl y hy]
            exact recip_rpair _ _

/-- **The converse node of the plan** (den-functor design 3.1, row `conv`): `t°` pushed to the leaves by `convTm` where
    that runs, else `t°` whole. `build` (`Pre.conv`) also closes a lazy leaf with a universe (step 6), and `convPre`
    keeps `R°` whole over a parameter run on demand, a `Form` bit `Tm.var` lacks: here `ConvOK`'s `var` clause. -/
def Tm.convPlan {A B : Obj} (δ : Dem) (t : Tm A B) : Tm B A :=
  match convTm δ [] t with | .ok u => u | .error _ => .conv t

/-- `convPlan` keeps the meaning at every demand `δ`, wherever `t` is `ConvOK` (`convTm_den`). -/
theorem Tm.convPlan_den (ρ : Val) (δ : Dem) {A B : Obj} (t : Tm A B) (h : t.ConvOK ρ δ) :
    (t.convPlan δ).den ρ = (t.den ρ)° := by
  unfold Tm.convPlan; split
  · next u hu => exact ((convTm_den ρ t δ [] h).1 u hu).1
  · rfl

/-! ### `convTm` through `Tm.instObj`: a call's converse body means the converse of its body

`convOf` takes the converse of a definition's body at the placeholders, and `callTm` instantiates both at the
call's objects. `convTm` reads its term's objects (a `meet` or `pair` over a product source tries `convProj`), so
`convTm` of the instantiated body may take another branch; what holds is that the instantiated converse means the
converse of the instantiated body (`convTm_instObj_den`), which is what `Tm.ConvOK` asks of a `callCv`. -/

theorem bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b :=
  match x with
  | .error _ => ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | .ok a => ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

theorem pure_ok_iff {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- A node `Tm.instObj.fixed` keeps: `σ` keeps its objects and the node is `t` itself, moved along that equality.
    Stated for any `X Y`, because at an atom in `varAtoms` (a float) `Obj.inst` does not reduce. -/
theorem fixed_ok (ph : List Rel.QAtomicType) (σ : List Obj) {X Y : Obj} {t : Tm X Y} {t'}
    (h : Tm.instObj.fixed ph σ t = .ok t') :
    ∃ e : X.inst ph σ = X ∧ Y.inst ph σ = Y, t' = cast (by rw [e.1, e.2]) t := by
  unfold Tm.instObj.fixed at h; split at h
  · rename_i e; exact ⟨e, (pure_ok_iff.1 h).symm⟩
  · cases h

/-- `fixed_ok` backwards (`Tm.instObj.back`). -/
theorem back_ok (ph : List Rel.QAtomicType) (σ : List Obj) {X Y : Obj} {t : Tm (X.inst ph σ) (Y.inst ph σ)} {t'}
    (h : Tm.instObj.back ph σ t = .ok t') :
    ∃ e : X.inst ph σ = X ∧ Y.inst ph σ = Y, t' = cast (by rw [e.1, e.2]) t := by
  unfold Tm.instObj.back at h; split at h
  · rename_i e; exact ⟨e, (pure_ok_iff.1 h).symm⟩
  · cases h

/-- `p` at the objects `σ`: its term's `Tm.instObj`. -/
def Proj.instObj (ph : List Rel.QAtomicType) (σ : List Obj) {B A₁ A₂ : Obj} :
    Proj B A₁ A₂ → Except String (Proj (B.inst ph σ) (A₁.inst ph σ) (A₂.inst ph σ))
  | .inl z => return .inl (← z.instObj ph σ)
  | .inr z => return .inr (← z.instObj ph σ)

theorem Proj.instObj_pre (ph : List Rel.QAtomicType) (σ : List Obj) {C B A₁ A₂ : Obj} (s : Tm C B) (x : Proj B A₁ A₂) {p'}
    (h : (Proj.pre s x).instObj ph σ = .ok p') :
    ∃ s' x', s.instObj ph σ = .ok s' ∧ x.instObj ph σ = .ok x' ∧ p' = Proj.pre s' x' := by
  rcases x with z | z <;> simp only [Proj.pre, Proj.instObj, Tm.instObj, bind_ok_iff, pure_ok_iff] at h <;>
    obtain ⟨_, ⟨s', hs, z', hz, rfl⟩, rfl⟩ := h
  · exact ⟨s', .inl z', hs, by simp only [Proj.instObj, hz]; rfl, rfl⟩
  · exact ⟨s', .inr z', hs, by simp only [Proj.instObj, hz]; rfl, rfl⟩

theorem Proj.instObj_meet_inl (ph : List Rel.QAtomicType) (σ : List Obj) {B A₁ A₂ : Obj} (x y : Proj B A₁ A₂) {t} (hm : Proj.meet x y = .inl t)
    {t'} (ht : t.instObj ph σ = .ok t') :
    ∃ x' y', x.instObj ph σ = .ok x' ∧ y.instObj ph σ = .ok y' ∧ Proj.meet x' y' = .inl t' := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [Proj.meet, reduceCtorEq, Sum.inl.injEq] at hm <;>
    subst hm <;> simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht <;> obtain ⟨a, ha, b, hb, rfl⟩ := ht
  · exact ⟨.inl a, .inr b, by simp only [Proj.instObj, ha]; rfl, by simp only [Proj.instObj, hb]; rfl, rfl⟩
  · exact ⟨.inr b, .inl a, by simp only [Proj.instObj, hb]; rfl, by simp only [Proj.instObj, ha]; rfl, rfl⟩

theorem Proj.instObj_meet_inr (ph : List Rel.QAtomicType) (σ : List Obj) {B A₁ A₂ : Obj} (x y : Proj B A₁ A₂) {z} (hm : Proj.meet x y = .inr z)
    {z'} (hz : z.instObj ph σ = .ok z') :
    ∃ x' y', x.instObj ph σ = .ok x' ∧ y.instObj ph σ = .ok y' ∧ Proj.meet x' y' = .inr z' := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [Proj.meet, reduceCtorEq, Sum.inr.injEq] at hm <;>
    subst hm <;> simp only [Proj.instObj, Tm.instObj, bind_ok_iff, pure_ok_iff] at hz <;>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hz
  · exact ⟨.inl a, .inl b, by simp only [Proj.instObj, ha]; rfl, by simp only [Proj.instObj, hb]; rfl, rfl⟩
  · exact ⟨.inr a, .inr b, by simp only [Proj.instObj, ha]; rfl, by simp only [Proj.instObj, hb]; rfl, rfl⟩

/-- `conv_false_den` through `Tm.instObj`: a term that needs no keys is conversed whole. -/
theorem inst_false_den (ph : List Rel.QAtomicType) (σ : List Obj) (ρ : Val) {A B : Obj} {t : Tm A B} {t' : Tm (A.inst ph σ) (B.inst ph σ)} {u : Tm B A}
    {u' : Tm (B.inst ph σ) (A.inst ph σ)} {δ ds} (h : t.dem δ ds = false) (hu : convTm δ ds t = .ok u) (hu' : u.instObj ph σ = .ok u')
    (ht : t.instObj ph σ = .ok t') :
    u'.den ρ = (t'.den ρ)° ∧ (t.dem δ ds = true → ∀ ss, u'.argDen ρ ss = (t'.argDen ρ ss)°) := by
  rw [convTm_of_false h] at hu; cases hu
  simp only [Tm.instObj, bind_ok_iff, pure_ok_iff, ht, Except.ok.injEq, exists_eq_left'] at hu'
  subst hu'; exact ⟨rfl, fun h' => absurd (h.symm.trans h') Bool.false_ne_true⟩

/-- `convArgTm_den` at the objects `σ`: the instance of `convArgTm f x x₀` means the converse of the instantiated
    spine wherever the instance of `x₀` means that of `x`. -/
theorem convArgTm_instObj_den (ph : List Rel.QAtomicType) (σ : List Obj) (ρ : Val) {δ : Dem} {A B C D : Obj}
    (f : Tm A B) (x : Tm C D) (x₀ : Except String (Tm D C)) {F' : Tm (A.inst ph σ) (B.inst ph σ)}
    {x' : Tm (C.inst ph σ) (D.inst ph σ)} {u' : Tm (B.inst ph σ) (A.inst ph σ)}
    (hF : f.instObj ph σ = .ok F') (hx : x.instObj ph σ = .ok x') (hok : (Tm.arg F' x').ConvOK ρ δ)
    (hxc : ∀ u u'', x₀ = .ok u → u.instObj ph σ = .ok u'' → u''.den ρ = (x'.den ρ)°)
    (hu' : (convArgTm f x x₀).instObj ph σ = .ok u') :
    u'.den ρ = ((Tm.arg F' x').den ρ)° ∧ ∀ ss, u'.argDen ρ ss = ((Tm.arg F' x').argDen ρ ss)° := by
  unfold convArgTm at hu'; split at hu'
  · next r u =>
    simp only [Tm.instObj, pure_ok_iff] at hF; subst hF
    split at hu'
    · next hc =>
      simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
      obtain ⟨_, rfl, u'', hu'', rfl⟩ := hu'
      have e : ∀ ss, Prim.den r (B.inst ph σ) (A.inst ph σ) (⟨D.inst ph σ, C.inst ph σ, u''.den ρ⟩ :: ss) =
          (Prim.den r (A.inst ph σ) (B.inst ph σ) (⟨C.inst ph σ, D.inst ph σ, x'.den ρ⟩ :: ss))° := fun ss => by
        rw [hxc u u'' rfl hu'']; exact Prim.convArg_ok r hok.1 hc _ _ _ _ (x'.den ρ) ss
      exact ⟨e [], e⟩
    · simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
      obtain ⟨_, ⟨f', hf', x'', hx', rfl⟩, rfl⟩ := hu'
      cases hf'; rw [hx] at hx'; cases hx'
      exact ⟨rfl, fun _ => rfl⟩
  · simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
    obtain ⟨_, ⟨f', hf', x'', hx', rfl⟩, rfl⟩ := hu'
    rw [hF] at hf'; cases hf'; rw [hx] at hx'; cases hx'
    exact ⟨rfl, fun _ => rfl⟩

macro "noproj'" : tactic =>
  `(tactic| (intro A₁ A₂ h p p' hp hp'; cases h <;> (dsimp only at hp; unfold convProj at hp; cases hp)))
macro "noconv'" : tactic =>
  `(tactic| (intro u u' hu hu'; rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu))

/-- **`convTm_den` at the objects `σ`**: `u = convTm t`, both instantiated (`Tm.instObj ph σ`), `u` means the converse
    of `t` wherever the instantiated `t` is `ConvOK`; and the same of `convProj`. Every constructor `instObj`
    handles, by the case of `convTm` the term at the placeholders took. -/
theorem convTm_instObj_den (ph : List Rel.QAtomicType) (σ : List Obj) (ρ : Val) : ∀ {A B : Obj} (t : Tm A B) (δ : Dem) (ds : List Bool) (t' : Tm (A.inst ph σ) (B.inst ph σ)),
    t.instObj ph σ = .ok t' → t'.ConvOK ρ δ →
    (∀ u u', convTm δ ds t = .ok u → u.instObj ph σ = .ok u' →
      u'.den ρ = (t'.den ρ)° ∧ (t.dem δ ds = true → ∀ ss, u'.argDen ρ ss = (t'.argDen ρ ss)°)) ∧
    (∀ A₁ A₂ (h : A = .prod A₁ A₂) p p', convProj δ (h ▸ t) = .ok p → p.instObj ph σ = .ok p' →
      p'.den ρ = ((h ▸ t' : Tm ((Obj.prod A₁ A₂).inst ph σ) (B.inst ph σ)).den ρ)°) := by
  intro A B t δ ds
  induction t generalizing ρ δ ds with
  | val _ | uni _ | zero | ldiv _ _ _ _ _ _ _ _ | rdiv _ _ _ _ _ _ _ _
  | nu _ _ _ _ _ | mu _ _ _ _ _ =>
    exact fun t' ht _ => ⟨fun u u' hu hu' => inst_false_den ph σ ρ rfl hu hu' ht, by noproj'⟩
  | top _ _ | lam _ _ | mem | pi _ _ _ _ | foldr _ _ _ _ | fold _ _ _ _
  | hylo _ _ _ _ => exact fun _ _ _ => ⟨by noconv', by noproj'⟩
  | id =>
    refine fun t' ht _ => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu
    simp only [Tm.instObj, pure_ok_iff] at ht hu'; subst ht hu'
    exact ⟨funext fun _ => funext fun _ => propext ⟨Eq.symm, Eq.symm⟩, fun _ _ => rfl⟩
  | alpha _ _ =>
    refine fun t' ht _ => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu
    simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht hu'; obtain ⟨_, ha, rfl⟩ := hu'
    cases ha.symm.trans ht; exact ⟨rfl, fun _ _ => rfl⟩
  | inl | inr =>
    refine fun t' ht _ => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu
    simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht hu'; obtain ⟨_, rfl, rfl⟩ := hu'; subst ht
    exact ⟨rfl, fun _ _ => rfl⟩
  | conv R _ =>
    refine fun t' ht _ => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    by_cases hd : (Tm.conv R).dem δ ds = false
    · exact inst_false_den ph σ ρ hd hu hu' ht
    cases R <;> simp [Tm.dem] at hd <;>
      (rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; cases hu
       simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht hu'
       -- `α` keeps its objects (`Tm.instObj.fixed`), so its instance is the one `ht` and `hu'` share
       first
       | (obtain ⟨_, rfl, rfl⟩ := ht; subst hu'; exact ⟨rfl, fun _ _ => rfl⟩)
       | (obtain ⟨_, ha, rfl⟩ := ht; cases ha.symm.trans hu'; exact ⟨rfl, fun _ _ => rfl⟩))
  | outl =>
    refine fun t' ht _ => ⟨by noconv', fun A₁ A₂ h p p' hp hp' => ?_⟩
    cases h; dsimp only at hp ⊢; unfold convProj at hp; cases hp
    simp only [Tm.instObj, Proj.instObj, bind_ok_iff, pure_ok_iff] at ht hp'
    obtain ⟨_, rfl, rfl⟩ := hp'; subst ht; exact Relation.eq_comp
  | outr =>
    refine fun t' ht _ => ⟨by noconv', fun A₁ A₂ h p p' hp hp' => ?_⟩
    cases h; dsimp only at hp ⊢; unfold convProj at hp; cases hp
    simp only [Tm.instObj, Proj.instObj, bind_ok_iff, pure_ok_iff] at ht hp'
    obtain ⟨_, rfl, rfl⟩ := hp'; subst ht; exact Relation.eq_comp
  | @var A B k =>
    refine fun t' ht hok => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    by_cases hd : (Tm.var k : Tm A B).dem δ ds = false
    · exact inst_false_den ph σ ρ hd hu hu' ht
    rw [convTm.eq_def, if_neg hd] at hu; cases hu
    simp only [Tm.instObj, pure_ok_iff] at ht hu'; subst ht hu'; exact ⟨hok (by simpa [Tm.dem] using hd), fun _ _ => rfl⟩
  | prim r =>
    refine fun t' ht hok => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    simp only [Tm.instObj, pure_ok_iff] at ht; subst ht
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])] at hu; dsimp only at hu
    split at hu
    · rename_i r' hr'; cases hu
      simp only [Tm.instObj, pure_ok_iff] at hu'; subst hu'
      cases hc : r.conv with
      | none => rw [hc] at hr'; cases hr'
      | some s =>
        rw [hc] at hr'
        have e := Prim.den_conv r hok s r' hc hr'
        exact ⟨e _ _ [], fun _ ss => e _ _ ss⟩
    · cases hu; simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'; obtain ⟨_, rfl, rfl⟩ := hu'
      exact ⟨rfl, fun _ _ => rfl⟩
  | @call A B ks c cv os b ih =>
    refine fun t' ht hok => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    by_cases hd : (Tm.call ks c cv os b : Tm A B).dem δ ds = false
    · exact inst_false_den ph σ ρ hd hu hu' ht
    rw [convTm.eq_def, if_neg hd] at hu; dsimp only at hu
    simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht
    obtain ⟨b', hb, rfl⟩ := ht
    cases cv with
    | none => dsimp only at hu; cases hu
    | some c' =>
      dsimp only at hu
      by_cases e : c' = c
      · subst e
        rw [if_pos rfl] at hu
        by_cases h : B = A
        · subst h
          rw [dif_pos rfl] at hu; cases hu
          simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
          obtain ⟨b'', hb'', rfl⟩ := hu'
          rw [hb] at hb''; cases hb''
          unfold Tm.ConvOK at hok; rw [if_pos rfl] at hok
          obtain ⟨_, hs⟩ := hok
          exact ⟨(hs []).symm, fun _ ss => (hs ss).symm⟩
        · rw [dif_neg h] at hu; cases hu
      · rw [if_neg e] at hu
        have hok' : ∀ ss, b'.ConvOK (Val.args ks ss) (Dem.args ks ds) := by
          unfold Tm.ConvOK at hok; rw [if_neg e] at hok; exact fun ss => hok ss ds
        cases hc : convTm (Dem.args ks ds) [] b with
        | error l => simp only [hc] at hu; cases hu
        | ok u₁ =>
          simp only [hc] at hu; cases hu
          simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
          obtain ⟨u₁', hu₁', rfl⟩ := hu'
          exact ⟨((ih (Val.args ks []) (Dem.args ks ds) [] _ hb (hok' [])).1 u₁ u₁' hc hu₁').1,
            fun _ ss => ((ih (Val.args ks ss) (Dem.args ks ds) [] _ hb (hok' ss)).1 u₁ u₁' hc hu₁').1⟩
  | arg f x ihf ihx =>
    refine fun t' ht hok => ⟨fun u u' hu hu' => ?_, by noproj'⟩
    by_cases hd : (Tm.arg f x).dem δ ds = false
    · exact inst_false_den ph σ ρ hd hu hu' ht
    rw [convTm.eq_def, if_neg hd] at hu; dsimp only at hu
    by_cases hd' : f.dem δ (x.dem δ [] :: ds) = true
    case neg => rw [if_neg hd'] at hu; cases hu
    rw [if_pos hd'] at hu
    cases hf : convTm δ (x.dem δ [] :: ds) f with
    | error l => simp only [hf] at hu; cases hu
    | ok f₀ =>
      simp only [hf, bind_ok_iff] at hu; obtain ⟨_, ⟨⟩, hu⟩ := hu; split at hu <;> cases hu
      · simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht
        obtain ⟨F', hF, x', hx, rfl⟩ := ht
        have e := convArgTm_instObj_den ph σ ρ f x _ hF hx hok
          (fun u u' hu hu' => ((ihx ρ δ [] x' hx hok.2).1 u u' hu hu').1) hu'
        exact ⟨e.1, fun _ => e.2⟩
      simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht hu'
      obtain ⟨F', hF, x', hx, rfl⟩ := ht
      obtain ⟨f', hf', x'', hx', rfl⟩ := hu'
      rw [hx] at hx'; cases hx'
      have e := ((ihf ρ δ (x.dem δ [] :: ds) F' hF hok.1).1 f₀ f' hf hf').2 hd'
      exact ⟨e _, fun _ _ => e _⟩
  | comp R S ihR ihS =>
    refine fun t' ht hok => ?_
    have ht0 := ht
    simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht
    obtain ⟨R', hR', S', hS', rfl⟩ := ht
    refine ⟨fun u u' hu hu' => ?_, fun A₁ A₂ h p p' hp hp' => ?_⟩
    · by_cases hd : (Tm.comp R S).dem δ ds = false
      · exact inst_false_den ph σ ρ hd hu hu' ht0
      rw [convTm.eq_def, if_neg hd] at hu
      cases hS : convTm δ [] S with
      | error l => simp only [hS] at hu; cases hu
      | ok s =>
        cases hR : convTm δ [] R with
        | error l => simp only [hS, hR] at hu; cases hu
        | ok r =>
          simp only [hS, hR] at hu; cases hu
          simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
          obtain ⟨s', hs', r', hr', rfl⟩ := hu'
          have hs : s'.den ρ = (S'.den ρ)° := ((ihS ρ δ [] S' hS' hok.2).1 _ _ hS hs').1
          have hr : r'.den ρ = (R'.den ρ)° := ((ihR ρ δ [] R' hR' hok.1).1 _ _ hR hr').1
          refine ⟨?_, fun _ _ => rfl⟩
          show s'.den ρ ≫ r'.den ρ = _; rw [hs, hr]; exact Relation.flip_comp.symm
    · cases h; dsimp only at hp ⊢; unfold convProj at hp
      cases hS : convTm δ [] S with
      | error l => simp only [hS] at hp; cases hp
      | ok s =>
        by_cases hl : s.lazyHead δ = true
        · rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_pos hl] at hp; cases hp
        cases hR : convProj δ R with
        | error l => rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_neg hl, hR] at hp; cases hp
        | ok x =>
          rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_neg hl, hR] at hp; cases hp
          obtain ⟨s', x', hs', hx', rfl⟩ := Proj.instObj_pre ph σ s x hp'
          have hs : s'.den ρ = (S'.den ρ)° := ((ihS ρ δ [] S' hS' hok.2).1 _ _ hS hs').1
          rw [Proj.den_pre, hs, (ihR ρ δ [] R' hR' hok.1).2 _ _ rfl x x' hR hx']; exact Relation.flip_comp.symm
  | join R S ihR ihS | diff R S ihR ihS =>
    refine fun t' ht hok => ?_
    have ht0 := ht
    simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht
    obtain ⟨R', hR', S', hS', rfl⟩ := ht
    refine ⟨fun u u' hu hu' => ?_, by noproj'⟩
    first
      | (by_cases hd : (Tm.join R S).dem δ ds = false
         · exact inst_false_den ph σ ρ hd hu hu' ht0
         rw [convTm.eq_def, if_neg hd] at hu)
      | (by_cases hd : (Tm.diff R S).dem δ ds = false
         · exact inst_false_den ph σ ρ hd hu hu' ht0
         rw [convTm.eq_def, if_neg hd] at hu)
    cases hR : convTm δ [] R with
    | error l => simp only [hR] at hu; cases hu
    | ok r =>
      cases hS : convTm δ [] S with
      | error l => simp only [hS, hR] at hu; cases hu
      | ok s =>
        simp only [hS, hR] at hu; cases hu
        simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
        obtain ⟨r', hr', s', hs', rfl⟩ := hu'
        have hs : s'.den ρ = (S'.den ρ)° := ((ihS ρ δ [] S' hS' hok.2).1 _ _ hS hs').1
        have hr : r'.den ρ = (R'.den ρ)° := ((ihR ρ δ [] R' hR' hok.1).1 _ _ hR hr').1
        refine ⟨?_, fun _ _ => rfl⟩
        first
          | (show r'.den ρ ⊔ s'.den ρ = _; rw [hs, hr]; rfl)
          | (show sdiff (r'.den ρ) (s'.den ρ) = _; rw [hs, hr]; rfl)
  | @meet A' _ R S ihR ihS =>
    refine fun t' ht hok => ?_
    have ht0 := ht
    simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht
    obtain ⟨R', hR', S', hS', rfl⟩ := ht
    refine ⟨fun u u' hu hu' => ?_, fun A₁ A₂ h p p' hp hp' => ?_⟩
    · by_cases hd : (Tm.meet R S).dem δ ds = false
      · exact inst_false_den ph σ ρ hd hu hu' ht0
      rw [convTm.eq_def, if_neg hd] at hu
      cases hR : convTm δ [] R with
      | ok r =>
        cases hS : convTm δ [] S with
        | ok s =>
          simp only [hR, hS] at hu; cases hu
          simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
          obtain ⟨r', hr', s', hs', rfl⟩ := hu'
          have hs : s'.den ρ = (S'.den ρ)° := ((ihS ρ δ [] S' hS' hok.2).1 _ _ hS hs').1
          have hr : r'.den ρ = (R'.den ρ)° := ((ihR ρ δ [] R' hR' hok.1).1 _ _ hR hr').1
          refine ⟨?_, fun _ _ => rfl⟩
          show r'.den ρ ⊓ s'.den ρ = _; rw [hs, hr]; rfl
        | error l =>
          simp only [hR, hS] at hu
          clear hR hS hd ht0
          cases A' with
          | prod A₁ A₂ =>
            dsimp only at hu
            cases hx : convProj δ R with
            | error _ => simp [hx] at hu
            | ok x =>
              cases hy : convProj δ S with
              | error _ => simp [hx, hy] at hu
              | ok y =>
                cases hm : Proj.meet x y with
                | inr _ => simp [hx, hy, hm] at hu
                | inl t =>
                  simp only [hx, hy, hm] at hu; cases hu
                  obtain ⟨x', y', hx', hy', hm'⟩ := Proj.instObj_meet_inl ph σ x y hm hu'
                  refine ⟨?_, fun _ => Proj.meet_argDen _ _ _ hm' ρ⟩
                  exact ((Proj.den_meet ρ x' y').1 _ hm').trans (by
                    rw [(ihR ρ δ [] R' hR' hok.1).2 _ _ rfl x x' hx hx', (ihS ρ δ [] S' hS' hok.2).2 _ _ rfl y y' hy hy']; rfl)
          | _ => simp at hu
      | error l =>
        simp only [hR] at hu
        clear hR hd ht0
        cases A' with
        | prod A₁ A₂ =>
          dsimp only at hu
          cases hx : convProj δ R with
          | error _ => simp [hx] at hu
          | ok x =>
            cases hy : convProj δ S with
            | error _ => simp [hx, hy] at hu
            | ok y =>
              cases hm : Proj.meet x y with
              | inr _ => simp [hx, hy, hm] at hu
              | inl t =>
                simp only [hx, hy, hm] at hu; cases hu
                obtain ⟨x', y', hx', hy', hm'⟩ := Proj.instObj_meet_inl ph σ x y hm hu'
                refine ⟨?_, fun _ => Proj.meet_argDen _ _ _ hm' ρ⟩
                exact ((Proj.den_meet ρ x' y').1 _ hm').trans (by
                  rw [(ihR ρ δ [] R' hR' hok.1).2 _ _ rfl x x' hx hx', (ihS ρ δ [] S' hS' hok.2).2 _ _ rfl y y' hy hy']; rfl)
        | _ => simp at hu
    · cases h; dsimp only at hp ⊢; unfold convProj at hp
      cases hx : convProj δ R with
      | error l => simp only [hx] at hp; cases hp
      | ok x =>
        cases hy : convProj δ S with
        | error l => simp only [hx, hy] at hp; cases hp
        | ok y =>
          cases hm : Proj.meet x y with
          | inl _ => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
          | inr z =>
            rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
            obtain ⟨x', y', hx', hy', hm'⟩ := Proj.instObj_meet_inr ph σ x y hm hp'
            rw [(Proj.den_meet ρ x' y').2 _ hm', (ihR ρ δ [] R' hR' hok.1).2 _ _ rfl x x' hx hx',
              (ihS ρ δ [] S' hS' hok.2).2 _ _ rfl y y' hy hy']; rfl
  | @pair A' _ _ R S ihR ihS =>
    refine fun t' ht hok => ?_
    have ht0 := ht
    simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at ht
    obtain ⟨R', hR', S', hS', rfl⟩ := ht
    refine ⟨fun u u' hu hu' => ?_, fun A₁ A₂ h p p' hp hp' => ?_⟩
    · by_cases hd : (Tm.pair R S).dem δ ds = false
      · exact inst_false_den ph σ ρ hd hu hu' ht0
      rw [convTm.eq_def, if_neg hd] at hu
      cases hR : convTm δ [] R with
      | ok r =>
        have hr' := fun r' (h : r.instObj ph σ = .ok r') => ((ihR ρ δ [] R' hR' hok.1).1 _ r' hR h).1
        cases hS : convTm δ [] S with
        | ok s =>
          simp only [hR, hS] at hu; cases hu
          simp only [Tm.instObj, bind_ok_iff, pure_ok_iff] at hu'
          obtain ⟨_, ⟨_, rfl, r', hr, rfl⟩, _, ⟨_, rfl, s', hs', rfl⟩, rfl⟩ := hu'
          have hs : s'.den ρ = (S'.den ρ)° := ((ihS ρ δ [] S' hS' hok.2).1 _ _ hS hs').1
          refine ⟨?_, fun _ _ => rfl⟩
          show graph Prod.fst ≫ r'.den ρ ⊓ graph Prod.snd ≫ s'.den ρ = _; rw [hr' r' hr, hs]; exact recip_rpair _ _
        | error l =>
          simp only [hR, hS] at hu; cases hu
          simp only [Tm.instObj, ↓Tm.instObj_dom, pairTest, bind_ok_iff, pure_ok_iff] at hu'
          obtain ⟨_, ⟨_, ⟨_, rfl, r', hr, rfl⟩, _, rfl, rfl⟩, _,
            ⟨_, ⟨_, ⟨_, rfl, _, ⟨_, rfl, S'', hS'', rfl⟩, rfl⟩, rfl⟩, _, rfl, rfl⟩, rfl⟩ := hu'
          rw [hS'] at hS''; cases hS''
          refine ⟨?_, fun _ _ => rfl⟩
          -- `⟨π₁R°,π₂⟩τ(S)π₁`: `(b,c) ↦ (a,c) ↦ a` with `a R b` and `a S c`
          simp only [↓Tm.dom_den, Tm.dom_den, Tm.den]
          show rpair (graph Prod.fst ≫ r'.den ρ) (graph Prod.snd) ≫
            ((𝟙 _ ⊓ (graph Prod.snd ⊓ graph Prod.fst ≫ S'.den ρ) ≫ (graph Prod.snd ⊓ graph Prod.fst ≫ S'.den ρ)°) ≫
              graph Prod.fst) = _
          rw [hr' r' hr]; funext q a; apply propext
          simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, graph, rpair, Prod.exists,
            Prod.mk.injEq]
          constructor
          · rintro ⟨a1, c1, ⟨⟨b, rfl, h1⟩, rfl⟩, a2, c2, ⟨⟨rfl, rfl⟩, w, ⟨rfl, x, rfl, h2⟩, -⟩, rfl⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨a, q.2, ⟨⟨q.1, rfl, h1⟩, rfl⟩, a, q.2, ⟨⟨rfl, rfl⟩, q.2, ⟨rfl, a, rfl, h2⟩, rfl, a, rfl, h2⟩, rfl⟩
      | error l =>
        cases hS : convTm δ [] S with
        | ok s =>
          have hs := fun s' (h : s.instObj ph σ = .ok s') => ((ihS ρ δ [] S' hS' hok.2).1 _ s' hS h).1
          simp only [hR, hS] at hu; cases hu
          simp only [Tm.instObj, ↓Tm.instObj_dom, pairTest, swapTm, bind_ok_iff, pure_ok_iff] at hu'
          obtain ⟨_, ⟨_, rfl, _, ⟨_, rfl, s', hs', rfl⟩, rfl⟩, _, ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _,
            ⟨_, ⟨_, ⟨_, rfl, _, ⟨_, rfl, R'', hR'', rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨_, rfl, _, rfl, rfl⟩, _, rfl, rfl⟩, rfl⟩,
            rfl⟩, rfl⟩ := hu'
          rw [hR'] at hR''; cases hR''
          refine ⟨?_, fun _ _ => rfl⟩
          -- `⟨π₁,π₂S°⟩ swap τ(R) swap π₂`: `(b,c) ↦ (b,a) ↦ (a,b) ↦ (b,a) ↦ a` with `a S c` and `a R b`
          simp only [↓Tm.dom_den, Tm.dom_den, Tm.den]
          show rpair (graph Prod.fst) (graph Prod.snd ≫ s'.den ρ) ≫
            (rpair (graph Prod.snd) (graph Prod.fst) ≫
              ((𝟙 _ ⊓ (graph Prod.snd ⊓ graph Prod.fst ≫ R'.den ρ) ≫ (graph Prod.snd ⊓ graph Prod.fst ≫ R'.den ρ)°) ≫
                (rpair (graph Prod.snd) (graph Prod.fst) ≫ graph Prod.snd))) = _
          rw [hs s' hs']; funext q a; apply propext
          simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, graph, rpair, Prod.exists,
            Prod.mk.injEq]
          constructor
          · rintro ⟨b1, a1, ⟨rfl, c, rfl, h2⟩, a2, b2, ⟨rfl, rfl⟩, a3, b3, ⟨⟨rfl, rfl⟩, w, ⟨rfl, x, rfl, h1⟩, -⟩,
              b4, a4, ⟨rfl, rfl⟩, rfl⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨q.1, a, ⟨rfl, q.2, rfl, h2⟩, a, q.1, ⟨rfl, rfl⟩, a, q.1,
              ⟨⟨rfl, rfl⟩, q.1, ⟨rfl, a, rfl, h1⟩, rfl, a, rfl, h1⟩, q.1, a, ⟨rfl, rfl⟩, rfl⟩
        | error l' =>
          simp only [hR, hS] at hu
          clear hR hS hd ht0
          cases A' with
          | prod A₁ A₂ =>
            dsimp only at hu
            cases hx : convProj δ R with
            | error _ => simp [hx] at hu
            | ok x =>
              cases hy : convProj δ S with
              | error _ => simp [hx, hy] at hu
              | ok y =>
                cases hm : Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
                | inr _ => simp [hx, hy, hm] at hu
                | inl t =>
                  simp only [hx, hy, hm] at hu; cases hu
                  obtain ⟨a', b', ha', hb', hm'⟩ := Proj.instObj_meet_inl ph σ _ _ hm hu'
                  obtain ⟨o₁, x', ho₁, hx', rfl⟩ := Proj.instObj_pre ph σ _ _ ha'
                  obtain ⟨o₂, y', ho₂, hy', rfl⟩ := Proj.instObj_pre ph σ _ _ hb'
                  simp only [Tm.instObj, pure_ok_iff] at ho₁ ho₂; subst ho₁ ho₂
                  refine ⟨?_, fun _ => Proj.meet_argDen _ _ _ hm' ρ⟩
                  exact ((Proj.den_meet ρ _ _).1 _ hm').trans (by
                    rw [Proj.den_pre, Proj.den_pre, (ihR ρ δ [] R' hR' hok.1).2 _ _ rfl x x' hx hx',
                      (ihS ρ δ [] S' hS' hok.2).2 _ _ rfl y y' hy hy']
                    exact recip_rpair _ _)
          | _ => simp at hu
    · cases h; dsimp only at hp ⊢; unfold convProj at hp
      cases hx : convProj δ R with
      | error l => simp only [hx] at hp; cases hp
      | ok x =>
        cases hy : convProj δ S with
        | error l => simp only [hx, hy] at hp; cases hp
        | ok y =>
          cases hm : Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
          | inl _ => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
          | inr z =>
            rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
            obtain ⟨a', b', ha', hb', hm'⟩ := Proj.instObj_meet_inr ph σ _ _ hm hp'
            obtain ⟨o₁, x', ho₁, hx', rfl⟩ := Proj.instObj_pre ph σ _ _ ha'
            obtain ⟨o₂, y', ho₂, hy', rfl⟩ := Proj.instObj_pre ph σ _ _ hb'
            simp only [Tm.instObj, pure_ok_iff] at ho₁ ho₂; subst ho₁ ho₂
            rw [(Proj.den_meet ρ _ _).2 _ hm', Proj.den_pre, Proj.den_pre, (ihR ρ δ [] R' hR' hok.1).2 _ _ rfl x x' hx hx',
              (ihS ρ δ [] S' hS' hok.2).2 _ _ rfl y y' hy hy']
            exact recip_rpair _ _


end Rel.Lang
