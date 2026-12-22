module

public import Rel.Lang.ConvSpec
public import Rel.Lang.Laws.LamTotal
public import Rel.Lang.Laws.Elems
public import Rel.Lang.Laws.PairTest

@[expose] public section

/-! `Tm.plan` (den-functor design §1.1): every rewrite the run makes of a source term beyond reading it, as one pure
    function on terms, and `Tm.plan_den`: planning keeps the meaning, by one induction on `Tm`. A rewrite whose
    soundness needs more than the term's shape is not applied (decision 2): `plan` keeps that node homomorphic, so
    `Tm.WF`, the premise, is syntactic and `plan_den` holds at every valuation. -/

namespace Rel.Lang

open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

-- the call table's demand bits, which a planning choice reads (`Tm.dem`) and no meaning does: `Defs.dem` of the table
-- the terms are planned against
variable {cd : CallDem}

/-- What `plan` asks of a term, by its shape alone: each row is the one `prims` lists under its name (so its converse
    row means its converse, `Prim.den_conv`), each call names no converse of its own, through every node. -/
def Tm.WF : {A B : Obj} → Tm A B → Prop
  | _, _, .prim r => Prim.find? r.sym = some r
  | _, _, .call _ cv _ => cv = none
  | _, _, .comp R S | _, _, .meet R S | _, _, .join R S | _, _, .diff R S | _, _, .pair R S => R.WF ∧ S.WF
  | _, _, .ldiv R S U V | _, _, .rdiv R S U V => R.WF ∧ S.WF ∧ U.WF ∧ V.WF
  | _, _, .conv R | _, _, .lam R | _, _, .top R | _, _, .mu _ _ _ R | _, _, .hylo _ _ R => R.WF
  | _, _, .fold e S | _, _, .foldr e S | _, _, .nu _ e S => e.WF ∧ S.WF

  | _, _, .arg f x => f.WF ∧ x.WF
  | _, _, _ => True

/-- Every entry's body `WF`: what planning a table's bodies asks of it. -/
def Defs.WF (D : Defs) : Prop := ∀ e ∈ D, e.t.WF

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

/-- `t ≫ u`, a `𝟙` operand dropped (`Tm.compId_den`): `S` framed by a universe runs as the universe alone. -/
def Tm.compId {A B C : Obj} (t : Tm A B) (u : Tm B C) : Tm A C :=
  match B, C, t, u with
  | _, _, .id, u => u
  | _, _, t, .id => t
  | _, _, t, u => .comp t u

theorem Tm.compId_den (ρ : Val) {A B C : Obj} (t : Tm A B) (u : Tm B C) :
    (Tm.compId t u).den ρ = t.den ρ ≫ u.den ρ := by
  unfold Tm.compId; split
  · exact Relation.eq_comp.symm
  · exact Relation.comp_eq.symm
  · rfl

theorem Tm.compId_WF {A B C : Obj} (t : Tm A B) (u : Tm B C) (ht : t.WF) (hu : u.WF) : (Tm.compId t u).WF := by
  unfold Tm.compId; split
  · exact hu
  · exact ht
  · exact ⟨ht, hu⟩

/-- One side of a division at the frame's universe `W`: a universe written `𝟙` is `W`, and the relation read on that
    side is cut to `W` (`R ≫ W`); a universe the source wrote is kept (`Tm.cutSide_den`). -/
def Tm.cutSide {A X : Obj} (R : Tm A X) (W : Tm X X) : Tm X X → Tm A X × Tm X X
  | .id => (Tm.compId R W, W)
  | U => (R, U)

/-- `Tm.cutSide` with the frame on the relation's source (`W ≫ R`), for `R/S`. -/
def Tm.cutSideL {A X : Obj} (W : Tm X X) (R : Tm X A) : Tm X X → Tm X A × Tm X X
  | .id => (Tm.compId W R, W)
  | U => (R, U)

/-- `t` between the universes `U`, `V` (`U ≫ t ≫ V`): each division `R/S`, `R\S` of `t` cut to `𝟙`, through `⊓` and
    `°`, cut to `U`, `V` instead, the universes its run reads; equal between them (`Tm.cutDiv_den`). The dividend `R` is
    cut as a bound for its run; the divisor `S` only where it runs on demand (`Tm.dem`, a leaf such as `𝟙` that needs a
    domain): one that runs closed (a bit matrix) composed with the frame would be read back as rows (`GenK.comp`). -/
def Tm.cutDiv (cd : CallDem) : {X Y : Obj} → Tm X X → Tm Y Y → Tm X Y → Tm X Y
  | _, _, U, V, .meet P Q => .meet (Tm.cutDiv cd U V P) (Tm.cutDiv cd U V Q)
  | _, _, U, V, .conv P => .conv (Tm.cutDiv cd V U P)
  | _, _, U, V, .rdiv R S UA UB =>
    .rdiv (Tm.cutSideL U R UA).1 (if S.dem (Dem.empty cd) [] true then (Tm.cutSideL V S UB).1 else S)
      (Tm.cutSideL U R UA).2 (Tm.cutSideL V S UB).2
  | _, _, U, V, .ldiv R S UB UC =>
    .ldiv (Tm.cutSide R U UB).1 (if S.dem (Dem.empty cd) [] true then (Tm.cutSide S V UC).1 else S)
      (Tm.cutSide R U UB).2 (Tm.cutSide S V UC).2
  | _, _, _, _, t => t

theorem Tm.uni_coref (ρ : Val) {A : Obj} {m : USize} (u : Vals A m) : ∀ x y, (Tm.uni u).den ρ x y → x = y := by
  rintro x y ⟨w, h₁, h₂⟩; simp only [Tm.den, graph, flip] at h₁ h₂; exact h₁.trans h₂.symm

/-- A coreflexive the plan reads as a universe, with the term a division runs it as (`GenK.ldiv` runs its universes with
    no demand): `uni` as itself, `U × V` as its closed universe `Tm.prodUni` (`Tm.prodUni_den`). -/
-- pointfree-allow (owner E, 12-21): compiler meta-code returning `Option (Σ' term, certificate)`, not a relation
-- `A = B` in the certificate, not the type, and the projections matched apart: a match at `Tm (A × B) (A × B)` has no
-- equation lemma
def Tm.uniRun : {A B : Obj} → (t : Tm A B) →
    Option (Σ' W : Tm A B, PLift (A = B ∧ (∀ ρ, W.den ρ = t.den ρ ∧ ∀ x y, t.den ρ x y → x ≍ y) ∧ (t.WF → W.WF)))
  | _, _, .uni u => some ⟨.uni u, ⟨rfl, fun ρ => ⟨rfl, fun x y h => heq_of_eq (Tm.uni_coref ρ u x y h)⟩, fun h => h⟩⟩
  | _, _, .pair (.comp p U) (.comp q V) => match p, q with
    | .outl, .outr => match U.uniRun, V.uniRun with
      | some W₁, some W₂ => some (by
        have e₁ := W₁.2.down.1; have e₂ := W₂.2.down.1
        subst e₁ e₂
        have h₁ := W₁.2.down.2.1; have w₁ := W₁.2.down.2.2; have h₂ := W₂.2.down.2.1; have w₂ := W₂.2.down.2.2
        refine ⟨W₁.1.prodUni W₂.1, ⟨rfl, fun ρ => ?_, fun h => ⟨rfl, w₁ h.1.2, w₂ h.2.2⟩⟩⟩
        have c₁ := fun x y h => eq_of_heq ((h₁ ρ).2 x y h)
        have c₂ := fun x y h => eq_of_heq ((h₂ ρ).2 x y h)
        refine ⟨?_, fun x y ⟨⟨m, hm, hu⟩, ⟨n, hn, hv⟩⟩ => ?_⟩
        · change _ = (U.prod V).den ρ
          rw [Tm.prodUni_den ρ _ _ ((h₁ ρ).1 ▸ c₁) ((h₂ ρ).1 ▸ c₂), Tm.prod_den, (h₁ ρ).1, (h₂ ρ).1]
        · simp only [Tm.den] at hm hn
          exact heq_of_eq (Prod.ext (hm.symm.trans (c₁ _ _ hu)) (hn.symm.trans (c₂ _ _ hv))))
      | _, _ => none
    | _, _ => none
  | _, _, _ => none

/-- The universe a left neighbour `U` hands the next term's sources (`Tm.uniLeft_den`): `U` where it is one
    (`Tm.uniRun`), `ran(U)` where it is a variable: a definition's universe argument, which its body cannot read. -/
def Tm.uniLeft : {A M : Obj} → Tm A M → Option (Tm M M)
  | A, _, .var k => some (.ran (.var (A := A) k))
  | A, M, U => if h : A = M then (h ▸ U : Tm M M).uniRun.map (·.1) else none

/-- `Tm.uniLeft` for a right neighbour `V` (`Tm.uniRight_den`): `dom(V)` where it is a variable. -/
def Tm.uniRight : {B C : Obj} → Tm B C → Option (Tm B B)
  | _, C, .var k => some (.dom (.var (B := C) k))
  | B, C, V => if h : B = C then (h ▸ V : Tm B B).uniRun.map (·.1) else none

/-- `U ≫ t ≫ V` with `U`, `V` handing `t` universes (`Tm.uniLeft`, `Tm.uniRight`): `t` cut to them (`Tm.cutDiv`);
    else `Tm.setComp`. -/
def Tm.cutComp (cd : CallDem) {A M B C : Obj} (U : Tm A M) (t : Tm M B) (V : Tm B C) : Tm A C :=
  match U.uniLeft, V.uniRight with
  | some U', some V' => .comp (.comp U (Tm.cutDiv cd U' V' t)) V
  | _, _ => Tm.setComp (.comp U t) V

/-- `t ≫ V` with `V` handing a universe (`Tm.uniRight`) and none before `t`: `t` cut to it on its target side only
    (`Tm.cutDiv` at `𝟙`, which keeps a division's sources), so a frame the source writes after a division bounds it. -/
def Tm.cutRight (cd : CallDem) {A B C : Obj} (t : Tm A B) (u : Tm B C) : Tm A C :=
  match u.uniRight with
  | some V' => Tm.setComp (Tm.cutDiv cd .id V' t) u
  | none => Tm.setComp t u

/-- `t ≫ u` as the run takes it: `𝟙 ≫ u = u`, `⊤`'s target absorbing `u` (`topComp`), `Λ(S) elems°` as `Λ(S) setify`
    (`Tm.setComp`), `Λ(S) E(∋ X) = Λ(S X)` (`Tm.fuseLam`), else the composition. -/
def Tm.compPlan (cd : CallDem) {A B C : Obj} (t : Tm A B) (u : Tm B C) : Tm A C :=
  match B, t, u with
  | _, .id, u => u
  -- `⊤ ≫ (u ≫ w)`, `u` keeping `⊤`'s target: `(⊤ ≫ u) ≫ w`, so `u` is the target `⊤` runs onto
  | B, .top V, @Tm.comp _ D _ u w => if D = B then .comp (Tm.topComp V u) w else Tm.topComp V (.comp u w)
  | _, .top V, u => Tm.topComp V u
  | _, .comp U t, u => Tm.cutComp cd U t u
  | _, t, u => Tm.cutRight cd t u

/-- `t ≫ (u ≫ w)` as `(t ≫ u) ≫ w` down `u`'s right spine, each step by `compPlan`: the run feeds a left operand's
    range to its right operand as the domain, which the left operand of a nested composition never sees; the Elab
    reader folds `≫` to the left the same way. -/
def Tm.compPlanL (cd : CallDem) {A B : Obj} (t : Tm A B) : {C : Obj} → Tm B C → Tm A C
  | _, .comp u w => Tm.compPlan cd (Tm.compPlanL cd t u) w
  | _, u => Tm.compPlan cd t u

/-- `t` as its head and the arguments it is given, `t = xs.foldl arg h` (`Tm.spine_eq`). -/
def Tm.spine {A B : Obj} : Tm A B → Tm A B × List ((C D : Obj) × Tm C D)
  | .arg f x => let (h, xs) := f.spine; (h, xs ++ [⟨_, _, x⟩])
  | t => (t, [])

theorem Tm.spine_eq {A B : Obj} (t : Tm A B) : t = t.spine.2.foldl (fun f x => .arg f x.2.2) t.spine.1 := by
  induction t with
  | arg f x ihf => simp only [Tm.spine, List.foldl_append, List.foldl_cons, List.foldl_nil]; rw [← ihf]
  | _ => rfl

/-- How often `t` reads the variable `k`: a read under a fold, `μ`, `ν` or `hylo` counts 2, since those read their
    parts each round, and a binder of `k` hides it. Structural, as `Tm.fv`: `Tm.expand` reads it, and a `partial` one
    is opaque to every proof about a planned table. -/
def Tm.uses (k : Nat) : {A B : Obj} → Tm A B → Nat
  | _, _, .var j => if j == k then 1 else 0
  | _, _, .mu j _ _ b | _, _, .hylo j _ b => if j == k then 0 else 2 * b.uses k
  | _, _, .nu j S b => 2 * (S.uses k + if j == k then 0 else b.uses k)
  | _, _, .fold e S => 2 * (e.uses k + S.uses k)
  | _, _, .foldr e S => 2 * (e.uses k + S.uses k)
  | _, _, .top V | _, _, .conv V | _, _, .lam V => V.uses k
  | _, _, .comp R S => R.uses k + S.uses k
  | _, _, .meet R S | _, _, .join R S | _, _, .diff R S => R.uses k + S.uses k
  | _, _, .pair R S => R.uses k + S.uses k
  | _, _, .arg g x => g.uses k + x.uses k
  | _, _, .ldiv R S U V => R.uses k + S.uses k + U.uses k + V.uses k
  | _, _, .rdiv R S U V => R.uses k + S.uses k + U.uses k + V.uses k
  -- every leaf listed, as `Tm.fv` lists them
  | _, _, .val _ | _, _, .uni _ | _, _, .zero | _, _, .id | _, _, .outl | _, _, .outr | _, _, .pi .. | _, _, .call ..
  | _, _, .mem | _, _, .inl | _, _, .inr | _, _, .alpha .. | _, _, .prim _ => 0

/-- A call given all its arguments whose entry in `D` passes `ok` (its parameters, body and the arguments), as its
    body with the arguments put for its variables. Any other term, a key `D` lacks, or an argument reading a variable
    a binder of the body binds, is kept. -/
def Tm.unfold (D : Defs) (ok : List Nat → {A B : Obj} → Tm A B → List ((C D : Obj) × Tm C D) → Bool) {A B : Obj}
    (t : Tm A B) : Tm A B :=
  match t.spine with
  | (.call c _ os, xs) => match D.find? c os A B with
    | some (ks, b, _) =>
      if ks.length = xs.length ∧ ok ks b xs ∧ ∀ y ∈ xs, ∀ i ∈ y.2.2.fv, i ∉ b.bv then b.subst (Subst.args ks xs) false
      else t
    | none => t
  | _ => t

theorem Tm.unfold_den (ρ : Val) {D : Defs} (hD : Callee.Tab ρ.δ D) {ok} {A B : Obj} (t : Tm A B) :
    (t.unfold D ok).den ρ = t.den ρ := by
  unfold Tm.unfold; split
  · next c cv os xs e =>
    split
    · next ks b D' hf =>
      split
      · next h => conv => rhs; rw [t.spine_eq, e]
                  exact (Tm.den_call ks c cv os b xs ρ (hD _ (Defs.find?_mem hf)) h.2.2).symm
      · rfl
    · rfl
  · rfl

/-- A call given all its arguments, its entry's body in `D` reading each at most once (`Tm.uses`) or the argument a
    fixed point's variable (a table read, so `pc(X)` in a `ν` body expands and shows its sign in `X`), is its
    expansion: the body with the arguments put for its variables (rule L, `doc/finished/def-call-cite.zh.typ` §4), as
    the run copies an argument that recomputes nothing; a nullary call always. -/
def Tm.expand (D : Defs) {A B : Obj} (t : Tm A B) : Tm A B :=
  t.unfold D fun ks {_ _} b xs => (ks.zip xs).all fun p => b.uses p.1 ≤ 1 || p.2.2.2 matches .var _

/-- A term from the unit that needs keys, behind the unit's one key: `uni(1) ≫ t = t` (`Tm.uni_comp_den`), the
    universe the unit has whatever the source writes; an argument runs knowing no key (`ran(inl)`, a fold's seed). -/
def Tm.closeUnit (cd : CallDem) {A B : Obj} (t : Tm A B) : Tm A B :=
  match A, t with
  | .one, t => if t.dem (Dem.empty cd) [] then Tm.compId (.uni (m := 1) ()) t else t
  | _, t => t

theorem Tm.closeUnit_den (ρ : Val) {A B : Obj} (t : Tm A B) : (t.closeUnit cd).den ρ = t.den ρ := by
  unfold Tm.closeUnit; split
  · split
    · next t _ => rw [Tm.compId_den]; exact Tm.uni_comp_den (m := 1) () (by simp) ρ t
    · rfl
  · rfl

theorem Tm.closeUnit_WF {A B : Obj} (t : Tm A B) (h : t.WF) : (t.closeUnit cd).WF := by
  unfold Tm.closeUnit; split
  · split
    · exact Tm.compId_WF _ _ trivial h
    · exact h
  · exact h

/-- `t` with each product of closed operands behind its universe `ran⟨dom R, ⊤(dom S)⟩` (`Tm.guard`), inner ones first,
    as the build closes every product: run whole (`Tm.planConv`), a product reads no keys, where its `π₁` would. -/
def Tm.closeProd (cd : CallDem) : {A B : Obj} → (t : Tm A B) → (u : Tm A B) ×' (∀ ρ, u.den ρ = t.den ρ) ∧ (t.WF → u.WF)
  | _, _, .comp R S => let ⟨r, hr, wr⟩ := (R.closeProd cd); let ⟨s, hs, ws⟩ := (S.closeProd cd)
    ⟨.comp r s, fun ρ => by simp only [Tm.den, hr, hs], fun h => ⟨wr h.1, ws h.2⟩⟩
  -- the projections matched apart, as `Tm.uniRun` does, for the equation lemmas
  | _, _, .pair (.comp p R) (.comp q S) => let ⟨r, hr, wr⟩ := (R.closeProd cd); let ⟨s, hs, ws⟩ := (S.closeProd cd)
    let ⟨p', hp', wp⟩ := (p.closeProd cd); let ⟨q', hq', wq⟩ := (q.closeProd cd)
    match p, q with
    | .outl, .outr =>
    have hp : ∀ ρ, (Tm.pair (.comp .outl r) (.comp .outr s)).den ρ = (Tm.pair (.comp .outl R) (.comp .outr S)).den ρ :=
      fun ρ => by simp only [Tm.den, hr, hs]
    -- `lz`: a `bounds` row (`≤`, `<`) asks no keys but runs lazy, bounded by its neighbour, so it is no closed operand;
    -- a free variable's demand is its binder's, which `Dem.empty` does not know
    if r.dem (Dem.empty cd) [] true || s.dem (Dem.empty cd) [] true || !r.fv.isEmpty || !s.fv.isEmpty then ⟨.pair (.comp .outl r) (.comp .outr s), hp, fun h =>
      ⟨⟨trivial, wr h.1.2⟩, trivial, ws h.2.2⟩⟩
    else ⟨.comp ((Tm.dom r).prodUni (Tm.dom s)) (.pair (.comp .outl r) (.comp .outr s)), fun ρ =>
      (Tm.prodUni_dom_comp_den rfl rfl rfl ρ r s).trans (hp ρ), fun h =>
      ⟨⟨rfl, ⟨rfl, wr h.1.2⟩, rfl, ws h.2.2⟩, ⟨trivial, wr h.1.2⟩, trivial, ws h.2.2⟩⟩
    | _, _ => ⟨.pair (.comp p' r) (.comp q' s), fun ρ => by simp only [Tm.den, hr, hs, hp', hq'], fun h =>
      ⟨⟨wp h.1.1, wr h.1.2⟩, wq h.2.1, ws h.2.2⟩⟩
  | _, _, .pair R S => let ⟨r, hr, wr⟩ := (R.closeProd cd); let ⟨s, hs, ws⟩ := (S.closeProd cd)
    ⟨.pair r s, fun ρ => by simp only [Tm.den, hr, hs], fun h => ⟨wr h.1, ws h.2⟩⟩
  | _, _, .meet R S => let ⟨r, hr, wr⟩ := (R.closeProd cd); let ⟨s, hs, ws⟩ := (S.closeProd cd)
    ⟨.meet r s, fun ρ => by simp only [Tm.den, hr, hs], fun h => ⟨wr h.1, ws h.2⟩⟩
  | _, _, .join R S => let ⟨r, hr, wr⟩ := (R.closeProd cd); let ⟨s, hs, ws⟩ := (S.closeProd cd)
    ⟨.join r s, fun ρ => by simp only [Tm.den, hr, hs], fun h => ⟨wr h.1, ws h.2⟩⟩
  | _, _, .diff R S => let ⟨r, hr, wr⟩ := (R.closeProd cd); let ⟨s, hs, ws⟩ := (S.closeProd cd)
    ⟨.diff r s, fun ρ => by simp only [Tm.den, hr, hs], fun h => ⟨wr h.1, ws h.2⟩⟩
  | _, _, .conv R => let ⟨r, hr, wr⟩ := (R.closeProd cd); ⟨.conv r, fun ρ => by simp only [Tm.den, hr], wr⟩
  | _, _, t => ⟨t, fun _ => rfl, fun h => h⟩

/-- The converse of a planned term: `u°° = u`, else `convTm`'s converse run from the other side, else `r°`. -/
def Tm.planConv (cd : CallDem) {A B : Obj} (r : Tm A B) : Tm B A :=
  match r with
  | .conv u => u
  | r => if r.fv.isEmpty && !(r.closeProd cd).1.dem (Dem.empty cd) [] true then .conv (r.closeProd cd).1 else match convTm (Dem.empty cd) [] r with
    | .ok u => u
    | .error _ => .conv r

/-- `t` run with no key: itself where it needs none, else behind its guard `g` (`Tm.guard`) where that closes it. -/
def Tm.closedBy (cd : CallDem) {A B : Obj} (t : Tm A B)
    (g : Option ((g : Tm A A) ×' (∀ ρ, g.den ρ ≫ t.den ρ = t.den ρ) ∧ (t.WF → g.WF))) :
    Option ((u : Tm A B) ×' (∀ ρ, u.den ρ = t.den ρ) ∧ (t.WF → u.WF)) :=
  if t.dem (Dem.empty cd) [] then
    -- projections, not `⟨g, h, w⟩`: a match's motive shows `make pointfree` the certificate as a pointwise body
    g.bind fun g => if (Tm.comp g.1 t).dem (Dem.empty cd) [] then none else some ⟨.comp g.1 t, g.2.1, fun k => ⟨g.2.2 k, k⟩⟩
  else some ⟨t, fun _ => rfl, fun h => h⟩

/-- The guard of `R × S`, `ran⟨dom R, ⊤(dom S)⟩`, from its operands closed (`Tm.closedBy`); apart from `Tm.guard`, whose
    equation lemmas a match here would block. -/
def Tm.prodGuard {A B C D : Obj} {R : Tm A B} {S : Tm C D}
    (r? : Option ((u : Tm A B) ×' (∀ ρ, u.den ρ = R.den ρ) ∧ (R.WF → u.WF)))
    (s? : Option ((u : Tm C D) ×' (∀ ρ, u.den ρ = S.den ρ) ∧ (S.WF → u.WF))) :
    Option ((g : Tm (.prod A C) (.prod A C)) ×' (∀ ρ, g.den ρ ≫ (Tm.pair (.comp .outl R) (.comp .outr S)).den ρ =
      (Tm.pair (.comp .outl R) (.comp .outr S)).den ρ) ∧ ((Tm.pair (.comp .outl R) (.comp .outr S)).WF → g.WF)) :=
  r?.bind fun ⟨r, hr, wr⟩ => s?.map fun ⟨s, hs, ws⟩ => ⟨(Tm.dom r).prodUni (Tm.dom s), fun ρ => by
      have e : (Tm.pair (.comp .outl r) (.comp .outr s)).den ρ = (Tm.pair (.comp .outl R) (.comp .outr S)).den ρ := by
        simp only [Tm.den, hr, hs]
      rw [← e]; exact Tm.prodUni_dom_comp_den rfl rfl rfl ρ r s,
    fun h => ⟨rfl, ⟨rfl, wr h.1.2⟩, rfl, ws h.2.2⟩⟩

/-- A closed coreflexive `g` with `g t = t` that bounds `t`'s source, read down `t`'s left spine, with the evidence:
    `R × S` of two operands closed, or closed by their own guard (a nested product, `(U × V) × W`), behind
    `ran⟨dom R, ⊤(dom S)⟩`, the closed universe of `dom R × dom S` (`Tm.prodUni_dom_comp_den`), where the source writes `R × S` as the universe of a product (`Z.U × Z.U`). -/
def Tm.guard (cd : CallDem) : {A B : Obj} → (t : Tm A B) → Option ((g : Tm A A) ×' (∀ ρ, g.den ρ ≫ t.den ρ = t.den ρ) ∧ (t.WF → g.WF))
  | _, _, .comp R S => (R.guard cd).map fun ⟨g, h, w⟩ => ⟨g, fun ρ => by
    show g.den ρ ≫ (R.den ρ ≫ S.den ρ) = R.den ρ ≫ S.den ρ; rw [← Relation.comp_assoc, h ρ], fun h => w h.1⟩
  | _, _, .pair (.comp p R) (.comp q S) => match p, q with
    | .outl, .outr => Tm.prodGuard (R.closedBy cd (R.guard cd)) (S.closedBy cd (S.guard cd))
    | _, _ => none
  | _, _, _ => none

/-- A term from the unit that needs keys runs at the unit's one key (`Tm.closeUnit`); any other behind its `Tm.guard`. -/
def Tm.closeOne (cd : CallDem) {A B : Obj} (t : Tm A B) : Tm A B :=
  match A, t with
  | .one, t => (t.closeUnit cd)
  | _, t => if t.dem (Dem.empty cd) [] then (match (t.guard cd) with | some ⟨g, _⟩ => .comp g t | none => t) else t

theorem Tm.closeOne_den (ρ : Val) {A B : Obj} (t : Tm A B) : (t.closeOne cd).den ρ = t.den ρ := by
  unfold Tm.closeOne; split
  · exact Tm.closeUnit_den ρ _
  · split
    · match hg : (t.guard cd) with
      | none => rfl
      | some ⟨g, h, _⟩ => exact h ρ
    · rfl

theorem Tm.closeOne_WF {A B : Obj} (t : Tm A B) (h : t.WF) : (t.closeOne cd).WF := by
  unfold Tm.closeOne; split
  · exact Tm.closeUnit_WF _ h
  · split
    · match hg : (t.guard cd) with
      | none => exact h
      | some ⟨g, _, w⟩ => exact ⟨w h, h⟩
    · exact h


theorem Tm.WF.convOK (ρ : Val) {A B : Obj} {t : Tm A B} (h : t.WF) : t.ConvOK ρ (Dem.empty cd) := by
  induction t with
  | var k => intro hk; simp [Dem.empty] at hk
  | prim r => exact List.mem_of_find?_eq_some h
  | call c cv os => obtain rfl := h; trivial
  | comp _ _ ihR ihS | meet _ _ ihR ihS | join _ _ ihR ihS | diff _ _ ihR ihS | pair _ _ ihR ihS =>
    exact ⟨ihR h.1, ihS h.2⟩
  | arg _ _ ihf ihx => exact ⟨ihf h.1, ihx h.2⟩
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

/-- Between two coreflexives a relation is cut to the pairs they hold at: `(U ≫ T ≫ V) a b ↔ U a a ∧ T a b ∧ V b b`. -/
theorem coref_comp_iff {α β : Type} {U : _root_.Rel α α} {T : _root_.Rel α β} {V : _root_.Rel β β}
    (hU : ∀ x y, U x y → x = y) (hV : ∀ x y, V x y → x = y) (a : α) (b : β) :
    (U ≫ T ≫ V) a b ↔ U a a ∧ T a b ∧ V b b :=
  ⟨fun ⟨a', hu, b', ht, hv⟩ => by obtain rfl := hU _ _ hu; obtain rfl := hV _ _ hv; exact ⟨hu, ht, hv⟩,
    fun ⟨hu, ht, hv⟩ => ⟨a, hu, b, ht, hv⟩⟩

/-- Two relations are one between two coreflexives iff they agree at every pair the coreflexives hold at. -/
theorem coref_comp_eq_iff {α β : Type} {U : _root_.Rel α α} {T T' : _root_.Rel α β} {V : _root_.Rel β β}
    (hU : ∀ x y, U x y → x = y) (hV : ∀ x y, V x y → x = y) :
    U ≫ T ≫ V = U ≫ T' ≫ V ↔ ∀ a b, U a a → V b b → (T a b ↔ T' a b) := by
  refine ⟨fun h a b hu hv => ?_, fun h => Core.Rel.ext fun a b => ?_⟩
  · have e := Iff.of_eq (congrFun (congrFun h a) b)
    rw [coref_comp_iff hU hV, coref_comp_iff hU hV] at e
    exact ⟨fun ht => (e.1 ⟨hu, ht, hv⟩).2.1, fun ht => (e.2 ⟨hu, ht, hv⟩).2.1⟩
  · rw [coref_comp_iff hU hV, coref_comp_iff hU hV]
    exact ⟨fun ⟨hu, ht, hv⟩ => ⟨hu, (h a b hu hv).1 ht, hv⟩, fun ⟨hu, ht, hv⟩ => ⟨hu, (h a b hu hv).2 ht, hv⟩⟩

/-- A division's side cut by `Tm.cutSide` means the same at a value `x` of the frame's coreflexive `W`: the relation
    read into `x`, and whether a universe reaches `x` (`𝟙` and `W` both do). -/
theorem Tm.cutSide_den (ρ : Val) {A X : Obj} (R : Tm A X) (W W' U : Tm X X) (e : W'.den ρ = W.den ρ)
    (hW : ∀ x y, W.den ρ x y → x = y) {x : Obj.El X} (hx : W.den ρ x x) :
    (∀ y, (Tm.cutSide R W' U).1.den ρ y x ↔ R.den ρ y x) ∧
      ((∃ y, (Tm.cutSide R W' U).2.den ρ y x) ↔ ∃ y, U.den ρ y x) := by
  unfold Tm.cutSide; split
  · simp only [Tm.compId_den, e]
    exact ⟨fun y => ⟨fun ⟨x', hr, hw⟩ => by obtain rfl := hW _ _ hw; exact hr, fun hr => ⟨x, hr, hx⟩⟩,
      ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨x, hx⟩⟩⟩
  · exact ⟨fun _ => Iff.rfl, Iff.rfl⟩

/-- `Tm.cutSide_den` with the frame on the relation's source (`Tm.cutSideL`). -/
theorem Tm.cutSideL_den (ρ : Val) {A X : Obj} (R : Tm X A) (W W' U : Tm X X) (e : W'.den ρ = W.den ρ)
    (hW : ∀ x y, W.den ρ x y → x = y) {x : Obj.El X} (hx : W.den ρ x x) :
    (∀ y, (Tm.cutSideL W' R U).1.den ρ x y ↔ R.den ρ x y) ∧
      ((∃ y, (Tm.cutSideL W' R U).2.den ρ y x) ↔ ∃ y, U.den ρ y x) := by
  unfold Tm.cutSideL; split
  · simp only [Tm.compId_den, e]
    exact ⟨fun y => ⟨fun ⟨x', hw, hr⟩ => by obtain rfl := hW _ _ hw; exact hr, fun hr => ⟨x, hx, hr⟩⟩,
      ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨x, hx⟩⟩⟩
  · exact ⟨fun _ => Iff.rfl, Iff.rfl⟩

/-- **`Tm.cutDiv` keeps the meaning between its universes**: a division's universes cut only pairs outside them. -/
theorem Tm.cutDiv_den (ρ : Val) {X Y : Obj} (t : Tm X Y) : ∀ (U U' : Tm X X) (V V' : Tm Y Y),
    U'.den ρ = U.den ρ → V'.den ρ = V.den ρ → (∀ x y, U.den ρ x y → x = y) → (∀ x y, V.den ρ x y → x = y) →
    U.den ρ ≫ (Tm.cutDiv cd U' V' t).den ρ ≫ V.den ρ = U.den ρ ≫ t.den ρ ≫ V.den ρ := by
  induction t with
  | meet P Q ihP ihQ =>
    intro U U' V V' eU eV hU hV
    have hp := (coref_comp_eq_iff hU hV).1 (ihP U U' V V' eU eV hU hV)
    have hq := (coref_comp_eq_iff hU hV).1 (ihQ U U' V V' eU eV hU hV)
    exact (coref_comp_eq_iff hU hV).2 fun a b hu hv => and_congr (hp a b hu hv) (hq a b hu hv)
  | conv P ih =>
    intro U U' V V' eU eV hU hV
    have hp := (coref_comp_eq_iff hV hU).1 (ih V V' U U' eV eU hV hU)
    exact (coref_comp_eq_iff hU hV).2 fun a b hu hv => hp b a hv hu
  | rdiv R S UA UB =>
    intro U U' V V' eU eV hU hV
    refine (coref_comp_eq_iff hU hV).2 fun a b hu hv => ?_
    obtain ⟨hR, hA⟩ := Tm.cutSideL_den ρ R U U' UA eU hU hu
    obtain ⟨hS', hB⟩ := Tm.cutSideL_den ρ S V V' UB eV hV hv
    have hS : ∀ c, (if S.dem (Dem.empty cd) [] true then (Tm.cutSideL V' S UB).1 else S).den ρ b c ↔ S.den ρ b c :=
      fun c => by split; exacts [hS' c, Iff.rfl]
    show rdivDen ((Tm.cutSideL U' R UA).1.den ρ) ((if S.dem (Dem.empty cd) [] true then (Tm.cutSideL V' S UB).1 else S).den ρ) ((Tm.cutSideL U' R UA).2.den ρ)
      ((Tm.cutSideL V' S UB).2.den ρ) a b ↔ rdivDen (R.den ρ) (S.den ρ) (UA.den ρ) (UB.den ρ) a b
    rw [rdivDen_iff, rdivDen_iff]
    exact and_congr (forall_congr' fun c => imp_congr (hS c) (hR c)) (or_congr (exists_congr hS) (and_congr hA hB))
  | ldiv R S UB UC =>
    intro U U' V V' eU eV hU hV
    refine (coref_comp_eq_iff hU hV).2 fun a b hu hv => ?_
    obtain ⟨hR, hB⟩ := Tm.cutSide_den ρ R U U' UB eU hU hu
    obtain ⟨hS', hC⟩ := Tm.cutSide_den ρ S V V' UC eV hV hv
    have hS : ∀ x, (if S.dem (Dem.empty cd) [] true then (Tm.cutSide S V' UC).1 else S).den ρ x b ↔ S.den ρ x b :=
      fun x => by split; exacts [hS' x, Iff.rfl]
    show ldivDen ((Tm.cutSide R U' UB).1.den ρ) ((if S.dem (Dem.empty cd) [] true then (Tm.cutSide S V' UC).1 else S).den ρ) ((Tm.cutSide R U' UB).2.den ρ)
      ((Tm.cutSide S V' UC).2.den ρ) a b ↔ ldivDen (R.den ρ) (S.den ρ) (UB.den ρ) (UC.den ρ) a b
    rw [ldivDen_iff, ldivDen_iff]
    exact and_congr (forall_congr' fun x => imp_congr (hR x) (hS x)) (or_congr (exists_congr hR) (and_congr hB hC))
  | _ => intros; rfl

theorem coref_self {α : Type} {U : _root_.Rel α α} (h : ∀ x y, U x y → x = y) : U ≫ U = U :=
  Core.Rel.ext fun a b => ⟨fun ⟨m, h₁, h₂⟩ => by obtain rfl := h _ _ h₁; exact h₂, fun hu => by
    obtain rfl := h _ _ hu; exact ⟨a, hu, hu⟩⟩

/-- `Tm.uniLeft` hands a coreflexive `W` with `U ≫ W = U`. -/
theorem Tm.uniLeft_den {A M : Obj} (U : Tm A M) {W : Tm M M} (h : U.uniLeft = some W) :
    (∀ ρ, U.den ρ ≫ W.den ρ = U.den ρ ∧ ∀ x y, W.den ρ x y → x = y) ∧ (U.WF → W.WF) := by
  unfold Tm.uniLeft at h; split at h
  · cases h
    refine ⟨fun ρ => ⟨Core.Rel.ext fun a b => ?_, fun x y h => ?_⟩, fun h => ⟨rfl, h⟩⟩
    · rw [Tm.ran_den]; exact ⟨fun ⟨_, h, e, _⟩ => e ▸ h, fun h => ⟨b, h, rfl, a, h, h⟩⟩
    · rw [Tm.ran_den] at h; exact h.1
  · split at h
    · next e =>
      subst e
      obtain ⟨⟨W', ⟨_, p, w⟩⟩, _, rfl⟩ := Option.map_eq_some_iff.1 h
      have c := fun ρ x y h => eq_of_heq ((p ρ).2 x y h)
      exact ⟨fun ρ => by rw [(p ρ).1]; exact ⟨coref_self (c ρ), c ρ⟩, w⟩
    · cases h

/-- `Tm.uniRight` hands a coreflexive `W` with `W ≫ V = V`. -/
theorem Tm.uniRight_den {B C : Obj} (V : Tm B C) {W : Tm B B} (h : V.uniRight = some W) :
    (∀ ρ, W.den ρ ≫ V.den ρ = V.den ρ ∧ ∀ x y, W.den ρ x y → x = y) ∧ (V.WF → W.WF) := by
  unfold Tm.uniRight at h; split at h
  · cases h
    refine ⟨fun ρ => ⟨Core.Rel.ext fun a b => ?_, fun x y h => ?_⟩, fun h => ⟨rfl, h⟩⟩
    · rw [Tm.dom_den]; exact ⟨fun ⟨_, ⟨e, _⟩, h⟩ => e ▸ h, fun h => ⟨a, ⟨rfl, b, h, h⟩, h⟩⟩
    · rw [Tm.dom_den] at h; exact h.1
  · split at h
    · next e =>
      subst e
      obtain ⟨⟨W', ⟨_, p, w⟩⟩, _, rfl⟩ := Option.map_eq_some_iff.1 h
      have c := fun ρ x y h => eq_of_heq ((p ρ).2 x y h)
      exact ⟨fun ρ => by rw [(p ρ).1]; exact ⟨coref_self (c ρ), c ρ⟩, w⟩
    · cases h

theorem Tm.cutComp_den (ρ : Val) {A M B C : Obj} (U : Tm A M) (t : Tm M B) (V : Tm B C) :
    (Tm.cutComp cd U t V).den ρ = (Tm.comp U t).den ρ ≫ V.den ρ := by
  unfold Tm.cutComp; split
  · next U' V' hU hV =>
    have hU := (Tm.uniLeft_den U hU).1 ρ; have hV := (Tm.uniRight_den V hV).1 ρ
    -- `(U ≫ c) ≫ V = U ≫ (U' ≫ c ≫ V') ≫ V`, at `c` the term cut and at `c` the term
    have key : ∀ c : _root_.Rel (Obj.El M) (Obj.El B), (U.den ρ ≫ c) ≫ V.den ρ =
        U.den ρ ≫ (U'.den ρ ≫ c ≫ V'.den ρ) ≫ V.den ρ := fun c => by
      conv_lhs => rw [← hU.1, ← hV.1]
      simp only [Relation.comp_assoc]
    show (U.den ρ ≫ (Tm.cutDiv cd U' V' t).den ρ) ≫ V.den ρ = (U.den ρ ≫ t.den ρ) ≫ V.den ρ
    rw [key, key, Tm.cutDiv_den ρ t _ _ _ _ rfl rfl hU.2 hV.2]
  · exact Tm.setComp_den ρ _ _

theorem Tm.cutRight_den (ρ : Val) {A B C : Obj} (t : Tm A B) (u : Tm B C) :
    (Tm.cutRight cd t u).den ρ = t.den ρ ≫ u.den ρ := by
  unfold Tm.cutRight; split
  · next V' hV =>
    have hV := (Tm.uniRight_den u hV).1 ρ
    have h : (Tm.cutDiv cd .id V' t).den ρ ≫ V'.den ρ = t.den ρ ≫ V'.den ρ :=
      (Relation.eq_comp.symm.trans (Tm.cutDiv_den ρ t .id .id V' V' rfl rfl (fun _ _ h => h) hV.2)).trans Relation.eq_comp
    rw [Tm.setComp_den]; show (Tm.cutDiv cd .id V' t).den ρ ≫ u.den ρ = t.den ρ ≫ u.den ρ
    rw [← hV.1]; simp only [← Relation.comp_assoc, h]
  · exact Tm.setComp_den ρ _ _

theorem Tm.compPlan_den (ρ : Val) {A B C : Obj} (t : Tm A B) (u : Tm B C) :
    (Tm.compPlan cd t u).den ρ = t.den ρ ≫ u.den ρ := by
  unfold Tm.compPlan; split
  · exact Relation.eq_comp.symm
  · split
    · simp only [Tm.den, Tm.topComp_den]; exact Relation.comp_assoc
    · exact Tm.topComp_den ρ _ _
  · exact Tm.topComp_den ρ _ _
  · exact Tm.cutComp_den ρ _ _ _
  · exact Tm.cutRight_den ρ _ _

theorem Tm.compPlanL_den (ρ : Val) {A B C : Obj} (t : Tm A B) (u : Tm B C) :
    (Tm.compPlanL cd t u).den ρ = t.den ρ ≫ u.den ρ := by
  induction u generalizing A with
  | comp u w ihu _ => rw [Tm.compPlanL, Tm.compPlan_den, ihu t]; exact Relation.comp_assoc
  | _ => exact Tm.compPlan_den ρ _ _

/-! Planning keeps `Tm.WF`, so the converse of a planned term is `convTm`'s (`Tm.WF.convOK`). -/

theorem Tm.WF.prim_find {A B : Obj} {s : String} {r : Prim} (h : Prim.find? s = some r) : (Tm.prim (A := A) (B := B) r).WF := by
  have e : r.sym = s := by simpa using List.find?_some h
  show Prim.find? r.sym = some r; rw [e, h]

theorem Tm.subst_WF (σ : Subst) (hσ : ∀ j C D x, σ j C D = some x → x.WF) :
    ∀ (hd : Bool) {A B : Obj} (t : Tm A B), t.WF → (t.subst σ hd).WF := by
  intro hd A B t ht
  induction t generalizing σ hd with
  | var k =>
    simp only [Tm.subst]; split
    · trivial
    · cases e : σ k _ _ with
      | none => trivial
      | some x => exact hσ _ _ _ _ e
  | nu k S b ihS ihb | mu k w n b ihb | hylo k w b ihb =>
    first
      | exact ⟨ihS σ hσ _ ht.1, ihb _ (fun j C D x e => by simp only [Subst.erase] at e; split at e; cases e; exact hσ _ _ _ _ e) _ ht.2⟩
      | exact ihb _ (fun j C D x e => by simp only [Subst.erase] at e; split at e; cases e; exact hσ _ _ _ _ e) _ ht
  | comp _ _ ihR ihS | meet _ _ ihR ihS | join _ _ ihR ihS | diff _ _ ihR ihS | pair _ _ ihR ihS
  | fold _ _ ihR ihS | foldr _ _ ihR ihS | arg _ _ ihR ihS => exact ⟨ihR σ hσ _ ht.1, ihS σ hσ _ ht.2⟩
  | ldiv _ _ _ _ ihR ihS ihU ihV | rdiv _ _ _ _ ihR ihS ihU ihV =>
    exact ⟨ihR σ hσ _ ht.1, ihS σ hσ _ ht.2.1, ihU σ hσ _ ht.2.2.1, ihV σ hσ _ ht.2.2.2⟩
  | conv _ ih | top _ ih | lam _ ih => exact ih σ hσ _ ht
  | _ => exact ht

/-- `Tm.WF` of a term built from structural nodes, rows `prims` lists and parts already `WF`. -/
local macro "wf_tac" : tactic => `(tactic| repeat' first | refine ⟨?_, ?_⟩ | exact True.intro | assumption | exact rfl)

/-- A lifted term keeps `Tm.WF`: the rows `Tm.lift` writes (`dom`, `foldI`) are the ones `prims` lists, every other
    node is the term's own or structural; by `Tm.lift_den`'s induction, its three parts. -/
theorem Tm.lift_WF (I : Obj) {A B : Obj} (t : Tm A B) (ht : t.WF) {l : Tm I (.prod A B)} (h : t.lift cd I = some l) :
    l.WF := by
  -- every node a structural one, a row `prims` lists or a part already `WF`
  have hc : ∀ {A B : Obj} (t : Tm A B), t.WF → (t.const cd I).WF := fun t h => by
    unfold Tm.const Tm.constRun; split <;> split <;> wf_tac
  have hrd : ∀ {A B C D : Obj} (f : Tm A B) (l : Tm I (.prod C D)) r, l.WF → Tm.liftRanDom I f l = some r → r.WF := by
    intro A B C D f l r hl h
    unfold Tm.liftRanDom at h; split at h
    · split at h
      · rename_i e; obtain ⟨_, _, rfl, rfl⟩ := e; cases h; simp only [cast_eq]; wf_tac
      · split at h
        · rename_i e; obtain ⟨_, _, rfl, rfl⟩ := e; cases h; simp only [cast_eq]; wf_tac
        · cases h
    · cases h
  have hdk : ∀ {A B C D : Obj} (f : Tm A B) (k : Tm (.prod I C) D) r, k.WF → Tm.liftDomK I f k = some r → r.WF := by
    intro A B C D f k r hk h
    unfold Tm.liftDomK at h; split at h
    · split at h
      · rename_i e; obtain ⟨_, _, rfl, rfl⟩ := e; cases h; simp only [cast_eq]; wf_tac
      · cases h
    · cases h
  suffices H : ∀ {A B : Obj} (t : Tm A B), t.WF →
      (∀ l : Tm I (.prod A B), t.lift cd I = some l → l.WF) ∧
      (∀ ps (f' : Tm (.prod I A) (.prod I B)), t.liftRow cd I ps = some f' → f'.WF) ∧
      ∀ (l : Tm I (.prod A B)) (k : Tm (.prod I A) B), l.WF → t.liftK cd I l = some k → k.WF from (H t ht).1 l h
  -- a node whose keyed form is `π₂t` closed, else its family read at the key (`Tm.liftK`'s last case)
  have dflt : ∀ {A B : Obj} {t : Tm A B}, t.WF →
      (∀ l, t.liftK cd I l = if t.fv.isEmpty then some (.comp .outr t) else some (.comp l.key .outr)) →
      ∀ (l : Tm I (.prod A B)) (k : Tm (.prod I A) B), l.WF → t.liftK cd I l = some k → k.WF := by
    intro A B t ht e l k hl hk; rw [e] at hk; split at hk <;> (cases hk; wf_tac)
  intro A B t
  induction t with
  | var k =>
    exact fun ht => ⟨fun l h => by simp only [Tm.lift, Option.some.injEq] at h; subst h; trivial,
      fun _ _ h => by simp [Tm.liftRow] at h, dflt ht fun _ => rfl⟩
  | top V ih =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k _ hk => ?_⟩
    · simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨V', hV, rfl⟩ := h
      have := (ih ht).1 _ hV; wf_tac
    · simp only [Tm.liftK] at hk; split at hk
      · cases hk; exact ⟨True.intro, ht⟩
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hk
      obtain ⟨V', hV, rfl⟩ := hk
      have := (ih ht).1 _ hV; wf_tac
  | comp R S ihR ihS =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k hl hk => ?_⟩
    · simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨S', hS, k, hk, R', hR, rfl⟩ := h
      have := (ihR ht.1).1 _ hR; have := (ihS ht.2).2.2 _ _ ((ihS ht.2).1 _ hS) hk; wf_tac
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact ⟨True.intro, ht⟩
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨R', hR, kR, hkR, S', hS, kS, hkS, rfl⟩ := hk
    have := (ihR ht.1).2.2 _ _ ((ihR ht.1).1 _ hR) hkR; have := (ihS ht.2).2.2 _ _ ((ihS ht.2).1 _ hS) hkS; wf_tac
  | conv R ih =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, dflt ht fun _ => rfl⟩
    simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨R', hR, rfl⟩ := h
    have := (ih ht).1 _ hR; wf_tac
  | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k hl hk => ?_⟩
    · simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨R', hR, S', hS, h⟩ := h
      have wR := (ihR ht.1).1 _ hR; have wS := (ihS ht.2).1 _ hS
      first
      | (subst h; wf_tac)
      | (split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h <;> obtain ⟨k, hk, rfl⟩ := h
         · have := (ihR ht.1).2.2 _ _ wR hk; wf_tac
         · have := (ihS ht.2).2.2 _ _ wS hk; wf_tac)
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact ⟨True.intro, ht⟩
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨R', hR, kR, hkR, S', hS, kS, hkS, rfl⟩ := hk
    have := (ihR ht.1).2.2 _ _ ((ihR ht.1).1 _ hR) hkR; have := (ihS ht.2).2.2 _ _ ((ihS ht.2).1 _ hS) hkS; wf_tac
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, dflt ht fun _ => rfl⟩
    simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨R', hR, S', hS, U', hU, V', hV, rfl⟩ := h
    have := (ihR ht.1).1 _ hR; have := (ihS ht.2.1).1 _ hS; have := (ihU ht.2.2.1).1 _ hU
    have := (ihV ht.2.2.2).1 _ hV; wf_tac
  | lam R ih =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k _ hk => ?_⟩
    · simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨R', hR, rfl⟩ := h
      have := (ih ht).1 _ hR; wf_tac
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact ⟨True.intro, ht⟩
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨R', hR, kR, hkR, rfl⟩ := hk
    have := (ih ht).2.2 _ _ ((ih ht).1 _ hR) hkR; wf_tac
  | fold e S ihe ihS =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, fun l k _ hk => ?_⟩
    · simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e', he, S', hS, kS, hkS, rfl⟩ := h
      have := (ihe ht.1).1 _ he; have := (ihS ht.2).2.2 _ _ ((ihS ht.2).1 _ hS) hkS; wf_tac
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact ⟨True.intro, ht⟩
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨e', he, S', hS, kS, hkS, rfl⟩ := hk
    have := (ihe ht.1).1 _ he; have := (ihS ht.2).2.2 _ _ ((ihS ht.2).1 _ hS) hkS; wf_tac
  | foldr e S ihe ihS =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, dflt ht fun _ => rfl⟩
    simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨e', he, S', hS, kS, hkS, rfl⟩ := h
    have := (ihe ht.1).1 _ he; have := (ihS ht.2).2.2 _ _ ((ihS ht.2).1 _ hS) hkS; wf_tac
  | nu k S b ihS ihb =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, dflt ht fun _ => rfl⟩
    simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨S', hS, b', hb, rfl⟩ := h
    have := (ihS ht.1).1 _ hS; have := (ihb ht.2).1 _ hb; wf_tac
  | mu k w n b ih =>
    intro ht
    have h1 : ∀ l, (Tm.mu k w n b).lift cd I = some l → l.WF := fun l h => by
      simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact ((ih ht).1 _ hb : b'.WF)
    refine ⟨h1, fun _ _ h => by simp [Tm.liftRow] at h, fun l kt hl hk => ?_⟩
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact ⟨True.intro, ht⟩
    split at hk
    · next t' hd =>
      cases hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
      obtain ⟨b', hb', kb, hkb, hd⟩ := hd
      split at hd
      · cases hd
      cases hd
      exact Tm.subst_WF _ (fun j C D x e => by
        simp only [Subst.unkeyed] at e; split at e
        · rename_i hj; obtain ⟨rfl, rfl, rfl⟩ := hj; cases e; simp only [cast_eq]; wf_tac
        · cases e) false _ ((ih ht).2.2 _ _ ((ih ht).1 _ hb') hkb)
    · cases hk; wf_tac
  | hylo k w b ih =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => by simp [Tm.liftRow] at h, dflt ht fun _ => rfl⟩
    simp only [Tm.lift, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact ((ih ht).1 _ hb : b'.WF)
  | arg f x ihf ihx =>
    intro ht
    have hka : ∀ a', Tm.keyArg cd (x.lift cd I) (x.liftK cd I) = some a' → a'.WF := by
      intro a' h
      simp only [Tm.keyArg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x', hx, h⟩ := h
      have := (ihx ht.2).1 _ hx
      split at h
      · simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨kx, hkx, rfl⟩ := h
        have := (ihx ht.2).2.2 _ _ ‹_› hkx; wf_tac
      · cases h; wf_tac
    have hr : ∀ ps f', (Tm.arg f x).liftRow cd I ps = some f' → f'.WF := by
      intro ps f' h
      simp only [Tm.liftRow, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨g', hg, a', ha, rfl⟩ := h
      have := (ihf ht.1).2.1 _ _ hg; have := hka a' ha; wf_tac
    have h1 : ∀ l, (Tm.arg f x).lift cd I = some l → l.WF := by
      intro l h
      simp only [Tm.lift] at h
      split at h
      · cases h; exact hc _ ht
      · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
        obtain ⟨x', hx, h⟩ := h
        cases e : Tm.liftRanDom I f x' with
        | some r => rw [e] at h; cases h; exact hrd f x' _ ((ihx ht.2).1 _ hx) e
        | none =>
        rw [e] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨g', hg, a', ha, rfl⟩ := h
        have := (ihf ht.1).2.1 _ _ hg; have := hka a' ha; wf_tac
    refine ⟨h1, hr, fun l k hl hk => ?_⟩
    simp only [Tm.liftK] at hk; split at hk
    · cases hk; exact ⟨True.intro, ht⟩
    split at hk
    · next k' hd =>
      cases hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
      obtain ⟨x', hx', kx, hkx, hd⟩ := hd
      exact hdk f kx _ ((ihx ht.2).2.2 _ _ ((ihx ht.2).1 _ hx') hkx) hd
    split at hk
    · cases hk; wf_tac
    split at hk
    · next k' hd =>
      cases hk
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hd
      obtain ⟨g', hg, a', ha, rfl⟩ := hd
      have := (ihf ht.1).2.1 _ _ hg; have := hka a' ha; wf_tac
    · cases hk; wf_tac
  | prim r =>
    intro ht
    refine ⟨fun l h => ?_, fun _ _ h => ?_, dflt ht fun _ => rfl⟩
    · simp only [Tm.lift, Option.some.injEq] at h; subst h; exact hc _ ht
    · simp only [Tm.liftRow] at h; split at h
      · cases h; exact ht
      · cases h
  | _ =>
    exact fun ht => ⟨fun l h => by simp only [Tm.lift, Option.some.injEq] at h; subst h; exact hc _ ht,
      fun _ _ h => by simp [Tm.liftRow] at h, dflt ht fun _ => rfl⟩

theorem Tm.spine_WF {A B : Obj} (t : Tm A B) (h : t.WF) : t.spine.1.WF ∧ ∀ y ∈ t.spine.2, y.2.2.WF := by
  induction t with
  | arg f x ihf _ =>
    obtain ⟨h1, h2⟩ := ihf h.1
    refine ⟨h1, fun y hy => ?_⟩
    simp only [Tm.spine, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact h2 y hy
    · exact h.2
  | _ => exact ⟨h, nofun⟩

theorem Subst.args_WF : ∀ (ks : List Nat) (xs : List ((C D : Obj) × Tm C D)), (∀ y ∈ xs, y.2.2.WF) →
    ∀ j C D x, Subst.args ks xs j C D = some x → x.WF
  | [], _, _, _, _, _, _, hx => by cases hx; trivial
  | _ :: _, [], _, _, _, _, _, hx => by cases hx; trivial
  | k :: ks, ⟨C', D', x'⟩ :: xs, hs, j, C, D, x, hx => by
    simp only [Subst.args] at hx; split at hx
    · cases hx; split
      · next hh => obtain ⟨rfl, rfl⟩ := hh; exact hs _ (List.mem_cons_self ..)
      · trivial
    · exact Subst.args_WF ks xs (fun y hy => hs y (List.mem_cons_of_mem _ hy)) j C D x hx

theorem Tm.unfold_WF {D : Defs} (hW : D.WF) {ok} {A B : Obj} (t : Tm A B) (h : t.WF) : (t.unfold D ok).WF := by
  unfold Tm.unfold; split
  · next c cv os xs e =>
    split
    · next ks b D' hf =>
      split
      · have hs := t.spine_WF h; rw [e] at hs
        exact Tm.subst_WF _ (Subst.args_WF ks xs hs.2) _ _ (hW _ (Defs.find?_mem hf))
      · exact h
    · exact h
  · exact h

theorem Tm.fuseLam_WF {A B C : Obj} (t : Tm A B) (u : Tm B C) (ht : t.WF) (hu : u.WF) : (Tm.fuseLam t u).WF := by
  cases B <;> try exact ⟨ht, hu⟩
  rename_i B
  cases t <;> cases u <;> try exact ⟨ht, hu⟩
  rename_i S R
  cases R <;> try exact ⟨ht, hu⟩
  rename_i M X
  cases M <;> try exact ⟨ht, hu⟩
  change Tm.WF (if B.flat = true then _ else _); split
  · exact ⟨ht, hu.2⟩
  · exact ⟨ht, hu⟩

theorem Tm.setComp_WF {A B C : Obj} (t : Tm A B) (u : Tm B C) (ht : t.WF) (hu : u.WF) : (Tm.setComp t u).WF := by
  cases B <;> try exact Tm.fuseLam_WF _ _ ht hu
  cases t <;> try exact Tm.fuseLam_WF _ _ ht hu
  cases u <;> try exact Tm.fuseLam_WF _ _ ht hu
  rename_i R
  cases R <;> try exact Tm.fuseLam_WF _ _ ht hu
  show Tm.WF (dite _ _ _); split
  · next h => obtain ⟨rfl, -⟩ := h; exact ⟨ht, rfl⟩
  · exact ⟨ht, hu⟩

theorem Tm.topComp_WF {A B C : Obj} (V : Tm B B) (u : Tm B C) (hV : V.WF) (hu : u.WF) : (Tm.topComp (A := A) V u).WF := by
  unfold Tm.topComp; split
  · next h => subst h; cases V <;> first | exact hu | exact ⟨hV, hu⟩
  · exact ⟨hV, hu⟩

theorem Tm.cutSide_WF {A X : Obj} (R : Tm A X) (W U : Tm X X) (hR : R.WF) (hW : W.WF) (hU : U.WF) :
    (Tm.cutSide R W U).1.WF ∧ (Tm.cutSide R W U).2.WF := by
  unfold Tm.cutSide; split
  · exact ⟨Tm.compId_WF _ _ hR hW, hW⟩
  · exact ⟨hR, hU⟩

theorem Tm.cutSideL_WF {A X : Obj} (W : Tm X X) (R : Tm X A) (U : Tm X X) (hW : W.WF) (hR : R.WF) (hU : U.WF) :
    (Tm.cutSideL W R U).1.WF ∧ (Tm.cutSideL W R U).2.WF := by
  unfold Tm.cutSideL; split
  · exact ⟨Tm.compId_WF _ _ hW hR, hW⟩
  · exact ⟨hR, hU⟩

theorem Tm.cutDiv_WF {X Y : Obj} (t : Tm X Y) : ∀ (U : Tm X X) (V : Tm Y Y), U.WF → V.WF → t.WF →
    (Tm.cutDiv cd U V t).WF := by
  induction t with
  | meet P Q ihP ihQ => intro U V hU hV h; exact ⟨ihP U V hU hV h.1, ihQ U V hU hV h.2⟩
  | conv P ih => intro U V hU hV h; exact ih V U hV hU h
  | rdiv R S UA UB =>
    intro U V hU hV h; simp only [Tm.cutDiv]
    have hR := Tm.cutSideL_WF U R UA hU h.1 h.2.2.1; have hS := Tm.cutSideL_WF V S UB hV h.2.1 h.2.2.2
    exact ⟨hR.1, by split; exacts [hS.1, h.2.1], hR.2, hS.2⟩
  | ldiv R S UA UB =>
    intro U V hU hV h; simp only [Tm.cutDiv]
    have hR := Tm.cutSide_WF R U UA h.1 hU h.2.2.1; have hS := Tm.cutSide_WF S V UB h.2.1 hV h.2.2.2
    exact ⟨hR.1, by split; exacts [hS.1, h.2.1], hR.2, hS.2⟩
  | _ => intro _ _ _ _ h; exact h

theorem Tm.cutComp_WF {A M B C : Obj} (U : Tm A M) (t : Tm M B) (V : Tm B C) (hU : U.WF) (ht : t.WF) (hV : V.WF) :
    (Tm.cutComp cd U t V).WF := by
  unfold Tm.cutComp; split
  · next hU' hV' => exact ⟨⟨hU, Tm.cutDiv_WF t _ _ ((Tm.uniLeft_den U hU').2 hU) ((Tm.uniRight_den V hV').2 hV) ht⟩, hV⟩
  · exact Tm.setComp_WF _ _ ⟨hU, ht⟩ hV

theorem Tm.cutRight_WF {A B C : Obj} (t : Tm A B) (u : Tm B C) (ht : t.WF) (hu : u.WF) : (Tm.cutRight cd t u).WF := by
  unfold Tm.cutRight; split
  · next hV => exact Tm.setComp_WF _ _ (Tm.cutDiv_WF t _ _ trivial ((Tm.uniRight_den u hV).2 hu) ht) hu
  · exact Tm.setComp_WF _ _ ht hu

theorem Tm.compPlan_WF {A B C : Obj} (t : Tm A B) (u : Tm B C) (ht : t.WF) (hu : u.WF) : (Tm.compPlan cd t u).WF := by
  unfold Tm.compPlan; split
  · exact hu
  · split
    · exact ⟨Tm.topComp_WF _ _ ht hu.1, hu.2⟩
    · exact Tm.topComp_WF _ _ ht hu
  · exact Tm.topComp_WF _ _ ht hu
  · exact Tm.cutComp_WF _ _ _ ht.1 ht.2 hu
  · exact Tm.cutRight_WF _ _ ht hu

theorem Tm.compPlanL_WF {A B C : Obj} (t : Tm A B) (u : Tm B C) (ht : t.WF) (hu : u.WF) : (Tm.compPlanL cd t u).WF := by
  induction u generalizing A with
  | comp u w ihu _ => exact Tm.compPlan_WF _ _ (ihu t ht hu.1) hu.2
  | _ => exact Tm.compPlan_WF _ _ ht hu

/-- A converse read through one projection (`Proj`) is `WF` where its term is. -/
def Proj.WF {B A₁ A₂ : Obj} (p : Proj B A₁ A₂) : Prop := Sum.elim (fun z => z.WF) (fun z => z.WF) p

theorem Proj.pre_WF {C B A₁ A₂ : Obj} {p : Tm C B} {x : Proj B A₁ A₂} (hp : p.WF) (hx : x.WF) : (Proj.pre p x).WF := by
  cases x <;> exact ⟨hp, hx⟩

theorem Proj.meet_WF {B A₁ A₂ : Obj} {x y : Proj B A₁ A₂} (hx : x.WF) (hy : y.WF) :
    Sum.elim (fun t => t.WF) Proj.WF (Proj.meet x y) := by
  cases x <;> cases y <;> first | exact ⟨hx, hy⟩ | exact ⟨hy, hx⟩

/-- `convArgTm` writes `f`'s row, `x` or `x'`: `WF` where they are. -/
theorem convArgTm_WF {A B C D : Obj} {f : Tm A B} {x : Tm C D} {x' : Except String (Tm D C)} (hf : f.WF) (hx : x.WF)
    (hx' : ∀ u, x' = .ok u → u.WF) : (convArgTm f x x').WF := by
  unfold convArgTm; split
  · split
    · exact ⟨hf, hx' _ rfl⟩
    · exact ⟨hf, hx⟩
  · exact ⟨hf, hx⟩

/-- **`convTm` keeps `Tm.WF`**: every row it writes is a `prims` row (`Prim.find?`), every call it meets names no
    converse (`WF`), so it throws there; one case per constructor, as `convTm_den`. -/
theorem convTm_WF : ∀ {A B : Obj} (t : Tm A B) (δ : Dem) (ds : List Bool), t.WF →
    (∀ u, convTm δ ds t = .ok u → u.WF) ∧
    (∀ A₁ A₂ (h : A = .prod A₁ A₂) p, convProj δ (h ▸ t) = .ok p → p.WF) := by
  intro A B t δ ds ht
  induction t generalizing δ ds with
  | val _ | uni _ | zero | ldiv _ _ _ _ _ _ _ _ | rdiv _ _ _ _ _ _ _ _ | nu _ _ _ _ _ | mu _ _ _ _ _ | top _ _ | lam _ _
  | mem | pi _ _ _ _ | foldr _ _ _ _ | fold _ _ _ _ | hylo _ _ _ _ | inl | inr | alpha _ _ | id | var _ | conv _ _ =>
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [convTm.eq_def] at hu; split at hu
      · cases hu; exact ht
      · cases hu <;> first | exact ht | trivial
    · intro A₁ A₂ h p hp; cases h <;> (dsimp only at hp; unfold convProj at hp; cases hp <;> trivial)
  | outl | outr =>
    refine ⟨fun u hu => ?_, fun A₁ A₂ h p hp => ?_⟩
    · rw [convTm.eq_def] at hu; split at hu
      · cases hu; exact ht
      · cases hu
    · cases h; dsimp only at hp; unfold convProj at hp; cases hp; trivial
  | prim r =>
    refine ⟨fun u hu => ?_, by intro A₁ A₂ h p hp; cases h; dsimp only at hp; unfold convProj at hp; cases hp⟩
    rw [convTm.eq_def] at hu; split at hu
    · cases hu; exact ht
    · dsimp only at hu; split at hu
      · next r' hr' => cases hu; obtain ⟨s, -, hs⟩ := Option.bind_eq_some_iff.mp hr'; exact Tm.WF.prim_find hs
      · cases hu; exact ht
  | call c cv os =>
    refine ⟨fun u hu => ?_, by intro A₁ A₂ h p hp; cases h; dsimp only at hp; unfold convProj at hp; cases hp⟩
    obtain rfl := ht
    rw [convTm.eq_def] at hu; split at hu
    · cases hu; exact rfl
    · cases hu
  | arg f x ihf ihx =>
    refine ⟨fun u hu => ?_, by intro A₁ A₂ h p hp; cases h; dsimp only at hp; unfold convProj at hp; cases hp⟩
    rw [convTm.eq_def] at hu; split at hu
    · cases hu; exact ht
    · dsimp only at hu; split at hu
      · cases hf : convTm δ (x.dem δ [] :: ds) f with
        | error l => simp only [hf] at hu; cases hu
        | ok f' =>
          simp only [hf] at hu
          cases f' <;> (have hu := Except.ok.inj hu; subst hu) <;>
            first
              | exact ht
              | exact ⟨(ihf δ _ ht.1).1 _ hf, ht.2⟩
              | exact convArgTm_WF ht.1 ht.2 fun u hu => (ihx δ [] ht.2).1 u hu
      · cases hu
  | comp R S ihR ihS =>
    refine ⟨fun u hu => ?_, fun A₁ A₂ h p hp => ?_⟩
    · rw [convTm.eq_def] at hu; split at hu
      · cases hu; exact ht
      cases hS : convTm δ [] S with
      | error l => simp only [hS] at hu; cases hu
      | ok s =>
        cases hR : convTm δ [] R with
        | error l => simp only [hS, hR] at hu; cases hu
        | ok r => simp only [hS, hR] at hu; cases hu; exact ⟨(ihS δ [] ht.2).1 _ hS, (ihR δ [] ht.1).1 _ hR⟩
    · cases h; dsimp only at hp; unfold convProj at hp
      cases hS : convTm δ [] S with
      | error l => simp only [hS] at hp; cases hp
      | ok s =>
        by_cases hl : s.lazyHead δ = true
        · rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_pos hl] at hp; cases hp
        cases hR : convProj δ R with
        | error l => rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_neg hl, hR] at hp; cases hp
        | ok x =>
          rw [hS] at hp; change (if s.lazyHead δ = true then _ else _) = _ at hp; rw [if_neg hl, hR] at hp; cases hp
          exact Proj.pre_WF ((ihS δ [] ht.2).1 _ hS) ((ihR δ [] ht.1).2 _ _ rfl x hR)
  | join R S ihR ihS | diff R S ihR ihS =>
    refine ⟨fun u hu => ?_, by intro A₁ A₂ h p hp; cases h; dsimp only at hp; unfold convProj at hp; cases hp⟩
    rw [convTm.eq_def] at hu; split at hu
    · cases hu; exact ht
    cases hR : convTm δ [] R with
    | error l => simp only [hR] at hu; cases hu
    | ok r =>
      cases hS : convTm δ [] S with
      | error l => simp only [hS, hR] at hu; cases hu
      | ok s => simp only [hS, hR] at hu; cases hu; exact ⟨(ihR δ [] ht.1).1 _ hR, (ihS δ [] ht.2).1 _ hS⟩
  | @meet A' _ R S ihR ihS =>
    have proj : ∀ A₁ A₂ (h : A' = .prod A₁ A₂) x y, convProj δ (h ▸ R) = .ok x → convProj δ (h ▸ S) = .ok y →
        Sum.elim (fun t => t.WF) Proj.WF (Proj.meet x y) := fun A₁ A₂ h x y hx hy =>
      Proj.meet_WF ((ihR δ [] ht.1).2 _ _ h x hx) ((ihS δ [] ht.2).2 _ _ h y hy)
    refine ⟨fun u hu => ?_, fun A₁ A₂ h p hp => ?_⟩
    · rw [convTm.eq_def] at hu; split at hu
      · cases hu; exact ht
      cases hR : convTm δ [] R with
      | ok r =>
        cases hS : convTm δ [] S with
        | ok s => simp only [hR, hS] at hu; cases hu; exact ⟨(ihR δ [] ht.1).1 _ hR, (ihS δ [] ht.2).1 _ hS⟩
        | error l =>
          simp only [hR, hS] at hu
          cases A' with
          | prod A₁ A₂ =>
            dsimp only at hu
            cases hx : convProj δ R with
            | error _ => simp [hx] at hu
            | ok x =>
              cases hy : convProj δ S with
              | error _ => simp [hx, hy] at hu
              | ok y =>
                have w := proj _ _ rfl x y hx hy
                cases hm : Proj.meet x y with
                | inr _ => simp [hx, hy, hm] at hu
                | inl t => simp only [hx, hy, hm] at hu; cases hu; rw [hm] at w; exact w
          | _ => simp at hu
      | error l =>
        simp only [hR] at hu
        cases A' with
        | prod A₁ A₂ =>
          dsimp only at hu
          cases hx : convProj δ R with
          | error _ => simp [hx] at hu
          | ok x =>
            cases hy : convProj δ S with
            | error _ => simp [hx, hy] at hu
            | ok y =>
              have w := proj _ _ rfl x y hx hy
              cases hm : Proj.meet x y with
              | inr _ => simp [hx, hy, hm] at hu
              | inl t => simp only [hx, hy, hm] at hu; cases hu; rw [hm] at w; exact w
        | _ => simp at hu
    · cases h; dsimp only at hp; unfold convProj at hp
      cases hx : convProj δ R with
      | error l => simp only [hx] at hp; cases hp
      | ok x =>
        cases hy : convProj δ S with
        | error l => simp only [hx, hy] at hp; cases hp
        | ok y =>
          have w := proj _ _ rfl x y hx hy
          cases hm : Proj.meet x y with
          | inl _ => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
          | inr z => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp; rw [hm] at w; exact w
  | @pair A' _ _ R S ihR ihS =>
    have hd : Prim.find? domRow.sym = some domRow := rfl
    have hRw := ht.1; have hSw := ht.2
    refine ⟨fun u hu => ?_, fun A₁ A₂ h p hp => ?_⟩
    · rw [convTm.eq_def] at hu; split at hu
      · cases hu; exact ht
      cases hR : convTm δ [] R with
      | ok r =>
        have hr := (ihR δ [] ht.1).1 _ hR
        cases hS : convTm δ [] S with
        | ok s =>
          have hs := (ihS δ [] ht.2).1 _ hS
          simp only [hR, hS] at hu; cases hu; simp only [Tm.WF, and_true, true_and, hr, hs]
        | error l => simp only [hR, hS] at hu; cases hu; simp only [pairTest, Tm.dom, Tm.WF, and_true, true_and, hr, hd, hSw]
      | error l =>
        cases hS : convTm δ [] S with
        | ok s =>
          have hs := (ihS δ [] ht.2).1 _ hS
          simp only [hR, hS] at hu; cases hu; simp only [pairTest, swapTm, Tm.dom, Tm.WF, and_true, true_and, hs, hd, hRw]
        | error l' =>
          simp only [hR, hS] at hu
          cases A' with
          | prod A₁ A₂ =>
            dsimp only at hu
            cases hx : convProj δ R with
            | error _ => simp [hx] at hu
            | ok x =>
              cases hy : convProj δ S with
              | error _ => simp [hx, hy] at hu
              | ok y =>
                have w := Proj.meet_WF (Proj.pre_WF (p := .outl) (by simp [Tm.WF]) ((ihR δ [] ht.1).2 _ _ rfl x hx))
                  (Proj.pre_WF (p := .outr) (by simp [Tm.WF]) ((ihS δ [] ht.2).2 _ _ rfl y hy))
                cases hm : Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
                | inr _ => simp [hx, hy, hm] at hu
                | inl t => simp only [hx, hy, hm] at hu; cases hu; rw [hm] at w; exact w
          | _ => simp at hu
    · cases h; dsimp only at hp; unfold convProj at hp
      cases hx : convProj δ R with
      | error l => simp only [hx] at hp; cases hp
      | ok x =>
        cases hy : convProj δ S with
        | error l => simp only [hx, hy] at hp; cases hp
        | ok y =>
          have w := Proj.meet_WF (Proj.pre_WF (p := .outl) (by simp [Tm.WF]) ((ihR δ [] ht.1).2 _ _ rfl x hx))
            (Proj.pre_WF (p := .outr) (by simp [Tm.WF]) ((ihS δ [] ht.2).2 _ _ rfl y hy))
          cases hm : Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
          | inl _ => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp
          | inr z => rw [hx, hy] at hp; dsimp only [Bind.bind, Except.bind] at hp; rw [hm] at hp; cases hp; rw [hm] at w; exact w

theorem Tm.planConv_den {A B : Obj} (r : Tm A B) (h : r.WF) :
    (∀ ρ, (r.planConv cd).den ρ = (r.den ρ)°) ∧ (r.planConv cd).WF := by
  unfold Tm.planConv; split
  · exact ⟨fun _ => rfl, h⟩
  · split
    · exact ⟨fun ρ => by show ((r.closeProd cd).1.den ρ)° = _; rw [(r.closeProd cd).2.1 ρ], (r.closeProd cd).2.2 h⟩
    split
    · next u hu => exact ⟨fun ρ => ((convTm_den ρ _ (Dem.empty cd) [] (Tm.WF.convOK ρ h)).1 u hu).1, (convTm_WF _ _ _ h).1 u hu⟩
    · exact ⟨fun _ => rfl, h⟩

/-- `τ(t)`, the pair test of `t` on the pairs in demand (Elab's `test`): a division within no universe (`𝟙`) runs
    its divisor on the pairs' sides (`divTest`), where whole it would read sides nothing bounds; through `°`. -/
def Tm.test (cd : CallDem) : {A B : Obj} → Tm A B → Tm (.prod A B) (.prod A B)
  | _, _, .conv R => .comp swapTm (.comp (R.test cd) swapTm)
  | _, _, .meet R S => .meet (R.test cd) (S.test cd)
  | _, _, .join R S => .join (R.test cd) (S.test cd)
  | _, _, .diff R S => .diff (R.test cd) (S.test cd)
  | _, _, .rdiv R S U V => match U, V with
    | .id, .id => divTest (R.test cd) S
    | _, _ => pairTest (.rdiv R S U V)
  | _, _, .ldiv R S U V => match U, V with
    | .id, .id => .diff .id (.dom (.comp (.pair (.comp .outl (R.planConv cd)) .outr) (.diff .id (S.test cd))))
    | _, _ => pairTest (.ldiv R S U V)
  | _, _, t => pairTest t

/-- `t` is a division within no universe, through `°`: `Tm.test` reads it on demand. -/
def Tm.divs : {A B : Obj} → Tm A B → Bool
  | _, _, .conv R => R.divs
  | _, _, .meet R S | _, _, .join R S | _, _, .diff R S => R.divs || S.divs
  | _, _, .rdiv _ _ .id .id | _, _, .ldiv _ _ .id .id => true
  | _, _, _ => false

theorem Tm.test_Test {A B : Obj} (t : Tm A B) : Tm.Test (t.test cd) := by
  induction t with
  | conv R ih => exact .swap ih
  | meet R S ih _ => exact .meetL _ ih
  | join R S ihR ihS => exact .join ihR ihS
  | diff R S ih _ => exact .diff _ ih
  | rdiv R S U V => simp only [Tm.test]; split
                    · exact .diff _ .id
                    · exact .dom _
  | ldiv R S U V => simp only [Tm.test]; split
                    · exact .diff _ .id
                    · exact .dom _
  | _ => exact .dom _

theorem Tm.test_back (ρ : Val) {A B : Obj} (t : Tm A B) (h : t.WF) :
    (Core.Rel.graph Prod.fst)° ≫ (t.test cd).den ρ ≫ Core.Rel.graph Prod.snd = t.den ρ := by
  induction t with
  | conv R ih =>
    show _ ≫ (Tm.comp swapTm (.comp (R.test cd) swapTm)).den ρ ≫ _ = _
    rw [Tm.swap_back ρ _ ((Tm.test_Test R).den_le ρ), ih h]; rfl
  | meet R S ihR ihS =>
    show _ ≫ ((R.test cd).den ρ ⊓ (S.test cd).den ρ) ≫ _ = _
    rw [inf_back ((Tm.test_Test R).den_le ρ) ((Tm.test_Test S).den_le ρ), ihR h.1, ihS h.2]; rfl
  | join R S ihR ihS =>
    show _ ≫ ((R.test cd).den ρ ⊔ (S.test cd).den ρ) ≫ _ = _
    rw [sup_back ((Tm.test_Test R).den_le ρ) ((Tm.test_Test S).den_le ρ), ihR h.1, ihS h.2]; rfl
  | diff R S ihR ihS =>
    show _ ≫ sdiff ((R.test cd).den ρ) ((S.test cd).den ρ) ≫ _ = _
    rw [sdiff_back ((Tm.test_Test R).den_le ρ) ((Tm.test_Test S).den_le ρ), ihR h.1, ihS h.2]; rfl
  | rdiv R S U V ihR =>
    simp only [Tm.test]; split
    · rw [Tm.divTest_back ρ _ _ ((Tm.test_Test R).den_le ρ), ihR h.1]
      funext a b; apply propext; simp only [Tm.den]; rw [rdivDen_iff, Core.Rel.rdiv_apply]
      exact ⟨fun h => ⟨h, Or.inr ⟨⟨a, rfl⟩, b, rfl⟩⟩, And.left⟩
    · exact Tm.pairTest_back ρ _
  | ldiv R S U V _ ihS =>
    simp only [Tm.test]; split
    · rw [Tm.ldivTest_back ρ _ _ ((Tm.test_Test S).den_le ρ), ihS h.2.1, (Tm.planConv_den R h.1).1 ρ]
      funext b c; apply propext; simp only [Tm.den]; rw [ldivDen_iff, Core.Rel.ldiv_apply]
      exact ⟨fun h => ⟨h, Or.inr ⟨⟨b, rfl⟩, c, rfl⟩⟩, And.left⟩
    · exact Tm.pairTest_back ρ _
  | _ => exact Tm.pairTest_back ρ _

theorem Tm.test_WF {A B : Obj} (t : Tm A B) (h : t.WF) : (t.test cd).WF := by
  have hd : Prim.find? domRow.sym = some domRow := rfl
  induction t with
  | conv R ih => exact ⟨⟨trivial, trivial⟩, ih h, ⟨trivial, trivial⟩⟩
  | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS => exact ⟨ihR h.1, ihS h.2⟩
  | rdiv R S U V ihR =>
    simp only [Tm.test]; split
    · exact ⟨trivial, ⟨hd, ⟨⟨trivial, ⟨trivial, h.2.1⟩⟩, ⟨trivial, ihR h.1⟩⟩⟩⟩
    · exact ⟨hd, ⟨trivial, ⟨trivial, h⟩⟩⟩
  | ldiv R S U V _ ihS =>
    simp only [Tm.test]; split
    · exact ⟨trivial, ⟨hd, ⟨⟨⟨trivial, (Tm.planConv_den R h.1).2⟩, trivial⟩, ⟨trivial, ihS h.2.1⟩⟩⟩⟩
    · exact ⟨hd, ⟨trivial, ⟨trivial, h⟩⟩⟩
  | _ => exact ⟨hd, ⟨trivial, ⟨trivial, h⟩⟩⟩

/-- `R ∩ t` as `⟨𝟙, R⟩ τ(t) π₂`: `t` tested on the pairs `R` relates (`Tm.testMeet`, where `R` runs and `t`
    divides; a meet of two divisions stays, for an enclosing meet to test both). -/
theorem Tm.testMeet_side {A B : Obj} (R t : Tm A B) (h : t.WF) (ρ : Val) :
    (Tm.comp (.pair .id R) (.comp (t.test cd) .outr)).den ρ = (Tm.meet R t).den ρ := by
  have hc := (Tm.test_Test (cd := cd) t).den_le ρ
  funext a b; apply propext
  simp only [Tm.den, Relation.Comp, rpair, graph, Pi.inf_apply, inf_Prop_eq]
  constructor
  · rintro ⟨q, ⟨⟨_, rfl⟩, hr⟩, q', hq, rfl⟩
    obtain rfl := hc _ _ hq
    exact ⟨hr, by rw [← Tm.test_back ρ t h]; exact (back_iff hc _ _).2 hq⟩
  · rintro ⟨hr, ht⟩
    exact ⟨(a, b), ⟨rfl, hr⟩, (a, b), (back_iff hc _ _).1 (by rw [Tm.test_back ρ t h]; exact ht), rfl⟩

/-- `t`'s left spine split at its head, `h ≫ r = t`: the plan folds `≫` to the left (`Tm.compPlanL`), so `π₁ ≫ u` reads
    `((π₁ ≫ u₁) ≫ u₂) ≫ …`. Its source object a variable, so the recursion is structural: by well-founded recursion the
    kernel deciding a lift (`Tm.lift`'s `isSome`) would compute `sizeOf` through a table's `USize`, which it cannot. -/
def Tm.headOf : {P C : Obj} → (t : Tm P C) →
    Option ((M : Obj) × (h : Tm P M) × (r : Tm M C) ×' (∀ ρ, (Tm.comp h r).den ρ = t.den ρ) ∧ (t.WF → h.WF ∧ r.WF))
  | _, _, .comp R S => some (match R.headOf with
    | some ⟨_, h, r, hd, w⟩ => ⟨_, h, .comp r S, fun ρ => by
        show h.den ρ ≫ (r.den ρ ≫ S.den ρ) = R.den ρ ≫ S.den ρ
        rw [← Relation.comp_assoc]; exact congrArg (· ≫ S.den ρ) (hd ρ), fun ht => ⟨(w ht.1).1, (w ht.1).2, ht.2⟩⟩
    | none => ⟨_, R, S, fun _ => rfl, fun ht => ht⟩)
  | _, _, _ => none

/-- `π₁t ∩ π₂` (`cor(t)`'s argument) where `t` divides (`Tm.divs`) as `τ(t) ≫ π₂`: the pairs in demand run the
    division's pair test, where the meet would run the division on its left side alone, which no universe bounds;
    where `t` runs closed as `ran⟨dom t, t⟩ ≫ π₂`, closed: the meet's sides are `t`'s pairs, which no side bounds. -/
-- pointfree-allow (owner E, 12-21): compiler meta-code returning `Option (Σ' term, certificate)`, not a relation
def Tm.testCor (cd : CallDem) {A B : Obj} (t : Tm A B) :
    Option ((u : Tm (.prod A B) B) ×' (t.WF → (∀ ρ, u.den ρ = (Tm.meet (.comp .outl t) .outr).den ρ) ∧ u.WF)) :=
  if t.divs then some ⟨.comp (t.test cd) .outr, fun ht => ⟨fun ρ => by
      have hc := (Tm.test_Test (cd := cd) t).den_le ρ
      funext p b; obtain ⟨a, b'⟩ := p; apply propext
      simp only [Tm.den, Relation.Comp, graph, Pi.inf_apply, inf_Prop_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩; obtain rfl := hc _ _ hq
        exact ⟨⟨a, rfl, by rw [← Tm.test_back ρ t ht]; exact (back_iff hc _ _).2 hq⟩, rfl⟩
      · rintro ⟨⟨_, rfl, ht'⟩, rfl⟩
        exact ⟨_, (back_iff hc _ _).1 (by rw [Tm.test_back ρ t ht]; exact ht'), rfl⟩,
      ⟨Tm.test_WF _ ht, trivial⟩⟩⟩
  -- run alone, so lazy nowhere (`lz`: a `bounds` row needs the meet's pairs to bound it) and closed (its variables'
  -- demand is their binders', which `Dem.empty` does not know)
  else if t.dem (Dem.empty cd) [] true || !t.fv.isEmpty then none
  else some ⟨.comp (Tm.ran (.pair (Tm.dom t) t)) .outr, fun ht => ⟨fun ρ => by
      funext p c; obtain ⟨a, b⟩ := p; apply propext
      show (∃ q, (Tm.ran (.pair (Tm.dom t) t)).den ρ (a, b) q ∧ c = q.2) ↔ ((∃ x, x = a ∧ t.den ρ x c) ∧ c = b)
      simp only [Tm.ran_den']
      constructor
      · rintro ⟨q, ⟨rfl, m, hd, hm⟩, rfl⟩
        rw [Tm.dom_den] at hd; obtain ⟨rfl, -⟩ := hd; exact ⟨⟨_, rfl, hm⟩, rfl⟩
      · rintro ⟨⟨_, rfl, hab⟩, rfl⟩
        refine ⟨_, ⟨rfl, _, ?_, hab⟩, rfl⟩; rw [Tm.dom_den]; exact ⟨rfl, _, hab, hab⟩,
      ⟨⟨rfl, ⟨rfl, ht⟩, ht⟩, trivial⟩⟩⟩

-- pointfree-allow (owner E, 12-21): compiler meta-code returning `Option (Σ' term, certificate)`, not a relation
def Tm.testMeet (cd : CallDem) (side : Bool) : {A B : Obj} → (t : Tm A B) → Option ((u : Tm A B) ×' (t.WF → (∀ ρ, u.den ρ = t.den ρ) ∧ u.WF))
  | _, _, .meet l .outr => match l.headOf with
    | some ⟨_, .outl, t, hl, wl⟩ => (t.testCor cd).map fun ⟨u, hu⟩ => ⟨u, fun h => ⟨fun ρ => by
        rw [(hu (wl h.1).2).1 ρ]; show _ ⊓ _ = l.den ρ ⊓ _; rw [← hl ρ], (hu (wl h.1).2).2⟩⟩
    | _ => none
  | _, _, .meet R t => if side && t.divs && !R.divs then some ⟨.comp (.pair .id R) (.comp (t.test cd) .outr), fun h =>
      ⟨Tm.testMeet_side R t h.2, ⟨trivial, h.1⟩, Tm.test_WF _ h.2, trivial⟩⟩ else none
  | _, _, _ => none

/-- `t` by `Tm.testMeet` where it applies. -/
def Tm.testOne (cd : CallDem) {A B : Obj} (side : Bool) (t : Tm A B) : Tm A B := match (t.testMeet cd side) with | some u => u.1 | none => t

theorem Tm.testOne_den {A B : Obj} (side : Bool) (t : Tm A B) (h : t.WF) :
    (∀ ρ, ((t.testOne cd side)).den ρ = t.den ρ) ∧ ((t.testOne cd side)).WF := by
  unfold Tm.testOne; split
  · next u _ => exact u.2 h
  · exact ⟨fun _ => rfl, h⟩

/-- `t` by `Tm.testMeet` without its side case, at `t` or at the argument `t` applies its row to (`dom` of an expanded
    `cor`), while planning: a converse planned above it then reads the test. -/
def Tm.cutTest (cd : CallDem) {A B : Obj} : Tm A B → Tm A B
  | .arg f x => .arg f ((x.testOne cd false))
  | t => (t.testOne cd false)

theorem Tm.cutTest_den {A B : Obj} (t : Tm A B) (h : t.WF) : (∀ ρ, (t.cutTest cd).den ρ = t.den ρ) ∧ (t.cutTest cd).WF := by
  unfold Tm.cutTest; split
  · next f x => have hx := Tm.testOne_den (cd := cd) false x h.2; exact ⟨fun ρ => by simp only [Tm.den, hx.1], h.1, hx.2⟩
  · exact Tm.testOne_den false _ h

/-- `plan` at a node; `sp`: the node is a spine (the function of an `arg`), whose `argDen` the run reads, so only
    its parts are planned and a converse stays a node. -/
def Tm.planAt (D : Defs) (cd : CallDem) : Bool → {A B : Obj} → Tm A B → Tm A B
  -- `S` from the unit behind its one key (`Tm.closeUnit`): a converse of `R S` runs `S` first, where no left side keys it
  | false, _, _, .comp R S => Tm.compPlanL cd (R.planAt D cd false) ((S.planAt D cd false).closeUnit cd)
  -- `R` planned first, so its rewrites run on the term the converse is taken of, never under a converse unseen
  | false, _, _, .conv R => ((R.planAt D cd false).planConv cd)
  | false, _, _, .meet R S => ((Tm.meet (R.planAt D cd false) (S.planAt D cd false)).cutTest cd)
  | false, _, _, .join R S => .join (R.planAt D cd false) (S.planAt D cd false)
  | false, _, _, .diff R S => .diff (R.planAt D cd false) (S.planAt D cd false)
  | false, _, _, .pair R S => .pair (R.planAt D cd false) (S.planAt D cd false)
  -- a division runs its operands with no side known (`GenK.ldiv`): a product in them closed (`Tm.closeProd`), as the
  -- build closes it, where its `π₁` would run with its domain unknown; a divisor that needs keys read only where the
  -- dividend has sources (`ldivDen_dom`, `rdivDen_ran`), so it runs knowing that side: only where the dividend runs
  -- alone (`lz`, closed), as `dom` runs it a second time outside the division, where a lazy one has no side known
  | false, _, _, .ldiv R S U V =>
    let r := ((R.planAt D cd false).closeProd cd).1; let s := ((S.planAt D cd false).closeProd cd).1
    .ldiv r (if s.dem (Dem.empty cd) [] true && !r.dem (Dem.empty cd) [] true && r.fv.isEmpty then .comp (Tm.dom r) s else s)
      (U.planAt D cd false) (V.planAt D cd false)
  | false, _, _, .rdiv R S U V =>
    let r := ((R.planAt D cd false).closeProd cd).1; let s := ((S.planAt D cd false).closeProd cd).1
    .rdiv (if r.dem (Dem.empty cd) [] true && !s.dem (Dem.empty cd) [] true && s.fv.isEmpty then .comp r (Tm.ran s) else r) s
      (U.planAt D cd false) (V.planAt D cd false)
  -- `⊤`'s target universe, at the unit its one key whatever the source writes (`Tm.closeUnit`)
  | false, _, _, .top V => .top ((V.planAt D cd false).closeUnit cd)
  | false, _, _, .lam R => .lam (R.planAt D cd false)
  | false, _, _, .fold e S => .fold (e.planAt D cd false) (S.planAt D cd false)
  | false, _, _, .foldr e S => .foldr (e.planAt D cd false) (S.planAt D cd false)
  | false, _, _, .nu k S b => .nu k (S.planAt D cd false) (b.planAt D cd false)
  | false, _, _, .mu k w n b => .mu k w n (b.planAt D cd false)
  | false, _, _, .hylo k w b => .hylo k w (b.planAt D cd false)
  | true, _, _, .conv R => .conv (R.planAt D cd true)
  | false, _, _, .arg f x => ((Tm.expand D (.arg (f.planAt D cd true) ((x.planAt D cd false).closeUnit cd))).cutTest cd)
  | true, _, _, .arg f x => .arg (f.planAt D cd true) ((x.planAt D cd false).closeUnit cd)
  | false, _, _, .call c cv os => Tm.expand D (.call c cv os)
  | _, _, _, t => t

/-- **Planning keeps `Tm.WF`**, by the induction of `Tm.planAt_den`: each rewrite writes only `WF` parts. -/
theorem Tm.planAt_WF {D : Defs} (hW : D.WF) {A B : Obj} (t : Tm A B) (h : t.WF) : ∀ sp, (t.planAt D cd sp).WF := by
  induction t with
  | comp R S ihR ihS => rintro (_ | _); exacts [Tm.compPlanL_WF _ _ (ihR h.1 false) (Tm.closeUnit_WF _ (ihS h.2 false)), h]
  | conv R ih =>
    rintro (_ | _)
    · exact (Tm.planConv_den _ (ih h false)).2
    · exact ih h true
  | arg f x ihf ihx =>
    have hx := Tm.closeUnit_WF (cd := cd) _ (ihx h.2 false)
    rintro (_ | _); exacts [(Tm.cutTest_den (Tm.expand D (.arg (f.planAt D cd true) ((x.planAt D cd false).closeUnit cd))) (Tm.unfold_WF hW _ ⟨ihf h.1 true, hx⟩)).2, ⟨ihf h.1 true, hx⟩]
  | call c cv os => rintro (_ | _); exacts [by simp only [Tm.planAt, Tm.expand]; exact Tm.unfold_WF hW _ h, h]
  | meet R S ihR ihS => rintro (_ | _); exacts [(Tm.cutTest_den (Tm.meet (R.planAt D cd false) (S.planAt D cd false)) ⟨ihR h.1 false, ihS h.2 false⟩).2, h]
  | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS | fold R S ihR ihS
  | foldr R S ihR ihS | nu _ R S ihR ihS => rintro (_ | _); exacts [⟨ihR h.1 false, ihS h.2 false⟩, h]
  | ldiv R S U V ihR ihS ihU ihV =>
    have wr := ((R.planAt D cd false).closeProd cd).2.2 (ihR h.1 false)
    have ws := ((S.planAt D cd false).closeProd cd).2.2 (ihS h.2.1 false)
    rintro (_ | _)
    · simp only [Tm.planAt]; split
      · exact ⟨wr, ⟨⟨rfl, wr⟩, ws⟩, ihU h.2.2.1 false, ihV h.2.2.2 false⟩
      · exact ⟨wr, ws, ihU h.2.2.1 false, ihV h.2.2.2 false⟩
    · exact h
  | rdiv R S U V ihR ihS ihU ihV =>
    have wr := ((R.planAt D cd false).closeProd cd).2.2 (ihR h.1 false)
    have ws := ((S.planAt D cd false).closeProd cd).2.2 (ihS h.2.1 false)
    rintro (_ | _)
    · simp only [Tm.planAt]; split
      · exact ⟨⟨wr, ⟨rfl, ws⟩⟩, ws, ihU h.2.2.1 false, ihV h.2.2.2 false⟩
      · exact ⟨wr, ws, ihU h.2.2.1 false, ihV h.2.2.2 false⟩
    · exact h
  | top V ih => rintro (_ | _); exacts [Tm.closeUnit_WF _ (ih h false), h]
  | lam V ih | mu _ _ _ V ih | hylo _ _ V ih => rintro (_ | _); exacts [ih h false, h]
  | _ => intro sp; cases sp <;> exact h

/-- **Planning keeps the meaning**, of a term and, at a spine, of the row or call it applies: one induction on `Tm`,
    one case per constructor, each citing the law of its rewrite (`compPlanL_den`, `convTm_den`) or congruence. -/
theorem Tm.planAt_den {D : Defs} (hW : D.WF) {A B : Obj} (t : Tm A B) (h : t.WF) : ∀ (sp : Bool) (ρ : Val),
    Callee.Tab ρ.δ D → (t.planAt D cd sp).den ρ = t.den ρ ∧ (sp = true → ∀ ss, (t.planAt D cd sp).argDen ρ ss = t.argDen ρ ss) := by
  induction t with
  | comp R S ihR ihS =>
    rintro (_ | _) ρ hl
    · exact ⟨by simp only [Tm.planAt, Tm.compPlanL_den, Tm.closeUnit_den, (ihR h.1 false ρ hl).1,
        (ihS h.2 false ρ hl).1, Tm.den], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | conv R ih =>
    rintro (_ | _) ρ hl
    · refine ⟨?_, nofun⟩
      simp only [Tm.planAt, (Tm.planConv_den _ (R.planAt_WF hW h false)).1 ρ, (ih h false ρ hl).1]; rfl
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ih h true ρ hl).1],
        fun _ ss => by simp only [Tm.planAt, Tm.argDen, (ih h true ρ hl).2 rfl ss]⟩
  | arg f x ihf ihx =>
    rintro (_ | _) ρ hl <;> have hf := (ihf h.1 true ρ hl).2 rfl <;>
      have hx := (Tm.closeUnit_den (cd := cd) ρ _).trans (ihx h.2 false ρ hl).1
    · have hc := Tm.cutTest_den (cd := cd) (Tm.expand D (.arg (f.planAt D cd true) ((x.planAt D cd false).closeUnit cd)))
        (Tm.unfold_WF hW _ ⟨f.planAt_WF hW h.1 true, Tm.closeUnit_WF _ (x.planAt_WF hW h.2 false)⟩)
      exact ⟨by simp only [Tm.planAt, hc.1 ρ]; simp only [Tm.expand, Tm.unfold_den ρ hl, Tm.den, hf, hx], nofun⟩
    · exact ⟨by simp only [Tm.planAt, Tm.den, hf, hx],
        fun _ ss => by simp only [Tm.planAt, Tm.argDen, hf, hx]⟩
  | call c cv os =>
    rintro (_ | _) ρ hl
    · exact ⟨by simp only [Tm.planAt, Tm.expand, Tm.unfold_den ρ hl], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | meet R S ihR ihS =>
    rintro (_ | _) ρ hl
    · have hc := Tm.cutTest_den (cd := cd) (Tm.meet (R.planAt D cd false) (S.planAt D cd false)) ⟨R.planAt_WF hW h.1 false, S.planAt_WF hW h.2 false⟩
      exact ⟨by simp only [Tm.planAt, hc.1 ρ, Tm.den, (ihR h.1 false ρ hl).1, (ihS h.2 false ρ hl).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS =>
    rintro (_ | _) ρ hl
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ihR h.1 false ρ hl).1, (ihS h.2 false ρ hl).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | ldiv R S U V ihR ihS ihU ihV | rdiv R S U V ihR ihS ihU ihV =>
    rintro (_ | _) ρ hl
    · refine ⟨?_, nofun⟩; simp only [Tm.planAt]; split <;> simp only [Tm.den, Tm.dom_den, Tm.ran_den,
        ((R.planAt D cd false).closeProd cd).2.1, ((S.planAt D cd false).closeProd cd).2.1, (ihR h.1 false ρ hl).1,
        (ihS h.2.1 false ρ hl).1, (ihU h.2.2.1 false ρ hl).1, (ihV h.2.2.2 false ρ hl).1, ldivDen_dom, rdivDen_ran]
    · exact ⟨rfl, fun _ _ => rfl⟩
  | top V ih =>
    rintro (_ | _) ρ hl
    · exact ⟨by simp only [Tm.planAt, Tm.den, Tm.closeUnit_den, (ih h false ρ hl).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | lam V ih =>
    rintro (_ | _) ρ hl
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ih h false ρ hl).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | fold e S ihe ihS | foldr e S ihe ihS =>
    rintro (_ | _) ρ hl
    · exact ⟨by simp only [Tm.planAt, Tm.den, (ihe h.1 false ρ hl).1, (ihS h.2 false ρ hl).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | nu k S b ihS ihb =>
    rintro (_ | _) ρ hl
    · refine ⟨?_, nofun⟩
      simp only [Tm.planAt, Tm.den, (ihS h.1 false ρ hl).1, fun X => (ihb h.2 false (ρ.bind k X) hl).1]
    · exact ⟨rfl, fun _ _ => rfl⟩
  | mu k w n b ih | hylo k w b ih =>
    rintro (_ | _) ρ hl
    · exact ⟨by simp only [Tm.planAt, Tm.den, fun X => (ih h false (ρ.bind k X) hl).1], nofun⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  | _ => intro sp ρ _; cases sp <;> exact ⟨rfl, fun _ _ => rfl⟩

/-- Every meet of the planned term by `Tm.testOne`, after planning: a division a universe is cut into
    (`Tm.cutComp`) is cut first, so only a division no universe bounds is read as its pair test; a converse over
    a test is planned again (`Tm.planConv`), which a division blocked. -/
def Tm.tests (cd : CallDem) : {A B : Obj} → Tm A B → Tm A B
  | _, _, .comp R S => .comp (R.tests cd) (S.tests cd)
  | _, _, .conv R => ((R.tests cd).planConv cd)
  | _, _, .meet R S => ((Tm.meet (R.tests cd) (S.tests cd)).testOne cd true)
  | _, _, .join R S => .join (R.tests cd) (S.tests cd)
  | _, _, .diff R S => .diff (R.tests cd) (S.tests cd)
  | _, _, .pair R S => .pair (R.tests cd) (S.tests cd)
  | _, _, .ldiv R S U V => .ldiv (R.tests cd) (S.tests cd) U V
  | _, _, .rdiv R S U V => .rdiv (R.tests cd) (S.tests cd) U V
  | _, _, .lam R => .lam (R.tests cd)
  | _, _, .fold e S => .fold (e.tests cd) (S.tests cd)
  | _, _, .foldr e S => .foldr (e.tests cd) (S.tests cd)
  | _, _, .nu k S b => .nu k (S.tests cd) (b.tests cd)
  | _, _, .mu k w n b => .mu k w n (b.tests cd)
  | _, _, .hylo k w b => .hylo k w (b.tests cd)
  | _, _, .arg f x => .arg f (x.tests cd)
  | _, _, t => t

theorem Tm.tests_den {A B : Obj} (t : Tm A B) (h : t.WF) : (∀ ρ, (t.tests cd).den ρ = t.den ρ) ∧ (t.tests cd).WF := by
  induction t with
  | meet R S ihR ihS =>
    have hR := ihR h.1; have hS := ihS h.2
    have hm := Tm.testOne_den (cd := cd) true (Tm.meet (R.tests cd) (S.tests cd)) ⟨hR.2, hS.2⟩
    exact ⟨fun ρ => by simp only [Tm.tests, hm.1 ρ, Tm.den, hR.1, hS.1], hm.2⟩
  | comp R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS | fold R S ihR ihS
  | foldr R S ihR ihS | nu _ R S ihR ihS =>
    have hR := ihR h.1; have hS := ihS h.2
    exact ⟨fun ρ => by simp only [Tm.tests, Tm.den, hR.1, hS.1], hR.2, hS.2⟩
  | ldiv R S U V ihR ihS | rdiv R S U V ihR ihS =>
    have hR := ihR h.1; have hS := ihS h.2.1
    exact ⟨fun ρ => by simp only [Tm.tests, Tm.den, hR.1, hS.1], hR.2, hS.2, h.2.2⟩
  | conv R ih =>
    have hR := ih h; have hc := Tm.planConv_den (cd := cd) _ hR.2
    exact ⟨fun ρ => by simp only [Tm.tests, hc.1 ρ, Tm.den, hR.1], hc.2⟩
  | lam R ih | mu _ _ _ R ih | hylo _ _ R ih =>
    have hR := ih h; exact ⟨fun ρ => by simp only [Tm.tests, Tm.den, hR.1], hR.2⟩
  | arg f x _ ihx => have hx := ihx h.2; exact ⟨fun ρ => by simp only [Tm.tests, Tm.den, hx.1], h.1, hx.2⟩
  | _ => exact ⟨fun _ => rfl, h⟩
/-- `t` with each part `Tm.divs` reads, a call whose planned body divides, unfolded: `Tm.test` reads a division by its
    shape, which a call hides. `π₁ ≫ t` through `π₁`, as `Tm.testMeet` reads it. An argument copied is a slot or runs on
    the pairs in demand, so a copy recomputes nothing. -/
def Tm.openDiv (D : Defs) : {A B : Obj} → Tm A B → Tm A B
  | _, _, .conv R => .conv (R.openDiv D)
  | _, _, .meet R S => .meet (R.openDiv D) (S.openDiv D)
  | _, _, .join R S => .join (R.openDiv D) (S.openDiv D)
  | _, _, .diff R S => .diff (R.openDiv D) (S.openDiv D)
  | _, _, .comp .outl R => .comp .outl (R.openDiv D)
  | _, _, t => t.unfold D fun _ {_ _} b _ => b.divs

theorem Tm.openDiv_den {D : Defs} (hW : D.WF) {A B : Obj} (t : Tm A B) (h : t.WF) :
    (∀ ρ : Val, Callee.Tab ρ.δ D → (t.openDiv D).den ρ = t.den ρ) ∧ (t.openDiv D).WF := by
  induction t with
  | conv R ih => have hR := ih h; exact ⟨fun ρ hl => by simp only [Tm.openDiv, Tm.den, hR.1 ρ hl], hR.2⟩
  | meet R S ihR ihS | join R S ihR ihS | diff R S ihR ihS =>
    have hR := ihR h.1; have hS := ihS h.2
    exact ⟨fun ρ hl => by simp only [Tm.openDiv, Tm.den, hR.1 ρ hl, hS.1 ρ hl], hR.2, hS.2⟩
  | comp R S _ ihS =>
    cases R with
    | outl => have hS := ihS h.2; exact ⟨fun ρ hl => by simp only [Tm.openDiv, Tm.den, hS.1 ρ hl], h.1, hS.2⟩
    | _ => rw [Tm.openDiv]; · exact ⟨fun ρ hl => Tm.unfold_den ρ hl _, Tm.unfold_WF hW _ h⟩
           all_goals nofun
  | _ => simp only [Tm.openDiv]; exact ⟨fun ρ hl => Tm.unfold_den ρ hl _, Tm.unfold_WF hW _ h⟩

/-- Every meet of a planned term with its sides by `Tm.openDiv`, so `Tm.tests` tests a division a call names as one
    written there; the bodies of `D` are opened before it. -/
def Tm.opens (D : Defs) : {A B : Obj} → Tm A B → Tm A B
  | _, _, .comp R S => .comp (R.opens D) (S.opens D)
  | _, _, .conv R => .conv (R.opens D)
  | _, _, .meet R S => .meet ((R.opens D).openDiv D) ((S.opens D).openDiv D)
  | _, _, .join R S => .join (R.opens D) (S.opens D)
  | _, _, .diff R S => .diff (R.opens D) (S.opens D)
  | _, _, .pair R S => .pair (R.opens D) (S.opens D)
  | _, _, .ldiv R S U V => .ldiv (R.opens D) (S.opens D) U V
  | _, _, .rdiv R S U V => .rdiv (R.opens D) (S.opens D) U V
  | _, _, .lam R => .lam (R.opens D)
  | _, _, .fold e S => .fold (e.opens D) (S.opens D)
  | _, _, .foldr e S => .foldr (e.opens D) (S.opens D)
  | _, _, .nu k S b => .nu k (S.opens D) (b.opens D)
  | _, _, .mu k w n b => .mu k w n (b.opens D)
  | _, _, .hylo k w b => .hylo k w (b.opens D)
  | _, _, .arg f x => .arg f (x.opens D)
  | _, _, t => t

theorem Tm.opens_den {D : Defs} (hW : D.WF) {A B : Obj} (t : Tm A B) (h : t.WF) :
    (∀ ρ : Val, Callee.Tab ρ.δ D → (t.opens D).den ρ = t.den ρ) ∧ (t.opens D).WF := by
  induction t with
  | meet R S ihR ihS =>
    have hR := ihR h.1; have hS := ihS h.2
    have oR := Tm.openDiv_den hW _ hR.2; have oS := Tm.openDiv_den hW _ hS.2
    exact ⟨fun ρ hl => by simp only [Tm.opens, Tm.den, oR.1 ρ hl, oS.1 ρ hl, hR.1 ρ hl, hS.1 ρ hl], oR.2, oS.2⟩
  | comp R S ihR ihS | join R S ihR ihS | diff R S ihR ihS | pair R S ihR ihS | fold R S ihR ihS | foldr R S ihR ihS =>
    have hR := ihR h.1; have hS := ihS h.2
    exact ⟨fun ρ hl => by simp only [Tm.opens, Tm.den, hR.1 ρ hl, hS.1 ρ hl], hR.2, hS.2⟩
  | ldiv R S U V ihR ihS | rdiv R S U V ihR ihS =>
    have hR := ihR h.1; have hS := ihS h.2.1
    exact ⟨fun ρ hl => by simp only [Tm.opens, Tm.den, hR.1 ρ hl, hS.1 ρ hl], hR.2, hS.2, h.2.2⟩
  | conv R ih | lam R ih => have hR := ih h; exact ⟨fun ρ hl => by simp only [Tm.opens, Tm.den, hR.1 ρ hl], hR.2⟩
  | nu k S b ihS ihb =>
    have hS := ihS h.1; have hb := ihb h.2
    exact ⟨fun ρ hl => by simp only [Tm.opens, Tm.den, hS.1 ρ hl, fun X => hb.1 (ρ.bind k X) hl], hS.2, hb.2⟩
  | mu k _ _ R ih | hylo k _ R ih =>
    have hR := ih h; exact ⟨fun ρ hl => by simp only [Tm.opens, Tm.den, fun X => hR.1 (ρ.bind k X) hl], hR.2⟩
  | arg f x _ ihx => have hx := ihx h.2; exact ⟨fun ρ hl => by simp only [Tm.opens, Tm.den, hx.1 ρ hl], h.1, hx.2⟩
  | _ => exact ⟨fun _ _ => rfl, h⟩

/-- `t` planned against the planned table `D`: `Tm.planAt`, then the divisions its meets call opened (`Tm.opens`); none
    at an empty table, where the kernel computes the plan of a lifted body. -/
def Tm.planOpen (D : Defs) {A B : Obj} (t : Tm A B) : Tm A B :=
  match D with
  | [] => t.planAt [] (Defs.dem []) false
  | D => (t.planAt D D.dem false).opens D

theorem Tm.planOpen_den {D : Defs} (hW : D.WF) {A B : Obj} (t : Tm A B) (h : t.WF) :
    (∀ ρ : Val, Callee.Tab ρ.δ D → (t.planOpen D).den ρ = t.den ρ) ∧ (t.planOpen D).WF := by
  unfold Tm.planOpen; split
  · exact ⟨fun ρ hl => (t.planAt_den hW h false ρ hl).1, t.planAt_WF hW h false⟩
  · have ho := Tm.opens_den hW _ (t.planAt_WF (cd := D.dem) hW h false)
    exact ⟨fun ρ hl => (ho.1 ρ hl).trans (t.planAt_den hW h false ρ hl).1, ho.2⟩

/-- The table planned, each entry's body once (`Tm.planOpen`), its calls expanded from the entries after it, planned
    before it: what the program's terms are planned against. A body headed by a call whose own body divides is opened
    (`Tm.openDiv`), so a division is read through any depth of calls. A body closed as a program's plan is
    (`Tm.closeOne`): expanded at a call, it keeps the guard its own run has. -/
def Defs.planAt : Defs → Defs
  | [] => []
  | e :: ds => let ds' := Defs.planAt ds; ⟨e.c, e.os, e.ks, e.A, e.B, ((e.t.planOpen ds').openDiv ds').closeOne ds'.dem⟩ :: ds'

/-- Each entry's body by `Tm.tests`: the planned table the run reads, a body's meets cut once. -/
def Defs.tests (cd : CallDem) (D : Defs) : Defs := D.map fun e => ⟨e.c, e.os, e.ks, e.A, e.B, (e.t.tests cd)⟩

/-- **The planned table means the table** wherever `δ` reads it: each body planned keeps its meaning under its
    arguments, by `Tm.planOpen_den` against the entries after it, planned first. -/
theorem Defs.planAt_den {δ : Callee} : ∀ {D : Defs}, D.WF → Callee.Tab δ D → D.planAt.WF ∧ Callee.Tab δ D.planAt
  | [], _, _ => ⟨nofun, nofun⟩
  | e :: ds, hW, hD => by
    obtain ⟨hW', hD'⟩ := Defs.planAt_den (fun e h => hW e (List.mem_cons_of_mem _ h))
      (fun e h => hD e (List.mem_cons_of_mem _ h))
    have hp := Tm.planOpen_den hW' _ (hW e List.mem_cons_self)
    have he := Tm.openDiv_den hW' _ hp.2
    refine ⟨fun e' h' => ?_, fun e' h' => ?_⟩ <;> simp only [Defs.planAt, List.mem_cons] at h' <;> rcases h' with rfl | h'
    · exact Tm.closeOne_WF _ he.2
    · exact hW' e' h'
    · intro ss
      exact (hD e List.mem_cons_self ss).trans ((Tm.closeOne_den _ _).trans
        ((he.1 ⟨(Val.args e.ks ss).v, δ⟩ hD').trans (hp.1 _ hD'))).symm
    · exact hD' e' h'

theorem Defs.tests_den {δ : Callee} {D : Defs} (hW : D.WF) (hD : Callee.Tab δ D) :
    (D.tests cd).WF ∧ Callee.Tab δ (D.tests cd) := by
  refine ⟨fun e' h' => ?_, fun e' h' => ?_⟩ <;> simp only [Defs.tests, List.mem_map] at h' <;> obtain ⟨e, he, rfl⟩ := h'
  · exact (Tm.tests_den e.t (hW e he)).2
  · intro ss; exact (hD e he ss).trans ((Tm.tests_den e.t (hW e he)).1 _).symm

/-- The term that runs for the source term `s`, its calls read in the planned table `P` (`Defs.planAt`). -/
def Tm.plan (P : Defs) {A B : Obj} (s : Tm A B) : Tm A B := (((s.planOpen P).tests P.dem).closeOne P.dem)

/-- **`Tm.plan_den`**: the term that runs means the source term, at every valuation reading the planned table,
    wherever the source and the table's bodies are `WF`. -/
theorem Tm.plan_den {P : Defs} (hW : P.WF) {A B : Obj} (s : Tm A B) (h : s.WF) (ρ : Val) (hl : Callee.Tab ρ.δ P) :
    (s.plan P).den ρ = s.den ρ :=
  have ho := Tm.planOpen_den hW s h
  ((Tm.closeOne_den ρ _).trans ((Tm.tests_den _ ho.2).1 ρ)).trans (ho.1 ρ hl)

/-- Planning keeps `Tm.WF` (`Tm.planOpen_den`, `Tm.tests_den`, `Tm.closeOne_WF`): a planned term is itself a premise of
    `Tm.plan_den`, never computed to be checked. -/
theorem Tm.plan_WF {P : Defs} (hW : P.WF) {A B : Obj} (s : Tm A B) (h : s.WF) : (s.plan P).WF :=
  Tm.closeOne_WF _ (Tm.tests_den _ (Tm.planOpen_den hW s h).2).2

end Rel.Lang
