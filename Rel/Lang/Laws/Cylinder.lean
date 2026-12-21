module 


public import Rel.Lang.Laws.Relator






public import Rel.Lang.PreludeMerge public import Rel.Lang.PreludeTakeDrop @[expose] public section

/-! Den lemmas behind rows of the list programs (`ListFix`, `EstPoly`) on the `Vec` model. The two
laws of B&dM §7.4 (pp.182-183) that lived here, `estConcat` and `cons713`, are point-free laws in
`Rel/Lang/Laws/Prog.lean` (Division section), cited by `Rel/Programs/Cylinder.lean`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

variable {B : Obj}

/-- The prelude's `nonEmpty`, `dom(at(0))`, as a call. -/
def Tm.nonEmptyCall (B : Obj) (os : List Obj := [B]) : Tm (.arr B) (.arr B) :=
  .call [] `Rel.Prelude.prelude.nonEmpty (some `Rel.Prelude.prelude.nonEmpty.conv) os (Tm.dom (Tm.headAt (B := B)))

/-- `nonEmpty`'s body `dom(at(0))` is the coreflexive of the non-empty lists. -/
theorem Tm.nonEmptyBody_den {B : Obj} (ρ : Val) (xs ys : B.arr.El) :
    (Tm.dom (Tm.headAt (B := B))).den ρ xs ys ↔ ys = xs ∧ 0 < xs.length := by
  rw [Tm.dom_den]
  simp only [flip, Function.flip_def, Relation.Comp, Pi.inf_apply, inf_Prop_eq, Tm.headAt_den]
  constructor
  · rintro ⟨rfl, b, ⟨h, _⟩, _⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, _, ⟨h, rfl⟩, h, rfl⟩

/-- `nonEmpty` is the coreflexive of the non-empty lists, where the table holds its entry. -/
theorem Tm.nonEmptyCall_den {B : Obj} {os : List Obj} (ρ : Val) [hc : Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.nonEmpty, os, [], _, _, Tm.dom (Tm.headAt (B := B))⟩]
    (xs ys : B.arr.El) : (Tm.nonEmptyCall B os).den ρ xs ys ↔ ys = xs ∧ 0 < xs.length := by
  rw [Tm.nonEmptyCall, (Tm.call_den hc.has).1]; exact Tm.nonEmptyBody_den _ xs ys

/-- `nonEmpty` at its converse's name, as `al°` elaborates it. -/
def Tm.nonEmptyConvCall (B : Obj) (os : List Obj := [B]) : Tm (.arr B) (.arr B) :=
  .call [] `Rel.Prelude.prelude.nonEmpty.conv (some `Rel.Prelude.prelude.nonEmpty) os (Tm.dom (Tm.headAt (B := B)))

/-- `α = [τ, (𝟙×nonEmpty) cons] : A + A×[A] ⟶ [A]`, the constructor of the non-empty list `fix(NE(A))`. -/
def alTm (A : Obj) (os : List Obj) : Tm (.sum A (.prod A (.arr A))) (.arr A) :=
  (Tm.inl.conv.comp (Tm.prim (rowOf "τ") : Tm A (.arr A))).join
    (Tm.inr.conv.comp (((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.nonEmptyCall A os))).comp
      (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A))))

/-- `α°` as the program elaborates it: `[τ°, cons° (𝟙×nonEmpty)]`. -/
def alConvTm (A : Obj) (os : List Obj) : Tm (.arr A) (.sum A (.prod A (.arr A))) :=
  ((Tm.prim (rowOf "τ") : Tm A (.arr A)).conv.comp Tm.inl).join
    (((Tm.prim (rowOf "uncons") : Tm (.arr A) (.prod A (.arr A))).comp
      ((Tm.outl.comp (Tm.id.comp Tm.id)).pair (Tm.outr.comp ((Tm.nonEmptyConvCall A os).comp Tm.id)))).comp Tm.inr)

theorem Tm.nonEmptyConvCall_den {B : Obj} {os : List Obj} (ρ : Val)
    [hc : Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.nonEmpty.conv, os, [], _, _, Tm.dom (Tm.headAt (B := B))⟩] (xs ys : B.arr.El) :
    (Tm.nonEmptyConvCall B os).den ρ xs ys ↔ ys = xs ∧ 0 < xs.length := by
  rw [Tm.nonEmptyConvCall, (Tm.call_den hc.has).1]; exact Tm.nonEmptyBody_den _ xs ys

theorem alTm_inl (ρ : Val) {A : Obj} {os : List Obj} (a : A.El) (y : List A.El) :
    (alTm A os).den ρ (Sum.inl a) y ↔ y = [a] := by
  simp only [alTm, Tm.den, Prim.den_tau, Prim.den_cons, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl,
    Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair]
  simp [eq_comm]

theorem alTm_inr (ρ : Val) {A : Obj} {os : List Obj} [Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.nonEmpty, os, [], _, _, Tm.dom (Tm.headAt (B := A))⟩]
    (a : A.El) (m y : List A.El) :
    (alTm A os).den ρ (Sum.inr (a, m)) y ↔ y = a :: m ∧ 0 < m.length := by
  simp only [alTm, Tm.den, Prim.den_tau, Prim.den_cons, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl,
    Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair]
  simp [Tm.nonEmptyCall_den, eq_comm]
  exact and_comm

theorem alConvTm_iff (ρ : Val) {A : Obj} {os : List Obj} [Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.nonEmpty, os, [], _, _, Tm.dom (Tm.headAt (B := A))⟩]
    [Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.nonEmpty.conv, os, [], _, _, Tm.dom (Tm.headAt (B := A))⟩] (y : List A.El) (x : (Obj.sum A (.prod A (.arr A))).El) :
    (alConvTm A os).den ρ y x ↔ (alTm A os).den ρ x y := by
  rcases x with a | ⟨a, m⟩
  · rw [alTm_inl]
    simp only [alConvTm, Tm.den, Prim.den_tau, Prim.den_uncons, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl,
      Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair]
    simp [eq_comm]
  · rw [alTm_inr]
    simp only [alConvTm, Tm.den, Prim.den_tau, Prim.den_uncons, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl,
      Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair]
    simp [Tm.nonEmptyConvCall_den, eq_comm]

/-- Forgetting the non-empty proof and recovering it is the identity. -/
theorem toList_toNonEmpty_den {A : Obj} (ρ : Val) :
    (Tm.comp (.prim toListRow : Tm A.L⁺ (.arr A)) (.prim toNonEmptyRow : Tm (.arr A) A.L⁺)).den ρ =
      𝟙 _ := by
  simp only [Tm.den, Prim.den_toListRow, Prim.den_toNonEmptyRow]
  apply Core.Rel.ext
  intro xs ys
  exact ⟨fun ⟨_, hx, hy⟩ => Subtype.ext (hx.symm.trans hy), fun h => by cases h; exact ⟨xs.val, rfl, rfl⟩⟩

/-- Recovering the non-empty proof and forgetting it keeps precisely the non-empty arrays. -/
theorem toNonEmpty_toList_den {A : Obj} (ρ : Val) [Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.nonEmpty, [A], [], _, _, Tm.dom (Tm.headAt (B := A))⟩] :
    (Tm.comp (.prim toNonEmptyRow : Tm (.arr A) A.L⁺) (.prim toListRow : Tm A.L⁺ (.arr A))).den ρ =
      (Tm.nonEmptyCall A).den ρ := by
  change (Prim.den toNonEmptyRow (.arr A) A.L⁺ [] ≫ Prim.den toListRow A.L⁺ (.arr A) []) = _
  rw [Prim.den_toNonEmptyRow, Prim.den_toListRow]
  apply Core.Rel.ext
  intro xs ys
  rw [Tm.nonEmptyCall_den]
  constructor
  · rintro ⟨⟨zs, hz⟩, rfl, rfl⟩
    exact ⟨rfl, List.length_pos_iff.mpr hz⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨⟨_, List.length_pos_iff.mp hx⟩, rfl, rfl⟩

/-- `F(T) F(U) = F(T U)` as the program elaborates it. -/
theorem Tm.Fcomp_den {A B C : Obj} (ρ : Val) :
    Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp
      ((Tm.prim mapRow : Tm (.arr B) (.arr C)).arg (Tm.var 1 : Tm B C))) =
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr C)).arg ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C))) := by
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, mapDen_eq_listRelator]; exact Core.listRelator.map_comp _ _

/-- `moves` of the cylinder program as it elaborates (`moves(x) = (up(x), x, down(x))`, `up = ⟨drop(1), at(0) τ⟩cat`,
    `down = ⟨last τ, rdrop(1)⟩cat`, `moves ≜ ⟦up, 𝟙, down⟧ = ⟨up, ⟨𝟙, down τ⟩cons⟩cons`): `drop`/`rdrop` are
    `Tm.cutLit` calls of the prelude at the object instantiation `os`, `at(0)` is `Tm.headAt`. -/
def Tm.upBody (B : Obj) : Tm (.arr B) (.arr B) :=
  .comp (B := .prod (.arr B) (.arr B)) (.pair (Tm.cutLit B false .outr [1])
    (.comp (B := B) Tm.headAt (.prim (rowOf "τ")))) (.prim (rowOf "cat"))

def Tm.upCall (B : Obj) (os : List Obj) : Tm (.arr B) (.arr B) :=
  Tm.call [] `Rel.Programs.listFix.up (some `Rel.Programs.listFix.up.conv) os (Tm.upBody B)

def Tm.downBody (B : Obj) (os : List Obj) : Tm (.arr B) (.arr B) :=
  .comp (B := .prod (.arr B) (.arr B))
    (.pair (.comp (B := B) (Tm.lastCall B `Rel.Prelude.prelude.last (some `Rel.Prelude.prelude.last.conv) os)
        (.prim (rowOf "τ")))
      (Tm.cutLit B true .outl [1]))
    (.prim (rowOf "cat"))

def Tm.downCall (B : Obj) (os : List Obj) : Tm (.arr B) (.arr B) :=
  Tm.call [] `Rel.Programs.listFix.down (some `Rel.Programs.listFix.down.conv) os (Tm.downBody B os)

theorem Tm.upCall_den (ρ : Val) {B : Obj} {os : List Obj}
    [hc : Callee.Holds ρ.δ ⟨`Rel.Programs.listFix.up, os, [], _, _, Tm.upBody B⟩] (xs ys : Obj.El (.arr B)) :
    (Tm.upCall B os).den ρ xs ys ↔ ∃ a as, xs = a :: as ∧ ys = as ++ [a] := by
  rw [Tm.upCall, (Tm.call_den hc.has).1]
  simp only [Tm.upBody, Tm.den, Relation.Comp, Core.Rel.rpair, Prim.den_tau, Prim.den_cat, Tm.cutLit_dropOne,
    Tm.headAt_den]
  constructor
  · rintro ⟨q, ⟨⟨a, hxa⟩, c', ⟨h, hc'⟩, hq2⟩, hy⟩
    refine ⟨a, q.1, hxa, ?_⟩
    rw [hy, hq2]; subst hxa; simpa using hc'
  · rintro ⟨a, as, rfl, rfl⟩
    exact ⟨(as, [a]), ⟨⟨a, rfl⟩, a, ⟨by simp, by simp⟩, rfl⟩, rfl⟩

theorem Tm.downCall_den (ρ : Val) {B : Obj} {os : List Obj}
    [hc : Callee.Holds ρ.δ ⟨`Rel.Programs.listFix.down, os, [], _, _, Tm.downBody B os⟩]
    [Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.last, os, [], _, _,
      .comp (A := .arr B) (B := .prod (.arr B) B) (.prim (rowOf "unsnoc")) .outr⟩] (xs ys : Obj.El (.arr B)) :
    (Tm.downCall B os).den ρ xs ys ↔ ∃ bs c, xs = bs ++ [c] ∧ ys = c :: bs := by
  rw [Tm.downCall, (Tm.call_den hc.has).1]
  simp only [Tm.downBody, Tm.den, Relation.Comp, Core.Rel.rpair, Prim.den_tau, Prim.den_cat, Tm.lastCall_den,
    Tm.cutLit_rdropOne]
  constructor
  · rintro ⟨s, ⟨⟨e, ⟨zs, hzs⟩, hs1⟩, ⟨f, hf⟩⟩, hy⟩
    obtain ⟨-, he⟩ := List.append_inj' (hzs.symm.trans hf) (by simp)
    obtain rfl : e = f := List.singleton_inj.1 he
    exact ⟨s.2, e, hf, by rw [hy, hs1]; rfl⟩
  · rintro ⟨bs, c, rfl, rfl⟩
    exact ⟨([c], bs), ⟨⟨c, ⟨bs, rfl⟩, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩

theorem _root_.List.Forall₂.snoc_right {α β : Type} {R : α → β → Prop} :
    ∀ {bs : List β} {xs : List α} {c : β}, List.Forall₂ R xs (bs ++ [c]) → ∃ ys d, xs = ys ++ [d] ∧ List.Forall₂ R ys bs ∧ R d c := by
  intro bs
  induction bs with
  | nil => intro xs c h; cases h with | cons hr ht => cases ht; exact ⟨[], _, rfl, .nil, hr⟩
  | cons b bs ih =>
    intro xs c h
    cases h with | cons hr ht => obtain ⟨ys, d, rfl, h1, h2⟩ := ih ht; exact ⟨_ :: ys, d, rfl, .cons hr h1, h2⟩

/-- `ran(⟨⟩ nil)` at `[V]`: the base `[nil, S]` of a fold over `[nil, cons]` as the program elaborates it. -/
abbrev ranNil (V : Obj) : Tm (.arr V) (.arr V) :=
  (Tm.prim ranRow : Tm (.arr V) (.arr V)).arg (((Tm.uni (Gen.oneV false (USize.ofNat 1)).fst : Tm .one .one).comp
    (Tm.prim nilRow : Tm .one (.arr V))))

end Rel.Lang

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `τ ≤ τ τ est(S)`: `est(S)` of a one-element list is its element. -/
theorem Tm.tauEstPt_den {A : Obj} (ρ : Val) :
    LE.le
      (Tm.den ρ (Tm.prim (rowOf "τ") : Tm A A.arr))
      (Tm.den ρ (((Tm.prim (rowOf "τ") : Tm A A.arr).comp (Tm.prim (rowOf "τ") : Tm A.arr A.arr.arr)).comp
        (Tm.est (pairTest (Tm.var 0 : Tm A.arr A.arr))))) := by
  refine fun x ys h => ?_
  simp only [Tm.den, Relation.Comp, Tm.est_den, Prim.den_tau, Core.Rel.graph] at h ⊢
  subst h
  refine ⟨[[x]], ⟨[x], rfl, rfl⟩, (estDen_iff _ _ _).2 ⟨by simp, ?_⟩⟩
  rintro ⟨c, hc, hne, -⟩
  simp at hc
  exact hne (by simp [hc])

end Rel.Lang
