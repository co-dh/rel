import Rel.Lang.Laws.Elems
import Rel.Lang.Laws.EstUnion
import Rel.Lang.Laws.Relator
import Rel.Lang.PreludeConcat
import Rel.Lang.PreludeDfn
import Rel.Lang.PreludeLoop
import Rel.Lang.PreludeEnds
import Rel.Lang.Laws.LamTotal
import Rel.Lang.PreludePositions
import Rel.Lang.PreludeMerge

/-! Den lemmas behind rows of the list programs (`ListFix`, `CylinderList`, `EstPoly`) on the `Vec` model. The two
laws of B&dM §7.4 (pp.182-183) that lived here, `estConcat` and `cons713`, are point-free laws in
`Rel/Lang/Laws/Prog.lean` (Division section), cited by `Rel/Programs/Cylinder.lean`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

variable {B : Obj}

/-- The prelude's `nonEmpty`, `dom(at(0))`, as a call. -/
def Tm.nonEmptyCall (B : Obj) (os : List Obj := [B]) : Tm (.arr B) (.arr B) :=
  .call [] `Rel.Programs.prelude.nonEmpty (some `Rel.Programs.prelude.nonEmpty.conv) os (Tm.dom (Tm.headAt (B := B)))

/-- `nonEmpty` is the coreflexive of the non-empty lists. -/
theorem Tm.nonEmptyCall_den {B : Obj} {os : List Obj} (ρ : Val) (xs ys : B.arr.El) :
    (Tm.nonEmptyCall B os).den ρ xs ys ↔ ys = xs ∧ 0 < xs.length := by
  change (Tm.dom (Tm.headAt (B := B))).den (Val.args [] []) xs ys ↔ _
  rw [Tm.dom_den]
  simp only [flip, Function.flip_def, Relation.Comp, Pi.inf_apply, inf_Prop_eq, Tm.headAt_den]
  constructor
  · rintro ⟨rfl, b, ⟨h, _⟩, _⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, _, ⟨h, rfl⟩, h, rfl⟩

/-- `nonEmpty` at its converse's name, as `al°` elaborates it. -/
def Tm.nonEmptyConvCall (B : Obj) (os : List Obj := [B]) : Tm (.arr B) (.arr B) :=
  .call [] `Rel.Programs.prelude.nonEmpty.conv (some `Rel.Programs.prelude.nonEmpty) os (Tm.dom (Tm.headAt (B := B)))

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

theorem Tm.nonEmptyConvCall_den {B : Obj} {os : List Obj} (ρ : Val) (xs ys : B.arr.El) :
    (Tm.nonEmptyConvCall B os).den ρ xs ys ↔ ys = xs ∧ 0 < xs.length := Tm.nonEmptyCall_den (os := os) ρ xs ys

theorem alTm_inl (ρ : Val) {A : Obj} {os : List Obj} (a : A.El) (y : List A.El) :
    (alTm A os).den ρ (Sum.inl a) y ↔ y = [a] := by
  simp only [alTm, Tm.den, Prim.den_tau, Prim.den_cons, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl,
    Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair]
  simp [eq_comm]

theorem alTm_inr (ρ : Val) {A : Obj} {os : List Obj} (a : A.El) (m y : List A.El) :
    (alTm A os).den ρ (Sum.inr (a, m)) y ↔ y = a :: m ∧ 0 < m.length := by
  simp only [alTm, Tm.den, Prim.den_tau, Prim.den_cons, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl,
    Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair]
  simp [Tm.nonEmptyCall_den, eq_comm]
  exact and_comm

theorem alConvTm_iff (ρ : Val) {A : Obj} {os : List Obj} (y : List A.El) (x : (Obj.sum A (.prod A (.arr A))).El) :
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
    (Tm.comp (.prim toListRow : Tm (.nonEmpty A) (.arr A)) (.prim toNonEmptyRow : Tm (.arr A) (.nonEmpty A))).den ρ =
      𝟙 _ := by
  simp only [Tm.den, Prim.den_toListRow, Prim.den_toNonEmptyRow]
  apply Core.Rel.ext
  intro xs ys
  exact ⟨fun ⟨_, hx, hy⟩ => Subtype.ext (hx.symm.trans hy), fun h => by cases h; exact ⟨xs.val, rfl, rfl⟩⟩

/-- Recovering the non-empty proof and forgetting it keeps precisely the non-empty arrays. -/
theorem toNonEmpty_toList_den {A : Obj} (ρ : Val) :
    (Tm.comp (.prim toNonEmptyRow : Tm (.arr A) (.nonEmpty A)) (.prim toListRow : Tm (.nonEmpty A) (.arr A))).den ρ =
      (Tm.nonEmptyCall A).den ρ := by
  change (Prim.den toNonEmptyRow (.arr A) (.nonEmpty A) [] ≫ Prim.den toListRow (.nonEmpty A) (.arr A) []) = _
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
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, mapDen_eq_listRelator]; exact listRelator.map_comp _ _

theorem Prim.den_zip {A B : Obj} :
    Prim.den (rowOf "zip") (.prod (.arr A) (.arr B)) (.arr (.prod A B)) [] =
      Core.Rel.graph fun p : List A.El × List B.El => p.1.zip p.2 := by
  have hs : (rowOf "zip").sig = ([], .prod (.list (.var {} "A")) (.list (.var {} "B")),
      .list (.prod (.var {} "A") (.var {} "B"))) := rfl
  have ho : (rowOf "zip").objs (.prod (.arr A) (.arr B)) (.arr (.prod A B)) [] = some [A, B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "zip").sym) =
      some ⟨RowCode.zip, fun _ _ => Core.Rel.graph fun p => p.1.zip p.2⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `take({(∗,-1)}) at(0)` is `last`: `Tm.cutLit_negOne` then `Tm.headAt_den`. -/
theorem Tm.cutLit_lastAt (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (k : Nat)
    (xs : Obj.El (.arr B)) (a : Obj.El B) :
    Tm.den ρ (.comp (B := .arr B) (Tm.cutLit B c cv os k .outl .outr
      [18446744073709551615]) Tm.headAt) xs a ↔ ∃ ys, xs = ys ++ [a] := by
  simp only [Tm.den, Relation.Comp, Tm.cutLit_negOne (B := B) (c := c) (cv := cv) (os := os) ρ k .outl .outr Prod.fst Prod.snd
    (fun _ _ _ => by simp [Tm.den, Core.Rel.graph]) (fun _ _ _ => by simp [Tm.den, Core.Rel.graph]) (fun _ => rfl),
    Tm.headAt_den]
  constructor
  · rintro ⟨_, ⟨bs, b, rfl, rfl⟩, -, rfl⟩; exact ⟨bs, rfl⟩
  · rintro ⟨bs, rfl⟩; exact ⟨[a], ⟨bs, a, rfl, rfl⟩, by simp, rfl⟩

/-- `moves` of the cylinder program as it elaborates (`moves(x) = (up(x), x, down(x))`, `up = ⟨drop(1), at(0) τ⟩cat`,
    `down = ⟨take(-1) at(0) τ, drop(-1)⟩cat`, `moves ≜ ⟦up, 𝟙, down⟧ = ⟨up, ⟨𝟙, down τ⟩cons⟩cons`): `take`/`drop` are
    `Tm.cutLit` calls of the prelude at the object instantiation `os`, `at(0)` is `Tm.headAt`. -/
def Tm.upCall (B : Obj) (os : List Obj) : Tm (.arr B) (.arr B) :=
  Tm.call [] `Rel.Programs.listFix.up (some `Rel.Programs.listFix.up.conv) os
    (.comp (B := .prod (.arr B) (.arr B))
    (.pair (Tm.cutLit B `Rel.Programs.prelude.drop (some `Rel.Programs.prelude.drop.conv) os 1 .outr .outl
        [1])
      (.comp (B := B) Tm.headAt (.prim (rowOf "τ")))) (.prim (rowOf "cat")))

def Tm.downCall (B : Obj) (os : List Obj) : Tm (.arr B) (.arr B) :=
  Tm.call [] `Rel.Programs.listFix.down (some `Rel.Programs.listFix.down.conv) os
    (.comp (B := .prod (.arr B) (.arr B))
    (.pair (.comp (B := B) (.comp (B := .arr B)
        (Tm.cutLit B `Rel.Programs.prelude.take (some `Rel.Programs.prelude.take.conv) os 1 .outl .outr
          [18446744073709551615]) Tm.headAt) (.prim (rowOf "τ")))
      (Tm.cutLit B `Rel.Programs.prelude.drop (some `Rel.Programs.prelude.drop.conv) os 1 .outr .outl
        [18446744073709551615])) (.prim (rowOf "cat")))

theorem Tm.upCall_den (ρ : Val) {B : Obj} {os : List Obj} (xs ys : Obj.El (.arr B)) :
    (Tm.upCall B os).den ρ xs ys ↔ ∃ a as, xs = a :: as ∧ ys = as ++ [a] := by
  simp only [Tm.upCall, Tm.den, Relation.Comp, Core.Rel.rpair, Prim.den_tau, Prim.den_cat, Tm.cutLit_dropOne,
    Tm.headAt_den]
  constructor
  · rintro ⟨q, ⟨⟨a, hxa⟩, c', ⟨h, hc'⟩, hq2⟩, hy⟩
    refine ⟨a, q.1, hxa, ?_⟩
    rw [hy, hq2]; subst hxa; simpa using hc'
  · rintro ⟨a, as, rfl, rfl⟩
    exact ⟨(as, [a]), ⟨⟨a, rfl⟩, a, ⟨by simp, by simp⟩, rfl⟩, rfl⟩

theorem Tm.downCall_den (ρ : Val) {B : Obj} {os : List Obj} (xs ys : Obj.El (.arr B)) :
    (Tm.downCall B os).den ρ xs ys ↔ ∃ bs c, xs = bs ++ [c] ∧ ys = c :: bs := by
  simp only [Tm.downCall, ↓Tm.cutLit_lastAt, Tm.den, Relation.Comp, Core.Rel.rpair, Prim.den_tau, Prim.den_cat,
    Tm.cutLit_dropLast]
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

/-- `F` of a function `f` maps it over the list. -/
theorem mapDen_graph {A B : Obj} (f : A.El → B.El) (m : List A.El) (w : List B.El) :
    mapDen (fun p ys => ys = f p : _root_.Rel (Obj.El A) (Obj.El B)) m w ↔ w = m.map f := by
  rw [mapDen_iff]
  constructor
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simp [hl]) fun t h1 h2 => ?_
    rw [List.getElem_map]; exact h t (by simpa using h2) h1
  · rintro rfl; exact ⟨by simp, fun t ht ht' => by simp⟩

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
