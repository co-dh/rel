module

public import Rel.Lang.PreludeRows
public import Rel.RepSums
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `takewhile(p : α ⟶ α) : [α] ⟶ [α] ≜ ⦇[nil, dom(π₁p)cons ∪ ((𝟙 − dom(π₁p))nil)]⦈ʳ` (`Programs/Prelude.lean`) means the
    row `takewhile`'s `rowDens` term, `xs.takeWhile` on the elements in `dom p` (B10b): the definition's term is
    built here. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc
open Classical

/-- The step of `takewhile(P)` on `(x, acc)`: `x :: acc` when `x` is in `dom(P)`, else `[]`. -/
def Tm.takewhileStep {B : Obj} (P : Tm B B) : Tm (.prod B (.arr B)) (.arr B) :=
  let d : Tm (.prod B (.arr B)) (.prod B (.arr B)) := .dom (.comp (A := .prod B (.arr B)) .outl P)
  .join (.comp d (.prim (rowOf "cons"))) (.comp (.diff .id d) .nil)

/-- `takewhile(P)` at `[B] ⟶ [B]`: the right fold from `nil` of `Tm.takewhileStep`. -/
def Tm.takewhileDef {B : Obj} (P : Tm B B) : Tm (.arr B) (.arr B) := .foldr .nil (Tm.takewhileStep P)

theorem Prim.den_takewhile {B : Obj} (T : _root_.Rel (Obj.El B) (Obj.El B)) :
    Prim.den (rowOf "takewhile") (.arr B) (.arr B) [⟨B, B, T⟩] =
      fun xs ys => ys = xs.takeWhile fun x => decide (∃ y, T x y) := by
  have hs : (rowOf "takewhile").sig =
      ([((.var {} "B", .var {} "B"), some false)], .list (.var {} "B"), .list (.var {} "B")) := rfl
  have ho : (rowOf "takewhile").objs (.arr B) (.arr B) [(B, B)] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "takewhile").sym) = some ⟨RowCode.takewhile, fun σ =>
      Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T xs ys => ys = xs.takeWhile fun x => decide (∃ y, T x y)⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

theorem Tm.takewhileStep_den (ρ : Val) {B : Obj} (P : Tm B B) (x : B.El) (acc : List B.El) (w : List B.El) :
    (Tm.takewhileStep P).den ρ (x, acc) w ↔ w = if ∃ y, P.den ρ x y then x :: acc else [] := by
  simp only [Tm.takewhileStep, Tm.den, Tm.dom_den, Prim.den_cons, Tm.nil, Prim.den_nilRow, Relation.Comp,
    Core.Rel.graph, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def]
  by_cases h : ∃ y, den ρ P x y <;> simp [h, eq_comm]
  · obtain ⟨y, hy⟩ := h
    intro hn; exact (hn y x rfl hy hy).elim
  · intro _ x1 x2 hg h1 _
    obtain rfl : x2 = x := by simpa [Core.Rel.graph] using hg
    exact h ⟨x1, h1⟩

/-- **The definition of `takewhile(P)` means the row**: the longest prefix of `xs` of elements in `dom P`. -/
theorem Tm.takewhileDef_row (ρ : Val) {B : Obj} (P : Tm B B) (xs ys : Obj.El (.arr B)) :
    (Tm.takewhileDef P).den ρ xs ys ↔
      Prim.den (rowOf "takewhile") (.arr B) (.arr B) [⟨B, B, P.den ρ⟩] xs ys := by
  rw [Prim.den_takewhile]
  have hd : (Tm.takewhileDef P).den ρ = foldrDen nilDen ((Tm.takewhileStep P).den ρ) := by
    simp only [Tm.takewhileDef, Tm.den, Tm.nil, Prim.den_nilRow]
  rw [hd]
  have h := foldrDen_foldr (TS := (Tm.takewhileStep P).den ρ) (I := fun _ => True)
    (f := fun x acc => if ∃ y, P.den ρ x y then x :: acc else [])
    (fun x a _ w => Tm.takewhileStep_den ρ P x a w) (fun _ _ _ => trivial) xs [] trivial ys
  refine h.trans ?_
  have gen : ∀ xs : List B.El, xs.foldr (fun x acc => if ∃ y, P.den ρ x y then x :: acc else []) [] =
      xs.takeWhile fun x => decide (∃ y, P.den ρ x y) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => by_cases hx : ∃ y, P.den ρ x y <;> simp [hx, ih]
  rw [gen]

/-- **`takewhile`'s text means the row** (Q3 = H): the body the prelude elaborates, `prelude.takewhile.body` (its
    parameter `P` the variable 1), at any objects `σ` (`Tm.instObj`), means the row. As `Tm.filterDef_den`: the seed
    `ran(uni nil)` and `nil` are both `[]` (`foldrDen_start`), and its rows mean the terms `Tm.takewhileStep` builds. -/
@[rel_unfold Rel.Programs.prelude.takewhile]
theorem Tm.takewhileDef_den {B : Obj} (R : _root_.Rel (Obj.El B) (Obj.El B)) :
    Prim.den (rowOf "takewhile") B.arr B.arr [⟨B, B, R⟩] =
      (rel_body% (Rel.Programs.prelude.takewhile.body.instObj [.general] [B])).den (Val.empty.bind 1 (A := B) (B := B) R) := by
  apply Eq.symm
  apply Core.Rel.ext
  intro x y
  let ρ := (Val.empty.bind 1 (A := B) (B := B) R)
  have h := tie [.general] [B] ρ rfl x y
  change _ ↔ Prim.den (rowOf "takewhile") B.arr B.arr [⟨B, B, ρ 1 B B⟩] x y at h
  simpa only [ρ, Val.bind, ite_true, and_self, dite_true, cast_eq] using h
where
  tie (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
      {t' : Tm ((Obj.atom .general).inst ph σ).arr ((Obj.atom .general).inst ph σ).arr}
      (ht : Rel.Programs.prelude.takewhile.body.instObj ph σ = .ok t')
      (xs ys : Obj.El ((Obj.atom .general).inst ph σ).arr) :
      t'.den ρ xs ys ↔
        Prim.den (rowOf "takewhile") ((Obj.atom .general).inst ph σ).arr ((Obj.atom .general).inst ph σ).arr
          [⟨_, _, (Tm.var 1 : Tm ((Obj.atom .general).inst ph σ) ((Obj.atom .general).inst ph σ)).den ρ⟩] xs ys := by
    unfold Rel.Programs.prelude.takewhile.body at ht
    have hu : Obj.inst ph σ Obj.one = Obj.one := rfl
    simp only [Tm.instObj, Tm.instObj.fixed, hu, pure, Except.pure, and_self, dite_true, cast_eq] at ht
    obtain rfl := Except.ok.inj ht
    rw [← Tm.takewhileDef_row ρ (Tm.var 1)]
    simp only [Tm.takewhileDef, Tm.takewhileStep, Tm.nil, Tm.den, Tm.argDen, Tm.dom_den, Prim.den_nilRow]
    erw [Prim.den_ranRow, Prim.den_domRow, Prim.den_cons, Prim.den_nilRow, Prim.den_nilRow]
    rw [foldrDen_start, foldrDen_start (Te := nilDen)]
    refine exists_congr fun v => and_congr ?_ Iff.rfl
    simp [nilDen, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, Core.Rel.graph]
    exact fun h => ⟨⟨⟨0, by simp⟩⟩, h⟩

end Rel.Lang
