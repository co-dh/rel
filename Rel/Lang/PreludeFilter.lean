module

public import Rel.Lang.PreludeRows
public import Rel.RepSums
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `filter(p : α ⟶ α) : [α] ⟶ [α] ≜ ⦇[nil, dom(π₂p)snoc ∪ ((𝟙 − dom(π₂p))π₁)]⦈` (`Programs/Prelude.lean`) means the
    row `filter`'s `rowDens` term, `xs.filter` on the elements in `dom p` (B10b): the definition's term is built here. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc
open Classical

/-- The step of `filter(P)` on `(acc, x)`: `acc` with `x` snoc'd when `x` is in `dom(P)`, else `acc`. -/
def Tm.filterStep {B : Obj} (P : Tm B B) : Tm (.prod (.arr B) B) (.arr B) :=
  let d : Tm (.prod (.arr B) B) (.prod (.arr B) B) := .dom (.comp (A := .prod (.arr B) B) .outr P)
  .join (.comp d (.prim (rowOf "snoc"))) (.comp (.diff .id d) .outl)

/-- `filter(P)` at `[B] ⟶ [B]`: the left fold from `nil` of `Tm.filterStep`. -/
def Tm.filterDef {B : Obj} (P : Tm B B) : Tm (.arr B) (.arr B) := .fold .nil (Tm.filterStep P)

theorem Prim.den_filter {B : Obj} (T : _root_.Rel (Obj.El B) (Obj.El B)) :
    Prim.den (rowOf "filter") (.arr B) (.arr B) [⟨B, B, T⟩] =
      fun xs ys => ys = xs.filter fun x => decide (∃ y, T x y) := by
  have hs : (rowOf "filter").sig =
      ([((.var {} "B", .var {} "B"), some false)], .list (.var {} "B"), .list (.var {} "B")) := rfl
  have ho : (rowOf "filter").objs (.arr B) (.arr B) [(B, B)] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "filter").sym) = some ⟨RowCode.filter, fun σ =>
      Sem.one (X := σ₁ σ) (Y := σ₁ σ) fun T xs ys => ys = xs.filter fun x => decide (∃ y, T x y)⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

theorem Tm.filterStep_den (ρ : Val) {B : Obj} (P : Tm B B) (acc : List B.El) (x : B.El) (w : List B.El) :
    (Tm.filterStep P).den ρ (acc, x) w ↔ w = if ∃ y, P.den ρ x y then acc ++ [x] else acc := by
  simp only [Tm.filterStep, Tm.den, Tm.dom_den, Prim.den_snoc, Relation.Comp, Core.Rel.graph, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def]
  by_cases h : ∃ y, den ρ P x y <;> simp [h, eq_comm]
  · obtain ⟨y, hy⟩ := h
    intro e hn; exact (hn e y x rfl hy hy).elim
  · intro _ x1 x2 hg h1 _
    obtain rfl : x2 = x := by simpa [Core.Rel.graph] using hg
    exact h ⟨x1, h1⟩

/-- **The definition of `filter(P)` means the row**: the elements of `xs` in `dom P`, in order. -/
theorem Tm.filterDef_row (ρ : Val) {B : Obj} (P : Tm B B) (xs ys : Obj.El (.arr B)) :
    (Tm.filterDef P).den ρ xs ys ↔ Prim.den (rowOf "filter") (.arr B) (.arr B) [⟨B, B, P.den ρ⟩] xs ys := by
  rw [Prim.den_filter]
  have hd : (Tm.filterDef P).den ρ = foldDen nilDen ((Tm.filterStep P).den ρ) := by
    simp only [Tm.filterDef, Tm.den, Tm.nil, Prim.den_nilRow]
  rw [hd]
  have h := foldDen_foldl (TS := (Tm.filterStep P).den ρ)
    (f := fun acc x => if ∃ y, P.den ρ x y then acc ++ [x] else acc) (Tm.filterStep_den ρ P) xs [] ys
  refine h.trans ?_
  have gen : ∀ (xs acc : List B.El), xs.foldl (fun acc x => if ∃ y, P.den ρ x y then acc ++ [x] else acc) acc =
      acc ++ xs.filter fun x => decide (∃ y, P.den ρ x y) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      by_cases hx : ∃ y, P.den ρ x y <;> simp [hx, ih]
  rw [gen]; simp

/-- **`filter`'s text means the row** (Q3 = H): the body the prelude elaborates, `prelude.filter.body` (its parameter
    `P` the variable 1), at any objects `σ` (`Tm.instObj`), means the row. The body seeds `⦇ran(uni nil), …⦈` and
    `Tm.filterDef` seeds `⦇nil, …⦈`: both seeds are `[]` (`∃ a, Te a v ↔ v = []`, `foldDen_start`), and the
    rows `dom`, `snoc`, `nil`, `ran` its text names mean the terms `Tm.filterStep` builds. -/
@[rel_unfold Rel.Programs.prelude.filter]
theorem Tm.filterDef_den {B : Obj} (R : _root_.Rel (Obj.El B) (Obj.El B)) :
    Prim.den (rowOf "filter") B.arr B.arr [⟨B, B, R⟩] =
      (rel_body% (Rel.Programs.prelude.filter.body.instObj [.general] [B])).den (Val.empty.bind 1 (A := B) (B := B) R) := by
  apply Eq.symm
  apply Core.Rel.ext
  intro x y
  let ρ := (Val.empty.bind 1 (A := B) (B := B) R)
  have h := tie [.general] [B] ρ rfl x y
  change _ ↔ Prim.den (rowOf "filter") B.arr B.arr [⟨B, B, ρ 1 B B⟩] x y at h
  simpa only [ρ, Val.bind, ite_true, and_self, dite_true, cast_eq] using h
where
  tie (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
      {t' : Tm ((Obj.atom .general).inst ph σ).arr ((Obj.atom .general).inst ph σ).arr}
      (ht : Rel.Programs.prelude.filter.body.instObj ph σ = .ok t') (xs ys : Obj.El ((Obj.atom .general).inst ph σ).arr) :
      t'.den ρ xs ys ↔ Prim.den (rowOf "filter") ((Obj.atom .general).inst ph σ).arr ((Obj.atom .general).inst ph σ).arr
        [⟨_, _, (Tm.var 1 : Tm ((Obj.atom .general).inst ph σ) ((Obj.atom .general).inst ph σ)).den ρ⟩] xs ys := by
    unfold Rel.Programs.prelude.filter.body at ht
    have hu : Obj.inst ph σ Obj.one = Obj.one := rfl
    simp only [Tm.instObj, Tm.instObj.fixed, hu, pure, Except.pure, and_self, dite_true, cast_eq] at ht
    obtain rfl := Except.ok.inj ht
    rw [← Tm.filterDef_row ρ (Tm.var 1)]
    simp only [Tm.filterDef, Tm.filterStep, Tm.nil, Tm.den, Tm.argDen, Tm.dom_den, Prim.den_nilRow]
    erw [Prim.den_ranRow, Prim.den_domRow, Prim.den_snoc, Prim.den_nilRow]
    rw [foldDen_start, foldDen_start (Te := nilDen)]
    refine exists_congr fun v => and_congr ?_ Iff.rfl
    simp [nilDen, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, Core.Rel.graph]
    exact fun h => ⟨⟨⟨0, by simp⟩⟩, h⟩

end Rel.Lang
