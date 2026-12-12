module

public import Rel.Core.Relator
public import Rel.Run.Core

@[expose] public section

/-! # `α : F(fix F) ⟶ fix F` as a relation (architecture §8.4 step 6, §8.7)

`PF.relator`, `PF.El`, `PF.toEl` read `F(X)` at a type; `PF.split` reads an `F(X)` as its shape row and the list of
its `X` places; `PF.alpha` is the root row followed by the rows of the subtrees, `PF.alphaDen` its relation. Here, not
in `Laws/`, because `Tm.den` of the `α` leaf reads `PF.alphaDen`. -/

namespace Rel.Lang

/-- `F` as a relator on types: `1` and `const C` are constant relators, `X` the identity, `+` and `×` the relator
    combinators. `F(R)` uses only `rprodMap`, `junc`, `inl`, `inr` and `𝟙`. -/
def PF.relator : {b : Bool} → PF Obj b → Core.Relator
  | _, .one => .const Unit
  | _, .const C => .const C.El
  | _, .X _ => .idR
  | _, .sum F G _ => Core.BiRelator.sum.comp F.relator G.relator
  | _, .prod F G _ => Core.BiRelator.prod.comp F.relator G.relator

/-- `F(X)` at a type `X`. -/
abbrev PF.El {b : Bool} (F : PF Obj b) (X : Type) : Type := F.relator.F X

/-- The element of `F(A)` (an object) that an element of `F` of the elements of `A` stands for. -/
def PF.toEl : {b : Bool} → (F : PF Obj b) → {A : Obj} → F.El A.El → Obj.El (F.app fun _ => A)
  | _, .one, _, x => x
  | _, .const _, _, x => x
  | _, .X _, _, x => x
  | _, .sum F G _, _, x => match x with
    | .inl a => .inl (F.toEl a)
    | .inr b => .inr (G.toEl b)
  | _, .prod F G _, _, x => match x with
    | (a, b) => (F.toEl a, G.toEl b)

/-- `x : G(X)` as its shape row and the values at its `X` places, in preorder. -/
def PF.split : {b : Bool} → (G : PF Obj b) → {X : Type} → G.El X → G.Sh.1 × List X
  | _, .one, _, _ => ((), [])
  | _, .const _, _, x => (x, [])
  | _, .X _, _, x => ((), [x])
  | _, .sum f g _, _, x => match x with
    | .inl a => ((Sum.inl (f.split a).1 : Sum _ _), (f.split a).2)
    | .inr b => ((Sum.inr (g.split b).1 : Sum _ _), (g.split b).2)
  | _, .prod f g _, _, x => match x with
    | (a, b) => (((f.split a).1, (g.split b).1), (f.split a).2 ++ (g.split b).2)

theorem PF.split_len : {b : Bool} → (G : PF Obj b) → {X : Type} → (x : G.El X) →
    (G.split x).2.length = G.Sh.2 (G.split x).1
  | _, .one, _, _ => rfl
  | _, .const _, _, _ => rfl
  | _, .X _, _, _ => rfl
  | _, .sum f g _, _, x => match x with
    | .inl a => f.split_len a
    | .inr b => g.split_len b
  | _, .prod f g _, _, x => match x with
    | (a, b) => by
      simp only [PF.split, List.length_append, PF.Sh]; rw [f.split_len a, g.split_len b]

/-- `α`: the root row of `x : F(fix F)` followed by the rows of its subtrees, one tree. -/
def PF.alpha (F : PF Obj true) (x : F.El (Obj.fix F).El) : (Obj.fix F).El :=
  ⟨(F.split x).1 :: ((F.split x).2.map (·.1)).flatten, by
    have e := treeNeed_flatten F.Sh.2 ((F.split x).2.map (·.1)) fun l hl => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hl; exact t.2
    rw [List.length_map, F.split_len x] at e
    show treeNeed F.Sh.2 (0 + F.Sh.2 (F.split x).1) _ = some 0
    simpa using e⟩

/-- `⟦α⟧`: `F(fix F)` is `F.El (fix F).El` read through `PF.toEl`. -/
def PF.alphaDen (F : PF Obj true) : _root_.Rel (Obj.El (F.app fun _ => .fix F)) (Obj.El (.fix F)) :=
  Relation.Comp (flip (Core.Rel.graph F.toEl)) (Core.Rel.graph F.alpha)

end Rel.Lang
