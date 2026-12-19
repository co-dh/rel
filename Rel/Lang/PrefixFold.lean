module

public import Rel.Run.Lang.Embed
public import Rel.Lang.GenSound
public import Rel.Lang.ConvSpec
public import Rel.Lang.Laws.Power
public import Rel.Lang.Laws.Ecomp
public import Rel.Lang.Laws.EstMap
public import Rel.Lang.Laws.PermConv
public import Rel.Lang.Laws.FoldUP

@[expose] public section

/-! Denotation of the prefix fold, reusable by programs that derive it. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- **`cat° π₁` satisfies the fixed-point equation of `⦇[nil, nil ∪ cons]⦈ʳ`**, as `prefixCata` elaborates it:
    `X = nil°nil ∪ (cons°(𝟙×X)(nil ∪ cons))` for `X = cat° π₁`; the premise of the fold's universal property. -/
theorem Tm.prefixEq_den {B : Obj} (ρ : Val) :
    Tm.den ρ ((Tm.prim (rowOf "uncat") : Tm B.arr (.prod B.arr B.arr)).comp Tm.outl) =
    Tm.den ρ (Tm.join ((Tm.closedNil B).conv.comp (Tm.nil : Tm .one B.arr))
      (((Tm.prim (rowOf "uncons") : Tm B.arr (.prod B B.arr)).comp
        ((Tm.outl.comp Tm.id : Tm (.prod B B.arr) B).pair
          (Tm.outr.comp ((Tm.prim (rowOf "uncat") : Tm B.arr (.prod B.arr B.arr)).comp Tm.outl)))).comp
        (Tm.join (Tm.nil : Tm (.prod B B.arr) B.arr) (Tm.prim (rowOf "cons"))))) := by
  funext xs ys; apply propext
  simp only [↓Tm.closedNil_den, Tm.nil, Tm.den, Prim.den_nilRow, Prim.den_cons, Prim.den_uncat, Prim.den_uncons, nilDen, Core.Rel.rpair, flip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨⟨a, t⟩, h1, h2⟩
    simp only at h1 h2; subst h2
    cases xs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h1.symm
      exact Or.inl ⟨(), rfl, rfl⟩
    | cons x xs' =>
      cases ys with
      | nil => exact Or.inr ⟨(x, []), ⟨(x, xs'), rfl, ⟨x, rfl, rfl⟩, ⟨xs', rfl, ⟨([], xs'), rfl, rfl⟩⟩⟩, Or.inl rfl⟩
      | cons y a' =>
        obtain ⟨rfl, h⟩ := List.cons.inj h1
        exact Or.inr ⟨(x, a'), ⟨(x, xs'), rfl, ⟨x, rfl, rfl⟩, ⟨xs', rfl, ⟨(a', t), h, rfl⟩⟩⟩, Or.inr rfl⟩
  · rintro (⟨_, ⟨_, ⟨_, -, -⟩, rfl⟩, rfl⟩ | ⟨⟨y, u⟩, ⟨⟨x, xs'⟩, rfl, ⟨_, rfl, rfl⟩, _, rfl, ⟨⟨p, t⟩, hp, rfl⟩⟩, h⟩)
    · exact ⟨([], []), rfl, rfl⟩
    · simp only at hp ⊢
      subst hp
      rcases h with rfl | rfl
      · exact ⟨([], _), rfl, rfl⟩
      · exact ⟨(_ :: u, t), rfl, rfl⟩

end Rel.Lang
