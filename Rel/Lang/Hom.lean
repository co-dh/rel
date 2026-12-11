import Rel.Lang.Laws.Relator
import Rel.Lang.RelAttr

/-! The notation of a Rel program written as plain Lean declarations (`doc/rel-lean-subset.zh.typ` §2, §3): a
    relation is typed at its objects, `A ⟶ B`, never at the whnf of their `El`, so Lean infers the middle object of
    a composition. A program file opens `Rel.Prog` and `Rel.Obj (L P)`. -/

namespace Rel

/-- The list object `[A]`; the relator `Prog.L` is its action on relations, chosen by the argument's type. -/
@[rel law] abbrev Obj.L (A : Obj) : Obj := A.arr
/-- The power object `P(A)`. -/
@[rel law] abbrev Obj.P (A : Obj) : Obj := A.set

namespace Prog
open Rel.Lang

/-- `A ⟶ B`: a relation between the elements of two objects. -/
@[rel law] abbrev Hom (A B : Obj) := _root_.Rel A.El B.El

-- beside Mathlib's `Quiver.Hom`: at `A B : Obj` there is no `Quiver Obj`, so the overload resolves here
scoped infixr:10 " ⟶ " => Hom
-- argument-less: the object comes from the expected type (`Rel.Core`'s `𝟙 α` stays in the core's proofs)
scoped notation "𝟙" => Eq
scoped infixr:80 " ≫ " => Relation.Comp
scoped postfix:max "°" => flip
scoped infixr:35 " × " => Obj.prod
scoped instance : Add Obj := ⟨Obj.sum⟩

variable {A B C D : Obj}

@[rel law] def dom (R : A ⟶ B) : A ⟶ A := 𝟙 ⊓ R ≫ R°
@[rel law] def ran (R : A ⟶ B) : B ⟶ B := 𝟙 ⊓ R° ≫ R
@[rel law] def elems : A.P ⟶ A.L := elemsDen
@[rel law] def Λ (R : A ⟶ B) : A ⟶ B.P := lamDen R ≫ elemsDen°
@[rel law] def L (S : A ⟶ B) : A.L ⟶ B.L := listRelator.map S
@[rel law] def pair (R : C ⟶ A) (S : C ⟶ B) : C ⟶ A × B := Core.Rel.rpair R S
@[rel law] def junc (R : A ⟶ C) (S : B ⟶ C) : A + B ⟶ C := Core.Rel.junc R S
@[rel law] def prod (R : A ⟶ C) (S : B ⟶ D) : A × B ⟶ C × D := Core.Rel.rprodMap R S
@[rel law] def π₁ : A × B ⟶ A := Core.Rel.graph Prod.fst
@[rel law] def π₂ : A × B ⟶ B := Core.Rel.graph Prod.snd
@[rel law] def inl : A ⟶ A + B := Core.Rel.inl
@[rel law] def inr : B ⟶ A + B := Core.Rel.inr

scoped notation "∋" => memDen
scoped notation "⟨" R ", " S "⟩" => pair R S
scoped notation "[" R ", " S "]" => junc R S
scoped infixr:35 " × " => prod

-- N2S
/-- `{(a, v)}`: the one pair `(a, v)` (note §3, relation literal); the pair's objects come from the expected type. -/
@[rel law] def lit {α β : Type} (p : α × β) : _root_.Rel α β := fun a b => (a, b) = p
-- Lean's own `{p, q, …}` reads the literal (`insert p (singleton q)`): several pairs are the join of one-pair literals.
-- At carriers, not objects: instance search reduces `A ⟶ B` to `Rel A.El B.El`, where `A.El` no longer matches a key.
scoped instance {α β : Type} : Singleton (α × β) (_root_.Rel α β) := ⟨lit⟩
scoped instance {α β : Type} : Insert (α × β) (_root_.Rel α β) := ⟨fun p R => lit p ⊔ R⟩

attribute [rel law] Obj Obj.El Obj.atom Obj.prod Obj.arr Obj.sum Obj.one Obj.fix Obj.set Obj.nonEmpty Lang.memDen
  Obj.long Singleton.singleton Insert.insert Prod Prod.mk List Unit Unit.unit PUnit PUnit.unit
-- the divisions `/` and `\` of a `.rel` body, by name: Lean's `\` is set difference (`−`), the vocabulary's `SDiff`
attribute [rel law] Core.Rel.rdiv Core.Rel.ldiv

end Prog
end Rel
