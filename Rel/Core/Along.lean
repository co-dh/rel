/-
  The three operations along a map `f : α ⟶ β` on the coreflexives (sets) `P ⊑ 𝟙α`, `Q ⊑ 𝟙β`
  (`doc/rel-architecture.zh.typ`, the section on `f*`, `∃_f`, `∀_f`): `pull f Q = f*(Q)`, `any f P = ∃_f(P)`,
  `every f P = ∀_f(P)`. Each body is a composition of existing operators; constructive.
-/
module

public import Rel.Core.Div

-- exposed: the bodies are unfolded by the denotation proofs
@[expose] public section

namespace Rel.Core.Rel

universe u v

variable {α : Type u} {β : Type v}

-- named although each is one line: the three are the concepts the theorems T1–T4 are about (owner's exception)

/-- `f*(Q) = 𝟙 ∩ f ≫ Q ≫ f°`: the `a` whose `f`-image lies in `Q` (some `b` with `a f b`, `b Q`). -/
def pull (f : Rel α β) (Q : Rel β β) : Rel α α := 𝟙 α ∩ f ≫ Q ≫ f°

/-- `∃_f(P) = 𝟙 ∩ f° ≫ P ≫ f`: the `b` with some `a` in `P` mapped to it. -/
def any (f : Rel α β) (P : Rel α α) : Rel β β := 𝟙 β ∩ f° ≫ P ≫ f

/-- `∀_f(P) = 𝟙 ∩ ldiv f (P ≫ f)`: the `b` all of whose `f`-preimages lie in `P` (every `b ∉ ran f` too). -/
def every (f : Rel α β) (P : Rel α α) : Rel β β := 𝟙 β ∩ ldiv f (P ≫ f)

end Rel.Core.Rel

end
