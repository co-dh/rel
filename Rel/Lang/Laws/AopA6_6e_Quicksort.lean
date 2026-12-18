import Rel.Lang.Laws.PermConv
import Rel.Run.Lang.Embed
import Rel.Run.Lang.Expand
import Rel.Lang.GenSound
import Rel.Lang.ConvSpec
import Rel.Lang.RowDen
import Rel.Lang.Laws.Power
import Rel.Lang.Laws.Absorb
import Rel.Lang.Den
import Rel.Core.Allegory
import Rel.Lang.Laws.Ecomp
import Rel.Lang.Laws.EstMap
import Rel.Lang.Laws.FoldUP
import Rel.Lang.PreludeRows
import Rel.Core.Fix
import Rel.Core.Step
import Rel.Lang.PreludeSuffix
import Rel.RepSums
import Rel.Lang.PreludeConcat
import Rel.Lang.PreludeTails
import Rel.Lang.PreludeSetify
import Rel.ObjOrder
import Rel.Lang.PreludeLoop
import Rel.Lang.PreludeDfn
import Rel.Lang.PreludeOrd
import Rel.Lang.PreludeThinL
import Rel.Lang.PreludePositions
import Rel.Lang.PreludeMerge
import Rel.Lang.PreludeTakeDrop
import Lean

/-! # Laws of freyd §6.6 `AOP/A6_6e_Quicksort.lean`, on the concrete core

List cores of `join_perm` (`join perm = F(perm) join perm`): `perm` is `List.Perm` (`permDen_iff`). -/

namespace Rel.Lang

open Rel.Kernel Tab Rel.Rep

/-- `cor(S) ≜ dom(π₁S ∩ π₂)` (Prelude) at the term `S`: its body at the variable 2, and its use, the expansion (`cor`
    reads `S` once, rule L). -/
abbrev Tm.corDef {A B : Obj} (S : Tm A B) : Tm (.prod A B) (.prod A B) :=
  Tm.dom ((Tm.outl.comp S).meet Tm.outr)

/-- `cor(X)`: the pairs of `X`, as a coreflexive. -/
theorem Tm.corCall_den {A B : Obj} (ρ : Val) (X : Tm A B) (p q) :
    (Tm.corDef X).den ρ p q ↔ p = q ∧ X.den ρ p.1 p.2 := by
  simp only [Tm.corDef, Tm.dom_den, Tm.den, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨rfl, b, ⟨⟨a, rfl, h⟩, rfl⟩, -⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, p.2, ⟨⟨p.1, rfl, h⟩, rfl⟩, ⟨p.1, rfl, h⟩, rfl⟩

/-- `R/S` with the universes `𝟙` (an object variable's), `S` the converse of a membership `𝟙 ∋`: every element
    of the array is `R`-related to the left side; the universes' disjunct always holds. -/
theorem rdivDen_mem_iff {A C : Obj} (T : _root_.Rel (Obj.El A) (Obj.El C)) (a : Obj.El A) (xs : Obj.El (.arr C)) :
    rdivDen T (Relation.Comp (@Eq _) memDen) (@Eq _) (@Eq _) a xs ↔ ∀ c ∈ xs, T a c := by
  rw [rdivDen_iff]
  simp only [Relation.Comp, memDen]
  exact ⟨fun ⟨h, _⟩ c hc => h c ⟨xs, rfl, hc⟩, fun h => ⟨fun c ⟨_, e, hc⟩ => h c (e ▸ hc), Or.inr ⟨⟨a, rfl⟩, xs, rfl⟩⟩⟩

end Rel.Lang
