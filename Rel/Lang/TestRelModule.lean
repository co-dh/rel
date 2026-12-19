module public import Rel.Lang.RelAttr public meta import Rel.Lang.RelAttr @[expose] public section

/-! `rel_module` outside `Rel.Programs`: the module is a Rel program wherever it lives, and `progLinter` checks it. -/

rel_module

namespace Rel.Lang.TestRelModule

@[rel law] def r {α : Type} : α → α → Prop := Eq

-- accepted: built from Rel constants
#guard_msgs in
def s {α : Type} : α → α → Prop := r

-- refused: `List.length` is no Rel vocabulary
/--
error: `Rel.Lang.TestRelModule.len`: its statement uses [List,
 Nat], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
def len (l : List Nat) : Nat := l.length

end Rel.Lang.TestRelModule
