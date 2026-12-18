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
import Rel.Lang.Laws.PermConv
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
import Rel.Programs.SudokuAC

namespace Rel.Lang.Test

open Tab Rel.Lang Rel.Alg Rel

abbrev CM := Lean.Elab.Command.CommandElabM

/-- The definition `n` of an expansion at the objects `A ⟶ B`. -/
def get (gs : List (String × Gen.Gv)) (n : String) (A B : Obj) : Option (Tab A B) := do
  let (_, ⟨A', B', c⟩) ← gs.find? (·.1 == n)
  if h : A' = A ∧ B' = B then (h.1 ▸ h.2 ▸ c).toOption else none

/-- The value printed by each line of `ps`, after its ` = `. -/
def printed (ps : List String) : List String := ps.map fun s => (s.splitOn " = ").getLastD ""

abbrev XX : Obj := .prod .long .long
abbrev St : Obj := .arr XX


def sameSet {α : Type} [BEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

def reading : Decl → Option (String × String)
  | .defn _ n _ (.rel e) _ => some (n, e.render 0 true)
  | .defn _ n _ (.test e f) _ => some (n, s!"{e.render 0 true} ⊑ {f.render 0 true}")
  | .print _ e _ => some ("print", e.render 0 true)
  | .check _ e f eq _ _ => some ("check", s!"{e.render 0 true} {if eq then "=" else "⊑"} {f.render 0 true}")
  | .test _ e f eq _ => some ("test", s!"{e.render 0 true} {if eq then "=" else "⊑"} {f.render 0 true}")
  | _ => none

end Rel.Lang.Test
