import Rel.Programs.CSP

/-! # Sudoku arc consistency (AIMA §6.2.2)

A state is `s : Cell ⟶ D`, each cell related to the digits still possible for it. A cell's peers are the 20
other cells in its row, column and box.

## The start: `s₀ = g°\𝟙`

`s₀` is the largest `s` with `g° s ⊑ 𝟙`. Cell 0 is given 5:

```
5 {g°} 0 {s} d     must imply     5 {𝟙} d,  i.e.  d = 5
```

Cell 2 is given nothing, so no path starts with `{g°} 2` and `s₀` holds all of 1…9 there, with no complement
needed to name the empty cells.

## AC-3: `s = νX : s₀ ∩ (peer\(X ≠))`

`A\(X C)` is the largest `Y` with `A Y ⊑ X C`. Take cell 2 and its peer cell 0, given 5:

```
0 {peer} 2 {X} d     must imply     0 {s₀} 5 {≠} d,  i.e.  d ∈ {1,2,3,4,6,7,8,9}
```

`s` is the largest `X ⊑ s₀` with every arc supported. Each peer of cell 2 adds a bound:

| peer c′ | `s₀` at c′ | bound on `X` at cell 2 |
|---------|------------|------------------------|
| 0       | {5}        | ≠ 5                    |
| 1       | {3}        | ≠ 3                    |
| 4       | {7}        | ≠ 7                    |
| 9       | {6}        | ≠ 6                    |
| 19      | {9}        | ≠ 9                    |
| 20      | {8}        | ≠ 8                    |
| empty   | 1…9        | none                   |

The first round of `ν` keeps {1,2,4} at cell 2. A later round sees cells forced by the one before: cell 62 is
forced to 4, so its column peer cell 8 loses 4. The rounds stop when one removes nothing. -/

rel_module

namespace Rel.Programs.sudokuac
open Rel Rel.Prog Rel.Prelude Rel.Programs.csp

/-- The cell in row r, column k is 9r+k. -/
abbrev Cell : Obj := Obj.long
def Cell.U : Cell ⟶ Cell := range 0 80
/-- Rows 0…8, columns 9…17, boxes 18…26. -/
abbrev Unit : Obj := Obj.long
abbrev D : Obj := Obj.long
def D.U : D ⟶ D := range 1 9

/-! The data: which units each cell lies in, and the givens. -/

def unit : Cell ⟶ Unit := {(0,0),(0,9),(0,18),(1,0),(1,10),(1,18),(2,0),(2,11),(2,18),(3,0),(3,12),(3,19),(4,0),(4,13),(4,19),(5,0),(5,14),(5,19),(6,0),(6,15),(6,20),(7,0),(7,16),(7,20),(8,0),(8,17),(8,20),(9,1),(9,9),(9,18),(10,1),(10,10),(10,18),(11,1),(11,11),(11,18),(12,1),(12,12),(12,19),(13,1),(13,13),(13,19),(14,1),(14,14),(14,19),(15,1),(15,15),(15,20),(16,1),(16,16),(16,20),(17,1),(17,17),(17,20),(18,2),(18,9),(18,18),(19,2),(19,10),(19,18),(20,2),(20,11),(20,18),(21,2),(21,12),(21,19),(22,2),(22,13),(22,19),(23,2),(23,14),(23,19),(24,2),(24,15),(24,20),(25,2),(25,16),(25,20),(26,2),(26,17),(26,20),(27,3),(27,9),(27,21),(28,3),(28,10),(28,21),(29,3),(29,11),(29,21),(30,3),(30,12),(30,22),(31,3),(31,13),(31,22),(32,3),(32,14),(32,22),(33,3),(33,15),(33,23),(34,3),(34,16),(34,23),(35,3),(35,17),(35,23),(36,4),(36,9),(36,21),(37,4),(37,10),(37,21),(38,4),(38,11),(38,21),(39,4),(39,12),(39,22),(40,4),(40,13),(40,22),(41,4),(41,14),(41,22),(42,4),(42,15),(42,23),(43,4),(43,16),(43,23),(44,4),(44,17),(44,23),(45,5),(45,9),(45,21),(46,5),(46,10),(46,21),(47,5),(47,11),(47,21),(48,5),(48,12),(48,22),(49,5),(49,13),(49,22),(50,5),(50,14),(50,22),(51,5),(51,15),(51,23),(52,5),(52,16),(52,23),(53,5),(53,17),(53,23),(54,6),(54,9),(54,24),(55,6),(55,10),(55,24),(56,6),(56,11),(56,24),(57,6),(57,12),(57,25),(58,6),(58,13),(58,25),(59,6),(59,14),(59,25),(60,6),(60,15),(60,26),(61,6),(61,16),(61,26),(62,6),(62,17),(62,26),(63,7),(63,9),(63,24),(64,7),(64,10),(64,24),(65,7),(65,11),(65,24),(66,7),(66,12),(66,25),(67,7),(67,13),(67,25),(68,7),(68,14),(68,25),(69,7),(69,15),(69,26),(70,7),(70,16),(70,26),(71,7),(71,17),(71,26),(72,8),(72,9),(72,24),(73,8),(73,10),(73,24),(74,8),(74,11),(74,24),(75,8),(75,12),(75,25),(76,8),(76,13),(76,25),(77,8),(77,14),(77,25),(78,8),(78,15),(78,26),(79,8),(79,16),(79,26),(80,8),(80,17),(80,26)}
def g : Cell ⟶ D := {(0,5),(1,3),(4,7),(9,6),(12,1),(13,9),(14,5),(19,9),(20,8),(25,6),(27,8),(31,6),(35,3),(36,4),(39,8),(41,3),(44,1),(45,7),(49,2),(53,6),(55,6),(60,2),(61,8),(66,4),(67,1),(68,9),(71,5),(76,8),(79,7),(80,9)}

/-- The constraint: peers take different digits. 1701 pairs share a unit, less the 81 `(c,c)`: 1620. -/
def peer : Cell ⟶ Cell := unit ≫ unit° ⊓ ne Cell.U

/-- The givens, 1…9 elsewhere; see the module doc. -/
def s₀ : Cell ⟶ D := g° \ 𝟙
def s : Cell ⟶ D := AC3 peer (ne D.U) s₀

def sol : Cell ⟶ D := {(0,5),(1,3),(2,4),(3,6),(4,7),(5,8),(6,9),(7,1),(8,2),(9,6),(10,7),(11,2),(12,1),(13,9),(14,5),(15,3),(16,4),(17,8),(18,1),(19,9),(20,8),(21,3),(22,4),(23,2),(24,5),(25,6),(26,7),(27,8),(28,5),(29,9),(30,7),(31,6),(32,1),(33,4),(34,2),(35,3),(36,4),(37,2),(38,6),(39,8),(40,5),(41,3),(42,7),(43,9),(44,1),(45,7),(46,1),(47,3),(48,9),(49,2),(50,4),(51,8),(52,5),(53,6),(54,9),(55,6),(56,1),(57,5),(58,3),(59,7),(60,2),(61,8),(62,4),(63,2),(64,8),(65,7),(66,4),(67,1),(68,9),(69,6),(70,3),(71,5),(72,3),(73,4),(74,5),(75,2),(76,8),(77,6),(78,1),(79,7),(80,9)}

-- the den simp set closes no literal this large (`unit`, `sol`, `peer`), nor the left division (`s₀`) or AC-3's `ν`
-- body (`s`): all run, their soundness unproved
/--
warning: #rel_compile: no `Rel.Programs.sudokuac.unit.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokuac.peer.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokuac.s₀.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.sudokuac.s.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokuac.sol.den`: simp leaves the run term's side with [Rel.Rep.rep, Rel.Obj.atom, Prod.fst, Rel.Tab, Bool, Rel.Lang.Gen.relV, USize.ofNat, Rel.Lang.Gen.range, UInt64, UInt64.instOfNat, id, Eq, Option.isSome, Nat, Rel.QAtomicType.width, Bool.true, Eq.refl, Rel.Lang.Gen.atom, List.cons, List.nil]
-/
#guard_msgs in
#rel_compile prog

/-- `s` is a fixed point of AC-3's body. -/
theorem sFix : s = s₀ ⊓ peer \ (s ≫ ne D.U) := calc
  s = s₀ ⊓ peer \ (s ≫ ne D.U) := by rel_step [s, AC3] (nuLdivFix s₀ peer (ne D.U))

-- the givens survive, and AC-3 alone solves this puzzle
#guard match prog.g, prog.s with | .ok a, .ok b => a.toList.all b.toList.contains | _, _ => false
#guard match prog.s, prog.sol with
  | .ok a, .ok b => a.toList.all b.toList.contains && b.toList.all a.toList.contains | _, _ => false

end Rel.Programs.sudokuac
