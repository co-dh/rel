module   public import Rel.Programs.CSP public meta import Rel.Programs.CSP public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

/-! # Sudoku path consistency (AIMA §6.2.3), 9×9

`SudokuPC`'s program on the 9×9 board of `SudokuAC`, the puzzle
`4.....8.5.3..........7......2.....6.....8.4......1.......6.3.7.5..2.....1.4......`. On the kernel path
`sup(X) X` (an expansion of 1.9e8 rows in round 1) and `π₁\` run as bit matrices (`Tab.compSel`, `Tab.ldivSel`);
`π₁X` (2.7e7 rows in round 1) is still a table, which is where the rounds spend their time. -/

rel_module

namespace Rel.Programs.sudokupc9
open Rel Rel.Prog Rel.Prelude Rel.Programs.csp

/-- The cell in row r, column k is 9r+k. -/
abbrev Cell : Obj := Obj.long
def Cell.U : Cell ⟶ Cell := range 0 80
/-- Rows 0…8, columns 9…17, boxes 18…26. -/
abbrev Unit : Obj := Obj.long
abbrev D : Obj := Obj.long
def D.U : D ⟶ D := range 1 9

def unit : Cell ⟶ Unit := {(0,0),(0,9),(0,18),(1,0),(1,10),(1,18),(2,0),(2,11),(2,18),(3,0),(3,12),(3,19),(4,0),(4,13),(4,19),(5,0),(5,14),(5,19),(6,0),(6,15),(6,20),(7,0),(7,16),(7,20),(8,0),(8,17),(8,20),(9,1),(9,9),(9,18),(10,1),(10,10),(10,18),(11,1),(11,11),(11,18),(12,1),(12,12),(12,19),(13,1),(13,13),(13,19),(14,1),(14,14),(14,19),(15,1),(15,15),(15,20),(16,1),(16,16),(16,20),(17,1),(17,17),(17,20),(18,2),(18,9),(18,18),(19,2),(19,10),(19,18),(20,2),(20,11),(20,18),(21,2),(21,12),(21,19),(22,2),(22,13),(22,19),(23,2),(23,14),(23,19),(24,2),(24,15),(24,20),(25,2),(25,16),(25,20),(26,2),(26,17),(26,20),(27,3),(27,9),(27,21),(28,3),(28,10),(28,21),(29,3),(29,11),(29,21),(30,3),(30,12),(30,22),(31,3),(31,13),(31,22),(32,3),(32,14),(32,22),(33,3),(33,15),(33,23),(34,3),(34,16),(34,23),(35,3),(35,17),(35,23),(36,4),(36,9),(36,21),(37,4),(37,10),(37,21),(38,4),(38,11),(38,21),(39,4),(39,12),(39,22),(40,4),(40,13),(40,22),(41,4),(41,14),(41,22),(42,4),(42,15),(42,23),(43,4),(43,16),(43,23),(44,4),(44,17),(44,23),(45,5),(45,9),(45,21),(46,5),(46,10),(46,21),(47,5),(47,11),(47,21),(48,5),(48,12),(48,22),(49,5),(49,13),(49,22),(50,5),(50,14),(50,22),(51,5),(51,15),(51,23),(52,5),(52,16),(52,23),(53,5),(53,17),(53,23),(54,6),(54,9),(54,24),(55,6),(55,10),(55,24),(56,6),(56,11),(56,24),(57,6),(57,12),(57,25),(58,6),(58,13),(58,25),(59,6),(59,14),(59,25),(60,6),(60,15),(60,26),(61,6),(61,16),(61,26),(62,6),(62,17),(62,26),(63,7),(63,9),(63,24),(64,7),(64,10),(64,24),(65,7),(65,11),(65,24),(66,7),(66,12),(66,25),(67,7),(67,13),(67,25),(68,7),(68,14),(68,25),(69,7),(69,15),(69,26),(70,7),(70,16),(70,26),(71,7),(71,17),(71,26),(72,8),(72,9),(72,24),(73,8),(73,10),(73,24),(74,8),(74,11),(74,24),(75,8),(75,12),(75,25),(76,8),(76,13),(76,25),(77,8),(77,14),(77,25),(78,8),(78,15),(78,26),(79,8),(79,16),(79,26),(80,8),(80,17),(80,26)}
def g : Cell ⟶ D := {(0,4),(6,8),(8,5),(10,3),(21,7),(28,2),(34,6),(40,8),(42,4),(49,1),(57,6),(59,3),(61,7),(63,5),(66,2),(72,1),(74,4)}

def peer : Cell ⟶ Cell := unit ≫ unit° ⊓ ne Cell.U
def s₀ : Cell ⟶ D := g° \ D.U
def s : Cell ⟶ D := AC3 peer (ne D.U) s₀

/-- Live points, not (a peer with the same digit, or the same cell with another digit). -/
def K₀ : Cell × D ⟶ Cell × D := cor s₀ ≫ ((peer × 𝟙) ⊔ (𝟙 × ne D.U))ᶜ ≫ cor s₀
/-- `(u,m) ↦ w`: `u X w` and `w` lies in cell `m`. -/
def sup (X : Cell × D ⟶ Cell × D) : (Cell × D) × Cell ⟶ Cell × D := π₁ ≫ X ⊓ π₂ ≫ π₁°
/-- `u ↦ v`: for every `m` some `w` in `m` with `u X w X v`. -/
def pc (X : Cell × D ⟶ Cell × D) : Cell × D ⟶ Cell × D := π₁ \ (sup X ≫ X)
/-- The largest `X ⊑ K₀` with every pair witnessed at every cell. -/
def K : Cell × D ⟶ Cell × D := Core.Rel.nu fun X => K₀ ⊓ pc X
/-- The digits left: the diagonal of `K`. -/
def s' : Cell ⟶ D := π₁° ≫ (K ⊓ 𝟙) ≫ π₂

-- the den simp set closes no literal this large, nor the left division, the complement or the `ν` body: these rows
-- run, their soundness unproved
/--
warning: #rel_compile: no `Rel.Programs.sudokupc9.unit.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.peer.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.s₀.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.s.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.K₀.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.sup.den`: simp leaves the run term's side with [Eq, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.pc.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Eq, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.K.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokupc9.s'.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
#rel_compile prog

-- PC keeps no digit AC drops
#guard match prog.s', prog.s with | .ok a, .ok b => a.toList.all b.toList.contains | _, _ => false

end Rel.Programs.sudokupc9
