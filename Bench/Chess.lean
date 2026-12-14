import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

rel_module

/-! # Mate in one, on the 8×8 board: W Kg1 Ra7 Rb1, B Ke8

A board is the set of its (square, piece) rows; a relation `on : Sq ⟶ Pc` is one board, and `mem`, a board's rows, is the
family of all of them: `W⟪mem⟫` applies `W` to every board at once. A condition `X ⊑ Y` on a board is written as
the relation of its counterexamples, and the boards where it holds are those outside its domain. -/

namespace Rel.Programs.chess
open Rel Rel.Prog Rel.Prelude
open scoped Computability

/-- The squares, a1 = 0, b1 = 1, …: `8` squares a rank. -/
abbrev Sq : Obj := Obj.long
def Sq.U : Sq ⟶ Sq := range 0 63
/-- The pieces, white then black, coded colour*6 + kind: P 0, N 1, B 2, R 3, Q 4, K 5, p 6, n 7, b 8, r 9, q 10, k 11. -/
abbrev Pc : Obj := Obj.long
def Pc.U : Pc ⟶ Pc := range 0 11
/-- A board: the set of its (square, piece) rows. -/
abbrev Bd : Obj := (Sq × Pc).P

def on : Sq ⟶ Pc := {(6,5),(48,3),(1,3),(60,11)}

/-- The last file. -/
def h : Sq ⟶ Sq := {(7,7),(15,15),(23,23),(31,31),(39,39),(47,47),(55,55),(63,63)}
/-- One file right, left, one rank up, down, and the diagonals. -/
def rt : Sq ⟶ Sq := (𝟙 - h) ≫ succ Sq.U
def lf : Sq ⟶ Sq := rt°
def up : Sq ⟶ Sq := succ Sq.U ≫ succ Sq.U ≫ succ Sq.U ≫ succ Sq.U ≫ succ Sq.U ≫ succ Sq.U ≫ succ Sq.U ≫ succ Sq.U
def dn : Sq ⟶ Sq := up°
def ur : Sq ⟶ Sq := up ≫ rt
def ul : Sq ⟶ Sq := up ≫ lf
def dr : Sq ⟶ Sq := dn ≫ rt
def dl : Sq ⟶ Sq := dn ≫ lf
/-- King steps. -/
def K : Sq ⟶ Sq := rt ⊔ lf ⊔ up ⊔ dn ⊔ ur ⊔ ul ⊔ dr ⊔ dl
/-- Knight steps. -/
def N : Sq ⟶ Sq := up ≫ up ≫ rt ⊔ ur ≫ rt ⊔ up ≫ up ≫ lf ⊔ ul ≫ lf ⊔ dn ≫ dn ≫ rt ⊔ dr ≫ rt ⊔ dn ≫ dn ≫ lf ⊔ dl ≫ lf
/-- A white, a black pawn's forward diagonals. -/
def X₀ : Sq ⟶ Sq := ur ⊔ ul
def X₁ : Sq ⟶ Sq := dr ⊔ dl
/-- White's, black's pawn rank. -/
def S₀ : Sq ⟶ Sq := {(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15)}
def S₁ : Sq ⟶ Sq := {(48,48),(49,49),(50,50),(51,51),(52,52),(53,53),(54,54),(55,55)}

/-- The empty squares. -/
def e (on : Sq ⟶ Pc) : Sq ⟶ Sq := 𝟙 - dom on
/-- The black king's square. -/
def k (on : Sq ⟶ Pc) : Sq ⟶ Sq := pull on {(11,11)}
/-- The squares with no black piece. -/
def f (on : Sq ⟶ Pc) : Sq ⟶ Sq := 𝟙 - pull on {(6,6),(7,7),(8,8),(9,9),(10,10),(11,11)}

/-- `s`'s ray along `D`, on through `V` to the first square off `V`. -/
def r (s D V : Sq ⟶ Sq) : Sq ⟶ Sq := s ≫ D ≫ (V ≫ D)∗
/-- The rays of the orthogonal sliders `s` and the diagonal `d`. -/
def ρ (s d V : Sq ⟶ Sq) : Sq ⟶ Sq :=
  r s rt V ⊔ r s lf V ⊔ r s up V ⊔ r s dn V ⊔ r d ur V ⊔ r d ul V ⊔ r d dr V ⊔ r d dl V
/-- Pawn moves: forward onto `e`, two from `S` across `e`, diagonally onto `c`. -/
def p (t S X e c : Sq ⟶ Sq) : Sq ⟶ Sq := t ≫ e ⊔ S ≫ t ≫ e ≫ t ≫ e ⊔ X ≫ c
/-- A slider of `s` to each square between it and `k` along `D`. -/
def q (s D e k : Sq ⟶ Sq) : Sq ⟶ Sq := s ≫ (D ≫ e)∗ ≫ D ≫ pull ((D ≫ e)∗ ≫ D) k

/-- White's orthogonal and diagonal sliders. -/
def sw (on : Sq ⟶ Pc) : Sq ⟶ Sq := pull on {(3,3),(4,4)}
def dw (on : Sq ⟶ Pc) : Sq ⟶ Sq := pull on {(2,2),(4,4)}
/-- The squares white attacks. -/
def W (on : Sq ⟶ Pc) : Sq ⟶ Sq :=
  ρ (sw on) (dw on) (e on ⊔ k on) ⊔ pull on {(1,1)} ≫ N ⊔ pull on {(0,0)} ≫ X₀ ⊔ pull on {(5,5)} ≫ K
/-- Black's moves but the king's. -/
def B (on : Sq ⟶ Pc) : Sq ⟶ Sq :=
  (ρ (pull on {(9,9),(10,10)}) (pull on {(8,8),(10,10)}) (e on) ⊔ pull on {(7,7)} ≫ N) ≫ f on ⊔
    pull on {(6,6)} ≫ p dn S₁ X₁ (e on) (pull on {(0,0),(1,1),(2,2),(3,3),(4,4),(5,5)})
/-- The pinned squares. -/
def Pin (on : Sq ⟶ Pc) : Sq ⟶ Sq :=
  q (sw on) rt (e on) (k on) ⊔ q (sw on) lf (e on) (k on) ⊔ q (sw on) up (e on) (k on) ⊔ q (sw on) dn (e on) (k on) ⊔
    q (dw on) ur (e on) (k on) ⊔ q (dw on) ul (e on) (k on) ⊔ q (dw on) dr (e on) (k on) ⊔ q (dw on) dl (e on) (k on)
/-- White's moves. -/
def M (on : Sq ⟶ Pc) : Sq ⟶ Sq :=
  (ρ (sw on) (dw on) (e on) ⊔ pull on {(1,1)} ≫ N ⊔ pull on {(5,5)} ≫ K) ≫
      (𝟙 - pull on {(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(11,11)}) ⊔
    pull on {(0,0)} ≫ p up S₀ X₀ (e on) (pull on {(6,6),(7,7),(8,8),(9,9),(10,10)})

/-- The king or a step of it white does not attack: `k (𝟙 ∪ K f) ⊑ ⊤ W` holds where this is empty. -/
def a (k f W : Sq ⟶ Sq) : Sq ⟶ Sq := k ≫ (𝟙 ⊔ K ≫ f) ≫ (𝟙 - ran W)
/-- A capture or interposition by an unpinned piece: `B (𝟙 ∪ Pin°) W k ⊑ Pin° ⊤` holds where this is empty. -/
def i (B Pin W k : Sq ⟶ Sq) : Sq ⟶ Sq := (𝟙 - ran Pin) ≫ B ≫ (𝟙 ⊔ Pin°) ≫ W ≫ k

/-- A board's rows. -/
def mem : Bd ⟶ Sq × Pc := elems ≫ ∋
/-- The board `on`. -/
def b : Bd ⟶ Bd := ran (Λ (Sq.U ≫ ⊤ ≫ Sq.U ≫ ⟨𝟙, on⟩))
def kb : Bd ⟶ Sq × Sq := k⟪mem⟫
def fb : Bd ⟶ Sq × Sq := f⟪mem⟫
def Bb : Bd ⟶ Sq × Sq := B⟪mem⟫
def Wb : Bd ⟶ Sq × Sq := b ≫ W⟪mem⟫
def Pinb : Bd ⟶ Sq × Sq := b ≫ Pin⟪mem⟫
/-- The board, when it is mate: the end. -/
def Ω : Bd ⟶ Bd := b - dom a⟪kb, fb, Wb⟫ - dom i⟪Bb, Pinb, Wb, kb⟫

/-- A board, each white move on it. -/
def c : Bd ⟶ Bd × (Sq × Sq) := ⟨𝟙, M⟪mem⟫⟩
/-- `on` after the move `m`. -/
def A (on : Sq ⟶ Pc) (m : Sq ⟶ Sq) : Sq ⟶ Pc := (𝟙 - dom m - ran m) ≫ on ⊔ m° ≫ on
/-- The board after the move. -/
def mv : Bd × (Sq × Sq) ⟶ Sq × Pc := A⟪π₁ ≫ mem, π₂⟫
/-- The moves on `b`. -/
def j : Bd × (Sq × Sq) ⟶ Bd × (Sq × Sq) := ran (b ≫ c)
def k₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := k⟪mv⟫
def f₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := f⟪mv⟫
def B₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := B⟪mv⟫
def W₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := j ≫ W⟪mv⟫
def Pin₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := j ≫ Pin⟪mv⟫
/-- The moves that mate. -/
def mate : Bd × (Sq × Sq) ⟶ Bd × (Sq × Sq) := j - dom a⟪k₁, f₁, W₁⟫ - dom i⟪B₁, Pin₁, W₁, k₁⟫
/-- Each mating move, the piece it moves. -/
def m : Sq × Sq ⟶ Pc := ran (mate ≫ π₂) ≫ π₁ ≫ on

/--
warning: #rel_compile: no `Rel.Programs.chess.rt.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.lf.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.ur.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.ul.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.dr.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.dl.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.K.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.N.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.X₀.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.X₁.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.ρ.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.W.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.B.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.Pin.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.M.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.a.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.chess.b.den`: simp leaves the run term's side with [Rel.Obj.set]
---
warning: #rel_compile: no `Rel.Programs.chess.kb.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.fb.den`: simp leaves the run term's side with [Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.Bb.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.Wb.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.Pinb.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.Ω.den`: simp: Tactic `simp` failed with a nested error:
(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
warning: #rel_compile: no `Rel.Programs.chess.c.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.mv.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.j.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.k₁.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.f₁.den`: simp leaves the run term's side with [Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Core.Rel.rpair, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.B₁.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.W₁.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.chess.Pin₁.den`: simp: Tactic `simp` failed with a nested error:
(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
warning: #rel_compile: no `Rel.Programs.chess.mate.den`: simp: Tactic `simp` failed with a nested error:
(deterministic) timeout at `simp`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
warning: #rel_compile: no `Rel.Programs.chess.m.den`: simp: Tactic `simp` failed with a nested error:
(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#rel_compile prog

-- the one mate: the rook on b1 (square 1) to b8 (square 57)
#guard (prog.m.map Tab.toList).toOption == some [((1, 57), 3)]

end Rel.Programs.chess
