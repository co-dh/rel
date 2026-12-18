-- Off the build: 132 s, over the slow-check bar (RCSPEED-D measured); RCSPEED-E puts it back under Bench/.
import Bench.Chess

rel_module

/-! Mate in one (`Bench/Chess.lean`) on other boards: the board `on` is a parameter of `Ω` and `m`, so each position
    is an application to its board. Each check against the value it states; and the tables of the program's own board.
    Pieces as `Bench/Chess.lean` codes them: N 1, B 2, R 3, K 5, p 6, n 7, r 9, k 11. -/

namespace Rel.Programs.chessTest
open Rel Rel.Prog Rel.Prelude Rel.Programs.chess

/-! The relations of the program's own board: the squares White attacks, and no pin. -/

def W₀ : Sq ⟶ Sq := W on
def Pin₀ : Sq ⟶ Sq := Pin on

/-! Mate in one, each against the value its check states. -/

/-- B Kc8: Rb8+ fails to Kxb8, Ra8+ leaves c7. -/
def noMate : Sq ⟶ Pc := {(6,5),(48,3),(1,3),(58,11)}
def mNoMate : Sq × Sq ⟶ Pc := m noMate
/-- A third rook, no new code: Rb1-b8 and Rh2-h8. -/
def twoMates : Sq ⟶ Pc := {(6,5),(48,3),(1,3),(15,3),(60,11)}
def mTwoMates : Sq × Sq ⟶ Pc := m twoMates

/-- W Kg1 Ra7 Rb8, B Ke8 mated; with B Kc8 (`b₀'`), Kxb8 takes the undefended rook. -/
def b₀ : Bd ⟶ Bd := Ω {(6,5),(48,3),(57,3),(60,11)}
def b₀' : Bd ⟶ Bd := Ω {(6,5),(48,3),(57,3),(58,11)}
/-- 1. B Rc6 interposes on c8. -/
def b₁ : Bd ⟶ Bd := Ω {(6,5),(48,3),(57,3),(60,11),(42,9)}
/-- 2. B Nc6 takes b8 (or interposes on d8). -/
def b₂ : Bd ⟶ Bd := Ω {(6,5),(48,3),(57,3),(60,11),(42,7)}
/-- 3. as 2, W Bb5 pins the knight to e8. -/
def b₃ : Bd ⟶ Bd := Ω {(6,5),(48,3),(57,3),(60,11),(42,7),(33,2)}
/-- 4. as 1, W Bb5 pins the rook to e8. -/
def b₄ : Bd ⟶ Bd := Ω {(6,5),(48,3),(57,3),(60,11),(42,9),(33,2)}
/-- W Ka1 Ra5 Rg1 Nf3 Nf7, B Kh5: mated along rank 5. -/
def r₅ : Bd ⟶ Bd := Ω {(0,5),(32,3),(6,3),(21,1),(53,1),(39,11)}
/-- 5. B pd6 steps to d5. -/
def b₅ : Bd ⟶ Bd := Ω {(0,5),(32,3),(6,3),(21,1),(53,1),(39,11),(43,6)}
/-- 6. B ph6 reaches the empty g5 only diagonally, and h5 holds its king. -/
def b₆ : Bd ⟶ Bd := Ω {(0,5),(32,3),(6,3),(21,1),(53,1),(39,11),(47,6)}
/-- W Kg1 Ra7 Rd8 Rd1, B Ke8: Kxd8 fails, d8 is defended by Rd1. -/
def d₈ : Bd ⟶ Bd := Ω {(6,5),(48,3),(59,3),(3,3),(60,11)}
/-- 7. as above, B Nc6 takes d8. -/
def b₇ : Bd ⟶ Bd := Ω {(6,5),(48,3),(59,3),(3,3),(60,11),(42,7)}
/-- 8. W Kg1 Ra7 Rb8, B Kd8: Ke8 steps back along the checking line, still attacked. -/
def b₈ : Bd ⟶ Bd := Ω {(6,5),(48,3),(57,3),(59,11)}

#rel_compile prog

-- `S₀`, `S₁`: the second and the seventh rank; `W₀`: the squares White attacks on `on`; no pin
#guard (prog.S₀.map Tab.toList).toOption == some ((List.range 8).map fun i => (8 + Int64.ofNat i, 8 + Int64.ofNat i))
#guard (prog.S₁.map Tab.toList).toOption == some ((List.range 8).map fun i => (48 + Int64.ofNat i, 48 + Int64.ofNat i))
#guard match prog.W₀ with
  | .ok t => let w : List (Int64 × Int64) := [(48, 49), (48, 50), (48, 51), (48, 52), (48, 53), (48, 54), (48, 55),
      (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 0), (48, 56), (1, 9), (1, 17), (1, 25), (1, 33), (1, 41), (1, 49),
      (1, 57), (48, 40), (48, 32), (48, 24), (48, 16), (48, 8), (48, 0), (6, 7), (6, 5), (6, 14), (6, 15), (6, 13)]
    t.toList.length == w.length && w.all t.toList.contains
  | .error _ => false
#guard (prog.Pin₀.map Tab.toList).toOption == some []
#guard (prog.mNoMate.map Tab.toList).toOption == some []
#guard (prog.mTwoMates.map Tab.toList).toOption == some [((1, 57), 3), ((15, 63), 3)]
-- mated: `Ω` is the board when it is mate, else empty
#guard (prog.b₀.map (·.toList.isEmpty)).toOption == some false
#guard (prog.b₀'.map (·.toList.isEmpty)).toOption == some true
#guard (prog.b₁.map (·.toList.isEmpty)).toOption == some true
#guard (prog.b₂.map (·.toList.isEmpty)).toOption == some true
#guard (prog.b₃.map (·.toList.isEmpty)).toOption == some false
#guard (prog.b₄.map (·.toList.isEmpty)).toOption == some false
#guard (prog.r₅.map (·.toList.isEmpty)).toOption == some false
#guard (prog.b₅.map (·.toList.isEmpty)).toOption == some true
#guard (prog.b₆.map (·.toList.isEmpty)).toOption == some false
#guard (prog.d₈.map (·.toList.isEmpty)).toOption == some false
#guard (prog.b₇.map (·.toList.isEmpty)).toOption == some true
#guard (prog.b₈.map (·.toList.isEmpty)).toOption == some false

end Rel.Programs.chessTest
