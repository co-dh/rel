module 
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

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
/-- The board `on`: the program's one input, a parameter, so a test runs it on another board. -/
def b (on : Sq ⟶ Pc) : Bd ⟶ Bd := ran (Λ (Sq.U ≫ ⊤ ≫ Sq.U ≫ ⟨𝟙, on⟩))
def kb : Bd ⟶ Sq × Sq := k⟪mem⟫
def fb : Bd ⟶ Sq × Sq := f⟪mem⟫
def Bb : Bd ⟶ Sq × Sq := B⟪mem⟫
def Wb (on : Sq ⟶ Pc) : Bd ⟶ Sq × Sq := b on ≫ W⟪mem⟫
def Pinb (on : Sq ⟶ Pc) : Bd ⟶ Sq × Sq := b on ≫ Pin⟪mem⟫
/-- The board, when it is mate: the end. -/
def Ω (on : Sq ⟶ Pc) : Bd ⟶ Bd := b on - dom a⟪kb, fb, Wb on⟫ - dom i⟪Bb, Pinb on, Wb on, kb⟫

/-- A board, each white move on it. -/
def c : Bd ⟶ Bd × (Sq × Sq) := ⟨𝟙, M⟪mem⟫⟩
/-- `on` after the move `m`. -/
def A (on : Sq ⟶ Pc) (m : Sq ⟶ Sq) : Sq ⟶ Pc := (𝟙 - dom m - ran m) ≫ on ⊔ m° ≫ on
/-- The board after the move. -/
def mv : Bd × (Sq × Sq) ⟶ Sq × Pc := A⟪π₁ ≫ mem, π₂⟫
/-- The moves on `b`. -/
def j (on : Sq ⟶ Pc) : Bd × (Sq × Sq) ⟶ Bd × (Sq × Sq) := ran (b on ≫ c)
def k₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := k⟪mv⟫
def f₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := f⟪mv⟫
def B₁ : Bd × (Sq × Sq) ⟶ Sq × Sq := B⟪mv⟫
def W₁ (on : Sq ⟶ Pc) : Bd × (Sq × Sq) ⟶ Sq × Sq := j on ≫ W⟪mv⟫
def Pin₁ (on : Sq ⟶ Pc) : Bd × (Sq × Sq) ⟶ Sq × Sq := j on ≫ Pin⟪mv⟫
/-- The moves that mate. -/
def mate (on : Sq ⟶ Pc) : Bd × (Sq × Sq) ⟶ Bd × (Sq × Sq) :=
  j on - dom a⟪k₁, f₁, W₁ on⟫ - dom i⟪B₁, Pin₁ on, W₁ on, k₁⟫
/-- Each mating move, the piece it moves. -/
def m (on : Sq ⟶ Pc) : Sq × Sq ⟶ Pc := ran (mate on ≫ π₂) ≫ π₁ ≫ on
/-- The mating moves on the program's own board. -/
def m₀ : Sq × Sq ⟶ Pc := m on

/--
error: #rel_compile: no `Rel.Programs.chess.kb.den`: #rel_compile reify: `Rel.Programs.chess.kb`: its body (Lang.Tm.prim
      Lang.domRow).arg
  ((Lang.Tm.var 0).comp
    (Lang.Tm.val
      (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
            ⋯)).1)) has a node with no lift to a family (`Tm.lift`): fam fun i => k (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.fb.den`: #rel_compile reify: `Rel.Programs.chess.fb`: its body Lang.Tm.id.diff
  ((Lang.Tm.prim Lang.domRow).arg
    ((Lang.Tm.var 0).comp
      (Lang.Tm.val
        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 6)
            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
              [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726] ⋯)
            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
              [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726]
              ⋯)).1))) has a node with no lift to a family (`Tm.lift`): fam fun i => f (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.Bb.den`: #rel_compile reify: `Rel.Programs.chess.Bb`: its body ((((((((((((Lang.Tm.prim
                                                  Lang.domRow).arg
                                              ((Lang.Tm.var 0).comp
                                                (Lang.Tm.val
                                                  (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                      (USize.ofNat 2)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                        [184467440737095516169] ⋯)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                        [184467440737095516169] ⋯)).1))).comp
                                          ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                            (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                                              (Lang.Tm.id.join
                                                (((Lang.Tm.id.diff
                                                          ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                      (Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s)).comp
                                                  (Lang.Tm.var 1)))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [184467440737095516169] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [184467440737095516169] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169]
                                                  ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)).1))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Bb" Lang.muCap
                    (Lang.Tm.id.join
                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                            (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                        (Lang.Tm.var 1))))))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [7] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [7] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 6)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [6] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [6] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₁ none [] prog.S₁.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₁ none [] prog.X₁.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 6)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [10679935179604550412438276887797025354726637857024175523440475910777125761236285348438792302755840]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [10679935179604550412438276887797025354726637857024175523440475910777125761236285348438792302755840]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => B (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.Wb.den`: #rel_compile reify: `Rel.Programs.chess.Wb`: its body ((((((((((((Lang.Tm.prim
                                                  Lang.domRow).arg
                                              ((Lang.Tm.var 0).comp
                                                (Lang.Tm.val
                                                  (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                      (USize.ofNat 2)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                        [73786976294838206467] ⋯)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                        [73786976294838206467] ⋯)).1))).comp
                                          ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                            (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                                              (Lang.Tm.id.join
                                                ((((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                                          ((Lang.Tm.prim Lang.domRow).arg
                                                            ((Lang.Tm.var 0).comp
                                                              (Lang.Tm.val
                                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                                    (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
                                                                      ⋯)
                                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
                                                                      ⋯)).1)))).comp
                                                      (Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s)).comp
                                                  (Lang.Tm.var 1)))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                                            (Lang.Tm.id.join
                                              ((((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                                        ((Lang.Tm.prim Lang.domRow).arg
                                                          ((Lang.Tm.var 0).comp
                                                            (Lang.Tm.val
                                                              (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                                  (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                                                                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                                                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
                                                                    ⋯)).1)))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                                        (Lang.Tm.id.join
                                          ((((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                                    ((Lang.Tm.prim Lang.domRow).arg
                                                      ((Lang.Tm.var 0).comp
                                                        (Lang.Tm.val
                                                          (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                              (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                                                              (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                                              (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
                                                                ⋯)).1)))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                                    (Lang.Tm.id.join
                                      ((((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                                ((Lang.Tm.prim Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
                                                            ⋯)).1)))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                                (Lang.Tm.id.join
                                  ((((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                            ((Lang.Tm.prim Lang.domRow).arg
                                              ((Lang.Tm.var 0).comp
                                                (Lang.Tm.val
                                                  (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                      (USize.ofNat 1)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1)))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                            (Lang.Tm.id.join
                              ((((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                        ((Lang.Tm.prim Lang.domRow).arg
                                          ((Lang.Tm.var 0).comp
                                            (Lang.Tm.val
                                              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                  (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1)))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                        (Lang.Tm.id.join
                          ((((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                    ((Lang.Tm.prim Lang.domRow).arg
                                      ((Lang.Tm.var 0).comp
                                        (Lang.Tm.val
                                          (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                              (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                              (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1)))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Wb" Lang.muCap
                    (Lang.Tm.id.join
                      ((((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).join
                                ((Lang.Tm.prim Lang.domRow).arg
                                  ((Lang.Tm.var 0).comp
                                    (Lang.Tm.val
                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                          (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1)))).comp
                            (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                        (Lang.Tm.var 1))))))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
      (((Lang.Tm.prim Lang.domRow).arg
            ((Lang.Tm.var 0).comp
              (Lang.Tm.val
                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
        (Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
    (Lang.Tm.call [] `Rel.Programs.chess.K none []
      prog.K.s)) has a node with no lift to a family (`Tm.lift`): fam fun i => W (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.Pinb.den`: #rel_compile reify: `Rel.Programs.chess.Pinb`: its body (((((((((Lang.Tm.prim
                                      Lang.domRow).arg
                                  ((Lang.Tm.var 0).comp
                                    (Lang.Tm.val
                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                          (USize.ofNat 2)
                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                            ⋯)).1))).comp
                              ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                            (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                        (Lang.Tm.var 1)))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                  ((Lang.Tm.prim Lang.domRow).arg
                                    (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                                              (Lang.Tm.id.join
                                                (((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                      (Lang.Tm.id.diff
                                                        ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                                  (Lang.Tm.var 1)))).comp
                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s)).comp
                                      ((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1)))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                          ⋯)).1))).comp
                            ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                                  (Lang.Tm.id.join
                                    (((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                          (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                      (Lang.Tm.var 1)))).comp
                              ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                ((Lang.Tm.prim Lang.domRow).arg
                                  (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                                    (Lang.Tm.id.diff
                                                      ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                                (Lang.Tm.var 1)))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                    ((Lang.Tm.prim Lang.domRow).arg
                                      ((Lang.Tm.var 0).comp
                                        (Lang.Tm.val
                                          (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                              (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                              (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1))))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)).1))).comp
                        ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                              (Lang.Tm.id.join
                                (((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                      (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                  (Lang.Tm.var 1)))).comp
                          ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                            ((Lang.Tm.prim Lang.domRow).arg
                              (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                                (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                            (Lang.Tm.var 1)))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                ((Lang.Tm.prim Lang.domRow).arg
                                  ((Lang.Tm.var 0).comp
                                    (Lang.Tm.val
                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                          (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1))))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)).1))).comp
                    ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                          (Lang.Tm.id.join
                            (((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                              (Lang.Tm.var 1)))).comp
                      ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                        ((Lang.Tm.prim Lang.domRow).arg
                          (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                            (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                        (Lang.Tm.var 1)))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                            ((Lang.Tm.prim Lang.domRow).arg
                              ((Lang.Tm.var 0).comp
                                (Lang.Tm.val
                                  (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1))))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                      (Lang.Tm.id.join
                        (((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                          (Lang.Tm.var 1)))).comp
                  ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                    ((Lang.Tm.prim Lang.domRow).arg
                      (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                        (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                    (Lang.Tm.var 1)))).comp
                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                        ((Lang.Tm.prim Lang.domRow).arg
                          ((Lang.Tm.var 0).comp
                            (Lang.Tm.val
                              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1))))))))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
            ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                  (Lang.Tm.id.join
                    (((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                          (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                      (Lang.Tm.var 1)))).comp
              ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                ((Lang.Tm.prim Lang.domRow).arg
                  (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                                    (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                                (Lang.Tm.var 1)))).comp
                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                    ((Lang.Tm.prim Lang.domRow).arg
                      ((Lang.Tm.var 0).comp
                        (Lang.Tm.val
                          (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                              (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                              (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1))))))))).join
      (((Lang.Tm.prim Lang.domRow).arg
            ((Lang.Tm.var 0).comp
              (Lang.Tm.val
                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
        ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
              (Lang.Tm.id.join
                (((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                      (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                  (Lang.Tm.var 1)))).comp
          ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
            ((Lang.Tm.prim Lang.domRow).arg
              (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                                (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                            (Lang.Tm.var 1)))).comp
                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                ((Lang.Tm.prim Lang.domRow).arg
                  ((Lang.Tm.var 0).comp
                    (Lang.Tm.val
                      (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)).1))))))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
    ((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
          (Lang.Tm.id.join
            (((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
              (Lang.Tm.var 1)))).comp
      ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          (((Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pinb" Lang.muCap
                    (Lang.Tm.id.join
                      (((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                            (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).comp
                        (Lang.Tm.var 1)))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
            ((Lang.Tm.prim Lang.domRow).arg
              ((Lang.Tm.var 0).comp
                (Lang.Tm.val
                  (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
                        ⋯)).1)))))))) has a node with no lift to a family (`Tm.lift`): fam fun i => Pin (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.Ω.den`: #rel_compile reify: `Rel.Programs.chess.Ω`: its body (Lang.Tm.var 0).comp
  ((Lang.Tm.id.join ((Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s).comp (Lang.Tm.var 1))).comp
    (Lang.Tm.id.diff
      ((Lang.Tm.prim Lang.ranRow).arg
        (Lang.Tm.var
          2)))) has a node with no lift to a family (`Tm.lift`): fam fun i =>
  a (fib kb i) (fib fb i) (fib (Wb (ρ✝ 0 Sq Pc)) i)
---
error: #rel_compile: no `Rel.Programs.chess.c.den`: #rel_compile reify: `Rel.Programs.chess.c`: its body (((((((((((((Lang.Tm.prim
                                                      Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)).1))).comp
                                              ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                                                  (Lang.Tm.id.join
                                                    (((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none []
                                                            prog.rt.s)).comp
                                                      (Lang.Tm.var 1)))))).join
                                          (((Lang.Tm.prim Lang.domRow).arg
                                                ((Lang.Tm.var 0).comp
                                                  (Lang.Tm.val
                                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                        (USize.ofNat 2)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)).1))).comp
                                            ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                                                (Lang.Tm.id.join
                                                  (((Lang.Tm.id.diff
                                                            ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                    (Lang.Tm.var 1))))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.c" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 7)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₀ none [] prog.S₀.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 5)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390] ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => M (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.mv.den`: #rel_compile reify: `Rel.Programs.chess.mv`: its body (((Lang.Tm.id.diff
              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).diff
          ((Lang.Tm.prim Lang.ranRow).arg (Lang.Tm.var 0))).comp
      (Lang.Tm.var 1)).join
  ((Lang.Tm.var 0).conv.comp
    (Lang.Tm.var 1)) has a node with no lift to a family (`Tm.lift`): fam fun i => A (fib (π₁ ≫ mem) i) (fib π₂ i)
---
error: #rel_compile: no `Rel.Programs.chess.j.den`: #rel_compile reify: `Rel.Programs.chess.j`: its body (((((((((((((Lang.Tm.prim
                                                      Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)).1))).comp
                                              ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                                                  (Lang.Tm.id.join
                                                    (((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none []
                                                            prog.rt.s)).comp
                                                      (Lang.Tm.var 1)))))).join
                                          (((Lang.Tm.prim Lang.domRow).arg
                                                ((Lang.Tm.var 0).comp
                                                  (Lang.Tm.val
                                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                        (USize.ofNat 2)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)).1))).comp
                                            ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                                                (Lang.Tm.id.join
                                                  (((Lang.Tm.id.diff
                                                            ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                    (Lang.Tm.var 1))))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.j" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 7)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₀ none [] prog.S₀.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 5)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390] ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => M (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.k₁.den`: #rel_compile reify: `Rel.Programs.chess.k₁`: its body (Lang.Tm.prim
      Lang.domRow).arg
  ((Lang.Tm.var 0).comp
    (Lang.Tm.val
      (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11] ⋯)
          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [11]
            ⋯)).1)) has a node with no lift to a family (`Tm.lift`): fam fun i => k (fib mv i)
---
error: #rel_compile: no `Rel.Programs.chess.f₁.den`: #rel_compile reify: `Rel.Programs.chess.f₁`: its body Lang.Tm.id.diff
  ((Lang.Tm.prim Lang.domRow).arg
    ((Lang.Tm.var 0).comp
      (Lang.Tm.val
        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 6)
            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
              [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726] ⋯)
            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
              [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726]
              ⋯)).1))) has a node with no lift to a family (`Tm.lift`): fam fun i => f (fib mv i)
---
error: #rel_compile: no `Rel.Programs.chess.B₁.den`: #rel_compile reify: `Rel.Programs.chess.B₁`: its body ((((((((((((Lang.Tm.prim
                                                  Lang.domRow).arg
                                              ((Lang.Tm.var 0).comp
                                                (Lang.Tm.val
                                                  (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                      (USize.ofNat 2)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                        [184467440737095516169] ⋯)
                                                      (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                        [184467440737095516169] ⋯)).1))).comp
                                          ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                            (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                                              (Lang.Tm.id.join
                                                (((Lang.Tm.id.diff
                                                          ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                      (Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s)).comp
                                                  (Lang.Tm.var 1)))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [184467440737095516169] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [184467440737095516169] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169]
                                                  ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516169]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [184467440737095516168] ⋯)).1))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.B₁" Lang.muCap
                    (Lang.Tm.id.join
                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                            (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                        (Lang.Tm.var 1))))))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [7] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [7] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 6)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [23495857395130010907503159660238235214921953511628539674827401896445059129434379213399860675870726]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [6] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [6] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₁ none [] prog.S₁.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₁ none [] prog.X₁.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 6)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [10679935179604550412438276887797025354726637857024175523440475910777125761236285348438792302755840]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 6)
                    [10679935179604550412438276887797025354726637857024175523440475910777125761236285348438792302755840]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => B (fib mv i)
---
error: #rel_compile: no `Rel.Programs.chess.W₁.den`: #rel_compile reify: `Rel.Programs.chess.W₁`: its body (((((((((((((Lang.Tm.prim
                                                      Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)).1))).comp
                                              ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                                                  (Lang.Tm.id.join
                                                    (((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none []
                                                            prog.rt.s)).comp
                                                      (Lang.Tm.var 1)))))).join
                                          (((Lang.Tm.prim Lang.domRow).arg
                                                ((Lang.Tm.var 0).comp
                                                  (Lang.Tm.val
                                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                        (USize.ofNat 2)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)).1))).comp
                                            ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                                                (Lang.Tm.id.join
                                                  (((Lang.Tm.id.diff
                                                            ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                    (Lang.Tm.var 1))))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.W₁" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 7)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₀ none [] prog.S₀.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 5)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390] ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => M (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.Pin₁.den`: #rel_compile reify: `Rel.Programs.chess.Pin₁`: its body (((((((((((((Lang.Tm.prim
                                                      Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)).1))).comp
                                              ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                                                  (Lang.Tm.id.join
                                                    (((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none []
                                                            prog.rt.s)).comp
                                                      (Lang.Tm.var 1)))))).join
                                          (((Lang.Tm.prim Lang.domRow).arg
                                                ((Lang.Tm.var 0).comp
                                                  (Lang.Tm.val
                                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                        (USize.ofNat 2)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)).1))).comp
                                            ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                                                (Lang.Tm.id.join
                                                  (((Lang.Tm.id.diff
                                                            ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                    (Lang.Tm.var 1))))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.Pin₁" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 7)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₀ none [] prog.S₀.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 5)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390] ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => M (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.mate.den`: #rel_compile reify: `Rel.Programs.chess.mate`: its body (((((((((((((Lang.Tm.prim
                                                      Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)).1))).comp
                                              ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                                                  (Lang.Tm.id.join
                                                    (((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none []
                                                            prog.rt.s)).comp
                                                      (Lang.Tm.var 1)))))).join
                                          (((Lang.Tm.prim Lang.domRow).arg
                                                ((Lang.Tm.var 0).comp
                                                  (Lang.Tm.val
                                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                        (USize.ofNat 2)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)).1))).comp
                                            ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                                                (Lang.Tm.id.join
                                                  (((Lang.Tm.id.diff
                                                            ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                    (Lang.Tm.var 1))))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.mate" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 7)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₀ none [] prog.S₀.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 5)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390] ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => M (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.m.den`: #rel_compile reify: `Rel.Programs.chess.m`: its body (((((((((((((Lang.Tm.prim
                                                      Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)).1))).comp
                                              ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                                                  (Lang.Tm.id.join
                                                    (((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none []
                                                            prog.rt.s)).comp
                                                      (Lang.Tm.var 1)))))).join
                                          (((Lang.Tm.prim Lang.domRow).arg
                                                ((Lang.Tm.var 0).comp
                                                  (Lang.Tm.val
                                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                        (USize.ofNat 2)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)).1))).comp
                                            ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                                                (Lang.Tm.id.join
                                                  (((Lang.Tm.id.diff
                                                            ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                    (Lang.Tm.var 1))))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 7)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₀ none [] prog.S₀.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 5)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390] ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => M (fib mem i)
---
error: #rel_compile: no `Rel.Programs.chess.m₀.den`: #rel_compile reify: `Rel.Programs.chess.m₀`: its body (((((((((((((Lang.Tm.prim
                                                      Lang.domRow).arg
                                                  ((Lang.Tm.var 0).comp
                                                    (Lang.Tm.val
                                                      (Lang.Gen.relV (Obj.atom QAtomicType.i64)
                                                          (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)
                                                          (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                            [73786976294838206467] ⋯)).1))).comp
                                              ((Lang.Tm.call [] `Rel.Programs.chess.rt none [] prog.rt.s).comp
                                                (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                                                  (Lang.Tm.id.join
                                                    (((Lang.Tm.id.diff
                                                              ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                          (Lang.Tm.call [] `Rel.Programs.chess.rt none []
                                                            prog.rt.s)).comp
                                                      (Lang.Tm.var 1)))))).join
                                          (((Lang.Tm.prim Lang.domRow).arg
                                                ((Lang.Tm.var 0).comp
                                                  (Lang.Tm.val
                                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                        (USize.ofNat 2)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)
                                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                          [73786976294838206467] ⋯)).1))).comp
                                            ((Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s).comp
                                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                                                (Lang.Tm.id.join
                                                  (((Lang.Tm.id.diff
                                                            ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                        (Lang.Tm.call [] `Rel.Programs.chess.lf none [] prog.lf.s)).comp
                                                    (Lang.Tm.var 1))))))).join
                                      (((Lang.Tm.prim Lang.domRow).arg
                                            ((Lang.Tm.var 0).comp
                                              (Lang.Tm.val
                                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                    (USize.ofNat 2)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)
                                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2)
                                                      [73786976294838206467] ⋯)).1))).comp
                                        ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                                            (Lang.Tm.id.join
                                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                    (Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s)).comp
                                                (Lang.Tm.var 1))))))).join
                                  (((Lang.Tm.prim Lang.domRow).arg
                                        ((Lang.Tm.var 0).comp
                                          (Lang.Tm.val
                                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                                (USize.ofNat 2)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467] ⋯)
                                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206467]
                                                  ⋯)).1))).comp
                                    ((Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s).comp
                                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                                        (Lang.Tm.id.join
                                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                                (Lang.Tm.call [] `Rel.Programs.chess.dn none [] prog.dn.s)).comp
                                            (Lang.Tm.var 1))))))).join
                              (((Lang.Tm.prim Lang.domRow).arg
                                    ((Lang.Tm.var 0).comp
                                      (Lang.Tm.val
                                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64)
                                            (USize.ofNat 2)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                              ⋯)).1))).comp
                                ((Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s).comp
                                  (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                                    (Lang.Tm.id.join
                                      (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                            (Lang.Tm.call [] `Rel.Programs.chess.ur none [] prog.ur.s)).comp
                                        (Lang.Tm.var 1))))))).join
                          (((Lang.Tm.prim Lang.domRow).arg
                                ((Lang.Tm.var 0).comp
                                  (Lang.Tm.val
                                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466]
                                          ⋯)).1))).comp
                            ((Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s).comp
                              (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                                (Lang.Tm.id.join
                                  (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                        (Lang.Tm.call [] `Rel.Programs.chess.ul none [] prog.ul.s)).comp
                                    (Lang.Tm.var 1))))))).join
                      (((Lang.Tm.prim Lang.domRow).arg
                            ((Lang.Tm.var 0).comp
                              (Lang.Tm.val
                                (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                    (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                        ((Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s).comp
                          (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                            (Lang.Tm.id.join
                              (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                    (Lang.Tm.call [] `Rel.Programs.chess.dr none [] prog.dr.s)).comp
                                (Lang.Tm.var 1))))))).join
                  (((Lang.Tm.prim Lang.domRow).arg
                        ((Lang.Tm.var 0).comp
                          (Lang.Tm.val
                            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 2)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)
                                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 2) [73786976294838206466] ⋯)).1))).comp
                    ((Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s).comp
                      (Lang.Tm.mu 1 "the μ of Rel.Programs.chess.m₀" Lang.muCap
                        (Lang.Tm.id.join
                          (((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                                (Lang.Tm.call [] `Rel.Programs.chess.dl none [] prog.dl.s)).comp
                            (Lang.Tm.var 1))))))).join
              (((Lang.Tm.prim Lang.domRow).arg
                    ((Lang.Tm.var 0).comp
                      (Lang.Tm.val
                        (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)
                            (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] ⋯)).1))).comp
                (Lang.Tm.call [] `Rel.Programs.chess.N none [] prog.N.s))).join
          (((Lang.Tm.prim Lang.domRow).arg
                ((Lang.Tm.var 0).comp
                  (Lang.Tm.val
                    (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)
                        (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [5] ⋯)).1))).comp
            (Lang.Tm.call [] `Rel.Programs.chess.K none [] prog.K.s))).comp
      (Lang.Tm.id.diff
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 7)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 7)
                    [433422068160339271345749376281184302268315408862916938702157865303727115009909792636334054564970357397311700196130816]
                    ⋯)).1))))).join
  (((Lang.Tm.prim Lang.domRow).arg
        ((Lang.Tm.var 0).comp
          (Lang.Tm.val
            (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)
                (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] ⋯)).1))).comp
    ((((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))).join
          ((Lang.Tm.call [] `Rel.Programs.chess.S₀ none [] prog.S₀.s).comp
            ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
              ((Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0))).comp
                ((Lang.Tm.call [] `Rel.Programs.chess.up none [] prog.up.s).comp
                  (Lang.Tm.id.diff ((Lang.Tm.prim Lang.domRow).arg (Lang.Tm.var 0)))))))).join
      ((Lang.Tm.call [] `Rel.Programs.chess.X₀ none [] prog.X₀.s).comp
        ((Lang.Tm.prim Lang.domRow).arg
          ((Lang.Tm.var 0).comp
            (Lang.Tm.val
              (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 5)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390] ⋯)
                  (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 5)
                    [1157920892373161954292203765705359205409944210400642145847333163147277719568390]
                    ⋯)).1)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => M (fib mem i)
-/
#guard_msgs in
#rel_compile prog

-- the one mate: the rook on b1 (square 1) to b8 (square 57)
#guard (prog.m₀.map Tab.toList).toOption == some [((1, 57), 3)]

end Rel.Programs.chess
