module 
public import Rel.Programs.SudokuAC

public import Rel.Programs.CSP.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.SudokuAC  public meta import Rel.Programs.CSP.Compile public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.sudokuac
open Rel Rel.Prog Rel.Prelude Rel.Programs.csp

-- the den simp set closes no literal this large (`unit`, `sol`, `peer`), nor the left division (`s₀`) or AC-3's `ν`
-- body (`s`): all run, their soundness unproved
/--
error: #rel_compile: no `Rel.Programs.sudokuac.sol.den`: #rel_compile reify: `Rel.Programs.sudokuac.sol`: its columns are no literal words `rowsOf` reads: insert
  (0, 5)
  (insert (1, 3)
    (insert (2, 4)
      (insert (3, 6)
        (insert (4, 7)
          (insert (5, 8)
            (insert (6, 9)
              (insert (7, 1)
                (insert (8, 2)
                  (insert (9, 6)
                    (insert (10, 7)
                      (insert (11, 2)
                        (insert (12, 1)
                          (insert (13, 9)
                            (insert (14, 5)
                              (insert (15, 3)
                                (insert (16, 4)
                                  (insert (17, 8)
                                    (insert (18, 1)
                                      (insert (19, 9)
                                        (insert (20, 8)
                                          (insert (21, 3)
                                            (insert (22, 4)
                                              (insert (23, 2)
                                                (insert (24, 5)
                                                  (insert (25, 6)
                                                    (insert (26, 7)
                                                      (insert (27, 8)
                                                        (insert (28, 5)
                                                          (insert (29, 9)
                                                            (insert (30, 7)
                                                              (insert (31, 6)
                                                                (insert (32, 1)
                                                                  (insert (33, 4)
                                                                    (insert (34, 2)
                                                                      (insert (35, 3)
                                                                        (insert (36, 4)
                                                                          (insert (37, 2)
                                                                            (insert (38, 6)
                                                                              (insert (39, 8)
                                                                                (insert (40, 5)
                                                                                  (insert (41, 3)
                                                                                    (insert (42, 7)
                                                                                      (insert (43, 9)
                                                                                        (insert (44, 1)
                                                                                          (insert (45, 7)
                                                                                            (insert (46, 1)
                                                                                              (insert (47, 3)
                                                                                                (insert (48, 9)
                                                                                                  (insert (49, 2)
                                                                                                    (insert (50, 4)
                                                                                                      ⋯))))))))))))))))))))))))))))))))))))))))))))))))))
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.SudokuAC

-- the givens survive, and AC-3 alone solves this puzzle
#guard match prog.g, prog.s with | .ok a, .ok b => a.toList.all b.toList.contains | _, _ => false
#guard match prog.s, prog.sol with
  | .ok a, .ok b => a.toList.all b.toList.contains && b.toList.all a.toList.contains | _, _ => false


end Rel.Programs.sudokuac
