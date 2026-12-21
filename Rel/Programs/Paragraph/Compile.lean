module 
public import Rel.Programs.Paragraph
public import Rel.Programs.Prelude.Lean.Compile
 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Paragraph public meta import Rel.Programs.Prelude.Lean.Compile  @[expose] public section

set_option rel_compile.plan true


namespace Rel.Programs.Paragraph
open Rel Rel.Prog Rel.Prelude
variable {W : Obj}

#rel_compile prog from Rel.Programs.Paragraph

#guard (prog.lens.map Tab.toList).toOption == some [((), [1, 2, 1, 3])]
#guard (prog.widthX.map Tab.toList).toOption == some [((), 10)]
-- `[[0, 1, 2], [3]]`'s first line is 6 wide, `(5 − 6)² = 1`: `white` reads `Num.U` at its input only
#guard (prog.wastes.map (·.toList.map (·.2.2))).toOption == some [41, 25, 17, 16, 17, 1, 1, 0]
#guard (prog.fits.map (·.toList.map fun r => r.2.1.map (·.1))).toOption ==
  some [[[0], [1], [2], [3]], [[0], [1], [2, 3]], [[0], [1, 2], [3]], [[0], [1, 2, 3]], [[0, 1], [2], [3]], [[0, 1], [2, 3]]]
#guard (prog.white1.map Tab.toList).toOption == some [((), 16)]
-- para-defn at the book's data: the least wasteful paragraph whose lines fit, waste 1, and the specification's
#guard (prog.para.map (·.toList.map fun r => r.2.1.map (·.1))).toOption == some [[[0, 1], [2, 3]]]
#guard (do let a ← prog.s; let b ← prog.para; pure (a.toList == b.toList)) == .ok true
#guard (prog.steps.map (·.toList.map fun r => r.2.map fun p => p.1.map (·.1))).toOption ==
  some [[[[0], [1], [2], [3]], [[0], [1], [2, 3]], [[0], [1, 2], [3]], [[0, 1], [2], [3]], [[0, 1], [2, 3]]]]



end Rel.Programs.Paragraph
