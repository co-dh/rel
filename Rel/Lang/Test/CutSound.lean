module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! `n.x.sound` where a body reads a call twice: the program computes it once, through derived entries (`Entry.cut`),
and its table means the source's once every round of the cut is undone (`Defs.unpart`). -/

rel_module

namespace Rel.Lang.Test.CutSound
open Rel Rel.Prog

abbrev N : Obj := Obj.long
def W : N ⟶ N := range 0 9
-- each reads its parameter twice, so the plan keeps the call
def h (R : N ⟶ N) : N ⟶ N := R ≫ R
def f (R : N ⟶ N) : N ⟶ N := R ⊔ (R ≫ R)
def g (R : N ⟶ N) : N ⟶ N := (R ≫ R) ⊔ R
/-- `f(q)` is read twice, and `q = h(R ≫ W)` inside it and once more in `g(q)`: two rounds. `h` at a bare `R` is expanded -/
def m (R : N ⟶ N) : N ⟶ N := (f (h (R ≫ W)) ⊔ (f (h (R ≫ W)) ≫ W)) ⊔ g (h (R ≫ W))
def out : N ⟶ N := m (W ≫ leq W)

#rel_compile prog

-- both rounds ran, else this module tests nothing
#guard prog.defs.any fun e => e.c matches .num (.str _ "_part") 0
#guard prog.defs.any fun e => e.c matches .num (.str _ "_part") 1

example : ∀ T, prog.out = .ok T → T.WF ∧ Rep.rep T = out := prog.out.sound

end Rel.Lang.Test.CutSound
