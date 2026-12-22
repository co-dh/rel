module public import Rel.Lang.Test.Common
public import Rel.Lang.Test.Orders
public import Rel.Lang.Test.OrdersFam
public import Rel.Lang.Test.TwoIdx
public import Rel.Lang.Test.Folds
public import Rel.Lang.Test.RoundTrip
public import Rel.Lang.Test.Lists
public import Rel.Lang.Test.Arith
public import Rel.Lang.Test.Literals
public import Rel.Lang.Test.CutSound
public import Rel.Lang.Test.Chs
public import Rel.Lang.Test.Prelude
public import Rel.Lang.Test.Fixpoints
public import Rel.Lang.Test.FixObj
public import Rel.Lang.Test.FixTree
public import Rel.Lang.Test.AC
public import Rel.Lang.Test.Kern2
public import Rel.Lang.Test.Kern45
public import Rel.Lang.Test.Kern68
public import Rel.Lang.Test.KernRows
public import Rel.Lang.Test.Kern9
public import Rel.Lang.Test.KernMap
public import Rel.Lang.Test.FoldsLifted
public import Rel.Lang.Test.ListsLifted
public import Rel.Lang.Test.ArithLifted
public import Rel.Lang.Test.ObjVars @[expose] public section

/-! The Rel language on the blocks world of `doc/finished/rel-lang-design.md` §g, the program `Programs.blocks`; its
    front-end errors; the round trip of `rel_program`'s grammar on every operator of §b. Every program runs as its
    expansion (`rel_program`, `Expand`): its definitions `n.expanded`, its prints `n.prints`; a `check` or `test` that does not
    hold is an elaboration error; a front-end error is read off statements by `Expand.read`, which evaluates nothing.
    The tests are split by subject into `Rel/Lang/Test/*.lean`, so that the parts build in parallel. -/
