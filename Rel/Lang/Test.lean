import Rel.Lang.Test.Common
import Rel.Lang.Test.Orders
import Rel.Lang.Test.OrdersFam
import Rel.Lang.Test.TwoIdx
import Rel.Lang.Test.Folds
import Rel.Lang.Test.RoundTrip
import Rel.Lang.Test.RoundTripText
import Rel.Lang.Test.Lists
import Rel.Lang.Test.ListsText
import Rel.Lang.Test.Arith
import Rel.Lang.Test.Literals
import Rel.Lang.Test.LiteralsText
import Rel.Lang.Test.Chs
import Rel.Lang.Test.ChsText
import Rel.Lang.Test.Prelude
import Rel.Lang.Test.PreludeText
import Rel.Lang.Test.Fixpoints
import Rel.Lang.Test.AC
import Rel.Lang.Test.Kern2
import Rel.Lang.Test.Kern45
import Rel.Lang.Test.Kern45Text
import Rel.Lang.Test.Kern68
import Rel.Lang.Test.KernRows
import Rel.Lang.Test.Kern9
import Rel.Lang.Test.KernMap
import Rel.Lang.Test.FoldsLifted
import Rel.Lang.Test.ListsLifted
import Rel.Lang.Test.ArithLifted
import Rel.Lang.Test.ObjVars

/-! The Rel language on the blocks world of `doc/finished/rel-lang-design.md` §g, the program `Programs.blocks`; its
    front-end errors; the round trip of `rel_program`'s grammar on every operator of §b. Every program runs as its
    expansion (`rel_program`, `Expand`): its definitions `n.expanded`, its prints `n.prints`; a `check` or `test` that does not
    hold is an elaboration error; a front-end error is read off statements by `Expand.read`, which evaluates nothing.
    The tests are split by subject into `Rel/Lang/Test/*.lean`, so that the parts build in parallel. -/
