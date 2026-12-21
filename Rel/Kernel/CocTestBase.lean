
import Rel.Kernel.TestKit import Rel.Kernel.Need @[expose] public section

/-! The `foR` column accessor the `CocTest*` files share. -/

namespace Rel.Kernel.CocTest
open Enc TestKit

/-- A `foR` column's two fields, metadata and pack; empty for `pos`, which no `Coc.encode` answers. -/
def mp : Enc → ByteArray × ByteArray
  | .foR m p => (m, p)
  | _ => (.empty, .empty)

end Rel.Kernel.CocTest
