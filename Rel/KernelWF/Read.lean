module

public import Rel.Kernel.Dep.Monadic
public import Rel.Kernel.Scan
public import Rel.Kernel.Structural
public import Rel.KernelSpec.Alp
public import Rel.KernelSpec.AlpConcat
public import Rel.KernelSpec.Chain
public import Rel.KernelSpec.Elementwise
public import Rel.KernelSpec.Encoding
public import Rel.KernelSpec.EwEnc
public import Rel.KernelSpec.Gather
public import Rel.KernelSpec.Grade
public import Rel.KernelSpec.Group
public import Rel.KernelSpec.Ids
public import Rel.KernelSpec.ScanOver
public import Rel.KernelSpec.Search
public import Rel.KernelSpec.Structural
public import Rel.KernelSpec.SymFind
public import Rel.ObjOrder
public import Rel.Run.Core
public import Rel.Rep

@[expose] public section

/-! Read lemmas of the run path's own definitions (`Enc.get`, `Enc.raw`, `ValsB.row`, the foR block layout, the
    symbol id widths), kept from the deleted `Rel.KernelWF.*` modules whose other contents were about the old layer.
    Each section names the module it came from. -/

-- from Rel.KernelWF.AppendFoR
namespace Rel.KernelWF

open Tab Rel.Kernel Rel












end Rel.KernelWF

-- from Rel.Run.KernelWF.Raze
-- the lane widths an id pack may have: one home for the disjunction every lane hypothesis states
notation "laneOK(" w ")" => (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)

namespace Rel.KernelWF

open Rel.Kernel Rel



end Rel.KernelWF

-- from Rel.KernelWF.Driver

namespace Rel.Kernel
open Column




end Rel.Kernel

-- from Rel.KernelWF.Lane
namespace Rel.Alg

open Tab Rel.Kernel Rel


end Rel.Alg

-- from Rel.KernelWF.RazeSpec

namespace Rel.KernelWF

open Tab Rel.Kernel Rel.Dep Rel Rel.Alg





end Rel.KernelWF

-- from Rel.KernelWF.RazeSym

namespace Rel.KernelWF

open Tab Rel.Kernel Rel.Dep Rel Rel.Alg

end Rel.KernelWF

-- from Rel.KernelWF.RazeRowN
namespace Rel.KernelWF

open Tab Rel.Kernel Rel.Dep Rel Rel.Alg Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc



end Rel.KernelWF

-- from Rel.KernelWF.RazeRowRec
namespace Rel.KernelWF

open Tab Rel.Kernel Rel.Dep Rel Rel.Alg Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc


end Rel.KernelWF

-- from Rel.KernelWF.PickSpec

namespace Rel.KernelWF

open Tab Rel.Kernel Rel.Verify






end Rel.KernelWF

namespace Rel.Alg

open Tab Rel.Kernel Rel




end Rel.Alg

-- from Rel.KernelWF.RowsSpec
namespace Rel.Alg

open Tab Rel.Kernel Rel.Verify Rel


end Rel.Alg

-- from Rel.KernelWF.PickRow

namespace Rel.Alg

open Tab Rel.Kernel Rel.Verify Rel




end Rel.Alg

-- from Rel.KernelWF.CodesSpec

namespace Rel.Alg

open Tab Rel.Dep Rel.Kernel Rel.Verify Rel







end Rel.Alg

-- from Rel.KernelWF.CodesSym

namespace Rel.Alg

open Tab Rel.Dep Rel.Kernel Rel.Verify Rel


end Rel.Alg

-- from Rel.KernelWF.CodesProd
namespace Rel.Alg

open Tab Rel.Dep Rel.Kernel Rel.Verify Rel


end Rel.Alg

-- from Rel.KernelWF.AscSpec

namespace Rel.Alg

open Tab Rel.Dep Rel.Kernel Rel.Verify Rel Rel.KernelWF





/-- **`¬ Obj.lt` is antisymmetric where `Obj.key` is injective**: neither below the other means equal keys
    (`lt_trichotomy`), so equal elements. `Ordered` alone does not give it: every general atom keys as `[]`. -/
theorem _root_.Rel.Obj.eq_of_not_lt (A : Obj) (hA : ∀ x y : A.El, A.key x = A.key y → x = y) {x y : A.El}
    (h1 : ¬ A.lt x y) (h2 : ¬ A.lt y x) : x = y :=
  hA x y (((A.lt_trichotomy x y).resolve_left h1).resolve_right h2)

end Rel.Alg

-- from Rel.KernelWF.CrossSpec
namespace Rel.KernelWF

open Tab Rel.Kernel Rel Rel.Alg


end Rel.KernelWF

-- from Rel.KernelWF.JoinContent
namespace Rel.Alg

open Tab Rel.Kernel Rel.Verify Rel


end Rel.Alg

-- from Rel.KernelWF.RunSpec
namespace Rel.Alg

open Tab Rel.Kernel Rel.Verify Rel Rel.KernelWF



end Rel.Alg
