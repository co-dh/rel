module



public import Rel.Kernel.Scan



-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Verify.ScanOver` the Rel kernels reach; `Rel.Verify.ScanOver` imports it. -/


namespace Rel.Verify
open Rel Rel.Kernel Rel.Kernel.Scan






end Rel.Verify
