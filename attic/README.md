# attic

Modules taken out of the build on the Lean v4.36.0 bump (item LEAN-FLOAT-CYL): `Cylinder.lean` and `CylinderList.lean`
(from `Rel/Programs/`), `WalkTest.lean` (from `Rel/Diag/`), `DiagBranch.lean` and `DiagCylLaws.lean` (from `test/`).
`fusion` in `Cylinder.lean` passes only at 1M heartbeats on v4.36 (200k on v4.28); `maxHeartbeats` may not be raised.
Move each file back to its old path once LEAN-FLOAT-CYL has fixed the cause, and re-add the two imports to
`Rel/Lang/AllPrograms.lean`.
