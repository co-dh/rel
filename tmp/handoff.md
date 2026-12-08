# LEAN-FLOAT-CYL handoff

Done: files moved back (Cylinder, CylinderList, WalkTest, DiagBranch, DiagCylLaws), AllPrograms imports re-added, attic/ deleted.
`≤` in `R` now `≤(N,N)` / `≤(ℕ,ℕ)` (Edit.lean form). Not heartbeats: Cylinder and CylinderList now fail with
`failed to synthesize LE (Obj.inst ... ?m.283 ...)` reported at the `rel_program` head (15:0 / 20:0).
Bisect (truncate Cylinder.lean after line N, build as Rel.Programs.CylTmp): everything to line 120 is green; the `fusion` calc
through step line 146 only gives "chain ends at ..., not at gen L(est(R))" (so all steps through 146 elaborate); adding the last
step `:= ≜ gen` (line 147, with or without leading `=`) gives the LE failure with an unresolved `?m` object. CylinderList has the
same error at 20:0 (last-step `≜ gen` also). Suspect: closing a chain whose last step is `≜` unfolding of a definition whose
objects are not filled (CALC-FIRST 707a139/a1c0f32 area in Rel/Run/Lang/Elab.lean).
Left: find why that final `≜ gen` step leaves `?m`; then measure heartbeats of fusion (never reached).
