# LEAN-FLOAT handoff (v4.36 bump)
v4.36 retarget: toolchain is v4.36.0 (symlinked into /data/tmp/elan). Error table: /data/tmp/lfloat/v436-errors.md.
Single-file check: `ELAN_HOME=/data/tmp/elan CAP_MEM_MB=400000 /home/dh/.local/bin/cap lake env lean <file> > /data/tmp/lfloat/<n>.log 2>&1`
(needs the imports' oleans built first: `cap lake build <Mod>`; the seeded .lake has stale headers).
Green (merged from worktree-agent-af40c22c9d70d3a10): PreludeTails, PreludeDfn (zeroCol auto-param `by decide`,
`.atom .i64` clause in `Obj.inst`, DfnLaw `Gen.relVZero_rep`). PreludeOrd/PreludeThinL/PreludeHead carry the same
`zeroCol .i64` site edit, never built.
Delete this file in the final green commit.

## A2_6 / A6_TreeTip
- Check with `lake -d <wt> lean <file>` (not `lake env lean`: the extern `Rel.Kernel.Coc.encode` has no native impl
  there, abort 134). Log: /data/tmp/job/ata26.log.
- Every `inl/inr α ⦇h⦈ = inl/inr F(⦇h⦈) h` step citing `…Alg` fails in `Embed.lawInContext` (Embed.lean:711): the law
  matches the part, but `calcMatch step expected true` fails: step is `den (ρ.bind 2 du) (uni ≫ inl ≫ var 2)`, expected
  `den ρ (uni ≫ (inl ≫ α) ≫ hylo)`. denSimp leaves `(inl ≫ α) ≫ hylo` unbracketed: `comp_assoc` does not unify at
  reducible/instances transparency because α's source is `(PF.app F (fun _ => fix F)).El` and the comp's middle object
  `(Obj.one.sum (fix F)).El`; `PF.app` was not reducible.
- Fix in progress: `@[reducible]` on `Lang.PF.app` (Run/Core.lean:810). Fallout fixed: RepCata (5 `exact Prod.ext`/`rfl`
  tails now "No goals", removed). Still open: RepAlpha.lean 73:84 "No goals", 217:61 `subst` "invalid equality proof",
  334:12 `show` pattern. After that: A2_6 / A6_TreeTip unverified; then build all 30 users of `Rel.Lang.PF.app`.
