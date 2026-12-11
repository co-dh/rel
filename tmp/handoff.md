# FIXM handoff

Done (branch worktree-agent-a36d1091a7b764110, merged master 01d2448):
- fee3f32: gen-lean/gen-lean-check emit one program at a time with REL_LEAN_EMIT (module only, no importer olean scan);
  LeanOut throws on a lean row absent from the env; theorem rows cite the constant thmTm read.
- 92deede: HomLit.elabText elaborates under open Rel Rel.Prog; SourceLean/ListFixLean regenerated.
- 7bfef8c: Cylinder.lean:128 and AllBy.lean:62 cite LTH2's callee names.
- db5d5bd: Hom.lean Row.pull; WumpusLean regenerated.
- Gates: make gen-lean-check rc=0 (42 programs); make gen-lean GEN_PROGS=Rel.Programs.ListFix rc=0; TestHom RelCompile
  WalkTest Cylinder AllBy built; axiom sweep 653 twin theorems, no sorryAx.

Left: rel_step swallows an unknown unfold ident under try (Rel/Core/Step.lean:74), proposed resolve-before-try.

## After 4807150
- 4670ca1-ish: LeanOut multi-program modules (FrameGroup emit); gen-lean-check rc=0.
- rel_step resolves its names (Rel/Core/Step.lean `rel_names`); lake build RelCore RelKernel RelRun Rel rc=0.
- Open: FrameLean printer gap (nulls, 132:42) before Frame/FrameGroup can join GEN_PROGS.
