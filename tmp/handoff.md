# GEN-RC1 handoff (checkpoint at 40 calls)
Done: reproduced defect 1 (rel_module `y ≫ perm°` -> prog.v1 : Decl) in Rel/Lang/TestRC1.lean (probe).
Cause so far: Elab.convTm throws on .fold (Elab.lean:2898); Lean prelude perm/ordered are folds; rel_program prelude has
theorem permConv (Source.lean:141) read by Elab.convs; #rel_compile drops theorems (RelCompile.decl .thmInfo => none),
and Lean prelude has no permConv. Build fails -> test ok -> walk (Expand.lean:1193) makes it a pair test: no run.
Left: decide fix for 1; defect 2 (nat literal); defect 3 (TestFusedM perf).
