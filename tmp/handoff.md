# DEN-G4 handoff

Branch worktree-agent-a30d052c4b32ebe2a, base 5f5c99c (DEN-G3).

## Findings (correct DEN-G3's handoff)
- Conv after plan (patch /data/tmp/deng4/conv-after-plan.patch, proof of the conv case still `sorry`): Blocks plan
  diff (/data/tmp/deng4/pd1.txt) is identical to g3-2 except prog.plan's `conv (rdiv …)`, where `prec` is now
  expanded. W, ζ, plan still fail; #guard 19 still false. It does not fix Blocks.
- Build has `Λ ≫ setify` under W's converse too (depth-60 dump /data/tmp/deng4/pd2.txt): setComp under conv is not
  what separates plan from build.
- Localised in beam (#eval of Tm.gen on subterms of prog.W.s.plan, Blocks/Compile.lean): W's third steps argument
  `conv R` is closed (dem false) and fails; R = ((ran(Q) ≫ ⟨𝟙, fam(…)(elems ∋)⟩) ≫ Λ(fam(…)(outl elems ∋) π₂)) ≫ setify.
  Its nodes that fail closed are the `call Rel.Prog.fam` nodes (build has the lifted body there, with uni), whose
  body has `⊤ id`, `dom id`, `⟨𝟙,𝟙⟩`: DEN-RX's class (family lift). R is also left-associated by compPlanL where
  build is right-associated; not yet separated from the fam cause.

## Left
- (1) WF preservation of planAt (needs convTm/convProj keep WF, expand's subst, setifyRow, topComp casts).
- (2) star row vs mu, (3) Λ(S) ≫ setify ≫ elems = Λ(S): not started.
- REL_PLAN_DIFF classification over all #rel_compile modules: not run.
