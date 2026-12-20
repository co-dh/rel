# DEN-G2 handoff (in progress)

Branch worktree-agent-a69e2c342235fc27e, base 19a04ff (DEN-G).

## Done (uncommitted at call 41, committed after the build)
- Rel/Lang/RelCompile.lean planRun: a plan that needs keys moves from ds to the read's keyed list (built, not run),
  the unbounded object's path; an `output` of such a definition is an error naming the fix (write X.U).
  Baseline (/data/tmp/job/deng2-0.log): every red module died at TmGen.lean:1413 "internal: `x` needs keys".
- Probe running: REL_PLAN_DIFF=/data/tmp/densteps/g2-1.diff, job deng2-1 (log /data/tmp/job/deng2-1.log).

## Left
- Sources whose whole table a #guard reads: write X.U (Tardy.X, Knapsack.X, literals.lx, Detab B/C, ...).
- FixTree.leafV: build's object has PF.X 1 inside Obj.fix (the build side shifts a closed fix); reify's has PF.X 0.
- Plan rewrites (conv after plan, expand guards, star vs mu, comp association).
