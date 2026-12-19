# DEN-1b handoff (checkpoint)
done: merged ed415c4 (non-ff, base 8ba5976); base build of 110 #rel_compile modules green; survey s0 with -Dweak.rel_compile.src=true
  (/data/tmp/den1b/survey.sh, logs /data/tmp/den1b/s0): 8 modules clean (AtomLit, CompileObj, CompileObjErr, CompileRangeErr, FixCata,
  RoundTrip, AnyPull, Prefix).
left (by count): inline literals (~440), Lean lambdas (~316: nu/mu unfolded, > , fam), stepOn/ordRelDen/succOn/castDen/floatDen rows,
  comp_eq of top leaves mvars (~88), listRelator.map (proj head, ~69), have (~55), Core.Rel.inl/inr/junc.
anchors: Rel/Lang/RelCompile.lean namespace Compile.Reify (go, leaf, litOut, reifyDef, reifyAll); LitDen.relV_lits; Elab.litCol; Expand.valsE.
errors: idx-sql without --no-refresh triggers a lake build.
