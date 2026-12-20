# MONOSTACK handoff
Done (Phase 1): OddEvenJump calls MonoStack.nxt; regression test Rel/Lang/Test/MonoStackCall.lean; gates noreduce listban
pointfree axioms relcore green; AllPrograms builds, unguarded #rel_compile warnings identical to baseline (495 lines).
Cause: OddEvenJump.I has I.U := range 0 15 -> its own base "I"; MonoStack.I has no universe -> alias of prelude long;
MonoStack.push's body reads (· < ·) at I as <(I, I) = long.
Fix: Elab.seedAliases / objKey / St.objAt / Env.home; Expand.read marks homes, callDef seeds, walk makes a closed
definition typed at an alias generic.
Left (Phase 2, not started): NextGreater.lean -> calc, per the brief's table. Anchors: Rel/Lang/Laws/NextGreater.lean
(stackNext and its 7 private list lemmas, candLex, estLex, ascTransport, keyLt, iasc_* , succ_toInt, length_toInt);
MonoStack.nxtSpec currently cites stackNext; OddEvenJump.jumpNxt cites candLex/estLex/ascTransport.
