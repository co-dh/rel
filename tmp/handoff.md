# MONOSTACK handoff (WIP)
- Done: brief patch + MonoStack.lean applied; OddEvenJump fails at oej (nxt call).
- Cause: OddEvenJump.I has I.U := range 0 15, so RelCompile.decl reads it as ObjDef.range -> its own base "I";
  MonoStack.I has no universe -> alias of prelude base long. pmatch(.name MonoStack.I, OEJ.I) compares two bases.
- Anchors: Rel/Run/Lang/Elab.lean bind (~2420-2450), pmatch (~2372), mkDef (~2760); Expand.lean once/callDef (530-700),
  objInfo (34), read (1319). RelCompile.lean decl object case (~630-660), elabRelCompile (~1576).
- Baseline warnings (partial replay): /data/tmp/sd-port/monostack-baseline-warnings.txt
- Left: compiler fix, Phase 2 (NextGreater -> calc).
