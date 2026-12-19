# MODULE-ALL handoff (part 3)

## Done
- RelAttr.declsIn: imported module order from `declOrderExt` (exported (name, written) list, source order of the
  declarations with a range, then generated ones); a name with no record is an error naming it. Prelude.Lean.Compile
  green.
- Theorem tests read `wasOriginallyTheorem` (a module exports a theorem as an axiom): RelAttr (7 sites),
  RelCompile decl/convs/leafLaws, Embed fold. TestRelAttr (7) message is the old one.

## Left
- Full module build (/data/tmp/mx/mods.txt, log /data/tmp/job/ma10.log), item 3 report, two measurements.
