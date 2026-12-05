# RUNONLY S19/S20 handoff (agent-a9a87189cb84fde13, base 72b5df3)

Done: orientation only, no edits yet.

Order (advisor): S20 first (own commit), then S19.

S20 plan:
- Rel/Run/Arith.lean:155-168 `Tab.fillNulCol`: generalise to `{t} (x : Opt t n) : Except String (Arr t n)`, kscans at
  `t t`, fill constant `if t.width = some 8 then nulWord else 0` (raw at narrow t is zero-extended, so 0 is <= every
  word; at width 8 nulWord is i64 min). Keep Rel/RepCast.lean:313 `fillNulCol_row` green (t = .i64 instance).
- Rel/Run/ValEq.lean: import Rel.Run.Arith; `Arr.eqK x y := (zeroK (colArr .ne n x.enc y.enc .u1 t (hF := .inl rfl))).1`;
  Opt: nulMask eqK first, then eqK of fillNulCol; ColB by o. Delete encEq_refl/encEq_sound and @[run_legacy].
- Rel/Run/Lang/Expand.lean:1351 valsEq, 1373 Tm.fieldsEq, 1395 Tm.diffAt -> Except; callers Expand 1405 #guard,
  1465 Registry.call?, Rel/Run/Lang/TmGen.lean:918, Rel/Lang/GenSoundTest.lean:104.

S19 plan: see summary in transcript (Enc words def in Core beside Arr.rowsImpl 996; Gen.atom over words; lemma
Gen.atom_get in DfnLaw; restate RepAtomBound, MssFused, MssEst, Party*, Prelude*, Laws/Map rows_decide; new pins via #eval).
