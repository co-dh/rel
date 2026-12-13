# REL-CANON-SKIP handoff

## Done (this commit, one piece on aa646e7)
- Class b/c Run ops return `pure` (no canon): List cat/snoc/cons/zip, Struct cross/outl/outr/inl/inr/inlConv/inrConv(Band),
  Comp conv, Div nil, Power length/atIx, Alpha alpha, Cata alphaConv, Where positions. Proofs via `Except.ok.inj`.
- Program result not canonicalised (owner, 99bb06e): TmGen `app` and `ofRunE` unchanged from base; `ofRun_runE` keeps
  `r.runE {} = .ok t`.
- rdiv: `ldiv` of the converses (canon at ldiv's entry); GenK.rdiv canons both conv'd sides before bitsMax.
- intern: explicit canon of F° (first-row order = q sym append order); TestTable outputs unchanged.
- RepChecks Struct/TabComp/TabDiv compare b/c results after `>>= Tab.canon` (order is not part of their spec).
- Built green by name: the Run/Rep/RepChecks/Lang importers (job logs /data/tmp/job/rcs12.log, rcs13.log), Bench.FrameQuery,
  Bench.MuGrow.

## Left (owner decision P: no implicit canon anywhere, class-d sites take a Tab.Canonical proof or fail to elaborate)
Sites that still canon implicitly (index, master lines):
- Rel/Run/Div.lean: Tab.lam (82, entry canon before lamOf), Tab.ldiv (120 both sides), Tab.mem (44, its result), rdiv (via ldiv)
- Rel/Run/Lang/GenK.lean: GenK.rdiv (canon of both conv'd sides), GenK.val (39)
- Rel/Run/Fix.lean: Tab.nu (35), Tab.star (68), Tab.map (172) — μ step must prove canonical or write distinct
- Rel/Run/Merge.lean: Tab.mergeDiff (55)
- Rel/Run/SetOps.lean: Tab.union (42, class a), Tab.sumsOn (156); Rel/Run/List.lean: Tab.sumOn (157)
- Rel/Run/Bits.lean: Tab.keepBits (182); Rel/Run/Asc.lean: Tab.asc (39, explicit by name)
- Rel/Run/Cata.lean: Tab.rootOf (498)
- Rel/Run/Comp.lean: compExpand (64), compBlocks (150); Rel/Run/Canon.lean: dom (106), ran (103) (class a)
- Rel/Run/List.lean: uncat/uncons/unsnoc (114/89/101, class a)
- Rel/Run/Table.lean: intern's F° canon (explicit, order needed), Lang.Table.canon (577)
Needed mechanism: TmGen must carry, per subterm, whether a Tab.Canonical proof exists (from asc/distinct/canon or a
preservation theorem) and emit the …Of form, else throw "<site>: input may hold duplicates; write distinct". Not built.
Preservation theorems for projection/where/pointwise/inl/outl/cons are not proved: Tab.Canonical := ∃ U, U.canon = .ok r is
an equation on encoded columns, so it needs `canon` idempotent as a Lean value (kasc identity perm, kseen keeps all,
ValsB.gather at the identity returns the same Arr encoding); no such lemma exists (index: canon_* lemmas).

## Not run
- pointfree/listban gates (their `index` prerequisite builds whole libraries; run after merge with make index).
- axioms: Rel.Core untouched.
- Bench before/after with canon counts: not measured (baseline must be a build of aa646e7; master also differs in
  Rel/Run/Comp.lean, crate join kernel).
