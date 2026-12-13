# REL-CANON-P handoff (base 77a61ac, head b59ad72)

## Done (b59ad72)
- Rel/Run/Canon.lean: `Tab.Canonical r` = rows strictly ascending by (key, val) in Obj.lt (decision U).
- Rel/RepMerge.lean: `Tab.Asc` removed (same statement); `canon_lt : R.canon = .ok U → R.WF → U.Canonical`;
  `Tab.canonical_iff` (List.Pairwise form); `Tab.Canonical.of_sublist` (strictly monotone row map g over a
  subsequence: inl, cons, where); `Tab.Canonical.of_keys` (strict keys, any value map: projection, pointwise ops);
  `zero_canonical`, `pack_canonical`, `Canonical.nodup`.
- Rel/RepBits.lean: `toList_eq_of_lt` takes Canonical hypotheses.

## Left
1. Per-op preservation instances: each op needs a row-level spec (`r'.toList <+ r.toList.map g`); today only
   pack_toList / pull_toList exist; Holds-level specs do not give the order.
2. TmGen tracking (Rel/Run/Lang/TmGen.lean): Bool walk like `Tm.hasCode` (478-498) marking subterms with a
   Canonical proof (asc, distinct, canon, comp, union, dom, ran, then preservation rows); `Expand.emit` (829-992)
   throws "<site>: input may hold duplicates; write distinct" like the noCode check; Tm.gen emits the …Of form.
   Soundness: invariant `t flagged → (t.gen η).runE K = .ok r → r.Canonical ∧ r.WF` in gen_sound.
3. Class-d sites to switch to …Of (master line numbers): Div.lean lam 82, ldiv 120, mem 44, rdiv; GenK.rdiv 224;
   Fix.lean nu 35, star 68, map 172; Merge.lean mergeDiff 55; SetOps sumsOn 156; List sumOn 157; Bits keepBits 182;
   Cata rootOf 498. Check which …Of soundness lemmas use canon_codes / canon_n_le / canon_val_foR (encoding facts
   a row predicate does not give).
4. Class-a sites the doc does not decide (stop-and-report): uncat/uncons/unsnoc (List.lean 114/89/101),
   GenK.val literal canon (39), compExpand/compBlocks beyond "≫ ends in asc+seen".
5. Doc gap: decision P lists "key unchanged" rows as preserving; that holds only for strict keys
   ((1,12),(1,15) under div 10 gives (1,1) twice).

## Numbers (base 77a61ac; canon/asc/seen/gather at 1e3; 1-thread hot 1e7 ms, 3 reps)
proj 14/30/30/198, 8666 6782 7222; where 51/144/144/584, 5510 5210 4942; notional 24/58/58/311, 5771 5582 5444;
bysym 133/289/287/1550, 25513 18761 17341; distinct 29/59/59/294, 3800 3788 3821; join 41/87/87/580, 14125 14311 14313.
b59ad72 changes no run code (a Prop and proofs), so the counts are unchanged by construction (not re-measured).
Scripts: /data/tmp/rel-canon-p/measure.sh <tag>, canon.sh.

## Where the canon calls come from (gdb bt, 1e3, base build; /data/tmp/rel-canon-p/bt-<q>.txt)
- proj (14): Tab.comp1 12, GenK.val 2.
- bysym (133): Tab.comp1 102, GenK.ofVals 10, Tab.lam 6, GenK.val 3, Tab.asc 4, GenK.elems 4, rowGens 4.
- So class-d sites (lam, …) are 6/133 and 0/14: switching them barely moves the counts; comp1's result canon
  (doc: ≫ ends in asc+seen) and literal / ofVals canons dominate.

## Advisor-agreed scope for TmGen
- Flag only nodes whose output is canon's answer (asc, distinct, canon, ≫, ∪, dom, ran) and of_sublist rows
  (inl, cons, where). Projection, outl, pointwise ops are blocked on the owner (doc gap above); of_keys is proved
  but not wired.
- Prove a standalone theorem "flagged t → gen output Canonical ∧ WF" by induction over flagged ctors; class-d cases
  of gen_sound cite it. REL-NPROD edits Tm.gen concurrently: keep hunks small.
- Gates run on b59ad72: pointfree 0 of 11, listban 0 of 8 (Rel.Run.Canon); builds RepMerge RepWFOps RepBits
  RepTreeMap RepPull green.
