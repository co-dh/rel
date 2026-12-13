# REL-NAT-FOLD-5 handoff

## Done
- 8d75c83 step 0: an unflagged block's sum counts every row. Lean `Coc.blockOf` (Rel/Kernel/Coc.lean ~33) sums all keys;
  `Coc.sumNul` is only the trailer word now. `blockOf_chain` (Rel/KernelSpec/Scan.lean ~1345) lost its
  `s.lo ≠ minValue` and no-null-word hypotheses (no callers). CocTest natPair: bsum 0xffffffffffffffff (decide+guard).
  Rust: encode_meta_blk sums all (enc.rs ~76), konst_meta v*nb, shiftable/scale/kscan sum summary drop MIN guards;
  scan.rs `span`'s `end` filter at i64::MIN KEPT (span_bounds_every_word fails without it: op 3 acc k=-1 at lo=MIN).
- Verified: lake build CocTest OwnTest TestTable ScatterTest ScanTest TestNullband AscTest BitRowsTest NoMinTest
  KernelSpec.Scan/Encoding/Alp green; cargo test --release 141 ok; build.sh syms ok.
- Not fixed: a column already on disk whose unflagged block held the type's minimum carries the old (skipping) bsum;
  the trailer word is unchanged, so readers cannot tell it apart.

## In progress (checkpoint at call 40)
- Order lemmas being tested in /data/tmp/rel-nat-fold/T.lean (rank c k := (k - c).toUInt64.toNat, ordBot u, rank_sub,
  rank_min, rank_neg_one, rank_pos, rank_pred, foldl_pick (generic argmin/argmax fold), least_pick/most_pick (from
  ordBot u), least_pick_z/most_pick_z (from z, keys ≠ z)). Next: paste into Encoding.lean after sub_toNat (~406) and
  restate blockOf_bounds/planBlock_bounds/plain/nul/byte/foROpt_encode with explicit (u) (z) args.

## Left: step 1b (nat writers u=true, z=2^64-1)
- Plan for the proofs (one mechanism for both orders): with z = if u then -1 else minValue, the u-order on keys is the
  order of d(k) = (k - z).toUInt64.toNat for every key ≠ z (signed: k.toInt + 2^63; unsigned: k+1 mod 2^64), and for a
  plain block the order of (k - (z+1)).toUInt64.toNat on all keys. A flagged block's base = mn - 1 has d = d(mn) - 1 and
  residual (k - base).toUInt64.toNat = d(k) - d(base). Restate blockOf_bounds / planBlock_bounds / planBlock_nul /
  foROpt_encode (Encoding.lean 465, 613, 672, 777) over d instead of toInt, with a hypothesis tying z to u.
- Then: wordsFoR/wordsOpt take the atom type (Scatter.lean 66-78), Enc.NoMin by atom type (Scatter.lean 80: raw .nat and
  2^64-1), blockMinOk/knoMin with d=(base-z) (NoMin.lean 17), knoMin_sound, wordsOpt_ok / wordsFoR_noMin / kscan_noMin
  (Closure.lean 572, 1079, 1092), Opt.noMin users (Run/Core 118, 1327; Run/Cols 144; Run/Gather 136; RepCanon 914),
  csv nat writer, crate/src/scan.rs ~1107 `no_min && base*mul+d == i64::MIN` → o.z, kwin::key_ends.
- 2-4: unchanged from REL-NAT-FOLD-4's handoff (Elab.lean:984/2051, GenK.lean:323, Run/Fix.lean:78; grammar; castOK).
