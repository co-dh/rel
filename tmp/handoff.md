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

## Step 1b(a) DONE (commit after 4996502)
- `Rel/KernelSpec/Encoding.lean`: `rank c k`, `ordBot u`, `rank_sub`, `rank_min`, `rank_neg_one`, `foldl_pick`,
  `least_pick`/`most_pick`, `least_pick_z`/`most_pick_z`, `rank_pos`, `rank_pred` (before `eq_of_sub_zero`).
- `blockOf_bounds`, `planBlock_bounds/plain/nul/byte`, `foROpt_encode`, `nulAt_encodeAt` take `(u z)`;
  `frame_add_residual` takes the Nat divisibility of `(k - f).toUInt64.toNat`; `foROpt_encode`'s `hdvd` is on ranks.
- Signed callers pass `false Int64.minValue` (Closure 98/122/857, Ids 76, Alp 37/54/89, `foRBits_encode`).
- Built green: Encoding, Closure, Ids, Alp, Scan, Raw, BitRows, EwEnc (job natf5-2, natf5-3).

## Step 1b(b) LEFT: every writer of a nullable column takes its atom type's (u, z)
The forbidden word is per atom type, so `Enc.NoMin` and every writer that re-encodes a nullable column must know `t`.
- One source: `QAtomicType` (Rel/Kernel/Value.lean:24) gets the order (`nat` unsigned, z = -1; else signed, z = minValue).
- `Enc.NoMin` (Scatter.lean:80) gains `t`: raw word ≠ z.toUInt64. Users: Run/Core 107-122 (`Opt`), 1330; Run/Cols 146;
  Run/Gather 138; RepCanon 784/883/915/921; Db/Csv 583/600; KernelSpec/NoMin 46; Closure 1083/1096.
- `wordsFoR`/`wordsOpt` (Scatter 66/72) take `(u, z)` and pass them to `Coc.encode` (already has `u z`, Coc.lean:209).
  Lean writers with a `nul`: Kernel/Asc 168-169, Db/Csv 571-572, Kernel/Gather 62-63, Kernel/Scan 192-198,
  Scatter 89/117, Run/Core 200/230, Run/Gather 78-84. Proofs: Closure (wordsOpt_ok 572, wordsFoR_noMin 1079,
  kscan_noMin 1092, call 98 now `false Int64.minValue rfl`), KernelSpec/Asc, KGather, Scatter, RepCanon, RepCols, RepCast.
- `knoMin`/`blockMinOk` (Kernel/NoMin.lean:17-33, extern `qlean_k_nomin`, crate/src/coc.rs:164): rank form from z
  (block range strictly inside the order, z excluded) so one formula covers both; `knoMin_sound` KernelSpec/NoMin.lean:46.
- `Opt.ofEnc` fallback (Run/Gather.lean:364, `minRowError` 345): the exact pass is `kscan .min` signed; for `nat`
  the forbidden word is the unsigned max, so the pass must test z (e.g. `eq z` + any), not the min total.
- Rust: `Sink::order` exists (ffi.rs:463) but no caller sets it: scan.rs:1216 (kscan sink, t known in qlean_k_scan),
  ffi/csv.rs:49, ffi.rs:383 (`move_blk` SIGNED), asc/gather/scatter writers; the share-shift check scan.rs ~1107.
- Tests: decide/#guard pairs: nullable nat 2^63 round trip; nat 2^64-1 errors naming the row; `knoMin` false on a nat
  block reaching 2^64-1.

### 1b(b) further items (advisor review)
- Also to the rank form: `blockOf_chain` (KernelSpec/Scan.lean:1345) and `chainSpan` (Kernel/Op.lean:278) unsigned;
  then `toInt_min`/`foldl_min_le`/`le_foldl_max` (Encoding 378/386/396) may lose their last users: delete if so.
- `nulBlock_sum` (Encoding 1182) is still at nulBlock's defaults (`hm : ≠ Int64.minValue`): restate over (u, z).
- Split (b1) no behaviour change: one `Bool` per atom type, z derived (`if u then -1 else minValue`, so `hz` is rfl),
  answering false for all; NoMin/wordsFoR/wordsOpt/knoMin read it; no proof unfolds it. Build also every .lean of
  `git diff --name-only master...HEAD` (the index is master's). (b2): flip nat, Rust `Sink::order` callers,
  `qlean_k_nomin` ABI, scan.rs ~1107, `move_blk` SIGNED, tests.
- knoMin rank form: flagged `1 ≤ rank z base + step·d` and `rank z base + step·(2^w-1) < 2^64`; a nat block with min 0
  has base = z (rank 0) and must pass: no `base ≠ z` guard. Rust: `base.wrapping_sub(z) as u64`, sums in u128.
- Opt.ofEnc: check whether kscan at s = .nat orders .max unsigned (Coc.most u); if so the exact pass is the .max total = z.
  `minRowError` hard-codes 2^63 twice (colConst, the .eq post-op).
- One #guard per re-encoding extern (gather, asc, scatter, kscan stream/map, csv): a nullable nat column holding 2^63
  moved by it still reads back non-null; without these a writer left on Order::SIGNED passes every test.
