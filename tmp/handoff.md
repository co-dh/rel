# den-k handoff (K piece)

- done: 343e21a REL_DEN_GAPS measurement; 7e03d6d pins from real output, reify per definition in its own lift, red 0,
  count-0' = 257 gap names (280 module instances), /data/tmp/den-k/count-0'.md
- module set: /data/tmp/den-k/mods.txt (133); count = latest tsv per module (writer truncates per process)
- next: step 3 groups by size: order leaves (<= < >=, 82), list-length corefl (28), FixTree initial.alpha (24), zip (10),
  chess toKStar, then complement source edits (owner V). Kernel deep recursion (24) and reify heartbeat timeouts (14)
  are reported apart.
- tooling: cap reruns the whole command when perf exits non-zero after a failed build (denk-0 log has two builds).

# den-k-fix handoff

- done: reify reads graph (PF.initial F).alpha / graph F.alpha as Tm.alpha (PF.alphaDen_initial), (PF.relator F).map R
  as PF.map (PF.map_den_cast), a structure projection by reduceProj? (sumRelator.2), and a literal factor after its
  sibling; laws in Rel/Lang/Laws/Lambek.lean, reader in Rel/Lang/RelCompile.lean.
- count: 178 -> 135 gap names over the 133 modules (tsv /data/tmp/den-k-fix/v3, v4, v5); 43 closed, 0 new
  (FixTree 24, fixFold 10, TestLPlus 2, chess 7: r ρ q W B Pin M).
- re-pinned from real output: Quicksort flatten (now green), Chess, Bench.Chess (toKStar.1 read on, now "no lift to a
  family"), TestFrameQuery/TestFrameBench/Bench.FrameBench (heartbeat timeouts, isDefEq vs whnf text only).
