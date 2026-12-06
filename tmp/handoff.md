# LEAN-FLOAT handoff
Done: toolchain bumped to v4.33.0 (installed at /data/tmp/elan; use ELAN_HOME=/data/tmp/elan, CAP_MEM_MB=64000).
Fixed: Rel/Core/Fix.lean:104, Cast.lean meta import, Encoding.lean:869 (try dsimp, unverified).
Still failing in Rel/Kernel/Cast.lean (`cap lake build Rel.Kernel.Cast`, log /data/tmp/job/<job>.log):
- NumFmt.exact_eq_impl, the two `<;> omega` lines (~119, ~123): after `try simp` goals mix Nat `2^b ≤ 2^b'` and Int
  `↑2^b` and `decide (1 - ↑2^(b'-1) ≤ 0) = true`; hyps P/Q/R/W are Nat, PI/RI/WI Int casts. `grind` fallback also fails.
- word_ne_nul ~307: `obtain ⟨-, rfl⟩ := Option.ite_none_right_eq_some.1 hy.symm` still gives "Dependent elimination
  failed: some y = Decidable.rec ... instDecidableAnd"; use `split at hy`/`simp at hy` to expose `y = u8.ofNum k`.
Not started: the monotonicity theorem (Rel/KernelSpec). Needs (i) unpack/pack round trip incl. overflow to inf,
(ii) round-to-nearest-even monotone in the exact value m*2^e (Round.lean roundWithAccuracy / shiftToTargetExponent),
(iii) canonical-form `compare` (exponent then mantissa) = numeric order. Core has no lemmas. Mul is monotone only on
nonnegatives and excludes 0*inf = NaN; add excludes inf + -inf = NaN.
