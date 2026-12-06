# LEAN-FLOAT handoff (v4.33 bump, Prelude modules)
v4.36 retarget: toolchain is v4.36.0 (symlinked into /data/tmp/elan). Fixed on v4.36: KernelSpec.Closure (name
foldlM_row's `F`), Run.Core (`simp [← UInt64.toBitVec_inj]` for Int64 literal ≠ 2^63; `decide` hits maxRecDepth,
`decide +kernel` OOMs), OwnTest/AxiomsTest expected texts. Error table: /data/tmp/lfloat/v436-errors.md.
Single-file check: `ELAN_HOME=/data/tmp/elan CAP_MEM_MB=400000 /home/dh/.local/bin/cap lake env lean <file> > /data/tmp/lfloat/<n>.log 2>&1`
(needs the imports' oleans built first: `cap lake build <Mod>`; the seeded .lake has stale headers).
Green: GenSound, Programs/Prelude, PreludePrefix, Suffix, Setify, Inits (needed `; exact Iff.rfl` after the erw),
Concat, Loop, Takewhile, Filter.
Recipe applied: `rw [dif_pos ⟨rfl, rfl⟩]` -> `erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]`.
Still failing: PreludeTails, PreludeDfn, then Programs.Aop.A6_TreeTip, Programs.Aop.A2_6, Lang.Laws.AopA6_3.
Common cause (diagnosis): `zeroCol .i64 rfl` proof is `@rfl Bool isSome` expected `isSome = true`: ill-typed at implicit
transparency, "Note: The target expression is not type-correct under the `implicit` transparency level". I changed
`Gen.atom_zero` (DfnLaw.lean:96) and Tails' hu to `(by decide)` (DfnLaw builds); Tails still fails, so the cause is not
only that.
- PreludeTails.lean:112:8 `rw [hu]`: pattern `Rep.rep (Gen.relV … (zeroCol .i64 ⋯, true) (zeroCol .i64 ⋯, true)).fst`
  not found; the goal holds `den ρ (cast ⋯ (val (Gen.relV …).fst))` (a `Tm.val` under `cast`, not unfolded to `Rep.rep`;
  `simp only [cast_eq, Tm.den]` before it: "simp made no progress"). Need a lemma/cast step turning `den ρ (cast h
  (val X))` into `Rep.rep X`.
- PreludeDfn.lean:290:101 and 291:81 `rw [zeroCol_row]` "pattern ValsB.row (zeroCol ?m ?h) ?i" not found in
  `ValsB.row (zeroCol .i64 ⋯, true).fst i = 0` (the `.fst` of the pair blocks it; same implicit-transparency note);
  335:6 and 356:6 `rw [foldDen_start] at hl ⊢` "Did not find an occurrence of the pattern" (goal has
  `Tm.lengthDef`/`Tm.sumDef` den terms with `cast`).
Delete this file in the final green commit.

## A2_6 / A6_TreeTip (agent at*, checkpoint)
- Check with `lake -d <wt> lean <file>` (not `lake env lean`: the extern `Rel.Kernel.Coc.encode` has no native impl
  there, abort 134). Log: /data/tmp/job/ata26.log.
- Every `inl/inr α ⦇h⦈ = inl/inr F(⦇h⦈) h` step citing `…Alg` fails in `Embed.lawInContext` (Embed.lean:711): the law
  matches the part, but `calcMatch step expected true` fails: step is `den (ρ.bind 2 du) (uni ≫ inl ≫ var 2)`, expected
  `den ρ (uni ≫ (inl ≫ α) ≫ hylo)`. Diagnosing which denSimp rule stops (temporary DEBUGA/DEBUGB text at Embed:712).
