# REL-NAT-FOLD-3 handoff (worktree agent-a2b4ea769953f2e67)

## Done (committed)
- 7e7168f (Rust): crate/src/key.rs SK_U64=9, SK_KEY=SK_KINDS_N=10; kwin.rs ends/key_ends/range read an SK_U64 block
  unsigned (key_ends = None when a block's signed metadata straddles 2^63 -> sort.rs asc_blk walks the words,
  ascending_enc refutes from metadata only when both ends are Some); asc.rs order(13) = (8,false,false), keyed carries
  the key kind; test u64_order_spans_the_sign_bit. cargo test --release: 139 pass; sh crate/build.sh syms rc=0.
- ee3a78d (Lean): Scan.Kind | u64 (width 8); Sort.orderKind .nat = some .u64; Asc.ascLayout .u64 = (8,false,false);
  Run/Core ascOrd_some/atomKey_inj take only t ≠ .general; RepSums nat refutation removed; ObjOrder case nat;
  AscTest nat #guard/decide pair (words across 2^63). Built green: 32 modules incl. AscTest + 6 test modules.
- Gates pointfree/listban/axioms NOT run yet (Makefile axioms:124, listban:202, pointfree:207; the last two depend on
  `index`: run lean-refactor -C <W> index then the gate commands directly).

## Coordinator decision (c), not yet implemented: unsigned writer for nat
- Nullable block: base = umin − 1 mod 2^64; the forbidden word of a nullable nat column is 2^64−1 (not 2^63);
  Enc.NoMin generalises to "the word whose residual is 0 under base = min−1"; the writer errors naming the row.
- Writer is type-blind today: qlean_coc_encode(width,x,nul,step) (crate/src/ffi/coc.rs:33), qlean_k_nomin (coc.rs:49),
  enc.rs encode_meta_blk:61, for_meta:110, nul_meta:136 (k == i64::MIN), nul_pack:155, encode ~396-400;
  Sink::no_min ffi.rs:460, answer_nul ffi.rs:421; writers of nat-capable columns: scan.rs 1218/1364-1370 (kscan),
  ffi/csv.rs:49, coc.rs no_min:164. Lean: Coc.blockOf (Coc.lean:32; 35 uses: KernelSpec.Encoding 11, KernelSpec.Scan 22),
  Coc.nulBlock (16 uses, Encoding 13), Enc.NoMin (Scatter:81; 18 uses).
- Plan: unsigned min/max = signed min/max of v ^ 2^63, flipped back (residuals, width, packRes unchanged; only base,
  maxv, check bsum). Add a signed/unsigned parameter with the signed default so the 35 blockOf uses build unchanged
  (build Encoding + KernelSpec.Scan first). The banned null word does NOT carry through the flip (flip maps i64::MIN
  to nat 0): nul_meta/nul_pack/nulBlock/Enc.NoMin/qlean_k_nomin take the banned word explicitly. Update the @[extern]
  arities and CocTest/NoMinTest pairs; NoMinTest: nullable nat rejects 2^64−1, accepts 2^63.
- Keep kwin::key_ends' straddle check: correct for both metadata forms and needed until every writer is threaded.

## Left (unchanged from brief)
2. Run: Env.foldOver field Elab.lean:984; uses Elab 2186-2187 (fixSource), 2224-2229 (.fold), 2713-2714
   (declaredSource), Expand 1170; alphaView Elab:2051 returns [0, succ] for Obj.nat; GenK counted loop for
   foldN/foldNP modelled on GenK.foldI (GenK.lean:323) via Tab.foldRounds (Run/Fix.lean:78); proofs beside
   GenK.foldI_sound (GenKFold.lean:366), foldI_wf (GenSound.lean:629); never GenK.hylo.
3. Grammar token ⦈ₚ, Source.lean take/drop rows, REL_CALC_EMIT regen.
4. Long n cast to nat (Kernel/Cast castOK .i64 .nat); negative-n callers rewritten (Edit, Frame, FrameGroup, ListFix,
   frame tests, TestFrameUnbounded, Test/TakeDrop, PreludeTakeDrop); delete frame Take(-k).
