This repository is the Rel language: a relation-algebra programming language, its Lean model and proofs, and the Rust
kernels its programs run on. It was split out of freyd's `leetq/` and qlean's `QLean/RelPart` + `rust/relk`; `doc/`
holds the design history.

## Layout
- `Rel/Core/` — the concrete allegory core: `Rel α β` a predicate on pairs, its operators, `mu`/`nu`. Toolchain and Mathlib only.
- `Rel/Kernel/` — each kernel as one `@[extern "qlean_…"] def` whose body is its specification (`Scan`, `Scatter`,
  `Gather`, `Asc`, `Seen`, `BitRows`, `Coc`, `Db/ObjectFile` = the exports in `crate/RELK.txt`); `Column`, `QAtom`;
  the plain Lean the run path reads (`Op`, `Need`, `Db/Own`, `Dep/*`, `Eval/Val`, …); `RunOnly`, the run-only linter.
  `Rel/KernelSpec/` — their lemmas.
- `Rel/Run/` — what `rel_program` runs at elaboration time: the expander, `Tm.gen` (`Lang/TmGen.lean`) and the code it
  emits (`GenK.*`). A program definition's value is `Except String (Tab A B)`. It calls only `@[extern]` kernels:
  `Arr.get`, `Opt.get` and `Arr.toList` are noncomputable specs, and the run-time read is `Arr.read`.
- `Rel/` (the rest) — `Rep*` laws and checks, `KernelWF/Read`, `HyloSpec`, `Lang` (denotation),
  `Programs` (the `.rel` programs), tests.
- `crate/` — the Rust crate `relk`.
- Lake libraries: `RelCore`, `RelKernel` (precompiled; `*Test*` modules excluded so a test edit relinks nothing),
  `RelRun` (precompiled), `Rel` (the rest, read from the directory), `RelGate` (`test/TestCompile.lean`, built by
  `make compile-diff`), `RelBench` (`Bench/`, built by `make bench`). `extern_lib relk` runs `crate/build.sh`.

## What RelRep is
- A relation is a pair of typed arrays of one length, `Rel k v = {n, key : Arr k n, val : Arr v n}`; an `Arr` is a
  `Column` of one `QAtomicType` (`general` only a type-variable placeholder, no boxed column).
- `Arr` is the implementation, `List` is for proofs only (a statement or a `#guard`: `toList`, `El`, `get`) — because
  Lean has the lemmas for `List`, not arrays; the run path reads an element with `Arr.read`, never `get`. `Obj.arr` is
  a cell holding an array (`lo`, `hi` into a flat payload), not `List`.
- The algebra: `≫`, `°`, `∩`, `∪`, `⊑`, `𝟘`, `⊤`, `𝟙`, left/right/symmetric division, `Λ`, `∋`, `⟨R,S⟩`, product,
  `[R,S]`, fold `⦇e,f⦈`, hylo, functors `F(R)`, (lax) natural transformations (`∋`, `est`, `front`), maps on positions,
  and `where` (q's: positions numbered in position order, the one place row order enters; not `Enc.enum`).
- In Lean, `Rel.Core` spells them as Mathlib does: `⊑ ∩ ∪ 𝟘 ≫ °` are `≤ ⊓ ⊔ ⊥ ∘r flip`, and `𝟙 α` is `@Eq α`.
  `.rel` text and `doc/` keep the notation above, because Mathlib's lemmas then apply with no bridge.

## Null (`doc/null-zero.zh.typ`)
- `1+t` is a band column `Opt t n`: null = residual 0 in a flagged foR block whose base is min−1 (every value ≥ 1); no
  bitmap, no decoded copy. Null test: flag ∧ residual 0, only in `Column.foRNul` and `Coc.nulBlock`.
- foR blocks are (min, width) only, no patches. A nullable column never holds a non-null word 2^63 (`Enc.NoMin`): a
  writer meeting one returns an error naming the row, never a silent null.
- As q: pointwise ops propagate null (`1+0N = 0N`; a two-column op or div masks with `[r≠0]`); folds skip it
  (`sum ≜ inr° ≫ ⦇0,+⦈`, kernel `base·k + Σr` tied by a theorem); `max(0N,5) = 5`, `min(0N,5) = 0N`; concat is one
  `kscan .first` stream.

## Goal
- A program is a composition of a few executable Rel primitives and runs as written; kdb/q semantics no Rel program
  uses are removed, not re-implemented.
- Only the primitives are kernels: `scan`, `scatter`, with `gather`, `asc`, `seen` as optimisations; a fused kernel is
  an optimisation tied to its pattern by a theorem.
- Compute on compression (memory IO is the limit); no serialization (in-memory = on-disk, loading is an mmap).

## Rules
- **A program and its proof go together** — a `rel_program` does not elaborate unless its checks, its spec and the
  soundness of its emitted code are kernel-checked, because code written ahead of its proof is an unchecked claim the
  later proof has to fit.
- **`doc/rel-architecture.zh.typ` is THE design; read it before any design question, dispatch or new operator** (§0
  runtime types, §1 `Tm` groups, §4 operation → kernel table, §7 prelude) — where code differs, say so and ask, because
  a second design invented beside it has been rejected each time.
- **An agent never edits a design rule in `doc/*.typ` or `PLAN.md`; it stops and reports the conflict instead; the main
  thread diffs `doc/` and `PLAN.md` of every branch before merging, and a change that loosens a rule needs his approval** —
  because an agent that hits a hard step rewrites the rule to match what it built (3f55333 turned "the generated theorem
  carries the calc" into "borrow X.rel"), and a green build then hides the design change.
- **Write `doc/` notes in Chinese as `.zh.typ` styled after the architecture doc, compiled to PDF** — because he reads
  them in Chinese; code, identifiers, comments and commits stay English.
- **Notation follows freyd's** — `R ≫ S` is first `R` then `S`; operators take parentheses (`F(R)`); a named converse
  goes by its name (`≥`, not `≤°`), because one notation across the projects needs no translation.
- **Everything is a relation** — a prim row or definition takes and returns relations (`asc(P) : ℕ ⟶ α`), never a
  function on list cells (`[B] ⟶ [ℕ]`), because every law composes relations and a list row needs a second row back.
- **Name a row by the q function it computes** (`iasc` the grade, `asc` the sort, `distinct`, `group`) — because a
  reader who knows q then knows the result.
- **Write a spec as a composition of relations, point-free (no `∃` in a body)** — because a pointwise body hides the
  composition the laws are about.
- **A `rel_program` row is a calc chain whose every step `rel_step`s one law, as `doc/rel-lean-subset.zh.typ` defines;
  never a tactic script (`rintro`/`obtain`/`simp_all`/`funext`); a missing law is its own point-free lemma in the
  nearest Laws module** — because a tactic script hides the composition the laws are about and the subset cannot check
  it; every brief that writes or proves a row says so and names the doc.
- **Organise the laws by the category-theory structure they belong to, on Mathlib's: the category and the locally
  ordered bicategory of relations (`Rel/Core/Cat.lean`, Mathlib's `Bicategory.Strict`: `id_comp`, `comp_id`, `assoc`,
  whiskering), then the allegory (`°`, `⊓`, modular law), the division and the power allegory, one section each; never a
  law placed where one program first needed it, nor a law that only combines two others (`idComm`)** — because a
  reader finds a law by the structure it belongs to, and Mathlib's structures bring their names and lemmas free.
- **Bundle the laws of a construction into the (bi)categorical or allegorical structure it is an instance of, never
  scattered theorems: a relator is a `Relator` instance whose fields are its laws (`P`'s `pComp` `pMono` `pConv` are
  `map_comp` `map_mono` `map_recip`), a functor a Mathlib functor, a lax transformation an `OplaxTrans`; where the
  structure is missing, define it once and make the construction an instance** — because every law and proof stated on
  the structure then serves each instance free, where loose theorems are restated per construction and drift.
- **Write a recursion as a plain fold `⦇e, S⦈`; `loop`/`foldI` only when the step must read an input value no constant
  seed carries (`merge`), with the reason beside it** — because the fold has the laws (`foldUP`, fusion) and `loop`
  must be unfolded by every proof; an input-dependent seed is usually a `nil` seed plus an empty-accumulator branch.
- **`Rel.Core` rests on Lean's standard axioms `{propext, Quot.sound, Classical.choice}` only** — the core implements set
  relations (Mathlib's `SetRel`), not every allegory, so classical proofs are fine; a `sorryAx` or user `axiom` is not.
- **No `sorry`, `native_decide`, `!` indexing, raised `maxHeartbeats` or new `panic!`** — the gate refuses them;
  existing `panic!`s are allowlisted until removed.
- **A kernel computes on the encoded foR blocks, never a decoded copy; one that decodes needs his approval, recorded in
  its doc comment** — because decoding and re-encoding costs more than the operation.
- **A kernel is one declaration** — the `@[extern]` def is its Lean model, and its `decide`/`#guard` pair is the only
  Rust-vs-body check; never restate a body by cases. Its return type may carry a proposition it guarantees
  (`ownMap`'s `Enc.WF`).
- **Run calls only `@[extern]` kernels** — a `Rel/Run` def does not write `.foR`, match `Enc` or call a non-extern def
  of `Rel/Kernel` that reads or builds a column; the `RunOnly` linter refuses it at elaboration, and a spec no
  program runs is marked `noncomputable` — because a decoded copy on the run path costs more than the operation.
- **Find declarations and their users with the index, never grep** — run
  `/home/dh/.local/bin/lean-refactor index` (the installed master build; `--version` names its sha), query with
  `/home/dh/.local/bin/idx-sql "<sql>"` (`decl_info`, `decl_range`, `internal = 0`; users: `select use_module, string_agg(l1+1, ',') from use_site
  where name='<FULL>' group by 1`), because text search misses notation and instances. The DuckDB index is owned by a
  Quack server on the host; a sandboxed call reaches it through a socat relay over the sandbox proxy (`localhost` in
  `sandbox.network.allowedDomains`), so both run inside the sandbox. Never open `refactor-index.duckdb` with `duckdb`
  directly.
- **Rename and move with `lean-refactor`: preview, `--apply`, re-`index`, then query for a doubled namespace**
  (`Rel.Rel.` beyond the structure, `Rel.LeetQ.`, `Rel.QLean.`) — because the query reads the index,
  stale until rebuilt.
- **Extend the existing type, never add a `Rel k v`, `RelRep`, `FinRel` or `Column` twin; state the stronger theorem and
  get the weaker by specialisation** — because the twin is the duplicate this repository was split to avoid.
- **Never depend on freyd; every other dependency needs his approval** (approved: `lean-diagram`, `Mathlib` from toolchain v4.36) — because rel stands
  alone; qlean `require`s rel and names `Rel.*`, and namespaces say nothing about qlean or freyd.
- **Break a task into small decided pieces for sonnet agents; a sonnet step whose build fails on a proof stops and
  reports** — because a decided piece lands first time, and a mechanical step that starts proving stalls.
- **A task that writes or proves a `rel_program` row (calc, `by` row, prelude row) goes to opus from the start, never
  sonnet first** — because lean-beam cannot elaborate a `rel_program`, so the agent sees no goal and must reason on
  paper, which sonnet does not finish (9.9e, 9.9g stopped with no code, one claim false).

## Build and gates
- Build under the cap, naming targets: `CAP_MEM_MB=20000 /home/dh/.local/bin/cap lake build RelCore RelKernel RelRun
  Rel` — green means every `#guard`/`decide` pair, 0 `error`, 0 `sorryAx`. A worktree builds only what it edited.
- `make check` is the phase gate (every target in the Makefile's `GATES_LIST`), run once in main before a phase
  merges, never per worktree.
- `sh crate/build.sh syms`: `crate/` alone defines exactly the `qlean_*` of `RELK.txt`.