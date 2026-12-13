# `make check` runs every gate, one target each; a failing gate prints the offending declarations or symbols and exits
# non-zero, and the targets after it do not run. Each gate builds only what it reads (the index gates need the index,
# not a rebuild). `make panic-allow` regenerates panic-allow.txt from the index; read the diff before committing it.
SHELL        := /bin/bash
# one shell per recipe, so the timing trap below covers the whole gate; -e stops at the first failing command
.ONESHELL:
.SHELLFLAGS  := -eu -o pipefail -c
.NOTPARALLEL:
export LC_ALL := C
export CARGO_TARGET_DIR ?= /data/tmp/relk/target$(CURDIR)

CAP     := /home/dh/.local/bin/cap
LR      := /home/dh/.local/bin/lean-refactor
MEM     := 20000
LAKE    := lake -d $(CURDIR)
# lib `Rel` lists its modules by reading `Rel/` at configure time (`restRoots`) and lake caches that list in .lake/config,
# so a module added, renamed or deleted under Rel/ needs `lake -R` (2 s a call); `CONF` reconfigures once when the
# set of module files differs from the one the last reconfigure saw, instead of on every lake call
MODHASH := $(CURDIR)/.lake/rel-modules.hash
CONF     = h=$$(find $(CURDIR)/Rel -name '*.lean' | sort | sha256sum | cut -c1-64); if [ ! -f $(MODHASH) ] || [ "$$h" != "$$(cat $(MODHASH))" ]; then lake -R -d $(CURDIR) query RelCore:modules > /dev/null; echo "$$h" > $(MODHASH); fi
DB      := $(CURDIR)/.lake/build/refactor-index.duckdb
T       := /data/tmp/rel-gates/$(notdir $(CURDIR))
GATES   := $(CURDIR)/.lake/build/bin/gates
RELKA   := $(CURDIR)/.lake/build/lib/librelk.a
RELKO   := $(CURDIR)/.lake/build/crate/relk.o
SQL     := /home/dh/.local/bin/idx-sql --list --no-refresh --db $(DB)
# prints the gate's wall time when it ends, pass or fail
GATE     = SECONDS=0; trap 'echo "[$@] $$SECONDS s, exit $$?"' EXIT; mkdir -p $(T); $(CONF)
# $(call UNCHANGED,gate,inputs): exit the recipe (as passed) when the hash of the command `inputs` prints equals the one
# the gate's last pass recorded; PASSED records it, so a failed run leaves no record and runs again
UNCHANGED = h=$$( { $(2); } | sha256sum | cut -c1-64); if [ -f $(T)/$(1).pass ] && [ "$$h" = "$$(cat $(T)/$(1).pass)" ]; then echo "$(1): inputs unchanged since its last pass ($$h)"; exit 0; fi
PASSED    = echo "$$h" > $(T)/$(1).pass

# cheapest first: compile-diff takes minutes, so a gate that fails in seconds is reported before it starts
GATES_LIST := build pc9-time allcov crate-test syms tags index-complete axioms noreduce panic bang pointfree listban kernel-tested externs compile-diff gen-lean-check prelude-sync
.PHONY: check main-only bench tick-bench indexpanic-allow bang-allow pointfree-allow listban-allow kernel-tested-allow $(GATES_LIST)
check: main-only $(GATES_LIST)
	$(GATE)
	echo "make check: every gate passed"

# A target that builds the whole package runs once, in the main checkout before the merge; a linked worktree builds
# only the modules it edited, because every Rel.Kernel module has most of the package downstream of it.
COMMON  = $$(git -C $(CURDIR) rev-parse --path-format=absolute --git-common-dir)
# WORKTREE_CHECK=1 lets a worktree whose .lake was seeded from main's run the gates (e.g. to time `make check`)
main-only:
	if [ -z "$(WORKTREE_CHECK)" ] && [ "$$(git -C $(CURDIR) rev-parse --absolute-git-dir)" != "$(COMMON)" ]; then
	  echo "make $(MAKECMDGOALS): $(CURDIR) is a linked worktree; the main thread runs this in $$(dirname $(COMMON)) before the merge. Here build only the modules you edited and their tests: cap lake build <Mod> <ModTest> ..." >&2
	  exit 1
	fi

# the compile: every #guard and decide pair, 0 error, 0 sorryAx
build: main-only
	$(GATE)
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build RelCore RelKernel RelRun Rel

# Rel/Lang/AllPrograms.lean imports every module of Rel/ that defines a rel_program. It reads the oleans of the modules
# that list does not import, so it runs after `build`, never as a library module (lake does not know those reads).
allcov: build
	$(GATE)
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) lean $(CURDIR)/test/AllCovered.lean

# sudokupc9 (test/Pc9Time.lean) runs within PC9_MS: it went 3 s → 35 s → 12 s through two silent expansions, each
# found only by an investigation. It reads the library `build` made; a `rel: warning: … expanded` line names an expansion.
PC9_MS  := 7000
pc9-time: build
	$(GATE)
	t0=$$(date +%s%N)
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) lean $(CURDIR)/test/Pc9Time.lean
	ms=$$(( ($$(date +%s%N) - t0) / 1000000 ))
	echo "pc9-time: sudokupc9 took $$ms ms (budget $(PC9_MS) ms)"
	if [ $$ms -gt $(PC9_MS) ]; then echo "sudokupc9 took $$((ms / 1000)).$$((ms % 1000 / 100)) s > $$(($(PC9_MS) / 1000)) s budget; profile with perf record -g -- $(LAKE) lean $(CURDIR)/test/Pc9Time.lean" >&2; exit 1; fi

# The differential test: each closed definition of every registered program, as the constant rel_program generated
# computes it (`expanded`), is compared with `Tm.code` run on the re-read `Tm` (which `Tm.gen_sound` is about); a
# definition with no code is listed with the nodes that have none. There is no stored baseline.
# A module of lib `RelGate`: its inputs are its source and its imports, all in lake's trace, so lake elaborates it again
# when one of them changed and otherwise replays its log; a failing run writes no trace, so it runs again next time.
compile-diff: main-only
	$(GATE)
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build RelGate

# size and throughput, outside every gate: lib `RelBench` (Bench/) holds the programs over what a program may cost the
# gate (`gateMs` in test/TestCompile.lean, which fails naming each); building it runs them
bench:
	$(GATE)
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build RelBench

# REL-TICK-BENCH, outside every gate: the tick queries of Bench/Tick.lean against q over the real day (bench/tick/export.sh
# writes the csv, `TICK_Q=load` the tables); cells into /data/tmp/rel-tick-bench/cells.txt
tick-bench:
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build Bench.TickRun
	sh bench/tick/matrix.sh /data/tmp/rel-tick-bench

# inputs: every file of crate/ (sources, testdata, Cargo.lock, rust-toolchain.toml) and the toolchain it selects
crate-test:
	$(GATE)
	$(call UNCHANGED,crate-test,find $(CURDIR)/crate -type f | sort | xargs sha256sum; (cd $(CURDIR)/crate && cargo -V && rustc -vV))
	CAP_MEM_MB=$(MEM) $(CAP) cargo test --manifest-path $(CURDIR)/crate/Cargo.toml --features std
	$(call PASSED,crate-test)

# cargo builds crate/ alone: its defined qlean_* equal crate/RELK.txt (kernels) + crate/RELIO.txt (IO)
syms:
	$(GATE)
	sh $(CURDIR)/crate/build.sh syms

# crate/src/tag.rs, Rust's `Enc` tags, is what `gates tags` generates from Lean's `ctorIdx`
tags:
	$(GATE)
	$(LAKE) build Rel.Kernel.Value gates
	$(LAKE) env $(GATES) tags Rel.Kernel.Value > $(T)/tag.rs
	cmp $(T)/tag.rs $(CURDIR)/crate/src/tag.rs || { echo "tags: crate/src/tag.rs differs from Lean's Enc; regenerate: $(LAKE) env $(GATES) tags Rel.Kernel.Value > crate/src/tag.rs" >&2; diff $(T)/tag.rs $(CURDIR)/crate/src/tag.rs >&2; exit 1; }

# the index is read from built modules and refuses a stale one, so it needs every target whose modules it reads built (the
# gates exe included: its module `Gates` is indexed too)
index:
	$(GATE)
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build RelCore RelKernel RelRun Rel RelBench gates
	CAP_MEM_MB=$(MEM) $(LR) index

# the index gates read `dep`: a module missing from the index would pass them without being read
index-complete: index
	$(GATE)
	find Rel -name '*.lean' | sort > $(T)/src.txt
	$(SQL) "select source from module where source like 'Rel/%'" | sort > $(T)/indexed.txt
	comm -23 $(T)/src.txt $(T)/indexed.txt > $(T)/unindexed.txt
	cat $(T)/unindexed.txt
	test ! -s $(T)/unindexed.txt

# every declaration of Rel.Core.* depends on {propext, Quot.sound, Classical.choice} at most
axioms:
	$(GATE)
	$(LAKE) build RelCore gates
	$(LAKE) query RelCore:modules | xargs $(LAKE) env $(GATES) axioms

# `dep` records a use of a constant by the declaration that mentions it, so a missing sorry or reduceBool is an absent row
noreduce: index
	$(GATE)
	$(SQL) "select distinct src || '  (' || module || ') uses ' || dst from dep where dst in ('sorryAx', 'Lean.ofReduceBool') order by 1" > $(T)/noreduce.txt
	cat $(T)/noreduce.txt
	test ! -s $(T)/noreduce.txt

# panic-allow.txt is exactly the set of declarations that mention panicWithPosWithDecl themselves (a caller of one is not
# a panic site); internal=0 leaves out the equation lemmas and matchers derived from a listed declaration
PANICS = select distinct d.src from dep d join decl_info i on i.name = d.src and i.module = d.module where d.dst = 'panicWithPosWithDecl' and i.internal = 0 order by 1
panic: index
	$(GATE)
	$(SQL) "$(PANICS)" > $(T)/panics.txt
	sort -u panic-allow.txt > $(T)/allow.txt
	comm -13 $(T)/allow.txt $(T)/panics.txt | sed 's/^/new panic, not in panic-allow.txt: /' > $(T)/panic-diff.txt
	comm -23 $(T)/allow.txt $(T)/panics.txt | sed 's/^/stale, no longer panics (delete from panic-allow.txt): /' >> $(T)/panic-diff.txt
	cat $(T)/panic-diff.txt
	test ! -s $(T)/panic-diff.txt

panic-allow: index
	$(GATE)
	$(SQL) "$(PANICS)" > panic-allow.txt

# $(T)/$(1).txt, the declarations violating gate $(1) today, against $(1)-allow.txt, each printed with its source line
# from the index: a new one fails, and so does a listed one that no longer violates, so the list only shrinks
define ALLOWED
$(SQL) "select i.name, coalesce(m.source || ':' || (r.sl1 + 1), m.source) from decl_info i join module m on m.name = i.module left join decl_range r on r.name = i.name and r.module = i.module" | sort -t'|' -k1,1 > $(T)/loc.txt
sort -u $(1)-allow.txt > $(T)/$(1).allow
comm -13 $(T)/$(1).allow $(T)/$(1).txt | join -t'|' -a1 - $(T)/loc.txt | sed 's/^/$(1): new, not in $(1)-allow.txt: /' > $(T)/$(1).diff
comm -23 $(T)/$(1).allow $(T)/$(1).txt | join -t'|' -a1 - $(T)/loc.txt | sed 's/^/$(1): stale, no longer violates (delete from $(1)-allow.txt): /' >> $(T)/$(1).diff
cat $(T)/$(1).diff
if [ -s $(T)/$(1).diff ]; then echo "$(1): fix the new ones; after a fix, regenerate the list with: make -C $(CURDIR) $(1)-allow"; exit 1; fi
endef

# every package module, for the gates that read the whole package's environment
MODS = $(LAKE) query RelCore:modules RelKernel:modules RelRun:modules Rel:modules
# no `!` indexing: a written def or opaque whose code (its value and the auxiliaries it owns) reaches a constant named
# `…!` declared outside the package, Lean's convention for the variant that panics (gates/Gates.lean `panicking`)
define bang_NOW
$(LAKE) build gates
$(MODS) | xargs $(LAKE) env $(GATES) bang | sort -u > $(T)/bang.txt
endef
# no points in the body of a relation: a written def whose result type, unfolding reducible abbreviations only, is headed by
# a relation type (gates/Gates.lean `relTypes`) or built from one, and whose body is written over points (a `fun` returning a
# proposition or a `∀`/`→` proposition: gates/Gates.lean `pointwise`, so `∃`, `∀`, `¬`, `∧` of points); theorems are exempt
define pointfree_NOW
$(LAKE) build gates
$(MODS) | xargs $(LAKE) env $(GATES) pointfree | sort -u > $(T)/pointfree.txt
endef
# every export, an @[extern] declaration whose symbol crate/RELK.txt or crate/RELIO.txt lists, is mentioned (index `use_site`: a
# declaration, `#guard` or `example`) in a module whose name matches *Test*; loops over the kernels, not the tests
define kernel-tested_NOW
$(LAKE) build gates
$(LAKE) query RelKernel:modules | xargs $(LAKE) env $(GATES) externs | sort -t$$'\t' -k1,1 > $(T)/kt-extern.tsv
sort -u crate/RELK.txt crate/RELIO.txt | join -t$$'\t' -o 1.2 $(T)/kt-extern.tsv - | sort -u > $(T)/kernels.txt
$(SQL) "select distinct name from use_site where use_module glob '*Test*'" | sort -u > $(T)/tested.txt
comm -23 $(T)/kernels.txt $(T)/tested.txt > $(T)/kernel-tested.txt
echo "kernel-tested: $$(wc -l < $(T)/kernel-tested.txt) of $$(wc -l < $(T)/kernels.txt) kernels have no use in a *Test* module"
endef

# no List on the run path: a compiled declaration of Rel.Run.*, Rel.Kernel.* (not *Test*) or Rel.Lang.GenK* whose code, followed
# through the IR (an @[extern] a call, an @[implemented_by] its implementation), reaches a reader turning an array into a List or `List.range` (gates/Gates.lean `listBan`);
# an @[extern] declaration's Lean body is a specification, never compiled, so it is not walked
define listban_NOW
$(LAKE) build gates
$(LAKE) query RelKernel:modules RelRun:modules Rel:modules | tr ' ' '\n' | grep -E '^Rel\.(Run|Kernel|Lang\.GenK)' | grep -v 'Test' | xargs $(LAKE) env $(GATES) listban 2> $(T)/listban.chains | sort -u > $(T)/listban.txt
endef

bang: index
	$(GATE)
	$(bang_NOW)
	$(call ALLOWED,bang)

listban: index
	$(GATE)
	$(listban_NOW)
	$(call ALLOWED,listban)

pointfree: index
	$(GATE)
	$(pointfree_NOW)
	$(call ALLOWED,pointfree)

kernel-tested: index
	$(GATE)
	$(kernel-tested_NOW)
	$(call ALLOWED,kernel-tested)

# every definition row of the rel_program prelude has a same-named Rel.Prelude declaration, or an entry with its reason
# in gates/PreludeSync.lean's allow; it reads the rel_program registry, so it builds only the two preludes
prelude-sync:
	$(GATE)
	$(LAKE) build Rel.Programs.Prelude.Source Rel.Programs.Prelude.Lean
	$(LAKE) env lean $(CURDIR)/gates/PreludeSync.lean

# regenerate an allowlist from what violates today; read the diff before committing it
bang-allow pointfree-allow listban-allow kernel-tested-allow: %-allow: index
	$(GATE)
	$($*_NOW)
	cp $(T)/$*.txt $*-allow.txt

# every @[extern] name declared in RelKernel is defined in librelk.a (the kernels), and its export takes each parameter as
# Lean passes it, borrowed or owned (`gates borrows`; section .relk_abi of relk.o is what rustc saw, crate/src/lean.rs)
externs:
	$(GATE)
	$(LAKE) build RelKernel gates
	$(LAKE) query RelKernel:modules | xargs $(LAKE) env $(GATES) externs > $(T)/extern.tsv
	cut -f1 $(T)/extern.tsv | sort -u > $(T)/extern.names
	nm -g --defined-only --format=just-symbols $(RELKA) | sort -u > $(T)/relk.defined
	comm -23 $(T)/extern.names $(T)/relk.defined > $(T)/extern.missing
	if [ -s $(T)/extern.missing ]; then echo "extern names with no definition in $(RELKA):"; grep -F -f $(T)/extern.missing $(T)/extern.tsv; exit 1; fi
	objcopy --dump-section .relk_abi=$(T)/abi.tsv $(RELKO) $(T)/relk.copy.o
	$(LAKE) query RelKernel:modules | xargs $(LAKE) env $(GATES) borrows $(T)/abi.tsv

# A generated module `<M>Lean.lean` is the emitter's output for the program module `<M>` (`Embed.LeanOut`), never edited
# by hand: `gen-lean` regenerates every one of GEN_PROGS, `gen-lean-check` fails on a tree copy that differs from a
# fresh emit or a program that emitted none, then builds the copies. The emit runs while a program elaborates, so its
# trace is removed. GEN_PROGS lists a program after every generated module it imports (S2_10 imports SourceLean).
GEN_PROGS := Rel.Programs.Prelude.Source Rel.Programs.ListFix Rel.Programs.Aop.A5_2 Rel.Programs.Aop.A5_7 Rel.Programs.Aop.S2_10 Rel.Programs.Aop.S2_30 \
  Rel.Programs.Aop.S2_50 Rel.Programs.Aop.A9_1 Rel.Programs.Prefix Rel.Programs.Aop.A8_3 Rel.Programs.Circuit Rel.Programs.Selsort Rel.Programs.Aop.A7_7_MSS Rel.Programs.Aop.A9_3_Bracket Rel.Programs.Wumpus Rel.Programs.Aop.A6_5 Rel.Programs.Aop.A7_7_Filter Rel.Programs.Aop.A7_2 Rel.Programs.Aop.A6_1_RelSet Rel.Programs.Aop.A7_5_Van Rel.Programs.Aop.A6_6c_ISort Rel.Programs.Aop.A5_7_ListBeads Rel.Programs.Aop.A6_2 Rel.Programs.Aop.A5_1 Rel.Programs.Aop.A4_4 Rel.Programs.Aop.A4_5 Rel.Programs.Aop.A6_6b_SortConcrete Rel.Programs.Aop.A7_3_Party Rel.Programs.Aop.A4_1 Rel.Programs.Aop.A5_5_Leaf Rel.Programs.Aop.A4_2 Rel.Programs.Aop.A10_3_Tardy Rel.Programs.JobShop Rel.Programs.Aop.A1_7_Pointfree Rel.Programs.Aop.A10_4_Tex Rel.Programs.Aop.A10_1 Rel.Programs.Aop.A6_6e_Quicksort Rel.Programs.Aop.A9_4_Code Rel.Programs.Aop.A5_5 \
  Rel.Programs.Quicksort Rel.Programs.CSP Rel.Programs.SudokuPC Rel.Programs.Aop.S2_20 \
  Rel.Programs.Aop.A5_5_TypeFunctor Rel.Programs.Mss Rel.Programs.AnyPull Rel.Programs.Party Rel.Programs.Aop.A8_4_Knapsack \
  Rel.Programs.Frame Rel.Programs.Edit Rel.Programs.Chess Rel.Programs.CylinderList
GEN_MODS  := $(foreach m,$(GEN_PROGS),$(m)Lean)
GEN_EMIT  := /data/tmp/rel-emit/$(notdir $(CURDIR))
# one program at a time, installed (cp) or compared (cmp) before the next builds: a stale red tree copy then never
# blocks its own regeneration, and `REL_LEAN_EMIT` writes the module without reading importers' oleans
define gen_one
	rm -f $(CURDIR)/.lake/build/lib/lean/$(subst .,/,$(1)).trace
	REL_LEAN_EMIT=$(GEN_EMIT) CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build $(1)
	test -s $(GEN_EMIT)/$(subst .,/,$(1))Lean.lean || { echo "emit wrote no $(GEN_EMIT)/$(subst .,/,$(1))Lean.lean"; exit 1; }
	$(GEN_DO) $(GEN_EMIT)/$(subst .,/,$(1))Lean.lean $(CURDIR)/$(subst .,/,$(1))Lean.lean || { echo "$(subst .,/,$(1))Lean.lean differs from its emit: make gen-lean"; exit 1; }

endef
.PHONY: gen-lean gen-lean-check
gen-lean: GEN_DO = cp
gen-lean-check: GEN_DO = cmp
gen-lean gen-lean-check:
	rm -rf $(GEN_EMIT); mkdir -p $(GEN_EMIT)
	$(foreach m,$(GEN_PROGS),$(call gen_one,$(m)))
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build $(GEN_MODS)

