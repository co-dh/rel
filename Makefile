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
# what `index` builds besides RelBench: every module the index reads
LIBS    := RelCore RelKernel RelRun Rel gates
# a linked worktree (its git dir is not the common one; WORKTREE_CHECK=1 counts as main) builds and indexes only its
# delta, the modules of the .lean files changed against its merge-base with master: the rest replays from the seeded .lake
WT      := $(if $(WORKTREE_CHECK),,$(shell [ "$$(git -C $(CURDIR) rev-parse --absolute-git-dir)" = "$$(git -C $(CURDIR) rev-parse --path-format=absolute --git-common-dir)" ] || echo 1))
DELTA   := $(T)/delta.txt
# the module whose linter `relcore` runs (gates/RelCore.lean imports it)
RELATTR := Rel.Lang.RelAttr
# $(call CSV,file): the lines of file as the one column m of an index query
CSV      = read_csv('$(1)', header=false, delim='\t', quote='', columns={'m': 'VARCHAR'})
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
GATES_LIST := build pc9-time allcov crate-test syms tags index-complete axioms noreduce panic bang pointfree listban kernel-tested relcore externs compile-diff
.PHONY: check cheap main-only snap bench tick-bench indexpanic-allow bang-allow pointfree-allow listban-allow kernel-tested-allow relcore-allow axioms-allow $(GATES_LIST)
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

# sudokupc9 (Bench/SudokuPC9.lean) runs within PC9_MS: it went 3 s → 35 s → 12 s through two silent expansions, each
# found only by an investigation. It reads the library `build` made; a `rel: warning: … expanded` line names an expansion.
PC9_MS  := 7000
pc9-time: build
	$(GATE)
	t0=$$(date +%s%N)
	CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) lean $(CURDIR)/Bench/SudokuPC9.lean
	ms=$$(( ($$(date +%s%N) - t0) / 1000000 ))
	echo "pc9-time: sudokupc9 took $$ms ms (budget $(PC9_MS) ms)"
	if [ $$ms -gt $(PC9_MS) ]; then echo "sudokupc9 took $$((ms / 1000)).$$((ms % 1000 / 100)) s > $$(($(PC9_MS) / 1000)) s budget; profile with perf record -g -- $(LAKE) lean $(CURDIR)/Bench/SudokuPC9.lean" >&2; exit 1; fi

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
# a linked worktree leaves out RelBench: building it runs the benchmarks of every program downstream of an edit, and no
# gate reads it; its seeded index rows stay those of the snapshot
BENCH    = $$([ "$$(git -C $(CURDIR) rev-parse --absolute-git-dir)" = "$(COMMON)" ] && echo RelBench)
index:
	$(GATE)
	$(INDEX_BUILD)
	CAP_MEM_MB=$(MEM) $(LR) index

# a reflink copy of .lake, index included, at /data/tmp/lake-snap/<sha>: a worktree dispatch seeds from the nearest
# snapshot below its base (cc-guard), so its first build replays; any checkout snaps its own green index
SNAP     = /home/dh/.local/bin/cc-guard snap $(CURDIR) $(LIBS) $(BENCH)
snap: index
	$(GATE)
	$(SNAP)

# the index gates read `dep`: a module missing from the index would pass them without being read
index-complete: index
	$(GATE)
	find Rel -name '*.lean' | sort > $(T)/src.txt
	$(SQL) "select source from module where source like 'Rel/%'" | sort > $(T)/indexed.txt
	comm -23 $(T)/src.txt $(T)/indexed.txt > $(T)/unindexed.txt
	cat $(T)/unindexed.txt
	test ! -s $(T)/unindexed.txt

# every declaration of the package (every module of its libraries, theorems and internal ones included) depends on
# {propext, Quot.sound, Classical.choice} at most, so a `sorry` (sorryAx) or `native_decide` (Lean.ofReduceBool) anywhere
# is refused, reported at the declaration that brings it in (gates/Gates.lean `axioms`); in a worktree it reads the
# seeded oleans beside the delta `index` built
define axioms_NOW
$(LAKE) build gates
$(MODS) | xargs $(LAKE) env $(GATES) axioms 2> $(T)/axioms.chains | sort -u > $(T)/axioms.txt
endef
axioms: index
	$(GATE)
	$(axioms_NOW)
	$(call ALLOWED,axioms)

# `dep` records a use of a constant by the declaration that mentions it, so a missing sorry or reduceBool is an absent row.
# Under the module system the index has no `dep` rows for a theorem's proof: `axioms` covers those (every declaration of
# the package's libraries); this covers what `axioms` does not read, the definitions of Bench and gates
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
sort -u $(1)-allow.txt$(SCOPE_$(1)) > $(T)/$(1).allow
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
# no division by name: `R / S` and `R \ S` are the one spelling (Rel/Core/Div.lean, the `DivisionAllegory` scope); a use of
# the four division constants is refused unless it defines them: the def, its class, a notation, an instance of the class,
# an `attribute` list, or a metaprogram (`Lean.*` result) matching the constant by its quoted name
define divname_NOW
$(SQL) "select m.source || ':' || (u.l1 + 1) || ': ' || u.parent || ' applies ' || u.name || ' by name; write R / S or R \\ S (open scoped Rel.Core.Rel, or open DivisionAllegory)' from use_site u join module m on m.name = u.use_module left join decl_info p on p.name = u.parent where u.name in ('Rel.Core.Rel.rdiv', 'Rel.Core.Rel.ldiv', 'Rel.Core.DivisionAllegory.rdiv', 'Rel.Core.DivisionAllegory.ldiv') and u.is_definition = 0 and u.parent <> '' and u.parent not like '%«%' and u.name not like u.parent || '.%' and coalesce(p.conc_head, '') <> 'Rel.Core.DivisionAllegory' and coalesce(p.conc_head, '') not like 'Lean.%'" | sort -u > $(T)/divname.txt
if [ -s $(T)/divname.txt ]; then cat $(T)/divname.txt; exit 1; fi
endef
# no points in the body of a relation: a written def whose result type, unfolding reducible abbreviations only, is headed by
# a relation type (gates/Gates.lean `relTypes`) or built from one, and whose body is written over points (a `fun` returning a
# proposition or a `∀`/`→` proposition: gates/Gates.lean `pointwise`, so `∃`, `∀`, `¬`, `∧` of points); theorems are exempt;
# divname runs first, a cheap index query
define pointfree_NOW
$(divname_NOW)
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
$(MODS) > $(T)/listban-mods.txt
tr ' ' '\n' < $(T)/listban-mods.txt | grep -E '^Rel\.(Run|Kernel|Lang\.GenK)' | grep -v 'Test' | REL_MODS=$(T)/listban-mods.txt xargs $(LAKE) env $(GATES) listban 2> $(T)/listban.chains | sort -u > $(T)/listban.txt
endef

# every theorem of a Rel.Core module passes the checks rel_module applies to a row (gates/RelCore.lean: the module elaborated
# again with `rel.coreCheck`, so `progLinter` itself checks it); one process per module, since a process imports dynamically
# once; the `@[rel]` names it may cite come from every package module (gates/RelLaws.lean)
# The worktree's delta, against main's full build (each variable is empty or the full text in main, so its recipes are
# unchanged there). The gates still read every module: one the delta does not rebuild is the seeded one, as the base built
# it. relcore re-elaborates only the Rel.Core modules whose answer the delta can change: a changed one and its importers,
# or all of them when the delta reaches the linter or the @[rel] names (a module $(RELATTR) imports or that imports it,
# gates/RelCore.lean, gates/RelLaws.lean); its obligations and allow list are those of the modules it ran
ifeq ($(WT),)
INDEX_BUILD = CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) build $(LIBS) $(BENCH)
RC_CORE     = $(LAKE) query RelCore:modules
else
define INDEX_BUILD
base=$$(git -C $(CURDIR) merge-base HEAD master)
{ git -C $(CURDIR) diff --name-only --no-renames --diff-filter=d $$base -- '*.lean'; git -C $(CURDIR) ls-files --others --exclude-standard -- '*.lean'; } | sort -u > $(T)/delta.files
$(LAKE) build gates
$(MODS) | tr ' ' '\n' | sort -u > $(T)/mods.txt
xargs -r -a $(T)/delta.files $(LAKE) env $(GATES) modules $(CURDIR) | sort -u | comm -12 - $(T)/mods.txt > $(DELTA)
echo "index: $$(wc -l < $(DELTA)) delta modules (of $$(wc -l < $(T)/delta.files) .lean files changed against $$base): $$(tr '\n' ' ' < $(DELTA))"
CAP_MEM_MB=$(MEM) $(CAP) xargs -r -a $(DELTA) $(LAKE) build
endef
RC_CORE     = { $(SQL) "with recursive dn(m) as (select '$(RELATTR)' union select e.dst from import_edge e join dn on e.src = dn.m), ia(m) as (select '$(RELATTR)' union select e.src from import_edge e join ia on e.dst = ia.m) select m from dn union select m from ia" | sort -u > $(T)/relcore-reach.txt; n=$$(comm -12 $(T)/relcore-reach.txt $(DELTA) | wc -l); if [ -n "$(RC_ALL)" ] || [ "$$n" != 0 ] || grep -qxF -e gates/RelCore.lean -e gates/RelLaws.lean $(T)/delta.files; then $(LAKE) query RelCore:modules; else $(SQL) "with recursive up(m) as (select m from $(call CSV,$(DELTA)) union select e.src from import_edge e join up on e.dst = up.m) select distinct m from up where m like 'Rel.Core.%' order by 1"; fi; }
RC_OUT      = ; $(SQL) "select distinct name from decl_info where module like 'Rel.Core.%' and module not in (select m from $(call CSV,$(T)/relcore-core.txt))" | sort -u > $(T)/relcore.out
RC_OBL      = $() | comm -23 - $(T)/relcore.out
RC_LAWS_IF  = [ ! -s $(T)/relcore-core.txt ] || $()
RC_SEED     = ; : > $(T)/relcore/0.base; : > $(T)/relcore/0.txt; : > $(T)/relcore/0.checked
XR          = $() -r
# relcore's allow list, cut to the modules it ran: an entry of a declaration the index no longer has stays, so it reads stale
SCOPE_relcore = $() | sort -t'|' -k1,1 | join -t'|' -v1 - $(T)/relcore.out | sort -u
# the allow list is regenerated from every module, never from the delta's cut
relcore-allow: RC_ALL = 1
endif
# six module processes at once, 4-7 GB each (measured)
RELCORE_MEM := 45000
define relcore_NOW
$(LAKE) build $(RELATTR)
$(MODS) > $(T)/relcore-mods.txt
$(RC_CORE) > $(T)/relcore-core.txt$(RC_OUT)
$(RC_LAWS_IF)REL_MODS=$(T)/relcore-mods.txt REL_LAWS=$(T)/relcore-laws.txt CAP_MEM_MB=$(MEM) $(CAP) $(LAKE) lean $(CURDIR)/gates/RelLaws.lean
rm -rf $(T)/relcore; mkdir -p $(T)/relcore$(RC_SEED)
CAP_MEM_MB=$(RELCORE_MEM) $(CAP) xargs$(XR) -a $(T)/relcore-core.txt -P 6 -I{} env REL_CORE_MOD={} REL_LAWS=$(T)/relcore-laws.txt REL_OUT=$(T)/relcore $(LAKE) lean $(CURDIR)/gates/RelCore.lean
cat $(T)/relcore/*.base | sort -u > $(T)/relcore-base.txt
cat $(T)/relcore/*.txt | sort -t'|' -k1,1 | join -t'|' -v1 - $(T)/relcore-base.txt > $(T)/relcore.raw
# the obligations are the index's Core theorems: one no run checked or exempted fails as unchecked
$(SQL) "select name from decl_info where module like 'Rel.Core.%' and kind = 'thm' and internal = 0" | sort -u$(RC_OBL) > $(T)/relcore-obl.txt
cat $(T)/relcore/*.checked $(T)/relcore-base.txt | sort -u | comm -23 $(T)/relcore-obl.txt - | sed 's/$$/|unchecked: no relcore run checked it/' >> $(T)/relcore.raw
sort -u $(T)/relcore.raw > $(T)/relcore.txt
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

relcore: index
	$(GATE)
	$(relcore_NOW)
	$(call ALLOWED,relcore)

# the gates an agent runs before its hand-back: seconds each over the index and the built modules
cheap: noreduce listban pointfree axioms relcore

# regenerate an allowlist from what violates today; read the diff before committing it
bang-allow pointfree-allow listban-allow kernel-tested-allow relcore-allow axioms-allow: %-allow: index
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
