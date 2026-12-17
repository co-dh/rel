import Lake
open Lake DSL

/-!
The Rel language: its concrete allegory core, its kernels (Lean model + `@[extern]` into the Rust crate `relk` in
`crate/`), its runtime and compiler, its laws and its programs. It `require`s Mathlib alone, for `Rel.Core`'s order,
Galois and category API; qlean `require`s it.

Lean rather than TOML because a TOML configuration cannot declare an `extern_lib`, and fails silently.
-/

package rel where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]
  -- every executable and shared library carries a build-id, so a perf profile resolves against the binary it ran
  -- (cap keeps them by build-id) and not the one rebuilt since; ld.lld writes none unless asked
  moreLinkArgs := #["-Wl,--build-id"]
  -- Lean's C keeps its frame pointers so perf can walk a stack from relk up through the Lean callers (FRAMEPTR)
  moreLeancArgs := #["-fno-omit-frame-pointer"]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

/-- The concrete allegory core on Mathlib's `Rel`, its lattice, `Relation.Comp` and `GaloisConnection`; axioms within
    `{propext, Quot.sound, Classical.choice}` (`CLAUDE.md`). -/
lean_lib RelCore where
  globs := #[.submodules `Rel.Core]

/-- `relk.o`: the crate built by `crate/build.sh`, partial-linked with only the `qlean_*` externs global. Keyed on every
    crate source and build file, so a Rust edit reruns it and nothing else does. -/
target relk.o pkg : System.FilePath := do
  let crate := pkg.dir / "crate"
  let src ← inputDir (crate / "src") (text := true) (·.extension == some "rs")
  let cfg ← #["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "build.sh", "RELK.txt", "RELIO.txt"].mapM
    fun (f : String) => inputTextFile (crate / f)
  let dir := pkg.buildDir / "crate"
  buildFileAfterDep (dir / "relk.o") (cfg.foldl (fun j f => j.zipWith (fun s _ => s) f) src) fun _ => do
    IO.FS.createDirAll dir
    proc { cmd := "sh", args := #[(crate / "build.sh").toString, (dir / "relk.o").toString],
           env := #[("CARGO_TARGET_DIR", (dir / "target").toString)] }

/-- `librelk.a`, the archive the Lean build links. -/
def relkLib (pkg : Package) : FetchM (Job System.FilePath) := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "relk") #[← relk.o.fetch]

/-- The kernels every `@[extern]` of `RelKernel` names; a precompiled module's shared library links it. -/
extern_lib relk pkg := relkLib pkg

/-- The modules under the directories `subs` of `dir`, sorted: a shared library links in glob order, and `readDir` order
    differs between checkouts, so an unsorted glob relinks it, and rebuilds every module loading it, in each new one. -/
def modulesIn (dir : System.FilePath) (subs : List System.FilePath) : IO (Array Lean.Name) := do
  let files ← subs.foldlM (fun a s => return a ++ (← (dir / s).walkDir)) #[]
  let mods ← (files.filter (·.extension == some "lean")).mapM (Lean.moduleNameOfFileName · (some dir))
  return mods.qsort (·.toString < ·.toString)

/-- The modules under `Rel/Kernel` and `Rel/KernelSpec`, split into (tests, the rest). A test is a module whose name
    matches `*Test*`, as the Makefile's test gates read it. -/
def kernelModules (dir : System.FilePath) : IO (Array Lean.Name × Array Lean.Name) := do
  return (← modulesIn dir ["Rel/Kernel", "Rel/KernelSpec"]).partition fun m => (m.toString.splitOn "Test").length > 1

/-- The kernels' Lean side: each `@[extern "qlean_…"] def` is its own specification. Precompiled, so that `#eval`,
    `#guard` and the elaborator run the Rust. -/
lean_lib RelKernel where
  -- `KernelSpec` too: kernel modules import its lemmas, and a precompiled module's imports must sit in a library whose
  -- shared library it can link without a cycle. Not the tests: every precompiled module of the lib is in its shared
  -- library, which every module of `RelRun` and `Rel` traces, so a test edit would rebuild the whole package; they are
  -- in lib `Rel`
  globs := (run_io kernelModules __dir__).2.map .one
  -- no root: the default one, `RelKernel`, names no module, and Lake would load the library as that module's plugin
  roots := #[]
  precompileModules := true

/-- What `rel_program` runs at elaboration time: the expander, the code it emits and their imports. -/
lean_lib RelRun where
  -- one root named like the lib makes its shared library a plugin
  roots := #[`Rel.Run]
  libName := "rel_Rel_Run"
  globs := (#[`Rel.Run] ++ run_io modulesIn __dir__ ["Rel/Run"]).map .one
  -- a precompiled module puts every module it imports into native code, so only the run path is precompiled, and an
  -- edit to a proof rebuilds no shared library
  precompileModules := true

/-- Every top-level name under `Rel/` that none of the three libraries above owns, read from the directory, so a new
    module or directory needs no edit here. -/
def restRoots (dir : System.FilePath) : IO (Array (Lean.Name × Bool × Bool)) := do
  let own := #["Core", "Kernel", "KernelSpec", "Run"]
  let stems := (← (dir / "Rel").readDir).filterMap fun e =>
    let s : String := (e.fileName : System.FilePath).fileStem.getD e.fileName
    if own.contains s || s.startsWith "." then none else some s
  -- sorted and deduplicated: `Lang.lean` beside `Lang/` is one glob, and `readDir` order varies between checkouts
  (stems.qsort (· < ·)).toList.eraseDups.toArray.mapM fun (s : String) => do
    return (`Rel ++ Lean.Name.mkSimple s, ← (dir / "Rel" / s!"{s}.lean").pathExists, ← (dir / "Rel" / s).isDir)

/-- The laws, the language's specification, the programs and the tests (the kernels' too); interpreted. -/
@[default_target]
lean_lib Rel where
  -- a module file, a directory of modules, or both: `andSubmodules` reads the directory, so a file alone is `one`
  globs := (run_io restRoots __dir__).map (fun (m, file, dir) => (show Glob from
    if dir then (if file then .andSubmodules m else .submodules m) else .one m)) ++
    (run_io kernelModules __dir__).1.map .one

/-- `make compile-diff`: the differential test, built (so traced and replayed when its imports are unchanged) rather than
    elaborated on every run. Outside the `Rel` glob, so `lake build Rel` does not run it. -/
lean_lib RelGate where
  srcDir := "test"
  roots := #[`TestCompile]

/-- `make bench`: the programs whose instance measures size or throughput, each over what a program may cost the gate
    (`gateMs`, `test/TestCompile.lean`), in `Bench/`; building the library runs them. No gate imports it. -/
lean_lib RelBench where
  -- its own root, `Bench`: a glob over `Rel` would claim every module of lib `Rel` too
  globs := #[.submodules `Bench]

/-- `make axioms` and `make externs`: enumerate the declarations of named modules. Outside the `Rel` glob, so
    `lake build Rel` neither builds nor runs it. -/
lean_exe gates where
  srcDir := "gates"
  root := `Gates
