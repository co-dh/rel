import Lean
open Lean Meta

/-!
The gates that need Lean's environment (`make axioms`, `externs`, `bang`, `pointfree`, `listban`): the index records which
constants a declaration mentions, but not the code the elaborator moved into its auxiliaries (`f._unsafe_rec` of a
`partial def`, reached through `@[implemented_by]`), nor what a type unfolds to. `gates/` is outside the `Rel` glob, so
`lake build Rel` never builds or runs this. Each gate enumerates the declarations of the named modules, the obligations,
not a table of records.
-/

/-- The axioms `Rel.Core` may rest on: Lean's standard three (`CLAUDE.md`), so a `sorryAx` or a user `axiom` is refused.
    `Classical.choice` is allowed because the core implements set relations, not every allegory. -/
def allowed : List Name := [`propext, `Quot.sound, `Classical.choice]

/-- Every constant of the imported environment whose defining module is one of `mods`, internal ones included. -/
def declsOf (env : Environment) (mods : Array Name) : Array Name :=
  -- `moduleNames` maps the header's module array on every call: read once, not once per constant
  let names := env.header.moduleNames
  env.constants.map₁.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i => if mods.contains names[i]! then acc.push n else acc
    | none => acc

/-- A read-only `MonadEnv`, so the library's `collectAxioms` runs on a bare `Environment`. -/
instance : MonadEnv (ReaderT Environment Id) where
  getEnv := read
  modifyEnv _ := pure ()

def axiomsOf (env : Environment) (n : Name) : Array Name :=
  (collectAxioms n : ReaderT Environment Id _).run env

/-- A declaration someone wrote, not one the elaborator derived from it (`f.match_1`, `f._unary`, `f.eq_1`, `T.rec`). -/
def written (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n && !Meta.isMatcherCore env n

/-- The constants `n`'s code mentions: those of the declaration the code generator compiles for each constant
    (`Compiler.LCNF.getDeclInfo?`: a `partial def`'s opaque only holds `default`, its code is in `n._unsafe_rec`), and of
    the declarations it owns (`n.match_1`, `n._unary`, `n.go`) or runs instead (`@[implemented_by]`). -/
partial def bodyConsts (n : Name) : CoreM NameSet :=
  go {} n
where
  go (s : NameSet) (c : Name) : CoreM NameSet := do
    let impl := Compiler.getImplementedBy? (← getEnv) c
    let ds := ((← Compiler.LCNF.getDeclInfo? c).bind (·.value? (allowOpaque := true))).map (·.getUsedConstants) |>.getD #[]
    (ds ++ impl.toArray).foldlM (init := s) fun s d =>
      if s.contains d then pure s else if n.isPrefixOf d || impl == some d then go (s.insert d) d else pure (s.insert d)

/-- Lean's naming convention: a name ending in `!` is the variant that panics where its `?` sibling returns `none`
    (`a[i]!` is `GetElem?.getElem!`, `Option.get!`, `List.head!`, `Expr.appFn!`). The panicking accessors are the
    constants so named that are declared outside the checked modules, i.e. in core or Lean. -/
def panicking (inMods : Name → Bool) : Name → Bool
  | n@(.str _ s) => s.endsWith "!" && !inMods n
  | _ => false

/-- The repo's relation types. `_root_.Rel α β` is the arrow of `Rel(Set)`, the only one: `Den` and `RowDen` are reducible
    abbreviations that reach it, so they need no entry; `Tab`/`CRel` are executable tables, not predicates. A predicate
    or invariant of two arguments is written `… → Prop`, never as one of these, so it is not a relation here. -/
def relTypes : List Name := [`_root_.Rel]

/-- Whether the result of type `t` (after its `∀`s), unfolding reducible abbreviations only and never a `relTypes`
    head itself, is a relation type or a type built from one (`List ((c : RowCode) × RowDen c)`). -/
partial def relational (t : Expr) : MetaM Bool := withReducible do
  let t ← whnfCore t
  if t.isForall then return ← forallTelescope t fun _ b => relational b
  if t.getAppFn.constName?.any relTypes.contains then return true
  if let some u ← unfoldDefinition? t then return ← relational u
  t.getAppArgs.anyM fun a => lambdaTelescope a fun _ e => do if ← isType e then relational e else pure false

/-- Whether the term `e` is written over points: a `fun` whose body is a proposition (the relation's `fun a b => …`, an
    `∃ x, …` or `∀`-quantified predicate, `¬`/`∧` of applied relations) or a `∀`/`→` that is itself a proposition.
    A point-free body composes relations (`R ≫ S`, `R ∩ S`, `ν (fun X => …)`): its lambdas return relations or
    terms, never a `Prop`. Nothing is unfolded; proofs, types and implicit or instance arguments are not part of the program and are skipped. -/
partial def pointwise (e : Expr) : MetaM Bool := do
  if e.isSort || e.isFVar || e.isConst || e.isLit || e.isBVar || e.isMVar then return false
  if ← isProof e then return false
  match e with
  | .forallE .. => if ← isProp e then return true else return false
  | .lam .. => lambdaTelescope e fun _ b => do if ← isProp b then return true else pointwise b
  | .app .. =>
    -- an implicit or instance argument is filled in by the elaborator, not written (`xs[k]?` passes the validity
    -- predicate `fun xs i => i < xs.length` as an implicit argument of `getElem?`)
    let args := e.getAppArgs
    let info ← getFunInfoNArgs e.getAppFn args.size
    if ← pointwise e.getAppFn then return true
    args.zipIdx.anyM fun (a, i) => if (info.paramInfo[i]?).any (·.binderInfo.isExplicit == false) then pure false else pointwise a
  | .letE _ _ v b _ => return (← pointwise v) || (← pointwise (b.instantiate1 v))
  | .mdata _ b => pointwise b
  | .proj _ _ b => pointwise b
  | _ => return false

/-- The compiled code `n` runs, transitively, each callee mapped to every expanded caller that calls it, the one that
    first reached it first (`n ↦ #[n]`). It reads the IR, the code the compiler emitted: an `@[extern]` declaration is a
    call with no Lean body, an `@[implemented_by]` one its implementation, and a proof or a type is not there at all. -/
partial def irReach (env : Environment) (leaf : Name → Bool) (n : Name) : Std.HashMap Name (Array Name) :=
  go (({} : Std.HashMap Name (Array Name)).insert n #[n]) [n]
where
  go (seen : Std.HashMap Name (Array Name)) : List Name → Std.HashMap Name (Array Name)
    | [] => seen
    | c :: cs => match IR.findEnvDecl env c with
      -- a `leaf` other than the root is reached and reported, never expanded: its own reads are its entry's business
      | some d => if c != n && leaf c then go seen cs else
        let used := (IR.collectUsedDecls env [d]).toList
        -- every edge, a seen callee's too: which callers name a reader decides whether it counts, not walk order
        go (used.foldl (fun s x => s.alter x fun ps => some ((ps.getD #[]).push c)) seen) (used.filter (!seen.contains ·) ++ cs)
      | none => go seen cs

/-- The call chain from the root of `r` to `t` through the first caller of each, root first. -/
partial def chain (r : Std.HashMap Name (Array Name)) (t : Name) (acc : List Name := []) : List Name :=
  match (r.get? t).bind (·[0]?) with
  | some p => if p == t then t :: acc else chain r p (t :: acc)
  | none => t :: acc

/-- The readers `listban` forbids on the run path: an array turned into a `List`, and `List.range`. -/
def listBan : List Name := [`Array.toList, `ByteArray.toList, `List.range, `Rel.Arr.toList, `Rel.Tab.toList]

/-- The gate "no compiled declaration of the modules reaches a reader of `readers`" (`listban`): every
    declaration with compiled code whose IR, transitively (`irReach`), calls a reader (name prefix, so `List.range.loop`
    counts), with the call chain on stderr. An `@[extern]` declaration's Lean body is a specification, not compiled code,
    so a reader only a spec or a theorem mentions is not reached; a callee outside the package is a leaf. Every other
    candidate (`compiled`) is a leaf too, so a declaration is flagged exactly when its OWN body needs a reader. That set
    `V` is the unique `L` with "flagged ⟺ reaches a reader through no other member of `L`": the LAST candidate on a path
    to a reader reads through none, so it is in `V`. So the output does not depend on `<gate>-allow.txt`, and
    `make <gate>-allow` copying it is a fixed point of `make <gate>`. -/
def irGate (env : Environment) (ds : Array Name) (mods : Array Name) (gate : String) (readers : List Name) : IO UInt32 := do
  let compiled := ds.filter fun n => written env n && (IR.findEnvDecl env n).isSome
  let cand := Std.HashSet.ofArray compiled
  -- the package's own compiled code, specialisations (`List.mapTR.go._at_.Rel…`) and lambdas included; a callee of Init, Std
  -- or Lean is a leaf, because what `Nat.repr` or `Lean.Syntax` read inside the library is not a choice of this package
  let pkg (c : Name) := (env.getModuleIdxFor? c).any fun i => (env.header.moduleNames[i.toNat]?).any (·.getRoot == `Rel)
  let bad := compiled.filterMap fun n =>
    let r := irReach env (fun c => !pkg c || cand.contains c) n
    -- a library reader counts when package code names it; `List.flatMapTR.go._at_.Rel…` is the library's own List→Array
    -- plumbing, which the package did not write; any package caller counts, the chain runs through it
    (r.toList.findSome? fun (c, ps) => if !readers.any (·.isPrefixOf c) then none
      else if c.getRoot == `Rel then some (chain r c) else (ps.find? (·.getRoot == `Rel)).map (chain r · ++ [c])).map (n, ·)
  for (n, p) in bad do IO.println n; IO.eprintln s!"{n}: {" → ".intercalate (p.map toString)}"
  IO.eprintln s!"gates {gate}: {bad.size} of {compiled.size} compiled declarations of {mods.size} modules reach {readers}"
  return 0

/-- What an extern's C parameter is, in the words of `crate/src/lean.rs` `Abi`: for an object, `B` where Lean keeps its
    reference (`@&`) and `O` where it hands it over; a scalar's width. `none`: not passed (`EmitC.emitFnDeclAux`). -/
def abiKind (p : IR.Param) : Option String :=
  match p.ty with
  | .erased | .void => none
  | .object | .tobject | .tagged => some (if p.borrow then "B" else "O")
  | .uint8 => some "u8" | .uint16 => some "u16" | .uint32 => some "u32" | .uint64 => some "u64"
  | .usize => some "usize" | .float => some "f64" | .float32 => some "f32"
  | .struct .. => some "struct" | .union .. => some "union"

/-- The gate "each export takes each parameter as Lean passes it" (`externs`): a reference Lean hands over to an export
    that only borrows it is never dropped. `table` is section `.relk_abi` of `relk.o`, one `sym\tKIND…` line per export,
    written by the Rust compiler from the parameter types (`export!`). Every extern of the modules needs a line, and
    every line an extern. -/
def borrowGate (env : Environment) (ds : Array Name) (table : String) : IO UInt32 := do
  let rows : Std.HashMap String (List String) := (← IO.FS.readFile table).splitOn "\n" |>.filter (· ≠ "") |>.foldl
    (init := {}) fun m l => match l.splitOn "\t" with
      | s :: ks => m.insert s ks
      | [] => m
  let es := (ds.filterMap fun n => (getExternNameFor env `c n).map (·, n)).qsort (·.1 < ·.1)
  let mut bad : Array String := #[]
  for (s, n) in es do
    let some d := IR.findEnvDecl env n | bad := bad.push s!"{s} ({n}): no IR declaration"
    let some info := env.find? n | throw (IO.userError s!"gates borrows: no constant {n}")
    let names := info.type.getForallBinderNames.toArray
    let lean := d.params.zipIdx.filterMap fun (p, i) =>
      (abiKind p).map (((names[i]?.map toString).getD s!"#{i}"), ·)
    let some rust := rows[s]? | bad := bad.push s!"{s} ({n}): no export line in {table}; define it through `export!`"
    if lean.size != rust.length then
      bad := bad.push s!"{s} ({n}): Lean passes {lean.size} parameters {lean.toList}, the Rust export takes {rust.length} {rust}"
    else
      for ((x, l), r) in lean.toList.zip rust do
        if l != r then bad := bad.push s!"{s} ({n}) parameter {x}: Lean passes {l}, the Rust export takes {r}"
  for s in rows.keys do
    unless es.any (·.1 == s) do bad := bad.push s!"{s}: exported by Rust, no @[extern] declaration in the modules"
  for b in bad do IO.println b
  IO.eprintln s!"gates borrows: {es.size} @[extern] declarations against {rows.size} Rust exports, {bad.size} mismatches (B borrowed, O owned)"
  return if bad.isEmpty then 0 else 1

def runMeta (env : Environment) (x : MetaM α) : IO α :=
  Prod.fst <$> (x.run' {}).toIO { fileName := "<gates>", fileMap := default } { env }

def main : List String → IO UInt32
  -- the module of each source file under `root`, by Lean's own rule (`make index` maps a worktree's changed files)
  | "modules" :: root :: files => do
    for f in files do IO.println (← moduleNameOfFileName (System.FilePath.mk root / f) (some root))
    return 0
  | cmd :: args => do
    initSearchPath (← findSysroot)
    -- `borrows` takes its data file before the modules
    let (table, mods) := if cmd == "borrows" then (args.head?, args.drop 1) else (none, args)
    let mods := mods.toArray.map String.toName
    if mods.isEmpty then throw (IO.userError s!"gates {cmd}: no module given")
    let env ← importModules (mods.map ({ module := · })) {} 0
    let ds := (declsOf env mods).qsort Name.lt
    -- zero declarations means the module list is wrong, which must not read as a pass
    if ds.isEmpty then throw (IO.userError s!"gates {cmd}: no declaration in {mods}")
    match cmd with
    | "axioms" =>
      let bad := ds.filterMap fun n =>
        let ax := (axiomsOf env n).filter (!allowed.contains ·)
        if ax.isEmpty then none else some (n, ax)
      for (n, ax) in bad do IO.println s!"{n}: {ax.toList}"
      IO.eprintln s!"gates axioms: {ds.size} declarations of {mods.size} modules, {bad.size} outside {allowed}"
      return if bad.isEmpty then 0 else 1
    | "externs" =>
      -- `sym<TAB>decl`, sorted by sym: `make externs` joins it against `nm` of `librelk.a`
      let es := ds.filterMap fun n => (getExternNameFor env `c n).map (·, n)
      for (s, n) in es.qsort (·.1 < ·.1) do IO.println s!"{s}\t{n}"
      IO.eprintln s!"gates externs: {es.size} @[extern] declarations among {ds.size} of {mods.size} modules"
      return 0
    | "bang" =>
      -- every written def or opaque whose code reaches a panicking accessor; theorems only state facts about one
      let idx := env.header.moduleNames.zipIdx.filterMap fun (m, i) => if mods.contains m then some i else none
      let inMods n := (env.getModuleIdxFor? n).any (idx.contains ·.toNat)
      let bad ← runMeta env <| ds.filterM fun n => do
        unless written env n && (env.find? n).any (fun | .defnInfo _ | .opaqueInfo _ => true | _ => false) do return false
        return (← bodyConsts n).any (panicking inMods)
      for n in bad do IO.println n
      IO.eprintln s!"gates bang: {bad.size} of {ds.size} declarations of {mods.size} modules reach a `!` accessor"
      return 0
    | "tags" =>
      -- `crate/src/tag.rs`: each constructor of `Ext.Enc` at its `ctorIdx`, the tag `lean_obj_tag` reads in Rust
      let some (.inductInfo i) := env.find? `Rel.Enc | throw (IO.userError "gates tags: no inductive Rel.Enc")
      IO.println "// Generated by `make tags` (`gates tags`) from `Rel.Enc`: each constructor at its `ctorIdx`."
      for c in i.ctors do
        let some (.ctorInfo v) := env.find? c | throw (IO.userError s!"gates tags: {c} is no constructor")
        let .str _ s := c | throw (IO.userError s!"gates tags: constructor {c} has no string name")
        IO.println s!"pub const {s.toUpper}: u32 = {v.cidx};"
      return 0
    | "pointfree" =>
      -- every written def whose type is a relation and whose value, or that of an auxiliary it owns, is written over points
      let cand := ds.filter fun n => written env n && match env.find? n with
        | some (.defnInfo _) => true
        | _ => false
      let bad ← cand.filterM fun n => runMeta env do
        unless ← relational (← getConstInfo n).type do return false
        (n :: ((← bodyConsts n).toList.filter n.isPrefixOf)).anyM fun c => do
          match (← getConstInfo c).value? with
          | some v => pointwise v
          | none => pure false
      for n in bad do IO.println n
      IO.eprintln s!"gates pointfree: {bad.size} relation-valued of {cand.size} defs written over points among {ds.size} declarations"
      return 0
    | "listban" => irGate env ds mods "listban" listBan
    | "borrows" =>
      let some t := table | throw (IO.userError "gates borrows: no table file given")
      borrowGate env ds t
    | _ => throw (IO.userError s!"gates: unknown command {cmd} (axioms | externs | borrows TABLE | bang | pointfree | listban | modules ROOT FILE)")
  | [] => throw (IO.userError "usage: gates axioms|externs|bang|pointfree|listban MODULE... | borrows TABLE MODULE... | modules ROOT FILE...")
