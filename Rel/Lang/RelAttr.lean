import Mathlib.Logic.Relation
import Mathlib.Order.BooleanAlgebra.Basic
import Rel.Core.Step
import Rel.Run.Lang.Expand
import Rel.Run.Lang.Grammar

/-! The Rel constants of a program written as Lean declarations (`doc/rel-lean-subset.zh.typ` §4, §6), the vocabulary
    check on their elaborated statements and bodies, and the linter of a program module. A `rel_module`'s
    declarations are Rel and carry no attribute; `@[rel law]` marks a base law outside `Rel.Programs`, and
    `@[rel]`/`@[rel den]` mark the declarations of a module still written against the old `rel_program` prelude. -/

namespace Rel.Lang
open Lean Meta Elab Command

/-- Each `@[rel]` constant, and whether it is a base law (`@[rel law]`: its body or proof is free Lean). -/
initialize relExt : SimplePersistentEnvExtension (Name × Bool) (NameMap Bool) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, b) => m.insert n b
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, b) => m.insert n b) m) {} }

def relKind? (env : Environment) (n : Name) : Option Bool := (relExt.getState env).find? n

/-- The theorems marked `@[rel den]`: a program's theorem about its own `@[rel]` definitions proved by a plain Lean
    proof (the old `by Tm.X_den` rows, a pointwise argument under the denotation); the linter takes it as a leaf. -/
initialize denExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {} }

/-- The program modules written against the old `rel_program` prelude: `Rel.Programs.Prelude.Source` and every
    module importing it, read off the import headers (a module follows its imports). -/
def oldMods (env : Environment) : NameSet := Id.run do
  let src := `Rel.Programs.Prelude.Source
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m == src || d.imports.any (s.contains ·.module) then s := s.insert m
  if env.mainModule == src || env.header.moduleNames.contains src then s := s.insert env.mainModule
  return s

/-- The modules that declared themselves a Rel program by `rel_module`, in any directory. -/
initialize relModExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {} }

/-- A Rel constant: marked `@[rel]`, or declared in a `rel_module`. -/
def isRel (env : Environment) (n : Name) : Bool :=
  let m := ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule
  (relKind? env n).isSome || (relModExt.getState env).contains m

/-- The declarations of the current module a source range holds, in source order, auxiliary ones left out: internal
    names (matchers, `_proof`), constructors and recursors, and what has no source range (equation lemmas). -/
def declsIn (rng : Lean.Syntax.Range) : CommandElabM (Array (Name × ConstantInfo)) := do
  let fm ← getFileMap
  let mut out := #[]
  for (c, info) in (← getEnv).constants.map₂.toList do
    if c.isInternalDetail then continue
    if info matches .ctorInfo _ | .recInfo _ then continue
    let some dr ← findDeclarationRanges? c | continue
    let p := fm.ofPosition dr.range.pos
    if rng.contains p then out := out.push (p.byteIdx, c, info)
  -- `map₂` is a hash map: its order is no source order
  return (out.qsort (·.1 < ·.1)).map (·.2)

/-- `rel_module`: this module is a Rel program, wherever it lives; every declaration after it is Rel, unmarked, and
    checked by `progLinter`. It precedes every declaration, since one before it would go unchecked. -/
syntax (name := relModule) "rel_module" : command

@[command_elab relModule] def elabRelModule : CommandElab := fun stx => do
  let env ← getEnv
  if (oldMods env).contains env.mainModule then
    throwErrorAt stx "rel_module: {env.mainModule} is written against the old `rel_program` prelude \
      (`Rel.Programs.Prelude.Source`); port it first"
  let before ← declsIn ⟨0, stx.getPos?.getD 0⟩
  unless before.isEmpty do
    logErrorAt stx m!"rel_module: {(before.map (·.1)).qsort Name.lt} are declared before it and go unchecked; put `rel_module` first"
  modifyEnv (relModExt.addEntry · env.mainModule)

/-- The operators and connectives a Rel term uses besides `@[rel]` constants (§6). -/
def coreVocab : List Name :=
  [``Relation.Comp, ``flip, ``Eq, ``LE.le, ``Min.min, ``Max.max, ``Bot.bot, ``Top.top, ``SDiff.sdiff, ``Compl.compl,
   ``HAdd.hAdd, ``And, ``Or, ``Not, ``Iff, ``_root_.Rel]

/-- The constants of `e` outside `ok`. An instance or a proof argument is skipped by its binder, not by its name: it
    is chosen by its type (a proof is irrelevant), which is itself read. -/
partial def offVocab (ok : Name → Bool) (e : Lean.Expr) : StateRefT (Array Name) MetaM Unit := do
  match e with
  | .const n _ => unless ok n do modify (·.push n)
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    offVocab ok f
    let info ← getFunInfoNArgs f args.size
    let mut i := 0
    for a in args do
      unless (info.paramInfo[i]?.map fun p => p.isInstImplicit || p.isProp).getD false do offVocab ok a
      i := i + 1
  | .lam .. => lambdaTelescope e fun xs b => do
    for x in xs do
      unless (← getFVarLocalDecl x).binderInfo.isInstImplicit do offVocab ok (← inferType x)
    offVocab ok b
  | .forallE .. => forallTelescope e fun xs b => do
    for x in xs do
      unless (← getFVarLocalDecl x).binderInfo.isInstImplicit do offVocab ok (← inferType x)
    offVocab ok b
  | .letE _ t v b _ => do offVocab ok t; offVocab ok v; offVocab ok (b.instantiate1 v)
  | .mdata _ b => offVocab ok b
  | .proj _ _ b => offVocab ok b
  | _ => pure ()

/-- The vocabulary check (§6): the first part of `decl` (its statement, a definition's body) using a constant outside
    `ok`, as an error. -/
def vocabError? (decl : Name) (ok : Name → Bool) : MetaM (Option MessageData) := do
  let info ← getConstInfo decl
  let parts := [("statement", info.type)] ++ (match info with | .defnInfo d => [("body", d.value)] | _ => [])
  for (what, e) in parts do
    -- an elaboration error is already reported where it is
    if e.hasSorry then continue
    let (_, bad) ← ((offVocab ok e).run #[]).run'
    unless bad.isEmpty do
      return some m!"`{decl}`: its {what} uses {bad.toList.eraseDups}, which are not Rel vocabulary: a Rel term is \
        built from Rel constants, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \\ ᶜ 𝟙` and the connectives"
  return none

/-- Where the run reads or writes a declaration (`doc/rel-lean-subset.zh.typ` 其它语句): `@[rel input "dir"]` an opaque
    relation read from `dir`, `@[rel dictionary]` the program's dictionary, `@[rel output "dir"]` a definition written
    to `dir`; `csv` a CSV file, with its one-byte separator (`Embed.csvSepOf`). -/
inductive RelIo
  | input (csv : Option UInt8) (path : String)
  | dict
  | output (csv : Option UInt8) (path : String)
  deriving Inhabited, BEq, Repr

/-- Each declaration's `RelIo`, in the order the attributes were given. -/
initialize relIoExt : SimplePersistentEnvExtension (Name × RelIo) (List (Name × RelIo)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s ++ [e]
    addImportedFn := fun as => as.foldl (fun s a => s ++ a.toList) [] }

-- the source of an input or output, as `input … from` and `output … to` write it (`Embed.sInput`)
syntax relIoSrc := (&"csv" (char)?)? str

syntax (name := rel) "rel" (&" law" <|> &" den" <|> (&" input" relIoSrc) <|> &" dictionary" <|> (&" output" relIoSrc))? :
  attr

initialize registerBuiltinAttribute {
  name := `rel
  descr := "a declaration of a Rel program (`@[rel]`), a base law a program may cite (`@[rel law]`), or a program \
    theorem proved by a plain Lean proof (`@[rel den]`)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[rel] `{decl}`: the name table is global; drop `local`/`scoped`"
    let law := (stx.find? (·.isToken "law")).isSome
    let env ← getEnv
    -- an input, the dictionary or an output is a declaration of the `rel_module`, recorded for `#rel_compile`
    let src (k : Option UInt8 → String → RelIo) : AttrM RelIo := do
      let some s := stx.find? (·.isOfKind ``relIoSrc) | throwError "@[rel] `{decl}`: no source `\"dir\"` or `csv \"file\"`"
      let some f := s[1].isStrLit? | throwErrorAt s[1] "expected the path as a string literal"
      match Embed.csvSepOf s[0] with | .ok c => pure (k c f) | .error (n, m) => throwErrorAt n m
    let io? ← if (stx.find? (·.isToken "input")).isSome then some <$> src .input
      else if (stx.find? (·.isToken "output")).isSome then some <$> src .output
      else pure (if (stx.find? (·.isToken "dictionary")).isSome then some .dict else none)
    if let some k := io? then
      unless (relModExt.getState env).contains env.mainModule do
        throwError "@[rel] `{decl}`: an input, a dictionary or an output belongs to a program; put it in a `rel_module`"
      match k, ← getConstInfo decl with
      | .output .., .defnInfo _ | .input .., .opaqueInfo _ | .dict, .opaqueInfo _ => pure ()
      | .output .., _ => throwError "@[rel output] `{decl}`: an output is a definition (`def`), whose value the run writes"
      | _, _ => throwError "@[rel input|dictionary] `{decl}`: an input or the dictionary is an `opaque`: its value is \
          read at run time, unknown to a proof"
      modifyEnv (relIoExt.addEntry · (decl, k))
      return
    if (stx.find? (·.isToken "den")).isSome then
      unless (← getConstInfo decl) matches .thmInfo _ do
        throwError "@[rel den] `{decl}`: only a theorem is proved by a plain Lean proof; a definition is `@[rel]`"
      modifyEnv (denExt.addEntry · decl)
    if law && (`Rel.Programs).isPrefixOf env.mainModule then
      throwError "@[rel law] `{decl}`: the program module {env.mainModule} cites base laws and declares none; \
        prove it by a calc as `@[rel] theorem`, or move it to a law module outside `Rel.Programs`"
    unless law do
      if (relModExt.getState env).contains env.mainModule then
        throwError "@[rel] `{decl}`: the declarations of the rel_module {env.mainModule} are Rel without it; drop \
          the attribute"
      if let some m ← (vocabError? decl fun n => n == decl || isRel env n || coreVocab.contains n).run' then
        throwError m!"@[rel] {m}"
    modifyEnv (relExt.addEntry · (decl, law)) }

/-- The names a signature binds: a proof term may cite them as hypotheses. -/
partial def binderIds (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  if stx.isOfKind ``Parser.Term.explicitBinder || stx.isOfKind ``Parser.Term.implicitBinder ||
      stx.isOfKind ``Parser.Term.strictImplicitBinder then
    stx[1].getArgs.foldl (fun a i => if i.isIdent then a.push i.getId else a) acc
  else stx.getArgs.foldl (fun a s => binderIds s a) acc

/-- A calc step's proof `t` (§6): built from `@[rel]` constants, hypotheses and `rfl`, a tactic only as
    `by rel_step [d, …] h` with each `d` a `@[rel]` constant. -/
partial def checkStep (rel : Name → Bool) (thm : Name) (locals : Array Name) (t : Syntax) : CommandElabM Unit := do
  let fm ← getFileMap
  let line (s : Syntax) : CommandElabM MessageData := pure <| match s.getPos? with
    | some p => m!"line {(fm.toPosition p).line}"
    | none => m!"an unknown line"
  match t with
  | `(by rel_step [$ds,*] $h) =>
    for d in ds.getElems do
      let rs ← resolveGlobalName d.getId
      unless rs.any fun (n, fs) => fs.isEmpty && rel n do
        logErrorAt d m!"`{thm}`, calc step at {← line d}: `rel_step` unfolds `{d.getId}`, which is no Rel definition"
    checkStep rel thm locals h
  | _ =>
    if t.isOfKind ``Lean.calc then
      logErrorAt t m!"`{thm}`, calc step at {← line t}: a calc inside a step; flatten it into the chain, or prove \
        the side fact as its own theorem and cite it"
    else if t.isOfKind ``Parser.Term.byTactic then
      logErrorAt t m!"`{thm}`, calc step at {← line t}: a step is a cited Rel theorem or `by rel_step [d, …] h`; \
        no other tactic"
    else if t.isIdent then
      unless locals.contains t.getId.getRoot do
        let rs ← resolveGlobalName t.getId
        unless rs.isEmpty || rs.any fun (n, _) => n == ``rfl || rel n do
          logErrorAt t m!"`{thm}`, calc step at {← line t}: `{(rs.map (·.1))}` is no Rel declaration"
    -- the term forms §6 admits: a citation applied to arguments (named ones too), parentheses and `_`; any other
    -- built-in form (`fun`, `⟨…⟩`, `show`, an ascription) is a bare Lean term, while Rel notation is recursed into
    else if t.isOfKind ``Parser.Term.app then
      checkStep rel thm locals t[0]
      for a in t[1].getArgs do
        checkStep rel thm locals (if a.isOfKind ``Parser.Term.namedArgument then a[3] else a)
    else if t.isOfKind ``Parser.Term.paren then checkStep rel thm locals t[1]
    else if t.isOfKind ``Parser.Term.hole then pure ()
    else if (`Lean.Parser.Term).isPrefixOf t.getKind then
      logErrorAt t m!"`{thm}`, calc step at {← line t}: `{t.getKind}` is a bare Lean term; a step is a cited Rel \
        theorem applied to Rel terms, or `by rel_step [d, …] h`"
    else for s in t.getArgs do checkStep rel thm locals s

/-- The program-module linter; the obligations are the declarations each command adds, not the marked ones. In a
    `rel_module` every declaration is Rel: its statement and body pass the vocabulary check, a theorem is proved by one
    `calc` and is no one-step calc restating one theorem or definition. A module under `Rel.Programs` is a `rel_module`
    unless it is written against the old `rel_program` prelude (`oldMods`); there a definition carries `@[rel]`, a
    `@[rel] theorem` is proved by one `calc`, an unmarked theorem is plain Lean the kernel checks and `@[rel den]`
    admits any proof. A definition `rel_program` made is admitted by the registry entry its elaborator writes
    (`Expand.relRegistry`), never by its type: a hand `def : Program` has no rel_program check. -/
def progLinter : Linter where
  run := fun stx => do
    let env ← getEnv
    let marked := (relModExt.getState env).contains env.mainModule
    let prog := (`Rel.Programs).isPrefixOf env.mainModule
    unless marked || prog do return
    let some rng := stx.getRange? | return
    let decls ← declsIn rng
    -- legacy until ported (PLAN M1-M4); the obligation is every module, the exception names what makes it old
    let old := !marked && (oldMods env).contains env.mainModule
    if !marked && !old then
      for (c, _) in decls do
        logErrorAt stx m!"`{c}` is declared in the program module {env.mainModule}, which has no `rel_module`"
      return
    let rel := isRel env
    let mut thms : Array Name := #[]
    for (c, info) in decls do
      if marked then
        -- the program `#rel_compile` made is admitted by its registry entry; a `rel_program` written here is not
        if stx.isOfKind `Rel.Lang.Compile.relCompile && (Expand.relRegistry.getState env).progs.any (·.1 == c) then continue
        if let some m ← liftTermElabM (vocabError? c fun n => rel n || coreVocab.contains n) then logErrorAt stx m
        if info matches .thmInfo _ then thms := thms.push c
        continue
      match relKind? env c, info with
      | none, .thmInfo _ => pure ()
      | none, .defnInfo _ => unless (Expand.relRegistry.getState env).progs.any (·.1 == c) do
        logErrorAt stx m!"`{c}` is defined in the program module {env.mainModule} without `@[rel]`, and no \
          `rel_program` made it"
      | none, _ => logErrorAt stx m!"`{c}` is declared in the program module {env.mainModule} without `@[rel]`"
      | some false, .thmInfo _ => unless (denExt.getState env).contains c do thms := thms.push c
      | _, _ => pure ()
    for thm in thms do
      let some d := stx.find? (·.isOfKind ``Parser.Command.theorem) | continue
      let locals := binderIds d[2] ((← getScope).varDecls.foldl (fun a b => binderIds b.raw a) #[])
      let v := d[3]
      unless v.isOfKind ``Parser.Command.declValSimple && v[1].isOfKind ``Lean.calc do
        logErrorAt v m!"`{thm}`: a Rel theorem is proved by one `calc` (`:= calc …`)"
        continue
      let steps := v[1][1]
      unless steps[0][1].isNone do checkStep rel thm locals steps[0][1][1]
      for s in steps[1].getArgs do checkStep rel thm locals s[2]
      -- one step that cites one theorem restates it (no one-liner wrappers); a `rel_step` unfolding is a real step
      if marked && steps[1].getArgs.isEmpty && !steps[0][1].isNone then
        let t := steps[0][1][1]
        -- one step unfolding definitions to `rfl` restates them: the use site unfolds them itself
        if let `(by rel_step [$ds,*] rfl) := t then
          logErrorAt v m!"`{thm}`: a one-step calc `rel_step [{ds.getElems.map (·.getId)}] rfl` holds by definition; \
            delete `{thm}` and unfold at the use (`by rel_step [{ds.getElems.map (·.getId)}] …`)"
        -- `by rel_step [] h` only normalises `h`: it restates `h` as much as citing it does
        let t : Syntax := match t with | `(by rel_step [] $h) => h | t => t
        let hd := if t.isOfKind ``Parser.Term.app then t[0] else t
        if hd.isIdent && (← resolveGlobalName hd.getId).any (fun (n, fs) => fs.isEmpty && rel n) then
          logErrorAt v m!"`{thm}`: a one-step calc citing `{hd.getId}` restates it; delete `{thm}` and cite `{hd.getId}`"

initialize addLinter progLinter

end Rel.Lang
