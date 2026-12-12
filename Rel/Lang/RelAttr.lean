import Mathlib.Logic.Relation
import Mathlib.Order.BooleanAlgebra.Basic
import Rel.Core.Step
import Rel.Run.Lang.Expand

/-! `@[rel]`: the one name table of a Rel program written as Lean declarations (`doc/rel-lean-subset.zh.typ` §4, §6),
    its vocabulary check on the elaborated statement and body, and the linter of a program module: every
    declaration carries `@[rel]`, and a theorem's proof is one `calc` of cited steps, or any Lean proof when the
    theorem is marked `@[rel den]`. -/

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

syntax (name := rel) "rel" (&" law" <|> &" den")? : attr

initialize registerBuiltinAttribute {
  name := `rel
  descr := "a declaration of a Rel program (`@[rel]`), a base law a program may cite (`@[rel law]`), or a program \
    theorem proved by a plain Lean proof (`@[rel den]`)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[rel] `{decl}`: the name table is global; drop `local`/`scoped`"
    let law := (stx.find? (·.isToken "law")).isSome
    let env ← getEnv
    if (stx.find? (·.isToken "den")).isSome then
      unless (← getConstInfo decl) matches .thmInfo _ do
        throwError "@[rel den] `{decl}`: only a theorem is proved by a plain Lean proof; a definition is `@[rel]`"
      modifyEnv (denExt.addEntry · decl)
    if law && (`Rel.Programs).isPrefixOf env.mainModule then
      throwError "@[rel law] `{decl}`: the program module {env.mainModule} cites base laws and declares none; \
        prove it by a calc as `@[rel] theorem`, or move it to a law module outside `Rel.Programs`"
    unless law do
      let info ← getConstInfo decl
      let ok (n : Name) : Bool := n == decl || (relKind? env n).isSome || coreVocab.contains n
      let parts := [("statement", info.type)] ++ (match info with | .defnInfo d => [("body", d.value)] | _ => [])
      for (what, e) in parts do
        -- an elaboration error is already reported where it is
        if e.hasSorry then continue
        let (_, bad) ← ((offVocab ok e).run #[]).run'
        unless bad.isEmpty do
          throwError "@[rel] `{decl}`: its {what} uses {bad.toList.eraseDups}, which are not Rel vocabulary: a Rel term \
            is built from `@[rel]` constants, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ \\ ᶜ 𝟙` and the connectives"
    modifyEnv (relExt.addEntry · (decl, law)) }

/-- The names a signature binds: a proof term may cite them as hypotheses. -/
partial def binderIds (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  if stx.isOfKind ``Parser.Term.explicitBinder || stx.isOfKind ``Parser.Term.implicitBinder ||
      stx.isOfKind ``Parser.Term.strictImplicitBinder then
    stx[1].getArgs.foldl (fun a i => if i.isIdent then a.push i.getId else a) acc
  else stx.getArgs.foldl (fun a s => binderIds s a) acc

/-- A calc step's proof `t` (§6): built from `@[rel]` constants, hypotheses and `rfl`, a tactic only as
    `by rel_step [d, …] h` with each `d` a `@[rel]` constant. -/
partial def checkStep (thm : Name) (locals : Array Name) (t : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let fm ← getFileMap
  let line (s : Syntax) : CommandElabM MessageData := pure <| match s.getPos? with
    | some p => m!"line {(fm.toPosition p).line}"
    | none => m!"an unknown line"
  match t with
  | `(by rel_step [$ds,*] $h) =>
    for d in ds.getElems do
      let rs ← resolveGlobalName d.getId
      unless rs.any fun (n, fs) => fs.isEmpty && (relKind? env n).isSome do
        logErrorAt d m!"`{thm}`, calc step at {← line d}: `rel_step` unfolds `{d.getId}`, which is no `@[rel]` definition"
    checkStep thm locals h
  | _ =>
    if t.isOfKind ``Parser.Term.byTactic then
      logErrorAt t m!"`{thm}`, calc step at {← line t}: a step is a cited `@[rel]` theorem or `by rel_step [d, …] h`; \
        no other tactic"
    else if t.isIdent then
      unless locals.contains t.getId.getRoot do
        let rs ← resolveGlobalName t.getId
        unless rs.isEmpty || rs.any fun (n, _) => n == ``rfl || (relKind? env n).isSome do
          logErrorAt t m!"`{thm}`, calc step at {← line t}: `{(rs.map (·.1))}` is no `@[rel]` declaration"
    else for s in t.getArgs do checkStep thm locals s

/-- A program module (under `Rel.Programs`): each definition a command adds carries `@[rel]` (the obligations
    are the module's declarations, not the marked ones), and a `@[rel] theorem` is proved by one `calc`. In a module
    written against the old `rel_program` prelude (it is, or imports, `Rel.Programs.Prelude.Source`) an unmarked
    theorem is plain Lean the kernel checks and `@[rel den]` admits any proof; a ported module has neither, and no
    one-step calc citing one theorem (a restatement: cite that theorem). A definition `rel_program` made is admitted
    by the registry entry its elaborator writes (`Expand.relRegistry`), never by its type: a hand `def : Program` has no rel_program check. -/
def progLinter : Linter where
  run := fun stx => do
    let env ← getEnv
    unless (`Rel.Programs).isPrefixOf env.mainModule do return
    let some rng := stx.getRange? | return
    let fm ← getFileMap
    -- legacy until ported (PLAN M1-M4); the obligation is every module, the exception names what makes it old
    let old := env.mainModule == `Rel.Programs.Prelude.Source || env.header.moduleNames.contains `Rel.Programs.Prelude.Source
    let mut thms : Array Name := #[]
    for (c, info) in env.constants.map₂.toList do
      if c.isInternalDetail then continue
      match info with
      | .ctorInfo _ | .recInfo _ => continue
      | _ => pure ()
      let some dr ← findDeclarationRanges? c | continue
      unless rng.contains (fm.ofPosition dr.range.pos) do continue
      match relKind? env c, info with
      | none, .thmInfo _ => unless old do
        logErrorAt stx m!"`{c}`: a theorem of the ported module {env.mainModule} is `@[rel]` and proved by a calc"
      | none, .defnInfo _ => unless (Expand.relRegistry.getState env).progs.any (·.1 == c) do
        logErrorAt stx m!"`{c}` is defined in the program module {env.mainModule} without `@[rel]`, and no \
          `rel_program` made it"
      | none, _ => logErrorAt stx m!"`{c}` is declared in the program module {env.mainModule} without `@[rel]`"
      | some false, .thmInfo _ =>
        if !(denExt.getState env).contains c then thms := thms.push c
        else unless old do
          logErrorAt stx m!"`{c}`: `@[rel den]` is a migration leaf of a `rel_program` module; in the ported module \
            {env.mainModule} prove it by a calc"
      | _, _ => pure ()
    for thm in thms do
      let some d := stx.find? (·.isOfKind ``Parser.Command.theorem) | continue
      let locals := binderIds d[2] ((← getScope).varDecls.foldl (fun a b => binderIds b.raw a) #[])
      let v := d[3]
      unless v.isOfKind ``Parser.Command.declValSimple && v[1].isOfKind ``Lean.calc do
        logErrorAt v m!"`{thm}`: a `@[rel] theorem` is proved by one `calc` (`:= calc …`)"
        continue
      let steps := v[1][1]
      unless steps[0][1].isNone do checkStep thm locals steps[0][1][1]
      for s in steps[1].getArgs do checkStep thm locals s[2]
      -- one step that cites one theorem restates it (no one-liner wrappers); a `rel_step` unfolding is a real step
      if !old && steps[1].getArgs.isEmpty && !steps[0][1].isNone then
        let t := steps[0][1][1]
        -- one step unfolding definitions to `rfl` restates them: the use site unfolds them itself
        if let `(by rel_step [$ds,*] rfl) := t then
          logErrorAt v m!"`{thm}`: a one-step calc `rel_step [{ds.getElems.map (·.getId)}] rfl` holds by definition; \
            delete `{thm}` and unfold at the use (`by rel_step [{ds.getElems.map (·.getId)}] …`)"
        let hd := if t.isOfKind ``Parser.Term.app then t[0] else t
        if hd.isIdent && (← resolveGlobalName hd.getId).any (fun (n, fs) => fs.isEmpty && (relKind? env n).isSome) then
          logErrorAt v m!"`{thm}`: a one-step calc citing `{hd.getId}` restates it; delete `{thm}` and cite `{hd.getId}`"

initialize addLinter progLinter

end Rel.Lang
