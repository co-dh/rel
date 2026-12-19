module public import Mathlib.Logic.Relation
public import Mathlib.Order.BooleanAlgebra.Basic
public import Rel.Core.Step
public import Rel.Run.Lang.Expand public meta import Lean.Data.OpenDecl public meta import Lean.Elab.InfoTree.Basic public meta import Lean.MetavarContext public meta import Rel.Run.Lang.Expand public meta import Lean.Message public meta import Lean.ResolveName public meta import Lean.Data.KVMap public meta import Lean.Syntax public meta import Lean.Expr public meta import Lean.Data.SMap public meta import Lean.Level public meta import Lean.Structure public meta import Lean.Data.DeclarationRange public meta import Lean.PrivateName public meta import Lean.DeclarationRange public meta import Lean.Declaration public meta import Lean.Meta.FunInfo public meta import Lean.Elab.Command.Scope public meta import Lean.Data.Position public meta import Lean.Data.PersistentHashMap public meta import Lean.Meta.Basic public meta import Lean.Elab.Term.TermElabM public meta import Lean.Elab.InfoTree.Main public meta import Lean.Attributes public meta import Lean.Util.Sorry public meta import Lean.EnvExtension public meta import Lean.Elab.InfoTree.Types public meta import Lean.CoreM public meta import Lean.MonadEnv public meta import Lean.Data.Name public meta import Lean.Log public meta import Lean.Data.Options public meta import Lean.Data.NameMap.Basic public meta import Lean.LocalContext public meta import Lean.Environment public meta import Lean.Exception public meta import Lean.Elab.Command public meta import Lean.Parser.Extension public meta import Lean.Data.PersistentArray public meta import Lean.Elab.InfoTree.Util @[expose] public section

/-! The Rel constants of a program written as Lean declarations (`doc/rel-lean-subset.zh.typ` §4, §6), the vocabulary
    check on their elaborated statements and bodies, and the linter of a program module. A `rel_module`'s
    declarations are Rel and carry no attribute; `@[rel law]` marks a base law outside `Rel.Programs`, and
    `@[rel]`/`@[rel den]` mark a Rel declaration outside a `rel_module`. -/

namespace Rel.Lang
open Lean Meta Elab Command

/-- Each `@[rel]` constant, and whether it is a base law (`@[rel law]`: its body or proof is free Lean). -/
meta initialize relExt : SimplePersistentEnvExtension (Name × Bool) (NameMap Bool) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, b) => m.insert n b
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, b) => m.insert n b) m) {} }

meta def relKind? (env : Environment) (n : Name) : Option Bool := (relExt.getState env).find? n

/-- The theorems marked `@[rel den]`: a program's theorem about its own `@[rel]` definitions proved by a plain Lean
    proof (the old `by Tm.X_den` rows, a pointwise argument under the denotation); the linter takes it as a leaf. -/
meta initialize denExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {} }

/-- The modules that declared themselves a Rel program by `rel_module`, in any directory. -/
meta initialize relModExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {} }

/-- The theorems `L₁ ≫ … ≫ Lₖ = R₁ ≫ … ≫ Rₙ` (`@[rel_fuse]`) by which `#rel_compile` runs a composite `L₁ ≫ … ≫ Lₖ` as the
    rows `Rᵢ` (`Row.x` or a prelude word that is a row, as `rel` reads each) given the `Lⱼ`'s relation arguments in order:
    a fused row tied by its theorem to the composite it computes, never a name the compiler matches. -/
initialize fuseExt : SimplePersistentEnvExtension Name (List Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun l n => n :: l, addImportedFn := fun as => as.foldl (· ++ ·.toList) [] }

initialize registerBuiltinAttribute {
  name := `rel_fuse
  descr := "a theorem `L₁ ≫ … ≫ Lₖ = R₁ ≫ … ≫ Rₙ` by which #rel_compile runs the composite on the left as the rows on the right"
  add := fun n _ _ => modifyEnv (fuseExt.addEntry · n) }

/-- The module declaring `n`: an imported one, or the main module. -/
meta def modOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule

/-- A Rel constant: marked `@[rel]`, or declared in a `rel_module`. -/
meta def isRel (env : Environment) (n : Name) : Bool :=
  (relKind? env n).isSome || (relModExt.getState env).contains (modOf env n)

/-- A structure declared under `Rel.Core` (`InitialAlgebra`, `RelObj`). -/
meta def isCoreStruct (env : Environment) (s : Name) : Bool := isStructure env s && (`Rel.Core).isPrefixOf (modOf env s)

/-- A Core class-level constant: `n` or its namespace is a structure declared under `Rel.Core` (`DivisionAllegory.thin`,
    `RelObj.of`), or `n` names an instance of one (`Lang.listSnoc : Core.InitialAlgebra …`, whose `alpha` is the snoc
    algebra; decision E); read from the declarations, so a new Core structure is vocabulary with no list to extend. -/
meta def isCore (env : Environment) (n : Name) : Bool :=
  [n, n.getPrefix].any (isCoreStruct env) ||
    ((env.find? n).bind (·.type.getForallBody.getAppFn.constName?)).any (isCoreStruct env)

/-- Each module's declarations for its importers, `(c, written)`: those written in the source (with a range) in source
    order, then those a command generated (none), since Lean exports `declRangeExt` to no importer on the command line
    and `constNames` is sorted by name. Names only, so an edit inside a body keeps the `.olean`. -/
meta initialize declOrderExt : PersistentEnvExtension (Name × Bool) Unit Unit ←
  registerPersistentEnvExtension {
    mkInitial := pure (), addImportedFn := fun _ => pure (), addEntryFn := fun _ _ => ()
    exportEntriesFnEx := fun env _ =>
      let ranges := declRangeExt.toPersistentEnvExtension.getState env
      let pos (n : Name) := ((ranges.find? n).map fun r => (r.range.pos.line, r.range.pos.column)).getD (0, 0)
      let own := env.constants.map₂.foldl (fun a n _ => a.push n) #[]
      -- written: as `declsIn` reads it, a declaration `declRangeExt` holds
      let written := (own.filter ranges.contains).qsort fun a b => (pos a).1 < (pos b).1 || ((pos a).1 == (pos b).1 && (pos a).2 < (pos b).2)
      let gen := (own.filter (!ranges.contains ·)).qsort Name.quickLt
      let all := written.map (·, true) ++ gen.map (·, false)
      -- an importer sees at the exported level only the declarations the module exports
      let pub := all.filter ((env.setExporting true).contains ·.1)
      { exported := pub, server := pub, «private» := all } }

/-- The declarations of the module `M` (the main one or an imported one) written in its source, in source order,
    those of the main module cut to the start positions `keep` accepts, auxiliary ones left out: internal names
    (matchers, `_proof`), constructors and recursors, and what a command generated (no range of its own). A
    declaration of an imported module with no record in its `declOrderExt` is an error naming it. -/
meta def declsIn (M : Name) (keep : Option (Position → Bool) := none) : CommandElabM (Array (Name × ConstantInfo)) := do
  let env ← getEnv
  let main := M == env.mainModule
  unless main || keep.isNone do throwError "declsIn: {M} is imported; its declarations have no positions to cut by"
  let (consts, order) : List (Name × ConstantInfo) × NameMap (Option Nat) ← if main then pure (env.constants.map₂.toList, {}) else
    let some i := env.getModuleIdx? M | throwError "declsIn: {M} is neither the main module nor imported"
    let some d := env.header.moduleData[i.toNat]? | throwError "declsIn: no module data for the imported {M}"
    pure ((d.constNames.zip d.constants).toList, (declOrderExt.getModuleEntries env i).zipIdx.foldl
      (fun m ((n, w), j) => m.insert n (if w then some j else none)) {})
  let mut out := #[]
  for (c, info) in consts do
    -- a `private` declaration's name is internal only by its `_private` prefix: read the name it was written with
    if (privateToUserName c).isInternalDetail then continue
    if info matches .ctorInfo _ | .recInfo _ then continue
    -- a `notation`/`infixl` declares its parser under the syntax kind it adds: Lean's syntax, no Rel declaration
    if Parser.isValidSyntaxNodeKind env c then continue
    -- an auxiliary recursor or `noConfusion` stands at its type, as `findDeclarationRanges?` places it
    let k := if isAuxRecursor env c || isNoConfusion env c then c.getPrefix else c
    if main then
      -- Lean records a range for each written declaration: one with none a command generated (`prog.sort.body`)
      unless declRangeExt.contains env k do continue
      let some dr ← findDeclarationRanges? k | throwError "declsIn: the written `{c}` of {M} has no source range"
      let p := dr.range.pos
      if (keep.getD fun _ => true) p then out := out.push (p.line, p.column, c, info)
    else
      let some j := order.find? k | throwError "declsIn: `{c}` of {M} has no record in its module's declaration order \
        (`declOrderExt`): {M} was built without `Rel.Lang.RelAttr`"
      if let some j := j then out := out.push (j, 0, c, info)
  -- `map₂` is a hash map and `constNames` sorted by name: neither order is the source order
  return (out.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)).map (·.2.2)

/-- The source positions of the file `fm` that lie in the byte range `rng`. -/
meta def before (fm : FileMap) (rng : Lean.Syntax.Range) (p : Position) : Bool := rng.contains (fm.ofPosition p)

/-- `rel_module`: this module is a Rel program, wherever it lives; every declaration after it is Rel, unmarked, and
    checked by `progLinter`. It precedes every declaration, since one before it would go unchecked. -/
syntax (name := relModule) "rel_module" : command

@[command_elab relModule] meta def elabRelModule : CommandElab := fun stx => do
  let env ← getEnv
  let before ← declsIn env.mainModule (some (before (← getFileMap) ⟨0, stx.getPos?.getD 0⟩))
  unless before.isEmpty do
    logErrorAt stx m!"rel_module: {(before.map (·.1)).qsort Name.lt} are declared before it and go unchecked; put `rel_module` first"
  modifyEnv (relModExt.addEntry · env.mainModule)

/-- The operators and connectives a Rel term uses besides `@[rel]` constants (§6). -/
meta def coreVocab : List Name :=
  [``Relation.Comp, ``flip, ``Eq, ``LE.le, ``Min.min, ``Max.max, ``Bot.bot, ``Top.top, ``SDiff.sdiff, ``Compl.compl,
   ``HAdd.hAdd, ``And, ``Or, ``Not, ``Iff, ``_root_.Rel,
   -- the sum relator's map as Mathlib names it, the `rel_norm` form of `[R inl, S inr]` (decision E)
   ``Sum.LiftRel,
   -- a function as its relation: `graph I.alpha` is the algebra `α` of a Core `InitialAlgebra` (decision E)
   ``Rel.Core.Rel.graph,
   -- the adjunction of two orders, as Mathlib names it (owner F, 2026-12-16)
   ``GaloisConnection,
   -- the class-level spelling of a hom, `≫` and `𝟙` (a law over `[Allegory C]`), as `Relation.Comp`/`Eq` are the root's
   ``Quiver.Hom, ``CategoryTheory.CategoryStruct.comp, ``CategoryTheory.CategoryStruct.id]

/-- The byte of a Char literal `'a'` written at the `char` atom: `Char.toUInt8 (Char.ofNat k)`, `k` a raw natural literal
    below 256 (the coercion `Rel.Prog` declares applied to what Lean elaborates `'a'` to); `Char.ofNat` of any other
    term, or a code point no byte holds, is none (owner A, 2026-12-17). -/
meta def charLit? (e : Lean.Expr) : Option Nat := match e.consumeMData.getAppFnArgs with
  | (``Char.toUInt8, #[c]) => match c.consumeMData.getAppFnArgs with
    | (``Char.ofNat, #[k]) => k.consumeMData.rawNatLit?.filter (· < 256)
    | _ => none
  | _ => none

/-- The constants of `e` outside `ok`. An instance or a proof argument is skipped by its binder, not by its name: it
    is chosen by its type (a proof is irrelevant), which is itself read. -/
meta partial def offVocab (ok : Name → Bool) (e : Lean.Expr) : StateRefT (Array Name) MetaM Unit := do
  -- An `optParam`/`autoParam`/`outParam` wrapper (and an autoParam's tactic syntax) is elaborator data, not vocabulary.
  let e' := e.consumeTypeAnnotations
  unless e' == e do return ← offVocab ok e'
  match e with
  | .const n _ => unless ok n do modify (·.push n)
  | .app .. =>
    -- a Char literal is admitted whole, as a number literal is by `OfNat.ofNat`; its parts are no vocabulary alone
    if (charLit? e).isSome then return
    let f := e.getAppFn
    let args := e.getAppArgs
    offVocab ok f
    let info ← getFunInfoNArgs f args.size
    let mut i := 0
    for a in args do
      -- an instance reached as an explicit argument (`Lattice.toSemilatticeInf` handed to a parent projection) is
      -- chosen by its type as well
      -- an implicit type (`Relation.Comp`'s carrier) or Core structure (the relator of `(listSnoc A).alpha`) is the
      -- object a relation lives at, not a relation; any other implicit may be written (`(R := …)`) and is read
      let t ← inferType a
      let obj := fun _ : Unit => do
        let t ← whnfR t
        pure (t.isSort && !t.isProp || t.getAppFn.constName?.any (isCoreStruct (← getEnv)))
      unless (info.paramInfo[i]?.map fun p => p.isInstImplicit || p.isProp).getD false || (← isClass? t).isSome ||
          (!(info.paramInfo[i]?.map (·.isExplicit)).getD true && (← obj ())) do offVocab ok a
      i := i + 1
  | .lam .. => lambdaTelescope e fun xs b => do
    for x in xs do
      unless (← getFVarLocalDecl x).binderInfo.isInstImplicit do offVocab ok (← inferType x)
    offVocab ok b
  | .forallE .. => forallTelescope e fun xs b => do
    for x in xs do
      unless (← getFVarLocalDecl x).binderInfo.isInstImplicit do offVocab ok (← inferType x)
    offVocab ok b
  -- `b` reads `v` through a local, as `instantiate1 v` would read it again: nested `have`s (a long list literal) were
  -- read 2^depth times
  | .letE n t v b _ => do offVocab ok t; offVocab ok v; withLetDecl n t v fun x => offVocab ok (b.instantiate1 x)
  | .mdata _ b => offVocab ok b
  | .proj _ _ b => offVocab ok b
  | _ => pure ()

/-- The vocabulary check (§6): the first part of `decl` (its statement, a definition's body) using a constant outside
    `ok`, as a rule text (no source position) and an error. -/
meta def vocabError? (decl : Name) (ok : Name → Bool) : MetaM (Option (String × MessageData)) := do
  let info ← getConstInfo decl
  let parts := [("statement", info.type)] ++ (match info with | .defnInfo d => [("body", d.value)] | _ => [])
  for (what, e) in parts do
    -- an elaboration error is already reported where it is
    if e.hasSorry then continue
    let (_, bad) ← ((offVocab ok e).run #[]).run'
    unless bad.isEmpty do
      return some (s!"its {what} uses {bad.toList.eraseDups}", m!"`{decl}`: its {what} uses {bad.toList.eraseDups}, \
        which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, \
        `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \\ ᶜ 𝟙` and the connectives")
  return none

syntax (name := rel) "rel" (&" law" <|> &" den")? : attr

meta initialize registerBuiltinAttribute {
  name := `rel
  descr := "a declaration of a Rel program (`@[rel]`), a base law a program may cite (`@[rel law]`), or a program \
    theorem proved by a plain Lean proof (`@[rel den]`)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "@[rel] `{decl}`: the name table is global; drop `local`/`scoped`"
    let law := (stx.find? (·.isToken "law")).isSome
    let env ← getEnv
    if (stx.find? (·.isToken "den")).isSome then
      unless wasOriginallyTheorem env decl do
        throwError "@[rel den] `{decl}`: only a theorem is proved by a plain Lean proof; a definition is `@[rel]`"
      modifyEnv (denExt.addEntry · decl)
    if law && (`Rel.Programs).isPrefixOf env.mainModule then
      throwError "@[rel law] `{decl}`: the program module {env.mainModule} cites base laws and declares none; \
        prove it by a calc as `@[rel] theorem`, or move it to a law module outside `Rel.Programs`"
    unless law do
      if (relModExt.getState env).contains env.mainModule then
        throwError "@[rel] `{decl}`: the declarations of the rel_module {env.mainModule} are Rel without it; drop \
          the attribute"
      if let some (_, m) ← (vocabError? decl fun n => n == decl || isRel env n || isCore env n || coreVocab.contains n).run' then
        throwError m!"@[rel] {m}"
    modifyEnv (relExt.addEntry · (decl, law)) }

/-- One direction of a cited `↔` or Galois connection, as Mathlib names it, which a calc step may apply to a Rel citation
    (owner F, 2026-12-16): a connection is cited whole and used one way, never restated as two half theorems. -/
meta def directions : List Name :=
  [``Iff.mp, ``Iff.mpr, ``GaloisConnection.le_u, ``GaloisConnection.l_le, ``GaloisConnection.le_iff_le]

/-- The head of the smallest term the info trees record from the start of `t` over all of it (`t` itself, or the
    application `t` heads, which is all an applied projection records): the constant it applies (`Iff.mp`), or for a
    primitive projection its structure field (`Iff.mp` again). -/
meta def elabHeads (t : Syntax) : CommandElabM (Array Name) := do
  let env ← getEnv
  let some r := t.getRange? | return #[]
  let hs := (← getInfoTrees).foldl (init := #[]) fun acc tree => tree.foldInfo (init := acc) fun _ i acc =>
    match i with
    | .ofTermInfo ti => match ti.stx.getRange? with
      | some q => if q.start != r.start || q.stop < r.stop then acc else
        match ti.expr.consumeMData.getAppFn.consumeMData with
        | .const c _ => acc.push (q.stop, c)
        | .proj s k _ => match (getStructureFields env s)[k]? with | some f => acc.push (q.stop, s ++ f) | none => acc
        | _ => acc
      | none => acc
    | _ => acc
  let some m := hs.foldl (fun m (p, _) => some (match m with | some m => min m p | none => p)) none | return #[]
  return hs.filterMap fun (p, c) => if p == m then some c else none

/-- `t` resolved as a global name in the scope it was written in, read off the info trees' context of the
    smallest term around it: an `open … in` is closed before the linter runs, where `resolveGlobalName` would miss it. -/
meta def resolveIn (t : Syntax) : CommandElabM (List (Name × List String)) := do
  let some r := t.getRange? | resolveGlobalName t.getId
  let cs := (← getInfoTrees).foldl (init := #[]) fun acc tree => tree.foldInfo (init := acc) fun ci i acc =>
    match i.stx.getRange? with
    | some q => if q.start ≤ r.start && r.stop ≤ q.stop then acc.push (q.stop.byteIdx - q.start.byteIdx, ci) else acc
    | none => acc
  let some (_, ci) := cs.foldl (fun m c => match m with | some m => some (if c.1 < m.1 then c else m) | none => some c)
    none | resolveGlobalName t.getId
  return ResolveName.resolveGlobalName ci.env ci.options ci.currNamespace ci.openDecls t.getId

/-- The identifiers of `stx`: the names a `fun` binds. -/
meta partial def idsOf (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  if stx.isIdent then acc.push stx.getId else stx.getArgs.foldl (fun a s => idsOf s a) acc

/-- The names a signature binds: a proof term may cite them as hypotheses. -/
meta partial def binderIds (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  if stx.isOfKind ``Parser.Term.explicitBinder || stx.isOfKind ``Parser.Term.implicitBinder ||
      stx.isOfKind ``Parser.Term.strictImplicitBinder then
    stx[1].getArgs.foldl (fun a i => if i.isIdent then a.push i.getId else a) acc
  else stx.getArgs.foldl (fun a s => binderIds s a) acc

/-- A calc step's proof `t` (§6): built from `@[rel]` constants, hypotheses and `rfl`, a tactic only as
    `by rel_step [d, …] h` with each `d` a `@[rel]` constant. -/
meta partial def checkStep (fail : Syntax → String → MessageData → CommandElabM Unit) (rel : Name → Bool) (thm : Name)
    (locals : Array Name) (t : Syntax) : CommandElabM Unit := do
  let fm ← getFileMap
  let line (s : Syntax) : CommandElabM MessageData := pure <| match s.getPos? with
    | some p => m!"line {(fm.toPosition p).line}"
    | none => m!"an unknown line"
  match t with
  | `(by rel_step [$ds,*] $h) =>
    for d in ds.getElems do
      let rs := (← resolveIn d).filterMap fun (n, fs) => if fs.isEmpty then some n else none
      unless rs.any rel do
        fail d s!"rel_step unfolds {d.getId}, which is no Rel definition"
          m!"`{thm}`, calc step at {← line d}: `rel_step` unfolds `{d.getId}`, which resolves to \
            {if rs.isEmpty then "no constant" else toString rs}, no Rel definition"
    checkStep fail rel thm locals h
  | _ =>
    if t.isOfKind ``Lean.calc then
      fail t "a calc inside a step" m!"`{thm}`, calc step at {← line t}: a calc inside a step; flatten it into the chain, or prove \
        the side fact as its own theorem and cite it"
    else if t.isOfKind ``Parser.Term.byTactic then
      fail t "a tactic other than rel_step" m!"`{thm}`, calc step at {← line t}: a step is a cited Rel theorem or \
        `by rel_step [d, …] h`; no other tactic"
    else if t.isIdent then
      unless locals.contains t.getId.getRoot do
        -- an identifier that resolves to no constant where it was written is an error, never a pass
        let rs := (← resolveIn t).map (·.1)
        unless rs.any fun n => n == ``rfl || rel n || directions.contains n do
          fail t s!"cites {rs}, which is no Rel declaration"
            m!"`{thm}`, calc step at {← line t}: `{t.getId}` resolves to \
              {if rs.isEmpty then "no constant" else toString rs}, no Rel declaration"
    -- the term forms §6 admits: a citation applied to arguments (named ones too), parentheses, `_`,
    -- type ascriptions `(x : T)`, explicit `@f`, order sections `(· ≤ ·)`, Rel/Core projections and dot-idents,
    -- and overloaded Rel notation; any other built-in form (`fun`, `⟨…⟩`, `show`, bare `·`) is a bare Lean term,
    -- while Rel notation is recursed into
    else if t.isOfKind ``Parser.Term.app then
      checkStep fail rel thm locals t[0]
      for a in t[1].getArgs do
        checkStep fail rel thm locals (if a.isOfKind ``Parser.Term.namedArgument then a[3] else a)
    else if t.isOfKind ``Parser.Term.paren then checkStep fail rel thm locals t[1]
    else if t.isOfKind ``Parser.Term.typeAscription then
      checkStep fail rel thm locals t[1]
      checkStep fail rel thm locals t[3]
    else if t.isOfKind ``Parser.Term.explicit then
      checkStep fail rel thm locals t[1]
    else if (t.isOfKind `«term_≤_» || t.isOfKind `«term_≥_» || t.isOfKind `«term_<_» || t.isOfKind `«term_>_») &&
        t.getNumArgs == 3 && t[0].isOfKind ``Parser.Term.cdot && t[2].isOfKind ``Parser.Term.cdot then
      pure ()
    -- `Core.RelObj.{0}`: the constant at a universe the normal form no longer pins
    else if t.isOfKind ``Parser.Term.explicitUniv then checkStep fail rel thm locals t[0]
    -- `(h).1`, `(h).mpr`, `(h).le_u`: one direction of the cited `h`, read off what the projection elaborated to
    -- (`Iff.mp`, never `And.left`): the field name alone does not say whether `h` is an `↔`; or a field of a Core
    -- structure (`(listSnoc A).alpha`), Core vocabulary as its name is; or a non-theorem Rel projection (`.El`, `.L`)
    else if t.isOfKind ``Parser.Term.proj then
      let hs ← elabHeads t
      let env ← getEnv
      unless hs.any fun h => directions.contains h || isCore env h || (isRel env h && !wasOriginallyTheorem env h) do
        fail t s!"projects to {hs.toList.eraseDups}, which is no direction of an ↔ or a Galois connection"
          m!"`{thm}`, calc step at {← line t}: `{t}` elaborates to {toString hs.toList.eraseDups}, no direction of an `↔` or a \
            Galois connection ({toString directions})"
      checkStep fail rel thm locals t[0]
    else if t.isOfKind ``Parser.Term.dotIdent then
      let hs ← elabHeads t
      let env ← getEnv
      unless hs.any fun h => isCore env h || (isRel env h && !wasOriginallyTheorem env h) do
        fail t s!"dot-identifier {t} elaborates to {hs.toList.eraseDups}, which is no Rel declaration"
          m!"`{thm}`, calc step at {← line t}: `{t}` elaborates to {toString hs.toList.eraseDups}, no Rel declaration"
    else if t.isOfKind choiceKind then
      let relBranches := t.getArgs.filter fun a => !(`Lean.Parser.Term).isPrefixOf a.getKind
      if !relBranches.isEmpty && (← elabHeads t).any rel then
        for s in relBranches do checkStep fail rel thm locals s
      else
        for s in t.getArgs do checkStep fail rel thm locals s
    else if t.isOfKind ``Parser.Term.hole then pure ()
    else if (`Lean.Parser.Term).isPrefixOf t.getKind then
      fail t s!"{t.getKind} is a bare Lean term" m!"`{thm}`, calc step at {← line t}: `{t.getKind}` is a bare Lean term; a step is a cited Rel \
        theorem applied to Rel terms, or `by rel_step [d, …] h`"
    else for s in t.getArgs do checkStep fail rel thm locals s

/-- The qualified identifiers of `stx`, each a candidate for a prelude word written with its namespace. A
    double-backquoted name literal names the declaration itself and is no use of the word, so it is skipped. -/
meta partial def qualifiedIds (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  if stx.isOfKind ``Parser.Term.doubleQuotedName then acc
  else if stx.isIdent && stx.getId.getNumParts > 1 then acc.push stx
  else stx.getArgs.foldl (fun a s => qualifiedIds s a) acc

meta register_option rel.coreCheck : Bool := {
  defValue := false
  descr := "check this Rel.Core module's theorems as rel_module rows, recording into coreLog (the relcore gate)" }

/-- What a `rel.coreCheck` run recorded: each theorem the linter checked (`none`) and each rule it fails (`some`). -/
meta initialize coreLog : IO.Ref (Array (Name × Option String)) ← IO.mkRef #[]

/-- The `@[rel law]` names of the whole package, which a Rel.Core module cannot import: the relcore gate sets them. -/
meta initialize coreLaws : IO.Ref NameSet ← IO.mkRef {}

/-- The program-module linter; the obligations are the declarations each command adds, not the marked ones. In a
    `rel_module` every declaration is Rel: its statement and body pass the vocabulary check, a theorem is proved by one
    `calc` and is no one-step calc restating one theorem or definition. A module under `Rel.Programs` is a
    `rel_module`. The program `#rel_compile` made is admitted by the registry entry it writes (`Expand.relRegistry`). -/
meta def progLinter : Linter where
  run := fun stx => do
    let env ← getEnv
    -- in every module: a prelude word is written bare (owner 2026-12-15); the prelude's alias `Rel.w` resolves it
    for s in qualifiedIds stx do
      for (n, fs) in ← resolveIn s do
        let w := n.replacePrefix `Rel.Prelude .anonymous
        if fs.isEmpty && (`Rel.Prelude).isPrefixOf n && (env.getModuleIdxFor? n).isSome && s.getId.getNumParts > w.getNumParts then
          logErrorAt s m!"`{s.getId}` is the prelude word `{w}`; write it bare: the prelude is the language's built-in \
            vocabulary"
    -- `rel.coreCheck` (the relcore gate): a Rel.Core module's theorems are checked as rel_module rows
    let core := rel.coreCheck.get (← getOptions)
    if core && !(`Rel.Core).isPrefixOf env.mainModule then
      throwError "rel.coreCheck: {env.mainModule} is no Rel.Core module"
    let marked := core || (relModExt.getState env).contains env.mainModule
    let prog := (`Rel.Programs).isPrefixOf env.mainModule
    unless marked || prog do return
    let some rng := stx.getRange? | return
    -- the program `#rel_compile` made is admitted by its registry entry
    let made := stx.isOfKind `Rel.Lang.Compile.relCompile
    let decls := (← declsIn env.mainModule (some (before (← getFileMap) rng))).filter fun (c, _) =>
      !(made && (Expand.relRegistry.getState env).progs.any (·.1 == c))
    if !marked then
      for (c, _) in decls do
        logErrorAt stx m!"`{c}` is declared in the program module {env.mainModule}, which has no `rel_module`"
      return
    let laws ← coreLaws.get
    -- a Core class-level definition (`dom`, `est`) is Rel as in the vocabulary (owner D, 2026-12-15); a Core law is
    -- cited once marked `@[rel law]` (doc :202). Under `rel.coreCheck` every Rel.Core declaration is Rel, as a
    -- rel_module's are, and the package's `@[rel law]` names, which the Core module cannot import, are `coreLaws`.
    -- a term argument of a citation may use the vocabulary a statement does (`Sum.LiftRel`, `graph`)
    let rel := fun n => isRel env n || (isCore env n && !wasOriginallyTheorem env n) || coreVocab.contains n ||
      core && (laws.contains n || (`Rel.Core).isPrefixOf (modOf env n))
    -- under `rel.coreCheck` a failure is recorded for the gate, with a rule text free of line numbers
    let fail (thm : Name) (s : Syntax) (rule : String) (m : MessageData) : CommandElabM Unit :=
      if core then coreLog.modify (·.push (thm, some rule)) else logErrorAt s m
    let mut thms : Array Name := #[]
    for (c, info) in decls do
      if core then
        -- the obligations are the theorems; a Core definition is pointwise by design (`Rel.comp`)
        unless wasOriginallyTheorem env c do continue
        coreLog.modify (·.push (c, none))
      if let some (r, m) ← liftTermElabM (vocabError? c fun n => rel n || isCore env n || coreVocab.contains n) then
        fail c stx r m
      if wasOriginallyTheorem env c then thms := thms.push c
    for thm in thms do
      -- a Rel theorem is written as one: one a `structure`, `instance` or attribute generated is reported, never skipped
      let some d := stx.find? (·.isOfKind ``Parser.Command.theorem) | do
        fail thm stx "declared by no `theorem` command" m!"`{thm}`: a Rel theorem is declared by `theorem`"
      let locals := binderIds d[2] ((← getScope).varDecls.foldl (fun a b => binderIds b.raw a) #[])
      let v := d[3]
      let calcSteps (locals : Array Name) (c : Syntax) : CommandElabM Unit := do
        unless c[1][0][1].isNone do checkStep (fail thm) rel thm locals c[1][0][1][1]
        for s in c[1][1].getArgs do checkStep (fail thm) rel thm locals s[2]
      -- a Galois connection is proved by Mathlib's constructor from its unit and counit, B&dM's (and Mathlib's
      -- `monotone_intro`) reading of an adjunction of orders: each argument `fun xs =>` a step or a calc (owner F)
      let gal := v.isOfKind ``Parser.Command.declValSimple && v[1].isOfKind ``Parser.Term.app &&
        (← getConstInfo thm).type.getForallBody.isAppOf ``GaloisConnection &&
        (← resolveIn v[1][0]).any (·.1 == ``GaloisConnection.monotone_intro)
      if gal then
        for a in v[1][1].getArgs do
          let a := if a.isOfKind ``Parser.Term.paren then a[1] else a
          match a with
          | `(fun $bs* => $b) =>
            let ls := locals ++ bs.foldl (fun acc x => idsOf x.raw acc) #[]
            if b.raw.isOfKind ``Lean.calc then calcSteps ls b else checkStep (fail thm) rel thm ls b
          | _ => fail thm a "a monotone_intro argument other than fun xs => a step or a calc" m!"`{thm}`: each \
              argument of `GaloisConnection.monotone_intro` is `fun xs =>` a calc step or a calc"
        continue
      unless v.isOfKind ``Parser.Command.declValSimple && v[1].isOfKind ``Lean.calc do
        fail thm v "not proved by one calc" m!"`{thm}`: a Rel theorem is proved by one `calc` (`:= calc …`)"
        continue
      let steps := v[1][1]
      calcSteps locals v[1]
      -- one step that cites one theorem restates it (no one-liner wrappers); a `rel_step` unfolding is a real step
      if marked && steps[1].getArgs.isEmpty && !steps[0][1].isNone then
        let t := steps[0][1][1]
        -- one step unfolding definitions to `rfl` restates them: the use site unfolds them itself
        if let `(by rel_step [$ds,*] rfl) := t then
          fail thm v s!"a one-step calc rel_step {ds.getElems.map (·.getId)} rfl" m!"`{thm}`: a one-step calc \
            `rel_step [{ds.getElems.map (·.getId)}] rfl` holds by definition; delete `{thm}` and unfold at the use \
            (`by rel_step [{ds.getElems.map (·.getId)}] …`)"
        -- `by rel_step [] h` only normalises `h`: it restates `h` as much as citing it does
        let t : Syntax := match t with | `(by rel_step [] $h) => h | t => t
        let hd := if t.isOfKind ``Parser.Term.app then t[0] else t
        if hd.isIdent && (← resolveIn hd).any (fun (n, fs) => fs.isEmpty && rel n) then
          fail thm v s!"a one-step calc restating {hd.getId}"
            m!"`{thm}`: a one-step calc citing `{hd.getId}` restates it; delete `{thm}` and cite `{hd.getId}`"

meta initialize addLinter progLinter

end Rel.Lang
