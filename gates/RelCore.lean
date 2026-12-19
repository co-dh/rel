import Rel.Lang.RelAttr
import Rel.Core.Cat

/-! `make relcore`: every theorem a `Rel.Core` module declares passes the checks `rel_module` applies to a row: proved
    by one `calc`, each step a cited Rel law or `by rel_step [d, …] h`, its statement in the Rel vocabulary
    (`Rel.Lang.progLinter`). Each Core module is elaborated again from its source with `rel.coreCheck`, so the linter
    itself checks it, citing every Core declaration and the package's `@[rel]` names as a rel_module cites its own.
    Exempt: an instance on the concrete relations (`RelObj`, `_root_.Rel`) and the theorems its fields are, the
    pointwise base the class laws rest on, and a structure field, an axiom of its class. Run by `lake lean` (the package's options), not the `gates` executable, which would
    have to link RelRun; one process per module, since a process imports dynamically once (a second `importModules`
    finds no constant). Reads `REL_CORE_MOD`, the module, and `REL_LAWS`, the `@[rel]` names a Core module cannot
    import (`gates/RelLaws.lean` writes them). Writes `name|rule; …` for each theorem of the module failing to `$REL_OUT/<module>.txt`, and the exempt
    names it found, of any Core module, to `$REL_OUT/<module>.base`. -/

open Lean Elab Command Rel.Lang

/-- The value of the environment variable `var`. -/
def need (var : String) : IO String := do
  let some v ← IO.getEnv var | throw <| .userError s!"relcore: {var} is unset; run it as `make relcore`"
  return v

/-- The names in the file the environment variable `var` names, whitespace-separated, as `lake query` prints them. -/
def readNames (var : String) : IO (Array Name) := do
  let p ← need var
  return (((← IO.FS.readFile p).split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty)).toArray.map
    String.toName

/-- The theorems an instance value's fields are, through the parent structures it builds (`Allegory.mk (toX := …)`). -/
partial def fieldThms (env : Environment) (v : Lean.Expr) : Array Name :=
  let v := v.consumeMData
  if v.isLambda then fieldThms env v.bindingBody! else
  match v.getAppFn.consumeMData with
  | .const c _ => match env.find? c with
    | some (.ctorInfo _) => v.getAppArgs.foldl (· ++ fieldThms env ·) #[]
    -- a proof the structure instance abstracted (`_proof_1`) is followed to the theorem it cites
    | some (.thmInfo t) => if c.isInternalDetail then fieldThms env t.value else #[c]
    -- a theorem of a module imported at the exported level (`module`) is seen without its proof, as an axiom
    | some (.axiomInfo _) => #[c]
    | _ => #[]
  | _ => #[]

/-- The body under the leading lambdas of a theorem value. -/
partial def lamBody : Lean.Expr → Lean.Expr
  | .lam _ _ b _ => lamBody b
  | e => e

#eval show CommandElabM Unit from do
  let laws ← readNames "REL_LAWS"
  if laws.isEmpty then throwError "relcore: REL_LAWS lists no @[rel] name; gates/RelLaws.lean wrote none"
  coreLaws.set (laws.foldl (·.insert ·) {})
  let mod := (← need "REL_CORE_MOD").toName
  let opts := ((← getOptions).setBool `rel.coreCheck true).setBool `Elab.async false
  -- `processHeader` imports with `loadExts`, which refuses to run before this
  enableInitializersExecution
  let path := modToFilePath "." mod "lean"
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (header, ps, msgs) ← Parser.parseHeader inputCtx
  let (env, msgs) ← processHeader header opts msgs inputCtx (mainModule := mod)
  coreLog.set #[]
  let s ← IO.processCommands inputCtx ps (Command.mkState env msgs opts)
  let errs := s.commandState.messages.toArray.filter (·.severity == .error)
  unless errs.isEmpty do
    throwError "relcore: {mod} does not elaborate again from {path}:\n{← errs.mapM (·.toString)}"
  let env := s.commandState.env
  let log ← coreLog.get
  -- an instance on the concrete relations, and the theorems its fields are, are the pointwise base
  let insts := env.constants.map₂.toList.filter fun (c, i) => Meta.isInstanceCore env c &&
    i.type.getUsedConstants.any ([``Rel.Core.RelObj, ``_root_.Rel].contains ·)
  let base := insts.foldl (fun a (c, i) => a.push c ++ (i.value?.map (fieldThms env)).getD #[]) #[]
  -- a structure field (`Relator.map_comp`) is an axiom of its class: no proof to check
  let base := base ++ (env.constants.map₂.toList.filterMap fun (c, _) => if env.isProjectionFn c then some c else none)
  -- the obligations are the theorems written in the source, as `declsIn` takes them: a range, no internal name
  let thms := env.constants.map₂.toList.filterMap fun (c, i) =>
    if i matches .thmInfo _ && !(privateToUserName c).isInternalDetail then some c else none
  let (thms, gen) ← liftCoreM do
    let e ← getEnv; setEnv env
    let r ← thms.filterM fun c => return (← findDeclarationRanges? c).isSome
    setEnv e; return (r, thms.filter (!r.contains ·))
  -- a theorem with no source a law attribute generated (`@[relator]`'s `BiRelator.prod_map_id`) is a structure field
  -- restated at the instance's head, its value the field itself (or its `Eq.symm`): an axiom of its class as the field is
  let fieldOf (v : Lean.Expr) : Bool :=
    let v := lamBody v.consumeMData
    let v := if v.isAppOf ``Eq.symm then v.appArg! else v
    match v.getAppFn.consumeMData with
    | .const c _ => env.isProjectionFn c
    | .proj .. => true
    | _ => false
  let base := base ++ gen.filter fun c => match env.find? c with
    | some (.thmInfo t) => fieldOf t.value
    | _ => false
  let (exempt, obl) := thms.partition base.contains
  let mut out : Array String := #[]
  for c in obl do
    let rules := log.filterMap fun (n, r) => if n == c then r else none
    let rules := if log.any (· == (c, none)) then rules else rules.push "unchecked: progLinter saw no command declaring it"
    unless rules.isEmpty do out := out.push s!"{privateToUserName c}|{"; ".intercalate rules.toList.eraseDups}"
  -- a field may be a theorem of an imported Core module (`Rel.recip_mono` of `Rel.Core.Rel`): `make relcore` drops
  -- every module's `.base` names from every module's failures
  IO.FS.writeFile ((← need "REL_OUT") ++ "/" ++ mod.toString ++ ".base") ("".intercalate (base.map (s!"{privateToUserName ·}\n")).toList)
  -- what was checked, by the name the index knows: `make relcore` fails on an index theorem no run checked or exempted
  IO.FS.writeFile ((← need "REL_OUT") ++ "/" ++ mod.toString ++ ".checked")
    ("".intercalate (log.filterMap (fun (n, r) => if r.isNone then some s!"{privateToUserName n}\n" else none)).toList)
  IO.FS.writeFile ((← need "REL_OUT") ++ "/" ++ mod.toString ++ ".txt") ("".intercalate (out.qsort (· < ·) |>.map (· ++ "\n")).toList)
  IO.println s!"relcore: {mod}: {obl.length} theorems checked, {out.size} fail; exempt as the concrete instance \
    or a class axiom: {(exempt.toArray.qsort Name.lt)}"
