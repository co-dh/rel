module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public meta import Lean.Meta.InferType
public meta import Lean.Meta.Match.MatcherInfo
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.NoncomputableAttr
public meta import Lean.Compiler.Old

/-! The run-only linter: in a module under `Rel.Run`, an executable declaration may not reach the representation of an
encoded column except through the `@[extern]` kernels. A linter and not visibility, because every kernel body is its
exposed specification and has to name `Rel.Enc.foR`. Names are literals without resolution: this module is imported by
the one that defines them. -/

public meta section

namespace Rel.RunOnly
open Lean Elab Command Meta

/-- The representation's constructors and eliminators, and the cast that goes round them. -/
def prims : Array Name := #[`Rel.Enc.foR, `Rel.Enc.casesOn, `Rel.Enc.rec, `Rel.Enc.recOn, `Rel.Enc.ctorIdx,
  `Rel.Enc.noConfusion, `Rel.Enc.ctorElim, `Rel.Enc.foR.elim, `Rel.Enc.pos.elim, `unsafeCast]

/-- They pack or unpack Lean's own dense data and never touch the column format: callable from run. -/
def packers : Array Name := #[`Rel.Column.pushBits, `Rel.Kernel.packOf, `Rel.Column.bitsAt, `Rel.Column.bitAt,
  `Rel.Column.bitsOf, `Rel.Column.ones, `Rel.Column.packIds]

/-- Kernel defs a Run module may call though they read an `Enc`: `Enc.isPos` reads one tag in O(1) and decodes
nothing (owner decision Z, 2026-12-17); `Kernel.foROk` reads the metadata and the pack's size, no element, the test
`Db.ownMap` makes of a file, made of a literal's cell bounds (`cellsLayoutK`). -/
def allowed : Array Name := #[`Rel.Enc.isPos, `Rel.Kernel.foROk]

/-- The constants of `e` that survive erasure: no type, no proof, no binder type. -/
partial def runtimeConsts (e : Expr) : StateRefT NameSet MetaM Unit := do
  if (← isProof e) || (← isTypeFormer e) then return
  match e with
  | .const n _ => modify (·.insert n)
  | .app f a => runtimeConsts f; runtimeConsts a
  | .lam .. => lambdaTelescope e fun _ b => runtimeConsts b
  | .letE n t v b _ => runtimeConsts v; withLetDecl n t v fun x => runtimeConsts (b.instantiate1 x)
  | .mdata _ b => runtimeConsts b
  | .proj _ _ b => runtimeConsts b
  | _ => pure ()

/-- Whether some prefix of `n` is compiler-made: a `match_1.splitter` is as internal as its `match_1`. -/
def internal : Name → Bool
  | .anonymous => false
  | n@(.str p _) => n.isInternalDetail || internal p
  | n@(.num p _) => n.isInternalDetail || internal p

/-- A compiler helper: walked from the declaration that owns it, never reported by its own name. A private name is
internal by its prefix alone, so the test reads the name the user wrote. -/
def helper (c : Name) : MetaM Bool := return internal (privateToUserName c) || (← isMatcher c)

/-- Why the kernel constant `c` is refused, or `none`. Not only `defnInfo`: a body a `module` does not expose is an
axiom to its importers, and a `partial` reader is opaque. -/
def refused (env : Environment) (c : Name) : Option String := do
  let mod ← env.header.moduleNames[(← env.getModuleIdxFor? c).toNat]?
  guard ((`Rel.Kernel).isPrefixOf mod || (`Rel.KernelSpec).isPrefixOf mod)
  let ci ← env.find? c
  guard (ci matches .defnInfo _ | .axiomInfo _ | .opaqueInfo _)
  guard (!isExtern env c && !packers.contains c && !allowed.contains c)
  let ts := ci.type.getUsedConstants
  guard ((`Rel.Column).isPrefixOf c || ts.contains `Rel.Enc || ts.contains ``ByteArray)
  return s!"a non-extern def of {mod} that reads or builds a column"

/-- The refused constants that running `c` reaches through compiler helpers of any module. What runs for `c` is its
value, its `implemented_by` target and, for a `partial def`, its `_unsafe_rec` body. Without `erase` the value's types
and proofs count too: a superset found without type inference. -/
partial def reach (erase : Bool) (c : Name) (path : List Name) :
    StateRefT (Array (Name × String × List Name)) MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? c | return
  let mut cs : NameSet := {}
  if let some v := (match ci with | .defnInfo d => some d.value | .opaqueInfo d => some d.value | _ => none) then
    cs ← if erase then (·.2) <$> (runtimeConsts v).run {} else pure (v.getUsedConstants.foldl (·.insert ·) {})
  if let some impl := Compiler.getImplementedBy? env c then cs := cs.insert impl
  if env.contains (Compiler.mkUnsafeRecName c) then cs := cs.insert (Compiler.mkUnsafeRecName c)
  for u in cs do
    if u == c then continue
    if prims.contains u then
      modify (·.push (u, "a constructor or eliminator of the column representation", path))
    else if (← helper u) then
      unless path.contains u do reach erase u (u :: path)
    else if let some why := refused env u then modify (·.push (u, why, path))

/-- The module prefixes of this package a Run module may import: a wrapper elsewhere would run unchecked. -/
def runImports : List Name := [`Rel.Run, `Rel.Kernel, `Rel.KernelSpec, `Rel.Core]

/-- Runs once, on the module's terminal command: every constant of the module is then in `map₂`, so each is checked
once with no state kept between commands (a per-command pass folds the whole map each time). -/
def lint : Linter where
  run := fun stx => do
    unless Parser.isTerminalCommand stx do return
    let env ← getEnv
    unless (`Rel.Run).isPrefixOf env.header.mainModule do return
    -- every other root is the toolchain's: the package has no `require`
    for i in env.header.imports do
      if (`Rel).isPrefixOf i.module && !runImports.any (·.isPrefixOf i.module) then
        logError m!"run-only: `{env.header.mainModule}` imports `{i.module}`: a Run module imports only \
          {runImports} and the toolchain."
    -- erasing infers the type of every subterm, so only a decl with a candidate pays for it
    let candidates ← liftTermElabM do
      (env.constants.map₂.foldl (fun acc n _ => acc.push n) #[]).filterM fun n => do
        -- a spec def has no code (the compiler refuses its computable callers), a helper is walked from its owner
        if isNoncomputable env n || (← helper n) then return false
        return !(← (reach false n []).run #[]).2.isEmpty
    for n in candidates do
      let (_, hits) ← liftTermElabM <| (reach true n []).run #[]
      for (u, why, path) in hits do
        let via := if path.isEmpty then "" else s!" (through {path.reverse})"
        logError m!"run-only: `{privateToUserName n}` runs `{u}`{via}: {why}. A Run module calls only the \
          @[extern] kernels: read a column with kgather/kscan, build one with Coc.encode, or state the def \
          `noncomputable` if it is a specification no program runs. See doc/rel-architecture.zh.typ, section run-only."

initialize addLinter lint

end Rel.RunOnly
