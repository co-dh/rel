module 


-- a definition's certificate `d.src` reads each call through its table `n.d.defs` (`Callee.Tab`, `Callee.Has`)

-- `c.den` reads a literal table (`relVLit`) and a row by its registry entry (`rowDen`)
public import Rel.Lang.LitDen
-- a prelude word that has a row (`nil`, `cat`, `snoc`) is read as the row, by its binding theorem, so it runs as one
public import Rel.Lang.PreludeBind
public import Rel.Lang.FamBody
public meta import Rel.Lang.FamBody
public meta import Rel.Lang.Plan
-- `n.c.sound` cites `Code.run_rep`
public import Rel.Lang.TabSound
public meta import Lean.Elab.Tactic.Meta
public meta import Lean.Meta.Tactic.Cbv

-- `lamElems`: the den simp drops `elems° ≫ elems` after `Λ`
 public meta import Lean.Data.OpenDecl public meta import Lean.AddDecl public meta import Rel.Kernel.Value public meta import Lean.MetavarContext public meta import Rel.Run.Lang.Schema public meta import Rel.Run.Lang.Expand public meta import Lean.Message public meta import Lean.ReducibilityAttrs public meta import Lean.ResolveName public meta import Lean.Data.KVMap public meta import Lean.Syntax public meta import Lean.Expr public meta import Std.Data.TreeMap.Basic public meta import Lean.Util.FindExpr public meta import Lean.Util.FoldConsts public meta import Rel.Run.Lang.Parse public meta import Lean.Level public meta import Rel.Run.Arith public meta import Rel.Lang.RelAttr public meta import Lean.Meta.AppBuilder public meta import Rel.Run.Core public meta import Lean.Data.DeclarationRange public meta import Lean.Meta.ForEachExpr public meta import Rel.Run.Lang.Elab public meta import Lean.DeclarationRange public meta import Rel.Run.Lang.Syntax public meta import Lean.Declaration public meta import Lean.Meta.InferType public meta import Lean.Meta.FunInfo public meta import Lean.Util.ReplaceExpr public meta import Lean.Meta.CtorRecognizer public meta import Lean.Util.MonadBacktrack public meta import Lean.Elab.Command.Scope public meta import Lean.Data.Position public meta import Lean.Data.PersistentHashMap public meta import Rel.Run.Lang.Tm public meta import Lean.Meta.Basic public meta import Lean.Elab.Term.TermElabM public meta import Lean.Compiler.NoncomputableAttr public meta import Lean.Meta.Instances public meta import Lean.EnvExtension public meta import Std.Data.TreeSet.Basic public meta import Lean.Meta.Tactic.Simp.Simproc public meta import Lean.Util.Recognizers public meta import Lean.CoreM public meta import Lean.MonadEnv public meta import Lean.Meta.Tactic.Simp.SimpTheorems public meta import Std.Data.HashMap.Basic public meta import Lean.Data.Name public meta import Lean.ToExpr public meta import Lean.Log public meta import Lean.Data.Options public meta import Lean.Data.NameMap.Basic public meta import Lean.LocalContext public meta import Lean.Environment public meta import Lean.Util.Trace public meta import Lean.Meta.Transform public meta import Lean.Exception public meta import Lean.Elab.Command public meta import Lean.Meta.WHNF public import Rel.Lang.Laws.Lambek public meta import Rel.Lang.Laws.Lambek public import Rel.Lang.PreludeRows @[expose] public section

/-! `#rel_compile n`: the declarations of a `rel_module` read as the Rel program `n` and run by the pipeline a
    `rel_program` runs (`Embed.define`: Expand, TmGen, the den proofs), one share table for the whole program
    (`doc/rel-lean-subset.zh.typ`, run path, option V). Written once, at the end of a program module. -/

namespace Rel.Lang.Compile
open Lean Meta Elab Command

/-- A declaration's Rel name: its last component (`O.N` and `M.N` are the object and the relator `N`). -/
meta def short : Name → String
  | .str _ s => s
  | n => n.toString

/-- The declarations an earlier `#rel_compile` of this module compiled, each with its program: a later command reads
    each from its program, as an opened one, and never compiles it or proves its `den` again. -/
meta initialize compiledExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (c, n) => m.insert c n
    -- per module: an imported module's declarations are its programs', reached by `open`
    addImportedFn := fun _ => {} }

/-- The programs `#rel_compile` ran on the plan (`rel_compile.plan`), each with the declarations it kept, imports
    included: a reader of a program's terms (the differential test) reads them as it ran (`Reify.planAsRan`), until
    every module runs the plan. -/
meta initialize plannedExt : SimplePersistentEnvExtension (Name × List Name) (NameMap (List Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s (n, k) => s.insert n k
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s (n, k) => s.insert n k) s) {} }

/-- Per module, until every module runs the plan: `#rel_compile` runs each closed definition's `(n.d.s).plan`. -/
meta register_option rel_compile.plan : Bool := {
  defValue := false
  descr := "#rel_compile runs each closed definition's plan (Tm.plan of its reified term), not the read's term" }

/-- A declaration another program holds: an imported `rel_module`'s, or one an earlier `#rel_compile` of this module
    compiled (`compiledExt`); a program reads it through that program, never as its own. -/
meta def elsewhere (env : Environment) (c : Name) : Bool :=
  (compiledExt.getState env).contains c ||
    (env.getModuleIdxFor? c).any fun i => (env.header.moduleNames[i.toNat]?).any (relModExt.getState env).contains

/-- The program's own declarations: those of this `rel_module` before `stx` that no earlier `#rel_compile` compiled
    (`compiledExt`), in source order, without what Lean adds (`declsIn`), instances and the programs an earlier
    `#rel_compile` made (their registry entry). -/
meta def own (stx : Syntax) (M : Name) : CommandElabM (List Name) := do
  let env ← getEnv
  unless (relModExt.getState env).contains M do
    throwErrorAt stx "#rel_compile: {M} is no `rel_module`; its program is the module's own declarations"
  let progs := (Expand.relRegistry.getState env).progs
  -- a `noncomputable` declaration is a spec no program runs: no table of its own, each use reads its body (`term`)
  -- the main module's declarations stop at the command; an imported module's are all before it
  let fm ← getFileMap
  let keep := if M == env.mainModule then some (before fm ⟨0, stx.getPos?.getD 0⟩) else none
  return ((← declsIn M keep).toList.map (·.1)).filter fun c =>
    !isInstanceCore env c && !progs.any (·.1 == c) && !isNoncomputable env c && !(compiledExt.getState env).contains c

/-- What the own declarations say of the objects beyond their `Obj` value: `uni` each universe `lo…hi`
    (object, the def `U : X ⟶ X := range lo hi`, `lo`, `hi`), `elems` each element (object, the def `a : X.El`, its value). -/
meta structure Parts where
  own : List Name
  uni : List (Name × Name × Int × Int) := []
  elems : List (Name × Name × Lean.Expr) := []
  /-- the universe parameters (`uniPos`) of the definition being read -/
  ups : List Lean.Expr := []
  /-- the constants the reader has read as a word (`word (short c)`): `laws` declares a base law by its constant, never by
      a word that only shares its last component (`Rel.Prog.range` in `K.U` beside an opened program's `range`) -/
  words : IO.Ref NameSet

/-- The base object the constant `e` names, when no program declares it: `Obj.one` the object `1 = {∗}`, a constant whose
    value is an atom (`Obj.long`, `Obj.nat`) the unbounded number object of that atom, named as written. A program's
    own object (`abbrev Num : Obj := Obj.long`) or an opened one's is read by its name instead. -/
meta def base? (e : Lean.Expr) : MetaM (Option (String × ObjDef)) := do
  let some c := e.consumeMData.constName? | return none
  let env ← getEnv
  let m := ((env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule
  if (relModExt.getState env).contains m then return none
  match (← whnfR e).getAppFnArgs with
  | (``Rel.Obj.one, #[]) => return some ("1", .elems ["∗"])
  | (``Rel.Obj.atom, #[a]) => return (atomNames.lookup (.mkSimple (short a.getAppFn.constName))).map (short c, .num ·)
  | _ => return none

/-- The universes and elements among the own declarations `own` and the imported `rel_module` declarations they use
    (an opened program's `X.U`), read off their types. -/
meta def parts (own : List Name) : MetaM Parts := do
  let env ← getEnv
  let mut ps : Parts := { own, words := ← IO.mkRef {} }
  let used ← own.flatMapM fun c => return ((← getConstInfo c).getUsedConstantsAsSet.toList)
  let imported := used.eraseDups.filter fun c => !own.contains c && elsewhere env c
  for c in own ++ imported do
    let .defnInfo i ← getConstInfo c | continue
    match i.type.consumeMData.getAppFnArgs with
    | (``Rel.Prog.Hom, #[a, b]) =>
      let some x := a.consumeMData.constName? | continue
      let (``Rel.Prog.range, #[lo, hi]) := i.value.consumeMData.getAppFnArgs | continue
      unless b.consumeMData.isConstOf x do continue
      -- a base object (`Obj.long`) has no universe of its own for `⊤(1,X)` to read: `range` on it would run as `𝟙`
      if (← base? a).isSome then
        throwError "#rel_compile: `{c}`: `range` on the base object `{x}` bounds nothing (it has no universe, so it \
          runs as 𝟙); declare the object and its universe instead: `abbrev X : Obj := {x}`, `def X.U : X ⟶ X := range lo hi`"
      let int (w : String) (k : Lean.Expr) : MetaM Int := match k.consumeMData.int? with
        | some n => pure n
        | none => throwError "#rel_compile: `{c}`: the {w} bound {k} of the universe of `{x}` is no integer literal"
      ps := { ps with uni := ps.uni ++ [(x, c, ← int "lower" lo, ← int "upper" hi)] }
    | (``Rel.Obj.El, #[a]) =>
      if let some x := a.consumeMData.constName? then ps := { ps with elems := ps.elems ++ [(x, c, i.value)] }
    | _ => pure ()
  return ps

/-- The base objects (`base?`) the own declarations `own` name, in their statements or bodies, each declared once:
    `def total : Obj.long.L ⟶ Obj.long := ⦇{((), 0)}, plus⦈` declares `obj 1 = {∗}` and `obj long`; those named in `known`
    (an opened program's) are not declared again. A universe def `X.U` (`ps.uni`) names `1`: it reads as `ran(⊤(1,X))`. -/
meta def bases (ps : Parts) (own : List Name) (known : List String) : MetaM (List Decl) := do
  -- a base two opened programs declare is declared again: their names are ambiguous, and a base is its atom's number
  -- object in every program
  let known := known.filter fun n => known.count n == 1
  let mut out : List (String × ObjDef) := []
  for c in own do
    let i ← getConstInfo c
    for k in i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[] do
      -- a functor's `1` (`PF.one`) is the object `1`
      let o ← match ps.uni.find? (·.2.1 == k) with
        | some _ => pure ``Rel.Obj.one
        | none => pure (if k == ``Rel.Lang.PF.one then ``Rel.Obj.one else k)
      unless o == ``Rel.Obj.one || (← getConstInfo k).type.isConstOf ``Rel.Obj do continue
      if let some b ← base? (mkConst o) then
        unless out.any (·.1 == b.1) || known.contains b.1 do out := out ++ [b]
  return out.map fun (n, o) => .obj {} n o

/-- The explicit arguments of `f` applied to `as`: a relation or object a Rel term writes, never an inferred one. -/
meta def explicit (f : Lean.Expr) (as : Array Lean.Expr) : MetaM (List Lean.Expr) := do
  let info ← getFunInfoNArgs f as.size
  return (as.toList.zip (info.paramInfo.toList.map (·.binderInfo.isExplicit))).filterMap fun (a, b) => if b then some a else none

/-- The operands of a right-nested `≫` chain, left to right. -/
meta partial def compSpine (b : Lean.Expr) : List Lean.Expr := match b.consumeMData.getAppFnArgs with
  | (``Relation.Comp, #[_, _, _, x, y]) => x :: compSpine y
  | _ => [b]

/-- The relations `x`'s head is applied to, in order: its explicit arguments of a type `A ⟶ B`. -/
meta def relArgs (x : Lean.Expr) : MetaM (List Lean.Expr) := do
  let x := x.consumeMData
  (← explicit x.getAppFn x.getAppArgs).filterM fun a => return (← instantiateMVars (← inferType a)).consumeMData.isAppOf ``Rel.Prog.Hom

/-- The rows the constant `c` names: `Row.x` the row `x`, a prelude declaration the rows whose constant it is. -/
meta def rowsOf (c : Name) : List Prim :=
  if c.getPrefix == `Rel.Prog.Row then prims.filter (·.sym == short c)
  else if c.getPrefix == `Rel.Prelude || c.getPrefix == `Rel.Prog then prims.filter (·.prelude.bind preludeName? == some (short c)) else []

/-- The object `e`, its object variables `vars`. -/
meta partial def oexp (d : Name) (vars : List (Lean.Expr × String)) (e : Lean.Expr) : MetaM OExp := do
  let e := e.consumeMData
  if let some x := vars.lookup e then return .var {} x
  let go := oexp d vars
  match e.getAppFnArgs with
  | (``Rel.Obj.L, #[a]) | (``Rel.Obj.arr, #[a]) => return .list (← go a)
  | (``Rel.Obj.P, #[a]) | (``Rel.Obj.set, #[a]) => return .set (← go a)
  | (``Rel.Obj.nonEmpty, #[a]) => return .nonEmpty (← go a)
  | (``Rel.Obj.Bag, #[a]) | (``Rel.Obj.bag, #[a]) => return .bag (← go a)
  | (``Rel.Obj.prod, #[a, b]) => return .prod (← go a) (← go b)
  | (``Rel.Obj.sum, #[a, b]) | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .sum (← go a) (← go b)
  -- `fix G`, `G` a declared functor (`pfExp`) at its objects
  | (``Rel.Obj.fix, #[g]) => return .fix {} (← go g)
  | (c, as) =>
    if as.isEmpty then if let some (n, _) ← base? e then return .name {} n
    -- an object law (`@[rel law]`) outside any `rel_module` written by sum and product (`Obj.F A X = A + A × X`) is read
    -- as its body, so a row's signature matches it; a fixed point (`tipTree`, its algebra named by it) and a program's
    -- object (`abbrev Line`) stay their declared names
    let env ← getEnv
    let m := ((env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule
    if isRel env c && !(relModExt.getState env).contains m && (← inferType e).isConstOf ``Rel.Obj then
      if let some b ← unfoldDefinition? e then unless b.consumeMData.isAppOf ``Rel.Obj.fix do return ← go b
    unless isRel (← getEnv) c do throwError "#rel_compile: `{d}`: no Rel object reads {e}"
    let as ← (← explicit e.getAppFn as).mapM go
    return if as.isEmpty then .name {} (short c) else .app {} (short c) as

/-- The polynomial functor `e : PF Obj b` of `d` (`Laws/Tree`'s `tipF`) as the parametric object `obj G(…, X) = o` reads it:
    its position `X` the variable `X`, `1`, a constant object, `+` and `×` as written. -/
meta partial def pfExp (d : Name) (vars : List (Lean.Expr × String)) (e : Lean.Expr) : MetaM OExp := do
  match (← whnfR e).getAppFnArgs with
  | (``Rel.Lang.PF.one, _) => return .name {} "1"
  | (``Rel.Lang.PF.const, #[_, a]) => oexp d vars a
  | (``Rel.Lang.PF.X, _) => return .var {} "X"
  | (``Rel.Lang.PF.sum, #[_, _, _, _, f, g, _]) => return .sum (← pfExp d vars f) (← pfExp d vars g)
  | (``Rel.Lang.PF.prod, #[_, _, _, _, f, g, _]) => return .prod (← pfExp d vars f) (← pfExp d vars g)
  | _ => throwError "#rel_compile: `{d}`: no polynomial functor reads {e}"

/-- The value `v` of a literal, as the parser writes it: a list an array, a pair a pair, a number its word. -/
meta partial def tup (ps : Parts) (d : Name) (v : Lean.Expr) : MetaM Tup := do
  let v := v.consumeMData
  -- a long list literal elaborates as nested `have y := …; a :: … :: y` (`%[…|…]`): read with `y` its value
  if let .letE _ _ x b _ := v then return ← tup ps d (b.instantiate1 x)
  match v.getAppFnArgs with
  | (c, #[]) =>
    if ps.elems.any (·.2.1 == c) then return .leaf (short c)
    if c == ``Unit.unit then return .leaf "∗"
    throwError "#rel_compile: `{d}`: no Rel literal reads {v}: `{c}` is no element of a program object"
  | (``PUnit.unit, #[_]) => return .leaf "∗"
  | (``List.nil, #[_]) => return .arr []
  | (``List.cons, #[_, h, t]) => match ← tup ps d t with
    | .arr ts => return .arr ((← tup ps d h) :: ts)
    | _ => throwError "#rel_compile: `{d}`: the list {v} has no list tail"
  | (``Prod.mk, #[_, _, a, b]) => return .pair (← tup ps d a) (← tup ps d b)
  | (``OfNat.ofNat, #[_, n, _]) => match n.rawNatLit? with
    | some k => return .leaf (toString k)
    | none => throwError "#rel_compile: `{d}`: the number {v} is no literal"
  -- `Int64.ofNat k`, a law's `OfNat` index at `i64` with its count `k` a variable
  | (``Int64.ofNat, #[n]) => match n.nat? with
    | some k => return .leaf (toString k)
    | none => throwError "#rel_compile: `{d}`: the number {v} is no literal"
  -- a decimal `2.5` is `OfScientific.ofScientific 25 true 1`: the word `25e-1`, which the run reads as Lean does (`numParts`)
  | (``OfScientific.ofScientific, #[_, _, m, s, e]) =>
    match m.rawNatLit? <|> m.nat?, s.constName?, e.rawNatLit? <|> e.nat? with
    | some m, some s, some e => return .leaf s!"{m}e{if s == ``Bool.true then "-" else ""}{e}"
    | _, _, _ => throwError "#rel_compile: `{d}`: the decimal {v} is no literal"
  | (``Neg.neg, #[_, _, a]) => match ← tup ps d a with
    | .leaf w => return .leaf ("-" ++ w)
    | _ => throwError "#rel_compile: `{d}`: {v} negates no number"
  -- a Char literal `'a'` at the `char` atom: its byte, the word the run reads at `char` (`RelAttr.charLit?`)
  | (``Char.toUInt8, _) => match charLit? v with
    | some k => return .leaf (toString k)
    | none => throwError "#rel_compile: `{d}`: {v} is no Char literal of one byte"
  | _ => throwError "#rel_compile: `{d}`: no Rel literal reads {v}"

/-- A position: a natural number literal. -/
meta def natLit (d : Name) (i : Lean.Expr) : MetaM Nat := do
  match i.consumeMData.nat? with
  | some k => return k
  | none => match i.consumeMData.rawNatLit? with
    | some k => return k
    | none => throwError "#rel_compile: `{d}`: the position {i} is no number literal"

/-- The word `w` applied to the relations `rs`, as `Embed.atomOf` reads it. -/
meta def word (w : String) (rs : List Lang.Expr) : Lang.Expr :=
  match Parse.builtin w with
  | some (o, _) => .op {} o [] rs
  | none => if rs.isEmpty then .name {} w else .app {} w rs

/-- `s = fib F i` at the key `i`, `F` free of it: `(F, A, B)`, `F : I ⟶ A×B` (`Rel.Prog.fib`). -/
meta def fibre? (i s : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
  match s.consumeMData.getAppFnArgs with
  | (``Rel.Prog.fib, #[A, B, _, F, k]) => if k.consumeMData == i && !i.occurs F then some (F, A, B) else none
  | _ => none

initialize registerTraceClass `rel_compile.fuse

/-- The `@[rel_fuse]` theorem `n` (`fuseExt`, `RelAttr`) is an equation whose left side applies as many relations as the rows
    of its right side take: a theorem whose right side takes other relations is refused. The attribute only records
    `n`, so the modules that declare these theorems do not import the compiler; each `#rel_compile` checks them all. -/
meta def checkFuse (n : Name) : MetaM Unit := do
  let ty := (← getConstInfo n).type
  Meta.forallTelescope ty fun _ b => do
    let some (_, l, r) := b.eq? | throwError "@[rel_fuse] {n}: its statement {ty} is no equation `L₁ ≫ … ≫ Lₖ = R₁ ≫ … ≫ Rₙ`"
    let k := (← (compSpine l).mapM relArgs).flatten.length
    let mut m := 0
    for y in compSpine r do
      if let some c := y.getAppFn.constName? then if let r :: _ := rowsOf c then m := m + r.sig.1.length
    unless k == m do
      throwError "@[rel_fuse] {n}: its left side applies {k} relations, the rows of its right side take {m}"

/-- `p.s` when `c = ns.s` is a declaration of the namespace `ns` of a compiled program `p` that `p` left out. -/
meta def leftOut? (env : Environment) : Name → Option Name
  | .str ns s => let reg := Expand.relRegistry.getState env
    reg.progs.toList.findSome? fun (p, ns', _) => if ns == ns' && !reg.exts.contains (p.str s) then some (p.str s) else none
  | _ => none

/-- The rows whose definition is `c`, a declaration of a compiled program's namespace (`Rel.Prelude.cat`) that its program
    left out: its body has no reading (`cat`'s keyed fold seeds at a `⊤` with no universe), but the row runs it. -/
meta def leftRows (env : Environment) (c : Name) : List Prim :=
  ((leftOut? env c).map fun n => prims.filter (·.isDef n)).getD []

/-- The variables `σ` of the row pattern `p` that make it the object `o`, extending `σ` (`OExp.unify` on a written
    object, whose own variables stay rigid). -/
meta def oinst : OExp → OExp → List (String × OExp) → Option (List (String × OExp))
  | .var _ n, o, σ => match σ.lookup n with
    | some o' => if o' == o then some σ else none
    | none => some ((n, o) :: σ)
  | .prod a b, .prod c d, σ | .sum a b, .sum c d, σ => oinst a c σ >>= oinst b d
  | .list a, .list c, σ | .set a, .set c, σ | .nonEmpty a, .nonEmpty c, σ | .bag a, .bag c, σ => oinst a c σ
  -- a named object is matched by its shape only: a program renames objects (`abbrev Num : Obj := Obj.long`)
  | .name .., .name .., σ | .name .., .app .., σ | .app .., .name .., σ | .app .., .app .., σ | .each .., _, σ => some σ
  | _, _, _ => none

/-- The binder positions of `k` that are universe parameters (arch 268, `ObjInfo.uniVar`): `≤`, `<`, `succ` read their
    bound at 1; a declaration's explicit relation binder its body reads only there or at a callee's universe parameter.
    The Rel definition takes none: its call gives the universe with the object. Each callee is read once (`memo`): a
    body reaches one callee along many paths (`ρ` calls `r` eight times), and reading it per path is exponential. -/
meta partial def uniPos (k : Name) : MetaM (List Nat) := (go k).run' {} where
  go (k : Name) : StateRefT (Std.HashMap Name (List Nat)) MetaM (List Nat) := do
    if let some r := (← get)[k]? then return r
    let r ← body k
    modify (·.insert k r)
    return r
  body (k : Name) : StateRefT (Std.HashMap Name (List Nat)) MetaM (List Nat) := do
    if k == ``Rel.Prog.leq || k == ``Rel.Prog.«<» || k == ``Rel.Prog.succ then return [1]
    let env ← getEnv
    let m := ((env.getModuleIdxFor? k).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule
    unless isRel env k || (relModExt.getState env).contains m do return []
    let some (.defnInfo i) := env.find? k | return []
    lambdaTelescope i.value fun xs body => do
      -- the body with every universe argument erased: a binder still in it is read as a relation
      let rest ← Meta.transform body (pre := fun e => do
        let some f := e.getAppFn.constName? | return .continue
        let pos ← go f
        if pos.isEmpty then return .continue
        return .continue (some (mkAppN e.getAppFn (e.getAppArgs.mapIdx fun j a => if pos.contains j then mkConst ``Unit.unit else a))))
      let mut out := []
      for (x, j) in xs.toList.zipIdx do
        unless (← getFVarLocalDecl x).binderInfo.isExplicit && !(← inferType x).isConstOf ``Rel.Obj do continue
        let some xi := x.fvarId? | throwError "uniPos: `{k}`: its parameter {x} is no local variable"
        if body.containsFVar xi && !rest.containsFVar xi then out := out ++ [j]
      return out

/-- The Rel term of the body `e` of `d`, `vars` its parameters and `let` items by name; a subterm no rule
    reads is an error naming `d` and the subterm. -/
meta partial def rel (ps : Parts) (d : Name) (vars : List (Lean.Expr × String)) (e : Lean.Expr) : MetaM Lang.Expr := do
  let e := e.consumeMData
  -- of the rows a constant `c` names, the one whose signature `e`'s objects instantiate: a name says which definition,
  -- its objects which row (`est` at `B.P ⟶ B` is not the list row), and a row at other objects is an error, never run
  let rowAt (x : Lean.Expr) (c : Name) (rs : List Prim) : MetaM (Option Prim) := do
    if rs.isEmpty then return none
    let ty ← instantiateMVars (← inferType x)
    let (``Rel.Prog.Hom, #[a, b]) := ty.consumeMData.getAppFnArgs
      | throwError "#rel_compile: `{d}`: `{c}` names the rows {rs.map (·.sym)}, but {x} has the type {ty}, no `A ⟶ B`"
    let (A, B) := (← oexp d vars a, ← oexp d vars b)
    match rs.find? fun r => (oinst r.sig.2.1 A [] >>= oinst r.sig.2.2 B).isSome with
    | some r => return r
    | none => throwError "#rel_compile: `{d}`: `{c}` is used at {A.show} ⟶ {B.show}, but its rows {rs.map fun r =>
        s!"{r.sym} : {r.sig.2.1.show} ⟶ {r.sig.2.2.show}"} take other objects"
  if let some x := vars.lookup e then return .name {} x
  let go := rel ps d vars
  -- a literal's row `(a, v)`: its two sides
  let row (p : Lean.Expr) : MetaM (Tup × Tup) := do
    match p.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, v]) => return (← tup ps d a, ← tup ps d v)
    | _ => throwError "#rel_compile: `{d}`: the literal row {p} is no pair `(a, v)`"
  -- a literal's objects as Lean elaborated them (`{(4, 4)} : Col ⟶ Col`): a number is no evidence of its object, so the
  -- parser is told; one at an object variable of `d` is left to the parser's inference, as a variable's use is
  let litTy : MetaM (Option (OExp × OExp)) := do
    -- one whose type unification unfolded to `A.El → B.El → Prop` (`{…} ≫ k`) names no object: an `El` type does not
    -- determine its object (`Col.El × Col.El` is no `(Col × Col).El`), so the parser infers it, as it does a variable's
    let ty ← instantiateMVars (← inferType e)
    let (``Rel.Prog.Hom, #[a, b]) := ty.consumeMData.getAppFnArgs | return none
    if a.hasFVar || b.hasFVar || a.hasMVar || b.hasMVar then return none
    return some (← oexp d vars a, ← oexp d vars b)
  let two (as : Array Lean.Expr) (k : Lang.Expr → Lang.Expr → Lang.Expr) : MetaM Lang.Expr := do
    match ← explicit e.getAppFn as with
    | [a, b] => return k (← go a) (← go b)
    | _ => throwError "#rel_compile: `{d}`: {e} is not applied to two relations"
  -- the composite `xs` starts with, where a `@[rel_fuse]` theorem's left side `L₁ ≫ … ≫ Lₖ` is its prefix: `k` and the
  -- theorem's rows given the `Lⱼ`'s relation arguments in order, the longest left side first
  let fuse (xs : List Lean.Expr) : MetaM (Option (Nat × Lang.Expr)) := do
    let mut best : Option (Nat × Lang.Expr) := none
    for t in fuseExt.getState (← getEnv) do
      let s ← saveState
      let (_, _, ty) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels t))
      let some (_, l, r) := ty.eq? | s.restore; continue
      let ls := compSpine l
      let ok ← if ls.length ≤ xs.length && best.all (·.1 < ls.length) then
          (ls.zip xs).allM fun (a, x) => do
            if a.getAppFn.constName? != x.consumeMData.getAppFn.constName? then return false
            isDefEq a x
        else pure false
      if ok then
        let args ← (xs.take ls.length).mapM relArgs
        let mut q ← args.flatten.mapM go
        let mut out : List Lang.Expr := []
        for y in compSpine (← instantiateMVars r) do
          -- a row takes the left side's relations (`Row.est`'s own argument is the pair test the row builds from `Q`);
          -- any other operand (`elems`) is read as it is written
          let some row ← (match y.getAppFn.constName? with | some c => rowAt y c (rowsOf c) | none => pure none)
            | out := out ++ [← go y]; continue
          let k := row.sig.1.length
          if q.length < k then
            throwError "#rel_compile: `{d}`: @[rel_fuse] `{t}`: the row {row.sym} takes {k} relations, its left side has {q.length} left"
          out := out ++ [.op {} (.prim row.sym) [] (q.take k)]
          q := q.drop k
        unless q.isEmpty do
          throwError "#rel_compile: `{d}`: @[rel_fuse] `{t}`: {q.length} relation arguments of its left side no row on its right takes"
        if let x :: rest := out then
          trace[rel_compile.fuse] "{t} runs {ls} as {out.length} operands"
          best := some (ls.length, rest.foldl .comp x)
      s.restore
    return best
  if !e.isAppOf ``Relation.Comp then
    if let some (_, r) ← fuse [e] then return r
  -- `u` is the universe of `a`: the program's `lo…hi`, `𝟙` at a number object, or a universe parameter of `d`; the
  -- object it bounds, read off `u` (`X` of `X.U`), never off `a`, which Lean may have unfolded (`Col` to `Obj.long`)
  -- at a product the components' universes `U × V` (`Obj.lt_prod` orders it, arch §4 row 9); `𝟙` where every atom of
  -- `a` is a number object with no universe of its own (`Obj.long`, `1 + Obj.long`) or an object variable, whose universe
  -- the call gives (as for Lean's `(· < ·)` below)
  let rec univ (a u : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let u := u.consumeMData
    if ps.ups.contains u then return some a
    if let some (x, _) := ps.uni.find? (u.isConstOf ·.2.1) then
      return if ← isDefEq a (mkConst x) then some (mkConst x) else none
    if let (``Rel.Prog.prod, #[_, _, _, _, u₁, u₂]) := u.getAppFnArgs then
      let (``Rel.Obj.prod, #[a₁, a₂]) := (← whnfR a).getAppFnArgs | return none
      let (some x₁, some x₂) := (← univ a₁ u₁, ← univ a₂ u₂) | return none
      return some (mkApp2 (mkConst ``Rel.Obj.prod) x₁ x₂)
    let rec free (a : Lean.Expr) : MetaM Bool := do
      if ps.uni.any (a.consumeMData.isConstOf ·.1) then return false
      if a.consumeMData.isFVar then return true
      match (← whnfR a).getAppFnArgs with
      | (``Rel.Obj.atom, _) | (``Rel.Obj.one, _) => return true
      | (``Rel.Obj.prod, #[x, y]) | (``Rel.Obj.sum, #[x, y]) => return (← free x) && (← free y)
      | _ => return false
    return if u.isAppOf ``Eq && (← free a) then some a else none
  let notUniv (f a u : Lean.Expr) : MetaM Lang.Expr :=
    throwError "#rel_compile: `{d}`: {f} at {a} reads {u}, which is neither the universe of {a}, `𝟙` at a number object \
      nor a universe parameter"
  -- Lean's order on an object (`Obj.instLinearOrder`), `(· < ·)` `(· > ·)` `(· ≤ ·)` `(· ≥ ·)`, is `<(A,A)` or `≤(A,A)` at
  -- the universe the call gives `A` (arch 268), `>` and `≥` their converses
  if let .lam _ t (.lam _ _ b _) _ := e then
    if let (``Rel.Obj.El, #[a]) := t.consumeMData.getAppFnArgs then
      let (c, as) := b.consumeMData.getAppFnArgs
      if let some (strict, gt) := [(``LT.lt, (true, false)), (``GT.gt, (true, true)), (``LE.le, (false, false)),
          (``GE.ge, (false, true))].lookup c then
        if let #[_, _, x, y] := as then
          if x.isBVar && y.isBVar && x != y then
            let r := Lang.Expr.op {} (if strict then .lt else .leq) [← oexp d vars a, ← oexp d vars a] []
            return if gt != (x == .bvar 0) then .conv {} r else r
  -- `α` of `fix G`, `graph (PF.initial G).alpha` (`Laws/Tree`'s `tip`): the row `α(G(…, fix G), fix G)`
  if let (``Rel.Core.Rel.graph, #[_, _, a]) := e.getAppFnArgs then
    if let (``Rel.Core.InitialAlgebra.alpha, #[_, _, i]) := a.consumeMData.getAppFnArgs then
      let (``Rel.Lang.PF.initial, #[g]) := i.consumeMData.getAppFnArgs
        | throwError "#rel_compile: `{d}`: {i} is no initial algebra `PF.initial G`"
      let g ← oexp d vars g
      let t := OExp.fix {} g
      let gt ← match g with
        | .name p n => pure (OExp.app p n [t])
        | .app p n os => pure (OExp.app p n (os ++ [t]))
        | _ => throwError "#rel_compile: `{d}`: the functor of {i} is no declared object `G(…)`"
      return .op {} .alpha [gt, t] []
  if let .letE x t v b _ := e then
    return ← withLocalDeclD x t fun y => do
      return .whr {} (short x) (← go v) (← rel ps d ((y, short x) :: vars) (b.instantiate1 y))
  -- a constant's objects as Lean elaborated them (`(⊥ : N ⟶ N)`, `(𝟙 : N ⟶ N)`): the text infers a constant's objects
  -- from its neighbours only, so a use nothing else fixes (`L(⊥) avg`) would leave a generic callee's variable open
  let constObjs (ty : Lean.Expr) : MetaM (List OExp) := do
    match (← instantiateMVars ty).consumeMData.getAppFnArgs with
    | (``Rel.Prog.Hom, #[a, b]) => if a.hasMVar || b.hasMVar then return [] else return [← oexp d vars a, ← oexp d vars b]
    | (``Obj.El, #[a]) => if a.hasMVar then return [] else return [← oexp d vars a]
    | _ => return []
  match e.getAppFnArgs with
  | (``Eq, #[t]) => return .op {} .id (← constObjs t) []
  -- `≫` is `infixr` and a row's juxtaposition groups left (`Grammar.seq`): `a ≫ b ≫ c` is the row `a b c`, `(a b) c`
  | (``Relation.Comp, #[_, _, _, a, b]) =>
    let mut xs := a :: compSpine b
    let mut out : Array Lang.Expr := #[]
    repeat
      match xs with
      | [] => break
      | x :: rest => match ← fuse xs with
        | some (k, r) => out := out.push r; xs := xs.drop k
        | none => out := out.push (← go x); xs := rest
    match out.toList with
    | x :: ys => return ys.foldl .comp x
    | [] => throwError "#rel_compile: `{d}`: {e} composes no relation"
  | (``Rel.Prog.Λ, _) => match ← explicit e.getAppFn e.getAppArgs with
    | [r] => return word "Λ" [← go r]
    | _ => throwError "#rel_compile: `{d}`: {e} is not `Λ` of one relation"
  | (``flip, #[_, _, _, a]) => return .conv {} (← go a)
  | (``Max.max, #[_, _, a, b]) => return .bin {} .join (← go a) (← go b)
  | (``Min.min, #[_, _, a, b]) => return .bin {} .meet (← go a) (← go b)
  | (``SDiff.sdiff, #[_, _, a, b]) => return .bin {} .diff (← go a) (← go b)
  | (``Compl.compl, #[_, _, a]) => return .compl {} (← go a)
  | (``Bot.bot, #[ty, _]) => return .op {} .zero (← constObjs ty) []
  -- `⊤` at the objects Lean elaborated (`(⊤ : N ⟶ Obj.one)`): between two `⊤`s (`⊤(N,1) ⊤(1,N)`) no neighbour fixes the
  -- middle object, which the parser would infer as a variable with no universe; one at an unsolved object is inferred
  | (``Top.top, #[ty, _]) => return .op {} .top (← constObjs ty) []
  | (``Rel.Prog.pair, as) => two as (.pair {})
  | (``Rel.Prog.junc, as) => two as (.junc {})
  | (``Rel.Prog.prod, as) => two as (.bin {} .prod)
  | (``Rel.Prog.foldL, as) => return .fold {} false (← two as (.junc {}))
  | (``Rel.Prog.foldR, as) => return .fold {} true (← two as (.junc {}))
  -- `⦇e, f⦈ʳₚ` has no Rel word: its body, `⦇⦈ʳ` with the parameter as key, is read instead
  | (``Rel.Prog.foldRP, _) => match ← unfoldDefinition? e with
    | some b => go b
    | none => throwError "#rel_compile: `{d}`: {e} does not unfold"
  -- Mathlib's Kleene star `R∗` is the row `star`
  | (``KStar.kstar, #[_, _, a]) => return word "star" [← go a]
  -- `μX : φ` and `νX : φ`, written `mu fun X => φ` and `nu fun X => φ`
  | (``Rel.Core.Rel.mu, as) | (``Rel.Core.Rel.nu, as) => match (as.back?.getD default).consumeMData with
    | Lean.Expr.lam x t b _ => withLocalDeclD x t fun y => do
      return .fix {} (e.isAppOf ``Rel.Core.Rel.mu) (short x) (← rel ps d ((y, short x) :: vars) (b.instantiate1 y))
    | _ => throwError "#rel_compile: `{d}`: {e} is no fixed point written `mu fun X => φ` or `nu fun X => φ`"
  -- Freyd's divisions `R \ S` and `R / S`
  | (``Rel.Core.Rel.ldiv, #[_, _, _, a, b]) => return .bin {} .ldiv (← go a) (← go b)
  | (``Rel.Core.Rel.rdiv, #[_, _, _, a, b]) => return .bin {} .rdiv (← go a) (← go b)
  | (``Rel.Prog.fold, as) => match ← explicit e.getAppFn as with
    | [s] => return .fold {} false (← go s)
    | _ => throwError "#rel_compile: `{d}`: {e} is not a fold of one relation"
  -- `⦇h⦈` on `fix G`, `(PF.initial G).fold h` (`Laws/Tree`'s `foldTip`): the row `⦇h⦈`, its source the declared `fix G`
  -- the sum relator `R ⊕ S` is its definition `[R inl, S inr]` (`Prog.sumRelator`)
  | (``Rel.Core.BiRelator.map, as) => match as.any (·.consumeMData.isConstOf `Rel.Prog.sumRelator), as.toList.reverse with
    | true, s :: r :: _ => return .junc {} (.comp (← go r) (word "inl" [])) (.comp (← go s) (word "inr" []))
    | _, _ => throwError "#rel_compile: `{d}`: no Rel term reads the relator map {e}"
  | (``Rel.Core.InitialAlgebra.fold, #[_, _, _, i, h]) =>
    unless i.consumeMData.isAppOf ``Rel.Lang.PF.initial do
      throwError "#rel_compile: `{d}`: {i} is no initial algebra `PF.initial G`"
    return .fold {} false (← go h)
  | (``Rel.Prog.lit, #[_, _, p]) | (``Singleton.singleton, #[_, _, _, p]) => return .lit {} [← row p] (← litTy)
  -- Lean's `{p, q, …}` is `insert p {q, …}`: the rows in the order written
  | (``Insert.insert, #[_, _, _, p, r]) => match ← go r with
    | .lit _ rs ty => return .lit {} ((← row p) :: rs) ty
    | _ => throwError "#rel_compile: `{d}`: {e} inserts a row into {r}, which is no literal"
  -- `≤(A,A)`, `<(A,A)` and `succ` are bounded by `A`'s universe, which the parser reads off `A`, so `U` must be that universe
  | (``Rel.Prog.leq, #[a, u]) | (``Rel.Prog.«<», #[a, u]) | (``Rel.Prog.succ, #[a, u]) =>
    let some x ← univ a.consumeMData u | return ← notUniv e.getAppFn a u
    let o ← oexp d vars x
    return if e.isAppOf ``Rel.Prog.succ then word "succ" [] else .op {} (if e.isAppOf ``Rel.Prog.leq then .leq else .lt) [o, o] []
  | (``Rel.Prog.«at», #[_, i]) => return .op {} (.index (← natLit d i)) [] []
  -- `f⟪F₁, …⟫` is `fam fun i => f (fib F₁ i) …` (`famTest` for a test `f`), and any body `fam fun i => φ`: `φ` read
  -- with each `fib F i` the mark `fibre F` and the key `i` nowhere else, so the elaborator takes each family from its
  -- mark, never from the types (§e); a closed argument is read as it is
  | (``Rel.Prog.fam, as) | (``Rel.Prog.famTest, as) => match (as.back?.getD default).consumeMData with
    | .lam x t b _ => withLocalDeclD x t fun i => do
      let b := b.instantiate1 i
      let fibs ← IO.mkRef (#[] : Array Lean.Expr)
      Meta.forEachExpr b fun s => do
        if (fibre? i s).isSome && !(← fibs.get).contains s then fibs.modify (·.push s)
      let fs ← fibs.get
      let decls ← fs.mapIdxM fun k s => do pure ((x.appendIndexAfter k).appendAfter "⟪⟫", fun _ => inferType s)
      withLocalDeclsD decls fun ys => do
        let b' := b.replace fun s => (fs.idxOf? s).bind (ys[·]?)
        if i.occurs b' then
          throwError "#rel_compile: `{d}`: in {e} the key {x} is used other than as a fibre `fib F {x}`"
        let names := ys.toList.zipIdx.map fun (y, k) => (y, s!"{x}⟪{k}⟫")
        let r ← rel ps d (names ++ vars) b'
        let σ ← (fs.toList.zip names).mapM fun (s, _, n) => do
          let some (F, _, _) := fibre? i s | throwError "#rel_compile: `{d}`: {s} in {e} is no fibre `fib F {x}`"
          return (n, Lang.Expr.fibre {} (← go F))
        return .lift {} (e.isAppOf ``Rel.Prog.famTest) (r.subst σ)
    | _ => throwError "#rel_compile: `{d}`: {e} is no family `fam fun i => φ`"
  | (c, as) =>
    -- a universe argument is checked and dropped: the callee reads it off the object (`uniPos`)
    let pos ← uniPos c
    for j in pos do
      let some u := as[j]? | continue
      -- the callee's binder type, not `u`'s: `𝟙` at a number object infers as `@Eq`, no `A ⟶ A`
      let .forallE _ t _ _ ← whnfR (← inferType (mkAppN e.getAppFn (as.extract 0 j)))
        | throwError "#rel_compile: `{d}`: {c} takes no argument at {j}"
      let (``Rel.Prog.Hom, #[a, _]) := (← instantiateMVars t).consumeMData.getAppFnArgs
        | throwError "#rel_compile: `{d}`: the universe argument {u} of {c} is no relation `A ⟶ A`"
      if (← univ a u).isNone then return ← notUniv e.getAppFn a u
    let info ← getFunInfoNArgs e.getAppFn as.size
    let rs ← ((as.toList.zipIdx.zip info.paramInfo.toList).filterMap fun ((a, j), p) =>
      if p.binderInfo.isExplicit && !pos.contains j then some a else none).mapM go
    -- an object's universe def `X.U := range lo hi` is the coreflexive on X's universe, `ran(⊤(1,X))` (`⊤`'s target reads
    -- it, `uniTm`), never `𝟙(X)` (`parts` refuses one on a base object)
    if let some (x, _) := ps.uni.find? (·.2.1 == c) then
      return .op {} (.prim "ran") [] [.op {} .top [← oexp d vars (.const ``Rel.Obj.one []), ← oexp d vars (.const x [])] []]
    -- a row's Lean word `Row.x` (how `LeanOut` prints the row `x`, `Hom`) is the row `x`, read as the word `x` where
    -- `Op.table` has it (`max` is `.arith`, which runs at `1+N`), the bare row otherwise
    if c.getPrefix == `Rel.Prog.Row then if let some r ← rowAt e c (rowsOf c) then
      -- `$` is written `x $ F`, its target named: Lean's type of the row gives it, as the text does; left out, the
      -- elaborator fixes it only by unification, after the number checks of an inline `⟨a ≫ $, …⟩ ≫ xexp` ran
      -- `α` and `α°` are the list's unless their objects say `L⁺` or a `fix F`, which the text infers only after the
      -- row is read (`Elab.constant` defaults to the list): both objects are named from Lean's type
      if r.sym == alphaNonEmpty.sym || r.sym == alphaNonEmptyConv.sym then
        let ty ← instantiateMVars (← inferType e)
        if let (``Rel.Prog.Hom, #[a, b]) := ty.consumeMData.getAppFnArgs then
          unless a.hasMVar || b.hasMVar do
            let os := [← oexp d vars a, ← oexp d vars b]
            return if r.sym == alphaNonEmpty.sym then .op {} .alpha os rs else .op {} (.prim r.sym) os rs
      if r.sym == "$" then
        let ty ← instantiateMVars (← inferType e)
        if let (``Rel.Prog.Hom, #[_, b]) := ty.consumeMData.getAppFnArgs then
          unless b.hasMVar do return .op {} (.prim r.sym) [← oexp d vars b] rs
      return if (Parse.builtin r.sym).isSome then word r.sym rs else .op {} (.prim r.sym) [] rs
    -- a prelude declaration that is a row's constant (`Prim.prelude`) and that no compiled prelude program holds (left
    -- out, or the prelude being compiled) runs as that row, as `Expand.useDef` runs the `rel_program` prelude's; so does
    -- a base law of that name (`Rel.Prog.ran`), whose body run as written composes where the row fuses (`ran(d)` as
    -- `d° ≫ d`, quadratic); an order test (`cmpOps`) is no such row: its declaration is the order where the row has none
    -- held: a compiled prelude program has the word, which `Expand.useDef` runs; read only for a prelude constant, by key
    if c.getPrefix == `Rel.Prog || c.getPrefix == `Rel.Prelude &&
        !(Expand.relRegistry.getState (← getEnv)).exts.contains ((`Rel.Prelude.prelude).str (short c)) then
      if let some r ← rowAt e c (rowsOf c) then
        if r.sig.1.length == rs.length && !cmpOps.any (·.1 == r.sym) then return .op {} (.prim r.sym) [] rs
    if ps.own.contains c then return if rs.isEmpty then .name {} (short c) else .app {} (short c) rs
    if let some r ← rowAt e c (leftRows (← getEnv) c) then return .op {} (.prim r.sym) [] rs
    -- one with no row is read from its body at this use's objects, as `⦇e, f⦈ʳₚ` is: its program, generic, left it out
    -- where an object had no universe (`fold1`'s seed `⊤(1,A)`), which the use's objects may have
    -- so is a spec word (`noncomputable`), which no program runs on its own: its use runs it (`R` tested on pairs in `est R`)
    if (leftOut? (← getEnv) c).isSome || isNoncomputable (← getEnv) c then if let some b ← unfoldDefinition? e then return ← go b
    -- a base law's or an imported `rel_module` declaration's Rel word is its own name's last component
    if isRel (← getEnv) c then ps.words.modify (·.insert c); return word (short c) rs
    throwError "#rel_compile: `{d}`: no Rel term reads {e}: `{c}` is neither a law nor a `rel_module` declaration"

/-- `d` when it is a schema, `schema [k : K, …]` or `schema% "dir"` (`Schema.obj` of a list literal): each column `k`
    at its object. -/
meta def schemaDecl? (d : Name) : MetaM (Option Decl) := do
  let .defnInfo i ← getConstInfo d | return none
  let (``Rel.Lang.Schema.obj, #[l]) := i.value.consumeMData.getAppFnArgs | return none
  let some (_, es) := l.consumeMData.listLit?
    | throwError "#rel_compile: `{d}`: the columns {l} are no list literal `[k : K, …]`"
  let cs ← es.mapM fun c => do match c.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, k, o]) => match k.consumeMData with
      | .lit (.strVal s) => return (s, ← oexp d [] o)
      | _ => throwError "#rel_compile: `{d}`: the column name {k} is no string literal"
    | _ => throwError "#rel_compile: `{d}`: the column {c} is no pair `(k, K)`"
  if let .error m := Schema.check cs then throwError "#rel_compile: `{d}`: {m}"
  return some (.obj {} (short d) (.schema cs))

/-- The declaration `d` as the program states it: an object (a value of `Obj`, after its object parameters) or a
    relation, its object variables the `Obj` binders and its parameters the explicit relation binders. -/
meta def decl (pt : Parts) (d : Name) : MetaM (Option Decl) := do
  -- a universe or an element is read with its object
  if pt.uni.any (·.2.1 == d) || pt.elems.any (·.2.1 == d) then return none
  if let some s ← schemaDecl? d then return some s
  let ci ← getConstInfo d
  -- a law `c(ps)° = c'(ps)` (`convs`), the Lean kernel's: its object variables the `Obj` binders, its parameters the
  -- explicit relations, each side applied to them in order; any other theorem is no declaration of the program
  -- (a module exports a theorem as an axiom: the kind is the declared one, `wasOriginallyTheorem`)
  if wasOriginallyTheorem (← getEnv) d then return ← forallTelescope ci.type fun xs t => do
    let some (_, l, r) := t.consumeMData.eq? | return none
    let (``flip, #[_, _, _, l]) := l.consumeMData.getAppFnArgs | return none
    let mut vars : List (Lean.Expr × String) := []
    let mut ps : List Lean.Expr := []
    for x in xs do
      let ld ← getFVarLocalDecl x
      if (← inferType x).isConstOf ``Rel.Obj then vars := vars ++ [(x, short ld.userName)]
      else if ld.binderInfo.isExplicit then ps := ps ++ [x]
      else return none
    let names ← ps.mapM fun p => return short (← getFVarLocalDecl p).userName
    let side (e : Lean.Expr) : MetaM (Option Expr) := do
      let some c := e.consumeMData.getAppFn.constName? | return none
      unless (← relArgs e) == ps do return none
      return some (if ps.isEmpty then .name {} (short c) else .app {} (short c) (names.map (.name {})))
    let (some l, some r) := (← side l, ← side r) | return none
    let params ← ps.mapM fun p => do
      let (``Rel.Prog.Hom, #[a, b]) := (← inferType p).consumeMData.getAppFnArgs
        | throwError "#rel_compile: `{d}`: its parameter {p} is no relation `A ⟶ B`"
      return ({ name := short (← getFVarLocalDecl p).userName, ty := some (← oexp d vars a, ← oexp d vars b) } : Param)
    return some (.«theorem» {} (short d) params (.conv {} l) r true none [] [] (some ({}, d, [])) true)
  match ci with
  | .defnInfo i => lambdaTelescope i.value fun xs body => do
    let mut vars : List (Lean.Expr × String) := []
    let mut ps : List Lean.Expr := []
    let mut ups : List Lean.Expr := []
    let up ← uniPos d
    for (x, j) in xs.toList.zipIdx do
      let ld ← getFVarLocalDecl x
      if (← inferType x).isConstOf ``Rel.Obj then vars := vars ++ [(x, short ld.userName)]
      else if up.contains j then ups := ups ++ [x]
      else if ld.binderInfo.isExplicit then ps := ps ++ [x]
      -- an instance (`[OfNat B.El 0]` of `sum`) names no relation: the text's literal is checked at each use
      else if ld.binderInfo.isInstImplicit then continue
      else throwError "#rel_compile: `{d}`: the binder {ld.userName} is neither an object nor an explicit relation"
    let t ← instantiateForall i.type xs
    -- a functor `G(B, …) : PF Obj b` is the parametric object `obj G(B, …, X)`, its position the last parameter
    if t.isAppOf ``Rel.Lang.PF then
      return some (.obj {} (short d) (.pf (vars.map (·.2) ++ ["X"]) (← pfExp d vars body)))
    if t.isConstOf ``Rel.Obj then
      let es := pt.elems.filter (·.1 == d)
      let ns := es.map (short ·.2.1)
      let u := pt.uni.find? (·.1 == d)
      let o ← match (← whnfR body).getAppFnArgs, u, es with
        -- `obj X = lo…hi` is `Obj.long` with its universe; `obj K = {a}` is `Obj.one` with its one element; `obj K =
        -- {a₀, …, aₙ₋₁}` (n ≥ 2) is `Obj.long` with the universe `0…n-1`, `aᵢ` the code `i` (`Expand.objInfo`)
        | (``Rel.Obj.atom, #[a]), some (_, _, lo, hi), es => do
          unless a.isConstOf ``Rel.QAtomicType.i64 do
            throwError "#rel_compile: `{d}`: a universe `lo…hi` is an object `Obj.long`, not {body}"
          if es.isEmpty then pure (ObjDef.range lo hi) else
          if es.length == 1 then
            throwError "#rel_compile: `{d}`: its one element {ns} makes it the object `Obj.one`, the element `()`; \
              `Obj.long` with a universe has two or more"
          unless lo == 0 && hi + 1 == es.length do
            throwError "#rel_compile: `{d}`: its universe {lo}…{hi} is not `0…{es.length - 1}`, the codes of its elements {ns}"
          for ((_, c, v), i) in es.zipIdx do
            unless (← instantiateMVars v).consumeMData.int? == some i do
              throwError "#rel_compile: `{c}`: the element {i} of `{d}` is {v}, not its code {i}"
          pure (ObjDef.elems ns)
        | (``Rel.Obj.one, #[]), none, [_] => pure (ObjDef.elems ns)
        | _, some _, _ | _, _, _ :: _ =>
          throwError "#rel_compile: `{d}`: {body} carries the elements {ns} and the universe {u.map (·.2.1)}: only `Obj.long` \
            with a universe or `Obj.one` with one element is a Rel object"
        -- `abbrev N : Obj := Obj.long` is `Obj.long` to Lean, so it is an alias of the base `long`: a library row
        -- typed at `Obj.long` (`FrameCalc.filterBy`, `«<» 𝟙`) then takes `N`
        | (``Rel.Obj.atom, #[a]), none, [] => do
          if let some (n, _) ← base? body then pure (ObjDef.alias (.name {} n)) else
          match numAtom (.mkSimple (short a.getAppFn.constName)) with
          | .ok q => pure (ObjDef.num q)
          | .error m => throwError "#rel_compile: `{d}`: {m}"
        | _, _, _ => do
          let o ← oexp d vars body
          pure (if vars.isEmpty then .alias o else .pf (vars.map (·.2)) o)
      return some (.obj {} (short d) o)
    let hom (t : Lean.Expr) : MetaM (OExp × OExp) := do
      match t.consumeMData.getAppFnArgs with
      | (``Rel.Prog.Hom, #[a, b]) => return (← oexp d vars a, ← oexp d vars b)
      | _ => throwError "#rel_compile: `{d}`: its type {t} is no relation `A ⟶ B`"
    let params ← ps.mapM fun p => do
      return ({ name := short (← getFVarLocalDecl p).userName, ty := some (← hom (← inferType p)) } : Param)
    let names ← ps.mapM fun p => return (p, short (← getFVarLocalDecl p).userName)
    -- a test `h(S) ≜ R ⊑ S` (§e) is a `Prop` definition `R ≤ S`
    if t.isProp then
      let (``LE.le, #[_, _, a, b]) := body.consumeMData.getAppFnArgs
        | throwError "#rel_compile: `{d}`: a test is `R ≤ S`, not {body}"
      let r := rel { pt with ups } d (vars ++ names)
      return some (.defn {} (short d) params (.test (← r a) (← r b)) none)
    return some (.defn {} (short d) params (.rel (← rel { pt with ups } d (vars ++ names) body)) (some (← hom t)))
  | .opaqueInfo _ => throwError "#rel_compile: `{d}` is an `opaque`; an input or the dictionary is a parameter \
      `({short d} : A ⟶ B)` of each definition that reads it, and `main : IO Unit` reads it from disk and applies the \
      definition to it (`n.c.run`)"
  | _ => throwError "#rel_compile: `{d}` is neither a definition nor a theorem"

/-- `c` is a parametric object `obj G(A, …)` of the library, its parameters objects (`Laws/Tree`'s `tipF`, `Obj.tipTree`):
    read off the objects, never as a word. One over a `Schema` (`Schema.obj`) is no Rel object and is read as written. -/
meta def paramObj (c : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo c).type fun xs t => do
    pure ((t.isConstOf ``Rel.Obj || t.isAppOf ``Rel.Lang.PF) && !xs.isEmpty &&
      (← xs.allM fun x => return (← inferType x).isConstOf ``Rel.Obj))

/-- The base laws among the constants `cs` that the reader read as words (`Parts.words`) and no builtin, no declaration and no
    name in `known` defines, each read from its Lean body as a definition and put after the laws it names: the pipeline
    calls them as a program's definitions. -/
meta partial def laws (pt : Parts) (known : List String) (ds : Program) (cs : Array Name) : MetaM Program := do
  let env ← getEnv
  let mut known := known ++ ds.filterMap fun | .defn _ n .. | .obj _ n _ => some n | _ => none
  let mut out : Program := []
  for c in cs do
    let n := short c
    if known.contains n || !((← paramObj c) || (← pt.words.get).contains c) || !isRel env c || (Parse.builtin n).isSome then continue
    -- a `rel_module`'s declaration is its program's, reached by `open`
    if elsewhere env c then continue
    let .defnInfo i ← getConstInfo c | continue
    let some d ← decl pt c | continue
    known := n :: known
    -- the parametric objects its statement names too (`foldNode`'s `nodeTree`), declared before it
    let deps ← laws pt known [d] (i.value.getUsedConstants ++ (← i.type.getUsedConstants.filterM paramObj))
    known := known ++ deps.filterMap fun | .defn _ n .. => some n | _ => none
    out := out ++ deps ++ [d]
  return out

/-- The converse laws `c(ps)° = c'(ps)` proved outside `own` of a constant `c` that `cs` holds, by name: `@[rel law]`
    theorems and imported `rel_module` theorems. -/
meta def convLawsOf (own : List Name) (cs : Name → Bool) : MetaM (List Name) := do
  let env ← getEnv
  let rels := (relModExt.getState env)
  let mods := (env.header.moduleNames.zip env.header.moduleData).toList.filter (rels.contains ·.1)
  let ths := (relExt.getState env).foldl (fun a n law => if law then a.push n else a) #[] ++ mods.toArray.flatMap (·.2.constNames)
    -- with an earlier command's (`compiledExt`), as an imported module's: `own` no longer holds them
    ++ (compiledExt.getState env).foldl (fun a c _ => a.push c) #[]
  ths.toList.eraseDups.filterMapM fun c => do
    if own.contains c then return none
    let some i := env.find? c | return none
    unless wasOriginallyTheorem env c do return none
    -- the head of the left side's converse, read before the telescope: most theorems are no converse law
    let some (_, l, _) := i.type.getForallBody.consumeMData.eq? | return none
    let (``flip, #[_, _, _, x]) := l.consumeMData.getAppFnArgs | return none
    unless x.getAppFn.constName?.any cs do return none
    return some c

/-- A proof of `x ≤ 𝟙` read from the shape of `x` (Freyd §2.13): `𝟙`, `corefl P`, `y ⊓ z` with one coreflexive side,
    `y ≫ z` of two, a word of the language unfolded to one (`dom`, `ran`, `cor`, `ok`); `none` for any other `x`.
    A coreflexive is its own converse (`Core.Allegory.corefl_recip`), so `x°` is read as `x`. -/
meta partial def coreflLe? (x : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let x := x.consumeMData
  if x.isAppOfArity ``Eq 1 then return some (← mkAppM ``le_refl #[x])
  if let (``Rel.Core.Rel.corefl, #[_, P]) := x.getAppFnArgs then return some (← mkAppM ``Rel.Core.Rel.corefl_le_id #[P])
  if let (``Min.min, #[_, _, a, b]) := x.getAppFnArgs then
    if let some h ← coreflLe? a then return some (← mkAppOptM ``inf_le_of_left_le #[none, none, a, b, none, h])
    if let some h ← coreflLe? b then return some (← mkAppOptM ``inf_le_of_right_le #[none, none, a, b, none, h])
    return none
  if let (``Relation.Comp, #[α, _, _, a, b]) := x.getAppFnArgs then
    let (some ha, some hb) := (← coreflLe? a, ← coreflLe? b) | return none
    let (C, X) ← relObj α
    let le ← mkAppOptM ``Rel.Core.Allegory.corefl_comp_corefl_le_inf #[C, none, none, none, X, a, b, ha, hb]
    return some (← mkAppM ``le_trans #[le, ← mkAppOptM ``inf_le_of_left_le #[none, none, a, b, none, ha]])
  let some h := x.getAppFn.constName? | return none
  let env ← getEnv
  unless isRel env h || (relModExt.getState env).contains (modOf env h) || (`Rel.Core).isPrefixOf (modOf env h) ||
    (← getReducibilityStatus h) == .reducible do return none
  let some y ← unfoldDefinition? x | return none
  coreflLe? y
where
  /-- the category `RelObj` and its object `α`, at the universe of `α` -/
  relObj (α : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let .sort (.succ u) ← whnf (← inferType α) | throwError "#rel_compile reify: {α} is no type"
    return (mkConst ``Rel.Core.RelObj [u], mkApp (mkConst ``Rel.Core.RelObj.of [u]) α)

/-- `x° = x` of a coreflexive `x : α ⟶ α` (`coreflLe?`), by `Core.Allegory.corefl_recip` at `Rel`. -/
meta def coreflRecip? (α x : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some h ← coreflLe? x | return none
  let (C, X) ← coreflLe?.relObj α
  let p ← mkAppOptM ``Rel.Core.Allegory.corefl_recip #[C, none, none, none, X, x, h]
  return some (← mkExpectedTypeHint p (← mkEq (← mkAppM ``flip #[x]) x))

/-- The converse laws (`convLawsOf`) of a definition among `cs` as declarations (`decl`). The importer reads them,
    since the program defining `c` may be compiled before the law's module (the prelude's `perm`,
    `Rel.Prelude.permRecip`); `Expand.read` applies them to the importer's own calls of `c`. -/
meta def convLaws (pt : Parts) (own : List Name) (cs : Array Name) : MetaM Program := do
  (← convLawsOf own (cs.contains ·)).filterMapM (decl pt)

/-- The module's program: its base objects, the base laws it names, then each own declaration in order, then the
    converse laws of what it reaches proved outside it (`convLaws`). -/
meta def program (own : List Name) (known : List String := []) : MetaM Program := do
  let ps ← parts own
  let ds ← own.filterMapM (decl ps)
  -- with the parametric objects only a statement names (`tips : N.tipTree ⟶ N`)
  let mut cs ← own.toArray.flatMapM fun c => do
    let i ← getConstInfo c
    return ((i.value?.map (·.getUsedConstants)).getD #[]) ++ (← i.type.getUsedConstants.filterM paramObj)
  -- with what the laws' bodies use: the reader unfolds some (`⦇e, f⦈ʳₚ` to `foldP`), whose words then need them
  let mut i := 0
  while i < cs.size do
    let c := cs[i]?.getD .anonymous
    i := i + 1
    unless isRel (← getEnv) c do continue
    for k in ((← getConstInfo c).value?.map (·.getUsedConstants)).getD #[] do
      unless cs.contains k do cs := cs.push k
  return (← bases ps own known) ++ (← laws ps [] ds cs) ++ ds ++ (← convLaws ps own cs)

/-! `reify` (den-functor design §1.3): a definition's body read as its own syntax tree `s : Tm A B`, with a proof of
    `s.den ρ = body` built node by node. Den is a functor, so each node is the image of one `Tm` constructor and its
    clause of `Tm.den` holds by unfolding; only a leaf no clause reaches (a row, `⊤`, `×`, a call) cites one law.
    The objects are the Lean term's own (`Hom A B`, a word's `Obj` arguments), solved by unification, never inferred
    a second time. -/

namespace Reify
open Rel.Prog

/-- The term read at a node and a proof of `s.den ρ = e`; `none` where the clauses of `Tm.den` give it. -/
-- Clauses by unfolding (`rfl`), not the equation lemmas `Tm.den.eq_N`: `Tm.den` is structural, so the kernel unfolds a
-- clause at a constructor directly; only `#rel_compile` time was measured (+160–190 ms a program), no lemma variant.
meta structure Out where
  s : Lean.Expr
  p : Option Lean.Expr := none

/-- An own definition already read: its term `n.c.s` and its theorem `c.src`. -/
meta structure Src where
  s : Name
  src : Name

/-- A definition read before, here or in an imported module: its theorem `d.src` and the term `n.d.s` its left side
    names. A call of it is a key of its entry, its own table `n.d.defs` read as it was compiled, never reified again;
    a definition with no `d.src` (no `#rel_compile` read it) has none, and its body is read where it is used. -/
meta def srcOf? (d : Name) : MetaM (Option Src) := do
  let srcName := d ++ `src
  let some ci := (← getEnv).find? srcName | return none
  let some (_, l, _) := (← forallTelescope ci.type fun _ t => pure t).eq? | throwError "#rel_compile reify: {srcName} is no equation"
  let some s := l.getAppArgs.back?.bind (·.getAppFn.constName?) | throwError "#rel_compile reify: {srcName} states no `Tm.den ρ s = …` of a constant `s`"
  return some { s, src := srcName }

/-- A proof of `P`, what `Tm.WF` of a read term unfolds to: `True`, a conjunction, an equation the kernel closes by
    `rfl` (a row's lookup in `prims`, a call's `none`); a callee's `Tm.WF` cites its `n.d'.wf` (`srcs`). -/
meta partial def wfProof (srcs : NameMap Src) (P : Lean.Expr) : MetaM Lean.Expr := do
  -- each premise once: a term that repeats a subterm (a word's argument read once by `go`) repeats its premise
  pf (← IO.mkRef {}) P
where
  pf (memo : IO.Ref (Std.HashMap Lean.Expr Lean.Expr)) (P : Lean.Expr) : MetaM Lean.Expr := do
    if let some q := (← memo.get)[P]? then return q
    let q ← one memo P
    memo.modify (·.insert P q); return q
  one (memo : IO.Ref (Std.HashMap Lean.Expr Lean.Expr)) (P : Lean.Expr) : MetaM Lean.Expr := do
    if let (``Tm.WF, #[_, _, t]) := P.getAppFnArgs then
      if let some s := t.getAppFn.constName? then
        if srcs.any (fun _ r => r.s == s) || (← getEnv).contains (s.getPrefix ++ `wf) then
          return mkAppN (mkConst (s.getPrefix ++ `wf)) t.getAppArgs
      -- a family's body (`fam`): by its theorem, never computed
      if let (``Tm.famBody, #[T, I, A, B, t, h]) := t.getAppFnArgs then
        return mkAppN (mkConst ``Tm.famBody_WF) #[T, I, A, B, t, ← pf memo (mkApp3 (mkConst ``Tm.WF) A B t), h]
      -- a node by its equation (`Tm.WF.eq_N`), not by `Tm.WF`'s recursor: matching a body kept symbolic
      -- (a family's `Tm.famBody`), the kernel would compute it
      for eq in (← getEqnsFor? ``Tm.WF).getD #[] do
        let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType (mkConst eq))
        let some (_, lhs, rhs) := ty.eq? | continue
        unless ← withReducible (isDefEq lhs P) do continue
        let ms ← ms.mapM instantiateMVars
        -- the last equation, the leaves, has a premise per other constructor: left to `whnfD`
        if ms.any (·.hasMVar) then continue
        return ← mkEqMPR (mkAppN (mkConst eq) ms) (← pf memo (← instantiateMVars rhs))
    let P' ← whnfD P
    match P'.getAppFnArgs with
    | (``True, #[]) => return mkConst ``True.intro
    | (``And, #[a, b]) => return mkApp4 (mkConst ``And.intro) a b (← pf memo a) (← pf memo b)
    | (``Eq, #[_, _, r]) => mkExpectedTypeHint (← mkEqRefl r) P'
    | _ => throwError "no proof of {P'}, a premise of `Tm.plan_den` (`Tm.WF`)"

/-- `e` in weak head normal form by the kernel's reducer, as `.all` unfolds (the plan's `convTm` and matches on objects
    stop a default `whnf`): `Meta.whnf` nests one recursion level per unfolded call, so computing `Tm.plan` or `Tm.lift` of a
    large body runs past `maxRecDepth` (Chess `B⟪mem⟫`); a term with metavariables, which the kernel cannot read, keeps it. -/
meta def evalWhnf (e : Lean.Expr) : MetaM Lean.Expr := do
  if e.hasMVar then return ← withTransparency .all (whnf e)
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok r => pure r
  | .error ex => throwKernelException ex

/-- A closed `b : Bool` (`Tm.lift`'s `isSome` of a planned term) by its compiled code, one over free objects or
    metavariables by the kernel's reducer (`evalWhnf`): the compiled planner costs microseconds, its kernel
    reduction node by node seconds. -/
meta def decideTrue (b : Lean.Expr) : MetaM Bool := do
  if b.hasFVar || b.hasMVar then return (← evalWhnf b).isConstOf ``Bool.true
  unsafe evalExpr Bool (mkConst ``Bool) b

/-- A call read in a definition: its key `(c, fixed)`, its entry `e`, its callee's table `sub` (`[]` for a family's
    entry), and each read's premise `Has δ e ∧ Tab δ sub`, given once the definition's table is known. -/
meta structure CallRec where
  c : Name
  fixed : Array Lean.Expr
  e : Lean.Expr
  sub : Lean.Expr
  ms : Array MVarId

meta structure Ctx where
  /-- the definition read, named in every error -/
  d : Name
  /-- the definition's callee `ρ.δ`, which every call in it reads, and where each call's premise is made (`Ctx.prem`):
      the definition's binders and its table premise -/
  δ : Lean.Expr
  lctx : LocalContext
  insts : LocalInstances
  /-- the calls read so far, each key once -/
  calls : IO.Ref (Array CallRec)
  /-- the definition's objects: the key of a family it lifts, whose body is fixed by them -/
  os : Lean.Expr
  /-- the valuation at the node: `base` under the binders `binds` -/
  ρ : Lean.Expr
  /-- the definition's valuation: a parameter `k : X ⟶ Y` is read as `base k X Y` -/
  base : Lean.Expr
  /-- the binders `(ρ, k, A, B, X)` around the node, innermost first: `X : A ⟶ B` bound at `k` over `ρ` (a `μ`, a `ν`) -/
  binds : List (Lean.Expr × Nat × Lean.Expr × Lean.Expr × Lean.Expr) := []
  /-- the first slot no parameter or binder uses -/
  next : Nat
  srcs : NameMap Src
  /-- the laws `Prim.den r A B ss = D …` of the environment, keyed by the head constant of `D …` -/
  leaves : NameMap (List Name)
  /-- inside a family's body, which is lifted over its index (`Tm.famBody`) -/
  fam : Bool := false
  /-- the program's literal readers: its declared elements (`tup`) and objects (`litCol`) -/
  ps : Parts
  /-- the program's objects as its elaborator reads them, read again at the first literal (`Expand.reread`) -/
  objs : MetaM Objs
  /-- what `go` read in this definition at `(e, ρ)`, with its objects: a word's body that repeats a parameter (`x`
      of `topK`, `x ≫ a` and `x` of `sortByDesc`) reads the argument once, not once per occurrence of each unfolding -/
  memo : IO.Ref (Std.HashMap (Lean.Expr × Lean.Expr) (Lean.Expr × Lean.Expr × Out × Array CallRec))

/-- A definition read before (`srcOf?`), first among this program's (`srcs`). -/
meta def Ctx.src? (c : Ctx) (h : Name) : MetaM (Option Src) := do
  if let some r := c.srcs.find? h then return some r
  srcOf? h

/-- The premise `Has δ e ∧ Tab δ sub` of a read of the call keyed `(n, fixed)`, made in the definition's context and
    given by `reifyDef` from its table premise once every call is read; the key recorded once. -/
meta def Ctx.prem (c : Ctx) (n : Name) (fixed : Array Lean.Expr) (e sub : Lean.Expr) : MetaM Lean.Expr := do
  let (fixed, e, sub) := (← fixed.mapM instantiateMVars, ← instantiateMVars e, ← instantiateMVars sub)
  if (e.hasAnyFVar fun x => !c.lctx.contains x) || (sub.hasAnyFVar fun x => !c.lctx.contains x) then
    throwError "#rel_compile reify: `{c.d}`: the call of {n} is at an object bound inside the definition: {e}"
  let ty := mkApp2 (mkConst ``And) (mkApp2 (mkConst ``Callee.Has) c.δ e) (mkApp2 (mkConst ``Callee.Tab) c.δ sub)
  let m ← mkFreshExprMVarAt c.lctx c.insts ty
  let .mvar mi := m | throwError "#rel_compile reify: `{c.d}`: the premise {m} of the call of {n} is no metavariable"
  let a ← c.calls.get
  match a.findIdx? fun r => r.c == n && r.fixed == fixed with
  | some j => c.calls.set (a.modify j fun r => { r with ms := r.ms.push mi })
  | none => c.calls.set (a.push ⟨n, fixed, e, sub, #[mi]⟩)
  return m

/-- The row laws that read `e`, a word `h` at its arguments. In a family's body a word whose arguments read the family's
    parts or a binder keeps its row only where the row commutes with keying (`Prim.keyLift`: `star`, `dom`, `ran`), as it
    then runs keyed as one row (`Tm.liftRow`); any other is read by its definition, whose nodes lift where its row
    (`pull`) has none. A closed use is the constant family of its row (`Tm.const`), a head that is no word its laws. -/
meta def Ctx.laws (c : Ctx) (h : Name) (e : Lean.Expr) : MetaM (List Name) := do
  let ls := (c.leaves.find? h).getD []
  let env ← getEnv
  let word := isRel env h ||
    (relModExt.getState env).contains (((env.getModuleIdxFor? h).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule)
  let opens := c.binds.map (·.2.2.2.2)
  unless c.fam && word && e.hasAnyFVar (fun x => c.base.containsFVar x && !c.δ.containsFVar x || opens.contains (.fvar x)) do return ls
  ls.filterM fun t => do
    let some (_, l, _) := (← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels t))).2.2.eq? | return false
    let (``Prim.den, #[r, _, _, _]) := l.getAppFnArgs | return false
    return (← evalWhnf (mkApp (mkConst ``Prim.keyLift) r)).isConstOf ``Bool.true

/-- The table `T` of the calls `t` reads, each entry followed by its callee's own table and a family's by the calls its
    body reads, and `Tab δ T` from their premises. -/
meta def Ctx.table (c : Ctx) (t : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let entry := mkConst ``Entry
  let nil := mkApp (mkConst ``List.nil [0]) entry
  let keys (e : Lean.Expr) (ks : Array (Lean.Expr × Lean.Expr)) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
    let r ← IO.mkRef ks
    e.forEach' fun s => do
      if let (``Tm.call, #[_, _, k, _, os]) := s.getAppFnArgs then r.modify (·.push (k, os))
      return true
    r.get
  -- newest first, so a call is met after every body that reads it
  let mut ks ← keys (← instantiateMVars t) #[]
  let mut rs : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for r in (← c.calls.get).reverse do
    let (e, sub) := (← instantiateMVars r.e, ← instantiateMVars r.sub)
    let (``Entry.mk, #[k, os, _, _, _, b]) := e.getAppFnArgs | throwError "#rel_compile reify: `{c.d}`: {e} is no `Entry.mk …`"
    unless ks.any (· == (k, os)) do continue
    rs := rs.push (e, sub, ← c.prem r.c r.fixed e sub)
    if sub.isAppOfArity ``List.nil 1 then ks ← keys b ks
  let hnil := mkApp2 (mkConst ``List.forall_mem_nil [0]) entry (← withLocalDeclD `e entry fun x => mkLambdaFVars #[x] (mkApp2 (mkConst ``Callee.Has) c.δ x))
  rs.foldrM (init := (nil, hnil)) fun (e, sub, h) (T, hT) => do
    return (mkApp3 (mkConst ``List.cons [0]) entry e (← mkAppM ``HAppend.hAppend #[sub, T]), mkAppN (mkConst ``Callee.Tab.call) #[c.δ, e, sub, T, h, hT])

/-- The row laws of the imported modules, by file (`leafLaws`): a file's imports never change while it elaborates. -/
meta initialize leafCache : IO.Ref (Name × NameMap (List Name)) ← IO.mkRef (.anonymous, {})

/-- The row laws of the environment, `Prim.den r A B ss = D …` by the head constant of `D …`:
    a row is the leaf whose meaning `D` is no constructor's image. -/
meta def leafLaws : MetaM (NameMap (List Name)) := do
  let env ← getEnv
  -- the imported part is scanned once per file (`leafCache`), the file's own constants at each call
  let (k, imp) ← leafCache.get
  let imp ← if k == env.mainModule then pure imp else do
    let imp := env.constants.map₁.fold (init := {}) fun m n ci => leafAdd env m n ci
    leafCache.set (env.mainModule, imp); pure imp
  return env.constants.map₂.foldl (init := imp) fun m n ci => leafAdd env m n ci
where
  leafAdd (env : Environment) (m : NameMap (List Name)) (n : Name) (ci : ConstantInfo) : NameMap (List Name) := Id.run do
    unless wasOriginallyTheorem env n do return m
    let some (_, l, r) := ci.type.getForallBody.eq? | return m
    let h := r.getAppFn.constName?.getD .anonymous
    -- a word law (`@[rel law]`, `lhs = fun …`: a word whose Lean body has no head) reads its headless right side as its
    -- left side, a term of the language; any other equation is no row
    -- a run law (`estSet : est Q = elems ≫ Row.est …`): a word equal to a composite holding its own row, read left to
    -- right as `Expand.useDef` runs the word as that row, keyed by the word
    let hl := l.getAppFn.constName?.getD .anonymous
    if isRel env n && !(rowsOf hl).isEmpty && (r.find? (·.isConstOf hl)).isNone &&
        (compSpine r).any fun y => (rowsOf (y.getAppFn.constName?.getD .anonymous)).any fun p => (rowsOf hl).any (·.sym == p.sym) then
      return m.insert hl (n :: (m.find? hl).getD [])
    unless l.isAppOfArity ``Prim.den 4 || (r.isLambda && isRel env n) do return m
    -- a meaning with no head constant (`fun p ys => ys = p.1 :: p.2`) is tried against every word no other law reads
    return m.insert h (n :: (m.find? h).getD [])

/-- The slot `j` at `P ⟶ Q` read through the binders `bs` (innermost first, each `(ρ, k, A, B, X)` the valuation
    `ρ.bind k X`): `bind_of_ne` past each other `k`, then `bind_self` at the binder of `j`, read as its `X`; past
    them all, the outermost valuation's own `j`. `none` through no binder. -/
meta def readSlot : List (Lean.Expr × Nat × Lean.Expr × Lean.Expr × Lean.Expr) → Nat → Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr)
  | [], _, _, _ => pure none
  | (ρ, k, A, B, X) :: bs, j, P, Q => do
    if k == j then return some (mkAppN (mkConst ``Val.bind_self) #[ρ, mkNatLit k, A, B, X])
    let ne ← mkDecideProof (mkNot (← mkEq (mkNatLit j) (mkNatLit k)))
    let step := mkAppN (mkConst ``Val.bind_of_ne) #[ρ, mkNatLit k, mkNatLit j, A, B, P, Q, X, ne]
    match ← readSlot bs j P Q with
    | none => pure (some step)
    | some q => some <$> mkEqTrans step q

/-- `f as` with the arguments `kids` (position ↦ what was read there) replaced by their terms' meanings: the proof
    `f …(sᵢ.den ρ)… = f …eᵢ…`, `none` where every `kid` holds by the clauses. -/
meta def cong (e : Lean.Expr) (kids : List (Nat × Out)) : MetaM (Option Lean.Expr) := do
  let (f, as) := (e.getAppFn, e.getAppArgs)
  let mut acc : Option Lean.Expr := none
  for (a, i) in as.toList.zipIdx do
    match (kids.lookup i).bind (·.p), acc with
    | some p, none => acc := some (← mkCongrArg (mkAppN f (as.extract 0 i)) p)
    | some p, some q => acc := some (← mkCongr q p)
    | none, some q => acc := some (← mkCongrFun q a)
    | none, none => pure ()
  return acc

/-- `s.den ρ` by its clause (`Tm.den.eq_N`) where `s` is a constructor node: cited, since the kernel matching the clause by
    reduction runs `Tm.den`'s recursor, which computes each child to constructor form (a family's lift). -/
meta def denClause (ρ A B s : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some k := s.getAppFn.constName? | return none
  for eq in (← getEqnsFor? ``Tm.den).getD #[] do
    let k' ← mkConstWithFreshMVarLevels eq
    let some (_, .app _ s', _) := (← inferType k').getForallBody.eq? | throwError "#rel_compile reify: {eq} states no `Tm.den ρ s = …`"
    unless s'.getAppFn.constName? == some k do continue
    let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType k')
    let some (_, lhs, _) := ty.eq? | continue
    unless ← isDefEq lhs (mkAppN (mkConst ``Tm.den) #[ρ, A, B, s]) do continue
    return some (mkAppN k' (← ms.mapM instantiateMVars))
  return none

meta def trans? (p : Lean.Expr) : Option Lean.Expr → MetaM Lean.Expr
  | none => pure p
  | some q => mkEqTrans p q

/-- `⟨X, Y, T⟩ : Sem`. -/
meta def sem (X Y T : Lean.Expr) : Lean.Expr :=
  let o := mkConst ``Obj
  -- `Rel.{u, v} : Sort u → Sort v → …` and `Obj.El x : Type = Sort 1`: levels `[1, 1]`; `[0, 0]` is ill-typed in the kernel
  let rel (x y : Lean.Expr) := mkApp2 (mkConst ``_root_.Rel [1, 1]) (mkApp (mkConst ``Obj.El) x) (mkApp (mkConst ``Obj.El) y)
  let inner := Lean.mkLambda `Y .default o (rel X (.bvar 0))
  let outer := Lean.mkLambda `X .default o (mkApp2 (mkConst ``Sigma [0, 0]) o (Lean.mkLambda `Y .default o (rel (.bvar 1) (.bvar 0))))
  mkApp4 (mkConst ``Sigma.mk [0, 0]) o outer X (mkApp4 (mkConst ``Sigma.mk [0, 0]) o inner Y T)

/-- The sides `(X, Y, T)` of a list literal of `Sem`s. -/
meta partial def sems (ss : Lean.Expr) : MetaM (List (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let ss ← whnfR ss
  match ss.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, h, t]) =>
    let (``Sigma.mk, #[_, _, X, i]) := (← whnfR h).getAppFnArgs | throwError "reify: {h} is no `⟨X, Y, T⟩`"
    let (``Sigma.mk, #[_, _, Y, T]) := (← whnfR i).getAppFnArgs | throwError "reify: {i} is no `⟨Y, T⟩`"
    return (X, Y, T) :: (← sems t)
  | _ => throwError "reify: {ss} is no list literal of arguments"

meta def obj : MetaM Lean.Expr := mkFreshExprMVar (mkConst ``Obj)

/-- The object `X` when `t` is `Obj.El X` as written; a carrier Lean unfolded names none. -/
meta def elObj? (t : Lean.Expr) : Option Lean.Expr := match t.consumeMData.getAppFnArgs with
  | (``Obj.El, #[x]) => some x
  | _ => none

/-- The pairs `[p, q, …]` of a literal `{p, q, …}` as Lean reads it (`insert p (singleton q)`); none for any other term. -/
meta partial def litPairs? (e : Lean.Expr) : Option (List Lean.Expr) := match e.consumeMData.getAppFnArgs with
  | (``Singleton.singleton, #[_, _, _, p]) => some [p]
  | (``Insert.insert, #[_, _, _, p, r]) => (p :: ·) <$> litPairs? r
  | _ => none

/-- The object a literal's side is written at, as `litCol` reads it: a declared object by its name. -/
meta def otyOf : OExp → Option OTy
  | .name _ n => some (.base n)
  | .prod a b => return .prod (← otyOf a) (← otyOf b)
  | .sum a b => return .sum (← otyOf a) (← otyOf b)
  | .list a => return .arr (← otyOf a)
  | .set a => return .set (← otyOf a)
  | _ => none

/-- The objects `Xs` of the definition `d` as the elaborator's `oty` reads them, at the program's objects `objs` and the
    base objects `Xs` name, which it returns with them; one `otyOf` does not name (`Line W`, `N.tipTree`) is none. -/
meta def objsAt (d : Name) (objs : Objs) (Xs : List Lean.Expr) : MetaM (Objs × List (Option OTy)) := do
  -- a declared alias (`abbrev N : Obj := Obj.long`, `obj N = long`) is read at the object it stands for, as the
  -- elaborator's `oty` reads it
  -- an object an opened `rel_module` declares is kept under its program's name `m.prog.X` (the registry's `Ext.const`,
  -- as `reifyOne` names a program's definitions), not the written `m.X`
  let reg := Expand.relRegistry.getState (← getEnv)
  let qual := (Xs.flatMap (·.getUsedConstants.toList)).filterMap fun k => reg.progs.toList.findSome? fun (p, _) =>
    let q := p ++ k.replacePrefix p.getPrefix .anonymous
    if p.getPrefix.isPrefixOf k && (reg.exts[q]?.any (·.1.obj)) then some (short k, q.toString) else none
  let rec unalias : Nat → OTy → OTy
    | 0, o => o
    | k + 1, o => match o with
      | .base m => match objs.lookup m with
        | none => match qual.lookup m with
          | some q => if q == m then o else unalias k (.base q)
          | none => o
        | some { ty := .base m', .. } => if m' == m then o else unalias k (.base m')
        | some { ty, .. } => if ty.mvs.isEmpty then unalias k ty else o
      | .prod a b => .prod (unalias k a) (unalias k b)
      | .sum a b => .sum (unalias k a) (unalias k b)
      | .arr a => .arr (unalias k a)
      | .set a => .set (unalias k a)
      | o => o
  -- a base object the program does not declare (`Obj.one`, `Obj.long`) is read as `#rel_compile` declares it (`bases`)
  let mut os := objs
  for k in Xs.flatMap (·.getUsedConstants.toList) do
    let some (n, od) ← base? (mkConst k) | continue
    match ← (objInfo {} n od).run with
    | .ok i => os := (n, i) :: os
    | .error ε => throwError "#rel_compile reify: `{d}`: the base object {n}: {ε.msg}"
  return (os, ← Xs.mapM fun X => return (otyOf (← oexp d [] X)).map (unalias (os.length + 1)))

/-- The literal `e = {p, …}` at `A ⟶ B`, read from its Lean pairs `ps` as the elaborator reads a written one (`tup`,
    `litCol` with the program's objects `objs`): `Tm.val (Gen.relV …).1`, `rep T = lits (ks.zip vs)` (`relV_lits`) and
    its decoded rows the written pairs by `decide`. -/
meta def lit (d : Name) (ps : Parts) (objs : Objs) (e A B : Lean.Expr) (pairs : List Lean.Expr) : MetaM Out := do
  let fail {α : Type} (why : MessageData) : MetaM α := throwError "#rel_compile reify: `{d}`: {why}: {e}"
  let (A, B) := (← instantiateMVars A, ← instantiateMVars B)
  if A.hasFVar || B.hasFVar || A.hasMVar || B.hasMVar then
    fail m!"a literal at {A} ⟶ {B}, an object no declaration fixes: its table is built at a closed object only"
  let rows ← pairs.mapM fun p => match p.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, v]) => return (← tup ps d a, ← tup ps d v)
    | _ => fail m!"the literal row {p} is no pair `(a, v)`"
  let (objs, oA, oB) ← match ← objsAt d objs [A, B] with
    | (objs, some oA :: some oB :: _) => pure (objs, oA, oB)
    | _ => fail m!"no object reads {A} or {B}"
  let ok {α : Type} (x : Except Err α) : MetaM α := match x with
    | .ok r => pure r
    | .error ε => fail m!"{ε.msg}"
  let ka ← ok (litCol objs {} default default rows.length.toUSize oA (rows.map (·.1)))
  let vb ← ok (litCol objs {} default default rows.length.toUSize oB (rows.map (·.2)))
  let (oA, oB) := (Expand.oE ka.1, Expand.oE vb.1)
  unless (← isDefEq A oA) && (← isDefEq B oB) do fail m!"its table is at {oA} ⟶ {oB}"
  let n := Expand.uE rows.length.toUSize
  let cols : Expand.LitM (Lean.Expr × Lean.Expr) := return (← Expand.valsE false ka.1 _ ka.2, ← Expand.valsE false vb.1 _ vb.2)
  let (ke, ve) ← match cols.run' {} with
    | .ok r => pure r
    | .error s => fail m!"{s}"
  let c := mkAppN (mkConst ``Gen.relV) #[oA, oB, n, ke, ve]
  let T ← mkAppM ``Prod.fst #[c]
  let (some hk, some hv) := (← Rel.Prog.rowsOf ke, ← Rel.Prog.rowsOf ve) | fail "its columns are no literal words `rowsOf` reads"
  let (.app _ ks, .app _ vs) := (← inferType hk, ← inferType hv) | fail "a `RowsOf` proof states no `RowsOf c xs`"
  let zs ← mkAppM ``List.zip #[ks, vs]
  let ws ← mkListLit (← inferType (pairs.headD zs)) pairs
  let law := mkAppN (mkConst ``relV_lits) #[oA, oB, n, ke, ve, ks, vs, hk, hv, zs, ← mkEqRefl zs]
  let rows ← mkCongrArg (mkApp2 (mkConst ``lits) (mkApp (mkConst ``Obj.El) oA) (mkApp (mkConst ``Obj.El) oB))
    (← mkDecideProof (← mkEq zs ws))
  return { s := mkAppN (mkConst ``Tm.val) #[oA, oB, T], p := some (← mkEqTrans law rows) }

/-- `fun x y => b` whose body, with reducible definitions unfolded (`>` is `<` flipped), is a head applied to `y` then `x`:
    the relation `fun a b => head a b`, of which `e` is the converse. -/
meta def converse? (e : Lean.Expr) : MetaM (Option Lean.Expr) :=
  lambdaBoundedTelescope e 2 fun xs b => do
    let #[x, y] := xs | return none
    let b ← whnfR b
    let as := b.getAppArgs
    unless as.size ≥ 2 && as[as.size - 2]? == some y && as.back? == some x do return none
    let e' ← mkLambdaFVars #[y, x] (mkAppN b.getAppFn as)
    return if (e'.find? fun a => a.isFVar && xs.contains a).isSome then none else some e'

/-- `e : A ⟶ B` read as a term `s : Tm A B` with `s.den ρ = e`; a subterm no rule reads is an error naming `c.d`. -/
meta partial def go (c : Ctx) (e : Lean.Expr) (A B : Lean.Expr) : MetaM Out := do
  let e := e.consumeMData.headBeta
  let key := (e, c.ρ)
  if let some (X, Y, o, rs) := (← c.memo.get)[key]? then
    let st ← saveState
    -- its calls' premises made again: one made at the first read is undone when a law around that read failed
    if (← isDefEq A X) && (← isDefEq B Y) then return { o with p := o.p.map (·.instantiateRev (← rs.mapM fun r => c.prem r.c r.fixed r.e r.sub)) }
    st.restore
  let o ← read c e A B
  let inst (x : Lean.Expr) : MetaM Lean.Expr := if x.hasMVar then instantiateMVars x else pure x
  let (X, Y, s) := (← inst A, ← inst B, ← inst o.s)
  let p ← o.p.mapM inst
  -- kept with its calls' premises abstracted (`Ctx.prem`), the metavariables `reifyDef` gives once the table is known
  let ms ← match p with | some p => getMVars p | none => pure #[]
  let calls ← c.calls.get
  if let some rs := ms.mapM fun m => calls.find? (·.ms.contains m) then
    unless X.hasMVar || Y.hasMVar || s.hasMVar do
      c.memo.modify (·.insert key (X, Y, { s, p := p.map (·.abstract (ms.map .mvar)) }, rs))
  return { s, p }
where
  /-- `e` at `A ⟶ B` read once: `go` keeps what it read at `(e, ρ)`. -/
  read (c : Ctx) (e : Lean.Expr) (A B : Lean.Expr) : MetaM Out := do
    let e := e.consumeMData.headBeta
    let fail {α : Type} (why : MessageData) : MetaM α := throwError "#rel_compile reify: `{c.d}`: {why}: {e}"
    let at_ (x y : Lean.Expr) : MetaM Unit := do
      unless ← isDefEq x y do fail m!"its object {← instantiateMVars y} is not {← instantiateMVars x}"
    let tm (k : Name) (as : Array Lean.Expr) : Lean.Expr := mkAppN (mkConst k) as
    -- a subterm whose Lean type is written `X ⟶ Y` (a call, an ascription) fixes the node's objects: they come from the
    -- Lean term, never from what an enclosing node leaves open (`R \ S` of two calls)
    if let (``Hom, #[X, Y]) := (← instantiateMVars (← inferType e)).consumeMData.getAppFnArgs then at_ A X; at_ B Y
    if let (``Val.v, #[b, k, X, Y]) := e.getAppFnArgs then if b == c.base then
      at_ A X; at_ B Y
      let some j := (← instantiateMVars k).nat? | fail "a read of the valuation at no numeral slot"
      return { s := tm ``Tm.var #[A, B, k], p := ← readSlot c.binds j X Y }
    -- a variable bound by a `μ` or `ν` around the node: its slot
    if let some (_, k, X, Y, _) := c.binds.find? (·.2.2.2.2 == e) then
      at_ A X; at_ B Y
      return { s := tm ``Tm.var #[A, B, mkNatLit k], p := ← readSlot c.binds k X Y }
    -- `have x := v; b` is `b` with `v` for `x`: one term to the kernel, which unfolds the `have` (zeta)
    if let .letE _ _ v b _ := e then return ← go c (b.instantiate1 v) A B
    if let some pairs := litPairs? e then
      return ← lit c.d c.ps (← c.objs) e A B pairs
    let (f, as) := (e.getAppFn, e.getAppArgs)
    -- a meaning with no head constant (`listRelator.map T`, a projection) is a row's meaning or no term's
    let some h := f.constName? | do
      -- `fun x y => x > y`: its body unfolds (reducibly) to the order with its arguments swapped, so it is the converse of
      -- `fun a b => a < b`, equal by `rfl`
      if let some e' ← converse? e then
        let o ← go c e' B A
        return { s := tm ``Tm.conv #[B, A, o.s], p := ← cong (← mkAppM ``flip #[e']) [(3, o)] }
      leaf c e A B fail
    let ex ← Compile.explicit f as
    -- equal siblings (`R × R`, `a ⊓ a`) take successive argument positions, not the first one twice
    let kidsAt (kids : List (Lean.Expr × Out)) : List (Nat × Out) :=
      (kids.foldl (fun (acc : List (Nat × Out)) (x, o) =>
        acc ++ [((as.toList.zipIdx.find? fun (a, i) => a == x && !acc.any (·.1 == i)).elim as.size (·.2), o)]) [])
    let node (s : Lean.Expr) (kids : List (Lean.Expr × Out)) : MetaM Out := do
      let some q ← cong e (kidsAt kids) | return { s }
      return { s, p := some (← match ← denClause c.ρ A B s with | some d => mkEqTrans d q | none => pure q) }
    -- a composite `L` with a `@[rel_fuse]` theorem `L = R` (`setify ≫ est Q`) runs as the rows `R`, as the build path
    -- runs it: the theorem's left side matched at `e`'s own `≫` spine, its right side read, the theorem the proof
    let heads (x : Lean.Expr) := (compSpine x).map (·.getAppFn.constName?)
    -- a law `L = R` whose `L` matches `e`: `R` read, the law the proof
    let byLaw (n : Name) : MetaM (Option Out) := do
      let st ← saveState
      let k ← mkConstWithFreshMVarLevels n
      let (ms, _, ty) ← forallMetaTelescope (← inferType k)
      let some (_, l, r) := ty.eq? | st.restore; return none
      unless heads l == heads e && (← isDefEq (← inferType l) (← inferType e)) && (← isDefEq l e) && (← ms.allM fun m => do
          let .mvar mi := m | fail m!"the law {n} has the argument {m}, no metavariable"
          mi.isAssigned) do
        st.restore; return none
      let o ← go c (← instantiateMVars r) A B
      let law ← mkEqSymm (mkAppN k (← ms.mapM instantiateMVars))
      return some { s := o.s, p := some (← match o.p with | none => pure law | some q => mkEqTrans q law) }
    for n in (fuseExt.getState (← getEnv)).eraseDups do
      if let some o ← byLaw n then return o
    -- `c(ps)°` by its converse law (`convLaws`, `perm° = perm`), as the build path's `Expand.read` applies it: the
    -- right side runs where the converse of `c`'s planned body would run from the side nothing bounds
    -- a law onto a call (`perm`), never onto a row's meaning (`(<)° = fun y x => …`), which only the row reads
    let callLaws (hc : Name) : MetaM (List Name) := do
      unless isRel (← getEnv) hc do return []
      (← convLawsOf [] (· == hc)).filterM fun n => do
        let some (_, _, r) := ((← getEnv).find? n).bind (·.type.getForallBody.consumeMData.eq?) | return false
        return r.getAppFn.constName?.any (isRel (← getEnv))
    if h == ``flip then if let a :: List.nil := ex then
      -- `x°° = x` (`flip (flip x)` is `x` by unfolding, also through a definition whose body is a converse),
      -- read before an inner converse is pushed apart
      if let (``flip, #[_, _, _, x]) := a.getAppFnArgs then return ← go c x A B
      if let some a' ← unfoldDefinition? a then
        if let (``flip, #[_, _, _, x]) := a'.getAppFnArgs then return ← go c x A B
      if let some hc := a.getAppFn.constName? then
        for n in ← callLaws hc do
          if let some o ← byLaw n then return o
      -- a coreflexive (`ok Q`, `dom R`) is its own converse: `x° = x`, read as `x`
      if let some α := as[0]? then if let some law ← coreflRecip? α a then
        let o ← go c a B A
        let law ← mkEqSymm law
        return { s := o.s, p := some (← match o.p with | none => pure law | some q => mkEqTrans q law) }
      -- `(x ≫ y)° = y° ≫ x°`, `(x ⊓ y)° = x° ⊓ y°` (by unfolding, as `⊔`) where every factor has such a law
      -- (`(perm ≫ perm)°`, `(perm ⊓ perm)°`); one without stays whole, its converse run from the side the context knows
      let rec hasLaw (x : Lean.Expr) : MetaM Bool := do
        if let (hm, #[_, _, y, z]) := x.getAppFnArgs then
          if hm == ``Min.min || hm == ``Max.max then return (← hasLaw y) || (← hasLaw z)
        -- a factor's converse is named: a law onto a call (`perm° = perm`), a row's converse row (`uncons° = cons`),
        -- or a converse's (`x°° = x`)
        (compSpine x).allM fun x => do
          let some c := x.getAppFn.constName? | return false
          return c == ``flip || ((Prim.find? c.lastComponentAsString).bind (·.conv)).isSome || !(← callLaws c).isEmpty ||
            (← coreflLe? x).isSome
      if let (hm, #[_, _, x, y]) := a.getAppFnArgs then
        if (hm == ``Min.min || hm == ``Max.max) && (← hasLaw a) then
          return ← go c (← mkAppM hm #[← mkAppM ``flip #[x], ← mkAppM ``flip #[y]]) A B
      if let (``Relation.Comp, #[_, _, _, x, y]) := a.getAppFnArgs then
        if ← hasLaw a then
          let o ← go c (← mkAppM ``Relation.Comp #[← mkAppM ``flip #[y], ← mkAppM ``flip #[x]]) A B
          let law ← mkEqSymm (← mkAppOptM ``Relation.flip_comp #[none, none, none, x, y])
          return { s := o.s, p := some (← match o.p with | none => pure law | some q => mkEqTrans q law) }
    if h == ``Relation.Comp then if let a :: b :: List.nil := ex then return ← do
      -- a row whose meaning is a composition (`setify ≫ est Q`, the list row `est`) is read whole, before the split
      unless (← c.laws h e).isEmpty do
        let st ← saveState
        -- only a miss falls through: a law that matched and failed below fails here too, else each level reads twice
        let miss ← IO.mkRef false
        try return ← leaf c e A B (fun m => do miss.set true; fail m) (keyed := true) catch ex =>
          unless ← miss.get do throw ex
          st.restore
      let M ← obj
      if let some x := as[1]?.bind elObj? then at_ x M
      -- a literal's table needs its objects closed: its sibling, read first, fixes the middle object
      let (oa, ob) ← if (litPairs? a).isSome && (litPairs? b).isNone then do let ob ← go c b M B; pure (← go c a A M, ob)
        else pure (← go c a A M, ← go c b M B)
      node (tm ``Tm.comp #[A, M, B, oa.s, ob.s]) [(a, oa), (b, ob)]
    if h == ``flip then if let a :: List.nil := ex then return ← do
      let o ← go c a B A; node (tm ``Tm.conv #[B, A, o.s]) [(a, o)]
    if h == ``Min.min then if let a :: b :: List.nil := ex then return ← do
      let (oa, ob) := (← go c a A B, ← go c b A B); node (tm ``Tm.meet #[A, B, oa.s, ob.s]) [(a, oa), (b, ob)]
    if h == ``Max.max then if let a :: b :: List.nil := ex then return ← do
      let (oa, ob) := (← go c a A B, ← go c b A B); node (tm ``Tm.join #[A, B, oa.s, ob.s]) [(a, oa), (b, ob)]
    if h == ``SDiff.sdiff then if let a :: b :: List.nil := ex then return ← do
      let (oa, ob) := (← go c a A B, ← go c b A B); node (tm ``Tm.diff #[A, B, oa.s, ob.s]) [(a, oa), (b, ob)]
    if h == ``Bot.bot then if let List.nil := ex then
      return { s := tm ``Tm.zero #[A, B] }
    -- `⊤` is `top` onto all of `B`: its clause is `⊤ ≫ 𝟙`, which Mathlib's `comp_eq` reads as `⊤`
    if h == ``Top.top then if let List.nil := ex then return ← do
      let s := tm ``Tm.top #[A, B, tm ``Tm.id #[B]]
      -- one constant for the type and the proof: a second fresh copy leaves the proof's universe levels unassigned
      let law ← mkConstWithFreshMVarLevels ``Relation.comp_eq
      let (ms, _, ty) ← forallMetaTelescope (← inferType law)
      let some (_, _, r) := ty.eq? | fail "Relation.comp_eq is no equation"
      at_ r e
      return { s, p := some (← instantiateMVars (mkAppN law ms)) }
    if h == ``Eq then if let List.nil := ex then
      at_ A B; return { s := tm ``Tm.id #[A] }
    if h == ``Rel.Core.Rel.rpair then if let a :: b :: List.nil := ex then return ← do
      let (X, Y) := (← obj, ← obj)
      at_ (mkApp2 (mkConst ``Obj.prod) X Y) B
      let (oa, ob) := (← go c a A X, ← go c b A Y)
      node (tm ``Tm.pair #[A, X, Y, oa.s, ob.s]) [(a, oa), (b, ob)]
    if h == ``Rel.Core.Rel.graph then if let g :: List.nil := ex then return ← do
      let X ← obj
      if g.isAppOf ``Prod.fst then
        at_ (mkApp2 (mkConst ``Obj.prod) B X) A; return { s := tm ``Tm.outl #[B, X] }
      if g.isAppOf ``Prod.snd then
        at_ (mkApp2 (mkConst ``Obj.prod) X B) A; return { s := tm ``Tm.outr #[X, B] }
      if g.isAppOf ``Sum.inl then
        at_ (mkApp2 (mkConst ``Obj.sum) A X) B; return { s := tm ``Tm.inl #[A, X] }
      if g.isAppOf ``Sum.inr then
        at_ (mkApp2 (mkConst ``Obj.sum) X A) B; return { s := tm ``Tm.inr #[X, A] }
      -- `α` of a polynomial `F`, written `graph (PF.initial F).alpha` or `graph F.alpha`, is `Tm.alpha F`: its meaning
      -- `alphaDen` is that graph at a concrete `F` (`PF.alphaDen_initial`, the cast `rfl`)
      let pf? : Option Lean.Expr := match g.consumeMData.getAppFnArgs with
        | (``Rel.Core.InitialAlgebra.alpha, xs) => match xs.back?.map (·.consumeMData.getAppFnArgs) with
          | some (``Rel.Lang.PF.initial, #[F]) => some F
          | _ => none
        | (``Rel.Lang.PF.alpha, #[F]) => some F
        | _ => none
      if let some F := pf? then
        let fx := mkApp (mkConst ``Obj.fix) F
        let FA ← mkAppM ``Rel.Lang.PF.app #[F, .lam `_ (mkConst ``Nat) fx .default]
        at_ fx B; at_ FA A
        let s := tm ``Tm.alpha #[FA, F, ← mkEqRefl FA]
        let law := mkApp2 (mkConst ``Rel.Lang.PF.alphaDen_initial) F (← mkEqRefl (mkApp (mkConst ``Obj.El) FA))
        return { s, p := some (← mkExpectedTypeHint law (← mkEq (tm ``Tm.den #[c.ρ, FA, fx, s]) e)) }
      leaf c e A B fail
    if h == ``Rel.Lang.lamDen then if let r :: List.nil := ex then return ← do
      let X ← obj
      at_ (mkApp (mkConst ``Obj.arr) X) B
      let o ← go c r A X
      node (tm ``Tm.lam #[A, X, o.s]) [(r, o)]
    if h == ``Rel.Lang.memDen then if let List.nil := ex then
      at_ (mkApp (mkConst ``Obj.arr) B) A; return { s := tm ``Tm.mem #[B] }
    if h == ``Rel.Lang.foldDen then if let z :: S :: List.nil := ex then return ← do
      let E ← obj
      at_ (mkApp (mkConst ``Obj.arr) E) A
      let (oz, oS) := (← go c z B B, ← go c S (mkApp2 (mkConst ``Obj.prod) B E) B)
      node (tm ``Tm.fold #[E, B, oz.s, oS.s]) [(z, oz), (S, oS)]
    if h == ``Rel.Lang.foldrDen then if let z :: S :: List.nil := ex then return ← do
      let E ← obj
      at_ (mkApp (mkConst ``Obj.arr) E) A
      let (oz, oS) := (← go c z B B, ← go c S (mkApp2 (mkConst ``Obj.prod) E B) B)
      node (tm ``Tm.foldr #[E, B, oz.s, oS.s]) [(z, oz), (S, oS)]
    if h == ``Rel.Lang.ldivDen then if let R :: S :: U :: V :: List.nil := ex then return ← do
      let X ← obj
      let (oR, oS, oU, oV) := (← go c R X A, ← go c S X B, ← go c U A A, ← go c V B B)
      node (tm ``Tm.ldiv #[X, A, B, oR.s, oS.s, oU.s, oV.s]) [(R, oR), (S, oS), (U, oU), (V, oV)]
    if h == ``Rel.Lang.rdivDen then if let R :: S :: U :: V :: List.nil := ex then return ← do
      let X ← obj
      let (oR, oS, oU, oV) := (← go c R A X, ← go c S B X, ← go c U A A, ← go c V B B)
      node (tm ``Tm.rdiv #[A, B, X, oR.s, oS.s, oU.s, oV.s]) [(R, oR), (S, oS), (U, oU), (V, oV)]
    -- `R / S`, `R \ S` are `Tm.rdiv`, `Tm.ldiv` cut to `𝟙` (`Tm.rdiv_den_id`): read before the word's definition unfolds to a lambda
    if h == ``Rel.Core.Rel.rdiv then if let R :: S :: List.nil := ex then return ← do
      let X ← obj
      let (oR, oS) := (← go c R A X, ← go c S B X)
      let law := mkAppN (mkConst ``Tm.rdiv_den_id) #[c.ρ, A, B, X, oR.s, oS.s]
      return { s := tm ``Tm.rdiv #[A, B, X, oR.s, oS.s, tm ``Tm.id #[A], tm ``Tm.id #[B]], p := some (← trans? law (← cong e (kidsAt [(R, oR), (S, oS)]))) }
    if h == ``Rel.Core.Rel.ldiv then if let R :: S :: List.nil := ex then return ← do
      let X ← obj
      let (oR, oS) := (← go c R X A, ← go c S X B)
      let law := mkAppN (mkConst ``Tm.ldiv_den_id) #[c.ρ, X, A, B, oR.s, oS.s]
      return { s := tm ``Tm.ldiv #[X, A, B, oR.s, oS.s, tm ``Tm.id #[A], tm ``Tm.id #[B]], p := some (← trans? law (← cong e (kidsAt [(R, oR), (S, oS)]))) }
    -- `R × S` is the definition `⟨π₁R, π₂S⟩` (`Tm.prod`), equal by `Tm.prod_den`
    if h == ``Rel.Core.Rel.rprodMap then if let R :: S :: List.nil := ex then
      let (X, Y, Z, W) := (← obj, ← obj, ← obj, ← obj)
      at_ (mkApp2 (mkConst ``Obj.prod) X Z) A; at_ (mkApp2 (mkConst ``Obj.prod) Y W) B
      let (oR, oS) := (← go c R X Y, ← go c S Z W)
      let law := mkAppN (mkConst ``Tm.prod_den) #[c.ρ, X, Y, Z, W, oR.s, oS.s]
      return { s := tm ``Tm.prod #[X, Y, Z, W, oR.s, oS.s], p := some (← trans? law (← cong e (kidsAt [(R, oR), (S, oS)]))) }
    -- `F(R)` of a polynomial `F` (`(PF.relator F).map R`, as a fold's body `hyloStep` writes it) is `PF.map PF.tmAlg F`
    -- at `R` in every `X` place: equal by `PF.map_den_cast`, the casts `rfl` at a concrete `F`
    if h == ``Rel.Core.MonoRelator.map then if let #[_, _, M, _, _, R] := as then
      if let (``Rel.Core.Relator.toMonoRelator, #[_, _, P]) := M.consumeMData.getAppFnArgs then
        if let (``Rel.Lang.PF.relator, #[b, F]) := P.consumeMData.getAppFnArgs then return ← do
          let (X, Y) := (← obj, ← obj)
          let o ← go c R X Y
          let (X, Y) := (← instantiateMVars X, ← instantiateMVars Y)
          let lam (t : Lean.Expr) : Lean.Expr := .lam `_ (mkConst ``Nat) t .default
          let (FX, FY) := (← mkAppM ``Rel.Lang.PF.app #[F, lam X], ← mkAppM ``Rel.Lang.PF.app #[F, lam Y])
          at_ FX A; at_ FY B
          let s ← mkAppM ``Rel.Lang.PF.map #[mkConst ``Rel.Lang.PF.tmAlg, F, lam o.s]
          let el (Z : Lean.Expr) : MetaM Lean.Expr := mkEqRefl (mkApp (mkConst ``Obj.El) Z)
          let law := mkAppN (mkConst ``Rel.Lang.PF.map_den_cast) #[b, F, X, Y, o.s, c.ρ, ← el FX, ← el FY]
          let e' := mkAppN f (as.pop.push (mkAppN (mkConst ``Tm.den) #[c.ρ, X, Y, o.s]))
          let law ← mkExpectedTypeHint law (← mkEq (tm ``Tm.den #[c.ρ, FX, FY, s]) e')
          return { s, p := some (← trans? law (← cong e (kidsAt [(R, o)]))) }
    -- a universe `range lo hi` is an `i64` run read as `uni`, its rows decided; the column as `Expand.atomE` prints it,
    -- so the source term and the emitted one hold the same leaf (`addSound`)
    if h == ``Rel.Prog.range then if let lo :: hi :: List.nil := ex then return ← do
      let (some l, some u) := ((← instantiateMVars lo).int?, (← instantiateMVars hi).int?) | fail "its bounds are no integer literals"
      unless l ≤ u do fail "an empty range"
      unless u - l < 4294967295 do fail "a range of 2^32 rows or more"
      let n := USize.ofNat (u - l + 1).toNat
      let col ← ofExcept ((Expand.atomE .i64 n (Gen.range .i64 n (Int64.ofInt l).toUInt64).1).run' {})
      let #[_, .app _ N, w, hw] := col.getAppArgs | fail m!"its run {col} is no column of words"
      let law := mkConst (if col.isAppOf ``Gen.range then ``uni_range_run else ``uni_range)
      let U ← mkAppM ``Prod.fst #[col]
      -- `Tm.uni` at the objects of the node: `Vals ?A n` against `Arr i64 n` names no `?A`
      let (ms, _, r) ← forallMetaTelescope (← inferType (mkConst ``Tm.uni))
      let some u := ms.back? | fail "`Tm.uni` takes no argument"
      unless (← isDefEq r (mkApp2 (mkConst ``Tm) A A)) && (← isDefEq u U) do fail m!"its run {U} is no universe of {A}"
      return { s := ← instantiateMVars (mkAppN (mkConst ``Tm.uni) ms), p := some (← decideArgs (mkApp2 (mkApp3 law N w hw) lo hi)) }
    -- `μX : φ`, `νX : φ`: `φ` read under a binder, before the `Rel.Core` definitions unfold below
    if h == ``Rel.Core.Rel.mu || h == ``Rel.Core.Rel.nu then if let φ :: List.nil := ex then
      return ← fix c (h == ``Rel.Core.Rel.mu) φ A B fail
    -- `fam fun i => φ` (`f⟪F⟫`, §e): `φ` read over families, its call lifted (`fam`)
    if h == ``Rel.Prog.fam then if let some G := as.back? then return ← fam c e G A B fail
    -- a row law before a compiled definition's body (`est` by `estSet`): the row is the word's kernel; a word no law reads
    -- at these objects is read by its definition below
    unless (← c.laws h e).isEmpty do
      let st ← saveState
      let miss ← IO.mkRef false
      try return ← leaf c e A B (fun m => do miss.set true; fail m) catch ex =>
        unless ← miss.get do throw ex
        st.restore
        let env ← getEnv
        unless (← c.src? h).isSome || isRel env h || (relModExt.getState env).contains (modOf env h) ||
          (`Rel.Core).isPrefixOf (modOf env h) || (← getReducibilityStatus h) == .reducible do throw ex
    if let some src ← c.src? h then return ← call c e src A B fail
    -- a word of the language (`@[rel law]`), of a program or of the allegory core (`Core.Rel.junc` is `inl° ≫ R ⊔ …`)
    -- is read as its definition: its body is the syntax tree
    let env ← getEnv
    let mod := ((env.getModuleIdxFor? h).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule
    if isRel env h || (relModExt.getState env).contains mod || (`Rel.Core).isPrefixOf mod then
      if let some b ← unfoldDefinition? e then return ← go c b A B
    -- a reducible abbreviation (`π₁ := graph Prod.fst`) is read as what it abbreviates
    if (← getReducibilityStatus h) == .reducible then
      if let some b ← unfoldDefinition? e then return ← go c b A B
    fail "no constructor of `Tm`, row law or definition reads it"
  /-- `μX : φ` (`least`) or `νX : φ` at `A ⟶ B`: `φ X` read with `X` at the fresh slot `k` (`ρ.bind k X`), its proof
      closed under `funext`. `ν`'s bound `S` is the meet of the top-level conjuncts of `φ X` free of `X`, as the
      elaborator's `Pre.bound` takes it, and `φ X ≤ S` absorbs it (`Tm.den_nu`). -/
  fix (c : Ctx) (least : Bool) (φ A B : Lean.Expr) (fail : ∀ {α : Type}, MessageData → MetaM α) : MetaM Out := do
    let k := c.next
    -- the binder's type as `φ` states it: `_root_.Rel`'s universe levels are the environment's, not restated here
    let .forallE _ RT _ _ ← whnfR (← inferType φ) | fail m!"its body {φ} is no function of a relation"
    -- the proof `t.den ρ = e` of an `Out` read at `ρ`, `rfl` where the clauses give it
    let eqOf (ρ t e : Lean.Expr) (p : Option Lean.Expr) : MetaM Lean.Expr := match p with
      | some p => pure p
      | none => do let l := mkAppN (mkConst ``Tm.den) #[ρ, A, B, t]; mkExpectedTypeHint (← mkEqRefl l) (← mkEq l e)
    withLocalDeclD `X RT fun X => do
      let body := (mkApp φ X).headBeta.consumeMData
      let ρ' := mkAppN (mkConst ``Val.bind) #[c.ρ, mkNatLit k, A, B, X]
      let ob ← go { c with ρ := ρ', binds := (c.ρ, k, A, B, X) :: c.binds, next := k + 1 } body A B
      let b ← instantiateMVars ob.s
      let hb ← mkLambdaFVars #[X] (← eqOf ρ' b body ob.p)
      if least then
        let (w, n) := (toExpr s!"the μ of {c.d}", mkConst ``muCap)
        let p := mkAppN (mkConst ``Tm.den_mu) #[c.ρ, A, B, mkNatLit k, w, n, b, φ, hb]
        -- a hylomorphism `μ(hyloStep c h)` (a fold) runs on the keys in demand, bottom-up over `c`'s children
        -- (`Tm.hylo`, the same `μ`), where `Tm.mu` runs whole from `𝟘` and `c = α°` has no domain
        if φ.consumeMData.getAppFn.isConstOf ``Rel.Core.hyloStep then
          let s := mkAppN (mkConst ``Tm.hylo) #[A, B, mkNatLit k, toExpr s!"the hylomorphism of {c.d}", b]
          let some (_, _, r) := (← inferType p).eq? | fail m!"Tm.den_mu states no equation"
          return { s, p := some (← mkExpectedTypeHint p (← mkEq (mkAppN (mkConst ``Tm.den) #[c.ρ, A, B, s]) r)) }
        return { s := mkAppN (mkConst ``Tm.mu) #[A, B, mkNatLit k, w, n, b], p := some p }
      -- the conjuncts of `body`, each with `body ≤ cᵢ` (`inf_le_left`/`inf_le_right` down its path)
      let rec conj (t : Lean.Expr) : MetaM (List (Lean.Expr × Lean.Expr)) := do
        match t.consumeMData.getAppFnArgs with
        | (``Min.min, #[_, _, a, b]) =>
          let l ← (← conj a).mapM fun (x, p) => do return (x, ← mkAppM ``le_trans #[← mkAppOptM ``inf_le_left #[none, none, a, b], p])
          let r ← (← conj b).mapM fun (x, p) => do return (x, ← mkAppM ``le_trans #[← mkAppOptM ``inf_le_right #[none, none, a, b], p])
          return l ++ r
        | _ => return [(t, ← mkAppM ``le_refl #[t])]
      let some Xi := X.fvarId? | fail m!"its bound {X} is no local variable"
      let (s₀, p₀) :: cs := (← conj body).filter (!·.1.containsFVar Xi)
        | fail m!"νX needs a bound, a conjunct S of its body not mentioning X (⊤ for the whole object): {body}"
      -- the meet of the free conjuncts by the body's own `⊓` (a conjunct past the first makes `body` a meet)
      let (S, hle) ← cs.foldlM (init := (s₀, p₀)) fun (s, p) (x, q) => do
        return (mkAppN body.getAppFn (body.getAppArgs.extract 0 2 ++ #[s, x]), ← mkAppM ``le_inf #[p, q])
      let oS ← go c S A B
      let sS ← instantiateMVars oS.s
      let law := mkAppN (mkConst ``Tm.den_nu) #[c.ρ, A, B, mkNatLit k, sS, b, S, φ, ← eqOf c.ρ sS S oS.p, hb,
        ← mkLambdaFVars #[X] hle]
      return { s := mkAppN (mkConst ``Tm.nu) #[A, B, mkNatLit k, sS, b], p := some law }
  /-- A row: the law `Prim.den r A B ss = D …` whose right side is `e`, its arguments `ss` read as `arg` nodes. -/
  leaf (c : Ctx) (e A B : Lean.Expr) (fail : ∀ {α : Type}, MessageData → MetaM α) (keyed := false) : MetaM Out := do
    let h := e.getAppFn.constName?.getD .anonymous
    let own ← if h.isAnonymous then pure [] else c.laws h e
    for t in own ++ (if keyed then [] else (c.leaves.find? .anonymous).getD []) do
      let st ← saveState
      let k ← mkConstWithFreshMVarLevels t
      let (ms, _, ty) ← forallMetaTelescope (← inferType k)
      let some (_, l, r) := ty.eq? | st.restore; continue
      let prim := l.isAppOfArity ``Prim.den 4
      -- a run law reads its right side for its left (`leafAdd`): the sides swap, the law is used reversed
      let run := !prim && !r.isLambda && l.getAppFn.constName? == some h
      let (l, r) := if run then (r, l) else (l, r)
      -- a run law's premise on a relation argument (`iasc_asc`'s `range 0 k ≤ N`) is a fact about some data, never decided
      -- here: `decide` on a relation over a whole number object does not end; one on its numbers only (`length_range`'s
      -- `lo ≤ 0`) is decided below with the side conditions
      let onRel (m : Lean.Expr) : MetaM Bool := do
        let t ← inferType m
        unless ← isProp t do return false
        (← getMVars t).anyM fun g => return (← instantiateMVars (← g.getType)).consumeMData.isAppOf ``Rel.Prog.Hom
      if run && (← ms.anyM onRel) then st.restore; continue
      let as := l.getAppArgs
      -- the objects first: `Obj.El ?B` against a carrier is no unification problem, `?B` against `B` is
      let tyOk ← match prim, as with
        | true, #[_, X, Y, _] => do pure ((← isDefEq X A) && (← isDefEq Y B))
        | true, _ => fail m!"the law {t}: its side {l} is no `Prim.den` of four arguments"
        | false, _ => isDefEq (← inferType l) (← inferType e)
      unless tyOk && (← isDefEq r e) do st.restore; continue
      -- a law's side conditions (`hd : d = domRow`, `hf : rowDens.find? … = some …`) decided, or the next law
      let mut ok := true
      for m in ms do
        let .mvar mi := m | fail m!"the law {t} has the argument {m}, no metavariable"
        if (← mi.isAssigned) || !(← isProp (← inferType m)) then continue
        let t ← instantiateMVars (← inferType m)
        -- an equation between closed terms no `Decidable` instance decides (`hf` on `rowDens`, `ho` on `Prim.objs`) is
        -- cited as `rfl`: Meta's unifier does not unfold string and list tests that far, the kernel checks it at `d.src`
        let byRfl : MetaM Bool := do
          let some (_, a, _) := t.eq? | return false
          mi.assign (← mkExpectedTypeHint (← mkEqRefl a) t); return true
        -- an equation of two different constructors (`A = .long` at a product object) is false: the next law, since the
        -- proofs below are checked only by the kernel
        if let some (_, a, b) := t.eq? then
          if let (some ca, some cb) := (← isConstructorApp? (← whnf a), ← isConstructorApp? (← whnf b)) then
            if ca.name != cb.name then ok := false; break
        unless !t.hasExprMVar && ((← try isDefEq m (← mkDecideProof t) catch _ => pure false) || (← byRfl)) do ok := false; break
      unless ok do st.restore; continue
      -- a word law: its left side, read as a term of the language, then the law's equation
      if !prim then
        -- without the law itself: its left side is made of rows, and must not match its own right side again
        let o ← go { c with leaves := c.leaves.insert .anonymous (((c.leaves.find? .anonymous).getD []).erase t) } (← instantiateMVars l) A B
        let law := mkAppN k (← ms.mapM instantiateMVars)
        let law ← if run then mkEqSymm law else pure law
        return { s := o.s, p := some (← match o.p with | none => pure law | some q => mkEqTrans q law) }
      let #[row, _, _, ss] := as | fail m!"the law {t}: its side {l} is no `Prim.den` of four arguments"
      let args ← sems (← instantiateMVars ss)
      let os ← args.mapM fun (X, Y, T) => do return (X, Y, T, ← go c T X Y)
      let s := os.foldl (fun f (X, Y, _, o) => mkAppN (mkConst ``Tm.arg) #[A, B, X, Y, f, o.s])
        (mkAppN (mkConst ``Tm.prim) #[A, B, row])
      let law := mkAppN k (← ms.mapM instantiateMVars)
      -- the arguments' meanings replaced one by one, front to back: `Prim.den r A B [⟨…, sᵢ.den ρ⟩, …]` to `ss`
      let mut steps : List Lean.Expr := []
      for (X, Y, T, o) in os, j in [0:os.length] do
        let some p := o.p | continue
        let cur := os.zipIdx.map fun ((X, Y, T, o), i) =>
          if i < j then sem X Y T else sem X Y (mkAppN (mkConst ``Tm.den) #[c.ρ, X, Y, o.s])
        let ty ← inferType T
        let f ← withLocalDeclD `T ty fun v => do
          let l := cur.set j (sem X Y v)
          mkLambdaFVars #[v] (mkAppN (mkConst ``Prim.den) #[row, A, B, ← mkListLit (← inferType (sem X Y T)) l])
        steps := steps ++ [← mkCongrArg f p]
      let p ← steps.foldrM (fun q acc => mkEqTrans q acc) law
      return { s, p := some p }
    -- a structure projection no law reads (`R∗`, Mathlib's `kstar` at `Rel`'s `KleeneAlgebra`) is the field the
    -- instance defines (`μX : 𝟙 ∪ R X`), equal by `rfl`
    if e.getAppFn.isProj then
      if let some f ← reduceProj? e.getAppFn then return ← go c (mkAppN f e.getAppArgs).headBeta A B
    fail "no row law's right side is it"
  /-- Each slot `Val.args [0, …] ss j Xⱼ Yⱼ = Tⱼ` of the arguments `ss = [⟨X₀, Y₀, T₀⟩, …]`, read through their
      binders (`readSlot`). -/
  argSlots (ss : Array (Lean.Expr × Lean.Expr × Lean.Expr)) : MetaM (Array Lean.Expr) := do
    let sems := ss.toList.map fun (X, Y, T) => sem X Y T
    let rest (i : Nat) : MetaM Lean.Expr := do
      return mkApp2 (mkConst ``Val.args) (← mkListLit (mkConst ``Nat) ((List.range ss.size).drop i |>.map mkNatLit))
        (← mkListLit (mkConst ``Sem) (sems.drop i))
    let bs ← ss.toList.zipIdx.mapM fun ((X, Y, T), i) => do return (← rest (i + 1), i, X, Y, T)
    ss.mapIdxM fun j (X, Y, _) => do
      let some q ← readSlot bs j X Y | throwError "reify: a slot past the arguments"
      return q
  /-- `φ` with each part the key `i` is not in, a fibre `fib F i` or a relation with no `i`, the read `ρ j U V` of its
      slot `j` in `parts` (the part, its objects, whether a fibre); an own definition the key reaches is read through
      its body, as a call of it has no lift. Under a binder nothing is replaced. -/
  parts (c : Ctx) (i ρ : Lean.Expr) (ps : IO.Ref (Array (Lean.Expr × Lean.Expr × Lean.Expr × Bool))) (e : Lean.Expr) :
      MetaM Lean.Expr := do
    let e := e.consumeMData.headBeta
    let some iv := i.fvarId? | throwError "#rel_compile reify: `{c.d}`: the key {i} is no local variable"
    let slot (P U V : Lean.Expr) (fib : Bool) : MetaM Lean.Expr := do
      let a ← ps.get
      let j ← match a.findIdx? fun (P', _, _, f) => f == fib && P' == P with
        | some j => pure j
        | none => ps.set (a.push (P, U, V, fib)); pure a.size
      return mkApp4 (mkConst ``Val.v) ρ (mkNatLit j) U V
    if let some (F, U, V) := fibre? i e then return ← slot F U V true
    if !e.containsFVar iv && !e.hasLooseBVars then
      if let (``_root_.Rel, #[a, b]) := (← whnfR (← inferType e)).getAppFnArgs then
        if let (some U, some V) := (elObj? a, elObj? b) then return ← slot e U V false
    let .app .. := e | return e
    let (f, as) := (e.getAppFn, e.getAppArgs)
    if let some n := f.constName? then if (← c.src? n).isSome && e.containsFVar iv then
      if let some u ← unfoldDefinition? e then return ← parts c i ρ ps u
    return mkAppN f (← as.mapM (parts c i ρ ps))
  /-- `fam fun i => φ : I ⟶ X×Y`: the parts of `φ` (`parts`) the arguments of a call over `I`, each a family `I ⟶ U×V`
      (a fibre's `F`, `Tm.const` of a relation), `φ` read over them as `t` and the call's body `Tm.lift t`, equal to
      `fam` of `t` at the fibres (`Tm.lift_den`), which are the parts again. -/
  fam (c : Ctx) (e G I B : Lean.Expr) (fail : ∀ {α : Type}, MessageData → MetaM α) : MetaM Out := do
    let .lam x xt b _ := G.consumeMData | fail "a family of no `fun i => φ`"
    let (X, Y) := (← obj, ← obj)
    unless ← isDefEq (mkApp2 (mkConst ``Obj.prod) X Y) B do fail m!"a family at {B}, which is no product"
    let (X, Y, I) := (← instantiateMVars X, ← instantiateMVars Y, ← instantiateMVars I)
    let tm (k : Name) (as : Array Lean.Expr) : Lean.Expr := mkAppN (mkConst k) as
    let prod (U V : Lean.Expr) := mkApp2 (mkConst ``Obj.prod) U V
    let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Entry)
    -- the body read at `⟨v, δ⟩`: its calls read the definition's callee, as at the family's arguments
    let vt ← inferType (mkApp (mkConst ``Val.v) c.ρ)
    withLocalDeclD x xt fun i => withLocalDeclD `v vt fun v => do
      let ρb := mkApp2 (mkConst ``Val.mk) v c.δ
      let ps ← IO.mkRef #[]
      let φ ← parts c i ρb ps (b.instantiate1 i)
      let some iv := i.fvarId? | fail m!"the key {x} is no local variable"
      if φ.containsFVar iv then fail m!"the key {x} is used other than in a fibre `fib F {x}` or an own definition"
      -- `φ` reads its parts at `ρb` alone: each a slot of `ρb` (`base`), no binder around, new binders past the parts
      let o ← go { c with fam := true, ρ := ρb, base := ρb, binds := [], next := (← ps.get).size, memo := ← IO.mkRef {} } φ X Y
      let t ← instantiateMVars o.s
      -- planned, then lifted (`Tm.famBody`), against the table of the calls it reads: whether it has a lift decided by
      -- compiled code (over free objects by the kernel), then once by the kernel, on `t` itself wherever `t` lifts
      let (T, hT) ← c.table t
      let some? := mkApp2 (mkConst ``Bool.or) (tm ``Tm.lifts #[I, X, Y, t]) (tm ``Tm.lifts #[I, X, Y, tm ``Tm.famPlan #[T, X, Y, t]])
      unless ← decideTrue some? do fail m!"its body {t} has a node with no lift to a family (`Tm.lifts`)"
      let (ty, pv) := (← mkEq some? (mkConst ``Bool.true), mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
      -- over free objects the kernel decided it (`decideTrue`): the proof in place
      let h ← if some?.hasFVar then mkExpectedTypeHint pv ty else do
        -- closed, its own theorem, checked once; the kernel's refusal where the compiled code computes `true` is no
        -- verdict on the candidate but a function on its path it cannot run (`partial`, well-founded): named
        let nm ← withExporting (mkAuxDeclName (kind := `_lifts))
        try withOptions (Elab.async.set · false) (addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := pv }))
        catch ex => do
          let env ← getEnv
          if ← ofExceptKernelException (Kernel.isDefEq env {} some? (mkConst ``Bool.true)) then throw ex
          let mut cur := some?
          for _ in [0:100000] do
            let w ← ofExceptKernelException (Kernel.whnf env {} cur)
            match w.getAppFn, w.getAppFn.constName?.bind env.find? with
            | .proj _ _ s, _ => cur := s
            | _, some (.recInfo r) => if let some a := w.getAppArgs[r.getMajorIdx]? then cur := a else cur := w; break
            | _, _ => cur := w; break
          fail m!"the kernel does not reduce `Tm.lifts` of this family's body, which the compiled code computes `true`: \
            it stops at `{cur.getAppFn}`, which it cannot unfold (`partial`, well-founded or opaque); make it structural"
        pure (mkConst nm)
      let l := tm ``Tm.famBody #[T, I, X, Y, t, h]
      -- each part as a family at the outer valuation, and `(fun a b => T i (a, b)) = part`, its fibre at `i`
      let at_ (U V : Lean.Expr) : MetaM Lean.Expr := do
        let el (o : Lean.Expr) := mkApp (mkConst ``Obj.El) o
        withLocalDeclD `T (mkApp2 (mkConst ``_root_.Rel [1, 1]) (el I) (el (prod U V))) fun T =>
          withLocalDeclD `a (el U) fun a => withLocalDeclD `b (el V) fun b' => do
            mkLambdaFVars #[T, a, b'] (mkApp2 T i (← mkAppM ``Prod.mk #[a, b']))
      let mut args : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
      let mut fibs : Array Lean.Expr := #[]
      for (P, U, V, isF) in ← ps.get do
        if isF then
          let oF ← go c P I (prod U V)
          let D := tm ``Tm.den #[c.ρ, I, prod U V, oF.s]
          args := args.push (I, prod U V, oF.s)
          fibs := fibs.push (← match oF.p with | some p => mkCongrArg (← at_ U V) p | none => mkEqRefl (mkApp (← at_ U V) D))
        else
          let oC ← go c P U V
          let cd := mkApp (mkConst ``Defs.dem) (← c.table oC.s).1
          let T := tm ``Tm.const #[cd, I, U, V, oC.s]
          args := args.push (I, prod U V, T)
          fibs := fibs.push (← trans? (← mkCongrArg (← at_ U V) (tm ``Tm.const_den #[cd, I, c.ρ, U, V, oC.s])) oC.p)
      let ss := args.map fun (X', Y', T) => (X', Y', tm ``Tm.den #[c.ρ, X', Y', T])
      let slots ← argSlots ss
      let n := args.size
      let ks ← mkListLit (mkConst ``Nat) ((List.range n).map mkNatLit)
      let ssL ← mkListLit (mkConst ``Sem) (ss.toList.map fun (X', Y', T) => sem X' Y' T)
      let ρL := mkApp2 (mkConst ``Val.mk) (mkApp (mkConst ``Val.v) (mkApp2 (mkConst ``Val.args) ks ssL)) c.δ
      let ρi := mkApp3 (mkConst ``Val.fib) ρL I i
      -- `φ` at `ρᵢ` is `φ` at the parts: each read `ρᵢ j U V` the fibre of the slot `j`, then the part
      let reads ← (← ps.get).mapIdxM fun j (_, U, V, _) => pure (mkApp4 (mkConst ``Val.v) ρb (mkNatLit j) U V)
      let tys ← reads.mapM inferType
      let φeq ← withLocalDeclsDND (tys.mapIdx fun j ty => ((`z).appendIndexAfter j, ty)) fun zs => do
        let Bz := φ.replace fun s => (reads.idxOf? s).bind (zs[·]?)
        let mut acc ← mkEqRefl (← mkLambdaFVars zs Bz)
        for (q, r) in slots.zip fibs, (_, U, V, _) in ← ps.get do
          acc ← mkCongr acc (← mkEqTrans (← mkCongrArg (← at_ U V) q) r)
        pure acc
      let pφ ← mkLambdaFVars #[v] (← instantiateMVars (← match o.p with | some p => pure p | none => mkEqRefl (tm ``Tm.den #[ρb, X, Y, t])))
      let qi ← mkEqTrans (mkApp pφ (mkApp (mkConst ``Val.v) ρi)) φeq
      let fe ← mkFunExt (← mkLambdaFVars #[i] qi)
      let step2 ← mkCongrArg (mkAppN e.getAppFn e.getAppArgs.pop) fe
      -- `l` means `t` at the fibres (`Tm.famBody_den`, at `t`'s `Tm.WF`)
      let step1 := tm ``Tm.famBody_den #[T, I, X, Y, t, ← wfProof c.srcs (tm ``Tm.WF #[X, Y, t]), h, ρL, hT]
      -- the lifted body an entry of its own key, the definition's name and the family's number at its objects
      let kn := c.d ++ Name.mkSimple s!"fam{(← c.calls.get).size}"
      let key := toExpr kn
      let mut s := tm ``Tm.call #[I, prod X Y, key, mkApp (mkConst ``Option.none [0]) (mkConst ``Name), c.os]
      for (U, V, T) in args do s := tm ``Tm.arg #[I, prod X Y, U, V, s, T]
      let q ← c.prem kn #[] (tm ``Entry.mk #[key, c.os, ks, I, prod X Y, l]) nil
      -- the node reads its key at the arguments, the entry's body there (`Callee.Has`)
      let unf ← mkExpectedTypeHint (mkApp (← mkAppM ``And.left #[q]) ssL) (← mkEq (tm ``Tm.den #[c.ρ, I, prod X Y, s]) (tm ``Tm.den #[ρL, I, prod X Y, l]))
      let pf ← mkExpectedTypeHint (← mkEqTrans unf (← mkEqTrans step1 step2)) (← mkEq (tm ``Tm.den #[c.ρ, I, prod X Y, s]) e)
      return { s, p := some pf }
  /-- A call of an own definition `d'` read earlier: the node `call`, its relation arguments `arg`s bound by `Val.args`
      to its parameters `0, 1, …`, its meaning `d'.src` at that valuation. -/
  call (c : Ctx) (e : Lean.Expr) (src : Src) (A B : Lean.Expr) (fail : ∀ {α : Type}, MessageData → MetaM α) : MetaM Out := do
    let (f, as) := (e.getAppFn, e.getAppArgs)
    let info ← getFunInfoNArgs f as.size
    let isPar (j : Nat) : MetaM Bool := do
      let some a := as[j]? | return false
      return (info.paramInfo[j]?.any (·.binderInfo.isExplicit)) && !(← whnfR (← inferType a)).isConstOf ``Obj
    let mut fixed : Array Lean.Expr := #[]
    let mut pars : Array (Nat × Lean.Expr) := #[]
    for (a, j) in as.toList.zipIdx do
      if ← isPar j then pars := pars.push (j, a) else fixed := fixed.push a
    -- the key `(n, os)` names the callee's entry, the constant at all its fixed arguments: each must be an object
    for a in fixed do
      unless (← whnfR (← inferType a)).isConstOf ``Obj do
        fail m!"its fixed argument {a} is no object: a call names its entry by its constant and objects, which cannot hold it"
    let ks ← mkListLit (mkConst ``Nat) (pars.toList.zipIdx.map fun (_, k) => mkNatLit k)
    let os ← mkListLit (mkConst ``Obj) fixed.toList
    let some n := f.constName? | fail "a call of no constant"
    let b := mkAppN (mkConst src.s) fixed
    let cv := mkApp (mkConst ``Option.none [0]) (mkConst ``Name)
    let mut s := mkAppN (mkConst ``Tm.call) #[A, B, toExpr n, cv, os]
    let mut read : Array (Lean.Expr × Lean.Expr × Lean.Expr × Out) := #[]
    for (j, x) in pars do
      -- the objects of the callee's own binder `X ⟶ Y`: an argument's inferred type (`R ≫ S`) has lost them
      let .forallE _ bt _ _ ← whnfR (← instantiateForall (← inferType f) (as.extract 0 j)) | fail m!"its argument {x} binds no parameter"
      let (``Hom, #[X, Y]) := (← instantiateMVars bt).consumeMData.getAppFnArgs
        | fail m!"its argument {x} is no relation `X ⟶ Y`"
      let o ← go c x X Y
      s := mkAppN (mkConst ``Tm.arg) #[A, B, X, Y, s, o.s]
      read := read.push (X, Y, x, o)
    let semT := mkConst ``Sem
    let ss := read.toList.map fun (X, Y, _, o) => sem X Y (mkAppN (mkConst ``Tm.den) #[c.ρ, X, Y, o.s])
    let ssL ← mkListLit semT ss
    let val := mkApp2 (mkConst ``Val.mk) (mkApp (mkConst ``Val.v) (mkApp2 (mkConst ``Val.args) ks ssL)) c.δ
    let q ← c.prem n fixed (mkAppN (mkConst ``Entry.mk) #[toExpr n, os, ks, A, B, b])
      (mkAppN (mkConst (src.s.getPrefix ++ `defs)) fixed)
    let law := mkAppN (mkConst src.src) (fixed ++ #[val, ← mkAppM ``And.right #[q]])
    -- each slot `Val.args ks ss j X Y` read back as its argument
    let ts := read.map fun (X, Y, _, o) => (X, Y, mkAppN (mkConst ``Tm.den) #[c.ρ, X, Y, o.s])
    let slots ← ((← argSlots ts).zip read).mapM fun (q, _, _, _, o) => trans? q o.p
    -- `d' … slotᵢ …` to `d' … eᵢ …`
    let kids := (pars.toList.zip slots.toList).map fun ((j, _), p) => (j, ({ s := law, p := some p } : Out))
    -- the node's `Tm.den ρ` is `ρ.δ` at its key and arguments (the `call` and `arg` clauses), the callee's body there
    -- where the table holds its entry (`Callee.Has`)
    let unf ← mkExpectedTypeHint (mkApp (← mkAppM ``And.left #[q]) ssL)
      (← mkEq (mkAppN (mkConst ``Tm.den) #[c.ρ, A, B, s]) (mkAppN (mkConst ``Tm.den) #[val, A, B, b]))
    return { s, p := some (← mkEqTrans unf (← trans? law (← cong e kids))) }

/-- The definition `d` read: `(n.d.s, n.d.defs, d.src)` added, `n.d.s : ∀ objects, Tm A B` its body's term, its calls
    keys of the table `n.d.defs : ∀ objects, Defs`, and `d.src : ∀ objects ρ, Callee.Tab ρ.δ (n.d.defs …) →
    (n.d.s …).den ρ = d … (ρ 0 X₀ Y₀) …`, its parameter `k : Xₖ ⟶ Yₖ` read at the slot `ρ k Xₖ Yₖ`. -/
meta def reifyDef (srcs : NameMap Src) (leaves : NameMap (List Name)) (ps : Parts) (objs : MetaM Objs) (n d : Name) :
    MetaM Src := do
  let .defnInfo i ← getConstInfo d | throwError "#rel_compile reify: `{d}` is no definition"
  let sName := n ++ `s
  let srcName := d ++ `src
  -- a definition two programs of a file share (`U` of `prog1` and `prog2`) is read once: its term the one `d.src` names
  if let some r ← srcOf? d then return r
  -- an auxiliary theorem its term cites (`_lifts`) is public, for an importer reads the term, so named by `n.d.s`: unique
  withDeclNameForAuxNaming sName do lambdaTelescope i.value fun xs body => do
    let t ← instantiateForall i.type xs
    let (``Hom, #[A, B]) := t.consumeMData.getAppFnArgs | throwError "#rel_compile reify: `{d}`: its type {t} is no `A ⟶ B`"
    let mut fixed : Array Lean.Expr := #[]
    let mut pars : Array Lean.Expr := #[]
    for x in xs do
      let ld ← getFVarLocalDecl x
      if ld.binderInfo.isExplicit && !(← whnfR ld.type).isConstOf ``Obj then pars := pars.push x else fixed := fixed.push x
    withLocalDeclD `ρ (mkConst ``Val) fun ρ => do
      let δ := mkApp (mkConst ``Val.δ) ρ
      -- the table the body's calls read, known once they are all read: each read's premise is given from `hT` then
      let tab ← mkFreshExprMVar (mkConst ``Defs)
      let .mvar tabId := tab | throwError "#rel_compile reify: `{d}`: its table {tab} is no metavariable"
      withLocalDeclD `hT (mkApp2 (mkConst ``Callee.Tab) δ tab) fun hT => do
      let slots ← pars.toList.zipIdx.mapM fun (p, k) => do
        let (``Hom, #[X, Y]) := (← inferType p).consumeMData.getAppFnArgs
          | throwError "#rel_compile reify: `{d}`: its parameter {p} is no relation `X ⟶ Y`"
        return mkApp4 (mkConst ``Val.v) ρ (mkNatLit k) X Y
      let e := body.replaceFVars pars slots.toArray
      let calls ← IO.mkRef #[]
      let os ← mkListLit (mkConst ``Obj) (← fixed.filterM fun x => return (← whnfR (← inferType x)).isConstOf ``Obj).toList
      let (lctx, insts, memo) := (← getLCtx, ← getLocalInstances, ← IO.mkRef {})
      let o ← go { d, ρ, base := ρ, δ, lctx, insts, calls, os, next := pars.size, srcs, leaves, ps, objs, memo } e A B
      let s ← instantiateMVars o.s
      if s.hasExprMVar then throwError "#rel_compile reify: `{d}`: no object of the term {s} is fixed by the Lean term"
      let sv ← mkLambdaFVars fixed s
      let sty ← mkForallFVars fixed (← inferType s)
      -- exposed: an importer's program reads both bodies (`entriesOf`, `addSound`), and an unexposed one reaches it as an axiom
      addDecl (forceExpose := true) <| .defnDecl <| mkDefinitionValEx sName [] sty sv .abbrev .safe []
      -- `n.d.defs`: each call's entry once, newest first (a family before the calls its body reads), each callee's
      -- own table after its entry, so every entry's calls are among the entries after it (`Defs.wf`)
      let entry := mkConst ``Entry
      let nil := mkApp (mkConst ``List.nil [0]) entry
      let rs ← (← calls.get).reverse.mapM fun r => return { r with e := ← instantiateMVars r.e, sub := ← instantiateMVars r.sub }
      let sufs ← rs.foldrM (init := [nil]) fun r ts => do
        return mkApp3 (mkConst ``List.cons [0]) entry r.e (← mkAppM ``HAppend.hAppend #[r.sub, ts.headD nil]) :: ts
      let T := sufs.headD nil
      if T.hasMVar || T.hasAnyFVar fun x => !fixed.contains (.fvar x) then
        throwError "#rel_compile reify: `{d}`: a call's entry is fixed by no object of the definition: {T}"
      let defsName := n ++ `defs
      let (dty, dv) := (← mkForallFVars fixed (← inferType T), ← mkLambdaFVars fixed T)
      addDecl (forceExpose := true) <| .defnDecl <| mkDefinitionValEx defsName [] dty dv .abbrev .safe []
      -- `addSound` unfolds both by their equation lemmas
      for c in [sName, defsName] do enableRealizationsForConst c
      -- compiled now, in reading order and on this thread, so the run evaluates `(n.d.s).plan` and a later definition's
      -- code finds this one's (compiled later, on demand, a callee had no code: "Failed to find LCNF signature")
      try withOptions (fun o => Elab.async.set o false) <| compileDecls #[sName, defsName]
      catch ex => throwError "#rel_compile reify: `{d}`: {sName} does not compile: {ex.toMessageData}"
      tabId.assign (mkAppN (mkConst defsName) fixed)
      -- each read's premise: its entry the head of its suffix of the table, its callee's table next; `h` the suffix's
      let mem (x l : Lean.Expr) : MetaM Lean.Expr := mkAppM ``Membership.mem #[l, x]
      let mut h := hT
      for (r, t) in rs.toList.zip (sufs.drop 1) do
        let has := mkApp2 h r.e (mkAppN (mkConst ``List.mem_cons_self [0]) #[entry, r.e, ← mkAppM ``HAppend.hAppend #[r.sub, t]])
        let sub ← withLocalDeclD `x entry fun x => do withLocalDeclD `hx (← mem x r.sub) fun hx => do
          mkLambdaFVars #[x, hx] (mkApp2 h x (← mkAppM ``List.mem_cons_of_mem #[r.e, ← mkAppM ``List.mem_append_left #[t, hx]]))
        let pr := mkApp4 (mkConst ``And.intro) (mkApp2 (mkConst ``Callee.Has) δ r.e) (mkApp2 (mkConst ``Callee.Tab) δ r.sub) has sub
        for m in r.ms do m.assign pr
        h ← withLocalDeclD `x entry fun x => do withLocalDeclD `hx (← mem x t) fun hx => do
          mkLambdaFVars #[x, hx] (mkApp2 h x (← mkAppM ``List.mem_cons_of_mem #[r.e, ← mkAppM ``List.mem_append_right #[r.sub, hx]]))
      let lhs := mkAppN (mkConst ``Tm.den) #[ρ, A, B, mkAppN (mkConst sName) fixed]
      let rhs := mkAppN (mkConst d) (xs.map fun x => (pars.idxOf? x).elim x fun k => slots.getD k x)
      let goal ← mkEq lhs rhs
      let pf ← match o.p with
        | some p => mkExpectedTypeHint (← instantiateMVars p) goal
        | none => mkExpectedTypeHint (← mkEqRefl lhs) goal
      let ty ← instantiateMVars (← mkForallFVars (fixed ++ #[ρ, hT]) goal)
      let pv ← instantiateMVars (← mkLambdaFVars (fixed ++ #[ρ, hT]) pf)
      if ty.hasMVar || pv.hasMVar then
        throwError "#rel_compile reify: `{d}`: a law's argument is fixed by no object or term of the body: {pv}"
      -- checked now, not on a background task: a refusal is this definition's error, raised here
      try withOptions (Elab.async.set · false) <| addDecl <| .thmDecl <| { name := srcName, levelParams := [], type := ty, value := pv }
      catch ex => throwError "#rel_compile reify: `{d}`: the kernel refuses {srcName}: {ex.toMessageData}"
      -- `n.d.wf`: the premise of `Tm.plan_den`, by the shape of `n.d.s`, node by node
      let wf := mkAppN (mkConst ``Tm.WF) #[A, B, mkAppN (mkConst sName) fixed]
      let wv ← try wfProof srcs wf catch ex => throwError "#rel_compile reify: `{d}`: {ex.toMessageData}"
      try withOptions (Elab.async.set · false) <| addDecl <| .thmDecl <|
          { name := n ++ `wf, levelParams := [], type := ← mkForallFVars fixed wf, value := ← mkLambdaFVars fixed wv }
      catch ex => throwError "#rel_compile reify: `{d}`: the kernel refuses {n ++ `wf}: {ex.toMessageData}"
      return { s := sName, src := srcName }

/-- `d.den : ∀ objects D ρ, D.WF → Callee.Tab ρ.δ D → Callee.Tab ρ.δ (n.d.defs …) → ((n.d.s …).plan D.planAt).den ρ =
    d …` (den-functor design §1.4): `Tm.plan_den` at `n.d.wf` and `Defs.planAt_den`, then `d.src`. -/
meta def addDen (d : Name) (src : Src) : MetaM Unit := do
  let (ty, v) ← forallTelescope (← getConstInfo src.src).type fun xs b => do
    let some (_, l, r) := b.eq? | throwError "#rel_compile: {src.src} states no equation"
    let #[ρ, A, B, s] := l.getAppArgs | throwError "#rel_compile: the left side of {src.src} is no `Tm.den ρ s`"
    let (fixed, some hT) := (xs.extract 0 (xs.size - 2), xs.back?) | throwError "#rel_compile: {src.src} has no table premise"
    let wf := mkAppN (mkConst (src.s.getPrefix ++ `wf)) fixed
    let δ := mkApp (mkConst ``Val.δ) ρ
    -- planned against any `WF` table `D` the callee reads (`Defs.planAt_den`), as the program plans its terms
    withLocalDeclD `D (mkConst ``Defs) fun D => withLocalDeclD `hW (mkApp (mkConst ``Defs.WF) D) fun hW =>
      withLocalDeclD `hD (mkApp2 (mkConst ``Callee.Tab) δ D) fun hD => do
        let pa := mkAppN (mkConst ``Defs.planAt_den) #[δ, D, hW, hD]
        let P := mkApp (mkConst ``Defs.planAt) D
        let pp := mkAppN (mkConst ``Tm.plan_den) #[P, ← mkAppM ``And.left #[pa], A, B, s, wf, ρ, ← mkAppM ``And.right #[pa]]
        let pf ← mkEqTrans pp (mkAppN (mkConst src.src) xs)
        let p := mkAppN (mkConst ``Tm.den) #[ρ, A, B, mkAppN (mkConst ``Tm.plan) #[P, A, B, s]]
        let bs := fixed ++ #[D, ρ, hW, hD, hT]
        return (← mkForallFVars bs (← mkEq p r), ← mkLambdaFVars bs pf)
  addDecl (.thmDecl { name := d ++ `den, levelParams := [], type := ty, value := v })

/-- `some generic` for a relation definition `d` (a `Hom`), `none` for any other constant. A definition generic in an
    object has no run term until the object is known: it gets its `den` where a program instantiates it at a closed
    object, so only a closed one owes a `d.den` (owner). -/
meta def homGeneric? (d : Name) : MetaM (Option Bool) := do
  let some (.defnInfo i) := (← getEnv).find? d | return none
  forallTelescope i.type fun xs t => do
    unless t.consumeMData.isAppOf ``Hom do return none
    return some (← xs.anyM fun x => return (← whnfR (← inferType x)).isConstOf ``Obj)

/-- The relation definition `d` read by `reifyDef` for the program `n` (`n.d.s` beside `n.d`) and given its `d.den`
    (`addDen`); `srcs` holds the earlier ones, cited at their calls, and `objs` the program's objects, read once. Any
    other constant is skipped. The caller runs each definition in its own lift, so one that fails or runs out of
    heartbeats is its own gap. -/
meta def reifyOne (n : Name) (ps : Parts) (srcs : IO.Ref (NameMap Src)) (objs : Objs) (d : Name) : MetaM Unit := do
  let .defnInfo i ← getConstInfo d | return
  unless (← forallTelescope i.type fun _ t => pure (t.consumeMData.isAppOf ``Hom)) do return
  let src ← reifyDef (← srcs.get) (← leafLaws) ps (pure objs) (n ++ d.replacePrefix n.getPrefix .anonymous) d
  unless (← getEnv).contains (d ++ `den) do addDen d src
  srcs.modify (·.insert d src)

/-- Each of `ds` read by `reifyOne`, in order, at the read's objects `objs`; those it fails on, each with its error.
    Each runs on its own heartbeats and is undone when it fails, so one that fails or runs out of them is its own gap. -/
meta def reifyAll (n : Name) (ps : Parts) (objs : Objs) (ds : List Name) : MetaM (List (Name × MessageData)) := do
  let srcs ← IO.mkRef ({} : NameMap Src)
  let mut gaps := []
  for d in ds do
    let st ← saveState
    if let some m ← tryCatchRuntimeEx (do withCurrHeartbeats (reifyOne n ps srcs objs d); pure none)
        fun ex => do st.restore; pure (some ex.toMessageData) then
      gaps := gaps ++ [(d, m)]
  return gaps

/-- A term to depth `d` as its constructors (a row by its symbol, a call by its constant), for the measurement. -/
meta def shape (ctors : List Name) : Nat → Res → String
  | 0, _ => "…"
  | d + 1, ⟨_, _, t⟩ =>
    let hd := match t with
      | .prim r => s!"prim {r.sym}" | .call c _ _ => s!"call {c}" | .var k => s!"var {k}"
      | t => (ctors.getD t.ctorIdx .anonymous).lastComponentAsString
    if t.inner.isEmpty then hd else s!"({hd} {" ".intercalate (t.inner.map (shape ctors d))})"

/-- The innermost subterms that still need keys, each to depth 3, for the measurement. -/
meta partial def demLeaves (ctors : List Name) (cd : CallDem) : Res → List String
  | r@⟨_, _, t⟩ => match t.inner.filter fun ⟨_, _, u⟩ => u.dem (Dem.empty cd) [] with
    | [] => [shape ctors 4 r]
    | ks => ks.flatMap (demLeaves ctors cd)

/-- The rows and calls of a term, for the measurement. -/
meta partial def heads : Res → List String
  | ⟨_, _, t⟩ => (match t with | .prim r => [s!"prim {r.sym}"] | .call c _ _ => [s!"call {c.lastComponentAsString}"] | _ => [])
    ++ t.inner.flatMap heads

/-- An entry's text, its term as the emitter prints it. -/
meta def entryE (e : Entry) : MetaM Lean.Expr := do
  return mkAppN (mkConst ``Entry.mk) #[toExpr e.c, ← mkListLit (mkConst ``Obj) (e.os.map Expand.oE), toExpr e.ks, Expand.oE e.A,
    Expand.oE e.B, ← ofExcept ((Expand.tmE e.t).run' {})]

/-- What the terms of a program were planned against: `S` its source table, each entry as its source writes it and as
    the emitter prints it, `ts` each definition's term as printed, and the definitions whose plan `closeRes` ran on
    their source's universe, whose run is that universe's part of them.
    The printed text is the one planned: it names no object (`abbrev N := Obj.long`), so `cbv` compares objects as
    values, and the plan's value is the emitted term. The kernel checks it is the source's, by unfolding. -/
structure SrcTab where
  S : List (Lean.Expr × Lean.Expr) := []
  ts : List (String × Lean.Expr) := []
  closed : List String := []

/-- The entries of a read table `l` (`n.d.defs`: `::`, `++` and callees' tables), each text once, at its last place. -/
meta partial def entriesOf (memo : IO.Ref (Std.HashMap Lean.Expr (List Lean.Expr))) (l : Lean.Expr) : MetaM (List Lean.Expr) := do
  if let some r := (← memo.get)[l]? then return r
  let join (a b : List Lean.Expr) := a.filter (!b.contains ·) ++ b
  let r ← match l.getAppFnArgs with
    | (``List.nil, _) => pure []
    | (``List.cons, #[_, e, t]) => return join [e] (← entriesOf memo t)
    | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return join (← entriesOf memo a) (← entriesOf memo b)
    | _ => match ← delta? l with
      | some l' => entriesOf memo l'.headBeta
      | none => throwError "#rel_compile: {l} is no table of entries"
  memo.modify (·.insert l r); return r

/-- Every entry of the table `l` given by `f`, as `∀ e ∈ l, p e`. -/
meta partial def forallEntries (p : Lean.Expr) (f : Lean.Expr → MetaM Lean.Expr) (l : Lean.Expr) : MetaM Lean.Expr := do
  let entry := mkConst ``Entry
  match l.getAppFnArgs with
  | (``List.nil, _) => return mkApp2 (mkConst ``List.forall_mem_nil [0]) entry p
  | (``List.cons, #[_, e, t]) => mkAppOptM ``Iff.mpr #[none, none, mkAppN (mkConst ``List.forall_mem_cons [0]) #[entry, p, e, t],
      ← mkAppM ``And.intro #[← mkExpectedTypeHint (← f e) (mkApp p e).headBeta, ← forallEntries p f t]]
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => mkAppOptM ``Iff.mpr #[none, none, mkAppN (mkConst ``List.forall_mem_append [0]) #[entry, p, a, b],
      ← mkAppM ``And.intro #[← forallEntries p f a, ← forallEntries p f b]]
  | _ => match ← delta? l with
    | some l' => forallEntries p f l'.headBeta
    | none => throwError "#rel_compile: {l} is no table of entries"

/-- The kept declaration a program's definition `x` is, by its short name: `planRun`'s `lean`. -/
meta def leanOf (keep : List Name) (x : String) : Option Name := keep.find? (short · == x)

/-- The terms that run (den-functor design §0, arrow (2)): each closed definition `x` of `keep` runs `s.plan`, `s` its
    reified term (`srcOf?`), the term `x.den` is about, closed on its source's universe where it has one. A plan that
    still needs keys computes no whole table: it is a keyed definition, since no universe is supplied that the source
    does not write (owner G).
    `REL_PLAN_DIFF=<file>` (measurement, temporary): each definition's run term against the read's, and its demand. -/
meta def planRun (n : Name) (r : Expand.Read) (keep : List Name) : MetaM (Expand.Read × SrcTab) := do
  let (ds, pr, cs, th, objs, os, io, ks, dens, srcs, D) := r
  let lean := leanOf keep
  let o' := mkConst ``Obj
  let ctors := (← getConstInfoInduct ``Tm).ctors
  let log ← (← IO.getEnv "REL_PLAN_DIFF").mapM (IO.FS.Handle.mk · .append)
  -- the closed definitions' tables as one, each key once at its last place, so each entry's calls stay after it
  -- (`Defs.wf`), planned once (`Defs.planAt`): what every term is planned against and the program's code reads
  -- the closed definitions are the kept ones of no binder, each with its term `n.d.s` (a kept one reify did not read
  -- has no `d.den`, refused); each the read built is one of them, the read's term never runs
  -- a universe or an element is no definition of the program: it is read with its object (`decl`)
  let pt ← parts keep
  let read ← keep.filterMapM fun d => do
    if (← getConstInfo d).type.consumeMData.isForall || pt.uni.any (·.2.1 == d) || pt.elems.any (·.2.1 == d) then return none
    return (← srcOf? d).map fun r => (short d, d, r.s)
  let built := ds ++ ks
  for (x, _) in built do
    unless (read.lookup x).isSome do throwError "#rel_compile: `{x}`: no kept definition `{x}` has its term `{x}.src`"
  -- the term `s : Tm A B` as its value
  let resOf (x : String) (s : Name) : MetaM Res := do
    let (``Tm, #[A, B]) := (← whnfR (← inferType (mkConst s))).getAppFnArgs
      | throwError "#rel_compile: `{x}` is closed, but {s} is no closed term `Tm A B`"
    let e := mkApp4 (mkConst ``Sigma.mk [0, 0]) o' (Expand.sigM ``Tm) A (mkApp4 (mkConst ``Sigma.mk [0, 0]) o'
      (.lam `B o' (mkApp2 (mkConst ``Tm) A (.bvar 0)) .default) B (mkConst s))
    unsafe evalExpr Res (mkConst ``Res) e
  let memo ← IO.mkRef {}
  let tabOf (s : Name) := entriesOf memo (mkConst (s.getPrefix ++ `defs))
  -- and each own definition with relation parameters at no object variable, run on tables (`emit`'s `c.run`): its
  -- entry `(d, [])` as a call of it builds one (`reify`'s `call`: parameters `0 … k-1`), before the calls it reads
  let pars ← os.filterMapM fun o => do
    let .str p x := o.const | return none
    let some d := (if p == n && !o.params.isEmpty && o.gen.isEmpty then lean x else none) | return none
    let some r ← srcOf? d | return none
    if (← inferType (mkConst r.s)).isForall then return none
    let ps ← forallTelescope (← getConstInfo d).type fun xs _ => xs.toList.mapM fun y => do
      let (``Hom, #[X, Y]) := (← inferType y).consumeMData.getAppFnArgs
        | throwError "#rel_compile: `{x}`: its parameter {y} is no relation `X ⟶ Y`"
      return (← unsafe evalExpr Obj o' X, ← unsafe evalExpr Obj o' Y)
    -- the declaration takes the relations, not the walk's constant: `U`'s walk constant is no parameter of `P.U`
    if ps.isEmpty then return none
    let (``Tm, #[A, B]) := (← whnfR (← inferType (mkConst r.s))).getAppFnArgs | return none
    let e := mkAppN (mkConst ``Entry.mk) #[toExpr d, ← mkListLit o' [], toExpr (List.range ps.length), A, B, mkConst r.s]
    return some (o.const, x, d, ps, ← withCurrHeartbeats (resOf x r.s), e :: (← tabOf r.s))
  let es := (← read.flatMapM fun (_, _, s) => tabOf s) ++ pars.flatMap (·.2.2.2.2.2)
  let ev ← unsafe evalExpr Defs (mkConst ``Defs) (← mkListLit (mkConst ``Entry) es)
  let key (e e' : Entry) : Bool := e'.c == e.c && e'.os == e.os
  let S := (ev.zip es).foldr (fun e acc => if acc.any (key e.1 ·.1) then acc else e :: acc) []
  -- a key only the read's keyed definitions call: before the others, which never call it
  let more ← (D.filter fun e => !S.any (key e ·.1)).mapM fun e => return (e, ← entryE e)
  let S := more ++ S
  let P := Defs.planAt (S.map (·.1))
  let cd := P.dem
  let (onUni, ts) := (← IO.mkRef [], ← IO.mkRef [])
  let T := P.tests cd
  -- each definition on its own heartbeats, as `reifyAll` reads each: the reify before it spent the command's
  let ds ← read.mapM fun (x, d, s) => withCurrHeartbeats do
    let v ← resOf x s
    ts.modify ((x, ← ofExcept ((Expand.tmE v.2.2).run' {})) :: ·)
    let p : Res := ⟨v.1, v.2.1, Tm.plan P v.2.2⟩
    -- a plan that needs keys is run on its source's universe, where the source has one (`uniOf`): read off `d`'s type
    let p ← if !p.2.2.dem (Dem.empty cd) [] then pure p else do
      let (``Hom, #[X, _]) := (← getConstInfo d).type.consumeMData.getAppFnArgs
        | throwError "#rel_compile: `{x}`: {d}'s type is no `Hom X Y`"
      -- a source `otyOf` does not name (`Line W`, a fixed point) has no universe (`uniOf`)
      let (objs, some a :: _) ← objsAt d objs [X] | pure p
      if (uniOf objs a).isNone then pure p else
      match uniTm objs (← getMCtx) default false (Dem.empty cd) default a p.1 s!"`{x}`'s source" with
      | .ok U => onUni.modify (x :: ·); pure ⟨p.1, p.2.1, .comp U p.2.2⟩
      | .error ε => throwError "#rel_compile: `{x}`: its plan needs keys and {ε.msg}"
    -- a plan that needs keys where the read's term runs closed (`select`, the converse of a fold) joins the keyed
    -- definitions below, as a read that needs keys does: its callers read it at their keys, an output whole is refused there
    if let (some h, some w) := (log, built.lookup x) then
      let pl := heads p
      h.putStrLn s!"{n}.{x}: onlyBuild {(heads w).eraseDups.filter (!pl.contains ·)}"
      if p.2.2.dem (Dem.empty cd) [] then h.putStrLn s!"  needs keys at {demLeaves ctors cd p}"
      if (← IO.getEnv "REL_PLAN_SHAPE").isSome then h.putStrLn s!"  plan {shape ctors 40 p}\n  build {shape ctors 40 w}"
    return (x, p)
  -- each of `pars` its table's entry at its key, as every call of it reads it (`Defs.find?`): its body, its parameters
  -- the slots `0 … k-1` (`Once.binds`), each a table (closed), a universe one of them (`rk U`); registered by its key
  let os ← os.mapM fun o => do
    let some (_, x, d, ps, raw, _) := pars.find? (·.1 == o.const) | return o
    let some e := List.find? (fun e => e.c == d && e.os.isEmpty) T
      | throwError "#rel_compile: `{x}`: the table has no entry ({d}, []), which its `.run` calls"
    unless e.ks == List.range ps.length do
      throwError "#rel_compile: `{x}`: the entry ({d}, []) binds {e.ks}, and {d} takes {ps.length} relations"
    let params := ps.map fun (X, Y) => (X, Y, false)
    -- its denotation the reified term, its calls kept (`Once.den`)
    return { o with key := o.const, res := ⟨e.A, e.B, e.t⟩, den := .ok raw, params, forms := ps.map fun _ => none, tst := false, kf := false }
  let (kd, ds) := ds.partition fun (_, p) => p.2.2.dem (Dem.empty cd) []
  for (x, _) in kd do
    if io.any (fun | .output _ _ _ _ _ _ _ k => k == some (Parse.constOf n x) | _ => false) then
      throwError "#rel_compile: `{x}` is output whole, but its term needs keys: write the universe of its source \
        before it (`X.U ≫ …`)"
  return ((ds, pr, cs, th, objs, os, io, kd, dens, srcs, T),
    { S := ← S.mapM fun (e, x) => return (x, ← entryE e), ts := ← ts.get, closed := ← onUni.get })

/-- `e`'s value `v` by `cbv`, with `e = v`: each function by its equation lemmas, never by the kernel unfolding a
    recursion. A side alone, never `l = r`: on an equation `cbv` spends the budget comparing the sides. -/
meta def cbvVal (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := withCurrHeartbeats do
  -- a table's value takes as many steps as it has nodes: the heartbeats bound them, no second count
  withOptions (Meta.Tactic.Cbv.cbv.maxSteps.set · 100000000) <| withTheReader Core.Context ({ · with maxRecDepth := 100000 }) do
    match ← Meta.Tactic.Cbv.cbvEntry e with
    | .step v h .. => return (← instantiateMVars v, ← instantiateMVars h)
    | .rfl .. => return (e, ← mkEqRefl e)

/-- What the program `n` proves of its runs, `src` the table its terms were planned against:
    - `n.proof.tab : Callee.Tab (Defs.den n.defs) S`, once: the emitted table means the source table (`Defs.emit_tab`);
    - `n.c.sound : ∀ T, n.c = .ok T → T.WF ∧ rep T = c` for each definition `c` of `ds`, the Lean definition itself: by
      `c.den` the plan of its reified term means `c`, and the term the program runs is that plan, its slots put back.
    Each definition it cannot state is returned with the reason, never skipped. -/
meta def addSound (n : Name) (ds : List (String × Option Name)) (src : SrcTab) : MetaM (List (String × MessageData)) := do
  let (N, res, pn) := (mkConst (n ++ `defs), mkConst ``Res, n ++ `proof)
  let addT (c : Name) (ty v : Lean.Expr) : MetaM Unit := do
    if v.hasLooseBVars || ty.hasLooseBVars then
      throwError "{c}: loose bound variables: type {ty.looseBVarRange}, value {v.looseBVarRange}"
    withOptions (Elab.async.set · false) <| addDecl <| .thmDecl { name := c, levelParams := [], type := ty, value := v }
  let entry := mkConst ``Entry
  let (es, vs) := src.S.unzip
  let defs := mkConst ``Defs
  let nil := mkApp (mkConst ``List.nil [0]) entry
  let cons (e l : Lean.Expr) := mkApp3 (mkConst ``List.cons [0]) entry e l
  -- a table is named suffix by suffix (`src<i>`, `val<i>`, the `i`th entry from the last before the ones after it):
  -- a statement cites the name, so its size is no multiple of the table's
  let table (k : String) (i : Nat) (e l : Lean.Expr) : MetaM Lean.Expr := do
    let c := pn ++ .mkSimple s!"{k}{i}"
    addDecl (forceExpose := true) <| .defnDecl <| mkDefinitionValEx c [] defs (cons e l) .abbrev .safe []
    return mkConst c
  let sufs ← vs.reverse.zipIdx.foldlM (init := [nil]) fun ts (e, i) => return (← table "src" i e (ts.headD nil)) :: ts
  let S := sufs.headD nil
  -- `n.proof.up<j> : ∀ e ∈ sufs[j], e ∈ S`, each citing the one before, and with it the `j`th entry's membership
  let mut mems := #[]
  let mem (e l : Lean.Expr) := mkApp5 (mkConst ``Membership.mem [0, 0]) entry defs (mkApp (mkConst ``List.instMembership [0]) entry) l e
  let mut up ← withLocalDeclD `e entry fun e => withLocalDeclD `h (mem e S) fun h => mkLambdaFVars #[e, h] h
  for ((v, l), j) in (vs.zip (sufs.drop 1)).zipIdx do
    mems := mems.push (mkApp2 up v (mkAppN (mkConst ``List.mem_cons_self [0]) #[entry, v, l]))
    let (ty, pf) ← withLocalDeclD `e entry fun e => withLocalDeclD `h (mem e l) fun h => do
      return (← mkForallFVars #[e, h] (mem e S),
        ← mkLambdaFVars #[e, h] (mkApp2 up e (mkAppN (mkConst ``List.mem_cons_of_mem [0]) #[entry, v, e, l, h])))
    addT (pn ++ .mkSimple s!"up{j}") ty pf
    up := mkConst (pn ++ .mkSimple s!"up{j}")
  -- each body's `WF`: a definition's `n.d.wf`, a family's or a printed term's node by node
  -- each stage on its own heartbeats: the table's size is no cost of one entry
  let hS ← withCurrHeartbeats do
   let wfP ← withLocalDeclD `e entry fun e => do
     mkLambdaFVars #[e] (mkApp3 (mkConst ``Tm.WF) (mkApp (mkConst ``Entry.A) e) (mkApp (mkConst ``Entry.B) e) (mkApp (mkConst ``Entry.t) e))
   let hS ← forallEntries wfP (fun e => do
    let #[_, _, _, A, B, t] := e.getAppArgs | throwError "{e} is no entry"
    wfProof {} (mkApp3 (mkConst ``Tm.WF) A B t)) (← mkListLit entry es)
   addT (pn ++ `srcWF) (mkApp (mkConst ``Defs.WF) S) hS
   return mkConst (pn ++ `srcWF)
  let P := mkApp (mkConst ``Defs.planAt) S
  -- the planned table's value `V`, once: every plan below is taken against it. Entry by entry from the last, each its
  -- own theorem `n.proof.planned<i>` that cites the one after it, so the cost is linear in the entries
  -- `V` its text, which `cbv` reads, and `W` its name, which the theorems cite
  let mut (D, V, W, hV) := (nil, nil, nil, ← mkEqRefl nil)
  for ((v, D'), i) in (vs.reverse.zip (sufs.reverse.drop 1)).zipIdx do
    let #[c, os, ks, A, B, t] := v.getAppArgs | throwError "{v} is no entry"
    let at_ (f : Name) (x t : Lean.Expr) := mkApp4 (mkConst f) x A B t
    let body (V : Lean.Expr) := at_ ``Tm.closeOne (mkApp (mkConst ``Defs.dem) V) (at_ ``Tm.openDiv V (at_ ``Tm.planOpen V t))
    let (b, hb) ← cbvVal (body V)
    let (e, k) := (mkAppN (mkConst ``Entry.mk) #[c, os, ks, A, B, b], pn ++ .mkSimple s!"planned{i}")
    let W' ← table "val" i e W
    withCurrHeartbeats do
      let hb ← mkExpectedTypeHint hb (← mkEq (body W) b)
      addT k (← mkEq (mkApp (mkConst ``Defs.planAt) D') W') (mkAppN (mkConst ``Defs.planAt_step) #[c, os, ks, A, B, t, D, W, b, hV, hb])
    (D, V, W, hV) := (D', cons e V, W', mkConst k)
  -- `f P = b` from `f W = b`
  let atP (f : Lean.Expr → MetaM Lean.Expr) (h : Lean.Expr) : MetaM Lean.Expr := do
    let c ← withLocalDeclD `D defs fun D => do mkLambdaFVars #[D] (← f D)
    mkEqTrans (← mkCongrArg c hV) h
  let testsOf (D : Lean.Expr) : MetaM Lean.Expr := pure <| mkApp2 (mkConst ``Defs.tests) (mkApp (mkConst ``Defs.dem) D) D
  -- `l = r` from both values
  let join (l r a b ha hb : Lean.Expr) : MetaM Lean.Expr := do
    unless ← pure (a == b) <||> withReducibleAndInstances (isDefEq a b) do throwError "the emitted term's value is not the plan's: {a} against {b}"
    mkExpectedTypeHint (← mkEqTrans ha (← mkEqSymm (← mkExpectedTypeHint hb (← mkEq r a)))) (← mkEq l r)
  -- both sides nested right: `Code.sharePre` brackets a shared run of first factors its own way
  let nestR := mkConst ``Defs.nestR
  let nested (D : Lean.Expr) : MetaM Lean.Expr := return mkApp nestR (← testsOf D)
  let U := mkApp nestR (mkApp (mkConst ``Defs.unnumber) N)
  -- the value of `fs` applied to `e` in turn, each function to the value before it on its own heartbeats
  let stages (e : Lean.Expr) (fs : List Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    fs.foldlM (init := ← cbvVal e) fun (v, h) f => do
      let (w, h') ← cbvVal (mkApp f v)
      withCurrHeartbeats do return (w, ← mkEqTrans (← mkCongrArg f h) h')
  -- `Defs.unnumber`'s own stages
  let .app keep _ ← unfoldDefinition (mkApp (mkConst ``Defs.unnumber) N) | throwError "`Defs.unnumber` is no `List.filter`"
  let (a, ha) ← stages (mkApp (mkConst ``Defs.unslot) N) [mkConst ``Defs.unpart, keep, nestR]
  let (b, hb) ← stages (← testsOf V) [nestR]
  withCurrHeartbeats do
    let hU ← join U (← nested P) a b ha (← atP nested (← mkExpectedTypeHint hb (← mkEq (← nested W) b)))
    addT (pn ++ `tab) (mkApp2 (mkConst ``Callee.Tab) (mkApp (mkConst ``Defs.den) N) S) (← mkAppM ``And.right #[← mkAppM ``Defs.emit_tab #[mkConst (n ++ `wf), hS, hU]])
  let some terms := (← getConstInfo (pn ++ `terms)).value? | throwError "{pn ++ `terms} has no value"
  let mut bad := []
  let mut good := []
  let try' {α : Type} (x : String) (m : MetaM α) : MetaM (Except (String × MessageData) α) :=
    -- each on its own heartbeats, as `reifyAll` reads each
    tryCatchRuntimeEx (.ok <$> withCurrHeartbeats m) fun ex => return .error (x, ex.toMessageData)
  for ((x, d?), i) in ds.zipIdx do
    let c ← try' x do
      let some d := d? | throwError "no Lean definition of its name"
      if src.closed.contains x then
        let #[X, _] := (← getConstInfo d).type.consumeMData.getAppArgs | throwError "{d} is no `X ⟶ Y`"
        throwError "`{d}` holds on all of {X}, and its run only on the universe of {X}: write that universe `U` in its body, \
          `U ≫ …`, at the start"
      let some den := (← getEnv).find? (d ++ `den) | throwError "no {d ++ `den}"
      let some { s, .. } ← srcOf? d | throwError "no {d ++ `src}"
      let hd ← withLocalDeclD `ρ (mkConst ``Val) fun ρ => do
        let δ := mkApp (mkConst ``Val.δ) ρ
        withLocalDeclD `hT (mkApp2 (mkConst ``Callee.Tab) δ S) fun hT => do
          let has := mkApp (mkConst ``Callee.Has) δ
          -- the entries of `c`'s own table are entries of `S`
          let sub ← forallEntries has (fun e => do
            -- one key may be written with an object by its name and by its value
            let some j ← (es.idxOf? e).elim (es.toArray.findIdxM? fun e' => withReducible (isDefEq e' e)) (pure ∘ some)
              | throwError "{e} is no entry of the program's table"
            let v := vs.getD j e
            let some m := mems[j]? | throwError "{e} has no membership in the program's table"
            mkExpectedTypeHint (mkApp2 hT v m) (mkApp has e)) (mkConst (s.getPrefix ++ `defs))
          mkLambdaFVars #[ρ, hT] (mkAppN (mkConst den.name) #[S, ρ, hS, hT, sub])
      let some t := src.ts.lookup x | throwError "{d} was run from no term of its own"
      let some (_, _, X) := (← forallTelescope den.type fun _ b => pure b).eq? | throwError "{d ++ `den} states no equation"
      -- the term the program runs for `c`, the `i`th of `n.proof.terms`, with its membership there
      let rec at_ (l : Lean.Expr) : Nat → MetaM (Lean.Expr × Lean.Expr)
        | 0 => do
          let (``List.cons, #[_, a, l]) := l.getAppFnArgs | throwError "{pn ++ `terms} has no term {i}"
          return (a, mkAppN (mkConst ``List.mem_cons_self [0]) #[res, a, l])
        | j + 1 => do
          let (``List.cons, #[_, y, l]) := l.getAppFnArgs | throwError "{pn ++ `terms} has no term {i}"
          let (a, h) ← at_ l j
          return (a, mkAppN (mkConst ``List.mem_cons_of_mem [0]) #[res, y, a, l, h])
      let (r, mem) ← at_ terms i
      -- its objects as the emitter prints them, as the planned term's are
      let (``Sigma.mk, #[_, _, A, r']) := r.getAppFnArgs | throwError "{r} is no term with its objects"
      let (``Sigma.mk, #[_, _, B, nt]) := r'.getAppFnArgs | throwError "{r} is no term with its objects"
      return (x, A, B, t, X, hd, mkApp2 (← mkAppM ``And.left #[mkConst (pn ++ `shares)]) r mem, nt)
    match c with
    | .ok c => good := good ++ [c]
    | .error e => bad := bad ++ [e]
  let sh ← withCurrHeartbeats (mkAppM ``And.right #[mkConst (pn ++ `shares)])
  let tm (A B : Lean.Expr) := mkApp2 (mkConst ``Tm) A B
  let planOf (A B t D : Lean.Expr) := mkAppN (mkConst ``Tm.plan) #[D, A, B, t]
  -- several definitions at a time, as one tuple: `cbv` keeps its values for one call only, so the bodies and slots
  -- their terms share are read once
  for (cs, g) in (good.toChunks 16).zipIdx do
    let tys := cs.map fun (_, A, B, _) => tm A B
    let tup (vs : List Lean.Expr) : MetaM Lean.Expr := match vs.reverse with
      | [] => throwError "an empty tuple"
      | v :: vs => vs.foldlM (fun r v => mkAppM ``Prod.mk #[v, r]) v
    -- the `i`th of a tuple of `k`
    let rec nth (i k : Nat) (p : Lean.Expr) : MetaM Lean.Expr := match i, k with
      | _, 0 | _, 1 => pure p
      | 0, _ => mkAppM ``Prod.fst #[p]
      | i + 1, k + 1 => do nth i k (← mkAppM ``Prod.snd #[p])
    let rec part (i k : Nat) (v : Lean.Expr) : MetaM Lean.Expr := match i, k with
      | _, 0 | _, 1 => pure v
      | i, k + 1 => match v.getAppFnArgs, i with
        | (``Prod.mk, #[_, _, a, _]), 0 => pure a
        | (``Prod.mk, #[_, _, _, b]), i + 1 => part i k b
        | _, _ => throwError "the value {v} is no tuple"
    let us := cs.map fun (_, A, B, _, _, _, _, nt) =>
      mkAppN (mkConst ``Tm.unslot) #[mkApp (mkConst ``Defs.slots) N, mkConst ``Bool.false, A, B, nt]
    let vals ← try' "" do
      let (u, p) := (← tup us, ← tup (cs.map fun (_, A, B, s, _) => planOf A B s V))
      let (a, ha) ← cbvVal u
      let (b, hb) ← cbvVal p
      -- `n.proof.run<g>`, `n.proof.plan<g>`: the values, once for all their readers
      let (ra, rb) := (pn ++ .mkSimple s!"run{g}", pn ++ .mkSimple s!"plan{g}")
      addT ra (← mkEq u a) ha
      addT rb (← mkEq (← tup (cs.map fun (_, A, B, s, _) => planOf A B s W)) b) hb
      return (a, b, mkConst ra, mkConst rb)
    let (a, b, ha, hb) ← match vals with
      | .ok v => pure v
      | .error (_, why) => bad := bad ++ cs.map (·.1, why); continue
    for ((x, A, B, s, X, hd, hn, nt), i) in cs.zipIdx do
      let r ← try' x do
        let len := cs.length
        let at' ← withLocalDeclD `p (← tys.dropLast.foldrM (fun t r => mkAppM ``Prod #[t, r]) (tys.getLastD (tm A B))) fun p => do
          mkLambdaFVars #[p] (← nth i len p)
        let (u, t) := (us.getD i nt, planOf A B s P)
        let (a, b) := (← part i len a, ← part i len b)
        let hv ← mkExpectedTypeHint (← mkCongrArg at' hb) (← mkEq (planOf A B s W) b)
        let ht ← join u t a b (← mkExpectedTypeHint (← mkCongrArg at' ha) (← mkEq u a)) (← atP (fun D => pure (planOf A B s D)) hv)
        let k := Parse.constOf n x
        withLocalDeclD `T (mkApp2 (mkConst ``Tab) A B) fun T => do
          let run ← mkEq (mkConst k) (mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) (mkApp2 (mkConst ``Tab) A B) T)
          withLocalDeclD `h run fun h => do
            let pf := mkAppN (mkConst ``Code.run_rep) #[N, S, mkConst (n ++ `wf), sh,
              mkConst (pn ++ `tab), A, B, nt, t, hn, ht, X, hd, T, h]
            addT (k ++ `sound) (← mkForallFVars #[T, h] (← inferType pf)) (← mkLambdaFVars #[T, h] pf)
      if let .error e := r then bad := bad ++ [e]
  return bad


/-- The read `r` of the program `n` as it ran: planned (`planRun`) where `#rel_compile` ran it on the plan, with the
    declarations it kept (`plannedExt`), else `r` itself. -/
meta def planAsRan (n : Name) (r : Expand.Read) : MetaM Expand.Read := do
  match (plannedExt.getState (← getEnv)).find? n with
  | some keep => (·.1) <$> planRun n r keep
  | none => pure r

end Reify

/-- `#rel_compile n`: the program `n` of this `rel_module`'s declarations before it that no earlier `#rel_compile`
    compiled, run as `rel_program n` runs, in the current namespace and `open`s, the programs they open read, and the
    earlier programs holding what they name. `#rel_compile n from X` reads the declarations of the
    imported `rel_module` `X` the same way, so a module that holds declarations need not import the compiler. -/
syntax (name := relCompile) "#rel_compile " ident (" from " ident)? : command

-- unknowns print as `?_`, never their metavariable ids, which shift with every elaboration before them, so a
-- `#guard_msgs` pin of an error stays put
@[command_elab relCompile] meta def elabRelCompile : CommandElab := fun stx => withScope (fun sc => { sc with opts := sc.opts.setBool `pp.mvars false }) do
  let reg := Expand.relRegistry.getState (← getEnv)
  let env ← getEnv
  let src := if stx[2].isNone then env.mainModule else stx[2][1].getId
  let own ← own stx src
  -- each declaration is compiled and its `den` proved once: a later command opens the earlier program holding what
  -- its declarations name (`compiledExt`), as an import's, so a file of k sections does not compile its first k times
  let held := compiledExt.getState env
  let earlier ← own.flatMapM fun c => do
    let i ← getConstInfo c
    return (i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[]).toList.filterMap held.find?
  -- `open p` opens the program `p` and the programs compiled in the namespace `p` (`#rel_compile prelude` in
  -- `Rel.Prelude`), each read as `open` of its own name, so the resolver finds their names
  let opened := (← getOpenDecls).flatMap fun
    | .simple p _ => (reg.progs.filter fun (n, ns, _) => n == p || ns == p).toList.map (·.1)
    | _ => []
  let opened := opened ++ earlier
  -- with the programs an opened one reads (its homes): `FrameCalc.filterBy`'s `long` is the prelude's
  let opened := (reg.progs.toList.map (·.1)).filter fun h => opened.any fun o => o == h || ((reg.chains.lookup o).getD []).contains h
  -- an earlier program's name that Lean reads, from here, as another declaration is hidden from its `open`: `Num` in
  -- `Opened` is `Opened.Num`, as Lean resolves it, never the outer section's
  let (opts, ns, ods) := (← getOptions, ← getCurrNamespace, ← getOpenDecls)
  let hid (p : Name) : List Name := held.toList.filterMap fun (c, q) =>
    if q == p && !(ResolveName.resolveGlobalName env opts ns ods (.mkSimple (short c))).any (·.1 == c) then some (.mkSimple (short c)) else none
  let scope := some (ns, ods ++ opened.map fun p => .simple p (hid p))
  -- an opened program's base objects (`bases`) are the ones this program reads, not declared again
  let known := reg.exts.toList.filterMap fun (c, e, h) => if e.obj && opened.contains h then some (short c) else none
  -- an obligation per recorded `@[rel_fuse]` theorem, whichever module declared it
  for n in (fuseExt.getState (← getEnv)).reverse.eraseDups do
    try liftTermElabM (checkFuse n) catch e => logErrorAt stx e.toMessageData
  let ps ← liftTermElabM (parts own)
  -- an error of the declaration `c` is shown at `c`, where it is fixed; `#guard_msgs` on `#rel_compile` still pins it
  let declRef (c : Name) : CommandElabM Syntax := do
    -- an imported module's ranges are positions in its own file: the error stays at the command
    let some r ← findDeclarationRanges? c | return stx
    if src != (← getEnv).mainModule then return stx
    let fm ← getFileMap
    return Syntax.ofRange ⟨fm.ofPosition r.selectionRange.pos, fm.ofPosition r.selectionRange.endPos⟩
  -- a declaration the pipeline cannot run is left out with an error naming it and why, and so is each one naming it:
  -- the rest is the program, so `#guard_msgs` pins the list of what is left out, which may only shrink.
  -- The whole program is compiled once first; the per-declaration trials run only when that compile fails, to name
  -- the declarations it fails on: each trial compiles all its declaration reaches (RCSPEED-1: 827 compiles for 53)
  -- the words a declaration reads are recorded as uses (`Embed.define`) at its name, or at the module of `from X` when
  -- the declarations are an imported one's: their ranges are positions in that file
  let fm ← getFileMap
  let sites ← own.filterMapM fun c => do
    if src != env.mainModule then
      let (some b, some e) := (stx[2][1].getPos?, stx[2][1].getTailPos?) | return none
      return some (short c, Embed.identSpan b e c)
    let some r ← findDeclarationRanges? c | return none
    return some (short c, Embed.identSpan (fm.ofPosition r.selectionRange.pos) (fm.ofPosition r.selectionRange.endPos) c)
  -- `REL_DEN_GAPS=<dir>` (measurement): `<dir>/<module>.tsv` gets `program⇥kind⇥name⇥why` for each definition owing
  -- an `X.den` (`homGeneric?`): `own` their number, then one `den`, `gap` (reify read none) or `left` (left out)
  -- each, `sound` the runs proved and the time it took, one `nosound` for each other run
  -- the file's first line names the process that wrote it: a second elaboration of the module (a rebuild) starts it over
  let gapLog ← match ← IO.getEnv "REL_DEN_GAPS" with
    | some d => do
      let p : System.FilePath := s!"{d}/{env.mainModule}.tsv"; let tag := s!"# pid {← IO.Process.getPID}"
      let ours ← do if ← p.pathExists then pure ((← IO.FS.lines p)[0]? == some tag) else pure false
      let h ← IO.FS.Handle.mk p (if ours then .append else .write)
      unless ours do h.putStrLn tag
      pure (some h)
    | none => pure none
  let note (kind : String) (c : Name) (why : MessageData) : CommandElabM Unit := do
    let some h := gapLog | return
    unless (← liftTermElabM (Reify.homGeneric? c)) == some false do return
    h.putStrLn s!"{stx[1].getId}\t{kind}\t{c}\t{(← why.toString).replace "\n" " "}"
  if let some h := gapLog then
    h.putStrLn s!"{stx[1].getId}\trun\t{if rel_compile.plan.get (← getOptions) then "plan" else "build"}\t"
    h.putStrLn s!"{stx[1].getId}\town\t{(← own.filterM fun c => return (← liftTermElabM (Reify.homGeneric? c)) == some false).length}\t"
  let plan := rel_compile.plan.get (← getOptions) || (← IO.getEnv "REL_PLAN_ALL").isSome
  -- each relation definition as its term `prog.d.s` with `d.den` (`Tm.plan_den`), read before the program runs;
  -- under `rel_compile.plan` the program runs `(prog.d.s).plan` (`planRun`), else the read's term
  let run (keep : List Name) (gaps : IO.Ref (List (Name × MessageData))) (ran : IO.Ref (Option (Name × List String × Reify.SrcTab)))
      (n : Name) (objs : MetaM Objs) (r : Expand.Read) : MetaM Expand.Read := do
    let (ds, pr, cs, th, _, os, io, ks, dens, srcs, D) := r
    let objs ← objs
    let r := (ds, pr, cs, th, objs, os, io, ks, dens, srcs, D)
    gaps.set (← Reify.reifyAll n ps objs keep)
    -- on its own heartbeats, as each read is: the reads' sum is no cost of the plan
    unless plan do return r
    let (r, src) ← withCurrHeartbeats (Reify.planRun n r keep)
    ran.set (some (n, r.1.map (·.1), src)); return r
  let compile (keep : List Name) : CommandElabM Bool := do
    let n := (← get).messages.toList.length
    let prog ← liftTermElabM (program keep known)
    let gaps ← IO.mkRef []
    let ran ← IO.mkRef none
    Embed.define stx stx[1] prog [] (more := opened) (scope := scope) (sites := sites) (run := run keep gaps ran)
    unless ((← get).messages.toList.drop n).all (·.severity != .error) do return false
    -- logged here, not thrown: a throw would send the program to the per-declaration trials below
    if let some (n, ds, src) ← ran.get then
      let named := ds.map fun x => (x, Reify.leanOf keep x)
      let t0 ← IO.monoMsNow
      let bad ← try liftTermElabM (Reify.addSound n named src) catch ex => pure (ds.map (·, ex.toMessageData))
      if let some h := gapLog then h.putStrLn s!"{stx[1].getId}\tsound\t{ds.length - bad.length}/{ds.length}\t{(← IO.monoMsNow) - t0} ms"
      for (x, why) in bad do
        if let some h := gapLog then h.putStrLn s!"{stx[1].getId}\tnosound\t{x}\t{(← why.toString).replace "\n" " "}"
        let c? := named.lookup x |>.join
        -- a definition with no `c.den` is named with its reason below
        unless (← gaps.get).any (some ·.1 == c?) do
          logErrorAt (← (c?.map declRef).getD (pure stx)) m!"#rel_compile: no `{x}.sound`: {why}"
    for (c, why) in ← gaps.get do
      -- only a closed definition owes `c.den` (`homGeneric?`, the test `own` counts): a generic one gets it at its instances
      if (← liftTermElabM (Reify.homGeneric? c)) == some false then
        logErrorAt (← declRef c) m!"#rel_compile: no `{c}.den`, so no `sound`: {why}"
        note "gap" c why
    for c in keep do if (← getEnv).contains (c ++ `den) then note "den" c m!""
    for c in keep do modifyEnv (compiledExt.addEntry · (c, (← getCurrNamespace) ++ stx[1].getId))
    if plan then modifyEnv (plannedExt.addEntry · ((← getCurrNamespace) ++ stx[1].getId, keep))
    return true
  let s ← get
  if ← try compile own catch _ => pure false then return
  set s
  let mut keep : List Name := []
  let mut defs : List (String × List String) := []
  for c in own do
    let d ← try liftTermElabM (decl ps c) catch e => do logErrorAt (← declRef c) e.toMessageData; note "left" c e.toMessageData; continue
    let some (.defn _ n pms b _) := d | keep := keep ++ [c]; continue
    -- a parameter's name is no declaration, though one of the program may share it (`spec (ok)` beside `ok`)
    let ns := (match b with | .rel e => e.names | .test e f => e.names ++ f.names).filter fun m => !pms.any (·.name == m)
    if let some m := ns.find? fun m => (own.takeWhile (· != c)).any (short · == m) && !defs.any (·.1 == m) && !keep.any (short · == m) then
      logErrorAt (← declRef c) m!"#rel_compile: `{c}` names `{m}`, which is left out"; note "left" c m!"names {m}, left out"; continue
    -- the definitions `c` reaches, with every object and statement: the program `c` is tried in
    let rec reach (k : Nat) (seen : List String) : List String := match k with
      | 0 => seen
      | k + 1 => reach k (seen ++ (seen.flatMap fun m => (defs.lookup m).getD []).filter (!seen.contains ·)).eraseDups
    let near := reach defs.length (ns.filter (defs.lookup · |>.isSome))
    let tried := keep.filter fun k => !defs.any (·.1 == short k) || near.contains (short k)
    let s ← get
    let errs ← try
        -- tried as the program runs: on the plan where it runs on the plan, never on the read's term alone
        Embed.define stx (mkIdent (stx[1].getId ++ `try)) (← liftTermElabM (program (tried ++ [c]) known)) [] (more := opened) (scope := scope)
          (run := run (tried ++ [c]) (← IO.mkRef []) (← IO.mkRef none))
        (((← get).messages.toList.drop s.messages.toList.length).filter (·.severity == .error)).mapM (·.data.toString)
      catch e => pure [← e.toMessageData.toString]
    set s
    if errs.isEmpty then keep := keep ++ [c]; defs := defs ++ [(n, ns)]
    else
      logErrorAt (← declRef c) m!"#rel_compile: `{c}`: {String.intercalate "; " errs.eraseDups}"
      note "left" c m!"{String.intercalate "; " errs.eraseDups}"
  -- a program whose compile still fails reaches no reify: each kept definition is left out with that failure
  let ok ← try compile keep catch ex => do logException ex; pure false
  unless ok do for c in keep do note "left" c m!"the program's compile failed with the rest kept"

/-- The programs that compiled the declaration `d` (`compiledExt`), this module's and the imported ones'. -/
meta def programsOf (env : Environment) (d : Name) : List Name :=
  let imported := env.header.moduleNames.size.fold (init := []) fun i _ ps =>
    (PersistentEnvExtension.getModuleEntries compiledExt env i).foldl (init := ps) fun ps e => if e.1 == d then e.2 :: ps else ps
  ((compiledExt.getState env).find? d).toList ++ imported.reverse

/-- The keys of the calls `t` makes, each after those its entry in `D` makes, added to `seen`. -/
meta partial def callKeys (D : Defs) (seen : Array (Name × List Obj)) : Res → Array (Name × List Obj)
  | ⟨_, _, t⟩ =>
    let seen := t.inner.foldl (callKeys D) seen
    match t with
    | .call k _ os => if seen.contains (k, os) then seen else
      ((List.find? (fun e : Entry => e.c == k && e.os == os) D).elim seen fun e => callKeys D seen ⟨e.A, e.B, e.t⟩).push (k, os)
    | _ => seen

/-- `#rel_den prog.x`: the relation `prog.x.rel` the definition `x` of the compiled program `prog` means and
    `prog.x.den`, its run term's denotation is it, with `prog.x_mono` (`@[gcongr]`) or a relator's `prog.x_comp` and
    `prog.x_id` (`@[simp]`), for `x` at each form it is built at and each definition its terms call. `#rel_compile`
    states none of them: a module that reads a pair asks for it here.

    A pair an imported module holds is that one, never stated again. Lean refuses to import one name two modules
    declare, so two modules that need the same definition import one shared module that runs `#rel_den` for it. -/
syntax (name := relDen) "#rel_den " ident : command

@[command_elab relDen] meta def elabRelDen : CommandElab := fun stx => withScope (fun sc => { sc with opts := sc.opts.setBool `pp.mvars false }) do
  let id := stx[1]
  let c ← try liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    catch e => throwErrorAt id "#rel_den: `{id.getId}` names no definition of a compiled program: {e.toMessageData}"
  let env ← getEnv
  let reg := Expand.relRegistry.getState env
  let some (e, p) := reg.exts[c]? | throwErrorAt id "#rel_den: `{c}` is no definition of a program `#rel_compile` compiled"
  let input (p : Name) : CommandElabM Embed.DenInput := do
    let some I := Embed.denInput? env p | throwErrorAt id "#rel_den: `{c}`: the program `{p}` saved no input to state its pairs from"
    return I
  let I ← input p
  let own := I.forms c
  if own.isEmpty then throwErrorAt id "#rel_den: `{c}`: {if e.obj then "an object, no definition" else Embed.noTerm}"
  -- its callees, read off its terms: the keys of their calls, a key the declaration it calls
  let terms := (I.once.filter (own.contains ·.const)).flatMap (fun o => o.res :: o.den.toOption.toList) ++
    (I.closed.filter (own.contains ·.1)).flatMap fun (_, t, u) => t.toOption.toList ++ u.toOption.toList
  let homes := p :: (reg.chains.lookup p).getD []
  let mut todo : List (Embed.DenInput × List Name) := []
  for (k, _) in terms.foldl (callKeys I.tab) #[] do
    -- a lifted family's key is its definition's, numbered (`famN`)
    let (d, ps) := match programsOf env k with | [] => (k.getPrefix, programsOf env k.getPrefix) | ps => (k, ps)
    let some q := (ps.find? homes.contains).or ps.head? | throwErrorAt id "#rel_den: `{c}` calls `{k}`, which no `#rel_compile` compiled"
    let x := Parse.constOf q (short d)
    -- a form of an imported definition that this program built is in its own input
    let J ← if (I.forms x).isEmpty then input q else pure I
    let fs := J.forms x
    if fs.isEmpty then logWarningAt id m!"#rel_den: `{c}` calls `{x}`, which has no pair: {Embed.noTerm}"
    todo := todo ++ [(J, fs)]
  todo := todo ++ [(I, own)]
  -- each program's pairs in one run, its callees' programs first
  let gaps ← liftTermElabM <| (todo.map (·.1.prog)).eraseDups.flatMapM fun q => do
    let ts := todo.filter (·.1.prog == q)
    let some (J, _) := ts.head? | return []
    Embed.genPairs J (ts.flatMap (·.2)).eraseDups
  let env ← getEnv
  let (bad, part) := gaps.partition fun (g, _) => own.contains g && !env.contains (g ++ `den)
  unless bad.isEmpty do
    throwErrorAt id "#rel_den: {"; ".intercalate (bad.map fun (g, why) => s!"`{g}`: {why}")}"
  for (g, why) in part do
    modifyEnv (Embed.denGaps.addEntry · (g, why))
    logWarningAt id m!"#rel_den: `{g}`: {why}"

end Rel.Lang.Compile
