import Rel.Run.Lang.Embed
import Rel.Lang.Hom

/-! `#rel_compile n`: the module's `@[rel]` declarations read as the Rel program `n` and run by the pipeline a
    `rel_program` runs (`Embed.define`: Expand, TmGen, the den proofs), one share table for the whole program
    (`doc/rel-lean-subset.zh.typ`, run path, option V). Written once, at the end of a program module. -/

namespace Rel.Lang.Compile
open Lean Meta Elab Command

/-- A declaration's Rel name: its last component (`O.N` and `M.N` are the object and the relator `N`). -/
def short : Name → String
  | .str _ s => s
  | n => n.toString

/-- The program's own declarations: the `@[rel]` entries of this module, laws excluded, in declaration order. -/
def own (env : Environment) : List Name :=
  ((relExt.getEntries env).filterMap fun (c, law) => if law then none else some c).reverse

/-- What the own declarations say of the objects beyond their `Obj` value: `uni` each universe `lo…hi`
    (object, the def `U : X ⟶ X := range lo hi`, `lo`, `hi`), `elems` each element (object, the def `a : X.El`). -/
structure Parts where
  uni : List (Name × Name × Int × Int) := []
  elems : List (Name × Name) := []

/-- The universes and elements among the own declarations (`own`), read off their types. -/
def parts : MetaM Parts := do
  let mut ps : Parts := {}
  for c in own (← getEnv) do
    let .defnInfo i ← getConstInfo c | continue
    match i.type.consumeMData.getAppFnArgs with
    | (``Rel.Prog.Hom, #[a, b]) =>
      let some x := a.consumeMData.constName? | continue
      let (``Rel.Prog.range, #[lo, hi]) := i.value.consumeMData.getAppFnArgs | continue
      unless b.consumeMData.isConstOf x do continue
      let int (w : String) (k : Lean.Expr) : MetaM Int := match k.consumeMData.int? with
        | some n => pure n
        | none => throwError "#rel_compile: `{c}`: the {w} bound {k} of the universe of `{x}` is no integer literal"
      ps := { ps with uni := ps.uni ++ [(x, c, ← int "lower" lo, ← int "upper" hi)] }
    | (``Rel.Obj.El, #[a]) =>
      if let some x := a.consumeMData.constName? then ps := { ps with elems := ps.elems ++ [(x, c)] }
    | _ => pure ()
  return ps

/-- The explicit arguments of `f` applied to `as`: a relation or object a Rel term writes, never an inferred one. -/
def explicit (f : Lean.Expr) (as : Array Lean.Expr) : MetaM (List Lean.Expr) := do
  let info ← getFunInfoNArgs f as.size
  return (as.toList.zip (info.paramInfo.toList.map (·.binderInfo.isExplicit))).filterMap fun (a, b) => if b then some a else none

/-- The object `e`, its object variables `vars`. -/
partial def oexp (d : Name) (vars : List (Lean.Expr × String)) (e : Lean.Expr) : MetaM OExp := do
  let e := e.consumeMData
  if let some x := vars.lookup e then return .var {} x
  let go := oexp d vars
  match e.getAppFnArgs with
  | (``Rel.Obj.L, #[a]) | (``Rel.Obj.arr, #[a]) => return .list (← go a)
  | (``Rel.Obj.P, #[a]) | (``Rel.Obj.set, #[a]) => return .set (← go a)
  | (``Rel.Obj.nonEmpty, #[a]) => return .nonEmpty (← go a)
  | (``Rel.Obj.prod, #[a, b]) => return .prod (← go a) (← go b)
  | (``Rel.Obj.sum, #[a, b]) | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .sum (← go a) (← go b)
  | (``Rel.Obj.one, #[]) => return .name {} "1"
  | (c, as) =>
    unless (relKind? (← getEnv) c).isSome do throwError "#rel_compile: `{d}`: no Rel object reads {e}"
    let as ← (← explicit e.getAppFn as).mapM go
    return if as.isEmpty then .name {} (short c) else .app {} (short c) as

/-- The value `v` of a literal, as the parser writes it: a list an array, a pair a pair, a number its word. -/
partial def tup (ps : Parts) (d : Name) (v : Lean.Expr) : MetaM Tup := do
  let v := v.consumeMData
  match v.getAppFnArgs with
  | (c, #[]) =>
    if ps.elems.any (·.2 == c) then return .leaf (short c)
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
  | (``Neg.neg, #[_, _, a]) => match ← tup ps d a with
    | .leaf w => return .leaf ("-" ++ w)
    | _ => throwError "#rel_compile: `{d}`: {v} negates no number"
  | _ => throwError "#rel_compile: `{d}`: no Rel literal reads {v}"

/-- A position: a natural number literal. -/
def natLit (d : Name) (i : Lean.Expr) : MetaM Nat := do
  match i.consumeMData.nat? with
  | some k => return k
  | none => match i.consumeMData.rawNatLit? with
    | some k => return k
    | none => throwError "#rel_compile: `{d}`: the position {i} is no number literal"

/-- The word `w` applied to the relations `rs`, as `Embed.atomOf` reads it. -/
def word (w : String) (rs : List Lang.Expr) : Lang.Expr :=
  match Parse.builtin w with
  | some (o, _) => .op {} o [] rs
  | none => if rs.isEmpty then .name {} w else .app {} w rs

/-- The Rel term of the body `e` of `d`, `vars` its parameters and `let` items by name; a subterm no rule
    reads is an error naming `d` and the subterm. -/
partial def rel (ps : Parts) (d : Name) (vars : List (Lean.Expr × String)) (e : Lean.Expr) : MetaM Lang.Expr := do
  let e := e.consumeMData
  if let some x := vars.lookup e then return .name {} x
  let go := rel ps d vars
  -- a literal's row `(a, v)`: its two sides
  let row (p : Lean.Expr) : MetaM (Tup × Tup) := do
    match p.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, v]) => return (← tup ps d a, ← tup ps d v)
    | _ => throwError "#rel_compile: `{d}`: the literal row {p} is no pair `(a, v)`"
  let two (as : Array Lean.Expr) (k : Lang.Expr → Lang.Expr → Lang.Expr) : MetaM Lang.Expr := do
    match ← explicit e.getAppFn as with
    | [a, b] => return k (← go a) (← go b)
    | _ => throwError "#rel_compile: `{d}`: {e} is not applied to two relations"
  -- the operands of a right-nested `≫` chain, left to right
  let rec spine (b : Lean.Expr) : List Lean.Expr := match b.consumeMData.getAppFnArgs with
    | (``Relation.Comp, #[_, _, _, x, y]) => x :: spine y
    | _ => [b]
  -- Hom's `Λ R` is the array (`lamDen`), the row's `Λ(R)` the set (`lam ≫ unelems`): so `Λ R ≫ unelems` reads
  -- `Λ(R)`, a lone `Λ R` reads `Λ(R) elems` (`Pre.compFuse` fuses it back to `lam`)
  let lam (x : Lean.Expr) : MetaM Lang.Expr := do match ← explicit x.getAppFn x.getAppArgs with
    | [r] => return word "Λ" [← go r]
    | _ => throwError "#rel_compile: `{d}`: {x} is not `Λ` of one relation"
  let rec ops : List Lean.Expr → MetaM (List Lang.Expr)
    | x :: u :: r => do
      if x.consumeMData.isAppOf ``Rel.Prog.Λ && u.consumeMData.isAppOf ``Rel.Prog.unelems then
        return (← lam x.consumeMData) :: (← ops r)
      return (← go x) :: (← ops (u :: r))
    | [x] => return [← go x]
    | [] => return []
  if let .letE x t v b _ := e then
    return ← withLocalDeclD x t fun y => do
      return .whr {} (short x) (← go v) (← rel ps d ((y, short x) :: vars) (b.instantiate1 y))
  match e.getAppFnArgs with
  | (``Eq, #[_]) => return .op {} .id [] []
  -- `≫` is `infixr` and a row's juxtaposition groups left (`Grammar.seq`): `a ≫ b ≫ c` is the row `a b c`, `(a b) c`
  | (``Relation.Comp, #[_, _, _, a, b]) => match ← ops (a :: spine b) with
    | x :: xs => return xs.foldl .comp x
    | [] => throwError "#rel_compile: `{d}`: {e} composes no relation"
  | (``Rel.Prog.Λ, _) => return .comp (← lam e) (word "elems" [])
  -- `unelems` is no word of a row (`unelemsRow` is not written): its converse `elems`
  | (``Rel.Prog.unelems, _) => return .conv {} (word "elems" [])
  | (``flip, #[_, _, _, a]) => return .conv {} (← go a)
  | (``Max.max, #[_, _, a, b]) => return .bin {} .join (← go a) (← go b)
  | (``Min.min, #[_, _, a, b]) => return .bin {} .meet (← go a) (← go b)
  | (``SDiff.sdiff, #[_, _, a, b]) => return .bin {} .diff (← go a) (← go b)
  | (``Compl.compl, #[_, _, a]) => return .compl {} (← go a)
  | (``Bot.bot, #[_, _]) => return .op {} .zero [] []
  | (``Top.top, #[_, _]) => return .op {} .top [] []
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
  | (``Rel.Core.Rel.mu, as) => match (as.back?.getD default).consumeMData with
    | Lean.Expr.lam x t b _ => withLocalDeclD x t fun y => do
      return .fix {} true (short x) (← rel ps d ((y, short x) :: vars) (b.instantiate1 y))
    | _ => throwError "#rel_compile: `{d}`: {e} is no `μX : φ` written `mu fun X => φ`"
  | (``Rel.Prog.fold, as) => match ← explicit e.getAppFn as with
    | [s] => return .fold {} false (← go s)
    | _ => throwError "#rel_compile: `{d}`: {e} is not a fold of one relation"
  | (``Rel.Prog.lit, #[_, _, p]) | (``Singleton.singleton, #[_, _, _, p]) => return .lit {} [← row p]
  -- Lean's `{p, q, …}` is `insert p {q, …}`: the rows in the order written
  | (``Insert.insert, #[_, _, _, p, r]) => match ← go r with
    | .lit _ rs => return .lit {} ((← row p) :: rs)
    | _ => throwError "#rel_compile: `{d}`: {e} inserts a row into {r}, which is no literal"
  -- `≤(A,A)` and `succ` are bounded by `A`'s universe, which the parser reads off `A`, so `U` must be that universe
  | (``Rel.Prog.leq, #[a, u]) | (``Rel.Prog.succ, #[a, u]) =>
    let a := a.consumeMData
    let ok ← match ps.uni.find? (a.isConstOf ·.1) with
      | some (_, c, _) => pure (u.consumeMData.isConstOf c)
      | none => pure (u.consumeMData.isAppOf ``Eq && (← whnfR a).isAppOf ``Rel.Obj.atom)
    unless ok do
      throwError "#rel_compile: `{d}`: {e.getAppFn} at {a} reads {u}, which is neither the universe of {a} nor `𝟙` at a \
        number object"
    let o ← oexp d vars a
    return if e.isAppOf ``Rel.Prog.succ then word "succ" [] else .op {} .leq [o, o] []
  | (``Rel.Prog.«at», #[_, i]) => return .op {} (.index (← natLit d i)) [] []
  | (c, as) =>
    let rs ← (← explicit e.getAppFn as).mapM go
    let env ← getEnv
    if relKind? env c == some false && (own env).contains c then
      return if rs.isEmpty then .name {} (short c) else .app {} (short c) rs
    -- a base law's or an imported `@[rel]` definition's Rel word is its own name's last component
    if (relKind? env c).isSome then return word (short c) rs
    throwError "#rel_compile: `{d}`: no Rel term reads {e}: `{c}` carries no `@[rel]`"

/-- The declaration `d` as the program states it: an object (a value of `Obj`, after its object parameters) or a
    relation, its object variables the `Obj` binders and its parameters the explicit relation binders. -/
def decl (pt : Parts) (d : Name) : MetaM (Option Decl) := do
  -- a universe or an element is read with its object
  if pt.uni.any (·.2.1 == d) || pt.elems.any (·.2 == d) then return none
  match ← getConstInfo d with
  | .thmInfo _ => return none
  | .defnInfo i => lambdaTelescope i.value fun xs body => do
    let mut vars : List (Lean.Expr × String) := []
    let mut ps : List Lean.Expr := []
    for x in xs do
      let ld ← getFVarLocalDecl x
      if (← inferType x).isConstOf ``Rel.Obj then vars := vars ++ [(x, short ld.userName)]
      else if ld.binderInfo.isExplicit then ps := ps ++ [x]
      else throwError "#rel_compile: `{d}`: the binder {ld.userName} is neither an object nor an explicit relation"
    let t ← instantiateForall i.type xs
    if t.isConstOf ``Rel.Obj then
      let es := pt.elems.filterMap fun (x, a) => if x == d then some (short a) else none
      let u := pt.uni.find? (·.1 == d)
      let o ← match (← whnfR body).getAppFnArgs, u, es with
        -- `obj X = lo…hi` is `Obj.long` with its universe; `obj K = {a}` is `Obj.one` with its one element
        | (``Rel.Obj.atom, #[a]), some (_, _, lo, hi), [] =>
          if a.isConstOf ``Rel.QAtomicType.i64 then pure (ObjDef.range lo hi)
          else throwError "#rel_compile: `{d}`: a universe `lo…hi` is an object `Obj.long`, not {body}"
        | (``Rel.Obj.one, #[]), none, [a] => pure (ObjDef.elems [a])
        | _, some _, _ | _, _, _ :: _ =>
          throwError "#rel_compile: `{d}`: {body} carries the elements {es} and the universe {u.map (·.2.1)}: only `Obj.long` \
            with a universe or `Obj.one` with one element is a Rel object"
        | (``Rel.Obj.atom, #[a]), none, [] => match atomNames.lookup (.mkSimple (short a.getAppFn.constName)) with
          | some q => pure (ObjDef.num q)
          | none => throwError "#rel_compile: `{d}`: {a} is no atom"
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
    return some (.defn {} (short d) params (.rel (← rel pt d (vars ++ names) body)) (some (← hom t)))
  | _ => throwError "#rel_compile: `{d}` is neither a definition nor a theorem"

/-- The module's program: each own declaration in order (`own`). -/
def program : MetaM Program := do
  let ps ← parts
  (own (← getEnv)).filterMapM (decl ps)

/-- `#rel_compile n`: the program `n` of this module's `@[rel]` declarations, run as `rel_program n` runs, in the
    current namespace and `open`s, the programs they open read. -/
syntax (name := relCompile) "#rel_compile " ident : command

@[command_elab relCompile] def elabRelCompile : CommandElab := fun stx => do
  let prog ← liftTermElabM program
  let reg := Expand.relRegistry.getState (← getEnv)
  let opened := (← getOpenDecls).filterMap fun
    | .simple p _ => if reg.progs.any (·.1 == p) then some p else none
    | _ => none
  Embed.define stx stx[1] prog [] (more := opened)
  -- the program constant is a declaration of the program module (`progLinter`), registered as a law so that `own`
  -- does not read the generated program back as a definition of the next `#rel_compile`
  modifyEnv (relExt.addEntry · ((← getCurrNamespace) ++ stx[1].getId, true))

end Rel.Lang.Compile
