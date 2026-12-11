import Rel.Run.Lang.Embed
import Rel.Lang.HomPrelude

/-! `#rel_compile n`: the module's `@[rel]` declarations read as the Rel program `n` and run by the pipeline a
    `rel_program` runs (`Embed.define`: Expand, TmGen, the den proofs), one share table for the whole program
    (`doc/rel-lean-subset.zh.typ`, run path, option V). Written once, at the end of a program module. -/

namespace Rel.Lang.Compile
open Lean Meta Elab Command

/-- The Rel word of each base law a program body cites by name: read as the parser reads that word
    (`Embed.atomOf`: a builtin of `Op.table`, else a name the program's scope resolves). The laws that are Rel
    syntax rather than a word (`⟨R, S⟩`, `[R, S]`, `×`, `⦇…⦈`, a literal, `at(i)`) are read by `rel`. -/
def words : List (Name × String) :=
  [(``Rel.Prog.dom, "dom"), (``Rel.Prog.ran, "ran"), (``Rel.Prog.elems, "elems"), (``Rel.Prog.Λ, "Λ"),
   (``Rel.Prog.L, "L"), (``Rel.Prog.π₁, "π₁"), (``Rel.Prog.π₂, "π₂"), (``Rel.Prog.inl, "inl"), (``Rel.Prog.inr, "inr"),
   (``Rel.Lang.memDen, "∋"), (``Rel.Prog.F, "F"), (``Rel.Prog.P, "P"), (``Rel.Prog.nil, "nil"), (``Rel.Prog.snoc, "snoc"),
   (``Rel.Prog.setify, "setify"), (``Rel.Prog.τ, "τ"), (``Rel.Prog.union, "union"), (``Rel.Prog.est, "est"),
   (``Rel.Prog.al, "al"), (``Rel.Prog.zip, "zip"), (``Rel.Prog.toList, "toList"),
   (``Rel.Prog.toNonEmpty, "toNonEmpty"), (``Rel.Prog.plus, "plus"), (``Rel.Prog.leq, "≤"), (``Rel.Prog.up, "up"),
   (``Rel.Prog.down, "down")]

/-- A declaration's Rel name: its last component (`O.N` and `M.N` are the object and the relator `N`). -/
def short : Name → String
  | .str _ s => s
  | n => n.toString

/-- The program's own declarations: the `@[rel]` entries of this module, laws excluded, in declaration order. -/
def own (env : Environment) : List Name :=
  ((relExt.getEntries env).filterMap fun (c, law) => if law then none else some c).reverse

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
partial def tup (d : Name) (v : Lean.Expr) : MetaM Tup := do
  let v := v.consumeMData
  match v.getAppFnArgs with
  | (``List.nil, #[_]) => return .arr []
  | (``List.cons, #[_, h, t]) => match ← tup d t with
    | .arr ts => return .arr ((← tup d h) :: ts)
    | _ => throwError "#rel_compile: `{d}`: the list {v} has no list tail"
  | (``Prod.mk, #[_, _, a, b]) => return .pair (← tup d a) (← tup d b)
  | (``OfNat.ofNat, #[_, n, _]) => match n.rawNatLit? with
    | some k => return .leaf (toString k)
    | none => throwError "#rel_compile: `{d}`: the number {v} is no literal"
  | (``Neg.neg, #[_, _, a]) => match ← tup d a with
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
partial def rel (d : Name) (vars : List (Lean.Expr × String)) (e : Lean.Expr) : MetaM Lang.Expr := do
  let e := e.consumeMData
  if let some x := vars.lookup e then return .name {} x
  let go := rel d vars
  let two (as : Array Lean.Expr) (k : Lang.Expr → Lang.Expr → Lang.Expr) : MetaM Lang.Expr := do
    match ← explicit e.getAppFn as with
    | [a, b] => return k (← go a) (← go b)
    | _ => throwError "#rel_compile: `{d}`: {e} is not applied to two relations"
  if let .letE x t v b _ := e then
    return ← withLocalDeclD x t fun y => do
      return .whr {} (short x) (← go v) (← rel d ((y, short x) :: vars) (b.instantiate1 y))
  match e.getAppFnArgs with
  | (``Eq, #[_]) => return .op {} .id [] []
  | (``Relation.Comp, #[_, _, _, a, b]) => return .comp (← go a) (← go b)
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
  | (``Rel.Prog.fold, as) => match ← explicit e.getAppFn as with
    | [s] => return .fold {} false (← go s)
    | _ => throwError "#rel_compile: `{d}`: {e} is not a fold of one relation"
  | (``Rel.Prog.lit, #[a, _, v]) =>
    -- `lit v` relates every element of its source to `v`: a table only from `1`, whose one element is `∗`
    unless (← whnfR a).isConstOf ``Rel.Obj.one do
      throwError "#rel_compile: `{d}`: the literal {e} has the source {a}, not `1`: a table has finitely many rows"
    return .lit {} [(.leaf "∗", ← tup d v)]
  | (``Rel.Prog.«at», #[_, i]) => return .op {} (.index (← natLit d i)) [] []
  | (c, as) =>
    let rs ← (← explicit e.getAppFn as).mapM go
    let env ← getEnv
    if relKind? env c == some false && (own env).contains c then
      return if rs.isEmpty then .name {} (short c) else .app {} (short c) rs
    match words.lookup c with
    | some w => return word w rs
    | none => throwError "#rel_compile: `{d}`: no Rel term reads {e}: `{c}` is neither this program's `@[rel]` \
        definition nor a law with a Rel word (`Compile.words`)"

/-- The declaration `d` as the program states it: an object (a value of `Obj`, after its object parameters) or a
    relation, its object variables the `Obj` binders and its parameters the explicit relation binders. -/
def decl (d : Name) : MetaM (Option Decl) := do
  match ← getConstInfo d with
  | .thmInfo _ => return none
  | .defnInfo i => lambdaTelescope i.value fun xs body => do
    let mut vars : List (Lean.Expr × String) := []
    let mut ps : List Lean.Expr := []
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if (← inferType x).isConstOf ``Rel.Obj then vars := vars ++ [(x, short ld.userName)]
      else if ld.binderInfo.isExplicit then ps := ps ++ [x]
      else throwError "#rel_compile: `{d}`: the binder {ld.userName} is neither an object nor an explicit relation"
    let t ← instantiateForall i.type xs
    if t.isConstOf ``Rel.Obj then
      let o ← match (← whnfR body).getAppFnArgs with
        | (``Rel.Obj.atom, #[a]) => match atomNames.lookup (.mkSimple (short a.getAppFn.constName)) with
          | some q => pure (ObjDef.num q)
          | none => throwError "#rel_compile: `{d}`: {a} is no atom"
        | _ => do
          let o ← oexp d vars body
          pure (if vars.isEmpty then .alias o else .pf (vars.map (·.2)) o)
      return some (.obj {} (short d) o)
    let hom (t : Lean.Expr) : MetaM (OExp × OExp) := do
      match t.consumeMData.getAppFnArgs with
      | (``Rel.Prog.Hom, #[a, b]) => return (← oexp d vars a, ← oexp d vars b)
      | _ => throwError "#rel_compile: `{d}`: its type {t} is no relation `A ⟶ B`"
    let params ← ps.mapM fun p => do
      return ({ name := short (← p.fvarId!.getDecl).userName, ty := some (← hom (← inferType p)) } : Param)
    let names ← ps.mapM fun p => return (p, short (← p.fvarId!.getDecl).userName)
    return some (.defn {} (short d) params (.rel (← rel d (vars ++ names) body)) (some (← hom t)))
  | _ => throwError "#rel_compile: `{d}` is neither a definition nor a theorem"

/-- The module's program: each own declaration in order (`own`). -/
def program : MetaM Program := do
  (own (← getEnv)).filterMapM decl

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
  -- the program constant is a declaration of the program module, as each definition it compiles is
  modifyEnv (relExt.addEntry · ((← getCurrNamespace) ++ stx[1].getId, false))

end Rel.Lang.Compile
