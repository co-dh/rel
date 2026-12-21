module

public import Lean



public import Rel.Run.Cast

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The Rel language's surface syntax (`doc/finished/rel-lang-design.md` §c, §h): objects, terms, declarations, each node
    with its source line and column. The builtin operators are one table, `Op.table`, read by the parser (symbol,
    arity), the elaborator (typing, lifted row) and the expander (the `Gen` op), each by the `Op` constructor; a
    builtin run on the keys in demand, given relations or none, is a row of `prims` with its type and relation
    parameters. -/

namespace Rel.Lang

-- `deriving DecidableEq` refuses the nested `Obj.fix (F : PF Obj)`, so the one decision is written over both types.
mutual
def Obj.decEq : (a b : Obj) → Decidable (a = b)
  | .atom s, .atom t => if h : s = t then isTrue (h ▸ rfl) else isFalse fun e => h (by injection e)
  | .prod a b, .prod c d => match Obj.decEq a c, Obj.decEq b d with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h, _ => isFalse fun e => h (by injection e)
    | _, isFalse h => isFalse fun e => h (by injection e)
  | .arr a, .arr c => match Obj.decEq a c with
    | isTrue h1 => isTrue (by subst h1; rfl)
    | isFalse h => isFalse fun e => h (by injection e)
  | .sum a b, .sum c d => match Obj.decEq a c, Obj.decEq b d with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h, _ => isFalse fun e => h (by injection e)
    | _, isFalse h => isFalse fun e => h (by injection e)
  | .one, .one => isTrue rfl
  | .fix F, .fix G => match PF.decEq F G with
    | isTrue h1 => isTrue (by subst h1; rfl)
    | isFalse h => isFalse fun e => by cases e; exact h rfl
  | .set a, .set c => match Obj.decEq a c with
    | isTrue h1 => isTrue (by subst h1; rfl)
    | isFalse h => isFalse fun e => h (by injection e)
  | .nonEmpty a, .nonEmpty c => match Obj.decEq a c with
    | isTrue h1 => isTrue (by subst h1; rfl)
    | isFalse h => isFalse fun e => h (by injection e)
  | .vec n a, .vec m c => if h0 : n = m then match Obj.decEq a c with
      | isTrue h1 => isTrue (by subst h0 h1; rfl)
      | isFalse h => isFalse fun e => h (by injection e)
    else isFalse fun e => h0 (by injection e)
  | .bag a, .bag c => match Obj.decEq a c with
    | isTrue h1 => isTrue (by subst h1; rfl)
    | isFalse h => isFalse fun e => h (by injection e)
  | .atom _, .prod .. | .atom _, .arr _ | .atom _, .sum .. | .atom _, .one | .atom _, .fix _ | .atom _, .set _ | .atom _, .nonEmpty _
  | .prod .., .atom _ | .prod .., .arr _ | .prod .., .sum .. | .prod .., .one | .prod .., .fix _ | .prod .., .set _ | .prod .., .nonEmpty _
  | .arr _, .atom _ | .arr _, .prod .. | .arr _, .sum .. | .arr _, .one | .arr _, .fix _ | .arr _, .set _ | .arr _, .nonEmpty _
  | .sum .., .atom _ | .sum .., .prod .. | .sum .., .arr _ | .sum .., .one | .sum .., .fix _ | .sum .., .set _ | .sum .., .nonEmpty _
  | .one, .atom _ | .one, .prod .. | .one, .arr _ | .one, .sum .. | .one, .fix _ | .one, .set _ | .one, .nonEmpty _
  | .fix _, .atom _ | .fix _, .prod .. | .fix _, .arr _ | .fix _, .sum .. | .fix _, .one | .fix _, .set _ | .fix _, .nonEmpty _
  | .set _, .atom _ | .set _, .prod .. | .set _, .arr _ | .set _, .sum .. | .set _, .one | .set _, .fix _ | .set _, .nonEmpty _
  | .nonEmpty _, .atom _ | .nonEmpty _, .prod .. | .nonEmpty _, .arr _ | .nonEmpty _, .sum ..
  | .nonEmpty _, .one | .nonEmpty _, .fix _ | .nonEmpty _, .set _ | .nonEmpty _, .vec ..
  | .atom _, .vec .. | .prod .., .vec .. | .arr _, .vec .. | .sum .., .vec .. | .one, .vec .. | .fix _, .vec .. | .set _, .vec ..
  | .vec .., .atom _ | .vec .., .prod .. | .vec .., .arr _ | .vec .., .sum .. | .vec .., .one | .vec .., .fix _
  | .vec .., .set _ | .vec .., .nonEmpty _
  | .atom _, .bag _ | .prod .., .bag _ | .arr _, .bag _ | .sum .., .bag _ | .one, .bag _ | .fix _, .bag _ | .set _, .bag _
  | .nonEmpty _, .bag _ | .vec .., .bag _ | .bag _, .atom _ | .bag _, .prod .. | .bag _, .arr _ | .bag _, .sum .. | .bag _, .one
  | .bag _, .fix _ | .bag _, .set _ | .bag _, .nonEmpty _ | .bag _, .vec .. =>
    isFalse (by intro e; cases e)
def PF.decEq : {c : Bool} → (x y : PF Obj c) → Decidable (x = y)
  | _, .one, .one => isTrue rfl
  | _, .X i, .X j => if h : i = j then isTrue (h ▸ rfl) else isFalse fun e => h (by injection e)
  | _, .const a, .const b => match Obj.decEq a b with
    | isTrue h1 => isTrue (by subst h1; rfl)
    | isFalse h => isFalse fun e => by cases e; exact h rfl
  | _, .sum (a := a1) (b := b1) f g _, .sum (a := a2) (b := b2) f' g' _ =>
    if ha : a1 = a2 then
      if hb : b1 = b2 then by
        subst ha hb
        exact match PF.decEq f f', PF.decEq g g' with
          | isTrue rfl, isTrue rfl => isTrue rfl
          | isFalse h, _ => isFalse fun e => h (by injection e)
          | _, isFalse h => isFalse fun e => h (by injection e)
      else isFalse fun e => hb (by injection e)
    else isFalse fun e => ha (by injection e)
  | _, .prod (a := a1) (b := b1) f g _, .prod (a := a2) (b := b2) f' g' _ =>
    if ha : a1 = a2 then
      if hb : b1 = b2 then by
        subst ha hb
        exact match PF.decEq f f', PF.decEq g g' with
          | isTrue rfl, isTrue rfl => isTrue rfl
          | isFalse h, _ => isFalse fun e => h (by injection e)
          | _, isFalse h => isFalse fun e => h (by injection e)
      else isFalse fun e => hb (by injection e)
    else isFalse fun e => ha (by injection e)
  | _, .one, .const _ | _, .one, .sum .. | _, .one, .prod ..
  | _, .const _, .one | _, .const _, .sum .. | _, .const _, .prod ..
  | _, .X _, .sum .. | _, .X _, .prod ..
  | _, .sum .., .one | _, .sum .., .const _ | _, .sum .., .X _ | _, .sum .., .prod ..
  | _, .prod .., .one | _, .prod .., .const _ | _, .prod .., .X _ | _, .prod .., .sum .. =>
    isFalse (by intro e; cases e)
end
instance : DecidableEq Obj := Obj.decEq

/-- A source position: line and column, both from 1. -/
structure Pos where
  line : Nat := 0
  col : Nat := 0
  deriving Repr, BEq, Inhabited, Lean.ToExpr

instance : ToString Pos := ⟨fun p => s!"line {p.line}, col {p.col}"⟩

/-- What an error says and whose fault it is: `user` is a refusal of the program's text, which a caller may answer
    with a fallback; `internal` is a broken invariant of the elaborator, which no caller may swallow. -/
inductive Msg
  | user (s : String)
  | internal (s : String)
  deriving Repr, Inhabited

/-- The same kind, its text rewritten: a rewrap of an error keeps whether it is internal. -/
def Msg.map (f : String → String) : Msg → Msg
  | .user s => .user (f s)
  | .internal s => .internal (f s)

def Msg.isInternal : Msg → Bool | .internal _ => true | .user _ => false

instance : ToString Msg := ⟨fun | .user s => s | .internal s => s!"internal: {s}"⟩
instance : Coe String Msg := ⟨.user⟩

/-- A front-end error: where, and what was found against what was expected. -/
structure Err where
  pos : Pos
  msg : Msg
  deriving Repr, Inhabited

/-- A catch-all site falls back only on a refusal of the program's text: an internal error goes on. -/
def Err.user {m : Type → Type} [Monad m] [MonadExceptOf Err m] {α : Type} (e : Err) (k : m α) : m α :=
  if e.msg.isInternal then throw e else k

/-- Line 0 is no place in the program: an error of the prelude's own text says where in its message. -/
instance : ToString Err := ⟨fun e => if e.pos.line == 0 then s!"{e.msg}" else s!"{e.pos}: {e.msg}"⟩

/-- An error raised re-reading the program `n` a program imports: where in `n` it is. -/
def Err.inProg (n : String) (e : Err) : Err := ⟨default, e.msg.map (s!"in the program `{n}`, {e.pos}: " ++ ·)⟩

/-- A definition or object of a program, as the registry records it (`Expand.relRegistry`) and the resolver gives
    it: its constant `n.x`, its arity, whether it is an infix operator `_x_`, an object, a theorem. -/
structure Ext where
  const : Lean.Name
  arity : Nat := 0
  isInfix : Bool := false
  obj : Bool := false
  thm : Bool := false
  deriving Repr, Inhabited

/-- It names a definition: no theorem, no nullary object (a parametric object's constant also names its relator). -/
def Ext.isDef (e : Ext) : Bool := !e.thm && (!e.obj || e.arity != 0)

/-- What a written name (`AC3`, `csp.AC3`, `≠`) resolves to in Lean's scope (the current namespace and `open`s),
    kept to the registry: one entry; or an error, `inScope` when the name is a Rel name all the same (several
    entries: ambiguous), not when Lean gives only constants that are no Rel definition; or nothing. -/
inductive Found
  | ext (e : Ext)
  | bad (inScope : Bool) (msg : String)
  | none
  deriving Inhabited

/-- An object as written: a declared name, `A×B`, `A+B`, `[A]`; in a parameter's type also an object
    variable `α`, instantiated at each use (§e). -/
inductive OExp
  | name (p : Pos) (n : String)
  | var (p : Pos) (n : String)
  | prod (a b : OExp)
  | sum (a b : OExp)
  | list (a : OExp)
  /-- `P(A)`, the finite power object `Obj.set` (`doc/set-type.zh.typ`); only a row's signature (`elemsRow`) has it
      until the surface reads `P(A)`. -/
  | set (a : OExp)
  /-- The non-empty list object in a primitive signature. -/
  | nonEmpty (a : OExp)
  /-- `Bag(A)`, the bag object `Obj.bag` (B&dM p.256); only a row's signature (`bagifyRow`) has it. -/
  | bag (a : OExp)
  /-- `⟨θ ↦ A⟩`: the object `A` once per element of the finite object `θ`, laid out as `Schema.objAt` lays a schema's
      columns; `θ` may be an object variable, whose elements are read at each use (F1). -/
  | each (p : Pos) (o a : OExp)
  /-- `G(B, …)`: the declared parametric object `G` (`obj G(X, …) = …`, `ObjDef.pf`) at the objects `args`. -/
  | app (p : Pos) (n : String) (args : List OExp)
  /-- `fix(G)`, `fix(G(B, …))`: the initial algebra of `G` at its last position, the object `OTy.fix`. -/
  | fix (p : Pos) (o : OExp)
  deriving Repr, Inhabited, BEq

/-- The builtin operators of §b. A constant (arity 0) may take its objects, `⊤(A,B)`; the others take relations.
    `arith k` is the qlean kernel's integral value verb `k` on pairs of numbers (`Alg.arith`): one constructor, so
    every verb is typed, lifted and run by one path; `prim s` the row `s` of `prims`. `inl`, `inr`, `mem` (`∋`) are
    `Tm` constructors; `map` runs as its row (`Op.row`), kept a constructor for `Calc.toTerm`'s reading as a relator. -/
inductive Op
  | id | zero | top | outl | outr | inl | inr | mem | leq | lt | succ | arith (k : UInt8)
  | alpha | prim (s : String)
  | lam | E | map
  /-- `hylo(c, S)`: an unfold by `c : A ⟶ G(A)` then a fold by `S : G(B) ⟶ B`, `μX : c G(X) S`; `fold` is a
      name programs define (Party), so the builtin is `hylo`. -/
  | hylo
  /-- `at(i)`, the element at position `i` from `0`; `i` a number literal, read by `Embed.atomOf`. -/
  | index (i : Nat)
  deriving Repr, BEq, Inhabited

/-- The builtin infix operators: `∩ ∪ − / \ ÷ ×`, one level with composition and the declared ones (`_⇒_`),
    left to right (§c). `÷` is symmetric division, the definition `R/S ∩ (S/R)°` (`Pre.symDiv`). -/
inductive Bin
  | meet | join | diff | rdiv | ldiv | symDiv | prod
  deriving Repr, BEq, Inhabited

def Bin.table : List (Char × Bin) :=
  [('∩', .meet), ('∪', .join), ('−', .diff), ('/', .rdiv), ('\\', .ldiv), ('÷', .symDiv), ('×', .prod)]

def Bin.sym (o : Bin) : String := ((Bin.table.find? (·.2 == o)).map (·.1.toString)).getD "?"

/-- A side of a literal's row: a word, a pair of sides, an array of sides, or a set of sides `{1,2}` (a value of
    `P(A)`, `doc/set-type.zh.typ` §S8), nested to any depth (§c). -/
inductive Tup
  | leaf (w : String)
  | pair (a b : Tup)
  | arr (ts : List Tup)
  | set (ts : List Tup)
  deriving Repr, Inhabited

/-- The same kind of side, whatever is inside: the elaborator compares the parts position by position. -/
def Tup.like : Tup → Tup → Bool
  | .leaf _, .leaf _ | .pair .., .pair .. | .arr _, .arr _ | .set _, .set _ => true
  | _, _ => false

/-- `t` as the parser reads it back: an array of two or more items juxtaposed, else bracketed; `item`: `t` stands
    next to others, so an array there is always bracketed. A set's elements are comma-separated items (`lSet`). -/
def Tup.render (item : Bool) : Tup → String
  | .leaf w => w
  | .pair a b => s!"({a.render false}, {b.render false})"
  | .arr ts => let s := " ".intercalate (ts.map (Tup.render true)); if item || ts.length < 2 then s!"[{s}]" else s
  | .set ts => "{" ++ ",".intercalate (ts.map (Tup.render true)) ++ "}"

def Tup.show (t : Tup) : String := t.render false

/-- The bytes `32…126` but `"` and `\`, which q writes as themselves inside a char's quotes. -/
def charPlain (c : Nat) : Bool := 32 ≤ c && c < 127 && c != 34 && c != 92

/-- The byte whose `charText` has the bytes `f`; none for any other text. -/
def charOf : List UInt8 → Option Int
  | [34, c, 34] => if charPlain c.toNat then some c.toNat else none
  | [34, 92, a, b, c, 34] =>
    if 48 ≤ a && a ≤ 51 && [b, c].all (fun d => 48 ≤ d && d ≤ 55) then
      some (64 * (a.toNat - 48) + 8 * (b.toNat - 48) + (c.toNat - 48))
    else none
  | _ => none

/-- The char word of a one-character string literal `"0"` (`.arr` of one `charText` word): as q reads it, a `char`
    where the literal's object is one, and the text `[C]` where the context fixes nothing else (`Elab.litTy`). -/
def Tup.char? : Tup → Option String
  | .arr [.leaf w] => if (charOf w.toUTF8.toList).isSome then some w else none
  | _ => none

/-- The words of the elements of the range `lo…hi`, ascending. -/
def rangeWords (lo hi : Int) : List String := (List.range (hi + 1 - lo).toNat).map fun k : Nat => toString (lo + k)

/-- A term of §c. `name` is a program's definition or parameter; `op` a builtin with its objects and arguments;
    `app` a program's operator applied. Composition is juxtaposition. -/
inductive Expr
  | name (p : Pos) (n : String)
  | op (p : Pos) (o : Op) (objs : List OExp) (args : List Expr)
  | app (p : Pos) (n : String) (args : List Expr)
  | comp (a b : Expr)
  | bin (p : Pos) (o : Bin) (a b : Expr)
  /-- `a n b`: the definition declared `_n_` (§c). -/
  | inf (p : Pos) (n : String) (a b : Expr)
  | conv (p : Pos) (a : Expr)
  | compl (p : Pos) (a : Expr)
  | pair (p : Pos) (a b : Expr)
  | junc (p : Pos) (a b : Expr)
  | fold (p : Pos) (right : Bool) (r : Expr)
  /-- A table; `ty` the declared type of the input whose `where` table it is (`Expand.bindIns`), which its objects
      are unified with as a typed definition's are. -/
  | lit (p : Pos) (ps : List (Tup × Tup)) (ty : Option (OExp × OExp) := none)
  /-- `col S "c"`: the column `c` of the schema `S`, `S ⟶ C` where `("c", C) ∈ S` (`Schema.col?`). -/
  | col (p : Pos) (s : OExp) (c : String)
  /-- `μX : φ` (`least`) or `νX : φ`: the least or the greatest `X` with `X = φ(X)`; the body reaches to the
      closing parenthesis or the end of the declaration. -/
  | fix (p : Pos) (least : Bool) (x : String) (body : Expr)
  /-- `body where x ≜ e`: the item `e` computed once, `x` in `body` its parameter (`Elab.callOf`). -/
  | whr (p : Pos) (x : String) (e body : Expr)
  /-- `⟨v ∈ V ↦ body⟩`: `body` at each element `w` of the object `V` (`v` the literal `{(∗,w)} : 1 ⟶ V`), the results
      nested pairs left to right. `V` may be an object variable: the elements are read at each use, where the call
      has solved it (`Elab.elabE`; F1). -/
  | each (p : Pos) (v : String) (o : OExp) (body : Expr)
  /-- `f⟪F₁, …⟫`, read by `#rel_compile` off `fam fun i => body` (`famTest` for a `test`): `body` at the key `i` of
      a family, `fibre F` in it the fibre of `F` at `i`. The mark says "family" where the old front end guessed it
      from the types (§e); the text front end writes none. -/
  | lift (p : Pos) (test : Bool) (body : Expr)
  /-- `fib F i` in a `lift` body: the family `F : I ⟶ A×B` read as its fibre `A ⟶ B` at the key. -/
  | fibre (p : Pos) (F : Expr)
  deriving Repr, Inhabited

/-- The position a term starts at. -/
def Expr.pos : Expr → Pos
  | .name p _ | .op p .. | .app p .. | .bin p .. | .inf p .. | .conv p _ | .compl p _ | .pair p .. | .junc p .. | .fold p ..
  | .lit p .. | .fix p .. | .col p .. | .each p .. | .lift p .. | .fibre p _ => p
  | .comp a _ | .whr _ _ _ a => a.pos

open Lean Elab Term in
/-- Each atom by its name, the name of its `QAtomicType` constructor (`f64`, `datetime`), read from the inductive's own
    constructor list: `obj F : f64` names an atom as Lean does, with no second spelling to keep in step. -/
def atomNames : List (Lean.Name × Rel.QAtomicType) := by_elab do
  let .inductInfo i ← getConstInfo ``Rel.QAtomicType | throwError "Rel.QAtomicType is no inductive type"
  let (n, t) := (Lean.mkConst ``Lean.Name, Lean.mkConst ``Rel.QAtomicType)
  Meta.mkListLit (Lean.mkApp2 (Lean.mkConst ``Prod [0, 0]) n t) (i.ctors.map fun c =>
    Lean.mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) n t (toExpr (Lean.Name.mkSimple c.getString!)) (Lean.mkConst c))

/-- The atom the counting rows (`length`, `succ`, the positions of `positions`, `asc`) run on. -/
def intAtoms : List QAtomicType := [.i64]
/-- The atoms a sum (`sum`, `sums`) runs at (`Lang.sumDen`): `i64` added exactly; a float atom added left to right
    (q's order) in `f64` and rounded once to the atom. -/
def sumAtoms : List QAtomicType := [.i64, .f32, .f64]
/-- The float atoms, whose verbs run on `f64` words: those `fval` reads. -/
def floatAtoms : List QAtomicType := [.f32, .f64]

/-- How a row runs on demand (§a, `Tm.dem`): `keys` always; `whole` its table made from its relations' whole tables
    (`GenK.ofRel`), so a closed `asc(P)` runs whole at a source with no universe; `arg` its relations run on the keys
    in demand (`dom`). A row of `whole` or `arg` given its relations needs keys exactly where one of them does.
    `bounds` is lazy on `Known` (both sides, or `pairs`) and never asks the elaborator for keys, so a row given its
    relation is closed (`cmpRelRow`, `GenK.cmp`). -/
inductive PrimDem | keys | whole | arg | bounds
  deriving Inhabited, BEq, DecidableEq, Repr

instance : Lean.ToExpr PrimDem where
  toExpr d := Lean.mkConst (match d with
    | .keys => ``PrimDem.keys | .whole => ``PrimDem.whole | .arg => ``PrimDem.arg | .bounds => ``PrimDem.bounds)
  toTypeExpr := Lean.mkConst ``PrimDem

/-- A builtin run on the keys in demand: `sym` as written (`written`), or the prelude's definition, the constant
    `prelude`, run as it (`Expand.useDef`), or neither: a converse only (`convTm`), or an `Op` of its own that
    `Calc.toTerm` reads over any allegory (`Op.row`); `sig` its relation parameters (each `X ⟶ Y` and its form:
    `some true` an order `Q : B ⟶ B` taken as its pair test `τ(Q)`, §a) and its type `A ⟶ B`, object variables
    (`ℕ` too: a declared number object is stored as `.long`, F6) instantiated by the elaborator; `conv` the row of
    its converse; `aop` its AOP reading (`Calc.builtins`) or why it has none; `mono`: it reads its parameters
    monotonically (§e's fixed points); `prelude` and `aop` named unchecked (`Test` and `Calc` check them). A row
    that is the fused form of a definition (§4) carries its text in `prelude`; `build` runs the row or the text by the
    `.prim` rule (no `q` → row; no universe → row; initial segment or `native` atom → `Prim.cut`; else `Pre.textAt`). -/
structure Prim where
  sym : String
  sig : List ((OExp × OExp) × Option Bool) × OExp × OExp
  conv : Option String := none
  written : Bool := true
  prelude : Option Lean.Name := none
  aop : Except String Lean.Name := .error "it is not written"
  mono : Bool := true
  /-- Whether it runs on demand (`Tm.dem`, `PrimDem`). -/
  dem : PrimDem := .keys
  /-- Its number object variables, each with the atoms it runs at (`length`'s `ℕ` at `intAtoms`, `sum`'s and `sums`'s
      values at `sumAtoms`, a unary float verb's at `floatAtoms`): an object of any other atom is refused as `succ`
      refuses one (`Elab.numObj`), never left to fail inside its definition. -/
  num : List (String × List QAtomicType) := []
  /-- The atoms of its `num` variables at which it has no definition and runs as itself (`sum`'s `floatAtoms`: it
      rounds once, which no fold of `plus` does); a theorem's hypothesis about its definition reads this field. -/
  native : List QAtomicType := []
  /-- At a product of objects its `num` variable stands for, it computes on each factor (`sumAt`, q's `sum` of a list
      of tuples): each factor is checked as its `num` object, and the row runs as itself, never its definition. -/
  pointwise : Bool := false
  /-- Its object variables whose canon order it reads as their value order (`sums`'s positions): each must be an
      object of an atom stored as an integer (`QAtomicType.intOrd`), refused by name elsewhere (`Elab.build`). -/
  ord : List String := []
  /-- Its meaning commutes with keying (`Prim.KeyLifts`): given families over `I`, it runs once on them keyed at the
      objects `I×v` (`Elab.appliedRowL`). Set only beside a proof: `Prim.keyLifts_ok` lists every row that sets it. -/
  keyLift : Bool := false
  /-- Its target array is strictly ascending (`Obj.lt`) wherever it relates, as `lamDen`'s is: `setify` after it only
      re-reads the array as the set (`lamDen_setify`, `Pre.lamList?`). Set only beside a proof: `Prim.sorted_ok` lists every row that sets it. -/
  sorted : Bool := false
  /-- Its nullary relation is simple and entire at its signature (`Prim.mapAt_den`). -/
  map : Bool := false
  /-- Its converse is itself at its first relation's converse (`star(R)° = star(R°)`, `kstar_recip`): `convTm` writes
      `(r x)°` as `r x°`, which runs from the side its context knows. Set only beside a proof: `Prim.convArg_ok`. -/
  convArg : Bool := false
  deriving Inhabited

/-- The programs a row's prelude constant (`Prim.prelude`) lives in: the `rel_module` `Rel.Prelude` (`#rel_compile prelude`). -/
def preludeRoots : List Lean.Name := [`Rel.Prelude.prelude]

/-- Whether `c` is the definition of the row `x` (`x.prelude`). -/
def Prim.isDef (x : Prim) (c : Lean.Name) : Bool := x.prelude.any (· == c)

def consRow : Prim :=
  { sym := "cons", sig := ([], .prod (.var {} "B") (.list (.var {} "B")), .list (.var {} "B")),
    conv := "uncons", aop := .ok `Freyd.Alg.RelSet.ListRel.cons }

-- `F(R)` is written as its `Op`, which `Calc.toTerm` reads as a relator
def mapRow : Prim :=
  { sym := "L", sig := ([((.var {} "A", .var {} "B"), some false)], .list (.var {} "A"), .list (.var {} "B")),
    written := false }
-- `length = ⦇[0, π₁ succ]⦈`, `sum = ⦇[0, plus]⦈` (§4, `prelude`): each step kept in the object, as `succ`,
-- `plus` keep theirs
def lengthRow : Prim :=
  { sym := "length", num := [("ℕ", intAtoms)], sig := ([], .list (.var {} "E"), .var {} "ℕ"),
    prelude := `Rel.Prelude.prelude.length,
    aop := .ok `Freyd.Alg.RelSet.ListRel.length }
def sumRow : Prim :=
  { sym := "sum", num := [("ℕ", sumAtoms)], native := floatAtoms, pointwise := true, sig := ([], .list (.var {} "ℕ"), .var {} "ℕ"),
    prelude := `Rel.Prelude.prelude.sum,
    aop := .ok `Freyd.Alg.RelSet.ListRel.sum }
/-- `asc(P)`: q's `asc` of the set `dom P`, `j ↦` its `j`-th smallest element in `Obj.lt` order; not `mono`: a
    larger `P` renumbers. Its definition `(dom(P) Λ(> dom(P)) length)°` is `Tm.ascDef`, proved equal to the row's
    meaning where `dom P` has a sorted list (`Tm.ascDef_den`). -/
def ascRow : Prim :=
  { sym := "asc", num := [("ℕ", intAtoms)], sig := ([((.var {} "B", .var {} "B"), some false)], .var {} "ℕ", .var {} "B"),
    mono := false, aop := .error "AOP declares no numbering of a set by its order", dem := .whole, written := false }
/-- `iasc(c)`: q's `iasc` of a column `c : I ⟶ B`, `j ↦` the position of the `j`-th pair `(c i, i)` in `Obj.lt` order,
    ties by position (`iascDen`), the prelude's `iasc` (`Rel.Prelude.iasc_asc`); not `mono`: a larger `c` renumbers. -/
def iascRow : Prim :=
  { sym := "iasc", num := [("ℕ", intAtoms)], sig := ([((.var {} "I", .var {} "B"), some false)], .var {} "ℕ", .var {} "I"),
    mono := false, prelude := `Rel.Prelude.prelude.iasc, aop := .error "AOP declares no grade of a column", dem := .whole }
/-- `distinct(x) ≜ firstOcc(x) x` (`Rel.Programs.FrameGroupCalc`) on a column `x : ℕ ⟶ B`: the value at each first
    position, numbered in position order (`distinctDen`), which is the text's meaning by `Prim.den_distinctRow_body`; not `mono`: a larger `x`
    renumbers. -/
def distinctRow : Prim :=
  { sym := "distinct", num := [("ℕ", intAtoms)], sig := ([((.var {} "ℕ", .var {} "B"), some false)], .var {} "ℕ", .var {} "B"),
    mono := false, prelude := `Rel.Programs.FrameGroupCalc.prog.distinct,
    aop := .error "AOP declares no numbering of first occurrences", dem := .whole }
/-- `lastBy(c, v) ≜ ⟨distinct(c), agg(distinct(c) c°, last v)⟩` (`Rel.Programs.FrameGroupCalc`), q's `last v by c`: each
    group of `c` numbered by first occurrence, its key beside `v` at its last position (`lastByDen`). -/
def lastByRow : Prim :=
  { sym := "lastBy", num := [("ℕ", intAtoms)],
    sig := ([((.var {} "ℕ", .var {} "C"), some false), ((.var {} "ℕ", .var {} "D"), some false)], .var {} "ℕ",
      .prod (.var {} "C") (.var {} "D")),
    mono := false, prelude := `Rel.Programs.FrameGroupCalc.prog.lastBy,
    aop := .error "AOP declares no grouping by first occurrence", dem := .whole }
/-- `sumBy(c, v) ≜ ⟨distinct(c), agg(distinct(c) c°, L(v) sum)⟩` (`Rel.Programs.FrameGroupCalc`), q's `sum v by c`: each
    group's key beside the sum of `v` over its positions ascending (`sumByDen`); a group whose sum has no value drops. -/
def sumByRow : Prim :=
  { sym := "sumBy", num := [("ℕ", intAtoms)],
    sig := ([((.var {} "ℕ", .var {} "C"), some false), ((.var {} "ℕ", .var {} "D"), some false)], .var {} "ℕ",
      .prod (.var {} "C") (.var {} "D")),
    mono := false, prelude := `Rel.Programs.FrameGroupCalc.prog.sumBy,
    aop := .error "AOP declares no grouping by first occurrence", dem := .whole }
/-- `groups(c) ≜ ⟨distinct(c), agg(distinct(c) c°, 𝟙)⟩` (`Rel.Programs.FrameGroupCalc`), q's `group c`: each group of `c`
numbered by first occurrence, its key beside the list of its positions ascending (`groupsDen`). `aggregateCol(c, f)` is
`groups(c) ⟨π₁, π₂ f⟩`, so `f` reads each group's cell, never the groups expanded to rows. -/
def groupsRow : Prim :=
  { sym := "groups", num := [("ℕ", intAtoms)],
    sig := ([((.var {} "ℕ", .var {} "C"), some false)], .var {} "ℕ", .prod (.var {} "C") (.list (.var {} "ℕ"))),
    mono := false, prelude := `Rel.Programs.FrameGroupCalc.prog.groups,
    aop := .error "AOP declares no grouping by first occurrence", dem := .whole }
/-- `Rᴵ`: the family `R : I ⟶ A×B` as one relation `I×A ⟶ B`, the fused form of its definition
    `⟨π₁R,π₂⟩dom(π₁π₁ ∩ π₂)π₁π₂` (`prelude`), `R` run on the keys in demand (`Tab.flat`). -/
def flatRow : Prim :=
  { sym := "flat", sig := ([((.var {} "I", .prod (.var {} "A") (.var {} "B")), some false)],
      .prod (.var {} "I") (.var {} "A"), .var {} "B"),
    prelude := `Rel.Prelude.prelude.flat, written := false,
    aop := .error "AOP declares no family read as one relation of the key and the source" }
/-- `⦇e,S⦈` given a family (§e): `e : I ⟶ V×V`, `S : (I×V)×E ⟶ I×V` as one relation `I×[E] ⟶ V`, the fused form
    of its definition `(π₁π₁° ∩ π₂⦇ran⟨𝟙,eπ₂⟩, S ∩ π₁π₁π₁°⦈)π₂` (`prelude`), one fold per (key, array) in demand
    (`GenK.foldI`). -/
def foldIRow : Prim :=
  { sym := "foldI", sig := ([((.var {} "I", .prod (.var {} "V") (.var {} "V")), some false),
      ((.prod (.prod (.var {} "I") (.var {} "V")) (.var {} "E"), .prod (.var {} "I") (.var {} "V")), some false)],
      .prod (.var {} "I") (.list (.var {} "E")), .var {} "V"),
    prelude := `Rel.Prelude.prelude.foldI, written := false,
    aop := .error "AOP declares no fold of a family read as one relation of the key and the list" }
/-- `star(R) ≜ μX : 𝟙 ∪ R X`, the prelude's, run as its fused form `Tab.star` (semi-naive, on the keys in demand, so
    also on an object with no universe, where the closed `μ` cannot run). -/
def starRow : Prim :=
  { sym := "star", sig := ([((.var {} "B", .var {} "B"), some false)], .var {} "B", .var {} "B"),
    prelude := `Rel.Prelude.prelude.star, keyLift := true, convArg := true }
/-- `dom(R) = 𝟙 ∩ R R°`, the fused form of its definition `⟨𝟙,R⟩π₁` (`prelude`), `R` run on the keys in demand
    (`GenK.dom`); `B` named by its parameter only (`Prim.objs`). -/
def domRow : Prim :=
  { sym := "dom", sig := ([((.var {} "A", .var {} "B"), some false)], .var {} "A", .var {} "A"), conv := "dom",
    prelude := `Rel.Prelude.prelude.dom, written := false, dem := .arg, aop := .error "a row of the allegory, not of AOP's catalogue",
    keyLift := true }
/-- `pull(f, Q) = dom(f Q)`, q's adjunction pull (用途 1), the fused form of its definition (`prelude`): `f` run on
    the keys in demand, `Q` on `f`'s values (`GenK.pull`), a membership bitmap where they are longs (`Tab.pull`). -/
def pullRow : Prim :=
  { sym := "pull", sig := ([((.var {} "A", .var {} "B"), some false), ((.var {} "B", .var {} "B"), some false)],
      .var {} "A", .var {} "A"),
    prelude := `Rel.Prelude.prelude.pull, written := false, dem := .arg,
    aop := .error "a row of the allegory, not of AOP's catalogue" }
/-- `ran(R) = 𝟙 ∩ R° R`, the fused form of its definition `dom(R°)` (`prelude`), one column sorted where the
    definition sorts two (`GenK.ran`); `A` named by its parameter only (`Prim.objs`). -/
def ranRow : Prim :=
  { sym := "ran", sig := ([((.var {} "A", .var {} "B"), none)], .var {} "B", .var {} "B"), conv := "ran",
    prelude := `Rel.Prelude.prelude.ran, written := false, dem := .arg, aop := .error "a row of the allegory, not of AOP's catalogue",
    keyLift := true }
/-- `elems : P(B) ⟶ [B]`, a set to its ascending array (`doc/set-type.zh.typ` §4, `elemsDen`): a set is stored as
    that array, so the row reads the same columns at `[B]` (`Tab.elems`), no kernel. Its converse is lazy; the set of
    any array is `setify`. -/
def elemsRow : Prim :=
  { sym := "elems", sig := ([], .set (.var {} "B"), .list (.var {} "B")),
    aop := .error "AOP's power object is no list: it declares no array of a set's members" }
/-- `setify ≜ Λ(∋) : [B] ⟶ P(B)`, a list to the set of its members (`rowDens`: `lamDen memDen ≫ elemsDen°`). -/
def setifyRow : Prim :=
  { sym := "setify", sig := ([], .list (.var {} "B"), .set (.var {} "B")),
    prelude := `Rel.Prelude.prelude.setify, aop := .ok `Freyd.Alg.RelSet.ListRel.setify }
/-- `toList : L⁺(B) ⟶ [B]` reads the same columns as an array. -/
def toListRow : Prim :=
  { sym := "toList", sig := ([], .nonEmpty (.var {} "B"), .list (.var {} "B")), conv := "toNonEmpty" }

/-- `toNonEmpty : [B] ⟶ L⁺(B)` keeps the non-empty arrays. -/
def toNonEmptyRow : Prim :=
  { sym := "toNonEmpty", sig := ([], .list (.var {} "B"), .nonEmpty (.var {} "B")), conv := "toList" }

/-- `bagify : [B] ⟶ Bag(B)` (B&dM p.256), a list to the bag of its members: a bag is stored as its list ascending by
    key, so the row sorts each cell as `setify` does, keeping equal members (`Tab.bagify`). No converse row: `bagify°` is every order. -/
def bagifyRow : Prim :=
  { sym := "bagify", sig := ([], .list (.var {} "B"), .bag (.var {} "B")), aop := .ok `Freyd.Alg.RelSet.Tardy.bagify }

/-- The initial-algebra constructor at the non-empty list object. -/
def alphaNonEmpty : Prim :=
  let b := OExp.var {} "B"
  { sym := "α", sig := ([], .sum b (.prod b (.nonEmpty b)), .nonEmpty b), conv := "α°", map := true }

/-- The converse of the non-empty list constructor. -/
def alphaNonEmptyConv : Prim :=
  let b := OExp.var {} "B"
  { sym := "α°", sig := ([], .nonEmpty b, .sum b (.prod b (.nonEmpty b))), conv := "α", written := false }

/-- `[] : A ⟶ [B]`, every source to the empty list, the fused form of its definition `Λ(𝟘)` (`prelude`), a
    constant column (`GenK.nil`). -/
def nilRow : Prim :=
  { sym := "nil", sig := ([], .var {} "A", .list (.var {} "B")),
    prelude := `Rel.Prelude.prelude.nil, written := false, aop := .error "a row of the allegory, not of AOP's catalogue" }
/-- `est(Q) ≜ ∋ − (⟨∋,∋⟩(𝟙 − cor(Q ∪ 𝟙))π₁)` (`Tm.estDef`, division-free) given `Q` as its pair test
    (`Tab.est`): the row runs it fused. -/
def estRow : Prim :=
  { sym := "est", sig := ([((.var {} "B", .var {} "B"), some true)], .list (.var {} "B"), .var {} "B"),
    prelude := `Rel.Prelude.prelude.est,
    written := false, aop := .error "a row of the allegory, not of AOP's catalogue" }
/-- `front(Q) ≜ Λ(∋ − ∋ (Q − Q°))` given `Q` as its pair test (`Tab.front`); not `mono`: a larger `Q` drops
    more elements. -/
def frontRow : Prim :=
  { sym := "front", sig := ([((.var {} "B", .var {} "B"), some true)], .list (.var {} "B"), .list (.var {} "B")),
    prelude := `Rel.Prelude.prelude.front, written := false, mono := false,
    aop := .error "a row of the allegory, not of AOP's catalogue" }
/-- The value verb `s` of `arithOps`, `N×N ⟶ N` on a number atom, no universe inside (§3.5): `build` cuts it to a
    bounded object's universe `U` as `(U×U) s U` (`Tm.cut2`), so it is never written. -/
def arithRow (s : String) : Prim :=
  { sym := s, sig := ([], .prod (.var {} "N") (.var {} "N"), .var {} "N"), num := [("N", intAtoms ++ floatAtoms)],
    written := false, aop := .error "AOP declares no arithmetic on atoms" }
/-- `succ : N ⟶ N` on `i64`, no universe inside: cut to `U` as `U succ U` (`Tm.cut1`). -/
def succRow : Prim :=
  { sym := "succ", sig := ([], .var {} "N", .var {} "N"), num := [("N", intAtoms)], written := false,
    aop := .error "AOP declares no successor on atoms" }
/-- `mix : N ⟶ N` on `i64`: each counter to splitmix64's output there (`Op.mixWord`), the random source of the
    frame library (dataframe F8); a pure hash, so a program reading it is a relation like any other. -/
def mixRow : Prim :=
  { sym := "mix", sig := ([], .var {} "N", .var {} "N"), num := [("N", [.i64])],
    aop := .error "AOP declares no hash on atoms" }
/-- `at : [B]×ν ⟶ B`, q's index `xs[k]` on `i64`: the pair `(xs, k)` to the element at a nonneg `k` below the length (`atOn`).
    Not written: the surface `at(k)` (op table `.index k`) elaborates to `⟨𝟙, ⊤ {k}⟩ at` (`indexAt`). -/
def indexRow : Prim :=
  { sym := "at", sig := ([], .prod (.list (.var {} "B")) (.var {} "N"), .var {} "B"), num := [("N", [.i64])],
    written := false, aop := .error "AOP declares no indexing of a list by a number" }
/-- `splitAt : [B]×ν ⟶ [B]×[B]` (`r`: `rsplitAt`, counted from the end), the pair `(xs, k)` to the split of `xs`
    whose first (last) part has length `k` (`splitOn`): two pointers a cell, where `cat°` expands every split. Not
    written: the prelude's `split(n)`, `rsplit(n)` are `⟨𝟙, ⊤ n⟩` then this row (`split_eq`, `rsplit_eq`). -/
def splitRow (r : Bool) : Prim :=
  { sym := if r then "rsplitAt" else "splitAt",
    sig := ([], .prod (.list (.var {} "B")) (.var {} "N"), .prod (.list (.var {} "B")) (.list (.var {} "B"))),
    num := [("N", [.i64])], written := false, aop := .error "AOP declares no split of a list at a count" }
/-- The order test `s` of `cmpOps`, the coreflexive `N×N ⟶ N×N` on the pairs in order, no universe inside. -/
def cmpRow (s : String) : Prim :=
  { sym := s, sig := ([], .prod (.var {} "N") (.var {} "N"), .prod (.var {} "N") (.var {} "N")), written := false,
    num := [("N", (atomNames.map (·.2)).filter (·.ordNum.isSome))], native := floatAtoms,
    prelude := some (.str `Rel.Prelude.prelude s), aop := .error "AOP declares no order on atoms" }
/-- `x $ F`: each value of `x : A ⟶ N` to the same number at `F`'s atom (`QAtomicType.embed`, typed base S6), written
    as its own infix form, which names the target object. Named so that its law reads it as `mixRow`'s. -/
def castRow : Prim :=
  { sym := "$", sig := ([], .var {} "N", .var {} "F"), written := false,
    aop := .error "AOP declares no change of a number's representation" }
/-- `ymd`: a text `[C]` to the day it spells (`Db.Csv.ymd`: `yyyy.mm.dd` or `yyyy-mm-dd`) at a date object `D`; no row
    where it spells none (`Tab.ymd`). Named so that its law (`Prim.den_ymdRow_on`) reads it. -/
def ymdRow : Prim :=
  { sym := "ymd", num := [("C", [.char]), ("D", [.date])], sig := ([], .list (.var {} "C"), .var {} "D"),
    aop := .error "AOP declares no reading of a text as a day" }
/-- `sums(x)`: q's `sums` per key, `x : κ×ν ⟶ γ`, the key the source's first component; the fused form of
    `agg(dom(x) (𝟙 × ≥) dom(x), F(x) ⦇[0, plus]⦈)` (`rowDens`). Not `mono`: a larger `x` changes the sums. Its
    definition is, as `asc`'s, no text `build` runs. The positions `P` and the values `V` are two objects: only
    `V` is summed, so only `V` is a number object (`num`); `P` is only ordered (`ord`) -/
def sumsRow : Prim :=
  { sym := "sums", num := [("V", sumAtoms)], ord := ["P"],
    sig := ([((.prod (.var {} "K") (.var {} "P"), .var {} "V"), some false)], .prod (.var {} "K") (.var {} "P"),
      .var {} "V"),
    mono := false, aop := .error "AOP declares no prefix sums per key", dem := .whole }
/-- `sqrt`, `neg`, …, `xexp` (`floatOps`): a relation `F ⟶ D` (`F×F ⟶ D` where its `Op` `o` reads two operands) from a
    float object `F` to an object `D` of the row's answer atom `u`, one row per name `s`. -/
def floatRow (s : String) (o : Rel.Kernel.Op) (u : QAtomicType) : Prim :=
  { sym := s, sig := ([], if o.readsAcc then .prod (.var {} "F") (.var {} "F") else .var {} "F", .var {} "D"),
    num := [("F", floatAtoms), ("D", [u])], aop := .error "AOP declares no floating-point function" }
/-- The prelude row name of the constant `c`, when `c` is a prelude's (`preludeRoots`). -/
def preludeName? : Lean.Name → Option String
  | .str r s => if preludeRoots.contains r then some s else none
  | _ => none
-- the row's fused atoms, `num` minus `native`, are the integer-stored ones (`Tm.lt_row_den`'s hypothesis)
#guard (atomNames.map (·.2)).all fun t => (t.ordNum.isSome && !floatAtoms.contains t) == t.intOrd
/-- `≤`, `<` on a universe `U : N ⟶ N`, the row `cmpRow` given `U` as `⟨dom U, ⊤(dom U)⟩ cmpRow π₂`
    (`Tm.cmpDef`), run fused by `GenK.cmpRel`: closed, or on the pairs a meet hands it. Its symbol is the surface one,
    distinct from the test row's `lt`/`le`. -/
def cmpRelRow (strict : Bool) : Prim :=
  { sym := ordSym strict, sig := ([((.var {} "N", .var {} "N"), some false)], .var {} "N", .var {} "N"),
    written := false, dem := .bounds, aop := .error "AOP declares no order on atoms" }

/-- Every builtin run on the keys in demand: adding one is adding its row. -/
def prims : List Prim :=
  [{ sym := "τ", sig := ([], .var {} "A", .list (.var {} "A")),
     prelude := `Rel.Prelude.prelude.τ, aop := .ok `Freyd.Alg.singletonMap, sorted := true }, consRow, mapRow,
   -- `filter(p)`, `takewhile(p)` given one relation run as their mask forms (`rep_filterC`, `rep_takewhileC`, `elems_test`);
   -- not `mono`: a larger `p` keeps more elements, a different list, not a superset of pairs (`rowDens`)
   { sym := "filter", sig := ([((.var {} "B", .var {} "B"), some false)], .list (.var {} "B"), .list (.var {} "B")),
     mono := false, prelude := `Rel.Prelude.prelude.filter },
   { sym := "takewhile",
     sig := ([((.var {} "B", .var {} "B"), some false)], .list (.var {} "B"), .list (.var {} "B")),
     mono := false, prelude := `Rel.Prelude.prelude.takewhile },
   { sym := "thinL", sig := ([((.var {} "B", .var {} "B"), some true)], .list (.var {} "B"), .list (.var {} "B")),
     mono := false, prelude := `Rel.Prelude.prelude.thinL, aop := .ok `Freyd.Alg.RelSet.ListRel.thinL },
   { sym := "merge",
     sig := ([((.var {} "B", .var {} "B"), some true)], .prod (.list (.var {} "B")) (.list (.var {} "B")),
       .list (.var {} "B")),
     mono := false, prelude := `Rel.Prelude.prelude.merge, aop := .ok `Freyd.Alg.RelSet.ListRel.merge },
   { sym := "loop",
     sig := ([((.prod (.var {} "X") (.var {} "Y"), .var {} "X"), some false)],
       .prod (.var {} "X") (.list (.var {} "Y")), .var {} "X"),
     prelude := `Rel.Prelude.prelude.loop, aop := .error "AOP declares no iteration to a fixed point from the left" },
   { sym := "uncons", sig := ([], .list (.var {} "B"), .prod (.var {} "B") (.list (.var {} "B"))),
     conv := "cons", written := false },
   lengthRow, sumRow,
   { sym := "inits", sig := ([], .list (.var {} "B"), .list (.list (.var {} "B"))),
     prelude := `Rel.Prelude.prelude.inits, aop := .ok `Freyd.Alg.RelSet.ListRel.initsR },
   -- the prelude's folds run as their slice forms (`rep_tailsC`, `rep_prefixC`, `rep_suffixC`, `rep_concatC`)
   { sym := "tails", sig := ([], .list (.var {} "B"), .list (.list (.var {} "B"))),
     prelude := `Rel.Prelude.prelude.tails },
   { sym := "prefix", sig := ([], .list (.var {} "B"), .list (.var {} "B")),
     prelude := `Rel.Prelude.prelude.prefix },
   { sym := "suffix", sig := ([], .list (.var {} "B"), .list (.var {} "B")),
     prelude := `Rel.Prelude.prelude.suffix },
   { sym := "concat", sig := ([], .list (.list (.var {} "B")), .list (.var {} "B")),
     prelude := `Rel.Prelude.prelude.concat },
   { sym := "cat", sig := ([], .prod (.list (.var {} "B")) (.list (.var {} "B")), .list (.var {} "B")),
     prelude := `Rel.Prelude.prelude.cat, conv := "uncat", aop := .ok `Freyd.Alg.RelSet.ListRel.cat },
   { sym := "uncat", sig := ([], .list (.var {} "B"), .prod (.list (.var {} "B")) (.list (.var {} "B"))),
     conv := "cat", written := false },
   { sym := "zip", sig := ([], .prod (.list (.var {} "A")) (.list (.var {} "B")),
       .list (.prod (.var {} "A") (.var {} "B"))),
     aop := .ok `Freyd.Alg.RelSet.Pointfree.zip },
   { sym := "snoc", sig := ([], .prod (.list (.var {} "B")) (.var {} "B"), .list (.var {} "B")), conv := "unsnoc",
     prelude := `Rel.Prelude.prelude.snoc,
     aop := .error "AOP's `snoc` is on snoc lists (`SL.snoc`), not on the cons lists `[α]` reads as" },
   { sym := "unsnoc", sig := ([], .list (.var {} "B"), .prod (.list (.var {} "B")) (.var {} "B")),
     conv := "snoc", written := false },
   setifyRow,
   -- `positions(p)`: dataframe §3.1's `where(dom(xs ≫ p))`, named so because `where` is a keyword (§c). Its `dfn` is
   -- `(𝟙 − dom(s (𝟙 − dom(length)))) Λ(s length)`, `s` the prefixes ending just before a passing element: their lengths
   -- are the positions, `Λ` lists them ascending; the guard keeps `xs` only where every length is in `ℕ`'s universe,
   -- so at an initial segment the text is the row cut to it (`Prim.cut`), where `ℕ` has no universe a text still runs
   { sym := "positions", num := [("ℕ", intAtoms)],
     sig := ([((.var {} "B", .var {} "B"), some false)], .list (.var {} "B"), .list (.var {} "ℕ")),
     prelude := `Rel.Prelude.prelude.positions,
     mono := false, aop := .error "AOP declares no positions of the elements of a list that pass a test" },
   ascRow, iascRow, distinctRow, lastByRow, sumByRow, groupsRow,
   sumsRow,
   flatRow,
   castRow, ymdRow,
   foldIRow, starRow, domRow, pullRow, ranRow, nilRow, estRow, frontRow, elemsRow,
   toListRow, toNonEmptyRow, bagifyRow, alphaNonEmpty, alphaNonEmptyConv] ++
  -- `sqrt`, `neg`, …, `xexp`: each a relation `F ⟶ D` (`F×F ⟶ D` where its `Op` reads two operands) from a float
  -- object `F` (`num` its float atoms) to an object `D` of the row's answer atom (`floatOps`), one row per name
  floatOps.map (fun (s, o, u) => floatRow s o u) ++
  -- the value verbs (`arithOps`), `succ`, the order tests `lt` `le` (`cmpOps`): rows on atoms, no universe inside;
  -- `build` writes each, cut to a bounded object's universe `U` as `⟨π₁U, π₂U⟩ row U` (§3.5), so none is written
  arithOps.map (arithRow ·.1) ++ [succRow, mixRow, indexRow, splitRow false, splitRow true] ++ cmpOps.map (cmpRow ·.1) ++ cmpOps.map (cmpRelRow ·.2)

def Prim.find?(s : String) : Option Prim := prims.find? (·.sym == s)

/-- The one table of builtins: symbol and arity. A program may not define or take as a parameter a name
    in it (§c). -/
def Op.table : List (String × Op × Nat) :=
  [("𝟙", .id, 0), ("𝟘", .zero, 0), ("⊤", .top, 0), ("π₁", .outl, 0),
   ("π₂", .outr, 0), ("inl", .inl, 0), ("inr", .inr, 0), ("∋", .mem, 0), ("≤", .leq, 0), ("<", .lt, 0), ("succ", .succ, 0),
   ("plus", .arith Rel.Kernel.Ew.add, 0), ("times", .arith Rel.Kernel.Ew.mul, 0),
   ("minus", .arith Rel.Kernel.Ew.sub, 0), ("div", .arith Rel.Kernel.Ew.idiv, 0),
   ("mod", .arith Rel.Kernel.Ew.imod, 0), ("max", .arith Rel.Kernel.Ew.greater, 0),
   ("min", .arith Rel.Kernel.Ew.lesser, 0),
   -- q's `%` by its word and its glyph; `Op.sym` prints the first
   ("divide", .arith Rel.Kernel.Ew.divide, 0), ("%", .arith Rel.Kernel.Ew.divide, 0), ("α", .alpha, 0),
   -- `Λ(R) ≜ (𝟙÷∋)E(R)` (Elab.singletonImage); `E(R) ≜ (∋R)÷∋`.
   ("Λ", .lam, 1), ("E", .E, 1),
   ("L", .map, 1),
   ("hylo", .hylo, 2),
   ("at", .index 0, 0)] ++
  -- The surface α still uses its dedicated operator.
  (prims.filter fun r => r.written && r.prelude.isNone && r.sym != alphaNonEmpty.sym).map fun r => (r.sym, .prim r.sym, r.sig.1.length)

-- `at(i)` prints with its position, which no table row holds
def Op.sym : Op → String
  | .index i => s!"at({i})"
  | .prim s => s
  | o => ((Op.table.find? (·.2.1 == o)).map (·.1)).getD "?"

/-- Each name of `σ` replaced by its term: a `where` item put in place in its body (§c). -/
partial def Expr.subst (σ : List (String × Expr)) : Expr → Expr
  | .name p n => (σ.lookup n).getD (.name p n)
  | .op p o os as => .op p o os (as.map (·.subst σ))
  | .app p n as => .app p n (as.map (·.subst σ))
  | .comp a b => .comp (a.subst σ) (b.subst σ)
  | .bin p o a b => .bin p o (a.subst σ) (b.subst σ)
  | .inf p n a b => .inf p n (a.subst σ) (b.subst σ)
  | .conv p a => .conv p (a.subst σ)
  | .compl p a => .compl p (a.subst σ)
  | .pair p a b => .pair p (a.subst σ) (b.subst σ)
  | .junc p a b => .junc p (a.subst σ) (b.subst σ)
  | .fold p d r => .fold p d (r.subst σ)
  | .lit p ps ty => .lit p ps ty
  | .col p s c => .col p s c
  -- `x` is bound in the body, so an outer `x` is not replaced there
  | .fix p l x b => .fix p l x (b.subst (σ.filter (·.1 != x)))
  | .whr p x e b => .whr p x (e.subst σ) (b.subst (σ.filter (·.1 != x)))
  | .each p v o b => .each p v o (b.subst (σ.filter (·.1 != v)))
  | .lift p t b => .lift p t (b.subst σ)
  | .fibre p F => .fibre p (F.subst σ)

/-- Every name `e` mentions, bound or free, operators applied included: a variable not among them captures nothing
    in `e`. -/
partial def Expr.names : Expr → List String
  | .name _ n => [n]
  | .op _ _ _ as => as.flatMap (·.names)
  | .app _ n as => n :: as.flatMap (·.names)
  | .comp a b | .bin _ _ a b | .pair _ a b | .junc _ a b => a.names ++ b.names
  | .fold _ _ r => r.names
  | .inf _ n a b => n :: (a.names ++ b.names)
  | .conv _ a | .compl _ a => a.names
  | .lit .. | .col .. => []
  | .fix _ _ x b => x :: b.names
  | .whr _ x e b => x :: (e.names ++ b.names)
  | .each _ v _ b => v :: b.names
  | .lift _ _ b | .fibre _ b => b.names

/-- The factors of a composition, in order: composition is associative, so its grouping says nothing. -/
def Expr.factors : Expr → List Expr
  | .comp a b => a.factors ++ b.factors
  | e => [e]

/-- `σ` extended so that `pat`, each variable of `vs` read as the term `σ` binds it to, is `e`: positions and the
    grouping of compositions ignored, each other name read by `head` (its constant, so that a spelling decides nothing).
    A pattern is a name, a builtin with no objects, an application, a composition or a converse; `none` when no
    binding makes `pat` and `e` one term. -/
partial def Expr.match? (head : String → String) (vs : List String) (σ : List (String × Expr)) (pat e : Expr) :
    Option (List (String × Expr)) :=
  let all (σ : List (String × Expr)) (ps es : List Expr) :=
    if ps.length == es.length then (ps.zip es).foldlM (fun σ (p, e) => p.match? head vs σ e) σ else none
  match pat, e with
  | .name _ x, _ =>
    if vs.contains x then match σ.lookup x with
      | some b => (b.match? head [] [] e).map fun _ => σ
      | none => some ((x, e) :: σ)
    else match e with
      | .name _ y => if head x == head y then some σ else none
      | _ => none
  | .comp .., _ | _, .comp .. => all σ pat.factors e.factors
  | .op _ o [] as, .op _ o' [] bs => if o == o' then all σ as bs else none
  | .app _ n as, .app _ m bs => if head n == head m then all σ as bs else none
  | .conv _ a, .conv _ b => a.match? head vs σ b
  | _, _ => none

/-- Whether `e` compares by an order, `<`, `≤`, `asc` or the prelude's `>`, `≥`: at `sym` such a term reads the
    program's dictionary (`Elab.symOrd`), so a definition of one mentions it where it is declared (`Expand.walk`). -/
partial def Expr.ordered : Expr → Bool
  | .name _ n => n == ">" || n == "≥"
  | .op _ o _ as => (match o with | .lt | .leq | .prim "asc" => true | _ => false) || as.any (·.ordered)
  | .app _ n as => n == ">" || n == "≥" || n == ascRow.sym || n == iascRow.sym || as.any (·.ordered)
  | .comp a b | .bin _ _ a b | .pair _ a b | .junc _ a b | .inf _ _ a b => a.ordered || b.ordered
  | .fold _ _ r => r.ordered
  | .conv _ a | .compl _ a => a.ordered
  | .lit .. | .col .. => false
  | .fix _ _ _ b | .lift _ _ b | .fibre _ b => b.ordered
  | .whr _ _ e b => e.ordered || b.ordered
  | .each _ _ _ b => b.ordered

/-- A body: a relation, or a test `e ⊑ f` (§e). -/
inductive Body
  | rel (e : Expr)
  | test (e f : Expr)
  deriving Repr, Inhabited

/-- A parameter and its declared type `S : A ⟶ B`, its objects possibly object variables (§e). Every parameter of
    a run program declares one (`none` is a parse that `run` refuses, naming the inferred type); a family given
    to it is lifted (§e). -/
structure Param where
  name : String
  ty : Option (OExp × OExp)
  deriving Repr, Inhabited

open Lean in deriving instance ToExpr for Rel.QAtomicType

/-- An object declaration's right side: named elements, a signed number range `lo ≤ hi`, or a derived object. -/
inductive ObjDef
  | elems (ws : List String)
  /-- Named elements at the atom `t`, `ws[i]` the text of the word stored as `codes[i]` (as an `Int64`): `obj V from
      "dir" c`, the distinct values of a column on disk kept as stored (F1), not re-encoded `0…n−1` as `elems` is. -/
  | coded (t : Rel.QAtomicType) (ws : List String) (codes : List Int)
  | range (lo hi : Int)
  | alias (o : OExp)
  /-- `obj G(X, …) = o`: a parametric object, a `PF` with a numbered position per parameter; `o` reads each as an
      object variable (`OExp.var`), instantiated at `G(B, …)` (`oty`) and read as the `PF` by `fix` and `G(R, …)`. -/
  | pf (xs : List String) (o : OExp)
  /-- `schema S = {k : K, v : N}`: the `Schema` of these columns, the object `Schema.obj` of it (`Expand.objInfo`). -/
  | schema (cs : List (String × OExp))
  /-- `obj N` with no right side: an unbounded number object, every `Int64` its element and `𝟙` its universe, so
      nothing of it is materialised and `<`, `succ`, the value verbs on it are bounded by their context (§0).
      `obj F : f64`: the same at the atom `t` (`atomNames`), every element of `t` an element of `F`. -/
  | num (t : Rel.QAtomicType := .i64)
  deriving Repr, Inhabited

/-- A `calc` step's reason (`doc/rel-mss-proof-design.md` §3): `:= n(R, …)` cites the theorem `n` at the
    arguments `args` (none when it has no parameters), `:= ≜ n` unfolds or folds back the definition `n`. The
    cited theorem as the resolver found it: `c`, the registry's constant, or none for the program's own `n`.
    `:= h` cites the theorem's hypothesis `if h : e = f`, its `i`-th, as a law with no parameters.
    `tac`: the tactic of `… by tac`, which closes the step with the law as the local `h`; none, the law is matched. -/
inductive Why
  | thm (p : Pos) (n : String) (c : Option Lean.Name) (args : List Expr) (tac : Option Lean.Syntax)
  | unfold (p : Pos) (n : String)
  | hyp (p : Pos) (n : String) (i : Nat) (tac : Option Lean.Syntax)
  deriving Repr, Inhabited

inductive Decl
  | obj (p : Pos) (n : String) (d : ObjDef)
  /-- `ty`: the declared type `A ⟶ B`, required on a relation and absent on a test (§e). -/
  | defn (p : Pos) (n : String) (ps : List Param) (b : Body) (ty : Option (OExp × OExp))
  /-- `binds`: the `where` items, each an input of the program and the table that stands for it here (IO design A.4). -/
  | print (p : Pos) (e : Expr) (binds : List (String × Expr))
  /-- `proof`: the lemma of `by lemma`, with where it is written. -/
  | check (p : Pos) (e f : Expr) (eq : Bool) (binds : List (String × Expr)) (proof : Option (Pos × Lean.Name))
  /-- `test e = f`: decided by running both sides, as `check` without `by` is; a concrete-input run, no claim of the program. -/
  | test (p : Pos) (e f : Expr) (eq : Bool) (binds : List (String × Expr))
  /-- `input n : A ⟶ B from p`: a relation with no body, a parameter of the statements after it that mention it
      (IO design A.2); read from the table directory `path`, or the CSV file `path` when `csv` is its separator (`,` CSV, `\t` TSV). -/
  | input (p : Pos) (n : String) (ty : OExp × OExp) (csv : Option UInt8) (path : String)
  /-- `dictionary n : A ⟶ B`: the program's symbol dictionary `sym ⟶ text` as a run-time name, as an input is, bound
      by `n.io` to the dictionary grown by the inputs before it (`Table.dictRel`); `A` a `sym` object, `B` a text. -/
  | dict (p : Pos) (n : String) (ty : OExp × OExp)
  /-- `output n to path`: the table of the definition or input `n` written to `path` (`csv`: as one CSV file, its fields separated by that byte). -/
  | output (p : Pos) (n : String) (csv : Option UInt8) (path : String)
  /-- `theorem n(ps) on A : e = f := calc` (`⊑` when `eq` is false), each step the term `x` after a reason line `:= why` (`⊑ := why` for `⊑`), with its line; no
      steps: the proof is owed to Lean. `on A`: each step is also evaluated as `check A x = A y` (§3). -/
  | «theorem» (p : Pos) (n : String) (ps : List Param) (e f : Expr) (eq : Bool) (on : Option Expr)
      -- each hypothesis after `if`: `e = f` or `e ⊑ f` (`some (eq, f)`), or a test applied, `t(R)` (`none`)
      (hyps : List (Expr × Option (Bool × Expr))) (steps : List (Pos × Bool × Expr × Why))
      -- `by lemma(G, …)`: a Lean proof of the statement, checked at elaboration as a `check`'s (`certify`), applied
      -- first to the declared functors it names (none for `by lemma`); the lemma with where it is written
      (proof : Option (Pos × Lean.Name × List String))
      -- `kernel`: `proof` names the Lean theorem that states it, which the kernel checked (`#rel_compile` reads it): it
      -- holds as stated, so it has no Rel statement check and no `Tm.den` certificate; `convs` reads it
      (kernel : Bool)
  deriving Repr, Inhabited

abbrev Program := List Decl

/-- The name `d` declares. -/
def Decl.name? : Decl → Option String
  | .obj _ n _ | .defn _ n .. | .«theorem» _ n .. | .input _ n .. | .dict _ n .. => some n
  | _ => none

/-- Every name `d` reads from its scope: those of its terms and of the theorems its steps cite, less its parameters.
    What a resolver is asked for when `d` is read, so the declarations they resolve to are what `d` uses. -/
def Decl.words (d : Decl) : List String :=
  match d with
  | .defn _ _ ps (.rel e) _ => e.names.filter (fun x => !ps.any (·.name == x))
  | .defn _ _ ps (.test e f) _ => (e.names ++ f.names).filter (fun x => !ps.any (·.name == x))
  | .print _ e bs => e.names ++ bs.flatMap (·.2.names)
  | .check _ e f _ bs _ | .test _ e f _ bs => e.names ++ f.names ++ bs.flatMap (·.2.names)
  | .«theorem» _ _ ps e f _ on hs steps .. =>
    (e.names ++ f.names ++ (on.map (·.names)).getD [] ++ hs.flatMap (fun (a, b) => a.names ++ (b.map (·.2.names)).getD []) ++
      steps.flatMap fun (_, _, x, y) => x.names ++ match y with | .thm _ n _ as _ => n :: as.flatMap (·.names) | .unfold _ n => [n] | .hyp .. => []).filter
      (fun x => !ps.any (·.name == x))
  | _ => []

/-! ### Printing, in the syntax the parser reads: a composite on the right of an operator in parentheses -/

/-- `o` printed; `inner` parenthesises a product or sum, as an operand of `×`, `+` needs. -/
def OExp.render (inner : Bool) : OExp → String
  | .name _ n | .var _ n => n
  | .prod a b => let s := s!"{a.render true}×{b.render true}"; if inner then s!"({s})" else s
  | .sum a b => let s := s!"{a.render true}+{b.render true}"; if inner then s!"({s})" else s
  | .list a => s!"[{a.render false}]"
  | .set a => s!"P({a.render false})"
  | .nonEmpty a => s!"L⁺({a.render false})"
  | .bag a => s!"Bag({a.render false})"
  | .each _ o a => s!"⟨{o.render false} ↦ {a.render false}⟩"
  | .app _ n as => s!"{n}({", ".intercalate (as.attach.map fun ⟨a, _⟩ => a.render false)})"
  | .fix _ o => s!"μ({o.render false})"

def OExp.show (o : OExp) : String := o.render false

-- structural (no `attach`), so `Prim.objs` reduces and `Tm.lift`'s `Prim.keyed` decides by `rfl`
mutual
/-- The object variables of `o`, in order, each once. -/
def OExp.vars : OExp → List String
  | .var _ n => [n]
  | .name .. => []
  | .prod a b | .sum a b => (a.vars ++ b.vars).eraseDups
  | .list a | .set a | .nonEmpty a | .bag a => a.vars
  | .each _ o a => (o.vars ++ a.vars).eraseDups
  | .app _ _ as => (OExp.varsL as).eraseDups
  | .fix _ o => o.vars
/-- The object variables of each of `os`, in order. -/
def OExp.varsL : List OExp → List String
  | [] => []
  | o :: os => o.vars ++ OExp.varsL os
end

/-- The object variables of a row's parameters and type, in order, each once. -/
def Prim.vars (r : Prim) : List String :=
  ((r.sig.1.flatMap fun ((x, y), _) => x.vars ++ y.vars) ++ r.sig.2.1.vars ++ r.sig.2.2.vars).eraseDups

/-- The row's source is a variable nothing else in its signature names (`nil : A ⟶ [B]`): a use no context fixes
    starts at the object `1` (`settleOpen`). Kernel rows (`$`, `sqrt`) have the same signature shape but their source is
    fixed by the atoms they run at, so only a prelude definition (`nil`, a constant relation) is open. -/
def Prim.openSrc (r : Prim) : Bool :=
  match r.sig.2.1 with
  | .var _ v => r.prelude.isSome && r.sig.1.isEmpty && !(r.sig.2.2.vars.contains v)
  | _ => false

/-- The object variables a `⟨θ ↦ A⟩` in `o` takes its elements from: those of each `θ`, which a use must solve before
    the elements are known. -/
def OExp.eachVars : OExp → List String
  | .name .. | .var .. => []
  | .prod a b | .sum a b => a.eachVars ++ b.eachVars
  | .list a | .set a | .nonEmpty a | .bag a => a.eachVars
  | .each _ o a => o.vars ++ o.eachVars ++ a.eachVars
  | .app _ _ as => as.attach.flatMap (fun ⟨a, _⟩ => a.eachVars)
  | .fix _ o => o.eachVars

/-- Whether `o` has a `⟨θ ↦ A⟩`. -/
def OExp.hasEach : OExp → Bool
  | .name .. | .var .. => false
  | .prod a b | .sum a b => a.hasEach || b.hasEach
  | .list a | .set a | .nonEmpty a | .bag a => a.hasEach
  | .each .. => true
  | .app _ _ as => as.attach.any fun ⟨a, _⟩ => a.hasEach
  | .fix _ o => o.hasEach

/-- The same for the term `e`: its objects and its own `⟨v ∈ V ↦ …⟩`. -/
partial def Expr.eachVars : Expr → List String
  | .name .. => []
  | .op _ _ os as => os.flatMap OExp.eachVars ++ as.flatMap (·.eachVars)
  | .app _ _ as => as.flatMap (·.eachVars)
  | .comp a b | .bin _ _ a b | .pair _ a b | .junc _ a b | .inf _ _ a b | .whr _ _ a b => a.eachVars ++ b.eachVars
  | .fold _ _ r | .conv _ r | .compl _ r | .fix _ _ _ r | .lift _ _ r | .fibre _ r => r.eachVars
  | .lit _ _ ty => (ty.map fun (a, b) => a.eachVars ++ b.eachVars).getD []
  | .col _ s _ => s.eachVars
  | .each _ _ o b => o.vars ++ o.eachVars ++ b.eachVars

/-- The row's name as a leaf of an error: `sym`, with `( )` when it takes relations. -/
def Prim.leaf (r : Prim) : String := if r.sig.1.isEmpty then r.sym else s!"{r.sym}( )"

/-- A definition's head and type as `typesOf` prints it and the parser reads it back:
    `n(R : A ⟶ B, …) : C ⟶ D`, each type given as its text; a test has no type of its own (§e). -/
def sigText (n : String) (ps : List (String × Option String)) (ty : Option String) : String :=
  let h := if ps.isEmpty then n else
    n ++ "(" ++ ", ".intercalate (ps.map fun (q, t) => match t with | some t => s!"{q} : {t}" | none => q) ++ ")"
  match ty with | some t => s!"{h} : {t}" | none => h

def OExp.arrow (ty : OExp × OExp) : String := s!"{ty.1.show} ⟶ {ty.2.show}"

/-- The level a left operand prints at: `1` for a fixed point, whose body would read on past the operator. -/
def Expr.lhs : Expr → Nat
  | .fix .. => 1
  | _ => 0

/-- `e` printed at the level `l`,parenthesised as §c's one level needs: `0` anywhere or the left operand of a
    composite or infix term, `1` its right operand or the operand of `∼` (a composite or infix term in
    parentheses), `2` under `°` (a complement too). `full` puts every composite and infix term in parentheses:
    the parser guards compare it with the reading written out. -/
partial def Expr.render (l : Nat) (full : Bool := false) : Expr → String
  | .name _ n => n
  | .op _ o objs args =>
    let os := if objs.isEmpty then "" else "(" ++ ", ".intercalate (objs.map OExp.show) ++ ")"
    let as := if args.isEmpty then "" else "(" ++ ", ".intercalate (args.map (Expr.render 0 full)) ++ ")"
    o.sym ++ os ++ as
  | .app _ n args => n ++ "(" ++ ", ".intercalate (args.map (Expr.render 0 full)) ++ ")"
  | .lift _ t b => s!"{if t then "famTest" else "fam"}({b.render 0 full})"
  | .fibre _ F => s!"fib({F.render 0 full})"
  | .comp (.bin _ .symDiv (.op _ .id [] []) (.op _ .mem [] [])) (.op _ .E [] [a]) =>
    let s := if full then s!"(𝟙 ÷ ∋) E({a.render 0 full})" else s!"(𝟙÷∋)E({a.render 0 full})"
    if full || l ≥ 1 then s!"({s})" else s
  | .comp a b => let s := s!"{a.render a.lhs full} {b.render 1 full}"; if full || l ≥ 1 then s!"({s})" else s
  | .bin _ o a b => let s := s!"{a.render a.lhs full} {o.sym} {b.render 1 full}"; if full || l ≥ 1 then s!"({s})" else s
  | .inf _ n a b => let s := s!"{a.render a.lhs full} {n} {b.render 1 full}"; if full || l ≥ 1 then s!"({s})" else s
  | .conv _ a => s!"{a.render 2 full}°"
  | .compl _ a => let s := s!"∼{a.render 1 full}"; if l ≥ 2 then s!"({s})" else s
  | .pair _ a b => s!"⟨{a.render 0 full}, {b.render 0 full}⟩"
  | .junc _ a b => s!"[{a.render 0 full}, {b.render 0 full}]"
  | .fold _ d r => s!"⦇{r.render 0 full}⦈{if d then "ʳ" else ""}"
  | .lit _ ps _ => "{" ++ ", ".intercalate (ps.map fun (a, b) => (Tup.pair a b).show) ++ "}"
  | .col _ s c => s!"col {s.render true} {c.quote}"
  | .fix _ least x b =>
    let s := s!"{if least then "μ" else "ν"}{x} : {b.render 0 full}"; if full || l ≥ 1 then s!"({s})" else s
  -- printed as its expansion, the item in place, so a message reads the term as written in use
  | .whr _ x e b => (b.subst [(x, e)]).render l full
  | .each _ v o b => s!"⟨{v} ∈ {o.show} ↦ {b.render 0 full}⟩"

def Expr.show (e : Expr) : String := e.render 0

-- here, not in `Grammar` (meta): `Tm.number`'s proofs in `GenSound` run `Expand.tmE`, which reads these instances
deriving instance Lean.ToExpr for OExp
deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Bin
deriving instance Lean.ToExpr for Tup
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Body
deriving instance Lean.ToExpr for Param
deriving instance Lean.ToExpr for ObjDef

open Lean in
/-- A step's tactic (`Why`) in the program's constant, without its source positions: `SourceInfo.original` and an
    identifier's `rawVal` hold the defining file's whole text. Certification reads the parsed syntax, never this. -/
partial def synExpr : Syntax → Lean.Expr
  | .missing => mkConst ``Syntax.missing
  | .node _ k as =>
    let ty := mkConst ``Syntax
    let l := as.foldr (fun a l => mkApp3 (.const ``List.cons [0]) ty (synExpr a) l) (mkApp (.const ``List.nil [0]) ty)
    mkApp3 (mkConst ``Syntax.node) (mkConst ``SourceInfo.none) (toExpr k) (mkApp2 (.const ``List.toArray [0]) ty l)
  | .atom _ v => mkApp2 (mkConst ``Syntax.atom) (mkConst ``SourceInfo.none) (toExpr v)
  | .ident _ _ v ps => mkApp4 (mkConst ``Syntax.ident) (mkConst ``SourceInfo.none)
      (mkApp (mkConst ``String.toRawSubstring) (toExpr v.toString)) (toExpr v) (toExpr ps)

open Lean in local instance : ToExpr Syntax := ⟨synExpr, mkConst ``Syntax⟩

deriving instance Lean.ToExpr for Why
deriving instance Lean.ToExpr for Decl

end Rel.Lang
