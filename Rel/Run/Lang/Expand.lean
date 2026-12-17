module

public import Lean
public import Rel.Run.Lang.GenK
public import Rel.Run.Lang.Elab
public import Rel.Run.Lang.Parse
public import Rel.Run.ValEq
public import Rel.Run.Table
public import Rel.Run.Order
-- v4.33: a `#guard` evaluates at compile time, so what it runs is imported `meta`
public meta import Rel.Run.Lang.Tm

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The expander of `rel_program n`: each closed definition `x ≜ …` becomes the Lean definition
    `n.x : Except String (Tab A B)`, its term's code (`Tm.gen`) run in the empty context (`Rel.runE`), or the
    message of the op that failed. Here the program is elaborated (`elabE`, `build`) to its core terms `Tm`, as a
    run does; `Expand.emit` (`Rel.Run.Lang.TmGen`) numbers their closed parts into one share table per program and
    emits each term as the `Expr` that builds it (`tmE`). -/

namespace Rel.Lang

open Tab Rel.Alg

/-- An object variable left in an object. -/
def OTy.poly : OTy → Bool
  | .mv _ => true
  | .prod a b | .sum a b => a.poly || b.poly
  | .arr a | .set a => a.poly
  | .base _ => false
  | o@(.fix _) => !o.mvs.isEmpty

def objInfo (env : Env) (n : String) : ObjDef → EM ObjInfo
  -- one element is the terminal object: stored at `1`, no column (`Obj.one`)
  | .elems ws => pure {
      ty := .base n, elems := ws, codes := (List.range ws.length).map Int64.ofNat,
      uni := some ⟨_, col ((List.range ws.length).map Int64.ofNat)⟩,
      seg := ws.length != 1, obj := if ws.length = 1 then .one else .long }
  -- stored as read: no segment, and one element stays a long, its code the value on disk
  -- stored at its atom as `obj F : t` is; a universe is a long column (`uniOf`), so only at `i64`
  | .coded t ws cs => let cs := cs.map Int64.ofInt
    pure { ty := .base n, elems := ws, codes := cs, obj := .atom t, uni := if t == .i64 then some ⟨_, col cs⟩ else none }
  | .range lo hi =>
    pure { ty := .base n, range := some (lo, hi), uni := some ⟨_, col ((List.range (hi + 1 - lo).toNat).map fun k : Nat => Int64.ofInt (lo + k))⟩, seg := lo == 0 }
  | .alias o => do let (t, _) ← (oty env [] o).run {}; pure { ty := t }
  | .pf .. => throw ⟨default, .internal s!"the parametric object `{n}` has no ObjInfo; it is read through `Env.pfs`"⟩
  | .num t => pure { ty := .base n, num := true, obj := .atom t }
  -- the object `Schema.obj` lays out, at the program's objects; `col` reads the columns back (`elabE`)
  | .schema cs => do
    let cs ← cs.mapM fun (c, o) => return (c, (← (oty env [] o).run {}).1)
    pure { ty := Schema.objAt (.base n) .prod cs, cols := cs }

/-- The definition `d` whose constant is `c`, as a use sees it. A prelude definition that is a row's constant `Prim.prelude`, given
    relations and not families, runs as that row's kernel. `imported`: `d` is another program's, so an error its body raises at a use names `c` and its
    line there, at the use; one about the arguments (at the use) passes as it is. -/
def useDef (c : Lean.Name) (imported : Bool) (d : Def) : Def :=
  { d with apply := fun p as => do
      let reword (e : Err) : M Arg :=
        throw (if e.pos == p then e else ⟨p, e.msg.map (s!"in `{c}` (its line {e.pos.line}): " ++ ·)⟩)
      let row := prims.find? (·.isDef c)
      -- given a family, a row whose meaning commutes with keying (`keyLift`) runs once on the keyed families, as
      -- any row applied to one does
      match row, as.find? Arg.isFam with
      | some x, some (.fam _ I _ _) => if x.keyLift && as.length == x.sig.1.length then return ← appliedRowL I p x as
      | _, _ => pure ()
      let k := (← get).uses.length
      -- the row this use runs as, given relations as its parameters are: its number checks replace its body's
      modify fun st => { st with row := row.filter fun x => as.all (!·.isFam) && as.length == x.sig.1.length }
      let r ← if imported then tryCatch (d.apply p as) reword else d.apply p as
      modify fun st => { st with row := none }
      -- a use the body left waiting (`settleUses`) is at its prelude position; it is raised at this call instead, naming `c` unless the use is of `c` itself
      if imported then modify fun st => { st with uses := st.uses.take k ++ (st.uses.drop k).map fun u => { u with p, ctx := if u.n == (match c with | .str _ s => s | _ => c.toString) then u.ctx else s!"in `{c}`: " ++ u.ctx } }
      -- the body's positions are its program's: at the use, so what `build` raises later is at the use
      -- a prelude definition with a row of its own runs as that row's constant
      -- given relations, not families, as its parameters are
      let rels := as.filterMap fun | .rel a s _ => some (a, s) | _ => none
      if c == `Rel.Programs.prelude.P then
        if let ([.rel f _ _], .rel body s t) := (as, r) then
          return .rel (.power f (if imported then body.at p else body)) s t
      match c, r, row with
      | _, .rel q s t, some x =>
        if rels.length == as.length && as.length == x.sig.1.length then
          if let (.set a, .list _) := (zonk (← Lean.getMCtx) t, x.sig.2.2) then
            return .rel (.comp (.prim x [] s (.arr a) none) (.setify a)) s t
          -- a word on a set whose row takes the list (`est`, `Rel.Prelude.estSet`) runs the row on the set's array
          let (e, s₁) := match zonk (← Lean.getMCtx) s, x.sig.2.1 with
            | .set a, .list _ => (some (Pre.prim elemsRow [] s (.arr a) none), OTy.arr a) | _, _ => (none, s)
          pure (.rel (e.elim id .comp <| .prim x ((x.sig.1.zip rels).map fun ((_, f), (a, s')) => x.pass p f a s') s₁ t
            -- `build` reads the definition only for a row with `num` variables (O3), so no other keeps (and re-positions) it
            (if x.num.isEmpty then none else some (if imported then q.at p else q))) s t)
        else pure (.rel (if imported then q.at p else q) s t)
      | _, .rel q s t, _ => pure (.rel (if imported then q.at p else q) s t)
      | _, .fam q i a b, _ => pure (.fam (if imported then q.at p else q) i a b) }

/-! ### Printing a relation with the program's names -/

/-- An array of the printed elements `xs`, as a literal's side reads it (§c): two or more juxtaposed, else
    bracketed; `item`: it stands next to others (in an array, after `inl`), so it is always bracketed. -/
def arrText (item : Bool) (xs : List String) : String :=
  Tup.render item (.arr (xs.map .leaf))

/-- The tree whose preorder shape rows are `l`: row `r` is printed by `pr r` over its children's texts, the next
    `cnt r` trees of the rest (`fuel` the number of rows left, so a malformed list ends at `?`). -/
def showTree {S : Type} (cnt : S → Nat) (pr : S → List String → String) : Nat → List S → String × List S
  | 0, l => ("?", l)
  | _, [] => ("?", [])
  | n + 1, r :: l =>
    let (ks, l') := (cnt r).fold (fun _ _ (ks, l) => let (s, l') := showTree cnt pr n l; (ks ++ [s], l')) ([], l)
    (pr r ks, l')

mutual
/-- An element printed with the program's names, as a literal's side reads it (§c): a named element by its name,
    a number as itself, an array by `arrText`, its elements as items; a tree of `fix F` as its root row with each
    `X` place replaced by the subtree there (`showSh`). -/
def showEl (objs : Objs) (item : Bool) : OTy → (A : Obj) → A.El → String
  | .base n, .atom .i64, x =>
    let v : Int64 := x
    match objs.lookup n with
    | some i => if i.range.isSome then toString v else ((i.codes.idxOf? v).bind (i.elems[·]?)).getD (toString v)
    | none => toString v
  -- an object declared at another atom: its word as a literal writes it (`wordText`)
  | .base _, .atom t, x => match elWord t x with | some w => wordText t w | none => "?"
  -- an object of one element (`1 = {∗}`): that element's name
  | .base n, .one, () => ((objs.lookup n).bind (·.elems.head?)).getD "()"
  | .prod a b, .prod A B, (x, y) => s!"({showEl objs false a A x}, {showEl objs false b B y})"
  | .sum a _, .sum A _, .inl x => s!"inl {showEl objs true a A x}"
  | .sum _ b, .sum _ B, .inr y => s!"inr {showEl objs true b B y}"
  | .arr a, .arr A, xs => arrText item (xs.map (showEl objs true a A))
  -- in ascending order (`Obj.elems`), the canonical one `lSet` reads back (`Tup.render`)
  | .set a, .set A, s => Tup.render item (.set ((Obj.elems s).map fun x => .leaf (showEl objs true a A x)))
  | .fix f, .fix F, ⟨l, _⟩ => (showTree F.Sh.2 (fun r ks => showSh objs item f F r ks) l.length l).1
  | .fix f, .arr A, xs => showList objs f A xs
  | .fix f, .nonEmpty A, xs => showList objs f A xs.1
  | .fix f, .vec _ A, xs => showList objs f A xs.1
  | _, _, _ => "?"
/-- The shape row `x` of `F` printed like an element of `F(1)`, its `X` places replaced by the texts `ks`
    (each product splits them by its left row's count); `item` as in `showEl`. -/
def showSh (objs : Objs) (item : Bool) : {b c : Bool} → (f : PF OTy c) → (F : PF Obj b) → F.Sh.1 → List String → String
  | _, _, .one, .one, _, _ => "()"
  | _, _, .const a, .const A, x, _ => showEl objs item a A x
  | _, _, .X _, .X _, _, ks => ks.headD "?"
  | _, _, .sum f g _, .sum F G _, x, ks => match (x : F.Sh.1 ⊕ G.Sh.1) with
    | .inl x => s!"inl {showSh objs true f F x ks}"
    | .inr y => s!"inr {showSh objs true g G y ks}"
  | _, _, .prod f g _, .prod F G _, p, ks => match (p : F.Sh.1 × G.Sh.1) with
    | (x, y) => s!"({showSh objs false f F x (ks.take (F.Sh.2 x))}, {showSh objs false g G y (ks.drop (F.Sh.2 x))})"
  | _, _, _, _, _, _ => "?"
/-- A list stored as an array (`fix(1+(A×X))`, `fix(A+(A×X))`, LISTFIX) printed as the tree it stands for; the nil
    side is the unit `1` for the first, the element object `A` itself for the second (a non-empty list). -/
def showList (objs : Objs) : {c : Bool} → PF OTy c → (A : Obj) → List A.El → String
  | _, .sum .one (.prod (.const a) (.X _) _) _, A, xs =>
    xs.foldr (fun x s => s!"inr ({showEl objs false a A x}, {s})") "inl ()"
  | _, .sum (.const n) (.prod (.const a) (.X _) _) _, A, xs =>
    if n.beq a then match xs.reverse with
      | [] => "?"
      | x :: r => r.foldl (fun s y => s!"inr ({showEl objs false a A y}, {s})") s!"inl {showEl objs true a A x}"
    else xs.foldr (fun x s => s!"inr ({showEl objs false a A x}, {s})") "inl ()"
  | _, _, _, _ => "?"
end
/-- The order a print lists elements in: a number by its value (`-2` before `-1`, `2` before `10`), a named
    element by its name, a pair and an array lexicographically, `inl` before `inr`. -/
def cmpEl (objs : Objs) : OTy → (A : Obj) → A.El → A.El → Ordering
  | .base n, .atom .i64, x, y =>
    let (v, w) : Int64 × Int64 := (x, y)
    if ((objs.lookup n).bind (·.range)).isSome then compare v.toInt w.toInt
    else compare (showEl objs false (.base n) (.atom .i64) x) (showEl objs false (.base n) (.atom .i64) y)
  -- at another atom by value: the order code of its word (`Kernel.ascOrd`, a float's totalOrder)
  | s, .atom t, x, y => match elWord t x, elWord t y, Kernel.ascOrd t with
    | some u, some v, some f => compare (f u) (f v)
    | _, _, _ => compare (showEl objs false s (.atom t) x) (showEl objs false s (.atom t) y)
  | .prod a b, .prod A B, (x, y), (x', y') => (cmpEl objs a A x x').then (cmpEl objs b B y y')
  | .sum a _, .sum A _, .inl x, .inl y => cmpEl objs a A x y
  | .sum _ b, .sum _ B, .inr x, .inr y => cmpEl objs b B x y
  | .sum _ _, .sum _ _, .inl _, .inr _ => .lt
  | .sum _ _, .sum _ _, .inr _, .inl _ => .gt
  | .arr a, .arr A, xs, ys =>
    let (xs, ys) : List A.El × List A.El := (xs, ys)
    ((xs.zip ys).foldl (fun (o : Ordering) (x, y) => o.then (cmpEl objs a A x y)) Ordering.eq).then (compare xs.length ys.length)
  | s, A, x, y => compare (showEl objs false s A x) (showEl objs false s A y)

/-- A relation printed as its set of pairs: each pair once (`Tab.canon`, `kasc` then `kseen`), sorted by `cmpEl`; the
    message of a kernel that could not run. -/
def showRel (objs : Objs) (s t : OTy) {A B : Obj} (R : Tab A B) : Except String String := do
  let ps := (← R.canon).toArray.qsort fun (x, y) (x', y') => ((cmpEl objs s A x x').then (cmpEl objs t B y y')) == .lt
  pure ("{" ++ (ps.mapIdx fun i (x, y) =>
    s!"{if i = 0 then "" else ", "}({showEl objs false s A x}, {showEl objs false t B y})").foldl (· ++ ·) "" ++ "}")

/-- A declared object as a print reads it: its names and range, no universe. -/
def infoOf (ty : OTy) (elems : List String) (codes : List Int64) (range : Option (Int × Int)) : ObjInfo :=
  { ty, elems, codes, range }

/-- A `print`'s line, the term's text `x` and its value; and the value's ok bit. -/
def printText (A B : Obj) (objs : Objs) (x : String) (s t : OTy) (c : Except String (Tab A B)) : String × Bool :=
  match c >>= showRel objs s t with
  | .ok r => (s!"{x} = {r}", true)
  | .error e => (s!"{x}: {e}", false)

/-- A `check` at `p` that does not hold, `x ⊑ y` (and `y ⊑ x` for `=`), as its error; and the sides' ok bits. -/
def checkErr (A B : Obj) (objs : Objs) (p : Pos) (x y : String) (eq : Bool) (s t : OTy)
    (R S : Except String (Tab A B)) : Option Err × Bool :=
  let holds : Except String (Tab A B × Tab A B × Bool) := do
    let a ← R; let b ← S; pure (a, b, (← a.le b) && (!eq || (← b.le a)))
  (match holds with
   | .ok (_, _, true) => none
   | .ok (a, b, false) => some ⟨p, match showRel objs s t a, showRel objs s t b with
     | .ok r, .ok q => s!"claim failed: {x} = {r}, {y} = {q}"
     | .error e, _ | _, .error e => s!"claim failed: {x}, {y}: {e}"⟩
   | .error e => some ⟨p, s!"check {x}, {y}: {e}"⟩, R.toBool && S.toBool)

/-- A program's failures: each `check` that does not hold, and each term that threw (`Rel.runE`), named by `es`,
    `μ` cap included. -/
def failures (cs : List (Option Err × Bool)) (es : List (String × Option String)) : List Err :=
  cs.filterMap (·.1) ++ es.filterMap (fun (x, e) => e.map fun m => ⟨{}, s!"{x}: {m}"⟩)

namespace Expand

/-- A top-level term, a `print`'s or a `check` side's: closed, with its objects as the program names them. -/
abbrev Top := ((A : Obj) × (B : Obj) × Tm A B) × OTy × OTy

/-- A `check`: where, both sides' texts, `=` (else `⊑`), the objects as named, both sides at one type. -/
abbrev Chk := Pos × String × String × Bool × OTy × OTy × ((A : Obj) × (B : Obj) × Tm A B × Tm A B)

/-- The signature of a certificate, with its object variables in substitution order. An unused untyped
    parameter can have an undetermined source or target. -/
structure ThmSig where
  vars : List (String × QAtomicType)
  params : List (Option OTy × Option OTy)
  source : OTy
  target : OTy

/-- When a signature leaves its program, its own declared objects are known by their constants. -/
def ThmSig.qualify (sig : ThmSig) (home : Lean.Name) (names : List String) : ThmSig :=
  let rec go : OTy → OTy
    | .base n => .base (if names.contains n && !(sig.vars.any (·.1 == n)) then (Parse.constOf home n).toString else n)
    | .prod a b => .prod (go a) (go b)
    | .sum a b => .sum (go a) (go b)
    | .arr a => .arr (go a)
    | .set a => .set (go a)
    | o => o
  { sig with params := sig.params.map fun (a, b) => (a.map go, b.map go)
             source := go sig.source, target := go sig.target }

/-- A chain link and the terms and object substitution of its citation, if it has arguments. -/
structure CalcLink where
  sides : Chk
  args : List Res
  objects : List (Option Obj × QAtomicType)

/-- A theorem's denotation checks, all built at the same object placeholders. -/
structure ThmChecks where
  sig : ThmSig
  statement : Chk
  premises : List Chk
  links : List CalcLink
  env : Option Env := none
  /-- The functors `by lemma(G, …)` names, in order, which `certify` applies the lemma to. -/
  functors : List ((b : Bool) × PF Obj b) := []

def ThmChecks.ph (c : ThmChecks) : List QAtomicType := c.sig.vars.map (·.2)

abbrev Thms := List (Pos × ThmChecks) × List (Pos × String)

/-- The atoms a built term mentions, including its intermediate objects and a call's object arguments. -/
partial def termAtoms : Res → List QAtomicType
  | ⟨A, B, t⟩ =>
    A.atoms ++ B.atoms ++ (match t with | .call _ _ _ os _ => os.flatMap Obj.atoms | _ => []) ++
      t.inner.flatMap termAtoms

/-- The object variable of the family index class `i` at a call (§e): a name no declaration can write. -/
def idxVar (i : Nat) : String := s!"ι#{i}"

/-- The registry key of the constant of `c` at the argument forms `fs` and, per object variable, whether the call
    puts an unbounded number object there and whether one whose universe is an initial segment of ℕ (`nb`, `num` and
    `seg`): `c` itself when every argument is closed and no variable is either. -/
def formKey (c : Lean.Name) (fs : List Form) (nb : List (Bool × Bool) := []) : Lean.Name :=
  let k := if fs.all (· == (none, none)) then c
    else fs.foldl (fun k (t, i) => k.str (toString ((match t with | none => 0 | some false => 1 | some true => 2) +
      3 * (match i with | some i => i + 1 | none => 0)))) (c ++ `form)
  -- string components, not `.num`: Lean source names `all.num.«2»`, where a numeric component parses as a projection
  if nb.any (fun (u, s) => u || s) then nb.foldl (fun k (u, s) => k.str (toString (u.toNat + 2 * s.toNat))) (k ++ `num) else k

/-- What a call reads of the constant `o` (`Sig`): the universes its body reads. -/
def sigOf (o : Once) : Sig :=
  let ⟨_, _, t⟩ := o.res
  { const := o.const, vars := o.gen.zip ((List.range o.gen.length).map t.fv.contains), tst := o.tst, kf := o.kf }

/-- The constant of the converse `convTm` derives from `o`'s body, unless `o` is a pair test: `convTm` takes
    a parameter for its own converse (`Tm.ConvOK`), true of one tested on pairs only: a body reading a parameter run
    on demand (`R : A ⟶ B`, whose converse is no parameter) has none. Whether the body has a converse is `convTm`'s
    answer at the call's node (`Tm.call`). -/
def convOf (o : Once) : Option Lean.Name :=
  let dem := o.res.2.2.dem o.dem [] && o.forms.zipIdx.any fun (f, i) => f == some false && o.res.2.2.fv.contains (o.gen.length + i)
  if o.tst || dem then none else some (o.const ++ `conv)

/-- A statement `n.io` runs (IO design B), in statement order; a name is the spelling the program's statements reach
    it by: its own short name, an imported one's constant (`Parse.constOf`). -/
inductive Io
  /-- `input n : A ⟶ B from path`: the table of key columns `key` (`[]`: positions) and value columns `val`, read from
      the table directory `path`, or from the CSV file `path` with the separator and header `csv`. -/
  | input (n : String) (A B : Obj) (key val : Schema) (csv : Option (UInt8 × Db.CsvCols)) (path : String)
  /-- A run-time definition: the body of its constant `c` run with its variables bound to the tables of the run-time
      names `deps` (`Expand.ioGo`). -/
  | defn (n : String) (c : Lean.Name) (deps : List String)
  /-- `dictionary n : A ⟶ B`: the program's dictionary as it is after the statements before it (`Expand.ioGo`). -/
  | dict (n : String) (A B : Obj)
  /-- `output n to path`: the table of `n` written as `key ⟶ val`, to the table directory `path`, or to the CSV file
      `path` with the separator and header `csv`; `n` a run-time name or the closed definition whose constant is `closed`. -/
  | output (n : String) (A B : Obj) (key val : Schema) (csv : Option (UInt8 × Db.CsvCols)) (path : String)
      (closed : Option Lean.Name)

/-- `s` with each name `f` renames. -/
def Io.rename (f : String → String) : Io → Io
  | .input n A B k v c p => .input (f n) A B k v c p
  | .defn n c ds => .defn (f n) c (ds.map f)
  | .dict n A B => .dict (f n) A B
  | .output n A B k v c p cl => .output (f n) A B k v c p cl

/-- The run-time names in scope (IO design A.2), in statement order: each input, and each definition whose body
    mentions one, with its declared type and, for a definition, the run-time names it mentions. -/
abbrev Rt := List (String × Param × Option (List String))

/-- What a program reads: its closed definitions, its prints (text and term), its checks, its proved theorems (the sides of each `by` lemma: stated, never run, and the error of each `calc` chain that did not elaborate), its objects, its
    definitions elaborated once, and the statements `n.io` runs, its imports' inputs and run-time definitions first;
    then the closed definitions that need keys, built and not run; then each closed definition built for its
    denotation (`Once.den`'s twin). -/
abbrev Read :=
  List (String × Res) × List (String × Top) × List Chk × Thms × Objs × List Once × List Io × List (String × Res) ×
  List (String × Except Err Res)

def paramVars (qs : List Param) : List String :=
  (qs.filterMap (·.ty)).flatMap fun (x, y) => x.vars ++ y.vars

/-- The object variables of a definition, in order, each once: its parameters' then its type's. -/
def varsOf (qs : List Param) (ty : OExp × OExp) : List String :=
  (paramVars qs ++ ty.1.vars ++ ty.2.vars).eraseDups

/-- The body of `n(qs) ≜ e : ty` at the objects `objs`, its object variables `vs` rigid: each an object of its own
    whose universe is the variable of its place, each parameter the variable after them in its form `fs` (`Form`):
    closed, tested on pairs, or a family over the index variable of its class, lifted as `mkDef` lifts a use (§e);
    its parameters' objects and demand bits as the constant takes them, its elaboration and the objects it solved,
    `specs` the constants built so far. -/
def elabOnce (env : Env) (p : Pos) (n : String) (qs : List Param) (e : Expr) (ty : OExp × OExp) (vs : List String)
    (fs : List Form) (objs : Objs) (specs : List Once) : EM (List (Obj × Obj × Bool) × Arg × St) := do
  let nv := vs.length
  let rigid := vs.map fun v => (v, OTy.base v)
  let env' := { env with objs }
  let ((r, os), st) ← (do
    let mut args : List Arg := []
    let mut os : List (Obj × Obj × Bool) := []
    for ((P, t, i), j) in (qs.zip fs).zipIdx do
      let some (x, y) := P.ty | throw ⟨p, s!"parameter '{P.name}' declares no type"⟩
      let s ← oty env rigid x; let u ← oty env rigid y
      let S ← objOf objs p s; let U ← objOf objs p u
      -- a family is the relation from its index (§e); either way the parameter takes its argument's form `t`
      let (A, B) ← match i with
        | some i =>
          let I := OTy.base (idxVar i)
          args := args ++ [.fam (.var p (nv + j) I (.prod s u) t) I s u]; pure (← objOf objs p I, .prod S U)
        | none => args := args ++ [.rel (.var p (nv + j) s u t) s u]; pure (S, U)
      os := os ++ [match t with
        | some true => (.prod A B, .prod A B, true) | some false => (A, B, true) | none => (A, B, false)]
    let r ← (mkDef env' n p qs (.rel e) (some ty)).apply p args
    -- a variable only the declared result names is rigid too, as `mkDef` leaves it to the use
    let (s, u) := match r with | .rel _ s u => (s, u) | .fam _ _ a b => (a, b)
    declared env' p n rigid ty s u
    settleOpen env' p [r.plain.1]
    settleUses
    pure (r, os) : M (Arg × List (Obj × Obj × Bool))).run { fixes := nv + qs.length, specs, objs }
  pure (os, r, st)

/-! ### A row of `prims` at its objects -/

-- `deriving ToExpr` refuses `Obj.fix`'s nested, indexed `PF Obj`; the index `b` is a runtime Bool, so the proof field
-- `b = (x || y)` is `Eq.refl b`, which the kernel accepts because `x || y` reduces to `b` on literals.
open Lean in
mutual
def objExpr : Obj → Lean.Expr
  | .atom t => mkApp (mkConst ``Rel.Obj.atom) (toExpr t)
  | .prod a b => mkApp2 (mkConst ``Rel.Obj.prod) (objExpr a) (objExpr b)
  | .arr b => mkApp (mkConst ``Rel.Obj.arr) (objExpr b)
  | .sum a b => mkApp2 (mkConst ``Rel.Obj.sum) (objExpr a) (objExpr b)
  | .one => mkConst ``Rel.Obj.one
  | .fix F => mkApp (mkConst ``Rel.Obj.fix) (pfExpr F)
  | .set b => mkApp (mkConst ``Rel.Obj.set) (objExpr b)
  | .nonEmpty b => mkApp (mkConst ``Rel.Obj.nonEmpty) (objExpr b)
  | .vec n b => mkApp2 (mkConst ``Rel.Obj.vec) (mkNatLit n) (objExpr b)
  | .bag b => mkApp (mkConst ``Rel.Obj.bag) (objExpr b)
def pfExpr : {c : Bool} → Rel.Lang.PF Obj c → Lean.Expr
  | _, .one => mkApp (mkConst ``Rel.Lang.PF.one) (mkConst ``Rel.Obj)
  | _, .const A => mkApp2 (mkConst ``Rel.Lang.PF.const) (mkConst ``Rel.Obj) (objExpr A)
  | _, .X i => mkApp2 (mkConst ``Rel.Lang.PF.X) (mkConst ``Rel.Obj) (toExpr i)
  | c, .sum (a := a) (b := b) f g _ => mkAppN (mkConst ``Rel.Lang.PF.sum)
    #[mkConst ``Rel.Obj, toExpr a, toExpr b, toExpr c, pfExpr f, pfExpr g, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr c)]
  | c, .prod (a := a) (b := b) f g _ => mkAppN (mkConst ``Rel.Lang.PF.prod)
    #[mkConst ``Rel.Obj, toExpr a, toExpr b, toExpr c, pfExpr f, pfExpr g, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr c)]
end
open Lean in instance : ToExpr Obj := ⟨objExpr, mkConst ``Rel.Obj⟩
open Lean in deriving instance ToExpr for MVarId
-- `deriving ToExpr` refuses `OTy.fix`'s nested, indexed `PF OTy`, as it does `Obj.fix`'s (`objExpr`)
open Lean in
mutual
def otyExpr : OTy → Lean.Expr
  | .base n => mkApp (mkConst ``Rel.Lang.OTy.base) (toExpr n)
  | .prod a b => mkApp2 (mkConst ``Rel.Lang.OTy.prod) (otyExpr a) (otyExpr b)
  | .sum a b => mkApp2 (mkConst ``Rel.Lang.OTy.sum) (otyExpr a) (otyExpr b)
  | .arr a => mkApp (mkConst ``Rel.Lang.OTy.arr) (otyExpr a)
  | .set a => mkApp (mkConst ``Rel.Lang.OTy.set) (otyExpr a)
  | .mv m => mkApp (mkConst ``Rel.Lang.OTy.mv) (toExpr m)
  | .fix F => mkApp (mkConst ``Rel.Lang.OTy.fix) (pfOtyExpr F)
def pfOtyExpr : {c : Bool} → Rel.Lang.PF OTy c → Lean.Expr
  | _, .one => mkApp (mkConst ``Rel.Lang.PF.one) (mkConst ``Rel.Lang.OTy)
  | _, .const A => mkApp2 (mkConst ``Rel.Lang.PF.const) (mkConst ``Rel.Lang.OTy) (otyExpr A)
  | _, .X i => mkApp2 (mkConst ``Rel.Lang.PF.X) (mkConst ``Rel.Lang.OTy) (toExpr i)
  | c, .sum (a := a) (b := b) f g _ => mkAppN (mkConst ``Rel.Lang.PF.sum)
    #[mkConst ``Rel.Lang.OTy, toExpr a, toExpr b, toExpr c, pfOtyExpr f, pfOtyExpr g, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr c)]
  | c, .prod (a := a) (b := b) f g _ => mkAppN (mkConst ``Rel.Lang.PF.prod)
    #[mkConst ``Rel.Lang.OTy, toExpr a, toExpr b, toExpr c, pfOtyExpr f, pfOtyExpr g, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr c)]
end
open Lean in instance : ToExpr OTy := ⟨otyExpr, mkConst ``Rel.Lang.OTy⟩
open Lean in deriving instance ToExpr for Rel.Db.CsvShape

open Lean in def oE (A : Obj) : Lean.Expr := toExpr A
open Lean in def uE (n : USize) : Lean.Expr := mkApp (mkConst ``USize.ofNat) (toExpr n.toNat)
open Lean in def g (n : Lean.Name) (as : Array Lean.Expr) : Lean.Expr := mkAppN (mkConst n) as

/-- The row a spine of `arg`s is headed by, and its relations in order. -/
def primOf : {A B : Obj} → Tm A B → Option (Prim × List Res)
  | _, _, .prim r => some (r, [])
  | _, _, .arg f x => (primOf f).map fun (r, xs) => (r, xs ++ [⟨_, _, x⟩])
  | _, _, _ => none

/-- The type `Rel A B` of a code of `t : Tm A B`. -/
def fnTy (t : Res) : Lean.Expr := g ``Rel.Rel #[oE t.1, oE t.2.1]

/-- The wrappers a row's constant runs under (`GenK.ofVals` …), tried in order. -/
def primWrappers : List Lean.Name :=
  [``GenK.ofVals, ``GenK.after, ``GenK.elems, ``GenK.testVals, ``GenK.testAfter, ``GenK.stepAfter, ``GenK.ofRel,
   ``GenK.onKeys, ``GenK.ofRel2]

open Lean Meta in
/-- `c` at fresh metavariables: those whose type `sel` picks are `hs` in order (each given with its type), and `ok`
    holds of all of them and the type; none when a type differs or one is left open. The one rule by which `primE`
    fits a wrapper and a row's constant. -/
def fitConst (c : Lean.Name) (sel : Lean.Expr → MetaM Bool) (hs : Array (Lean.Expr × Lean.Expr))
    (ok : Array Lean.Expr → Lean.Expr → MetaM Bool) (args : List Lean.Expr := []) :
    MetaM (Option Lean.Expr) := withoutModifyingState do
  let k := mkAppN (← mkConstWithFreshMVarLevels c) args.toArray
  let (ms, _, ty) ← forallMetaTelescope (← inferType k)
  let ps ← ms.filterM fun m => do sel (← inferType m)
  unless ps.size == hs.size do return none
  for (m, x, t) in ps.zip hs do
    unless ← isDefEq (← inferType m) t do return none
    let .mvar id := m | throwError "fitConst: a binder of `{c}` is no metavariable: {m}"
    id.assign x
  unless ← ok ms ty do return none
  let v ← instantiateMVars (mkAppN k ms)
  return if v.hasMVar then none else some v

open Lean Meta in
/-- A binder of a row's constant that is no relation: an object or a size, solved by unification (`primE`). -/
def objOrSize (t : Lean.Expr) : MetaM Bool := return (← whnfR t).isConstOf ``Obj || (← whnfR t).isConstOf ``USize

open Lean Meta in
/-- Row `r`'s constant at `A ⟶ B` given its relations `xs` (codes with their types), under the first wrapper it
    fits: the wrapper's `Rel` parts are `xs`, its function's explicit binders the constant's that are relations (not
    `objOrSize`), every other solved by unifying the types. The constant is the row's
    `kernRows` operator. -/
def primE (r : Prim) (A B : Obj) (xs : Array (Lean.Expr × Lean.Expr)) : MetaM (Option Lean.Expr) := do
  let some (c, args) := kernRows.lookup r.sym | return none
  let w? ← primWrappers.findSomeM? fun w => fitConst w (fun t => pure (t.isAppOf ``Rel.Rel)) xs fun ws wty => do
    let some f := ws.back? | return false
    unless ← isDefEq wty (g ``Rel.Rel #[oE A, oE B]) do return false
    let v? ← forallTelescope (← instantiateMVars (← inferType f)) fun ys body => do
      let es ← ys.filterM fun y => return (← getFVarLocalDecl y).binderInfo.isExplicit
      let some v ← fitConst c (fun t => return !(← objOrSize t)) (← es.mapM fun y => return (y, ← inferType y))
          (fun _ ty => isDefEq ty body) args | return none
      some <$> mkLambdaFVars ys v
    let some v := v? | return false
    isDefEq f v
  if w?.isSome then return w?
  -- a constant that is itself a code of its relations, any number of them (`GenK.foldI`): its `Rel` binders are
  -- `xs`, its objects solved by unifying; tried last, so no wrapper's fit changes
  fitConst c (fun t => pure (t.isAppOf ``Rel.Rel)) xs (fun _ ty => isDefEq ty (g ``Rel.Rel #[oE A, oE B]))
      args

/-- Each fit `primFit` made, by row, objects and its relations' types. Process-wide rather than in the environment:
    the fit reads only this library's constants, and a backtracking elaborator (`restore`) would drop an env's. -/
initialize primMemo : IO.Ref (Std.HashMap (String × Lean.Expr × Lean.Expr × Array Lean.Expr) (Option Lean.Expr)) ←
  IO.mkRef {}

open Lean Meta in
/-- Row `r` at `A ⟶ B` fitted once per relation types `ts` (`primE` at fresh relations), closed over the relations:
    `fun xs => e`, applied by `Expr.beta`. Every caller goes through it, so a program pays per distinct instance, not
    per occurrence. -/
def primFit (r : Prim) (A B : Obj) (ts : Array Lean.Expr) : MetaM (Option Lean.Expr) := do
  let k := (r.sym, oE A, oE B, ts)
  if let some v := (← primMemo.get)[k]? then return v
  let v ← withLocalDeclsDND (ts.map (`x, ·)) fun xs => do
    match ← primE r A B (xs.zip ts) with | some e => some <$> mkLambdaFVars xs e | none => pure none
  primMemo.modify (·.insert k v); pure v

open Lean Meta in
/-- Each row in `t` fits its constant at its objects (`primFit`), its relations variables of their types. A row at an
    object variable's placeholder (`varObj`) that its constant reads at `.long` (`sum` at `[β]`) does not, and that
    is how `once` finds the variable a number object. -/
partial def primsFit {A B : Obj} (t : Tm A B) : MetaM Bool := do
  let some (r, as) := primOf t | t.inner.allM fun ⟨_, _, c⟩ => primsFit c
  pure (← primFit r A B (as.toArray.map fnTy)).isSome <&&> as.allM fun ⟨_, _, c⟩ => primsFit c

/-- The placeholders of a constant of `n` with `k` object variables in `env`: atoms no object in scope is stored at,
    one per variable, or the definition is refused by name. A refusal of the definition, not of one form of it, so
    `callDef` checks it where its fallback to the expansion cannot swallow it. -/
def placeholdersFor (env : Env) (p : Pos) (n : String) (k : Nat) : Except Err (List Rel.QAtomicType) := do
  let ph := placeholdersOf env.objs
  if ph.length < k then
    throw ⟨p, s!"`{n}` has {k} object variables, and only {ph.length} atoms no object in scope is stored at " ++
      s!"stand for them ({ph.map atomName})"⟩
  pure ph

/-- An object variable built at the same kind of placeholder as a generic definition body. -/
def placeholderInfo (v : String) (obj : Obj) : ObjInfo :=
  { ty := .base v, obj, ovar := true }

/-- `n(qs) ≜ e : ty` built once (`elabOnce`); a body that needs keys stays a plan on them, and one that builds no
    relation but tests on pairs is its pair test (`test`, §a). A variable is generic (`varObj`) when the body builds
    with it an object of its own, else `.long`, a number object (`succ`, `sum` …). A body that does not build so is
    an error. `k` its registry key, `c` its constant, `fs` its parameters' forms; with the constants built so far
    and on the way (`specs`). -/
def once (env : Env) (p : Pos) (n : String) (qs : List Param) (e : Expr) (ty : OExp × OExp) (vs : List String)
    (k c : Lean.Name) (fs : List Form) (nb : List (Bool × Bool)) (specs : List Once) :
    EM (Option Once × List Once) := do
  -- per variable: generic over its object, and given its universe; one the call puts an unbounded number object at
  -- is `num`, one it puts an initial segment of ℕ at is `seg` (`nb`), so a row with a `dfn` there runs fused
  -- (`build`), as it does outside a body
  -- a `⟨θ ↦ …⟩` over a variable of `vs` has no object until a use solves it (`eachWords`): no constant, each use
  -- builds its expansion at the call's objects
  if (e.eachVars ++ ty.1.eachVars ++ ty.2.eachVars).any (· ∈ vs) then return (none, specs)
  -- a body that reads the dictionary orders by its objects (`symOrd`), which a constant built at the variables' placeholders
  -- does not know: each use builds its expansion at the call's objects
  if !vs.isEmpty && env.dict.any fun d => qs.any (·.name == d) then return (none, specs)
  let ph ← liftExcept (placeholdersFor env p n vs.length)
  let run (fl : List (Bool × Bool)) (deferred := false) : EM (Once × List Once) := do
    let objs := vs.zipIdx.map (fun (v, k) =>
      let (gen, uni) := fl.getD k (false, true)
      let obj := if gen then (varObj ph k).getD .long else .long
      let (num, seg) := nb.getD k (false, false)
      (v, { placeholderInfo v obj with uniVar := if uni then some k else none, num, seg, deferred })) ++ env.objs
    let (os, r, st) ← elabOnce env p n qs e ty vs fs objs specs
    let (q, _, _) := r.plain
    let gen := fl.map (·.1)
    -- a family that does not build whole (its index has no universe) builds keyed, run on the (key, source) pairs
    let kq := match r with | .fam q i a b => some (keyed i q a b) | .rel .. => none
    let mk (res : Res) (den : Except Err Res) (tst kf : Bool) : Once × List Once :=
      ({ key := k, const := c, gen, ph, params := os, forms := fs.map (·.1), res, den, tst, kf }, st.specs)
    -- a term whose rows do not fit their objects (`primsFit`) does not build
    let fits (x : Except Err Res) : EM (Except Err Res) := do
      if let .error e := x then e.user (pure ())
      if let .ok ⟨A, B, t⟩ := x then unless ← primsFit t do
        return .error ⟨p, s!"`{n}`: a row fits none of {primWrappers} at {oE A} → {oE B}"⟩
      pure x
    let mc ← Lean.getMCtx
    let dv := q.demVars; let δ : Dem := (dv.contains ·)
    -- each form built to run (`calls` false) and, the one that runs, again for its denotation (`calls` true)
    let whole (cl : Bool) := build objs mc p false cl δ q
    let keyedB (cl : Bool) := kq.map fun kx => let kδ : Dem := (kx.demVars.contains ·); build objs mc p false cl kδ kx
    let tst (cl : Bool) := (test objs mc p false cl δ q).map fun ⟨A, B, t⟩ => (⟨.prod A B, .prod A B, t⟩ : Res)
    let forDen (x : Option (Except Err Res)) : EM (Except Err Res) := match x with
      | some (.error e) => e.user (pure (.error e))
      | some x => pure x
      | none => throw ⟨p, .internal s!"`{n}`: its keyed form built to run and not for its denotation"⟩
    match ← fits (whole false), ← (keyedB false).mapM fits, ← fits (tst false) with
    | .ok res, _, _ => pure (mk res (← forDen (some (whole true))) false false)
    | .error _, some (.ok res), _ => pure (mk res (← forDen (keyedB true)) false true)
    | .error _, _, .ok res => pure (mk res (← forDen (some (tst true))) true false)
    | .error err, _, .error _ => throw err
  let mut fl := vs.map fun _ => (false, true)
  -- a body that does not build with every variable `.long` but builds with the number checks on its variables left
  -- to each use (`ObjInfo.deferred`) is well formed and has no constant: each use builds its expansion at the call's
  -- objects, where those checks run (monomorphised, `Pre.call`'s `alt`); a body that fails both is refused with `err`
  let some first ← tryCatch (some <$> run fl) fun err => err.user do
      discard <| tryCatch (run fl (deferred := true)) fun e => e.user (throw { err with msg := err.msg.map (· ++ s!"; with the number checks left to each use: {e.msg}") })
      pure none
    | return (none, specs)
  let mut out := first
  -- with every variable `.long` the body built above, so one whose own object fails the build is a number object;
  -- one that builds without its universe takes the routes run on demand or tested on pairs, which every object has,
  -- where its universe would refuse a call at an array (§a)
  for i in List.range vs.length do
    for b in [(true, false), (true, true)] do
      -- a body that built stays built: a pair test runs nowhere (`build`'s `.call`)
      if let some o := (← tryCatch (some <$> run (fl.set i b)) fun e => e.user (pure none)) then if o.1.tst ≤ out.1.tst then fl := fl.set i b; out := o; break
  pure (some out.1, out.2)

/-- `n(qs) ≜ e : ty`, defined at `dp` in `env`, `c` its constant, `vs` its object variables, `d` its expansion:
    each use is a call (`Pre.call`) of the constant of `n` at its arguments' forms (`Form`, module design §5 M): an
    argument that closes on its source is passed closed, one that does not but tests on pairs as its pair test
    (§a), a family as the relation `I ⟶ A×B`, its index an object variable of the constant (§e). That constant is
    the registry's (`calls`) or one built so far (`St.specs`); else it is built here (`once`), named its key when
    `n` is the program `emitter`'s, else under `emitter`. The expansion gives the call's type and is what the
    analyses read. -/
def callDef (env : Env) (dp : Pos) (n : String) (qs : List Param) (e : Expr) (ty : OExp × OExp) (vs : List String)
    (c emitter : Lean.Name) (calls : Lean.Name → Option Once) (cs : List (String × String)) (d : Def) : Def :=
  { d with apply := fun p as => do
      let r ← d.apply p as
      let (bs, m) ← (qs.zip as).foldlM (fun (bs, m) (P, a) => do
        let (b, j, m) ← bind env p P a m; pure (bs ++ [(b.2, j)], m)) (([], []) : List (Arg × Option OTy) × List (String × OTy))
      -- an argument that needs keys (`≠`) is read on its source's universe, as a top-level term is (`top`); the
      -- universe is looked up at `build`, in the objects of the program making the call, not of the one defining `n`
      let why := s!"`{c}`'s argument runs in no form it takes: closed, on demand or tested on pairs"
      -- a variable only the declared result names is fixed by the result's type, as `declared` fixes it; first, so
      -- the arguments' objects are as solved as the use makes them when their forms are tried below
      let m ← vs.foldlM (fun m v => do if (m.lookup v).isSome then pure m else return (v, ← fresh) :: m) m
      let (s, t) := match r with | .rel _ s t => (s, t) | .fam _ _ a b => (a, b)
      unify p "" s (← oty env m ty.1); unify p "" t (← oty env m ty.2)
      let mut ix : Array OTy := #[]
      let mut fs : List Form := []
      let mut xs : List (Pre × Bool) := []
      -- the forms with each argument that needs keys passed on demand (`fsL`, `xsL`): tried first, see below
      let mut fsL : List Form := []
      let mut xsL : List (Pre × Bool) := []
      for (b, j?) in bs do
        let (x, a, a') := b.plain
        -- an argument whose objects only the use's context solves, after this call returns, has no form yet: the
        -- use is the expansion, which reads the arguments where `build` has every object solved. Its type's objects,
        -- and those inside it that `settleOpen` settles last (a literal's, `nil`'s source): a form chosen before
        -- reads a literal at no object, in a generic body (`litTy`) or not
        -- all read off what `x` computes: a variable of a call's body (`callOf`) is its argument (`St.args`)
        let mc ← Lean.getMCtx; let xe := (← get).expand x
        let inner := xe.lits.flatMap (fun (_, s, t, _, _) => [s, t]) ++ xe.openSrcs.map (·.1)
        if ([a, a'] ++ inner).any fun o => !(zonk mc o).mvs.isEmpty then return r
        let (ix', k?) ← idxClass ix j?; ix := ix'
        -- the first form the argument (a family: its relation from the index) builds in: closed, run on demand,
        -- tested on pairs; else closed, whose build reports why
        let st ← get; let mc ← Lean.getMCtx
        let δ : Dem := (xe.demVars.contains ·)
        let bx := build st.objs mc p false false δ xe
        let f : Option Bool :=
          if (build st.objs mc p false false δ (Pre.close p xe a why)).toOption.isSome then none
          else if bx.toOption.isSome then some false
          else if (test st.objs mc p false false δ xe).toOption.isSome then some true else none
        fs := fs ++ [(f, k?)]; xs := xs ++ [(if f.isNone then Pre.close p x a why else x, f == some true)]
        -- closed, an argument that needs keys would be read on its source's whole universe (`closeRes`); on demand it
        -- runs bounded by what the body composes it with, as the inlined body runs it
        let fl := match bx with | .ok ⟨_, _, t⟩ => if t.dem δ [] then some false else f | .error _ => f
        fsL := fsL ++ [(fl, k?)]; xsL := xsL ++ [(if fl.isNone then Pre.close p x a why else x, fl == some true)]
      let some us := vs.mapM (m.lookup ·) | throw ⟨p, .internal s!"`{c}` has an object variable no type names"⟩
      -- the variables this call puts an unbounded number object at: the constant is built at them (`once`); an
      -- object still open here stays open in the call, so `build` knows the constant did not see it (`.call`)
      let mc ← Lean.getMCtx; let objs := (← get).objs
      let us := us.map (zonk mc)
      let nb := us.map (numSeg objs)
      let get? (fs : List Form) : M (Option Once) := do
        let key := formKey c fs nb
        match calls key, (← get).specs.find? (·.key == key) with
        | some o, _ | none, some o => pure (some o)
        | none, none => do
          -- a callee of another program is built in this one under `emitter`, keyed by its name past the root both share
          -- (`listFix.prelude.fold1.form…`), not its full name, which doubled the root (`listFix.Rel.Programs.prelude…`)
          let root := (emitter.components.zip key.components).takeWhile (fun (a, b) => a == b) |>.foldl (· ++ ·.1) .anonymous
          let k := if c.getPrefix == emitter then key else emitter ++ key.replacePrefix root .anonymous
          let vs := vs ++ (List.range ix.size).map idxVar
          -- too few placeholders refuses the definition (an index variable counts), so it is not swallowed below
          let _ ← liftExcept (placeholdersFor env dp n vs.length)
          -- a body that does not build alone at these forms (a family it reads whole, which only the use's
          -- context keys, §e) is no constant: the use is the expansion, whose build reports any error in its words
          match ← (once env dp n qs e ty vs key k fs nb (← get).specs).run with
          | .ok (some o, specs) => modify (fun st => { st with specs := specs ++ [o] }); pure (some o)
          | .ok (none, _) | .error _ => pure none
      -- the arguments that need keys on demand where the body builds so (it composes them with what bounds them),
      -- else closed on their sources' universes, where a body that reads them whole needs them
      let (o?, ys) ← if fsL == fs then pure (← get? fs, xs) else match ← get? fsL with
        | some o => pure (some o, xsL)
        | none => pure (← get? fs, xs)
      let some o := o? | return r
      -- a call's body sees only the variables its call binds (`Code.args`): one read beyond them would run as `𝟘`;
      -- checked here, where the fallback to the expansion cannot swallow it
      let free := o.res.2.2.fv.eraseDups.filter (!o.binds.contains ·)
      unless free.isEmpty do
        throw ⟨p, .internal s!"`{o.const}`'s body reads the variables {free}, which its call binds not ({o.binds})"⟩
      xs := ys
      let { const := k, vars := fl, tst, kf } := sigOf o
      -- `n(ps)° = n(ps)` a theorem of its program (`convs cs`): its own converse, the constant `k` itself; any other
      -- converse is the one `convTm` derives from the body (`Tm.call`), whatever the theorems say. A law another program
      -- states of `n` applies to that program's terms only (`#rel_compile` reads them with it), so every importer builds
      -- `n`'s calls alike
      let own := match cs.lookup n with | some n' => if n' == n then some k else none | none => none
      let (ks, ph, t, cv) := (o.binds, o.ph, o.res, own <|> convOf o)
      let us := us ++ ix.toList
      unless us.length == fl.length do
        throw ⟨p, .internal s!"`{k}` has {fl.length} object variables in the registry, {us.length} here"⟩
      let (q, a, b) := r.plain
      let call := Pre.call p k (us.zip fl) (xs.map (·.1)) (xs.map (·.2)) q a b ks ph t cv tst
      match r, kf with
      | .rel .., _ => pure (.rel call a b)
      | .fam _ i x y, false => pure (.fam call i x y)
      -- the constant `K : I×x ⟶ y` as the family `I ⟶ x×y`: the identity family then `K` (`compSh`), which
      -- `keyed` reads back as `⟨π₁,π₂𝟙⟩K`, so a use keys it as it keys any lifted composite
      | .fam _ i x y, true =>
        let call := Pre.call p k (us.zip fl) (xs.map (·.1)) (xs.map (·.2)) (keyed i q x y) (.prod i x) y ks ph t cv tst
        pure (.fam (compSh i x x (liftConst i p (.id x) x x).1 call) i x y) }

/-- A top-level term, `r` its elaboration `e` with the objects `st`: closed on its source's universe when it needs
    keys, refused where that object has none, unless `den`: a term typed for its denotation only, never run. A `part`
    (a citation's argument) stands for a part of a step, which is never closed, so it is built open. -/
def top (env : Env) (mc : Lean.MetavarContext) (p : Pos) (e : Expr) (r : Arg) (den : Bool := false)
    (part : Bool := false) : Except Err Top := do
  let (q, s, t) := r.plain
  let δ : Dem := (q.demVars.contains ·)
  -- a denotation-only term is never run, so where its source has no universe it has no left context to key on
  let generic := (zonk mc s).bases.any fun n => (env.objs.lookup n).any (·.fullUniverse)
  let open_ := den && (part || generic || (uniOf env.objs (zonk mc s)).isNone)
  let ⟨A, B, tm⟩ ← build env.objs mc p den false δ (if open_ then q else .close p q s noLeft)
  if den || !tm.dem δ [] then pure (⟨A, B, tm⟩, zonk mc s, zonk mc t) else throw ⟨p, s!"{e.show}: {zonk mc s} has no universe; compose a set of its elements before it (§a)"⟩

def unifySides (p : Pos) (r r' : Arg) : M Unit := do
  let (_, s, t) := r.plain; let (_, s', t') := r'.plain
  let mc ← Lean.getMCtx
  try unifyC p "" s' s; unifyC p "" t' t
  catch _ => throw ⟨p, s!"check: the sides have types {zonk mc s} ⟶ {zonk mc t} and {zonk mc s'} ⟶ {zonk mc t'}"⟩

def buildCheck (env : Env) (mc : Lean.MetavarContext) (p : Pos) (e f : Expr) (eq : Bool) (r r' : Arg)
    (den : Bool := false) : Except Err Chk := do
  let (⟨A, B, R⟩, s, t) ← top env mc p e r den
  let (⟨A', B', S⟩, s', t') ← top env mc p f r' den
  if h : A' = A ∧ B' = B then pure (p, e.show, f.show, eq, s, t, ⟨A, B, R, h.1 ▸ h.2 ▸ S⟩)
  else throw ⟨p, s!"check: the sides have types {s} ⟶ {t} and {s'} ⟶ {t'}"⟩

/-- `check e = f` at `p` (`⊑` when `eq` is false), with the two sides elaborated at one type. -/
def checkOf (env : Env) (p : Pos) (e f : Expr) (eq : Bool) (specs : List Once) : EM (Chk × List Once) := do
  let ((r, r'), st) ← (do
    let r ← elabE env none e; let r' ← elabE env none f
    unifySides p r r'
    settleOpen env p [r.plain.1, r'.plain.1]
    settleUses
    pure (r, r') : M (Arg × Arg)).run { specs, objs := env.objs }
  return (← buildCheck env (← Lean.getMCtx) p e f eq r r', st.specs)

/-- Instantiate the cited signature with fresh objects and use its parameter types to elaborate the arguments. -/
def citationArgs (env : Env) (p : Pos) (r : Arg) (sig? : Option ThmSig) (xs : List Expr) :
    M (List Arg × List (OTy × QAtomicType)) := do
  let some sig := sig? | return (← elabArgs env none [] xs, [])
  unless xs.length == sig.params.length do
    throw ⟨p, s!"the citation expects {sig.params.length} arguments, found {xs.length}"⟩
  let os ← sig.vars.mapM fun _ => fresh
  let vs := (sig.vars.map (·.1)).zip os
  -- a variable inside a `fix F` too: left as its name, `objOf` reads it `.long`, not the caller's object
  let inst := OTy.subst (vs.lookup ·)
  -- The arguments fix the objects they name; the step's whole type only fills what they leave open, and only when it
  -- agrees, since the law may rewrite a part of the step (`inr [c, flip] : B ⟶ B` inside `even _ : T ⟶ B`); the
  -- objects still open are matched against the rewritten part (`certifyCalc`'s `opens`).
  let args ← (xs.zip sig.params).mapM fun (x, a, b) => do
    let arg ← elabE env none x
    let (_, s, t) := arg.plain
    if let some a := a then unify x.pos "the cited argument's source" s (inst a)
    if let some b := b then unify x.pos "the cited argument's target" t (inst b)
    pure arg
  let (_, s, t) := r.plain
  let mc ← Lean.getMCtx
  let opens := (zonk mc s).mvs ++ (zonk mc t).mvs
  let own := (os.flatMap (zonk mc · |>.mvs)).filter (!opens.contains ·)
  let saved ← save
  -- the fill gives the citation's objects only: an object the step leaves open agrees with any guess, and a guess
  -- there would fix what the law holds at every value of (`nil L(S) = nil` at any source of `nil`); nor may it give a
  -- citation's object one built on such an object (`nil`'s source `A×X` from the step `π₁ nil L(S)`: the law is a part)
  let ok ← pure ((← defEq s (inst sig.source)) && (← defEq t (inst sig.target)))
  let mc ← Lean.getMCtx
  unless ok && opens.all (fun m => match zonk mc (.mv m) with | .mv m' => !own.contains m' | _ => false) &&
      own.all (fun m => (zonk mc (.mv m)).mvs.all (!opens.contains ·)) do restore saved
  pure (args, os.zip (sig.vars.map (·.2)))

/-- Elaborate a certificate over one signature, with the parameter objects first and the open objects inferred
    in the statement, premises and chain after them. All links share the statement's type. -/
def theoremChecks (env : Env) (p : Pos) (n : String) (ps : List Param) (e f : Expr) (eq : Bool)
    (hs : List (Pos × Expr × Expr × Bool)) (steps : List (Pos × Expr × List Expr × Option ThmSig))
    (specs : List Once) :
    EM (ThmChecks × List Once) := do
  let vs := (paramVars ps).eraseDups
  let ph ← liftExcept (placeholdersFor env p n vs.length)
  let objects (vs : List String) (atoms : List QAtomicType) : Objs :=
    vs.zipWith (fun v a => (v, { placeholderInfo v (.atom a) with fullUniverse := true })) atoms
  let env' := { env with objs := objects vs ph ++ env.objs, ovars := vs.map fun v => (v, .base v) }
  let (checks, st) ← (do
    let (params, env') ← bindSig env' ps (some p)
    let r ← elabE env' none e; let s ← elabE env' none f
    unifySides p r s
    let premises ← hs.mapM fun (q, a, b, _) => do
      let x ← elabE env' none a; let y ← elabE env' none b
      unifySides q x y
      pure (x, y)
    let links ← steps.mapM fun (q, x, xs, sig) => do
      let t ← elabE env' none x
      unifySides q r t
      -- the citation fills objects the step left open from its own type: a `∋` the step has is settled first
      settleMems q [t.plain.1] false
      let (args, os) ← if xs.isEmpty then pure ([], []) else citationArgs env' q t sig xs
      pure (q, x, t, xs.zip args, os)
    let terms := r :: s :: premises.flatMap (fun (x, y) => [x, y]) ++
      links.flatMap (fun (_, _, t, args, _) => t :: args.map (·.2))
    let (_, rs, rt) := r.plain
    settleOpen env' p (terms.map (·.plain.1)) (keep := do let mc ← Lean.getMCtx; pure ((zonk mc rs).mvs ++ (zonk mc rt).mvs))
    let mc ← Lean.getMCtx
    let st ← get
    let os := terms.flatMap fun t =>
      let (q, a, b) := t.plain
      a :: b :: q.foldShared fun x => (x.objects, x.kids)
    let live := (os ++ st.uses.flatMap (·.us.map (·.2))).flatMap fun o => (zonk mc o).mvs
    let openVars := st.made.reverse.filter live.contains
    let names := openVars.zipIdx.map fun (_, i) => s!"{n}#{i}"
    let ph ← liftExcept (placeholdersFor env p n (vs.length + names.length))
    for (m, v) in openVars.zip names do
      unify p "" (.mv m) (.base v)
    modify fun st => { st with objs := objects names (ph.drop vs.length) ++ st.objs }
    settleUses
    let env' := { env' with objs := (← get).objs }
    let mc ← Lean.getMCtx
    let statement ← buildCheck env' mc p e f eq r s true
    let premises ← (hs.zip premises).mapM fun ((q, a, b, k), x, y) =>
      buildCheck env' mc q a b k x y true
    let links ← (links.zip ((p, e, r) :: links.map (fun (q, x, t, _, _) => (q, x, t)))).mapM
        fun ((q, x, t, xs, os), _, y, u) => do
      let sides ← buildCheck env' mc q y x true u t true
      let args ← xs.mapM fun (x, arg) => return (← top env' mc x.pos x arg true true).1
      let objects ← os.mapM fun (o, a) => do
        let o := zonk mc o
        pure (← if o.mvs.isEmpty then some <$> objOf env'.objs q o else pure none, a)
      pure ({ sides, args, objects } : CalcLink)
    -- Some elaborated alternatives are discarded by `build`. They do not contribute objects to the goal.
    let used := ((statement :: premises ++ links.map (·.sides)).flatMap fun (_, _, _, _, _, _, ⟨A, B, r, s⟩) =>
      termAtoms ⟨A, B, r⟩ ++ termAtoms ⟨A, B, s⟩) ++ links.flatMap fun l =>
        l.args.flatMap termAtoms ++ l.objects.flatMap (fun (o, _) => o.toList.flatMap Obj.atoms)
    let keep (o : OTy) := let o := zonk mc o; if o.mvs.isEmpty then some o else none
    let params := params.map fun (_, s, t) => (keep s, keep t)
    let (_, _, _, _, source, target, _) := statement
    let vars := vs.zip ph ++ (names.zip (ph.drop vs.length)).filter (used.contains ·.2)
    pure { sig := { vars, params, source, target }, statement, premises, links, env := some env' } : M ThmChecks
    ).run { specs, objs := env'.objs, den := true }
  pure (checks, st.specs)

/-- The CSV columns of a side written `o` (IO design D), each with the labels that name it, outermost first, the
    object as written and as resolved. A schema's columns are its fields; a product's are its factors' columns, a factor
    that is a named object labelling its own (`Trade×(1+Quote)`: `Trade.sym` … `Quote.sym` …; `K×N`: `K`, `N`); a
    sum `1+S` (`Obj.opt`) is one column `1+V` per column `V` of `S`, labelled as `S`'s, so the `1` is every one of
    them null together; any other object is one column. `top`: `o` is the whole side, whose own name labels nothing.
    Each leaf also carries the `S` of the `1+S` it is a column of (a leaf that is itself a sum: its own right side),
    from which `Table.nullShape` decides its CSV shape. -/
def csvLeaves (env : Env) (o : OExp) (top : Bool) : EM (List (List String × OExp × OTy × OTy)) := do
  let t ← (oty env [] o).run' {}
  let own (t : OTy) : OTy := match t with | .sum _ s => s | t => t
  match o with
  | .name _ n =>
    let pre := if top then [] else [n]
    match env.obj? n with
    | some i => if i.cols.isEmpty then pure [(pre, o, t, own t)] else pure (i.cols.map fun (c, f) => (pre ++ [c], f.exp, f, own f))
    | none => pure [(pre, o, t, own t)]
  | .prod a b => return (← csvLeaves env a false) ++ (← csvLeaves env b false)
  | .sum a b =>
    let u ← (oty env [] a).run' {}
    let ub ← (oty env [] b).run' {}
    return (← csvLeaves env b top).map fun (ls, e, s, _) => (ls, .sum a e, .sum u s, ub)
  | _ => pure [([], o, t, own t)]

/-- The columns of an `input`'s or `output`'s type `A ⟶ B` (`what`: the statement), checked: the key's, none where
    `A` is the positions (a number object stored `.long`), then the value's; a schema object its columns, any other
    object the one column `key` or `val` (IO design A.1). For CSV the header is `csvLeaves`'s columns, named by their
    labels joined by `.`, or `key`, `val` where none labels them. Refused: an object variable, an undeclared object, a
    column twice; for CSV a column that is no atom, nullable atom or text, or that `Db.Csv.schema` refuses (C.3). Returned: `A`, `B`, the
    key's columns (`[]`: positions, whose `Schema.obj` is `.long`) and the value's as `Obj`s, and for CSV the header
    (`Db.CsvCols`: each column's atom and, for named elements, their names). -/
def ioCols (env : Env) (p : Pos) (what : String) (ty : OExp × OExp) (csv : Bool) :
    EM (Obj × Obj × Schema × Schema × Db.CsvCols) := do
  if let some v := (ty.1.vars ++ ty.2.vars).head? then
    throw ⟨p, s!"{what}: its type {OExp.arrow ty} has the object variable '{v}'; write a declared object there"⟩
  let side (o : OExp) (one : String) (key : Bool) : EM (Obj × Schema OTy) := do
    let t ← try (oty env [] o).run' {} catch e => throw ⟨e.pos, e.msg.map (s!"{what}: " ++ ·)⟩
    let i := match o with | .name _ n => env.obj? n | _ => none
    pure (← liftExcept (objOf env.objs p t), match i with
      -- positions: the number object whose element is the row number (stored `.long`); any other key object is a
      -- key column, a keyed table (ruling H), whatever its atom
      | some i => if !i.cols.isEmpty then i.cols else if key && i.num && i.obj == .long then [] else [(one, t)]
      | none => [(one, t)])
  let (A, ks) ← side ty.1 "key" true
  let (B, vs) ← side ty.2 "val" false
  let cs := ks ++ vs
  if let .error m := Schema.check cs then throw ⟨p, s!"{what}: {m}"⟩
  -- each column's `Obj` is `objOf`'s, so `K.obj = A` and `S.obj = B` hold by construction
  let objs (S : Schema OTy) : EM Schema := S.mapM fun (c, t) => return (c, ← liftExcept (objOf env.objs p t))
  let (K, S) := (← objs ks, ← objs vs)
  let mut hdr : Db.CsvCols := []
  if csv then
    let elems (n : String) := ((env.obj? n).map (·.elems)).getD []
    let kl ← if ks.isEmpty then pure [] else csvLeaves env ty.1 true
    let leaves := kl.map ("key", ·) ++ (← csvLeaves env ty.2 true).map ("val", ·)
    for (one, ls, e, t, S) in leaves do
      let c := if ls.isEmpty then one else ".".intercalate ls
      let sh := Table.nullShape (← liftExcept (objOf env.objs p S))
      -- the column's shape by its declared type and its stored object together; which atoms each takes is `schema`'s
      let col : Option (Db.CsvShape × QAtomicType × List String) := match t, ← liftExcept (objOf env.objs p t) with
        | .base n, .atom a => some (.atom, a, elems n)
        -- `1`: its one element's name, the code `0` of a long column (`Table.csvEncs`)
        | .base n, .one => some (.atom, .i64, elems n)
        | .sum _ (.base n), .opt (.atom a) => some (sh, a, elems n)
        | .arr (.base n), .arr (.atom a) => some (.text, a, elems n)
        | _, _ => none
      let some (s, a, ns) := col
        | throw ⟨p, s!"{what}: column '{c}' is {e.show}; a CSV field holds an atom, a nullable atom `1+V` (`1` an \
            object of one element) or a text `[C]`; declare it a table directory (drop `csv`)"⟩
      hdr := hdr ++ [(c, s, a, ns)]
    if let .error m := Schema.check hdr then throw ⟨p, s!"{what}: {m}"⟩
    -- a symbol column is checked as its texts: `n.io` interns them into the program's dictionary (`Table.readCsvDict`)
    if let .error m := Db.Csv.symText hdr >>= Db.Csv.schema then throw ⟨p, s!"{what}: {m}"⟩
  pure (A, B, K, S, hdr)

/-- The term for each run-time name the terms `es` of a `check` or `print` (`what`) at `p` reach (IO design A.4),
    put in place by `Expr.subst`: an input its `where` item in `bs`, a run-time definition applied to the terms of
    its parameters: a variant program's replacement rule, as one use of the parametric definition. `rt`: the
    run-time names in statement order, each with its declared type and its parameters (`none`: an input). Refused:
    an input the terms reach that `bs` does not give, a `bs` name that is no input. -/
def bindIns (rt : List (String × Param × Option (List String))) (p : Pos) (what : String) (es : List Expr)
    (bs : List (String × Expr)) : Except Err (List (String × Expr)) := do
  for (x, _) in bs do
    unless rt.any fun (y, _, ys) => y == x && ys.isNone do
      let ins := rt.filter (·.2.2.isNone) |>.map fun (y, _) => s!"`{y}`"
      throw ⟨p, s!"{what}: `{x}` in its `where` is no input; a `where` here gives the table of an input " ++
        s!"(`input {x} : A ⟶ B from …`); the inputs in scope: {if ins.isEmpty then "none" else ", ".intercalate ins}"⟩
  -- each run-time name's inputs, and its term where every one of them is given
  let reach := rt.foldl (init := ([] : List (String × List String))) fun r (y, _, ys) =>
    r ++ [(y, match ys with | none => [y] | some ys => (ys.flatMap fun z => (r.lookup z).getD []).eraseDups)]
  -- a literal table stands where its input does at the input's declared type, so its words are read at the input's
  -- objects as a typed definition's are (`Expr.lit`'s `ty`)
  let σ := rt.foldl (init := ([] : List (String × Expr))) fun σ (y, P, ys) => match ys with
    | none => match bs.lookup y with
      | some (.lit q ps _) => σ ++ [(y, .lit q ps P.ty)]
      | some l => σ ++ [(y, l)]
      | none => σ
    | some ys =>
      if ys.all (σ.lookup · |>.isSome) then σ ++ [(y, Expr.app p y (ys.filterMap fun z => σ.lookup z))] else σ
  for y in es.flatMap (·.names) do
    if (rt.lookup y).isSome && (σ.lookup y).isNone then
      let x := (((reach.lookup y).getD []).find? (bs.lookup · |>.isNone)).getD y
      let ty := match rt.lookup x with | some (P, _) => P.ty.map OExp.arrow | none => none
      throw ⟨p, .user <| s!"{what} reaches the input `{x}`{if x == y then "" else s!" (through `{y}`)"}, which has no " ++
        s!"table at elaboration; give one: `{what} … where {x} ≜ " ++ "{…}`" ++
        (ty.map (s!", a table {·}")).getD ""⟩
  pure σ

/-- The spelling the statements use for the written name `y` (IO design A.2): an imported run-time name (in `rt` by its
    constant, `read`) its constant, which Lean's resolver reads in any scope; any other name as written. -/
def rtName (env : Env) (rt : Rt) (y : String) : String :=
  if (env.defs.lookup y).isSome || rt.any (·.1 == y) then y else match env.res y with
    | .ext e => if rt.any (·.1 == e.const.toString) then e.const.toString else y
    | _ => y

/-- The `where` items `bs` of a statement at `p`, each name spelled as `rtName` spells it; a name the resolver refuses
    (ambiguous between imports) is that refusal, as in an expression, not a name that is no input. -/
def rtBinds (env : Env) (rt : Rt) (p : Pos) (bs : List (String × Expr)) : Except Err (List (String × Expr)) :=
  bs.mapM fun (x, l) => match env.res x with
    | .bad true m => if (env.defs.lookup x).isSome || rt.any (·.1 == x) then pure (x, l) else throw ⟨p, m⟩
    | _ => pure (rtName env rt x, l)

/-- `e` with each imported run-time name it mentions spelled as `rtName` spells it. -/
def rtNamesE (env : Env) (rt : Rt) (e : Expr) : Expr :=
  e.subst (e.names.filterMap fun y => let c := rtName env rt y; if c == y then none else some (y, .name e.pos c))

structure LawRow where
  params : List String
  lhs : Expr
  rhs : Expr
  eq : Bool
  hyps : List (Expr × Option (Bool × Expr))

initialize relatorEvidence : Lean.SimplePersistentEnvExtension (Lean.Name × List LawRow)
    (Lean.NameMap (List LawRow)) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, laws) => m.insert n laws
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, laws) => m.insert n laws) m) {} }

structure RelatorObligation where
  env : Env
  pos : Pos
  name : String
  vars : List String

/-- The relator laws (AOP §5.1) that no theorem row of `prog` states for the definition `g` of the name of a parametric
    object with parameters `xs` (architecture §7): composition, mono, converse, and identity, `g(𝟙) = 𝟙` or, on the
    canonical values of a definition `c`, `c ⊑ g(𝟙)`, `ran(c) g(𝟙) ran(c) = ran(c)`, `𝟙 ⊑ c c°`. A row states a law when
    `Expr.match?` binds each law variable to a distinct parameter of the row; empty when every law is stated. -/
def relatorLaws (env : Env) (prog : Program) (g : String) (xs : List String)
    (leanRows : List LawRow := []) : List String :=
  -- a name read as its constant, so that `ran` is the prelude's whatever the scope spells it
  let head (y : String) : String := if (env.defs.lookup y).isSome then y else match env.res y with
    | .ext e => e.const.toString
    | _ => y
  let vars (v : String) := match xs with | [_] => [v] | _ => xs.map (v ++ ·)  -- `RA`, `RX`: one per parameter
  let (rs, ss) := (vars "R", vars "S")
  let nm (x : String) : Expr := .name {} x
  let G (as : List Expr) : Expr := .app {} g as
  let one : Expr := .op {} .id [] []
  let ones := G (rs.map fun _ => one)
  let ran (c : Expr) : Expr := .app {} (`Rel.Programs.prelude.ran).toString [c]
  let rows := leanRows ++ prog.filterMap fun
    | .«theorem» _ _ ps e f eq _ hyps .. => some ⟨ps.map (·.name), e, f, eq, hyps⟩
    | _ => none
  -- the bindings under which a row states `l = r` (`⊑` when not `eq`) if `hs`, each of `pv` a distinct parameter
  let states (vs pv : List String) (l r : Expr) (eq : Bool) (hs : List (Expr × Expr)) : List (List (String × Expr)) :=
    rows.filterMap fun ⟨ps, e, f, eq', hyps⟩ => do
        guard (eq == eq' && hs.length == hyps.length)
        let side (a b : Expr) : Option (List (String × Expr)) := do
          let σ ← l.match? head vs [] a
          let σ ← r.match? head vs σ b
          (hs.zip hyps).foldlM (fun σ ((x, y), (a, h)) => match h with
            | some (false, b) => x.match? head vs σ a >>= (y.match? head vs · b)
            | _ => none) σ
        let σ ← (side e f).orElse fun _ => if eq then side f e else none
        let ys := pv.filterMap fun v => match σ.lookup v with
          | some (.name _ y) => if ps.contains y then some y else none
          | _ => none
        guard (ys.length == pv.length && ys.eraseDups.length == ys.length)
        pure σ
  let law (vs : List String) (l r : Expr) (eq : Bool) (hs : List (Expr × Expr)) : List String :=
    if (states vs vs l r eq hs).isEmpty then
      ["`" ++ (if hs.isEmpty then "" else s!"if {", ".intercalate (hs.map fun (a, b) => s!"{a.show} ⊑ {b.show}")} then ") ++
        s!"{l.show} {if eq then "=" else "⊑"} {r.show}`"]
    else []
  let canon (c : Expr) : Bool :=
    !(states [] [] (.comp (.comp (ran c) ones) (ran c)) (ran c) true []).isEmpty &&
      !(states [] [] one (.comp c (.conv {} c)) false []).isEmpty
  let identity := if !(states [] [] ones one true []).isEmpty ||
      (states ["c"] [] (nm "c") ones false []).any fun σ => (σ.lookup "c").any canon then []
    else [s!"`{ones.show} = 𝟙`, or on the canonical values of a definition `c` the three rows `c ⊑ {ones.show}`, " ++
      s!"`ran(c) {ones.show} ran(c) = ran(c)` and `𝟙 ⊑ c c°`"]
  law (rs ++ ss) (G (rs.zipWith (fun r s => .comp (nm r) (nm s)) ss)) (.comp (G (rs.map nm)) (G (ss.map nm))) true [] ++
    law (rs ++ ss) (G (rs.map nm)) (G (ss.map nm)) false (rs.zipWith (fun r s => (nm r, nm s)) ss) ++
    law rs (G (rs.map (.conv {} ∘ nm))) (.conv {} (G (rs.map nm))) true [] ++ identity

def RelatorObligation.error (o : RelatorObligation) (missing : List String) : Err :=
  ⟨o.pos, s!"`{o.name}` is the relator of `obj {o.name}` only with its laws (AOP §5.1) proved, and no theorem row " ++
    s!"states {"; ".intercalate missing}: add each as `theorem <name>(…) : … by <lemma>`"⟩

/-- The declarations of `prog`, in order, from the environment `env`: each closed definition (no keys) with its
    core term, each `print` and `check` with its terms; nothing evaluated: a definition is in scope as its built
    term. A parametric definition is called where `calls` gives its constant `own.x`; else, when `emitting`, it is
    built once for `emit` (`once`) after the program is read, and called in the bodies built after it; else
    expanded at each use. `specs`: the constants built so far at the forms calls take (`callDef`), `emitter` the
    program that emits those built here; returned with the ones built here, the run-time names in scope after it
    (`rt₀` those of its imports), and the statements `n.io` runs (`Io`). -/
def walk (prog : Program) (env : Env) (wrap : String → Def → Def) (own : Lean.Name) (calls : Lean.Name → Option Once)
    (emitting : Bool) (emitter : Lean.Name) (specs : List Once) (imported : Bool := false) (rt₀ : Rt := [])
    (thmSigs : Lean.Name → Option ThmSig := fun _ => none) (check : Bool := true)
    (deferLaws : Option (IO.Ref (Array RelatorObligation)) := none) :
    EM (Env × List (String × Res) × List (String × Top) × List Chk × Thms × List Once × Rt × List Io ×
    List (String × Res) × List (String × Except Err Res)) := do
  let mut env := env
  let mut specs := specs
  -- each closed definition's term built for its denotation (`build`'s `calls`), for `Embed.genRel`; none in an import
  let mut dens : List (String × Except Err Res) := []
  let mut pend : List (Env × Pos × String × List Param × Expr × (OExp × OExp) × List String × Def) := []
  -- the definitions whose type has object variables and that read run-time names: not a table of their own (its type
  -- would be rigid), but a definition with those names as parameters, each use passing them (`n` ↦ `n(ys)`)
  let mut gen : List (String × List String) := []
  let mut ds : List (String × Res) := []
  -- the closed definitions that need keys, built but not run: each still states its `den` (`Embed.genRel`)
  let mut keyed : List (String × Res) := []
  let mut pr : List (String × Top) := []
  let mut cs : List Chk := []
  let mut ths : List (Pos × ThmChecks) := []
  let mut localSigs : List (String × ThmSig) := []
  -- a `calc` theorem whose chain did not elaborate as `check`s: where, and the error, for `certify` to list
  let mut bad : List (Pos × String) := []
  -- the run-time names in scope (IO design A.2): each input, and each definition whose body mentions one, a
  -- parameter of the statements after it that mention it; with its declared type and, for a definition, its own
  let mut rt : Rt := rt₀
  let mut io : List Io := []
  -- each closed definition that computes a whole table, with its type; each output's path
  let mut whole : List (String × (OExp × OExp)) := []
  let mut outs : List (String × Pos) := []
  -- a `check` is a claim about all inputs, so it needs its proof; one run on concrete input is a `test`. Every such
  -- check of the program is listed at once, so one build finds them all.
  let bare := prog.filterMap fun | .check p _ _ _ _ none => some p | _ => none
  if !imported then if let some p := bare.head? then
    throw ⟨p, s!"check at line {p.line}, col {p.col} states a claim with no proof: add `by <lemma>`, or write it as " ++
      s!"`test`" ++ if bare.length > 1 then s!" (all: {", ".intercalate (bare.map fun q => s!"{q.line}:{q.col}")})" else ""⟩
  for d in prog do
    -- an imported program's prints, checks, theorems and outputs ran where it was defined; only its scope is read
    if imported && (match d with | .print .. | .check .. | .test .. | .«theorem» .. | .output .. => true | _ => false) then
      continue
    match d with
    | .input p n ty csv path =>
      -- an imported program's input is the importer's (IO design A.2), read by the importer's `n.io`
      let (A, B, K, S, hdr) ← ioCols env p s!"input `{n}` from {if csv.isSome then "csv " else ""}\"{path}\"" ty csv.isSome
      -- a dictionary statement is bound to the dictionary the inputs before it grew: a CSV input after it interns
      -- texts it never sees, and an id of this column would have no rank
      if csv.isSome && hdr.any (fun (_, _, a, _) => a == .sym) then
        if let some d := io.findSome? fun | .dict d .. => some d | _ => none then
          throw ⟨p, s!"input `{n}` has a symbol column and comes after `dictionary {d}`, which is bound to the texts of " ++
            s!"the inputs before it; move `dictionary {d}` after `input {n}`"⟩
      rt := rt ++ [(n, ⟨n, some ty⟩, none)]
      io := io ++ [.input n A B K S (csv.map (·, hdr)) path]
    | .dict p n ty =>
      let (A, B, _, _, _) ← ioCols env p s!"dictionary `{n}`" ty false
      unless A == .atom .sym && B == .arr (.atom .char) do
        throw ⟨p, s!"dictionary `{n}`: its type {OExp.arrow ty} is the dictionary's `sym ⟶ text`; write an object of the \
          atom sym `obj S : sym` and a text `[C]`"⟩
      rt := rt ++ [(n, ⟨n, some ty⟩, none)]
      io := io ++ [.dict n A B]
      env := { env with dict := some n }
    | .output p n csv path =>
      let what := s!"output `{n}` to {if csv.isSome then "csv " else ""}\"{path}\""
      let n := rtName env rt n
      if let some q := outs.lookup path then
        throw ⟨p, s!"{what}: the output at line {q.line} writes \"{path}\" already; give each output a path of its own"⟩
      let ty ← match rt.lookup n, whole.lookup n with
        | some (P, _), _ => pure P.ty
        | none, some ty => pure (some ty)
        | none, none => throw ⟨p, if (env.defs.lookup n).isSome then
            s!"{what}: `{n}` computes no whole table: it has parameters or object variables, or needs keys (§a); " ++
              s!"output a definition at declared objects whose source has a universe, as `{n}` after a set of " ++
              "its sources"
          else s!"{what}: `{n}` is not defined before it; an output names a definition or an input of the program"⟩
      let some ty := ty | throw ⟨p, s!"{what}: `{n}` declares no type"⟩
      let (A, B, K, S, hdr) ← ioCols env p what ty csv.isSome
      io := io ++ [.output n A B K S (csv.map (·, hdr)) path (if (rt.lookup n).isSome then none else some (Parse.constOf own n))]
      outs := outs ++ [(path, p)]
    | .obj _ n (.pf xs body) =>
      -- a definition of the same name is the relator (architecture §7), so the derived one is not registered
      let given := prog.any fun | .defn _ m _ _ _ => m == n | _ => false
      env := { env with pfs := (n, (xs, body)) :: env.pfs,
                        defs := if given then env.defs else (n, ⟨xs.length, pfRelator env n xs body, []⟩) :: env.defs }
    | .obj _ n od =>
      -- an imported program's object is its constant's, so the importer's types name the same object (§2.3);
      -- an alias stays the object it stands for
      if imported then
        let c := (Parse.constOf own n).toString
        let i ← objInfo env c od
        env := { env with objs := (n, i) :: (c, i) :: env.objs }
      else env := { env with objs := (n, ← objInfo env n od) :: env.objs }
    | .defn p n ps b ty =>
      let sg (e : Expr) := let e := rtNamesE env rt e
        e.subst (e.names.filterMap fun y => (gen.lookup y).map fun xs => (y, .app e.pos y (xs.map (.name e.pos))))
      let b := match b with
        | .rel e => .rel (sg e)
        | .test e f => .test (sg e) (sg f)
      -- the run-time names the body mentions, not its own parameters: the parameters of a definition written with
      -- none, the existing parametric definition (IO design A.2)
      -- and the dictionary, where an order in the body may be at `sym` (`Elab.symOrd` reads `rank(D)`)
      let ordered := match b with | .rel e => e.ordered | .test e f => e.ordered || f.ordered
      let ys := rt.filter fun (y, _) =>
        ((match b with | .rel e => e.names | .test e f => e.names ++ f.names).contains y ||
          (env.dict == some y && ps.isEmpty && ordered)) && !ps.any (·.name == y)
      let ps ← match ys, ps, b with
        | [], _, _ => pure ps
        | _, [], .rel _ =>
          if ty.any fun (a, b) => !(a.vars ++ b.vars).isEmpty then gen := gen ++ [(n, ys.map (·.1))]
          else
            rt := rt ++ [(n, ⟨n, ty⟩, some (ys.map (·.1)))]
            io := io ++ [.defn n (Parse.constOf own n) (ys.map (·.1))]
          pure (ys.map (·.2.1))
        | (y, Y, _) :: _, _, _ => throw ⟨p, s!"`{n}` has parameters and mentions `{y}`, which has no table at " ++
            s!"elaboration; add the parameter `{y}{(Y.ty.map (s!" : {OExp.arrow ·}")).getD ""}` to `{n}` and pass " ++
            s!"`{y}` where `{n}` is used"⟩
      let missing := ps.any (·.ty.isNone) || match b with | .rel _ => ty.isNone | .test .. => false
      if missing then throw ⟨p, s!"`{n}` has no type; it is {← (inferSig env n ps b).run' {}}"⟩
      -- the relator of `obj n(xs)` (architecture §7): `n(S₁, …) : n(A₁, …) ⟶ n(B₁, …)` for `Sᵢ : Aᵢ ⟶ Bᵢ`, compared resolved
      if let some q := prog.findSome? (fun | .obj q m (.pf _ _) => if m == n then some q else none | _ => none) then
        let refuse {α : Type} (why : String) : EM α :=
          throw ⟨p, s!"`{n}` at line {p.line} is the relator of `obj {n}` at line {q.line}: {why}"⟩
        let (.rel _, some (a, b)) := (b, ty) | refuse "it is a test; a relator is a relation"
        let ab := ps.filterMap (·.ty)
        let want : OExp × OExp := (.app p n (ab.map (·.1)), .app p n (ab.map (·.2)))
        let vs := ((ab ++ [(a, b)]).flatMap fun (x, y) => x.vars ++ y.vars).eraseDups.map fun v => (v, OTy.base v)
        let (ok, _) ← (do pure ((← defEq (← oty env vs want.1) (← oty env vs a)) &&
          (← defEq (← oty env vs want.2) (← oty env vs b))) : M Bool).run { specs, objs := env.objs }
        unless ok do refuse s!"its type is {OExp.arrow (a, b)}, and the relator of its parameters' types is {OExp.arrow want}"
      -- a definition whose type names an object variable is generic whatever its parameters, none included: each
      -- use instantiates its variables, one only the result names from the use's expected type (`mkDef`, `callDef`)
      match ps, b, ty, ty.toList.flatMap fun (a, b) => a.vars ++ b.vars with
      | [], .rel e, ty, [] =>
        -- a literal body takes its declared type, as a literal argument takes its parameter's (`elabArgs`)
        let e := match e, ty with | .lit q ps none, some _ => .lit q ps ty | e, _ => e
        let (r, st) ← (do
          let k := (← Lean.getMCtx).mvarCounter
          let r ← elabE { env with foldOver := ← declaredSource env [] e ty } none e
          if let some ty := ty then let (_, s, t) := r.plain; declared env p n [] ty s t
          settleOpen env p [r.plain.1]
          let (q, s, t) := r.plain; generalise n p k [s, t] q
          settleUses
          pure r).run { specs, objs := env.objs }
        specs := st.specs
        let mc ← Lean.getMCtx; let (q, s, t) := r.plain
        let s := zonk mc s; let t := zonk mc t
        let each := wrap n (mkDef env n p [] (.rel e) ty)
        if s.poly || t.poly then env := { env with defs := (n, each) :: env.defs }; continue
        let q := if (uniOf env.objs s).isSome then Pre.close p q s noLeft else q
        let δ : Dem := (q.demVars.contains ·)
        let c := Parse.constOf own n
        let res@⟨_, _, tm⟩ ← match build env.objs mc p false false δ q, test env.objs mc p false false δ q with
          | .ok r, _ => pure r
          -- one that runs in no form is an error naming why (a converse that does not run): never a silent `Decl`
          | .error e, _ => throw e
        unless imported do
          let d := build env.objs mc p false true δ q
          if let .error e := d then e.user (pure ())
          dens := dens ++ [(n, d)]
        env := { env with defs := (n, wrap n { arity := 0, apply := fun p as => do if (← get).den then each.apply p as else pure (.rel (.tm res (some c)) s t) }) :: env.defs }
        if !tm.dem δ [] then
          ds := ds ++ [(n, res)]
          if let some ty := ty then whole := whole ++ [(n, ty)]
        else keyed := keyed ++ [(n, res)]
      | qs, b, ty, _ =>
        let d := mkDef env n p qs b ty
        match b, ty with
        | .rel e, some ty =>
          let vs := varsOf qs ty
          let c := Parse.constOf own n
          if (calls c).isSome then
            env := { env with defs := (n, wrap n (callDef env p n qs e ty vs c emitter calls (convs prog) d)) :: env.defs }; continue
          -- built once for `emit`, which adds its constant before any constant that calls it; the uses after it
          -- outside a body expand it, since its constant is built after the program is read, so that an error a use
          -- raises in the body, in the use's words, comes first
          if emitting then pend := pend ++ [(env, p, n, qs, e, ty, vs, d)]
        | _, _ => pure ()
        env :={ env with defs := (n, wrap n d) :: env.defs }
    | .print p e bs =>
      let e := rtNamesE env rt e
      let e := e.subst (← liftExcept (bindIns rt p "print" [e] (← liftExcept (rtBinds env rt p bs))))
      let (r, st) ← (do let r ← elabE env none e; settleOpen env p [r.plain.1]; settleUses; pure r).run { specs, objs := env.objs }
      specs := st.specs
      pr := pr ++ [(e.show, ← top env (← Lean.getMCtx) p e r)]
    | .check p e f eq bs _ | .test p e f eq bs =>
      let (e, f) := (rtNamesE env rt e, rtNamesE env rt f)
      let σ ← liftExcept (bindIns rt p "check" [e, f] (← liftExcept (rtBinds env rt p bs)))
      let (c, sp) ← checkOf env p (e.subst σ) (f.subst σ) eq specs; specs := sp; cs := cs ++ [c]
    -- a law the Lean kernel checked (`#rel_compile`) holds as stated: only `convs` reads it
    | .«theorem» _ _ _ _ _ _ _ _ _ _ true => pure ()
    | .«theorem» p n ps e f eq on hyps steps proof _ =>
      let ns := e.names ++ f.names ++ (on.map (·.names)).getD [] ++
        hyps.flatMap (fun (a, b) => a.names ++ (b.map (·.2.names)).getD []) ++
        steps.flatMap fun (_, _, x, w) => x.names ++ match w with
          | .thm _ _ _ xs _ => xs.flatMap (·.names)
          | .unfold .. | .hyp .. => []
      let ns := ns.map (rtName env rt)
      if let some (y, Y, _) := rt.find? fun (y, _) => ns.contains y && !ps.any (·.name == y) then
        throw ⟨p, s!"theorem `{n}` mentions `{y}`, which has no table at elaboration; state it with `{y}` a " ++
          s!"parameter: `theorem {n}({y}{(Y.ty.map (s!" : {OExp.arrow ·}")).getD ""}, …)`"⟩
      -- every term of the chain at the statement's type, the parameters at their declared ones (§3)
      let ((), st) ← (do
        if check then
          let (_, env') ← bindSig { env with ovars := (paramVars ps).map fun v => (v, .base v) } ps
          let (_, s, t) := (← elabE env' none e).plain
          for (q, x, what) in (p, f, "its right side") :: steps.map fun (q, _, x, _) => (q, x, "this step") do
            let (_, s', t') := (← elabE env' none x).plain
            let mc ← Lean.getMCtx
            try unifyC q "" s' s; unifyC q "" t' t
            catch _ => throw ⟨q, s!"theorem `{n}`: {what} {x.show} is {zonk mc s'} ⟶ {zonk mc t'}, " ++
              s!"the statement's {e.show} is {zonk mc s} ⟶ {zonk mc t}"⟩
        : M Unit).run { specs, objs := env.objs }
      specs := st.specs
      if proof.isNone && steps.isEmpty then
        throw ⟨p, s!"theorem `{n}` states a claim with no proof: add `by <lemma>` or a `calc`"⟩
      -- A `calc` is certified step by step: an `=` statement by `=` steps, a `⊑` one by `=` and `⊑` steps.
      let calcOk := proof.isNone && !steps.isEmpty && (!eq || steps.all (·.2.1))
      -- Both certificate forms use the same denotation checks for the premises and conclusion.
      if check && (proof.isSome || calcOk) then
        try
          let rename := rtNamesE env rt
          let premises ← hyps.mapM fun (a, b) => do
            let form := if proof.isSome then "by" else "calc"
            let some (k, b) := b | throw ⟨a.pos, s!"theorem `{n}` has `{form}` and the hypothesis `{a.show}`, a test applied: " ++
              "only `a = b` and `a ⊑ b` are premises of a Lean proof"⟩
            pure (a.pos, rename a, rename b, k)
          let links := steps.map fun (q, _, x, w) => match w with
            | .thm _ m c xs _ =>
              (q, rename x, xs.map rename, c.elim (localSigs.lookup m) thmSigs)
            | .unfold .. | .hyp .. => (q, rename x, [], none)
          let (c, sp) ← theoremChecks env p n ps (rename e) (rename f) eq premises links specs
          -- the functors of `by lemma(G, …)`, each read from its `obj G(X) = …` as `pfRelator` reads `G(R)`
          let functors ← ((proof.map (·.2.2)).getD []).mapM fun g => do
            let some (xs, body) := env.pf? g |
              throw ⟨p, s!"theorem `{n}` cites `{g}`: it is no functor `obj {g}(X) = …` in scope"⟩
            let (⟨_, F⟩, _) ← (pfOfExp env s!"{g}(R)" xs [] body).run { objs := env.objs }
            pure (⟨_, ← liftExcept (pfObjOf env.objs p F)⟩ : (b : Bool) × PF Obj b)
          specs := sp; ths := ths ++ [(p, { c with functors })]
          localSigs := (n, c.sig) :: localSigs
        catch e =>
          if proof.isSome then throw e
          bad := bad ++ [(p, s!"{e.msg}")]
      -- `on A`: each link of the chain (the statement itself when there is none) evaluated as a `check`
      if let some a := on then
        let mut x := e
        for (q, k, y) in if steps.isEmpty then [(p, eq, f)] else steps.map fun (q, k, y, _) => (q, k, y) do
          let (c, sp) ← checkOf env q (.comp a x) (.comp a y) k specs; specs := sp; cs := cs ++ [c]; x := y
  -- a definition of a parametric object's name is its relator only with the relator laws proved (architecture §7):
  -- `∋` is `listMem`, extensional only on canonical arrays, so a definition alone may be no relator
  for d in prog do
    if let .defn p g ps b _ := d then
      if let some xs := prog.findSome? fun | .obj _ m (.pf xs _) => if m == g then some xs else none | _ => none then
        -- a body that is a relator (`L`, or another parametric object's) at the parameters in order is that relator,
        -- whose laws hold where it is defined
        let params (as : List Expr) := as.length == xs.length && as.length == ps.length &&
          (as.zip ps).all fun | (.name _ y, q) => y == q.name | _ => false
        let delegates := match b with
          | .rel (.op _ .map _ as) => params as
          | .rel (.app _ h as) => h != g && (env.pf? h).isSome && (env.def? h).isSome && params as
          | _ => false
        let evidence := ((relatorEvidence.getState (← Lean.getEnv)).find? own).getD []
        let missing := if delegates then [] else relatorLaws env prog g xs evidence
        unless missing.isEmpty do
          let obligation : RelatorObligation := ⟨env, p, g, xs⟩
          if let some pending := deferLaws then pending.modify (·.push obligation)
          else throw (obligation.error missing)
  -- each in order, the ones before it called in its body, so a form its body gives one is built here (`callDef`)
  let mut mine : List (String × Def) := []
  for (env₀, p, n, qs, e, ty, vs, d) in pend do
    let c := Parse.constOf own n
    -- a constant already built at its key (`read`'s `seed`) is not built again, as `callDef` finds it in `specs`
    unless specs.any (·.key == c) do
      let (o, sp) ← once { env₀ with defs := mine ++ env₀.defs } p n qs e ty vs c c (qs.map fun _ => (none, none)) [] specs
      specs := sp ++ o.toList
    mine := (n, wrap n (callDef env₀ p n qs e ty vs c emitter calls (convs prog) d)) :: mine
  pure (env, ds, pr, cs, (ths, bad), specs, rt, io, keyed, dens)

/-- `o` with each object name `q` renames, the rest as written: the names of a declared type. -/
def _root_.Rel.Lang.OExp.qual (q : String → String) : OExp → OExp
  | .name p n => .name p (q n)
  | .prod a b => .prod (a.qual q) (b.qual q)
  | .sum a b => .sum (a.qual q) (b.qual q)
  | .list a => .list (a.qual q)
  | .set a => .set (a.qual q)
  | .nonEmpty a => .nonEmpty (a.qual q)
  | .bag a => .bag (a.qual q)
  | .each p o a => .each p (o.qual q) (a.qual q)
  | .app p n as => .app p (q n) (as.attach.map fun ⟨a, _⟩ => a.qual q)
  | .fix p o => .fix p (o.qual q)
  | o@(.var ..) => o

/-- What the program `own` declares, `prog`, read after the programs `homes` its names reach (their definitions
    and objects), each read in order with its own resolver `res h` (module design §2.3), its definitions in scope
    for the next by constant. A definition whose constant `calls` holds is called, not expanded. With no `res`, a
    text read outside any Lean scope: each program sees those before it unqualified (`Parse.openAll`). `seed`: the
    constants this read builds, already built by an earlier read of the same text, so not elaborated again. -/
def read (calls : Lean.Name → Option Once) (homes : List (Lean.Name × Program)) (prog : Program)
    (own : Lean.Name := .anonymous)
    (res : Lean.Name → String → Found := fun h => Parse.openAll (homes.takeWhile (·.1 != h)))
    (seed : List Once := []) (thmSigs : Lean.Name → Option ThmSig := fun _ => none) (check : Bool := true)
    (deferLaws : Option (IO.Ref (Array RelatorObligation)) := none) :
    EM Read := do
  let mut ext : List (Lean.Name × Def) := []
  let mut xo : List (Lean.Name × ObjInfo) := []
  let mut pfx : List (String × (List String × OExp)) := []
  -- the constants a call builds at a form no registered constant takes (`callDef`), which `own` emits
  let mut specs : List Once := seed
  -- the imports' run-time names and the statements `n.io` runs for them, each by its constant (`rtName`)
  let mut rt : Rt := []
  let mut io : List Io := []
  for (h, hp) in homes do
    let env : Env := { res := res h, ext, extObjs := xo, objs := xo.map fun (c, i) => (c.toString, i), pfs := pfx }
    let (e, _, _, _, _, sp, rt', io', _, _) ←
      (walk hp env (fun k => useDef (Parse.constOf h k) true) h calls false own specs true rt (check := check)).adapt (Err.inProg h.toString)
    specs := sp
    let cn (y : String) : String := if rt.any (·.1 == y) then y else (Parse.constOf h y).toString
    io := io ++ io'.map (·.rename cn)
    -- a declared type names its objects by their constants, as the importer's `objs` keys them: the importer's scope
    -- may hold two programs' `N`, which the home's own `N` is not (design §2.3)
    let qo (n : String) : String := match (e.objs.lookup (Parse.constOf h n).toString), e.pfs.lookup n, res h n with
      | some _, _, _ | none, some _, _ => (Parse.constOf h n).toString
      | none, none, .ext x => if x.obj then x.const.toString else n
      | _, _, _ => n
    let qt (t : OExp × OExp) : OExp × OExp := (t.1.qual qo, t.2.qual qo)
    rt := rt'.map fun (y, P, ys) => (cn y, { P with name := cn P.name, ty := P.ty.map qt }, ys.map (·.map cn))
    for d in hp do
      if let some (k, x) := Parse.extOf h d then
        let df := (e.defs.lookup k).map fun df => { df with tys := df.tys.map (·.map qt) }
        match x.obj, e.objs.lookup x.const.toString, e.pfs.lookup k, df with
        | true, some i, _, _ => xo := (x.const, i) :: xo
        -- a parametric object: its body at the importer's names, and its relator, given or derived (`pfRelator`)
        | true, none, some (xs, b), _ => pfx := (x.const.toString, (xs, b.qual qo)) :: pfx; ext := (df.map (x.const, ·)).toList ++ ext
        | false, _, _, some df => ext := (x.const, df) :: ext
        | _, _, _, _ => pure ()
  -- `c(ps)° = c(ps)` the program states of an imported `c` (`convs`; `#rel_compile` reads the kernel's laws with it,
  -- since `c`'s home may compile before the law's module): its own calls of `c` run `c` for the converse. The home's
  -- calls stay as every importer builds them, so the constants each importer emits for them agree (the registry)
  let selfs := (convs prog).filterMap fun (c, c') => if c != c' then none else match res own c with
    | .ext x => some x.const | _ => none
  ext := ext.map fun (k, df) => if !selfs.contains k then (k, df) else (k, { df with apply := fun p as => do
    match ← df.apply p as with
    | .rel (.call q c us xs ts alt a b ks ph t _ tst) s t' => pure (.rel (.call q c us xs ts alt a b ks ph t (some c) tst) s t')
    | r => pure r })
  let env : Env := { res := res own, ext, extObjs := xo, objs := xo.map fun (c, i) => (c.toString, i), pfs := pfx }
  let (e, ds, ps, cs, ths, os, _, io', ks, dens) ← walk prog env (fun k => useDef (Parse.constOf own k) false) own calls true own specs
    false rt thmSigs check deferLaws
  pure (ds, ps, cs, ths, e.objs, os, io ++ io', ks, dens)

/-! ### Constants as the `Expr` that builds them (`tmE`), and the registry -/

open Lean Meta

/-- A term that needs no keys and reads no fixed-point variable: computed once, its slot of the share table
    (`Tm.number`). -/
def closed {A B : Obj} (t : Tm A B) : Bool := !t.dem Dem.empty [] && t.fv.isEmpty

/-- The constant `c : ty := v`, compiled, with the heartbeats a `def` command of its own would have: one
    `rel_program` command adds them all, and a program's count of constants is no measure of any one's cost.
    Regular hints, as `def` gives: an opaque `c` makes the kernel unfold the other side of `c =?= v` first. -/
def addConst (c : Name) (ty v : Lean.Expr) : MetaM Unit := withCurrHeartbeats do
  -- equal subterms as one object: `tmE` rebuilds an object's `oE` at each node, and every traversal after this
  -- (`getMaxHeight`, the compiler, the kernel) visits each object once instead of once per occurrence
  let v := ShareCommon.shareCommon' v
  let hints := .regular (getMaxHeight (← getEnv) v + 1)
  addAndCompile (.defnDecl { name := c, levelParams := [], type := ty, value := v, hints, safety := .safe })


/-- The bytes `b` as the text `Gen.word` reads: each 512 bytes (64 words) one little-endian `Nat`, the last one
    zero-padded. One `Nat` per chunk, not one per column: the compiler recurses once per chunk, and at 128 bytes a dense
    100000-row column passed `maxRecDepth`. -/
def natE (b : ByteArray) : Lean.Expr :=
  -- bytes `[o, o + 8·2^d)` joined by halves: a byte is copied `d` times, where a byte-at-a-time fold copies the
  -- growing `Nat` 512 times per chunk (realloc took a 10⁶-row column past `maxHeartbeats`)
  let rec go (o : Nat) : Nat → Nat
    | 0 => (Nat.fold 8 (fun k _ (acc : UInt64) => acc <<< 8 ||| (b[o + (7 - k)]?.getD 0).toUInt64) 0).toNat
    | d + 1 => go o d ||| go (o + 8 * 2 ^ d) d <<< (64 * 2 ^ d)
  toExpr (Nat.foldRev ((b.size + 511) / 512) (fun c _ acc => go (512 * c) 6 :: acc) [])

/-- `rfl : l = r` stated at `l = r`, not at `r = r`: v4.33+ unifies a proof argument's type at `.implicit`, where
    `r = r` meets the parameter's `l = r` only by unfolding `l`'s non-reducible def (`QAtomicType.width`, `Obj.band`). -/
def rflAt (α l r : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) α l r) (mkApp2 (mkConst ``Eq.refl [1]) α r)

/-- The proof `Gen.atom`, `opt` and `optV` take that `t` has a width, `rfl : t.width.isSome = true`. -/
def widthRfl (t : Rel.QAtomicType) : Lean.Expr :=
  rflAt (mkConst ``Bool) (mkApp2 (mkConst ``Option.isSome [0]) (mkConst ``Nat) (mkApp (mkConst ``Rel.QAtomicType.width) (toExpr t)))
    (mkConst ``Bool.true)

/-- The texts written so far, each by its bytes: a program's terms hold one column at many leaves, and `natE` of a
    10⁵-row column costs 20 ms. -/
abbrev Lits := Std.HashMap ByteArray Lean.Expr

/-- Building a term as an `Expr`, its column texts shared (`Lits`). -/
abbrev LitM := StateT Lits (Except String)

/-- `natE b`, computed once per `Lits`. -/
def litE (b : ByteArray) : LitM Lean.Expr := do
  if let some e := (← get)[b]? then return e
  let e := natE b
  modify (·.insert b e)
  return e

/-- An atom column rebuilt from its words (`Enc.words`, read back by `Gen.atom`), a boolean one included. -/
def atomE (t : Rel.QAtomicType) (n : USize) (x : Arr t n) : LitM Lean.Expr := do
  let b := x.enc.words n
  let w (i : Nat) : UInt64 := Column.bitsAt b (8 * i) 8
  -- past one chunk of the text, consecutive words (a range's or a named object's universe) as one `Gen.range` node
  if n.toNat > 64 && n.toNat.all fun i _ => w i == w 0 + i.toUInt64 then
    return g ``Gen.range #[toExpr t, uE n, toExpr (w 0), widthRfl t]
  pure (g ``Gen.atom #[toExpr t, uE n, ← litE b, widthRfl t])

/-- A nullable column's words (`Enc.words`) and its null rows (`nulMask`) as the bitmap `packOf` packs, the two
    texts `Gen.opt` reads back. -/
def optE {t : Rel.QAtomicType} {n : USize} (x : Opt t n) : LitM (Lean.Expr × Lean.Expr) := do
  let fl := Arr.rowsImpl (← x.nulMask)
  pure (← litE (x.enc.words n), ← litE (Kernel.packOf n.toNat fun i => fl[i]?.getD false))

/-- `rfl : Obj.band a b = o`, the proof `Gen.optV`/`Gen.sumV` take. -/
def bandRfl (a b : Obj) (o : Option Rel.QAtomicType) : Lean.Expr :=
  rflAt (toTypeExpr (Option Rel.QAtomicType)) (mkApp2 (mkConst ``Rel.Obj.band) (oE a) (oE b)) (toExpr o)

/-- A column rebuilt from its parts: an owned one by `atomE`, a nullable one by `optE` and `Gen.opt`. -/
def colE : (o : Bool) → (t : Rel.QAtomicType) → (n : USize) → ColB o t n → LitM Lean.Expr
  | false, t, n, x => atomE t n x
  | true, t, n, x => do let (ws, nl) ← optE x; pure (g ``Gen.opt #[toExpr t, uE n, ws, nl, widthRfl t])

/-- A column of ownership `o` rebuilt from its parts (the summand columns of a dense sum are `o = true`). -/
def valsE : (o : Bool) → (A : Obj) → (n : USize) → ValsB o A n → LitM Lean.Expr
  | o, .atom t, n, x => colE o t n x
  | o, .prod a b, n, x => do
    pure (g ``Gen.pairV #[toExpr o, oE a, oE b, uE n, ← valsE o a n x.1, ← valsE o b n x.2])
  | o, .arr b, n, ⟨m, lo, hi, p⟩ => do
    pure (g ``Gen.arrV #[toExpr o, oE b, uE n, uE m, ← colE o .i64 n lo, ← colE o .i64 n hi, ← valsE false b m p])
  -- the `Obj.band` fact is `rfl` at the closed objects the term names, checked when the term is added
  | o, .sum a b, n, s => match s.view with
    | .opt (t := t) _ x => do
      let (ws, nl) ← optE x
      pure (g ``Gen.optV #[toExpr o, oE a, oE b, toExpr t, bandRfl a b (some t), uE n, ws, nl, widthRfl t])
    | .gen _ tag x y => do
      pure (g ``Gen.sumV #[toExpr o, oE a, oE b, bandRfl a b none, uE n, ← atomE .u1 n tag, ← valsE true a n x,
        ← valsE true b n y])
  | o, .one, n, _ => pure (g ``Gen.oneV #[toExpr o, uE n])
  | _, .fix _, _, _ => throw "a table of a `fix F` side cannot be rebuilt as a term: its column is FIXF-7 (architecture §8.7)"
  | o, .set b, n, ⟨m, lo, hi, p⟩ => do
    pure (g ``Gen.setV #[toExpr o, oE b, uE n, uE m, ← colE o .i64 n lo, ← colE o .i64 n hi, ← valsE false b m p])
  | o, .nonEmpty b, n, ⟨m, lo, hi, p⟩ => do
    pure (g ``Gen.nonEmptyV #[toExpr o, oE b, uE n, uE m, ← colE o .i64 n lo, ← colE o .i64 n hi, ← valsE false b m p])
  | o, .vec k b, n, ⟨m, lo, hi, p⟩ => do
    pure (g ``Gen.vecV #[toExpr o, toExpr k, oE b, uE n, uE m, ← colE o .i64 n lo, ← colE o .i64 n hi, ← valsE false b m p])
  | o, .bag b, n, ⟨m, lo, hi, p⟩ => do
    pure (g ``Gen.bagV #[toExpr o, oE b, uE n, uE m, ← colE o .i64 n lo, ← colE o .i64 n hi, ← valsE false b m p])

def relE {A B : Obj} (R : Tab A B) : LitM Lean.Expr := do
  pure (g ``Gen.relV #[oE A, oE B, uE R.n, ← valsE false A R.n R.key, ← valsE false B R.n R.val])

/-- `x` and `y` are the same columns: of one object and one length, column by column the same elements (`ColB.eqK`). -/
def valsEq : {o : Bool} → (A : Obj) → {n : USize} → ValsB o A n → (C : Obj) → {m : USize} → ValsB o C m →
    Except String Bool
  | _, .atom _, _, x, .atom _, _, y => ColB.eqK x y
  | _, .prod a b, _, x, .prod c d, _, y => return (← valsEq a x.1 c y.1) && (← valsEq b x.2 d y.2)
  | _, .arr b, _, ⟨_, lo, hi, p⟩, .arr d, _, ⟨_, lo', hi', q⟩ =>
    return (← ColB.eqK lo lo') && (← ColB.eqK hi hi') && (← valsEq b p d q)
  | _, .set b, _, ⟨_, lo, hi, p⟩, .set d, _, ⟨_, lo', hi', q⟩ =>
    return (← ColB.eqK lo lo') && (← ColB.eqK hi hi') && (← valsEq b p d q)
  | _, .nonEmpty b, _, ⟨_, lo, hi, p⟩, .nonEmpty d, _, ⟨_, lo', hi', q⟩
  | _, .vec _ b, _, ⟨_, lo, hi, p⟩, .vec _ d, _, ⟨_, lo', hi', q⟩
  | _, .bag b, _, ⟨_, lo, hi, p⟩, .bag d, _, ⟨_, lo', hi', q⟩ =>
    return (← ColB.eqK lo lo') && (← ColB.eqK hi hi') && (← valsEq b p d q)
  | _, .sum a b, _, s, .sum c d, _, s' => match s.view, s'.view with
    | .opt _ x, .opt _ y => ColB.eqK (o := true) x y
    | .gen _ tag x y, .gen _ tag' x' y' =>
      return (← ColB.eqK (o := false) tag tag') && (← valsEq a x c x') && (← valsEq b y d y')
    | _, _ => pure false
  | _, .one, _, _, .one, _, _ => pure true
  | _, _, _, _, _, _, _ => pure false

/-- `t` and `u`, of one constructor, agree in their fields that are not terms; a call's constant compared by its
    registry key (`key`), since each module names the constant it built under its own namespace; so is its converse
    constant `cv` (`convOf`). A row field by field, as
    `ToExpr Prim` rebuilds it, so `emit`'s check of `tmE` sees a field written wrong. -/
def Tm.fieldsEq (key : Lean.Name → Lean.Name) {A B C D : Obj} (t : Tm A B) (u : Tm C D) : Except String Bool :=
  match t with
  | .val R => match u with
    | .val S => return (← valsEq _ R.key _ S.key) && (← valsEq _ R.val _ S.val) | _ => pure false
  | .uni (A := A) U => match u with | .uni (A := C) V => valsEq A U C V | _ => pure false
  | .prim r => match u with
    | .prim r' => pure <| r.sym == r'.sym && r.sig == r'.sig && r.conv == r'.conv && r.written == r'.written &&
      r.prelude == r'.prelude && r.mono == r'.mono && r.dem == r'.dem && r.num == r'.num && r.native == r'.native && r.pointwise == r'.pointwise && r.ord == r'.ord &&
      r.keyLift == r'.keyLift && r.sorted == r'.sorted && r.map == r'.map &&
      match r.aop, r'.aop with | .ok a, .ok b => a == b | .error a, .error b => a == b | _, _ => false
    | _ => pure false
  | .var k => pure <| match u with | .var k' => k == k' | _ => false
  | .call ks c cv os _ => pure <| match u with
    | .call ks' c' cv' os' _ => ks == ks' && key c == key c' && cv.map key == cv'.map key && os == os' | _ => false
  | .nu k .. => pure <| match u with | .nu k' .. => k == k' | _ => false
  | .mu k w n _ => pure <| match u with | .mu k' w' n' _ => k == k' && w == w' && n == n' | _ => false
  | .hylo k w _ => pure <| match u with | .hylo k' w' _ => k == k' && w == w' | _ => false
  | _ => pure true

/-- The first node, from the root, where the bodies `t`, `u` of one registry key differ, as its path of
    constructors (`ctor`); `none` when they are the same definition: per node its constructor, objects and other
    fields (`Tm.fieldsEq`), then its parts (`Tm.parts`, a call's body) in order. A call's body is
    entered: a `callOf` call has no registry key, so its name does not determine its body. -/
partial def Tm.diffAt (key : Lean.Name → Lean.Name) (ctor : Nat → String) (path : List String := []) :
    Res → Res → Except String (Option String)
  | ⟨A, B, t⟩, ⟨C, D, u⟩ => do
    let p := path ++ [ctor t.ctorIdx]
    if t.ctorIdx != u.ctorIdx then return some s!"{" / ".intercalate p} against `{ctor u.ctorIdx}`"
    if !(A == C && B == D) then return some s!"{" / ".intercalate p}: {repr A} ⟶ {repr B} against {repr C} ⟶ {repr D}"
    if !(← Tm.fieldsEq key t u) then return some s!"{" / ".intercalate p}: its fields differ"
    (t.inner.zip u.inner).findSomeM? fun (x, y) => Tm.diffAt key ctor p x y

-- a row that differs only in a flag is another row: `emit`'s check of `tmE` sees `ToExpr Prim` swap two fields
#guard match Tm.diffAt id toString [] ⟨.long, .long, .prim consRow⟩ ⟨.long, .long, .prim { consRow with mono := false }⟩ with
  | .ok (some _) => true | _ => false

/-- An entry of the registry (module design §2.3): a definition elaborated once, its constant (`once`); a program's
    homes, the programs its names reach, in the order they are read (`read`); a program's scope, its namespace and
    `open`s, which its names resolve in; a definition or object of the program `home`. -/
inductive RegEntry
  | call (c : Name) (o : Once)
  | chain (n : Name) (ns : List Name)
  | prog (n : Name) (ns : Name) (opens : List OpenDecl)
  | ext (e : Ext) (home : Name)
  | thm (c : Name) (s : ThmSig)
  deriving Inhabited

/-- The registry, written only by `rel_program`: the constants a use may call (`walk`), each program's homes,
    the programs in the order they were defined (imported ones first) with their scopes, and every definition and
    object by its constant, with its program. -/
structure Registry where
  calls : List (Name × Once) := []
  chains : List (Name × List Name) := []
  progs : Array (Name × Name × List OpenDecl) := #[]
  exts : Std.HashMap Name (Ext × Name) := {}
  thms : List (Name × ThmSig) := []
  /-- Each `call` whose key `calls` already held, in the order added (`add`). -/
  again : Array Once := #[]

instance : Inhabited Registry := ⟨{}⟩

/-- A key is held once, by the `Once` registered first; one registered again goes to `again`. `callDef` builds a
    key only when the registry lacks it, so it comes again only from two imports, neither importing the other, that
    each built it under its own constant (in its own namespace). Two constants are kept since Lean refuses to import
    one name declared by two modules. `Registry.call?` checks their bodies. -/
def Registry.add (r : Registry) : RegEntry → Registry
  | .call c o => if (r.calls.lookup c).isSome then { r with again := r.again.push o } else { r with calls := (c, o) :: r.calls }
  | .chain n ns => { r with chains := (n, ns) :: r.chains }
  | .prog n ns os => { r with progs := r.progs.push (n, ns, os) }
  -- a parametric object and its relator definition share the constant `h.G` (§7): one entry naming both
  | .ext e h => { r with exts := r.exts.insert e.const ({ e with obj := e.obj || (r.exts[e.const]?).any (·.1.obj) }, h) }
  | .thm c s => { r with thms := (c, s) :: r.thms }

initialize relRegistry : SimplePersistentEnvExtension RegEntry Registry ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Registry.add
    addImportedFn := fun ess => ess.foldl (fun r es => es.foldl Registry.add r) {} }

open Lean Meta in
/-- The `Once` a call by each key reads, the first registered (`Registry.add`). A key registered again is the same
    definition when its `Once` agrees with the first in every field but the constant, bodies compared by `Tm.diffAt`;
    else the error names the key, both constants and the first node that differs. -/
def Registry.call? (r : Registry) : MetaM (Lean.Name → Option Once) := do
  unless r.again.isEmpty do
    let ctors := (← getConstInfoInduct ``Tm).ctors
    let ctor (i : Nat) := toString ((ctors.getD i .anonymous).componentsRev.headD .anonymous)
    let keys : Std.HashMap Lean.Name Lean.Name :=
      -- a derived converse is named `const ++ conv` (`convOf`), so its key is the key's `conv`
      (r.calls.map (·.2) ++ r.again.toList).foldl (fun m o =>
        (convOf o).elim (m.insert o.const o.key) fun cv => (m.insert o.const o.key).insert cv (o.key ++ `conv)) {}
    let key (c : Lean.Name) := keys.getD c c
    for o' in r.again do
      let some o := r.calls.lookup o'.key
        | throwError "rel registry: internal: `{o'.key}` registered again but never first"
      let why := if o.gen != o'.gen || o.params != o'.params || o.tst != o'.tst || o.kf != o'.kf
        then .ok (some "their object variables, parameters or forms differ") else Tm.diffAt key ctor [] o.res o'.res
      let why ← match why with
        | .ok w => pure w
        | .error e => throwError "rel registry: comparing the bodies `{o.const}` and `{o'.const}` of `{o.key}`: {e}"
      if let some d := why then
        throwError "rel registry: the key `{o.key}` is held by `{o.const}` and by `{o'.const}`, built by two \
          modules neither importing the other, with different bodies: at {d}"
  pure (r.calls.lookup ·)

unsafe def programOfUnsafe {m : Type → Type} [Monad m] [MonadEnv m] [MonadOptions m] [MonadError m] (n : Name) :
    m Program := do
  match (← getEnv).evalConstCheck Program (← getOptions) ``Program n with
  | .ok p => pure p
  | .error e => throwError "cannot read the program `{n}`: {e}"

/-- The value of the program `n`, a `rel_program` elaborated before. -/
@[implemented_by programOfUnsafe] opaque programOf {m : Type → Type} [Monad m] [MonadEnv m] [MonadOptions m]
    [MonadError m] (n : Name) : m Program

unsafe def declOfUnsafe (env : Environment) (opts : Options) (c : Name) : Except String Decl :=
  env.evalConstCheck Decl opts ``Decl c

/-- The declaration `c : Decl` a registered object's constant holds (`Embed.addCut`). -/
@[implemented_by declOfUnsafe] opaque declOf (env : Environment) (opts : Options) (c : Name) : Except String Decl

/-- The words of the elements of the registered object `c` (`Parse.S.finExt`): its declaration's `ObjDef.words`,
    read as a program's own are, so an imported finite object ranges as the same-module one does. -/
def finOfConst (env : Environment) (opts : Options) (c : Name) : Except String (Option (List String)) :=
  match declOf env opts c with
  | .ok (.obj _ _ d) => .ok d.words
  | .ok _ => .error s!"the constant `{c}` is registered as an object but holds no object declaration"
  | .error m => .error s!"cannot read the object `{c}`: {m}"

/-- The resolver in the namespace `ns` with the `open`s `opens` (module design §2.3): Lean's `resolveGlobalName`
    gives the candidates of a written name, the registry keeps its own; and whether a written prefix is a
    namespace. -/
def resolverAt (env : Environment) (opts : Options) (reg : Expand.Registry) (ns : Name) (opens : List OpenDecl)
    (hide : Name → Bool := fun _ => false) :
    (String → Found) × (String → Bool) :=
  let id (t : String) : Name := (Parse.parts t).foldl Name.str .anonymous
  let at_ (ns : Name) (t : String) : List Name := ((ResolveName.resolveGlobalName env opts ns opens (id t)).filterMap
    fun (c, fs) => if fs.isEmpty && !hide c then some c else none).eraseDups
  -- Lean's resolution from the namespace `ns` outwards, where a constant that is no Rel definition shadows nothing:
  -- the first namespace level whose resolution has Rel definitions gives them
  let levels := (ns.components.length + 1 |> List.range).map fun k => ns.components.take (ns.components.length - k)
  (fun t =>
    let es := (levels.map fun c => (at_ (c.foldl (· ++ ·) .anonymous) t).filterMap (reg.exts[·]?)).find? (!·.isEmpty)
    match es with
    | some [(e, _)] => .ext e
    | some es => .bad true s!"ambiguous name `{t}`: it is {es.map (·.1.const)}"
    | none => match at_ ns t with
      | [] => .none
      | cs => .bad false s!"`{t}` is not a Rel definition: Lean resolves it to {cs}",
   fun t => !(ResolveName.resolveNamespace env ns opens (id t)).isEmpty)

/-- What the registered program `n` reads, re-read at its recorded homes (`.chain`) and scopes (`.prog`) and with
    the registry's definitions elaborated once (`calls`), as `rel_program` reads it: a use of one is a `call` node
    holding its body at the call's objects (`Tm.den`, `Tm.gen` read the body), a use with no constant its
    expansion. The registry is the final one without the keys `n` built itself (`walk`'s `once`), which `emit`
    registered after `n`'s read: so `n` is re-read as it was read, each such call holding its own `call`, not a
    call of the registered constant (`callCv`), and its terms equal `emit`'s. A key a later program registered is
    one `n` never reached, since `n` would have built it; a key registered twice is read at its first `Once`, the
    second checked to be the same definition (`Registry.call?`). `check := false` skips the theorems' statement
    check and certificates (`theoremChecks`), which only `Read.ths` and `localSigs` read, for a caller that discards
    them. -/
def reread (n : Name) (check : Bool := true) : MetaM (Except Err Expand.Read) := do
  let env ← getEnv; let opts ← getOptions
  let reg := Expand.relRegistry.getState env
  -- a `Once` `n` built is the constant `n ++ …` (`callDef`), unless a program inside `n`'s namespace built it
  let own (c : Name) := n.isPrefixOf c && !reg.progs.any fun (m, _) => m != n && n.isPrefixOf m && m.isPrefixOf c
  let built := (reg.calls.map (·.2) ++ reg.again.toList).filter (own ·.const)
  let mine := built.map (·.key)
  let progs ← ((reg.chains.lookup n).getD []).mapM fun m => return (m, ← programOf m)
  let resOf (h : Name) : String → Found := match reg.progs.find? (·.1 == h) with
    | some (_, ns, os) => (resolverAt env opts reg ns os).1
    | none => fun _ => .none
  let calls ← reg.call?
  -- the bodies `n` built are `emit`'s (`seed`), not elaborated again; a use of one is still `n`'s own `call`
  (Expand.read (fun k => if mine.contains k then none else calls k) progs (← programOf n) n resOf
    built (reg.thms.lookup ·) check).run
end Expand

end Rel.Lang
