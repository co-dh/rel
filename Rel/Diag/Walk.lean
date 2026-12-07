module

public import Rel.Diag.Panel

@[expose] public section

/-! The walk (9.9b-P4): the surface `Expr` of a theorem's statement or calc step read as a `Diagram`. Every node is
    elaborated first (`elabE`) and unified with the cut it is read at, so each bead's ends are the elaborator's types;
    a node without a drawing of its own is one bead labelled `Expr.show`, never a failure. -/

namespace Rel.Diag

open Rel.Lang

/-- What the walk reads: the elaboration scope (`ThmChecks.env`), the theorem's parameters, and the programs whose
    definitions give a name its declared type: the theorem's own, then the ones it reads. -/
structure Scope where
  env    : Env
  params : List Param
  progs  : List Program
  /-- The terms a cited law marks natural, each with its verdict (`lawMark`): a bead made for a term structurally equal to
      one of them carries that mark. -/
  marks  : List (Expr × Mark) := []

/-- Structural equality of two surface terms, positions ignored; a term with a binder or a literal is never equal, so a
    law over one marks nothing. -/
partial def _root_.Rel.Lang.Expr.same : Expr → Expr → Bool
  | .name _ a, .name _ b => a == b
  | .op _ o os as, .op _ o' os' as' => o == o' && os == os' && sameList as as'
  | .app _ n as, .app _ n' as' => n == n' && sameList as as'
  | .comp a b, .comp a' b' | .bin _ _ a b, .bin _ _ a' b' => a.same a' && b.same b'
  | .inf _ n a b, .inf _ n' a' b' => n == n' && a.same a' && b.same b'
  | .conv _ a, .conv _ a' | .compl _ a, .compl _ a' => a.same a'
  | .pair _ a b, .pair _ a' b' | .junc _ a b, .junc _ a' b' => a.same a' && b.same b'
  | .fold _ d a, .fold _ d' a' => d == d' && a.same a'
  | _, _ => false
where sameList (as bs : List Expr) : Bool := as.length == bs.length && (as.zip bs).all fun (a, b) => a.same b

/-- The term a cited law says is natural, with the verdict, read from the law's statement as the parser gave it:
    `F(S) η ⊑ η G(S)` marks `η` lax, `η G(S) ⊑ F(S) η` oplax, either side of an `=` strict. `η` is put at the arguments
    the step cites; a law the program or the programs it reads do not state, or of another shape, marks nothing. -/
def lawMark (progs : List Program) : Why → Option (Expr × Mark)
  | .thm _ n _ args _ => do
    let (ps, e, f, eq) ← progs.findSome? fun prog => prog.findSome? fun
      | .«theorem» _ m ps e f eq .. => if m == n then some (ps, e, f, eq) else none
      | _ => none
    let lax : Option Expr := match e, f with
      | .comp _ η, .comp η' _ => if η.same η' then some η else none
      | _, _ => none
    let oplax : Option Expr := match e, f with
      | .comp η _, .comp _ η' => if η.same η' then some η else none
      | _, _ => none
    let (η, m) ← (lax.map (·, if eq then Mark.strict else .lax)) <|> (oplax.map (·, if eq then Mark.strict else .oplax))
    some (η.subst ((ps.map (·.name)).zip args), m)
  | .unfold .. | .hyp .. => none

/-- A cut as freyd reads it, `F|a`: `[a]` is the lane `F` then `a`; `a×b` the lane `a×−` then `b`; `a+b` the lane
    `a+−` then `b`; any other object is the object wire. -/
def cutOf : OTy → Array Wire × OTy
  | .arr a => let (ws, o) := cutOf a; (#[Wire.arr] ++ ws, o)
  | .prod a b => let (ws, o) := cutOf b; (#[Wire.timesL a] ++ ws, o)
  | .sum a b => let (ws, o) := cutOf b; (#[Wire.plusL a] ++ ws, o)
  | o => (#[], o)

/-- The lanes above the object variable a declared source ends in; none for a closed source. -/
def ownDepth : OExp → Option Nat
  | .var .. => some 0
  | .list a => (· + 1) <$> ownDepth a
  | .prod _ b | .sum _ b => (· + 1) <$> ownDepth b
  | _ => none

/-- The declared type of the name `n`: the theorem's parameter, else a definition of the program, else of a program it
    reads, else a builtin row. A parameter or definition found without a declared type has none. -/
def declared (sc : Scope) (n : String) : Option (OExp × OExp) :=
  match sc.params.find? (·.name == n) with
  | some q => q.ty
  | none =>
    let own := sc.progs.findSome? fun prog => prog.findSome? fun
      | .defn _ m _ _ ty => if m == n then some ty else none
      | _ => none
    match own with
    | some ty => ty
    | none => (Prim.find? n).map fun r => (r.sig.2.1, r.sig.2.2)

/-- The name a term calls, whose declared type says how many lanes run past its bead. -/
def calleeOf : Expr → Option String
  | .name _ n | .app _ n _ | .inf _ n _ _ => some n
  | .op _ o _ _ => some o.sym
  | _ => none

/-- How many lanes at the east end the two cuts share. -/
def commonSuffix (a b : Array Wire) : Nat :=
  ((a.toList.reverse.zip b.toList.reverse).takeWhile fun (x, y) => x == y).length

/-- A diagram step's failure is an error of the elaboration, at the term's position. -/
def lifted {α : Type} (e : Expr) : Except String α → M α
  | .ok a => pure a
  | .error s => throw ⟨e.pos, s!"the diagram of `{e.show}`: {s}"⟩

/-- `e`'s ends `s ⟶ t` elaborated and made equal to the cut `c` at the source; the error names `e` and both types. A list
    view `fix(1+A×X)` is read as the array `[A]` (`OTy.carrier`): the cut reads a list as the lane `F`, as `unifyC` forgets the view. -/
def typesAt (sc : Scope) (e : Expr) (c : OTy) : M (OTy × OTy × OTy) := do
  try
    let (_, s, t) := (← elabE sc.env none e).plain
    unifyC e.pos "" s c
    let mc ← Lean.getMCtx
    let u := unitIn (← get).objs
    pure ((zonk mc c).carrier u, (zonk mc s).carrier u, (zonk mc t).carrier u)
  catch err =>
    throw { err with msg := err.msg.map (s!"the term `{e.show}` read at the cut `{c}`: " ++ ·) }

/-- ONE bead labelled `e.show` from the cut `s` to `t`. The lanes of the cuts east of the declared source's own lanes
    run past it, `k` of them; without a declared source (or a closed one) the lanes the two cuts share do. -/
def beadOf (sc : Scope) (e : Expr) (s t : OTy) : M (Diagram × OTy) := do
  let (ws, ox) := cutOf s
  let (vs, oy) := cutOf t
  let k ← match ((calleeOf e).bind (_root_.Rel.Diag.declared sc)).bind (ownDepth ·.1) with
    | some d => if d ≤ ws.size then pure (ws.size - d)
                else throw ⟨e.pos, s!"`{e.show}` declares {d} lanes above its object variable, but its source `{s}` has {ws.size}"⟩
    | none => pure (commonSuffix ws vs)
  if k > vs.size then throw ⟨e.pos, s!"`{e.show}`: {k} lanes run past its bead, but its target `{t}` has {vs.size}"⟩
  let over := ws.extract (ws.size - k) ws.size
  unless over == vs.extract (vs.size - k) vs.size do
    throw ⟨e.pos, s!"`{e.show}`: the {k} lanes east of the bead differ, source `{s}` and target `{t}`"⟩
  let d ← lifted e (Diagram.bead (.text e.show) (ws.extract 0 (ws.size - k)) (vs.extract 0 (vs.size - k)) ox oy over)
  let nat := sc.marks.findSome? fun (η, m) => if η.same e then some m else none
  pure ({ d with rows := d.rows.map fun r => { r with nat } }, t)

/-- The diagram of `e` read at the cut `c` (§1 of the plan), and `e`'s target. -/
partial def interp (sc : Scope) (c : OTy) (e : Expr) : M (Diagram × OTy) := do
  let (c, s, t) ← typesAt sc e c
  match e with
  | .comp a b => do
    let (d, m) ← interp sc c a
    let (d', t') ← interp sc m b
    pure (← lifted e (d.vcomp d'), t')
  | .op _ .map _ [x] => do
    let .arr c' := c | throw ⟨e.pos, s!"`{e.show}` is a functor applied, but the cut `{c}` is no array"⟩
    let (d, t') ← interp sc c' x
    pure (← lifted e (Diagram.id #[Wire.arr] (cutOf c').2 >>= (·.beside d)), .arr t')
  | .bin _ .prod a b => do
    let .prod l r := c | throw ⟨e.pos, s!"`{e.show}` is a product, but the cut `{c}` is no product"⟩
    let (ws, o) := cutOf r
    let west ← match a with
      | .op _ .id _ _ => pure (← lifted e (Diagram.id #[Wire.timesL l] o), l)
      | _ => do
        let (_, _, l') ← typesAt sc a l
        let arm ← lifted e (Diagram.bead (.text s!"{a.show}×𝟙") #[Wire.timesL l] #[Wire.timesL l'] o o ws)
        pure (arm, l')
    let (d, t') ← interp sc r b
    let row ← lifted e (west.1.beside d)
    pure (row, .prod west.2 t')
  | .conv _ x => do
    let (d, _) ← interp sc t x
    if d.lanes.isEmpty then beadOf sc e s t else
      let n := (d.rows.size : Int)
      let whole : Conv := { first := 0, last := n - 1, outer := false, inner := false, whole := true }
      let d := if n == 0 then d else { d with lanes := d.lanes.map fun l => { l with conv := l.conv.push whole } }
      pure (← lifted e d.flip, t)
  | .op _ .id _ _ => pure (← lifted e (Diagram.id (cutOf c).1 (cutOf c).2), c)
  | _ => beadOf sc e s t

/-- The diagram of `e` at its own source, run as `checkOf` runs `M`: `specs` the `List Once` of the `Expand.Read`. -/
def walk (sc : Scope) (specs : List Once) (e : Expr) : Lean.MetaM (Except String (Diagram × OTy)) := do
  let r ← ((do
    let (_, s, _) := (← elabE sc.env none e).plain
    interp sc s e : M (Diagram × OTy)).run { specs, objs := sc.env.objs }).run
  -- A lane no bead ate is told how deep the picture turned out (freyd's `panelOf`); left at `LIVE` it reads as dying at row 0.
  pure (match r with
    | .ok ((d, t), _) => .ok ({ d with lanes := d.lanes.map fun l => if l.dies == LIVE then { l with dies := d.rows.size } else l }, t)
    | .error err => .error (toString err))

/-- The first branching node on the spine of `e` (freyd's `branchWalk`: "a union's operand is a local choice"): the
    symbol set between its panels and `e` with the node replaced by each operand, so every panel is a whole term of the
    same ends. The spine runs through composition, `F(–)` and `°`. A junction `[R,S]` is a choice of summand, so its
    operand is a term only where it is the first factor (`head`), the one reading the sum itself; deeper it stays one bead. -/
partial def branches (head : Bool) : Expr → Option (String × Expr × Expr)
  | .bin _ .meet a b => some ("∩", a, b)
  | .bin _ .join a b => some ("∪", a, b)
  | .junc _ a b => if head then some ("+", a, b) else none
  | .comp a b =>
    match branches head a with
    | some (s, x, y) => some (s, .comp x b, .comp y b)
    | none => (branches false b).map fun (s, x, y) => (s, .comp a x, .comp a y)
  | .op p .map os [x] => (branches false x).map fun (s, a, b) => (s, .op p .map os [a], .op p .map os [b])
  | .conv p x => (branches false x).map fun (s, a, b) => (s, .conv p a, .conv p b)
  | _ => none

/-- The panels of `e` set side by side, and the symbol between them: one panel when `e` has no branching node on its
    spine. A branch is drawn once, not recursively: a second node inside an operand stays one bead. -/
def walks (sc : Scope) (specs : List Once) (e : Expr) : Lean.MetaM (Except String (String × Array Diagram)) := do
  match branches true e with
  | none => pure ((fun (d, _) => ("", #[d])) <$> (← walk sc specs e))
  | some (sym, x, y) =>
    match ← walk sc specs x, ← walk sc specs y with
    | .ok (d, _), .ok (d', _) => pure (.ok (sym, #[d, d']))
    | .error m, _ | _, .error m => pure (.error m)

end Rel.Diag
