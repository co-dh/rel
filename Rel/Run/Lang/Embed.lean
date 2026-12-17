module

public meta import Rel.Run.Lang.Grammar
public meta import Rel.Run.Lang.TmGen
public meta import Rel.Run.Table
public meta import Lean

public meta section

/-! The command `rel_program n where`: it reads the grammar (`Grammar`) into the AST and defines `n : Program`;
    `Expand.emit` defines what it reads. -/

namespace Rel.Lang.Embed

open Lean Parser Elab Elab.Command Parser.Command
open Rel.Lang
open Rel.Lang.Expand (programOf resolverAt reread)
open Rel.Lang.Parse (P)
/-- The parameters `ps` of the definition or theorem `w`, each a name no builtin takes, each once. -/
def params (s : Syntax) (w : String) (ps : Array Syntax) : C (List Param) := do
  let ps ← ps.toList.mapM fun q => do
    let n ← wordOf q[0]
    if (Parse.builtin n).isSome then failAt q s!"`{n}` is a builtin; choose another name"
    pure (⟨n, ← q[1].getOptional?.mapM typeOf⟩ : Param)
  let _ ← ps.foldlM (fun (seen : List String) q => do
    if seen.contains q.name then failAt s s!"`{q.name}` is already a parameter of `{w}`"
    pure (q.name :: seen)) []
  pure ps

/-- A definition: `w` its name, `key` it or its infix key `_w_`. -/
def defn (s : Syntax) (w key : String) (ps : Array Syntax) (ty body test wh : Syntax) : C Decl := do
  let p ← posOf s
  -- a definition of a parametric object's name is its relator (architecture §7), one parameter per position
  let st ← get
  let taken ← match st.relOpen.lookup w with
    | some (k, q) => if ps.size == k then pure (st.taken.filter (·.1 != w)) else
        failAt s s!"`{w}` has {ps.size} parameters and `obj {w}` {q} has {k} positions: a definition of a parametric \
          object's name is its relator, one parameter per position"
    | none => pure st.taken
  Parse.fresh p w taken
  let ps ← params s w ps
  if key != w && ps.length != 2 then
    failAt s s!"the infix operator `{w}` takes two parameters, `{key}(R, S)`, found {ps.length}"
  let ty ← ty.getOptional?.mapM typeOf
  let outer := (← get).known
  let ovars := ((ty.toList ++ ps.filterMap (·.ty)).flatMap fun (a, b) => a.vars ++ b.vars).eraseDups
  modify fun st => { st with known := ps.map (fun q => (q.name, 0)) ++ st.known, ovars }
  -- the `where` items first: each in scope in the items after it and in the body (§c)
  let σ ← (if wh.getNumArgs == 0 then #[] else wh[1].getSepArgs).foldlM (init := []) fun σ i => do
    let q ← posOf i
    let n ← wordOf i[0]
    Parse.fresh q n ((key, Parse.at_ p) :: (← get).taken)
    if ps.any (·.name == n) then failAt i s!"`{n}` is already a parameter of `{w}`"
    if σ.any (·.1 == n) then failAt i s!"`{n}` is already an item of this `where`"
    let σ := σ ++ [(n, q, ← expr i[2])]
    modify fun st => { st with known := (n, 0) :: st.known }
    pure σ
  -- each item a binder around the items after it and the body, computed once (`Expr.whr`)
  let wh (e : Expr) : Expr := σ.foldr (fun (n, q, i) b => .whr q n i b) e
  let e := wh (← expr body)
  let b ← if test.getNumArgs == 0 then pure (Body.rel e) else do pure (Body.test e (wh (← expr test[1])))
  if let (.test .., some t) := (b, ty) then
    failAt s s!"the test `{w}` has no type of its own: drop ': {OExp.arrow t}' (§e)"
  modify fun st => { st with known := outer, ovars := [] }
  pure (.defn p key ps b ty)

/-- The lemma and the functors of `by lemma(G, …)` (`b`, a `by` group of `sTheorem` or `sLax`). -/
def citeOf (b : Syntax) : C (Option (Lang.Pos × Lean.Name × List String)) := do
  if b.getNumArgs == 0 then return none
  let fs ← if b[2].getNumArgs == 0 then pure [] else b[2][1].getSepArgs.toList.mapM wordOf
  pure (some (← posOf b[1], b[1].getId, fs))

/-- The citation `theorem n … by lemma(G, …)` names, refused beside a `calc` or `on`: a Lean proof states the
    whole theorem, which has neither (an `if` hypothesis is a premise of its statement). -/
def proofOf (s : Syntax) (n : String) : C (Option (Lang.Pos × Lean.Name × List String)) := do
  let some (q, l, fs) ← citeOf s[10] | return none
  let bad := [(s[9].getNumArgs != 0, "a `calc`"), (s[3].getNumArgs != 0, "`on`")].filter (·.1)
  if let some (_, what) := bad.head? then
    failAt s[10] s!"theorem `{n}` has `by {l}` and {what}: a Lean proof is written for a theorem with none"
  pure (some (q, l, fs))

/-- `theorem n(ps) on A if hs : e = f := calc … by lemma` (split from `stmt`, whose elaboration it would push past the
    heartbeat limit). -/
def theoremDecl (s : Syntax) (p : Pos) : C Decl := do
  let opt (o : Syntax) := if o.getNumArgs == 0 then #[] else o[1].getSepArgs
  let n ← wordOf s[1]
  Parse.fresh p n (← get).taken
  let ps ← params s n (opt s[2])
  let proof ← proofOf s n
  -- `if hs then` and `:` are exclusive: the grammar reads both optional so that this one message names the rule
  if (s[4].getNumArgs == 0) == (s[5].getNumArgs == 0) then
    failAt s s!"theorem `{n}`: write `:` before the statement, or `if hypotheses then` when it has hypotheses, not both"
  if s[3].getNumArgs != 0 && !ps.isEmpty then
    failAt s[3] s!"`on` evaluates a theorem with no parameters; `{n}` has {ps.length}"
  let outer := (← get).known
  let ovars := Expand.paramVars ps
  modify fun st => { st with known := ps.map (fun q => (q.name, 0)) ++ st.known, ovars }
  let on ← if s[3].getNumArgs == 0 then pure none else some <$> expr s[3][1]
  -- each hypothesis, and `h ↦ (i, is an equation)` for the `i`-th named `h :`, a reason a step may cite
  let (hyps, hypIdx) ← (opt s[4]).toList.foldlM (init := ([], [])) fun (hs, ix) h => do
    let a ← expr h[1]
    let b ← if h[2].getNumArgs == 0 then pure none else pure (some (atomIn h[2][0] == "=", ← expr h[2][1]))
    if h[0].getNumArgs == 0 then return (hs ++ [(a, b)], ix)
    let m ← wordOf h[0][0]
    Parse.fresh (← posOf h[0]) m (← get).taken
    if ps.any (·.name == m) || ix.any (·.1 == m) then failAt h[0] s!"`{m}` is already a parameter or hypothesis of `{n}`"
    pure (hs ++ [(a, b)], ix ++ [(m, hs.length, b.isSome)])
  let e ← expr s[6]; let f ← expr s[8]; let eq := atomIn s[7] == "="
  -- a reason is the program's theorem or definition, else the registry's one the resolver gives
  let steps ← (if s[9].getNumArgs == 0 then #[] else s[9][3].getArgs).toList.mapM fun l => do
    let t := l[0]; let u := l[1]
    unless t.getKind == ``cReason do failAt t "expected a reason line `[⊑] := n`"
    unless u.getKind == ``cTerm do failAt u "expected a term after the reason line"
    let q ← posOf u; let x ← expr u[0]; let r ← posOf t[3]
    let tac := if t[5].getNumArgs == 0 then none else some t[5][1]
    -- a qualified reason, `laws.estMap`, is read as a term reads `m.x`; a bare one is one word
    let m ← nameOf t[3]
    -- a link with no operator is `=`
    let isEq := atomIn t[0] != "⊑"
    if eq && !isEq then failAt t s!"`{n}` states `=`: a step `⊑` proves only `⊑`"
    -- a hypothesis's name shadows every other reason, as a local does
    if let some (i, eqn) := hypIdx.lookup m then
      if t[2].getNumArgs != 0 then failAt t[3] s!"`{m}` is a hypothesis of `{n}`, not a definition"
      if t[4].getNumArgs != 0 then failAt t[4] s!"the hypothesis `{m}` takes no arguments"
      unless eqn do failAt t[3] s!"the hypothesis `{m}` is a test applied, not an equation a step can cite"
      return (q, isEq, x, Why.hyp r m i tac)
    let st ← get
    -- a name not the program's is the registry's, through the resolver (§2.3), whose refusal (ambiguous) is the error
    let own := st.known.any (fun k => k.1 == m || k.1 == Parse.infixKey m) || st.thms.contains m
    let ex ← if own || ps.any (·.name == m) then pure none else match st.res m with
      | .ext e => pure (some e)
      | .bad _ msg => failAt t[3] msg
      | .none => pure none
    if let some e := ex then Parse.use r m e.const
    let isDef := (st.known.any (fun k => k.1 == m || k.1 == Parse.infixKey m) && !ps.any (·.name == m)) ||
      ex.any (·.isDef)
    let isThm := st.thms.contains m || ex.any (·.thm)
    let args ← if t[4].getNumArgs == 0 then pure [] else t[4][1].getSepArgs.toList.mapM expr
    if t[2].getNumArgs != 0 && !args.isEmpty then failAt t[4] s!"`≜ {m}` unfolds a definition: it takes no arguments"
    let why ← if t[2].getNumArgs == 0 then
        if isThm then pure (Why.thm r m (if st.thms.contains m then none else ex.map (·.const)) args tac)
        else failAt t[3] (if isDef then s!"`{m}` is a definition; write `≜ {m}`" else s!"unknown theorem '{m}'")
      -- an unfolding has no law for a tactic to use: both sides elaborate to one term (`certifyCalc`)
      else if tac.isSome then failAt t[5] s!"`≜ {m}` unfolds a definition: it takes no `by`"
      else if isDef then pure (Why.unfold r m)
        else failAt t[3] (if isThm then s!"`{m}` is a theorem, not a definition"
          else s!"unknown definition '{m}'")
    pure (q, isEq, x, why)
  -- the chain starts at the left side and ends at the right one, compared as the parser reads both
  let first := s[9][2]
  if s[9].getNumArgs != 0 then
    unless first.getKind == ``cTerm do failAt first "expected the chain's first term"
    let a ← expr first[0]
    if a.render 0 true != e.render 0 true then
      failAt first s!"the chain starts at `{a.show}`, the statement's left side is `{e.show}`"
  if let some (q, _, x, _) := steps.getLast? then
    if x.render 0 true != f.render 0 true then
      throw ⟨q, s!"the chain of `{n}` ends at {x.show}, not at its right side {f.show}"⟩
  modify fun st => { st with known := outer, ovars := [] }
  pure (.«theorem» p n ps e f eq on hyps steps proof false)

/-- `φ : G₁ ⇝ G₂ by lemma` (P4 = J) as the theorem `φLax(R : α ⟶ β) : G₁(R) φ ⊑ φ G₂(R)`, `⊑` since a lax natural
    transformation is natural only up to `⊑`. A relator `G` is a name that takes one relation (`F`, `E`, a definition of
    one parameter, a functor `obj G(X) = …` of this program or an imported one) or `𝟙`, the identity relator, where
    `G(R)` is `R`; `by lemma(G)` applies the lemma to the functor `G` first, as a theorem's does. -/
def laxDecl (s : Syntax) (p : Pos) : C Decl := do
  let name (t : Syntax) : C (Lang.Pos × String) := do
    match ← namesOf t[0] with
    | [q] => pure q
    | _ => failAt t "expected one name"
  let (q, φ) ← name s[0]; let (q₁, g₁) ← name s[2]; let (q₂, g₂) ← name s[4]
  let th := φ ++ "Lax"
  Parse.fresh p th (← get).taken
  let R := (["R", "S", "T", "U", "V"].find? fun r => !([φ, g₁, g₂].contains r)).getD "R"
  let r : Expr := .name p R
  let rel (g : String) (q : Lang.Pos) : C Expr := do
    let st ← get
    let bad {α : Type} (why : String) : C α := throw ⟨q, s!"`{g}` is no relator: {why}"⟩
    match st.known.lookup g, Parse.builtin g with
    | some 1, _ => pure (.app q g [r])
    | some k, _ => bad s!"it takes {k} arguments, a relator takes one"
    | none, some (.id, 0) => pure r
    | none, some (o, 1) => pure (.op q o [] [r])
    | none, some _ => bad "a builtin that does not take one relation"
    | none, none => match st.ext g with
      | some e => if e.arity == 1 && !e.isInfix && !e.thm then pure (.app q g [r]) else
          bad "it is no definition of one parameter"
      | none => bad "it is not in scope"
  let e := Expr.comp (← rel g₁ q₁) (.name q φ); let f := Expr.comp (.name q φ) (← rel g₂ q₂)
  let proof ← citeOf s[5]
  pure (.«theorem» p th [⟨R, some (.var p "α", .var p "β")⟩] e f false none [] [] proof false)

def stmt (s : Syntax) : C Decl := do
  let p ← posOf s
  let objName : C String := do
    let n ← wordOf s[1]
    if let some r := (← get).taken.lookup n then failAt s[1] s!"`{n}` is already defined {r}"
    pure n
  let objDecl (d : C ObjDef) : C Decl := do let n ← objName; pure (.obj p n (← d))
  let num (w : Syntax) : C Int := do onText w[0] "" (Parse.num (← wordOf w))
  let opt (o : Syntax) := if o.getNumArgs == 0 then #[] else o[1].getSepArgs
  -- a `check`'s or `print`'s `where`: each item read in the statement's scope, each name once (`walk` checks it is
  -- an input)
  let binds (o : Syntax) : C (List (String × Expr)) := (opt o).foldlM (init := []) fun σ i => do
    let n ← nameOf i[0]
    if σ.any (·.1 == n) then failAt i s!"`{n}` is already an item of this `where`"
    pure (σ ++ [(n, ← expr i[2])])
  let path (t : Syntax) : C String := match t.isStrLit? with
    | some f => pure f
    | none => failAt t "expected the path as a string literal"
  -- `csv` and its optional separator, a one-byte char literal (`,` when none is written)
  let csvSep (o : Syntax) : C (Option UInt8) := match csvSepOf o with | .ok c => pure c | .error (n, m) => failAt n m
  match s.getKind with
  | ``sElems => objDecl do pure (.elems (← s[4].getSepArgs.toList.mapM wordOf))
  | ``sRange => objDecl do
    let lo ← num s[3]; let hi ← num s[5]
    if hi < lo then failAt s[5] s!"the range {lo}…{hi} is empty: {hi} is below {lo}"
    pure (.range lo hi)
  | ``sAlias => objDecl do pure (.alias (← obj s[3]))
  -- the parameters are object variables in the body only, as a definition's are in its type
  | ``sPf => objDecl do
    let xs ← s[3].getSepArgs.toList.mapM wordOf
    if let some x := xs.find? fun x => xs.count x > 1 then failAt s[3] s!"the parameter `{x}` is declared twice"
    let k := (← get).ovars
    modify fun st => { st with ovars := xs ++ k }
    let o ← obj s[6]
    modify fun st => { st with ovars := k }
    pure (.pf xs o)
  | ``sNum => objDecl do pure (.num .i64)
  -- the atom by its constructor's name (`atomNames`), refused where no literal column of it is built (`litLayout`)
  | ``sNumAt => objDecl do
    match numAtom s[3].getId with
    | .ok t => pure (.num t)
    | .error m => failAt s[3] m
  | ``sSchema => objDecl do
    let cs ← s[4].getSepArgs.toList.mapM fun f => do pure (← wordOf f[0], ← obj f[2])
    -- a column twice is refused where it is written, by the check every `Schema` function makes
    if let .error m := Schema.check cs then failAt s[4] m
    pure (.schema cs)
  | ``sSchemaEach => objDecl do
    let c ← wordOf s[4]; let v ← wordOf s[6]; let o ← obj s[8]
    let some ws ← onText s[6] "" (Parse.finOf v)
      | failAt s[6] s!"`{v}` is no finite object of this program: a schema over an object needs its elements"
    let cs := ws.map fun w => (s!"{c}_{w}", o)
    if let .error m := Schema.check cs then failAt s[6] m
    pure (.schema cs)
  -- each word named as a literal of its atom writes it (`wordText`), its code the word itself
  | ``sObjFrom => objDecl do
    let f ← path s[3]; let c ← wordOf s[4]
    let some (t, xs) := (← get).diskVals.lookup (f, c)
      | failAt s[3] s!"the column {c} of {f} was not read before the program (`Embed.diskOf`)"
    pure (.coded t (xs.map (wordText t)) (xs.map (·.toInt64.toInt)))
  | ``sPrint => pure (.print p (← expr s[1]) (← binds s[2]))
  | ``sCheck =>
    let proof ← if s[5].getNumArgs == 0 then pure none else do pure (some (← posOf s[5][1], s[5][1].getId))
    pure (.check p (← expr s[1]) (← expr s[3]) (atomIn s[2] == "=") (← binds s[4]) proof)
  | ``sTest => pure (.test p (← expr s[1]) (← expr s[3]) (atomIn s[2] == "=") (← binds s[4]))
  | ``sInput => do
    let n ← wordOf s[1]
    Parse.fresh p n (← get).taken
    pure (.input p n (← typeOf s[2]) (← csvSep s[4]) (← path s[5]))
  | ``sDict => do
    let n ← wordOf s[1]
    Parse.fresh p n (← get).taken
    pure (.dict p n (← typeOf s[2]))
  | ``sOutput => do pure (.output p (← wordOf s[1]) (← csvSep s[3]) (← path s[4]))
  | ``sDefn =>
    -- `_on_` is one Lean identifier: its text read as a head, `_n_` the infix `n`
    let (w, key) ← if s[0].getKind == ``wNeg then (do let w ← wordOf s[0]; pure (w, w)) else onText s[0] (tokText s[0][0]) do
      let w ← Parse.word
      if w != "_" then pure (w, w) else do
        let n ← Parse.word
        if (← Parse.peek) != some '_' then Parse.expected s!"'_' closing the infix operator `_{n}_`"
        Parse.adv; pure (n, Parse.infixKey n)
    defn s w key (opt s[1]) s[2] s[4] s[5] s[6]
  | ``sInfix => do let n ← wordOf s[1]; defn s n (Parse.infixKey n) s[4].getSepArgs s[6] s[8] s[9] s[10]
  | ``sTheorem => theoremDecl s p
  | ``sLax => laxDecl s p
  | _ => failAt s "expected a declaration"

/-- `schema S from "dir"` (F1): the schema `diskOf` read from `dir`, each column at the unbounded object of its atom,
    named by the atom (`obj f64 : f64`), declared here unless `ds`, the declarations before, declare it so. -/
def schemaFrom (s : Syntax) (ds : List Decl) : C (List Decl) := do
  let p ← posOf s
  let n ← wordOf s[1]
  if let some r := (← get).taken.lookup n then failAt s[1] s!"`{n}` is already defined {r}"
  let some f := s[3].isStrLit? | failAt s[3] "expected the path as a string literal"
  let some (_, cs, ts) := (← get).disk.find? (·.1 == f)
    | failAt s[3] s!"the schema of {f} was not read before the program (`Embed.diskOf`)"
  let objs ← ts.filterMapM fun t => do
    let a := atomName t
    if ds.any fun | .obj _ m (.num u) => m == a && u == t | _ => false then return none
    if let some r := (← get).taken.lookup a then
      failAt s[3] s!"a column of {f} is at the atom {a}, so at the object `obj {a} : {a}`; `{a}` is already defined {r} as another object"
    if (litLayout t).isNone then
      failAt s[3] s!"a column of {f} is at the atom {a}, and no object of {a} is declared: no literal of {a} is stored"
    return some (Decl.obj p a (.num t))
  if let .error m := Schema.check cs then failAt s[3] m
  return objs ++ [.obj p n (.schema cs)]

/-- The program of the statements `ss`, read in the scope `s₀`, each statement in the scope those before it leave
    (`Parse.after`); and the scope it leaves. -/
def program (fm : FileMap) (s₀ : Parse.S) (ss : Array Syntax) : Except Err (Program × Parse.S) :=
  (ss.toList.foldlM (init := []) (fun ds (x : Syntax) => do
    let es ← if x.getKind == ``sSchemaFrom then schemaFrom x ds else do pure [← stmt x]
    modify (Parse.after · es); pure (ds ++ es)) |>.run fm).run s₀

/-- The schema of the table directory `f` (`Table.readSchema`), each column at its object as a program writes it, and
    the atoms the columns are at (`oexpOf`): what `schema S from "dir"` and `schema% "dir"` read. -/
def diskSchema (f : String) : IO (List (String × OExp) × List Rel.QAtomicType) := do
  let S ← Table.readSchema f
  return (S.map fun (c, o) => (c, (oexpOf o).1), (S.flatMap fun c => (oexpOf c.2).2).eraseDups)

/-- The schemas the statements `ss` read (`schema S from "dir"`, F1), each read here, at elaboration, from its `.d`
    and files (`Table.readSchema`): the program is fixed by the data as it is now, and is elaborated again when the
    data changes. A path that is no literal is left to `schemaFrom`, which refuses it at its position. -/
def diskOf (ss : Array Syntax) (s₀ : Parse.S) : CommandElabM Parse.S := do
  let disk ← ss.toList.filterMapM fun s => do
    let some f := (if s.getKind == ``sSchemaFrom then s[3].isStrLit? else none) | return none
    match ← (diskSchema f).toBaseIO with
    | .error e => throwErrorAt s[3] "{e}"
    | .ok (cs, ts) => return some (f, cs, ts)
  -- `obj V from "dir" c`: the column at the atom its `.d` names, its distinct words in the atom's order
  -- (`Kernel.ascOrd`, as `asc distinct` gives them); an atom with no literal has no element to name (`litLayout`)
  let diskVals ← ss.toList.filterMapM fun s => do
    let some f := (if s.getKind == ``sObjFrom then s[3].isStrLit? else none) | return none
    let c := s[4][0].getId.toString (escape := false)
    match ← (do
      let some (.atom t) ← Table.objOf? f c
        | throw (IO.userError s!"{f}: the column '{c}' is no atom column, and `obj V from` names the elements of one")
      let some ord := if (litLayout t).isSome then Kernel.ascOrd t else none
        | throw (IO.userError s!"obj V from {f} {c}: the column is at the atom {atomName t}, and no object of {atomName t} \
            is declared: no literal of {atomName t} is stored")
      let r ← Table.readVals (.atom t) f c
      let tb : Tab .long (.atom t) ← IO.ofExcept (Table.frame (B := .atom t) r.2.2)
      let ws ← tb.toList.mapM fun (kv : Obj.long.El × (Obj.atom t).El) => do
        let some w := elWord t kv.2 | throw (IO.userError s!"{f}: {c} holds an element of {atomName t} with no stored word")
        pure w
      pure (t, (ws.eraseDups.toArray.qsort (ord · < ord ·)).toList)).toBaseIO with
    | .error e => throwErrorAt s[3] "{e}"
    | .ok r => return some ((f, c), r)
  return { s₀ with disk, diskVals }

/-- The constant `c` as an identifier over the `k` characters written from `p`: where the info tree records a name
    the program's text resolves to `c`. Its info is `original`, the source's own span, since the `.ilean` (the index,
    find-references) keeps only references at original syntax. -/
def identAt (fm : FileMap) (p : Lang.Pos) (k : Nat) (c : Name) : Syntax :=
  (mkIdent c).raw.setInfo (.original "".toRawSubstring (fm.ofPosition ⟨p.line, p.col - 1⟩) "".toRawSubstring
    (fm.ofPosition ⟨p.line, p.col - 1 + k⟩))

/-- The compiled constant `n : ty := v`, kept shallow by sharing: where `v` nests deeper than `d`, each argument nesting
    deeper than `d / 2` is first the compiled constant `n._cut.i` itself. The code generator recurses per nested node
    (`toLCNF`, under `maxRecDepth`), so one literal of a whole program (`toExpr`) fails where its pieces compile. -/
partial def addCut (n : Name) (ty v : Lean.Expr) (d := 64) : MetaM Unit := do
  let rec cut (e : Lean.Expr) : StateT Nat MetaM Lean.Expr := do
    if e.approxDepth.toNat ≤ d then return e
    let e := mkAppN e.getAppFn (← e.getAppArgs.mapM cut)
    if e.approxDepth.toNat ≤ d then return e
    mkAppN e.getAppFn <$> e.getAppArgs.mapM fun a => do
      if a.approxDepth.toNat ≤ d / 2 then return a
      let k := (n ++ `_cut).num (← modifyGet fun i => (i, i + 1))
      addCut k (← Meta.inferType a) a d
      return mkConst k
  let v ← (cut v).run' 0
  addAndCompile <| .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

/-- The scope of a program read here: the current namespace and `open`s. -/
def scopeHere : CommandElabM Parse.S := do
  let (res, ns) := resolverAt (← getEnv) (← getOptions) (Expand.relRegistry.getState (← getEnv)) (← getCurrNamespace) (← getOpenDecls)
  pure { cs := #[], res, ns, finExt := Expand.finOfConst (← getEnv) (← getOptions) }

/-- The programs the constants `used` reach, each after the programs its own names reach, in the order they were
    defined (an import's before the importer's). -/
def homesOf (reg : Expand.Registry) (used : List Name) : List Name :=
  let hs := used.filterMap fun c => (reg.exts[c]?).map (·.2)
  let all := hs.flatMap fun h => ((reg.chains.lookup h).getD []) ++ [h]
  (reg.progs.toList.map (·.1)).filter all.contains

/-- The object instantiation argument of a generic certificate. -/
def substTy : Lean.Expr := mkApp (mkConst ``List [0]) (mkConst ``Rel.Obj)

/-- The types and denotation of a built term at the caller's objects and valuation. -/
def termAt (memo : IO.Ref (Std.HashMap Lean.Expr Lean.Expr)) (ρ : Lean.Expr) (σ : Option Lean.Expr)
    (ph : List QAtomicType) (p : Pos) (side : String) (A B : Obj) (t : Tm A B) :
    TermElabM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let denName := `Rel.Lang.Tm.den
  let t ← ofExcept ((Expand.tmE #[] t).run' {})
  let (a, b) := (Expand.oE A, Expand.oE B)
  let some σ := σ | return (a, b, mkAppN (mkConst denName) #[ρ, a, b, t])
  let ph := toExpr ph
  let inst := mkApp2 (mkConst ``Rel.Obj.inst) ph σ
  let (a', b') := (mkApp inst a, mkApp inst b)
  -- The instantiated term must exist with `σ` still arbitrary, including at any fixed nodes.
  let inst := mkAppN (mkConst ``Tm.instObj) #[ph, σ, a, b, t]
  -- `Meta.whnf` caches no term with a free variable, and `σ` is one: a calc reads one part many times (a step's
  -- sides, each context `lawInContext` tries). No entry for a metavariable, which a `restore` may unassign
  let value ← match (← memo.get)[inst]? with
    | some v => pure v
    | none => do
      let v ← Meta.whnf inst
      unless inst.hasMVar do memo.modify (·.insert inst v)
      pure v
  let .app ok t := value | throwError "rel_program: {p}: cannot instantiate `{side}` at arbitrary objects"
  unless ok.isAppOfArity ``Except.ok 2 do
    throwError "rel_program: {p}: cannot instantiate `{side}` at arbitrary objects"
  pure (a', b', mkAppN (mkConst denName) #[ρ, a', b', t])

/-- `Tm.den ρ` of both sides, using `Tm.instObj` at the theorem's `σ` when it has object variables. -/
def sidesAt (memo : IO.Ref (Std.HashMap Lean.Expr Lean.Expr)) (ρ : Lean.Expr) (c : Expand.Chk) (σ : Option Lean.Expr)
    (ph : List QAtomicType) :
    TermElabM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (p, l, r, _, _, _, ⟨A, B, R, S⟩) := c
  unless (← getEnv).contains `Rel.Lang.Tm.den do
    throwError "rel_program: a proved check requires importing Rel.Lang.Den"
  let (a, b, r') ← termAt memo ρ σ ph p l A B R
  let (_, _, s') ← termAt memo ρ σ ph p r A B S
  pure (a, b, r', s')

/-- The statement of an elaborated certificate, over the object substitution (if generic), the valuation of its
    parameters, and each premise. -/
def goalOf (memo : IO.Ref (Std.HashMap Lean.Expr Lean.Expr)) (c : Expand.Chk) (hs : List Expand.Chk := [])
    (ph : List QAtomicType := []) : TermElabM Lean.Expr := do
  let goal (σ : Option Lean.Expr) := Meta.withLocalDeclD `ρ (mkConst `Rel.Lang.Val) fun ρ => do
    let prop (c : Expand.Chk) : TermElabM Lean.Expr := do
      let (a, b, r, s) ← sidesAt memo ρ c σ ph
      let (_, _, _, eq, _, _, _) := c
      if eq then Meta.mkEq r s
      else Meta.mkAppM ``LE.le #[r, s]
    Meta.mkForallFVars #[ρ] (← hs.foldrM (fun h b => do pure (mkForall `h .default (← prop h) b)) (← prop c))
  if ph.isEmpty then goal none else
    Meta.withLocalDeclD `σ substTy fun σ => do Meta.mkForallFVars #[σ] (← goal (some σ))

/-- The rules that expose a denotation: unfold `Tm.den` and evaluate typed variable lookups. -/
def denRules : MetaM Meta.SimpTheorems := do
  let mut rules : Meta.SimpTheorems := {}
  for d in [`Rel.Lang.Tm.den, `Rel.Lang.Tm.argDen, `Rel.Lang.Val.args] do
    rules ← rules.addDeclToUnfold d
  -- `uni U ; t` and `t` are one closed term; the rule fires before `Tm.den` unfolds its `comp`
  rules ← rules.addConst `Rel.Lang.Tm.uni_comp_den (post := false)
  rules ← rules.addConst `Rel.Lang.Tm.uni_cast_comp_den (post := false)
  -- likewise the guard `dom A × dom B` of a product of two closed operands: a raw `A×B` is the same relation
  rules ← rules.addConst `Rel.Lang.Tm.prodUni_dom_comp_den (post := false)
  -- `Λ(R)` at the set object (`lam R ≫ setify`) is `lamDen R ≫ elems°`, what LeanOut's `Λ R` unfolds to, in any
  -- bracketing; a program that does not import `Laws.Power` cannot name `setifyRow`, so it has no such `Λ` to rewrite
  if (← getEnv).contains `Rel.Lang.lamDen_setifyRow_assoc then
    rules ← rules.addConst `Rel.Lang.Tm.lam_setify_den (post := false)
    for n in [`Rel.Lang.lamDen_setifyRow, `Rel.Lang.lamDen_setifyRow_assoc] do
      rules ← rules.addConst n
  rules ← rules.addConst `Rel.Lang.Val.bind_apply
  rules ← rules.addConst `Rel.Lang.Val.bind_ne
  -- a call is its body read under its arguments (`Tm.den`'s `call` and `argDen`), where a converse's operand
  -- elaborates as `𝟙 ≫ S`: so a definition applied inline and called mean one relation once `𝟙 ≫` is dropped
  rules ← rules.addConst `Relation.eq_comp
  -- and `R 𝟙` is `R` alike: a citation at a bare `𝟙` (`lpComp(R, S, 𝟙, U)`) leaves `R 𝟙` where the step has `R`
  rules ← rules.addConst `Relation.comp_eq
  -- a polynomial relator at identities is `𝟙` (`⟨π₁,π₂⟩`, `[inl,inr]`), and `dom(𝟙)` is `𝟙`: so the guard
  -- `dom(F(𝟙,𝟙))` that a call's converse operand reads at an `F` argument (`P(F(R,S))`) drops
  for n in [`Rel.Core.Rel.rpair_fst_snd, `Rel.Core.Rel.inl_inr_union, `Rel.Lang.Prim.den_domRow_id] do
    rules ← rules.addConst n
  pure rules

/-- `e` with every object-valued part (an `Obj`, a `List Obj`, a `PF Obj b`) evaluated: whnf to a constructor, whose
    arguments are evaluated in turn; a part stuck on an object variable (`σ[k]?` of a free `σ`) fully reduced.
    Definitionally `e`, but the citation's `Obj.inst ts [Obj.inst ts' σ N(A)] A'`, the caller's `Obj.inst ts' σ N(A)`
    and `Tm.instObj`'s `match σ[0 + 1]? with …` become one expression, so simp's `comp_assoc` and the reducible
    comparison meet their objects, where `Obj.inst` does not unfold. -/
def objNorm (e : Lean.Expr) : MetaM Lean.Expr := do
  let objList := mkApp (mkConst ``List [0]) (mkConst ``Rel.Obj)
  Meta.transform (← instantiateMVars e) (pre := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    let .const f _ := e.getAppFn | return .continue
    if (← getEnv).isConstructor f then return .continue
    let ty ← Meta.whnfR (← Meta.inferType e)
    unless ty.isConstOf ``Rel.Obj || ty == objList || ty.isAppOfArity ``Rel.Lang.PF 2 do return .continue
    let w ← Meta.whnf e
    let .const c _ := w.getAppFn | return .done (← Meta.reduce w)
    if (← getEnv).isConstructor c then return .visit w
    return .done (← Meta.reduce w))

/-- `⟦r⟧°` is `⟦r'⟧` for the row `r'` that is `r`'s converse (`conv`), by `Prim.den_conv`: `convTm` elaborates `r°`
    as `r'`, so a law read conversed meets the step's spelling. Only at the `prims` row `r` itself, as `tmE` writes
    it (`toExpr`); its membership and the two lookups are `rfl`. -/
def convRow (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some d := e.app4? ``flip |>.map (·.2.2.2) | return none
  unless d.isAppOfArity `Rel.Lang.Prim.den 4 do return none
  let #[r, A, B, ss] := d.getAppArgs | return none
  -- read off the literal, never `whnf`: a row that is not `tmE`'s literal is left alone, and unfolding it is costly
  let some (Lean.Expr.lit (.strVal s)) := if r.isAppOf ``Prim.mk then r.getAppArgs[0]? else none | return none
  let (some r₀, some t) := (Prim.find? s, (Prim.find? s).bind (·.conv)) | return none
  let some r' := Prim.find? t | return none
  unless toExpr r₀ == r do return none
  -- `Prelude` imports it; a program without it would read no row conversed and miss the law, saying nothing
  unless (← getEnv).contains `Rel.Lang.Prim.den_conv do
    throwError "calcMatch: conversed reading needs Rel.Lang.Prim.den_conv; import Rel.Lang.ConvSpec"
  let some' (ty x : Lean.Expr) := mkApp2 (mkConst ``Option.some [0]) ty x
  let rfl' (a b : Lean.Expr) := do Meta.mkExpectedTypeHint (← Meta.mkEqRefl a) (← Meta.mkEq a b)
  let primTy := mkConst ``Prim
  let found (x : String) := mkApp (mkConst ``Prim.find?) (toExpr x)
  -- stated at `List.find?`, `Prim.find?` unfolded once: `mkAppM` then unifies by structure, where at `Prim.find?` it
  -- would evaluate the lookup by `whnf`, comparing strings down `prims`
  let some fs ← Meta.withTransparency .default (Meta.unfoldDefinition? (found s)) | throwError "rel_program: convRow: Prim.find? does not unfold"
  let mem ← Meta.mkAppM ``List.mem_of_find?_eq_some #[← rfl' fs.headBeta (some' primTy r)]
  let hc ← rfl' (mkApp (mkConst ``Prim.conv) r) (some' (mkConst ``String) (toExpr t))
  let h' ← rfl' (found t) (some' primTy (toExpr r'))
  let pr ← Meta.mkEqSymm (mkAppN (mkConst `Rel.Lang.Prim.den_conv) #[r, mem, toExpr t, toExpr r', hc, h', A, B, ss])
  return some (mkApp4 (mkConst `Rel.Lang.Prim.den) (toExpr r') B A ss, pr)

/-- One premise proof of a calc step (CALC-LEAN G1, `REL_CALC_EMIT`): a hypothesis of the theorem (`hyp`), or a
    certified sibling theorem (`sib`) with its instantiated objects, arguments, and hypothesis indices. -/
inductive EmitPrem where
  | hyp (idx : Nat)
  | sib (law : Lean.Name) (objs : Array Lean.Expr) (args : Array Lean.Expr) (hyps : Array Nat)

/-- One calc step as `certifyCalc` proved it (CALC-LEAN G1, `REL_CALC_EMIT`), every term abstracted over the theorem's `σ`
    (if generic) and `ρ`: its sides as `Tm.den`, `unfold` if a `≜` step, else the theorem it cites (its `rel`; none for
    the hypothesis `hyp`) with its objects, argument denotations, and premise proofs. -/
structure EmitStep where
  isEq : Bool
  a : Lean.Expr
  b : Lean.Expr
  unfold : Option String := none
  law : Option Lean.Name := none
  hyp : Nat := 0
  objs : Array Lean.Expr := #[]
  args : Array Lean.Expr := #[]
  prems : Array EmitPrem := #[]
  tactic : Option Syntax := none

/-- A calc theorem as `certifyCalc` proved it: the row at `p`, its statement and hypotheses as props (abstracted as
    `EmitStep`'s terms are), and its steps. -/
structure EmitThm where
  t : String
  p : Pos
  eq : Bool
  vars : List String
  generic : Bool
  stmt : Lean.Expr
  prems : Array Lean.Expr
  steps : Array EmitStep

/-- `denSimp`'s simp set, built once, and simp's state (its cache of every subterm read) kept across the calls of one
    theorem's calc (`certifyCalc`): a step's law and sides are read again by each context `lawInContext` tries and by
    the rebuilt step, whose context's factors are the step's own. -/
structure DenMemo where
  /-- CALC-LEAN G1 (`REL_CALC_EMIT`): where `certifyCalc` leaves each calc theorem it certified, for `emitPatches`. -/
  emit : Option (IO.Ref (Array EmitThm)) := none
  ctx : Meta.Simp.Context
  state : IO.Ref Meta.Simp.State
  /-- `termAt`'s `Tm.instObj` read at the calc's `σ`, by term. -/
  inst : IO.Ref (Std.HashMap Lean.Expr Lean.Expr)
  /-- The simprocs beside `ctx`'s rules: `rel_den`'s, for a generated `den` (`genRel`); none for a calc. -/
  procs : Meta.Simp.SimprocsArray := #[]
  /-- The program's fold set (`foldSet`), read after `ctx` by `tacStep` on the law and on the step alike: a callee read
      as its `rel` in one and as its body in the other is one term to neither `rw` nor `grw`. -/
  fold : Option (Meta.Simp.Context × IO.Ref Meta.Simp.State) := none

/-- Denotation equations for a fused definition, indexed by the source declaration named in a `≜` step. -/
initialize unfoldRules : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    name := `relUnfoldRules
    initial := {}
    addEntry := fun rules (source, thm) => rules.insert source (thm :: (rules.find? source).getD []) }

syntax (name := relUnfoldAttr) "rel_unfold " ident : attr

initialize registerBuiltinAttribute {
  name := `relUnfoldAttr
  descr := "denotation equation for unfolding a fused Rel definition"
  add := fun decl stx kind => do
    let `(attr| rel_unfold $source:ident) := stx | throwErrorAt stx "expected a Rel definition"
    let source ← Elab.realizeGlobalConstNoOverloadWithInfo source
    discard <| (({} : Meta.SimpTheorems).addConst decl).run {} {}
    unfoldRules.add (source, decl) kind }

def unfoldRowLiteral (r : Lean.Expr) : MetaM Lean.Expr := do
  if r.hasFVar then return r
  let r ← Meta.whnf r
  let some (Lean.Expr.lit (.strVal sym)) := r.getAppArgs[0]? | return r
  let some row := Prim.find? sym | return r
  let literal := toExpr row
  return if ← Meta.isDefEq literal r then literal else r

/-- The elaborator writes a primitive as a constructor literal. Index an unfold equation by that same primitive,
    and evaluate the instantiated objects on the right before simp reads its denotation. -/
def addUnfoldRule (rules : Meta.SimpTheorems) (decl : Name) : MetaM Meta.SimpTheorems := do
  let info ← getConstInfo decl
  let thm := mkConst decl (info.levelParams.map Level.param)
  Meta.forallTelescopeReducing info.type fun xs ty => do
    let some (_, lhs, rhs) := ty.eq? | return ← rules.addConst decl
    unless lhs.isAppOfArity `Rel.Lang.Prim.den 4 do return ← rules.addConst decl
    let #[row, a, b, args] := lhs.getAppArgs | return ← rules.addConst decl
    if row.hasFVar then return ← rules.addConst decl
    let row ← unfoldRowLiteral row
    let lhs := mkApp4 lhs.getAppFn row a b args
    let rhs ← Meta.transform (← objNorm rhs) (pre := fun e => do
      if let some (A, B, _, t) := e.app4? ``cast then
        if ← Meta.isDefEq A B then return .visit t
      if let some (r, a, b, xs) := e.app4? `Rel.Lang.Prim.den then
        let row ← unfoldRowLiteral r
        if row != r then return .visit (mkApp4 e.getAppFn row a b xs)
      return .continue)
    let eq ← Meta.mkEq lhs rhs
    let proof ← Meta.mkExpectedTypeHint (mkAppN thm xs) eq
    let rules ← rules.add (.other decl) info.levelParams.toArray (← Meta.mkLambdaFVars xs proof)
    -- `convTm` may already have written a named converse as its companion row. Lift the same proof through flip.
    let some (companion, h) ← convRow (← Meta.mkAppM ``flip #[lhs]) | return rules
    let #[companionRow, _, _, _] := companion.getAppArgs | return rules
    if companionRow == row then return rules
    let flipAt ← Meta.withLocalDeclD `R (← Meta.inferType lhs) fun R => do
      Meta.mkLambdaFVars #[R] (← Meta.mkAppM ``flip #[R])
    let proof ← Meta.mkEqTrans (← Meta.mkEqSymm h) (← Meta.mkCongrArg flipAt proof)
    rules.add (.other (decl ++ `converse)) info.levelParams.toArray (← Meta.mkLambdaFVars xs proof)

def DenMemo.new (extra : List Name := []) : MetaM DenMemo := do
  let rules ← [`Relation.comp_assoc, `Relation.flip_comp,`Rel.Core.Rel.recip_union,
    `flip_flip, `Rel.Core.Rel.rpair_proj_recip,
    `Rel.Core.Rel.rpair_fst_recip, `Rel.Core.Rel.rpair_snd_recip].foldlM (fun s n => s.addConst n) (← denRules)
  let rules ← extra.foldlM addUnfoldRule rules
  -- `R/S` unfolded to its `(S°\R°)°`: else `recip_recip` reads the reducible `(R/S)°` as `(S°\R°)°°` and leaves
  -- `S°\R°`, so a citation's `((R/S)°)°` ends as `(S°\R°)°` with its operands simplified, where `R/S` kept them
  let rules ← rules.addDeclToUnfold `Rel.Lang.rdivDen
  return { ctx := ← Meta.Simp.mkContext (simpTheorems := #[rules]), state := ← IO.mkRef {}, inst := ← IO.mkRef {} }

/-- `s` restored but the environment kept: a `DenMemo`'s simp cache outlives the restore, and an entry made since may
    cite a declaration made since (`mkAuxLemma`'s `_simp_N`), which the kernel then cannot find (Y8, ListFix). -/
def restoreKeepEnv {m σ} [Monad m] [MonadEnv m] [MonadBacktrack σ m] (s : σ) : m Unit := do
  let env ← getEnv; restoreState s; setEnv env

/-- A denotation simplified by `denRules` and `comp_assoc`, `°` pushed through `;`, `∪` and a product's pair
    `⟨π₁R, π₂S⟩` (a row's `F(R,S)°` elaborates pushed, `convTm`, to `F(R°,S°)`, where a law's `G°` at `G := F(R,S)` reads
    the whole relation conversed), its objects first brought to one spelling (`objNorm`); a side condition on objects
    by defeq, else by `decide` or the default simp set. -/
def denSimp (m : DenMemo) (e : Lean.Expr) (fuel : Nat := 3) : MetaM Meta.Simp.Result := do
  let e' ← objNorm e
  -- the cache is kept only for a term with no metavariable: a caller's `saveState.restore` undoes the assignments an
  -- entry about one relies on
  let keep := !e'.hasMVar
  let (r, s) ← Meta.simpCore e' m.ctx m.procs (discharge? := some denDischarge)
    (← if keep then m.state.get else pure {})
  -- only the caches: `numSteps` is `maxSteps`' count for one call, and would add up over a long calc
  if keep then m.state.set { cache := s.cache, congrCache := s.congrCache, dsimpCache := s.dsimpCache }
  -- a rule's right side brings its own object spelling (`σ₁ [A]`, a `List.headD`) into implicit arguments, from which
  -- unification assigns a later rule's objects (`bind_ne`, `comp_eq`) and then fails reducibly against the normal
  -- spelling beside them: read again from the normalised result until `objNorm` changes nothing
  let r ← match fuel with
    | 0 => pure r
    | fuel + 1 => do
      let n ← objNorm r.expr
      if n == r.expr then pure r else
        let r2 ← denSimp m n fuel
        let p ← Meta.mkEqTrans (← Meta.mkExpectedTypeHint (← r.getProof) (← Meta.mkEq e' n)) (← r2.getProof)
        pure { r2 with proof? := some p }
  if e' == e then return r
  -- the proof is about `e'`; stated about `e`, which it is definitionally, so a caller's `Eq.mp` meets its own term
  return { r with proof? := some (← Meta.mkExpectedTypeHint (← r.getProof) (← Meta.mkEq e r.expr)) }
where
  /-- A side condition on objects by defeq, else by `decide` or the default simp set. -/
  denDischarge : Meta.Simp.Discharge := fun p => Meta.withTransparency .default do
    if let some (_, a, b) := p.eq? then
      -- The caller and the citation can express the same object with different substitutions. The proof is typed `p`:
      -- simp assigns it at reducible transparency (Lean 4.33+), where `a = a` is not `d = domRow`
      if ← Meta.isDefEq a b then return some (← Meta.mkExpectedTypeHint (← Meta.mkEqRefl a) p)
      return none
    let q ← Meta.mkDecide p
    if (← Meta.whnf q).isConstOf ``Bool.true then return some (← Meta.mkDecideProof p)
    -- a bound on a `USize` (`0 < (USize.ofNat 1).toNat`) does not reduce by `decide`, only by the default simp set
    let (r, _) ← Meta.simp p (← Meta.Simp.mkContext (simpTheorems := #[← Meta.getSimpTheorems]))
      (simprocs := #[← Meta.Simp.getSimprocs])
    if r.expr.isConstOf ``True then some <$> Meta.mkOfEqTrue (← r.getProof) else pure none

/-- `r` with each row's converse, which `denSimp` leaves pushed to the rows as `flip (Prim.den r …)`, read as its `conv`
    row (`convRow`). A pass over `denSimp`'s result by `congrArg` at each such row, never a simp pass: simp's traversal
    of the unfolded relation costs a failing reading tens of thousands of heartbeats, where this costs a search. -/
partial def convRows (r : Meta.Simp.Result) : MetaM Meta.Simp.Result := do
  let rows ← IO.mkRef #[]
  r.expr.forEachWhere (fun t => !t.hasLooseBVars && t.isAppOfArity ``flip 4) fun t => rows.modify (·.push t)
  for t in ← rows.get do
    let some (t', pr) ← convRow t | continue
    let f ← Meta.withLocalDeclD `x (← Meta.inferType t) fun x =>
      Meta.mkLambdaFVars #[x] (r.expr.replace fun s => if s == t then some x else none)
    return ← convRows (← r.mkEqTrans { expr := (mkApp f t').headBeta, proof? := some (← Meta.mkCongrArg f pr) })
  return r

/-- `a = b` for two denotations that differ only in how a composition is bracketed (a `≜` step unfolds a definition
    into a chain written flat): both sides read by `denSimp`, whose discharger drops a product's guard (`R×S` against
    the relator's `⟨π₁R, π₂S⟩`, `Tm.prodUni_dom_comp_den`), which a simp without one leaves. -/
def denAssocEq (m : DenMemo) (a b : Lean.Expr) (converses := false) : MetaM (Option Lean.Expr) := do
  let ra ← denSimp m a
  let rb ← denSimp m b
  let (ra, rb) ← if ← Meta.isDefEq ra.expr rb.expr then pure (ra, rb) else do
    unless converses do return none
    let (ra', rb') := (← convRows ra, ← convRows rb)
    unless (ra'.expr != ra.expr || rb'.expr != rb.expr) && (← Meta.isDefEq ra'.expr rb'.expr) do return none
    pure (ra', rb')
  some <$> Meta.mkEqTrans (← ra.getProof) (← Meta.mkEqSymm (← rb.getProof))

/-- A second comparison for `≜` only, using the equations proved for the named definition's fused row. -/
def denUnfoldEq (n : Name) (env : Option Env) (name : String) (a b : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let some env := env | return none
  let source := if (env.defs.lookup name).isSome || (env.defs.lookup (Parse.infixKey name)).isSome then
      Parse.constOf n name
    else match env.res name with
      | .ext e => e.const
      | _ => Parse.constOf n name
  let some rules := (unfoldRules.getState (← getEnv)).find? source | return none
  denAssocEq (← DenMemo.new rules) a b (converses := true)

/-- Use syntactic (reducible) equality first, then expose the denotation equations and evaluate typed variable lookups,
    reading compositions modulo bracketing (`comp_assoc`): a chain is written flat, so a law's `A B` with `B` a chain
    is `A (B₁ B₂)` where the step's `A B₁ B₂` elaborates left-nested; full definitional equality last. -/
def calcMatch (m : DenMemo) (proof ty : Lean.Expr) (subst : Bool) : MetaM (Option Lean.Expr) := do
  let proofTy ← Meta.inferType proof
  if ← Meta.withReducible (Meta.isDefEq proofTy ty) then return some proof
  -- unfolding `Tm.den` by `whnf` reaches every universe's encoded column: two terms that differ only in a call's bound
  -- variable (`call [1] ix` against `call [0] ix`) cost the program's heartbeats there, where the rules below are cheap
  let defEq : MetaM (Option Lean.Expr) := do return if ← Meta.isDefEq proofTy ty then some proof else none
  unless subst && proofTy.getAppFn == ty.getAppFn do return ← defEq
  -- a miss is `.error false` when the relation types do not fit, `.error true` when their simp forms differ
  let bySimp (proof proofTy : Lean.Expr) (conv : Bool) : MetaM (Except Bool Lean.Expr) := do
    let s ← saveState
    -- the relation types first (`Eq`'s, `⊑`'s two objects): they assign the citation's open objects, which simp cannot
    let (pa, ta) := (proofTy.getAppArgs, ty.getAppArgs)
    if pa.size == ta.size then
      for (x, y) in (pa.zip ta).toList.take (pa.size - 2) do
        unless ← Meta.isDefEq x y do restoreKeepEnv s; return .error false
    let (a, b) := (← denSimp m (← instantiateMVars proofTy), ← denSimp m ty)
    -- two simp forms that differ are a mismatch, never handed to `defEq` of the unsimplified types; they are compared
    -- at default transparency, as a call body's `Tm.den` simp leaves folded can be read under `ρ.bind 0 (ρ 0 A B)` or `ρ`.
    -- Else, and always for a law read conversed, each row's converse read as its `conv` row: the law's `U°` at
    -- `U := (𝟙×toList) cons` against the step's `uncons (𝟙×toNonEmpty)`; compared reducibly, so that a miss costs no
    -- unfolding, and a direct reading that rewrote no row is not compared again
    let (a, b) ← if !conv && (← Meta.isDefEq a.expr b.expr) then pure (a, b) else do
      let (a', b') := (← convRows a, ← convRows b)
      unless (conv || a'.expr != a.expr || b'.expr != b.expr) && (← Meta.withReducible (Meta.isDefEq a'.expr b'.expr)) do
        restoreKeepEnv s; return .error true
      pure (a', b')
    let pr ← a.proof?.elim (pure proof) (Meta.mkEqMP · proof)
    .ok <$> Meta.mkExpectedTypeHint (← b.proof?.elim (pure pr) (Meta.mkEqMPR · pr)) ty
  match ← bySimp proof proofTy false with
  | .ok p => return some p
  | .error true => return none
  | .error false => pure ()
  -- the relation types do not fit: the law read conversed, `L° = R°` (`⊑`), the step spelling `L°` as the elaborator
  -- does, each row's converse its `conv` row (`convRow`), `°` pushed inward
  let some (rel, l, r) := proofTy.eq? <|> (proofTy.app4? ``LE.le).map (fun (t, _, l, r) => (t, l, r)) | return none
  let conv ← Meta.withLocalDeclD `X rel fun x => do Meta.mkLambdaFVars #[x] (← Meta.mkAppM ``flip #[x])
  let (lc, rc) := ((mkApp conv l).headBeta, (mkApp conv r).headBeta)
  -- the conversed relation's type against the step's first, as `bySimp` does: it assigns the citation's open objects,
  -- and `≤` on a type with an open object (`Obj.inst σ' A` with `?m` in `σ'`) has no instance
  let some (tyRel, _, _) := ty.eq? <|> (ty.app4? ``LE.le).map (fun (t, _, l, r) => (t, l, r)) | return none
  let s ← saveState
  unless ← Meta.isDefEq (← Meta.inferType lc) tyRel do return none
  let pc ← if proofTy.isAppOfArity ``Eq 3 then Meta.mkCongrArg conv proof else
    -- `L ⊑ R` is pointwise, so `fun b a => proof a b` proves `L° ⊑ R°`
    Meta.forallTelescopeReducing (← Meta.inferType lc) fun xs _ => do
      let #[b, a] := xs | throwError "rel_program: calcMatch: {← Meta.ppExpr lc} is not a binary relation"
      Meta.mkExpectedTypeHint (← Meta.mkLambdaFVars #[b, a] (mkApp2 proof a b)) (← Meta.mkAppM ``LE.le #[lc, rc])
  let some p := (← bySimp pc (← Meta.inferType pc) true).toOption | restoreKeepEnv s; return none
  return some p

/-- `calcMatch` of `h` after its own hypotheses (a sibling `if` premises) are each given by one of `hyps`.
    Returns the instantiated proof and the indices of the hypotheses consumed from `hyps`. -/
partial def calcMatchUnder (m : DenMemo) (hyps : List (Lean.Expr × Nat)) (h premise : Lean.Expr) (subst : Bool) :
    MetaM (Option (Lean.Expr × Array Nat)) := do
  -- `whnfCore`: `whnf` unfolds the conclusion `le R S` (now `R ≤ S`, a `∀`) into a hypothesis
  let .forallE _ dom _ _ := ← Meta.whnfCore (← Meta.inferType h) |
    return (← calcMatch m h premise subst).map (·, #[])
  let some (a, idx) ← hyps.findSomeM? fun (x, i) => return (← calcMatch m x dom subst).map (·, i) | return none
  let some (pr, rest) ← calcMatchUnder m hyps (mkApp h a) premise subst | return none
  return some (pr, #[idx] ++ rest)

/-- `isDefEq` of a sibling's pattern against a premise whose `°` `denSimp` pushed inward: `?x°` against `A ∪ B` takes
    `?x := (A ∪ B)°` (`°` is `flip`, which reducible unification does not invert), the arguments of equal heads
    compared in turn. The caller's `denSimp` of the instantiated sibling then cancels the double `°`. -/
partial def unifyConv (p b : Lean.Expr) : MetaM Bool := do
  if ← Meta.isDefEq p b then return true
  let p ← instantiateMVars p
  let (pf, pargs) := (p.getAppFn, p.getAppArgs)
  -- `R°` is `@flip α β Prop R`: `?x := @flip β α Prop b`, the implicits swapped, so no unifier of `b`'s type is needed
  if let (.const ``flip [u, v, w], #[α, β, φ, x]) := (pf, pargs) then
    if x.getAppFn.isMVar then return ← Meta.isDefEq x (mkApp4 (mkConst ``flip [v, u, w]) β α φ b)
  let (bf, bargs) := (b.getAppFn, b.getAppArgs)
  unless pf.isConst && pf == bf && pargs.size == bargs.size do return false
  for (x, y) in pargs.zip bargs do
    unless ← unifyConv x y do return false
  return true

/-- `e` with each cast whose two types are one object dropped (`Eq.rec`, `Eq.ndrec`, `Eq.mpr`, `cast`: the operand is
    argument 3). `Val.bind_apply` leaves `hA ▸ hB ▸ X` at a lookup whose objects differ only in spelling (a citation's
    free object against the row's), which reducible unification does not see through; the match only guides the
    valuation, which `calcMatch` then checks. -/
def dropCasts (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun e => do
    let .const f _ := e.getAppFn | return .continue
    let n := match f with | ``Eq.rec | ``Eq.ndrec => 6 | ``Eq.mpr | ``cast => 4 | _ => 0
    let args := e.getAppArgs
    let (some x, true) := (args[3]?, n != 0 && n ≤ args.size) | return .continue
    let t := mkAppN x args[n:]
    -- at a new depth: the test assigns no metavariable of the premise, which a failed match does not restore
    let same ← Meta.withNewMCtxDepth do Meta.withTransparency .default do
      Meta.isDefEq (← Meta.inferType e) (← Meta.inferType t)
    return if same then .done t else .continue)

/-- The parameter reads `ρ k P Q` of the simp results `es`, each once, in parameter order (`k`, not the order simp's result
    first reads them), with their `k`: `genCore` and `emitPatches` bind each as a variable `R`. -/
def paramReads (ρ : Lean.Expr) (es : Array Lean.Expr) : MetaM (Except String (Array Lean.Expr × Array Nat)) := do
  let mut ps : Array Lean.Expr := #[]
  for e in es do
    let mut w := e
    repeat
      match w.find? fun s => s.getAppFn == ρ && s.getAppNumArgs == 3 && !s.hasLooseBVars with
      | some p => ps := if ps.contains p then ps else ps.push p; w := w.replace fun s => if s == p then some (mkConst ``True) else none
      | none => break
  -- `Val.bind k` binds `k` at one pair of objects: a parameter read at two cannot be two variables
  let ks ← ps.mapM fun p => match p.getAppArgs with
    | #[k, _, _] => (Meta.evalNat k).run
    | _ => pure none
  if ks.toList.eraseDups.length != ks.size || ks.any (·.isNone) then
    return .error s!"a parameter is read at two pairs of objects: {← ps.mapM (Meta.ppExpr ·)}"
  let sorted := (ps.zip (ks.map (·.getD 0))).qsort (·.2 < ·.2)
  return .ok (sorted.map (·.1), sorted.map (·.2))

/-- The valuation at which the certified sibling `pr` (`∀ ρ, … → concl ρ`, parameters the variables `0 … n-1`) concludes
    `premise`: `concl` at a free valuation `v`, simplified, each lookup `v k A B` a metavariable, unified with the
    simplified premise; then `ρ` with each `k` bound to what its metavariable took and the bound relation arguments;
    `none` when the match leaves a parameter open. Simp does not rewrite a lookup of a metavariable's binding, so the
    match runs on lookups. -/
def siblingValuation (m : DenMemo) (pr ρ premise : Lean.Expr) (n : Nat) :
    MetaM (Option (Lean.Expr × Array Lean.Expr)) := do
  let found : Option (Array (Nat × Lean.Expr × Lean.Expr × Lean.Expr)) ← Meta.withLocalDeclD `v (mkConst `Rel.Lang.Val) fun v => do
    let concl ← Meta.forallTelescope (← Meta.inferType (mkApp pr v)) fun _ t => pure t
    let .fvar vf := v | throwError "rel_program: siblingValuation: the bound valuation {v} is not a local"
    -- `=` against `⊑` and the relation's objects first, as `calcMatch`: the two simps are the costly part
    let (pa, ta) := (concl.getAppArgs, premise.getAppArgs)
    unless concl.getAppFn == premise.getAppFn && pa.size == ta.size do return none
    for (x, y) in (pa.zip ta)[:pa.size - 2] do
      unless ← Meta.isDefEq x y do return none
    let a ← denSimp m concl
    let b ← denSimp m premise
    let seen ← IO.mkRef (#[] : Array (Nat × Lean.Expr × Lean.Expr × Lean.Expr))
    let pat ← Meta.transform a.expr (post := fun e => do
      let .fvar f := e.getAppFn | return .continue
      let #[k, A, B] := e.getAppArgs | return .continue
      unless f == vf do return .continue
      let some k ← Meta.evalNat k | return .continue
      if let some (_, _, _, x) := (← seen.get).find? (·.1 == k) then return .done x
      let x ← Meta.mkFreshExprMVar (← Meta.mkAppM `Rel #[mkApp (mkConst ``Rel.Obj.El) A, mkApp (mkConst ``Rel.Obj.El) B])
      seen.modify (·.push (k, A, B, x))
      return .done x)
    if pat.containsFVar vf then return none
    -- reducibly: every sibling is tried, and default transparency unfolds a wrong one (`down` against `up`) without bound
    -- the casts as `Val.bind_apply` leaves them first: a lookup's metavariable is typed at the cast's objects
    unless ← Meta.withReducible (do
        if ← commitWhen (unifyConv pat b.expr) then return true
        unifyConv pat (← dropCasts b.expr)) do return none
    some <$> (← seen.get).mapM fun (k, A, B, x) => return (k, A, B, ← instantiateMVars x)
  let some found := found | return none
  let mut ρ' := ρ
  let mut args : Array Lean.Expr := #[]
  for k in [0:n] do
    -- a parameter the match leaves open places no instance: the next candidate is tried, and if none places one the
    -- caller names the premise; an error here would end the search at the first such row
    let some (_, A, B, x) := found.find? (·.1 == k) | return none
    if x.isMVar then return none
    ρ' := mkAppN (mkConst `Rel.Lang.Val.bind) #[ρ', toExpr k, A, B, x]
    args := args.push x
  return some (ρ', args)

/-- A certified sibling `c` proving `premise`, with its object arguments inferred from the premise when needed; its
    own hypotheses are given by `hyps`, the theorem's. Returns `(proof, objs, args, hypIndices)`. -/
def siblingProof (m : DenMemo) (ρ : Lean.Expr) (σs : List (Lean.Expr × Array Lean.Expr))
    (hyps : List (Lean.Expr × Nat)) (premise : Lean.Expr)
    (c : Name) (sig : Expand.ThmSig) (subst : Bool) :
    TermElabM (Option (Lean.Expr × Array Lean.Expr × Array Lean.Expr × Array Nat)) := do
  let ph := sig.vars.map (·.2)
  let at? (σ : Option (Lean.Expr × Array Lean.Expr)) :
      TermElabM (Option (Lean.Expr × Array Lean.Expr × Array Lean.Expr × Array Nat)) := do
    let pr := σ.elim (mkConst c) (fun (s, _) => mkApp (mkConst c) s)
    let os := ph.toArray.mapIdx fun i a =>
      (σ.bind fun (_, arr) => arr[i]?).getD (Expand.oE (.atom a))
    unless subst do
      let some (h, hs) ← calcMatchUnder m hyps (mkApp pr ρ) premise subst | return none
      let args ← if sig.params.isEmpty then pure #[] else
        let concl ← Meta.forallTelescopeReducing (← Meta.inferType (mkApp pr ρ)) fun _ t => pure t
        let r ← denSimp m concl
        match ← paramReads ρ #[r.expr] with
        | .ok (ps, _) => pure ps
        | .error _ => return none
      return some (h, os, args, hs)
    let some (ρ', args) ← siblingValuation m pr ρ premise sig.params.length | return none
    let some (h, hs) ← calcMatchUnder m hyps (mkApp pr ρ') premise subst | return none
    return some (h, os, args, hs)
  if ph.isEmpty then return ← at? none
  for σ in σs do
    if let some h ← at? (some σ) then return some h
  Meta.withNewMCtxDepth do
    let os ← ph.mapM fun _ => Meta.mkFreshExprMVar (mkConst ``Rel.Obj)
    let σ ← Meta.mkListLit (mkConst ``Rel.Obj) os
    let some (h, _, args, hs) ← at? (some (σ, os.toArray)) | return none
    for (o, a) in os.zip ph do
      if let .mvar m ← instantiateMVars o then m.assign (Expand.oE (.atom a))
    let os' ← os.toArray.mapM instantiateMVars
    -- a metavariable of the premise is the caller's (a citation's free object, `elems ∋`), which the step match
    -- assigns; only one this search made and left open rejects the proof
    let own ← Meta.getMVars (← instantiateMVars premise)
    let h ← instantiateMVars h
    return if (← Meta.getMVars h).all own.contains then some (h, os', args, hs) else none

/-- An equal pair is `⊑`: a `=` step inside a `⊑` chain. -/
def leOfEq (h : Lean.Expr) : MetaM Lean.Expr := do
  let some (ty, r, _) := (← Meta.inferType h).eq? | throwError "rel_program: leOfEq of a non-equation"
  let refl ← Meta.mkAppM `le_refl #[r]
  -- `le R R` rewritten along `h` in its second argument
  let motive ← Meta.withLocalDeclD `x ty fun x => do
    let .app f _ ← Meta.inferType refl | throwError "rel_program: leOfEq: the type of le_refl is not an application"
    Meta.mkLambdaFVars #[x] (.app f x)
  Meta.mkEqMP (← Meta.mkCongrArg motive h) refl

/-- The factors of a composition, whatever its bracketing. -/
partial def Res.chain : Res → List Res
  | ⟨_, _, .comp R S⟩ => Res.chain ⟨_, _, R⟩ ++ Res.chain ⟨_, _, S⟩
  | r => [r]

/-- The composition of factors whose objects meet. -/
def Res.compose : List Res → Option Res
  | [] => none
  | [r] => some r
  | ⟨A, B, R⟩ :: rs => do
    let ⟨B', C, S⟩ ← Res.compose rs
    if h : B = B' then some ⟨A, C, .comp (cast (congrArg (Tm A) h) R) S⟩ else none

/-- One term: the same objects and the same `Expr` (a term `tmE` cannot build is equal to none). -/
def Res.same (a b : Res) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && match (Expand.tmE #[] a.2.2).run' {}, (Expand.tmE #[] b.2.2).run' {} with
    | .ok x, .ok y => x == y
    | _, _ => false

/-- `r` with its `i`-th part (`Tm.mapM`'s order) replaced by `p`, if `p` has that part's objects. -/
def Res.withPart (r : Res) (i : Nat) (p : Res) : Option Res :=
  let step {C D : Obj} (c : Tm C D) : StateM (Nat × Bool) (Tm C D) := do
    let (j, ok) ← get
    set (j + 1, ok)
    if j != i then return c
    let ⟨C', D', t⟩ := p
    if h : C' = C ∧ D' = D then set (j + 1, true); return cast (by rw [h.1, h.2]) t else return c
  let (t, _, ok) := (r.2.2.mapM step).run (0, false)
  if ok then some ⟨r.1, r.2.1, t⟩ else none

/-- A variable index above every variable and binder in `r`, a call's body included. -/
partial def Res.freshVar (r : Res) : Nat :=
  let own := match r.2.2 with
    | .var k | .nu k .. | .mu k .. | .hylo k .. => k + 1
    | .call ks .. => ks.foldl (fun m k => max m (k + 1)) 0
    | _ => 0
  r.2.2.inner.foldl (fun m p => max m (Res.freshVar p)) own

/-- Each way `a` and `b`, of one type, are one context around a part of each, outermost first: the context with the
    variable `k` at the hole, and the two parts. A composition is read as its chain of factors, so the hole is any
    run of factors the two chains do not share, widened into the shared ends; another node with one differing part
    puts the hole inside that part. -/
partial def holes (k : Nat) (a b : Res) : List (Res × Res × Res) :=
  if Res.same a b then [] else
  let whole : Res × Res × Res := (⟨a.1, a.2.1, .var k⟩, a, b)
  let (fa, fb) := (Res.chain a, Res.chain b)
  let (n, m) := (fa.length, fb.length)
  if n > 1 || m > 1 then
    let p := ((fa.zip fb).takeWhile fun (x, y) => Res.same x y).length
    let s := min (((fa.reverse.zip fb.reverse).takeWhile fun (x, y) => Res.same x y).length) (min n m - p)
    let seg (i j : Nat) : Option (Res × Res × Res) := do
      let ma ← Res.compose ((fa.drop i).take (n - i - j))
      let mb ← Res.compose ((fb.drop i).take (m - i - j))
      let c ← Res.compose (fa.take i ++ [⟨ma.1, ma.2.1, .var k⟩] ++ fa.drop (n - j))
      pure (c, ma, mb)
    let segs := (List.range (p + 1)).flatMap fun i => (List.range (s + 1)).filterMap fun j =>
      if i + j == 0 then none else seg i j
    -- one factor against one: the hole can also be inside it
    let inner := match (fa.drop p).take (n - p - s), (fb.drop p).take (m - p - s) with
      | [x], [y] => ((holes k x y).drop 1).filterMap fun (c, u, v) => do
          pure (← Res.compose (fa.take p ++ [c] ++ fa.drop (n - s)), u, v)
      | _, _ => []
    whole :: segs ++ inner
  else
    let zero {C D : Obj} (_ : Tm C D) : Id (Tm C D) := pure .zero
    let head (r : Res) := (Expand.tmE #[] (Id.run (r.2.2.mapM zero))).run' {}
    let same := match head a, head b with | .ok x, .ok y => x == y | _, _ => false
    let (pa, pb) := (a.2.2.parts, b.2.2.parts)
    match same, (pa.zip pb).zipIdx.filter (fun ((x, y), _) => !Res.same x y) with
    -- all of `holes k x y`, its whole included: here no segment covers the part `i` itself, unlike a chain's factor
    | true, [((x, y), i)] => whole :: (holes k x y).filterMap fun (c, u, v) => do
        pure (← Res.withPart a i c, u, v)
    | _, _ => [whole]

/-- `Tm.den_mono` at `target` (`⟦C⟧(ρ.bind k u) ⊑ ⟦C⟧(ρ.bind k v)`) from `h : u ⊑ v`, its polarity premise by
    `decide`. -/
def denMonoAt (q : Pos) (target h : Lean.Expr) : MetaM Lean.Expr := do
  let (ms, bis, body) ← Meta.forallMetaTelescope (← Meta.inferType (mkConst `Rel.Lang.Tm.den_mono))
  unless ← Meta.isDefEq body target do
    throwError "rel_program: {q}: Tm.den_mono does not state {← Meta.ppExpr target}"
  let hs := ((ms.zip bis).filter (·.2.isExplicit)).map (·.1)
  let (some hp, some hl) := (hs[0]?, hs[1]?) | throwError "rel_program: Tm.den_mono has not two explicit premises"
  let polTy ← instantiateMVars (← Meta.inferType hp)
  unless (← Meta.whnf (← Meta.mkDecide polTy)).isConstOf ``Bool.true do
    throwError "rel_program: {q}: {← Meta.ppExpr polTy} does not reduce to true"
  unless ← Meta.isDefEq hp (← Meta.mkDecideProof polTy) do throwError "rel_program: {q}: cannot assign {← Meta.ppExpr polTy}"
  unless ← Meta.isDefEq hl h do throwError "rel_program: {q}: the cited law does not fit Tm.den_mono's `⊑` premise"
  instantiateMVars (mkAppN (mkConst `Rel.Lang.Tm.den_mono) ms)

/-- For each argument of the constructor `c`: whether it is a term, and whether it is explicit. -/
def ctorArgs (c : Name) : MetaM (Array (Bool × Bool)) := do
  let mut ty := (← getConstInfo c).type
  let mut r := #[]
  while true do
    let .forallE _ d b bi := ty | break
    (ty, r) := (b, r.push (d.getAppFn.isConstOf ``Tm, bi.isExplicit))
  return r

/-- The factors of an instantiated composition, whatever its bracketing (`Res.chain` on `Expr`s). -/
partial def chainE (e : Lean.Expr) : List Lean.Expr :=
  match e.isAppOfArity ``Tm.comp 5, e.getAppArgs with
  | true, #[_, _, _, r, s] => chainE r ++ chainE s
  | _, _ => [e]

/-- `t` with its chain nested right, and `Tm.Assoc t` of it. -/
partial def assocRight (t : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let refl := do return (t, ← Meta.mkAppM `Rel.Lang.Tm.Assoc.refl #[t])
  let (true, #[A, M, D, r, s]) := (t.isAppOfArity ``Tm.comp 5, t.getAppArgs) | refl
  if let (true, #[_, B, _, r₁, r₂]) := (r.isAppOfArity ``Tm.comp 5, r.getAppArgs) then
    let (n, p) ← assocRight (mkAppN (mkConst ``Tm.comp) #[A, B, D, r₁, mkAppN (mkConst ``Tm.comp) #[B, M, D, r₂, s]])
    return (n, ← Meta.mkAppM `Rel.Lang.Tm.Assoc.trans #[← Meta.mkAppM `Rel.Lang.Tm.Assoc.assoc #[r₁, r₂, s], p])
  let (n, p) ← assocRight s
  if n == s then refl else
  return (mkAppN (mkConst ``Tm.comp) #[A, M, D, r, n],
    ← Meta.mkAppM `Rel.Lang.Tm.Assoc.comp #[← Meta.mkAppM `Rel.Lang.Tm.Assoc.refl #[r], p])

mutual
/-- `Tm.Fills k u c a` for instantiated terms (`u : Tm x y`): `a` is the context `c` with its hole `Tm.var k` filled
    by `u`, up to bracketing; none when it is not, or when a binder on the way binds a variable of `u` or the hole is an
    `arg`'s spine (a premise of the constructor does not reduce to `false`). -/
partial def fillsE (k : Nat) (x y u c a : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if c == a then
    let some (A, B) := (← Meta.inferType c).app2? ``Tm | return none
    return mkAppN (mkConst `Rel.Lang.Tm.Fills.keep) #[toExpr k, x, y, u, A, B, c, ← Meta.mkEqRefl (mkConst ``false)]
  if let (true, #[X, Y, j]) := (c.isAppOfArity ``Tm.var 3, c.getAppArgs) then
    -- objects up to reduction: `Obj.inst σ (Obj.arr t)` and `Obj.arr (Obj.inst σ t)` are one object written twice
    let hit := (← Meta.evalNat j) == some k && (← Meta.isDefEq X x) && (← Meta.isDefEq Y y) && (← Meta.isDefEq a u)
    return if hit then mkAppN (mkConst `Rel.Lang.Tm.Fills.hit) #[toExpr k, x, y, u] else none
  if c.isAppOfArity ``Tm.comp 5 then
    -- the hole takes `u`'s factors of `a`'s chain, every other factor of the context one; the chain built so is `a`
    -- up to bracketing, which `Tm.Assoc` derives
    let some ps ← alignE k x y u (chainE c) (chainE a) | return none
    let some (a', pf) ← (fillChainE c).run' ps | return none
    if a' == a then return pf
    let ((n, p), (n', p')) := (← assocRight a', ← assocRight a)
    unless n == n' do return none
    let p ← Meta.mkAppM `Rel.Lang.Tm.Assoc.trans #[p, ← Meta.mkAppM `Rel.Lang.Tm.Assoc.symm #[p']]
    return ← Meta.mkAppM `Rel.Lang.Tm.Fills.reassoc #[pf, p]
  let .const n _ := c.getAppFn | return none
  let .str _ s := n | return none
  let fc : Name := .str `Rel.Lang.Tm.Fills s
  unless a.getAppFn == c.getAppFn && (← getEnv).contains fc do return none
  let (ca, aa, ks) := (c.getAppArgs, a.getAppArgs, ← ctorArgs n)
  unless ca.size == ks.size && aa.size == ks.size do return none
  let mut pre : Array Lean.Expr := #[]
  let mut subs : Array Lean.Expr := #[]
  for ((tm, ex), cx, ax) in ks.zip (ca.zip aa) do
    if tm then
      let some h ← fillsE k x y u cx ax | return none
      subs := subs.push h
    else if cx != ax then return none
    else if ex then pre := pre.push cx
  -- the constructor's other explicit arguments are its premises, each `e = false`: left open, so unifying the parts
  -- states them, then each decided by reducing `e`; one that is not `false` is the `none` the caller falls back on
  let (ms, bis, _) ← Meta.forallMetaTelescope (← Meta.inferType (mkConst fc))
  let ex := ((ms.zip bis).filter (·.2.isExplicit)).map (·.1)
  unless ex.size ≥ pre.size + subs.size do throwError "rel_program: {fc} takes fewer arguments than the node {n} gives"
  let nPrem := ex.size - pre.size - subs.size
  -- explicit arguments in order: the node's own (`pre`), the premises (open), the parts' derivations
  let (given, prem) := (pre ++ subs, (ex.extract pre.size (pre.size + nPrem)))
  for (m, g) in (ex.extract 0 pre.size ++ ex.extract (pre.size + nPrem) ex.size).zip given do
    unless ← Meta.isDefEq (← Meta.inferType m) (← Meta.inferType g) <&&> Meta.isDefEq m g do
      throwError "rel_program: {fc} does not take {← Meta.ppExpr g}"
  for m in prem do
    let some (_, e, _) := (← instantiateMVars (← Meta.inferType m)).eq? |
      throwError "rel_program: {fc}: a premise is not an equation: {← Meta.ppExpr (← Meta.inferType m)}"
    unless (← Meta.whnfD (← instantiateMVars e)).isConstOf ``false do return none
    unless ← Meta.isDefEq m (← Meta.mkEqRefl (mkConst ``false)) do
      throwError "rel_program: {fc}: cannot assign the premise {← Meta.ppExpr (← Meta.inferType m)}"
  let p ← instantiateMVars (mkAppN (mkConst fc) ms)
  if p.hasExprMVar then throwError "rel_program: {fc}: an argument is left open in {← Meta.ppExpr p}"
  return some p

/-- Per factor of the context's chain `cs`, the factor of the filled term it stands for and its `Tm.Fills`: the hole
    `u` itself (taking as many of `as` as `u` has factors), any other factor the next of `as`. -/
partial def alignE (k : Nat) (x y u : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → MetaM (Option (List (Lean.Expr × Lean.Expr)))
  | [], [] => return some []
  | f :: cs, as => do
    let hole ← match f.isAppOfArity ``Tm.var 3, f.getAppArgs with
      | true, #[_, _, j] => pure ((← Meta.evalNat j) == some k)
      | _, _ => pure false
    let (g, as') ← if hole then do
        let some h ← fillsE k x y u f u | return none
        pure ((u, h), as.drop (chainE u).length)
      else match as with
        | g :: as' => do
          let some h ← fillsE k x y u f g | return none
          pure ((g, h), as')
        | [] => return none
    return (g :: ·) <$> (← alignE k x y u cs as')
  | [], _ :: _ => return none

/-- The context's chain `c` rebuilt in its own bracketing from the factors `alignE` gave, with its `Tm.Fills`. -/
partial def fillChainE (c : Lean.Expr) : StateT (List (Lean.Expr × Lean.Expr)) MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if let (true, #[A, M, D, r, s]) := (c.isAppOfArity ``Tm.comp 5, c.getAppArgs) then
    let (some (r', pr), some (s', ps)) := (← fillChainE r, ← fillChainE s) | return none
    return (mkAppN (mkConst ``Tm.comp) #[A, M, D, r', s'], ← Meta.mkAppM `Rel.Lang.Tm.Fills.comp #[pr, ps])
  let p :: ps ← get | return none
  set ps
  return p
end

/-- The step `expected` (`⟦a⟧ρ ⊑ ⟦b⟧ρ`, or `=`) from `step` (`⟦C⟧(ρ.bind k ⟦u⟧ρ) ⊑ ⟦C⟧(ρ.bind k ⟦v⟧ρ)`), by
    `Tm.Fills.den` of `a` as `C` filled by `u` and of `b` as `C` filled by `v`: no reading of either denotation. -/
def fillStep (k : Nat) (ρ C du dv step expected : Lean.Expr) (isEq : Bool) : MetaM (Option Lean.Expr) := do
  let args := expected.getAppArgs
  let (some l, some r) := (args[args.size - 2]?, args.back?) | return none
  let (some a, some b, some u, some v) := (l.getAppArgs.back?, r.getAppArgs.back?, du.getAppArgs.back?,
    dv.getAppArgs.back?) | return none
  let (some (x, y), some (x', y')) := ((← Meta.inferType u).app2? ``Tm, (← Meta.inferType v).app2? ``Tm) | return none
  let (some ha, some hb) := (← fillsE k x y u C a, ← fillsE k x' y' v C b) | return none
  -- `⟦a⟧ρ = ⟦C⟧(ρ.bind k ⟦u⟧ρ)`
  let eqOf (h : Lean.Expr) := do Meta.mkAppM ``And.left #[← Meta.mkAppM `Rel.Lang.Tm.Fills.den #[h, ρ]]
  let (ea, eb) := (← eqOf ha, ← eqOf hb)
  let p ← if isEq then Meta.mkEqTrans ea (← Meta.mkEqTrans step (← Meta.mkEqSymm eb)) else
    Meta.mkEqMPR (← Meta.mkCongr (← Meta.mkCongrArg (mkAppN expected.getAppFn (args.extract 0 2)) ea) eb) step
  some <$> Meta.mkExpectedTypeHint p expected

/-- The step `C[u] = C[v]` (`⊑`) from a cited law `pr` proving `u = v` (`⊑`), for the first context `C` of `holes`
    the law matches: congruence for `=`, `Tm.den_mono` for `⊑` where `Tm.pol` finds the hole positive (a context
    reading it with negative or mixed sign is refused). The whole step is the caller's first try, so not here. -/
def lawInContext (m : DenMemo) (ρ : Lean.Expr) (σ : Option Lean.Expr) (ph : List QAtomicType) (q : Pos) (A B : Obj)
    (a b : Tm A B) (pr expected : Lean.Expr) (isEq subst : Bool) : TermElabM (Except String Lean.Expr) := do
  let k := max (Res.freshVar ⟨A, B, a⟩) (Res.freshVar ⟨A, B, b⟩)
  let mut refused : Option String := none
  let saved ← saveState
  -- a law cited without arguments (`subst` false) is matched by defeq in every context first, then modulo bracketing:
  -- the sub-chain a hole selects is bracketed as the step wrote it, the law's sides as its own definition did; the
  -- second pass is the costly one and a heartbeat budget is shared by the whole program
  for sb in (if subst then [true] else [false, true]) do
    for (⟨CA, CB, C⟩, ⟨X, Y, u⟩, ⟨X', Y', v⟩) in (holes k ⟨A, B, a⟩ ⟨A, B, b⟩).drop 1 do
      -- a failed context must not leave the citation's open objects assigned
      restoreKeepEnv saved
      let (x, y, du) ← termAt m.inst ρ σ ph q "the rewritten part" X Y u
      let (_, _, dv) ← termAt m.inst ρ σ ph q "the rewritten part" X' Y' v
      let part ← if isEq then Meta.mkEq du dv else
        Meta.mkAppM ``LE.le #[du, dv]
      let some h ← (do match ← calcMatch m pr part sb with
        | some h => pure (some h)
        | none => if isEq then calcMatch m (← Meta.mkEqSymm pr) part sb else pure none) | continue
      if !isEq && !C.pol true k then
        refused := some "the cited law fits a part the step's context reads with negative or mixed sign (`Tm.pol`), so `⊑` does not pass through it"
        continue
      let ctxAt (d : Lean.Expr) :=
        termAt m.inst (mkAppN (mkConst `Rel.Lang.Val.bind) #[ρ, toExpr k, x, y, d]) σ ph q "the context" CA CB C
      let step ← if isEq then do
          let motive ← Meta.withLocalDeclD `X (← Meta.inferType du) fun d => do Meta.mkLambdaFVars #[d] (← ctxAt d).2.2
          Meta.mkCongrArg motive h
        else do
          let (oa, ob, cu) ← ctxAt du
          let (_, _, cv) ← ctxAt dv
          denMonoAt q (← Meta.mkAppM ``LE.le #[cu, cv]) h
      let (_, _, cu) ← ctxAt du
      let some C' := cu.getAppArgs.back? | throwError "rel_program: {q}: the context's denotation is not `Tm.den` of a term"
      -- no `Tm.Fills` derivation (a hole that is an `arg`'s spine, or a part naming a binder it sits under): the step
      -- rebuilt around the law is compared with the written one whole
      let r ← match ← fillStep k ρ C' du dv step expected isEq with
        | some p => pure (some p)
        | none => calcMatch m step expected true
      if let some p := r then return .ok p
      refused := some s!"the cited law fits a part, but the context rebuilt around it proves {← Meta.ppExpr (← Meta.inferType step)}"
  let cs := (holes k ⟨A, B, a⟩ ⟨A, B, b⟩).drop 1
  return .error (refused.getD s!"no part of the step is the cited law ({(Res.chain ⟨A, B, a⟩).length}/{(Res.chain ⟨A, B, b⟩).length} factors, {cs.length} contexts:{cs.map fun (_, u, v) => (Res.chain u).length + 100 * (Res.chain v).length})")

/-- `goal` closed by the tactic `tac` of a step's `by`, with the cited law `law` in its context as `h`: the tactic says
    how the law is used, so nothing is searched. Lean's error, an unsolved goal or a `sorry` is the step's refusal. -/
def closeByTactic (law goal : Lean.Expr) (tac : Syntax) : TermElabM (Except String Lean.Expr) := do
  -- both read with their objects evaluated (`objNorm`), as `calcMatch` reads them: the law names them through its own
  -- substitution (`Obj.inst ts [Obj.inst ts' σ A] B`), which no tactic unfolds
  let g ← Meta.mkFreshExprSyntheticOpaqueMVar (← objNorm goal)
  let .mvar gid := g | throwError "closeByTactic: a fresh goal is no metavariable: {g}"
  let (_, g') ← (← gid.assert `h (← objNorm (← Meta.inferType law)) law).intro1P
  -- the tactic's errors go into the step's refusal, not the log: a logged (not thrown) error refuses the step too
  let log ← Core.getMessageLog
  Core.resetMessageLog
  let r ← try
      let gs ← Term.withoutErrToSorry (Tactic.run g' (Tactic.withoutRecover (Tactic.evalTactic tac)))
      if gs.isEmpty then pure none else pure (some s!"unsolved goals\n{← (← addMessageContext (Elab.goalsToMessageData gs)).toString}")
    catch e => pure (some (← (← addMessageContext e.toMessageData).toString))
  let new ← Core.getMessageLog
  Core.setMessageLog log; for m in new.toList do unless m.severity == .error do logMessage m
  let errs ← (new.toList.filter (·.severity == .error)).mapM (·.data.toString)
  if let some e := r then return .error e
  unless errs.isEmpty do return .error ("\n".intercalate errs)
  let p ← instantiateMVars g
  if p.hasSorry then return .error "the tactic leaves `sorry`"
  return .ok (← Meta.mkExpectedTypeHint p goal)

/-- The tactic text `tac` run on `g`: the goals it leaves, or Lean's error (thrown or logged). -/
def runTacText (g : MVarId) (tac : String) : TermElabM (Except String (List MVarId)) := do
  let stx ← match Parser.runParserCategory (← getEnv) `tactic tac with
    | .ok s => pure s
    | .error e => return .error s!"parse `{tac}`: {e}"
  let log ← Core.getMessageLog
  Core.resetMessageLog
  let r ← try .ok <$> Term.withoutErrToSorry (Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic stx)))
    catch e => pure (.error (← (← addMessageContext e.toMessageData).toString))
  let errs ← ((← Core.getMessageLog).toList.filter (·.severity == .error)).mapM (·.data.toString)
  Core.setMessageLog log
  return if errs.isEmpty then r else .error ("\n".intercalate errs)

/-- `denSimp`, then `m`'s fold set when it has one: the one reading `tacStep` gives the law and the step. -/
def denFold (m : DenMemo) (e : Lean.Expr) : MetaM Meta.Simp.Result := do
  let r ← denSimp m e
  let some (f, st) := m.fold | return r
  -- cached as `denSimp`'s: the law and each step's sides are read again by every variant and by `closeNorm`
  let keep := !r.expr.hasMVar
  let (r', s) ← Meta.simpCore r.expr f (s := ← if keep then st.get else pure {})
  if keep then st.set { cache := s.cache, congrCache := s.congrCache, dsimpCache := s.dsimpCache }
  r.mkEqTrans r'

/-- The declarations labelled `a`, a label of `Rel.Core.StepAttr`. Not registered means no module that declares a
    relator is loaded, so none. -/
def relatorLabelled (a : Name) : MetaM (Array Name) := do
  let some ext := (← labelExtensionMapRef.get)[a]? | return #[]
  return ext.getState (← getEnv)

/-- The heads `F` of the converse laws `flip (F R …) = …` that `@[relator]` labelled `relator_recip`. -/
def relatorHeads : MetaM NameSet := do
  (← relatorLabelled `relator_recip).foldlM (init := {}) fun hs n => do
    Meta.forallTelescope (← getConstInfo n).type fun _ b => do
      let some (_, l, _) := b.eq? | throwError "relator_recip {n}: {b} is no equation"
      let some h := (if l.isAppOfArity ``flip 4 then l.appArg!.getAppFn.constName? else none)
        | throwError "relator_recip {n}: its left side {l} is not `flip (F R …)` at a constant F"
      return hs.insert h

/-- Whether `c` is a non-reducible `.rel` program definition whose body's head is an operator that `rel_recip` can
    push `flip` through: `junc`, `rpair`, `⊔`, `flip`, or a relator's map that `@[relator]` recorded (`rprodMap`,
    `Sum.LiftRel`). Not `≫`: unfolding atomic defs like `al.rel` under `flip` hides them from laws stated over `al°`. -/
def isRecipComb (c : Name) : MetaM Bool := do
  let env ← getEnv
  let .str p "rel" := c | return false
  unless (Expand.relRegistry.getState env).exts.contains p do return false
  let some (.defnInfo i) := env.find? c | return false
  if (← getReducibilityStatus c) == .reducible then return false
  Meta.lambdaTelescope i.value fun _ b => do
    let .const h _ := b.getAppFn | return false
    return h == `Rel.Core.Rel.junc || h == `Rel.Core.Rel.rpair || h == `Max.max || h == `flip ||
      (← relatorHeads).contains h

/-- Non-reducible `.rel` program definitions occurring in `e`: a program's definitions and its `Once` constants. -/
def relDefsIn (e : Lean.Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let reg := Expand.relRegistry.getState env
  let mut out : Array Name := #[]
  for c in e.getUsedConstants do
    if let .str p "rel" := c then
      if reg.exts.contains p || reg.calls.any (·.2.const == p) || reg.again.any (·.const == p) then
        if env.find? c matches some (.defnInfo _) then
          if (← getReducibilityStatus c) != .reducible then
            unless out.contains c do out := out.push c
  return out

/-- Whether `k` is a generic/object/type constant that does not uniquely witness a `.rel` definition's body. -/
def isObjOrGeneric (k : Name) : Bool :=
  k == ``Eq || k == ``LE.le || k == ``flip || k == `Relation.Comp ||
  k == ``Max.max || k == ``Min.min || k == ``Prod || k == ``Sum ||
  k == ``List || k == ``Subtype || k == ``Ne || k == ``Not || k == ``PUnit ||
  k == ``Nat || k == ``Int64 || k == `List.Pairwise || k == `Rel.ordVia ||
  k == ``Rel.Obj || k.getPrefix == ``Rel.Obj ||
  k == ``Rel.QAtomicType || k.getPrefix == ``Rel.QAtomicType ||
  k == ``List.nil || k == ``OfNat.ofNat || k == `Rel ||
  k == `Rel.Core.MonoRelator.F

/-- Non-generic, non-instance, non-projection constants in `c`'s unfolded body; when all of them appear in a step
    side or law alongside a folded `c`, an unfolded copy of `c` is present and `rel_step` should unfold `c`. -/
def bodyWitnesses (c : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some (.defnInfo i) := env.find? c | return #[]
  Meta.lambdaTelescope i.value fun _ b => do
    let mut out : Array Name := #[]
    for k in b.getUsedConstants do
      if !isObjOrGeneric k && !(← Meta.isInstance k) && !env.isProjectionFn k && !out.contains k then
        out := out.push k
    return out

/-- Whether `c` has a non-empty witness set whose constants all appear in at least one expression in `esConsts`. -/
def hasUnfoldedBody (c : Name) (esConsts : Array (Array Name)) : MetaM Bool := do
  let ws ← bodyWitnesses c
  return !ws.isEmpty && esConsts.any fun cs => ws.all (cs.contains ·)

/-- CALC-LEAN G1: the step `expected` closed by `rel_step [] h` at `genCore`'s reading, in place of the matcher.
    The law and the step are read by `m`; open `Rel.Obj` metavariables of the law are tried as metavariables and as
    binders (`tacStep`'s `forms`), running `rel_step` on each. Returns the proof and trace, else diagnostics. -/
def tacStep (m : DenMemo) (law expected : Lean.Expr) :
    TermElabM (Except String (Lean.Expr × String)) := do
  let law ← instantiateMVars law
  let hb ← IO.getNumHeartbeats
  let rg ← denFold m expected
  let hbStep := ((← IO.getNumHeartbeats) - hb) / 1000
  let done (pr : Lean.Expr) (how : String) := do
    return .ok (← Meta.mkExpectedTypeHint (← rg.proof?.elim (pure pr) (Meta.mkEqMPR · pr)) expected, s!"{how} stepread {hbStep}")
  if rg.expr.isConstOf ``True then return ← done (mkConst ``True.intro) "read"
  let ms ← (← Meta.getMVars law).filterM fun v => return (← instantiateMVars (← v.getType)).isConstOf ``Rel.Obj
  Meta.withLocalDeclsDND (ms.map fun _ => (`o, mkConst ``Rel.Obj)) fun os => do
    let lawLoc := law.replace fun | .mvar v => (ms.findIdx? (· == v)).bind (os[·]?) | _ => none
    let back := ms.map Lean.Expr.mvar
    let hbR0 ← IO.getNumHeartbeats
    let rLaw ← denFold m (← instantiateMVars (← Meta.inferType lawLoc))
    let p ← rLaw.proof?.elim (pure lawLoc) (Meta.mkEqMP · lawLoc)
    let hbRead := ((← IO.getNumHeartbeats) - hbR0) / 1000
    let ty ← instantiateMVars (← Meta.inferType p)
    let (ga, gb) : Lean.Expr × Lean.Expr := match rg.expr.eq?, rg.expr.app4? ``LE.le with
      | some (_, a, b), _ => (a, b)
      | _, some (_, _, a, b) => (a, b)
      | _, _ => (rg.expr, rg.expr)
    let flipCs : Array String ← liftM (m := MetaM) do
      let aD ← relDefsIn ga
      let bD ← relDefsIn gb
      let gD := aD ++ bD
      let lD ← relDefsIn ty
      let esConsts := #[ga, gb, ty].map (·.getUsedConstants)
      let hasFlip := #[rg.expr, ty].any fun e => (e.find? (·.isConstOf `flip)).isSome
      let mut picked : Array Name := #[]
      for c in gD ++ lD do
        if !picked.contains c then
          if (lD.contains c && !gD.contains c) ||
             (aD.contains c != bD.contains c && !lD.contains c) ||
             (hasFlip && (← isRecipComb c)) ||
             (← hasUnfoldedBody c esConsts) then
            picked := picked.push c
      picked.mapM fun c => return (← PrettyPrinter.ppTerm (mkIdent (`_root_ ++ c))).pretty 100000
    let tacStr := s!"rel_step [{", ".intercalate flipCs.toList}] h"
    let (keep, drop) := (os.zip back).partition fun (o, _) => (ty.find? (· == o)).isSome
    let pb ← Meta.mkLambdaFVars (keep.map (·.1)) (p.replaceFVars (drop.map (·.1)) (drop.map (·.2)))
    let forms := if keep.isEmpty then [("law", pb)] else [("law/mvar", p.replaceFVars os back), ("law", pb)]
    let bounded {α} (x : TermElabM α) : TermElabM (Except String α) :=
      tryCatchRuntimeEx (.ok <$> withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 })
        (Core.withCurrHeartbeats x)) fun e => return .error s!"threw: {← e.toMessageData.toString}"
    let mut errs : Array String := #[]
    for (k, form) in forms do
      let s ← saveState
      let hbAtt ← IO.getNumHeartbeats
      let g@(.mvar gi) ← Meta.mkFreshExprSyntheticOpaqueMVar rg.expr | throwError "tacStep: fresh goal is no metavariable"
      let (_, g') ← (← gi.assert `h (← Meta.inferType form) form).intro1P
      let r ← bounded (runTacText g' tacStr)
      let hbA := ((← IO.getNumHeartbeats) - hbAtt) / 1000
      match r with
      | .ok (.ok []) =>
        return ← done (← instantiateMVars g) s!"rel_step ({k}) lawread {hbRead} att {hbA}"
      | .ok (.ok gs) =>
        let left ← gs.filterM fun g => return !(← g.isAssigned)
        errs := errs.push s!"rel_step ({k}) HB {hbA}: left {← left.mapM fun g => do pure ((toString (← Meta.ppExpr (← instantiateMVars (← g.getType)))).take 600)}"
      | .error e | .ok (.error e) =>
        errs := errs.push s!"rel_step ({k}) HB {hbA}: {e.take 400}"
      restoreKeepEnv s
    let lawRead := (toString (← Meta.ppExpr ty)).take 800
    return .error s!"lawread {hbRead}\n    law read: {lawRead}\n    step read: {(toString (← Meta.ppExpr rg.expr)).take 800}\n    {"\n    ".intercalate errs.toList}"

/-- `forallTelescope` of a calc theorem's goal, its first `n` binders (`goalOf`'s `σ`, `ρ`) at one fvar per binder name
    for every theorem: a `DenMemo` kept across a program's theorems (`tm`) then reads a term once, where a fresh `ρ` per
    theorem missed its simp cache on every term the theorems share (Y9: stepread was mostly a theorem's first step). -/
def calcTelescope {α} (goal : Lean.Expr) (n : Nat) (k : Array Lean.Expr → TermElabM α) : TermElabM α :=
  go n goal #[]
where
  go : Nat → Lean.Expr → Array Lean.Expr → TermElabM α
    | 0, ty, xs => Meta.forallTelescope ty fun ys _ => k (xs ++ ys)
    | i + 1, ty, xs => do
      let .forallE nm d b bi := ty | throwError "rel_program: a calc goal has {i + 1} binders fewer than its σ and ρ: {ty}"
      let id : FVarId := ⟨`_relCalc ++ nm⟩
      Meta.withExistingLocalDecls [.cdecl (← getLCtx).numIndices id nm d bi .default] do
        go i (b.instantiate1 (.fvar id)) (xs.push (.fvar id))

/-- The theorem `t` of the program `n` with steps `:= why` then `x` (`theorem t : e = f := calc …`) certified as the chain
    of its steps, `n.proof.t`: a `≜ m` step compares denotations after expansion, using registered equations for fused
    rows if needed. A step citing a theorem uses that theorem's own `….proof.m`. A chain with a `⊑` step
    (goal `e ⊑ f`) joins by `le_trans`, each `=` step lifted by `leOfEq`.
    A citation can use the elaborated hypotheses and previously certified theorems; a step citing the hypothesis `h`
    takes its premise as the law, matched like a theorem's (whole step, else `lawInContext`). -/
def certifyCalc (n : Name) (thms : Expand.Thms) (p : Pos) (t : String) (eq : Bool)
    (steps : List (Pos × Bool × Expr × Why)) (siblings : List (Name × Expand.ThmSig)) (tm : Option DenMemo := none) :
    TermElabM (Option String) := do
  let env ← getEnv
  unless env.contains `Rel.Lang.Tm.den do
    return some s!"{t}: the program does not import Rel.Lang.Den"
  -- the proof constant of a cited theorem: `h.proof.m` for the constant `h.m` the registry gave it, else the program's own
  let cite : Why → Option Name
    | .unfold .. | .hyp .. => none
    | .thm _ m c _ _ => match c with
      | some (.str h m') => some (.str (h ++ `proof) m')
      | _ => some (n ++ `proof ++ Name.mkSimple m)
  let why := fun (w : Why) => (match w with | .thm _ m _ _ _ | .unfold _ m | .hyp _ m _ _ => m : String)
  if eq && steps.any (!·.2.1) then return some s!"{t}: an `=` theorem has `⊑` steps"
  if let some (q, _, _, w) := steps.find? (fun (_, _, _, w) => (cite w).any (!env.contains ·)) then
    return some s!"{t}: step at {q}: no proof constant for {why w}"
  let some cert := thms.1.lookup p |
    return some s!"{t}: {(thms.2.lookup p).getD "its statement or a step does not type as a `check`"}"
  let m ← DenMemo.new
  -- CALC-LEAN Y pilot: given `tm` (`REL_CALC_TAC=1`) a law step is closed by `tacStep` at genCore's reading; the
  -- matcher runs only on its refusal, which is logged, so one run counts every step
  let goal ← goalOf m.inst cert.statement cert.premises cert.ph
  let generic := !cert.ph.isEmpty
  -- a step that does not hold is the reason the theorem is listed, never an error of the program
  let arity := if generic then 2 else 1
  let value : Except String Lean.Expr ← calcTelescope goal arity fun args => do
    let σ := if generic then args[0]? else none
    let some ρ := args[arity - 1]? | throwError "rel_program: theorem {t} has no valuation binder"
    let premises := args.extract arity args.size
    -- an object variable no side of the statement, a premise or a step names, only a citation's argument (`inl :
    -- B ⟶ B + ?` in `Fcomp(R, inl)`): the citation chooses it, so it is a metavariable the match assigns
    let named := (cert.statement :: cert.premises ++ cert.links.map (·.sides)).flatMap
      fun (_, _, _, _, _, _, ⟨A, B, r, s⟩) => Expand.termAtoms ⟨A, B, r⟩ ++ Expand.termAtoms ⟨A, B, s⟩
    let objAt (σ : Lean.Expr) (o : Obj) := mkApp3 (mkConst ``Rel.Obj.inst) (toExpr cert.ph) σ (Expand.oE o)
    -- the chain so far and whether its proof is `⊑` (else `=`)
    let mut acc : Option (Lean.Expr × Bool) := none
    -- `REL_CALC_EMIT`: each step's citation, objects, arguments, and premise proofs for `emitPatches`
    let relOfProof : Name → Option Name
      | .str (.str h "proof") t => some ((h.str t).str "rel")
      | _ => none
    let stepsOut ← IO.mkRef (#[] : Array EmitStep)
    let objRef ← IO.mkRef (#[] : Array Lean.Expr)
    let argRef ← IO.mkRef (#[] : Array Lean.Expr)
    let premRef ← IO.mkRef (#[] : Array EmitPrem)
    let ab (e : Lean.Expr) : MetaM Lean.Expr := Meta.mkLambdaFVars (args.extract 0 arity) e
    let hypsIdx := premises.toList.zipIdx
    for (q, isEq, _, w) in steps do
      objRef.set #[]; argRef.set #[]; premRef.set #[]
      let tactic := match w with | .thm _ _ _ _ tac | .hyp _ _ _ tac => tac | .unfold .. => none
      let some l := cert.links.find? (·.sides.1 == q) | throwError "rel_program: no elaborated step at {q}"
      let (oa, ob, a, b) ← sidesAt m.inst ρ l.sides σ cert.ph
      let stepProp (x y : Lean.Expr) : MetaM Lean.Expr :=
        if isEq then Meta.mkEq x y
        else Meta.mkAppM ``LE.le #[x, y]
      let step ← match w with
        | .unfold _ name =>
          let r ← if ← Meta.isDefEq a b then Meta.mkEqRefl a else
            let some r ← (do
              if let some r ← denAssocEq m a b then return some r
              denUnfoldEq n cert.env name a b) |
              return .error s!"step at {q}: `≜ {why w}` unfolds a definition, but both sides are not one term: {← Meta.ppExpr a} and {← Meta.ppExpr b}"
            pure r
          if isEq then pure r else leOfEq r
        | _ =>
          let subst := !l.args.isEmpty
          -- the cited law: a hypothesis is the premise itself, already at `ρ` and `σ`; a theorem is its proof constant
          -- at the citation's objects and arguments, its own premises given below
          let mut pr ← match w, cite w with
            | .hyp _ h i _, _ => match premises[i]? with
              | some x => pure x
              | none => throwError "rel_program: {q}: {t} has no hypothesis {i + 1}, which `{h}` names"
            | _, some c => pure (mkConst c)
            | _, none => throwError "rel_program: {q}: `{why w}` cites no law"
          let label := ((cite w).map toString).getD s!"the hypothesis {why w}"
          -- an object the citation's arguments and the step's whole type leave open (`citationArgs`: the `𝟙` of
          -- `(𝟙×A)(𝟙×B)` cited on a part) is a metavariable the match assigns, else its placeholder
          let mut opens : List (Lean.Expr × QAtomicType) := []
          -- the caller's objects, each variable only the arguments name a metavariable of this citation
          let mut σa := σ
          if let (true, some σ) := (subst, σ) then
            let os ← cert.ph.mapM fun a => do
              if named.contains a then return (objAt σ (.atom a), none)
              let m ← Meta.mkFreshExprMVar (mkConst ``Rel.Obj)
              return (m, some (m, a))
            opens := os.filterMap (·.2)
            σa := some (← Meta.mkListLit (mkConst ``Rel.Obj) (os.map (·.1)))
          let mut ρ' := ρ
          for (⟨A, B, x⟩, k) in l.args.zipIdx do
            let (a, b, den) ← termAt m.inst ρ σa cert.ph q s!"argument {k + 1} of {why w}" A B x
            ρ' := mkAppN (mkConst `Rel.Lang.Val.bind) #[ρ', toExpr k, a, b, den]
            argRef.modify (·.push den)
          let mut σ' := σ
          if subst then
            let mut os := #[]
            for (o, ph) in l.objects do
              match o, σa with
              | some o, some σ => os := os.push (objAt σ o)
              | some o, none => os := os.push (Expand.oE o)
              | none, _ =>
                let m ← Meta.mkFreshExprMVar (mkConst ``Rel.Obj)
                opens := opens ++ [(m, ph)]
                os := os.push m
            objRef.set os
            σ' := some (← Meta.mkListLit (mkConst ``Rel.Obj) os.toList)
          -- a generic law cited without arguments: each of its objects is open, since its object variables are its
          -- own and not the caller's by position (`concatFold` at `[[α]]` and at `[[β]]` in one calc)
          else if let some ph := ((cite w).bind (siblings.lookup ·)).map (·.vars.map (·.2)) then
            unless ph.isEmpty do
              let os ← ph.mapM fun a => do pure (← Meta.mkFreshExprMVar (mkConst ``Rel.Obj), a)
              opens := opens ++ os
              objRef.set (os.map (·.1)).toArray
              σ' := some (← Meta.mkListLit (mkConst ``Rel.Obj) (os.map (·.1)))
          if (cite w).isSome then
            if let .forallE _ dom _ _ := (← Meta.inferType pr) then
              if dom == substTy then
                let some σ := σ' | return .error s!"step at {q}: {label} requires an object substitution"
                pr := mkApp pr σ
            pr := mkApp pr ρ'
            if !subst then
              if let some sig := (cite w).bind (siblings.lookup ·) then
                unless sig.params.isEmpty do
                  let concl ← Meta.forallTelescopeReducing (← Meta.inferType pr) fun _ t => pure t
                  let r ← denSimp m concl
                  if let .ok (ps, _) ← paramReads ρ #[r.expr] then argRef.set ps
          let mut ty ← Meta.inferType pr
          let curObjs ← objRef.get
          let objectLists : List (Lean.Expr × Array Lean.Expr) :=
            (σ.map fun s => (s, cert.ph.toArray.map fun a => objAt s (.atom a))).toList ++
            (σ'.map fun s => (s, if curObjs.isEmpty then cert.ph.toArray.map fun a => objAt s (.atom a) else curObjs)).toList
          while true do
            let .forallE _ premise body _ := ty | break
            let h ← hypsIdx.findSomeM? fun (x, i) => return (← calcMatch m x premise subst).map (·, EmitPrem.hyp i)
            let h ← if h.isSome then pure h else
              siblings.findSomeM? fun (c, sig) => do
                let some (p, os, as, hs) ← siblingProof m ρ objectLists hypsIdx premise c sig subst | return none
                let some relC := relOfProof c | return none
                return some (p, EmitPrem.sib relC os as hs)
            let some (h, ep) := h |
              return .error s!"step at {q}: {label} requires the premise {← Meta.ppExpr premise}, with no matching hypothesis or certified theorem"
            pr := mkApp pr h
            ty := body.instantiate1 h
            premRef.modify (·.push ep)
          let expected ← stepProp a b
          let proof ← match tactic with
            | some tac => match ← closeByTactic pr expected tac with
              | .ok proof => pure proof
              | .error e => return .error s!"step at {q}: {label}, by its tactic: {e}"
            | none => do
              let mut viaTac : Option Lean.Expr := none
              if let some tm := tm.filter (·.fold.isSome) then
                let hb ← IO.getNumHeartbeats
                let saved ← saveState
                let r ← tryCatchRuntimeEx (Core.withCurrHeartbeats (tacStep tm pr expected)) fun e => do return .error s!"threw: {← e.toMessageData.toString}"
                let kHB := ((← IO.getNumHeartbeats) - hb) / 1000
                let rel := if isEq then "=" else "⊑"
                match r with
                | .ok (p, how) => logInfo m!"CALCTAC {t} {q} {label} {rel} CLOSED {how} HB {kHB}"; viaTac := some p
                -- logged after the restore: `Core.SavedState.restore` restores the message log too
                | .error e => restoreKeepEnv saved; logInfo m!"CALCTAC {t} {q} {label} {rel} FAILED HB {kHB}: {e}"
              -- an `=` step may read the cited law right to left
              let saved ← saveState
              let whole ← if viaTac.isSome then pure viaTac else (do match ← calcMatch m pr expected subst with
                | some p => pure (some p)
                | none => if isEq then calcMatch m (← Meta.mkEqSymm pr) expected subst else pure none)
              if whole.isNone then restoreKeepEnv saved
              -- else the law rewrites one part of the step, inside a context both sides share
              let (_, _, _, _, _, _, ⟨A, B, tA, tB⟩) := l.sides
              match whole with
              | some proof => pure proof
              | none => match ← lawInContext m ρ σ cert.ph q A B tA tB pr expected isEq subst with
                | .ok proof => pure proof
                | .error e => return .error s!"step at {q}: {label} proves {← Meta.ppExpr (← Meta.inferType pr)}, not {← Meta.ppExpr expected}; {e}"
          for (m, ph) in opens do
            if let .mvar g ← instantiateMVars m then g.assign (Expand.oE (.atom ph))
          let proof ← instantiateMVars proof
          if proof.hasExprMVar then return .error s!"step at {q}: {label} leaves an object of the citation unsolved"
          pure proof
      if tm.any (·.emit.isSome) then
        let (unfold, law, hyp) := match w with
          | .thm _ m c .. => (none, some ((c.getD (n ++ Name.mkSimple m)) ++ `rel), 0)
          | .hyp _ _ i _ => (none, none, i)
          | .unfold _ name => (some name, none, 0)
        let od ← (← objRef.get).mapM fun d => do ab (← instantiateMVars d)
        let ad ← (← argRef.get).mapM fun d => do ab (← instantiateMVars d)
        let pd ← (← premRef.get).mapM fun
          | .hyp i => return EmitPrem.hyp i
          | .sib c os as hs => do
            let os ← os.mapM fun d => do ab (← instantiateMVars d)
            let as ← as.mapM fun d => do ab (← instantiateMVars d)
            return EmitPrem.sib c os as hs
        stepsOut.modify (·.push {
          isEq, a := ← ab a, b := ← ab b, unfold, law, hyp, objs := od, args := ad, prems := pd, tactic })
      acc ← match acc with
        | none => pure (some (step, !isEq))
        | some (s, sLe) =>
          if !sLe && isEq then pure (some (← Meta.mkEqTrans s step, false)) else
            let s ← if sLe then pure s else leOfEq s
            let step ← if isEq then leOfEq step else pure step
            pure (some (← Meta.mkAppM `le_trans #[s, step], true))
    let some (chain, chainLe) := acc | throwError "rel_program: theorem {t} has no steps"
    let chain ← if !eq && !chainLe then leOfEq chain else pure chain
    if let some e := tm.bind (·.emit) then
      let chkProp (c : Expand.Chk) : TermElabM Lean.Expr := do
        let (_, _, r, s) ← sidesAt m.inst ρ c σ cert.ph
        let (_, _, _, isEq, _, _, _) := c
        ab (← if isEq then Meta.mkEq r s else Meta.mkAppM ``LE.le #[r, s])
      let stmt ← chkProp cert.statement
      let prems ← cert.premises.toArray.mapM chkProp
      let steps ← stepsOut.get
      e.modify (·.push { t, p, eq, vars := cert.sig.vars.map (·.1), generic, stmt, prems, steps })
    pure (.ok (← Meta.mkLambdaFVars args chain))
  let value ← match value with | .ok v => pure v | .error e => return some s!"{t}: {e}"
  unless ← Meta.isDefEq (← Meta.inferType value) goal do
    return some s!"{t}: the chain at {p} proves {← Meta.ppExpr (← Meta.inferType value)}, not {← Meta.ppExpr goal}"
  addDecl (.thmDecl { name := n ++ `proof ++ Name.mkSimple t, levelParams := [], type := goal, value })
  pure none


/-- Check each named proof of `prog` (`check e = f by lemma`, `theorem t : e = f by lemma`) against the denotation of
    the typed terms that emission consumes (`checks`, `thms`, matched by position), as the statement `goalOf`:
    `n.proof.check<i>` for the `i`-th proved check, `n.proof.<t>` for the theorem `t`. A `calc` theorem is certified
    by `certifyCalc`; a claim it cannot certify is an error naming the claim and the reason, because a `rel_program` must
    not elaborate with a claim nothing proves. -/
def certify (n : Name) (prog : Program) (checks : List Expand.Chk)
    (thms : Expand.Thms) (inScope : List (Name × Expand.ThmSig)) (tm : Option DenMemo := none) : TermElabM Unit := do
  let mut index := 0
  let mut unproved : List String := []  -- one `line, col: reason` per claim certifyCalc refused
  let mut siblings : List (Name × Expand.ThmSig) := []
  for decl in prog do
    let (p, (q, written), name) ← match decl with
      | .check p _ _ _ _ (some proof) =>
        index := index + 1
        pure (p, proof, Name.mkSimple s!"check{index - 1}")
      -- a law the Lean kernel checked has no certificate to give
      | .«theorem» _ _ _ _ _ _ _ _ _ _ true => continue
      | .«theorem» p t _ _ _ _ _ _ _ (some (q, proof, _)) _ => pure (p, (q, proof), Name.mkSimple t)
      | .«theorem» p t _ _ _ eq _ _ steps none _ =>
        if steps.isEmpty then continue
        -- a theorem is checked against the heartbeat budget of its own, as a `theorem` command is, not the program's
        let (hb, ms) := (← IO.getNumHeartbeats, ← IO.monoMsNow)
        let r ← Core.withCurrHeartbeats (certifyCalc n thms p t eq steps (siblings ++ inScope) tm)
        -- CALC-LEAN Y pilot: each calc theorem's cost (`REL_CALC_HB` set), whether `REL_CALC_TAC` is set or not
        if (← IO.getEnv "REL_CALC_HB").isSome then
          logInfo m!"CALCHB {t} HB {((← IO.getNumHeartbeats) - hb) / 1000} ms {(← IO.monoMsNow) - ms}"
        if let some m := r then unproved := unproved ++ [s!"line {p.line}, col {p.col}: {m}"]
        else if let some cert := thms.1.lookup p then
          siblings := (n ++ `proof ++ Name.mkSimple t, cert.sig) :: siblings
        continue
      | _ => continue
    -- a `by` row too has a budget of its own: a calc row's `withCurrHeartbeats` does not refund the program's, which
    -- every row before it has spent
    let (c, sig) ← Core.withCurrHeartbeats do
      let cert ← match thms.1.lookup p with
        | some cert => pure cert
        | none =>
          let some c := checks.find? (·.1 == p) | throwError "rel_program: no elaborated check at {p}"
          let (_, _, _, _, source, target, _) := c
          pure ({ sig := { vars := [], params := [], source, target }, statement := c, premises := [], links := [] } :
            Expand.ThmChecks)
      let goal ← goalOf (← IO.mkRef {}) cert.statement cert.premises cert.ph
      -- the lemma resolved once, at its text, so the info tree holds the use (hover, go-to-definition, the index)
      let proof ← realizeGlobalConstNoOverloadWithInfo (identAt (← getFileMap) q written.toString.length written)
      -- `by lemma(G, …)`: the lemma at each functor's `PF` (at the objects `σ` under object variables), its arguments
      -- before the goal's own binders left to unification, as a statement on `G(R)` names no `R` of the lemma's
      let cite (σ : Option Lean.Expr) (ty : Lean.Expr) : TermElabM Lean.Expr := do
        let fs := cert.functors.map fun ⟨b, F⟩ => Term.Arg.expr <| match σ with
          | none => Expand.pfExpr F
          | some σ => mkAppN (mkConst ``Rel.Lang.PF.inst) #[toExpr cert.ph, σ, toExpr b, Expand.pfExpr F]
        let f ← Term.elabAppArgs (← Meta.mkConstWithFreshMVarLevels proof) #[] fs.toArray none false false
        let n := (← Meta.forallTelescope (← Meta.inferType f) fun xs _ => pure xs.size) -
          (← Meta.forallTelescope ty fun xs _ => pure xs.size)
        let (ms, _, t) ← Meta.forallMetaBoundedTelescope (← Meta.inferType f) n
        unless ← Meta.isDefEq t ty do
          throwError "rel_program: {proof} at {cert.functors.length} functor(s) proves {← Meta.ppExpr t}, not {← Meta.ppExpr ty}"
        pure (mkAppN f ms)
      let elabProof (σ : Option Lean.Expr) (ty : Lean.Expr) := Term.withoutErrToSorry do
        let value ← if cert.functors.isEmpty then Term.elabTermEnsuringType (mkIdent proof) ty else cite σ ty
        Term.synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if value.hasSorry || (!cert.functors.isEmpty && value.hasExprMVar) then
          throwError "rel_program: proof of {name} at {p} contains an unresolved goal"
        pure value
      let value ← if cert.ph.isEmpty then elabProof none goal else
        -- A lemma can take the object list itself or infer its object arguments at a fixed `σ`.
        match ← observing? (elabProof none goal) with
        | some v => pure v
        | none => Meta.forallBoundedTelescope goal (some 1) fun args ty => do
          Meta.mkLambdaFVars args (← elabProof args[0]? ty)
      let c := n ++ `proof ++ name
      addDecl (.thmDecl { name := c, levelParams := [], type := goal, value })
      pure (c, cert.sig)
    if let .«theorem» .. := decl then siblings := (c, sig) :: siblings
  unless unproved.isEmpty do throwError "{"\n".intercalate unproved}"

/-- Read `prog` as the program `n`, whose scope is `ns` with `os` open, after the programs `homes` it reads. -/
def readAt (n : Name) (prog : Program) (homes : List Name) (ns : Name) (os : List OpenDecl)
    (deferLaws : Option (IO.Ref (Array Expand.RelatorObligation)) := none) :
    CommandElabM Expand.Read := do
  let env ← getEnv
  let opts ← getOptions
  let reg := Expand.relRegistry.getState env
  let progs ← homes.mapM fun m => return (m, ← programOf m)
  let resOf (h : Name) : String → Found :=
    -- a re-read sees the scope `define` saw, where the constants under `n` were not yet declared
    if h == n then (resolverAt env opts reg ns os n.isPrefixOf).1 else
    match reg.progs.find? (·.1 == h) with
    | some (_, ns, os) => (resolverAt env opts reg ns os).1
    | none => fun _ => .none
  let calls ← liftTermElabM reg.call?
  let seen (c : Name) := !n.isPrefixOf c
  match ← liftTermElabM (Expand.read (fun c => if seen c then calls c else none) progs prog n resOf
    (thmSigs := fun c => if seen c then reg.thms.lookup c else none) (deferLaws := deferLaws)).run with
  | .error e => throwError "{e}"
  | .ok r => pure r

/-- The program `n` read again as `define` read it: its definitions, the programs it reads, and its `Expand.Read`. -/
def reread (n : Name) : CommandElabM (Program × List (Name × Program) × Expand.Read) := do
  let prog ← programOf n
  let reg := Expand.relRegistry.getState (← getEnv)
  let some (_, ns, os) := reg.progs.find? (·.1 == n) | throwError "`{n}` is no rel_program"
  let homes := (reg.chains.lookup n).getD []
  let progs ← homes.mapM fun m => return (m, ← programOf m)
  return (prog, progs, ← readAt n prog homes ns os)

/-- The definitions whose `d.den` `genRel` did not prove and the theorems `t` with no Core reading `t.rel`
    (`genCore`), each with the reason: the gaps a `@[rel_den]` law fills. -/
initialize denGaps : SimplePersistentEnvExtension (Name × String) (List (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun l e => e :: l
    addImportedFn := fun as => as.foldl (fun l a => a.toList ++ l) [] }

/-- The definitions whose `d.rel` is the run term's meaning, its callees inlined, since the term built for the
    denotation did not meet it (`genRel`), each with the reason. -/
initialize denFalls : SimplePersistentEnvExtension (Name × String) (List (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun l e => e :: l
    addImportedFn := fun as => as.foldl (fun l a => a.toList ++ l) [] }

/-- The theorem `n : ∀ xs, ty`, proved by `fun xs => v`, exported. -/
def addThm (n : Name) (xs : Array Lean.Expr) (ty v : Lean.Expr) : MetaM Unit := do
  let (ty, v) := (← Meta.mkForallFVars xs ty, ← Meta.mkLambdaFVars xs v)
  withExporting <| addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })

/-- The definition `n := v` (of type `ty`, else `v`'s), exported, not compiled: a relation is a proposition-valued
    function. -/
def addRelDef (n : Name) (v : Lean.Expr) (hints : ReducibilityHints) (ty? : Option Lean.Expr := none) : MetaM Unit := do
  let ty ← ty?.getDM (Meta.inferType v)
  withExporting <| addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints, safety := .safe })

/-- `c_mono : R ≤ R' → … → c.rel X R ≤ c.rel X R'`, `@[gcongr]`, by `gcongr` on `c.rel`'s body `e` (at `xs`, `rs`); the
    reason it is not proved, else. Stated on `c.rel`, so a caller's `gcongr` composes through it. -/
def genMono (c : Name) (xs rs : Array Lean.Expr) (e : Lean.Expr) : TermElabM (Option String) := do
  let env ← getEnv
  let monoC := c.appendAfter "_mono"
  if env.contains monoC then return some s!"mono: {monoC} is declared already"
  Meta.withLocalDeclsDND (← rs.mapIdxM fun i R => return (Name.mkSimple s!"S{i}", ← Meta.inferType R)) fun ss => do
  Meta.withLocalDeclsDND (← (rs.zip ss).mapIdxM fun i (R, S) => return (Name.mkSimple s!"h{i}",
      ← Meta.mkAppM ``LE.le #[R, S])) fun hs => do
  let mv ← Meta.mkFreshExprMVar (← Meta.mkAppM ``LE.le #[e, e.replaceFVars rs ss])
  let .mvar g := mv | throwError "mono: mkFreshExprMVar returned {mv}, not a metavariable"
  -- parsed at run time: `gcongr` is Mathlib's, which a program imports and this module does not
  let tac ← ofExcept (Parser.runParserCategory env `tactic "gcongr")
  let left ← tryCatchRuntimeEx
    (Sum.inr <$> Term.withoutErrToSorry (Tactic.run g (Tactic.evalTactic tac)))
    fun ex => return Sum.inl (← ex.toMessageData.toString)
  match left with
  | .inl msg => return some s!"mono: gcongr: {msg.take 200}"
  | .inr (_ :: _) => return some "mono: gcongr left goals"
  | .inr [] =>
  let concl ← Meta.mkAppM ``LE.le #[mkAppN (mkConst (c ++ `rel)) (xs ++ rs), mkAppN (mkConst (c ++ `rel)) (xs ++ ss)]
  let pf ← Meta.mkExpectedTypeHint (← instantiateMVars mv) concl
  let all := xs ++ rs ++ ss ++ hs
  addThm monoC all concl pf
  -- read as written, `@[gcongr]`: the attribute's name is its syntax kind (`gcongrAttr`), which `elabAttr` knows
  let attr ← ofExcept (Parser.runParserCategory env `attr "gcongr")
  Term.applyAttributes monoC
    #[← elabAttr (mkNode ``Parser.Term.attrInstance #[mkNode ``Parser.Term.attrKind #[mkNullNode], attr])]
  return none

/-- `c_comp : c.rel (R ≫ S) = c.rel R ≫ c.rel S` and `c_id : c.rel 𝟙 = 𝟙`, `@[simp]`, for `c.rel` the map of the relator
    `F` (an abbrev of `F.map`): from `F.map_comp`, `F.map_id`. -/
def genRelatorLaws (c F : Lean.Expr) (n : Name) : MetaM Unit := do
  let ty := mkSort Level.one
  let simpExt := Meta.simpExtension
  Meta.withLocalDeclsDND #[(`α, ty), (`β, ty), (`γ, ty)] fun ts => do
  let #[α, β, γ] := ts | throwError "rel_program: genRelatorLaws: three types"
  Meta.withLocalDeclsDND #[(`R, ← Meta.mkAppM `Rel #[α, β]), (`S, ← Meta.mkAppM `Rel #[β, γ])] fun rs => do
  let #[R, S] := rs | throwError "rel_program: genRelatorLaws: two relations"
  let eq ← Meta.mkEq (← Meta.mkAppM' c #[← Meta.mkAppM `Relation.Comp #[R, S]])
    (← Meta.mkAppM `Relation.Comp #[← Meta.mkAppM' c #[R], ← Meta.mkAppM' c #[S]])
  let pf ← Meta.mkExpectedTypeHint (← Meta.mkEqSymm (← Meta.mkAppM `Rel.Core.Relator.map_comp #[F, R, S])) eq
  let all := ts ++ rs
  addThm (n.appendAfter "_comp") all eq pf
  Meta.addSimpTheorem simpExt (n.appendAfter "_comp") (post := true) (inv := false) .global (eval_prio default)
  let idPf ← Meta.mkAppM `Rel.Core.Relator.map_id #[F, α]
  let some (_, _, rhs) := (← Meta.inferType idPf).eq? | throwError "rel_program: Relator.map_id is not an equation"
  let eq ← Meta.mkEq (← Meta.mkAppM' c #[mkApp (mkConst ``Eq [Level.one]) α]) rhs
  addThm (n.appendAfter "_id") #[α] eq (← Meta.mkExpectedTypeHint idPf eq)
  Meta.addSimpTheorem simpExt (n.appendAfter "_id") (post := true) (inv := false) .global (eval_prio default)

/-- A call `c`'s meaning, `Tm.den`'s or `Tm.argDen`'s, by `c.den` (`genRel`) at the call's objects and arguments: so
    a caller reads its callee's `c.rel`. Found by the name `c`, not as a simp lemma: its left side holds `c`'s body,
    and a discrimination-tree key over a long inlined body overflows the stack. -/
def callDen : Meta.Simp.Simproc := fun e => do
  let (t, ss) ← match e.getAppFnArgs with
    | (`Rel.Lang.Tm.den, #[_, _, _, t]) => pure (t, ← Meta.mkAppOptM ``List.nil #[mkConst `Rel.Lang.Sem])
    | (`Rel.Lang.Tm.argDen, #[_, _, _, t, ss]) => pure (t, ss)
    | _ => return .continue
  let (`Rel.Lang.Tm.call, #[A, B, ks, c, _, _, b]) := t.getAppFnArgs | return .continue
  let some c := c.name? | return .continue
  let some d := (← getEnv).find? (c ++ `den) | return .continue
  let (ms, _, ty) ← Meta.forallMetaTelescope d.type
  let some (_, l, r) := ty.eq? | return .continue
  let e' := mkAppN (mkConst `Rel.Lang.Tm.den) #[← Meta.mkAppM `Rel.Lang.Val.args #[ks, ss], A, B, b]
  unless ← Meta.withReducible (Meta.isDefEq l e') do return .continue
  let r ← instantiateMVars r
  if r.hasExprMVar then return .continue
  -- `e = e'` is the call clause of `Tm.den`/`Tm.argDen`, by `rfl`
  let pf ← Meta.mkExpectedTypeHint (← instantiateMVars (mkAppN (mkConst d.name) ms)) (← Meta.mkEq e r)
  return .visit { expr := r, proof? := some pf }

/-- `callDen` at its two patterns, a pre-procedure: before `Tm.den` unfolds the call to its body. -/
def callDenProcs : MetaM Meta.Simp.Simprocs := do
  let obj := mkConst ``Rel.Obj
  let A ← Meta.mkFreshExprMVar obj; let B ← Meta.mkFreshExprMVar obj
  let ρ ← Meta.mkFreshExprMVar (mkConst `Rel.Lang.Val)
  let call := mkAppN (mkConst `Rel.Lang.Tm.call) #[A, B, ← Meta.mkFreshExprMVar none, ← Meta.mkFreshExprMVar none,
    ← Meta.mkFreshExprMVar none, ← Meta.mkFreshExprMVar none, ← Meta.mkFreshExprMVar none]
  let pats := #[mkAppN (mkConst `Rel.Lang.Tm.den) #[ρ, A, B, call],
    mkAppN (mkConst `Rel.Lang.Tm.argDen) #[ρ, A, B, call, ← Meta.mkFreshExprMVar none]]
  pats.foldlM (init := {}) fun s p => do
    return s.addCore (← Meta.DiscrTree.mkPath p) `Rel.Lang.Embed.callDen false (.inl callDen)


/-- `e` with each `Obj.El A` reduced (`Set A.El × Set B.El`, not `(A.set.prod B.set).El`): the type a Lean term
    beside it meets at reducible transparency, where `Obj.El` does not unfold. -/
def elReduce (e : Lean.Expr) : MetaM Lean.Expr := Meta.transform e (post := fun s => do
  if !s.isAppOfArity ``Rel.Obj.El 1 then return .continue
  let s' ← Meta.whnfR s
  return if s' == s then .done s else .visit s')

/-- `elReduce` plus reducing `Rel.Core.MonoRelator.F` (e.g. `listRelator.F α` → `List α`), so emitted types and
    `calc` ascriptions never mismatch `def` relators against concrete types. -/
def normRelTy (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← elReduce e
  Meta.transform e (post := fun s => do
    if s.isAppOfArity `Rel.Core.MonoRelator.F 4 && !s.hasMVar then
      let s' ← Meta.whnfD s
      return if s' == s then .done s else .visit s'
    return .continue)

/-- One definition `c`'s link to `Core.Rel` (CALC-LEAN L3, `doc/calc-lean.zh.typ`): `c.rel`, the meaning of its term
    `t` with each variable its reduced meaning reads (`ρ k P Q`) a parameter, over the objects `atoms` stands
    at; `c.den : ⟦t⟧ρ = c.rel X (ρ k P Q)…` by `simp only` over `denRules`, `@[rel_den]` and `callDen` (a caller
    reads its callee's `rel`); `c_mono` where it has parameters; for a relator's map, `c.rel` an abbrev of `F.map`
    over types with `c_comp`, `c_id`. The reason no `den` is, else. -/
def genRel (ρ : Lean.Expr) (m : DenMemo) (c : Name) (atoms : List Lean.Expr) (binds : List Nat)
    (params : List (Nat × Obj × Obj)) (r : Res) (u : Except Err Res) :
    TermElabM (Option String) := withCurrHeartbeats do
  let env ← getEnv
  let relC := c ++ `rel
  if env.contains relC then return some s!"{relC} is declared already"
  let ⟨A, B, t⟩ := r
  let te ← ofExcept ((Expand.tmE #[] t).run' {})
  -- `u`: the term built for the denotation (`Once.den`), its callees' calls kept; the run term where it is the same
  let ue : Except String Lean.Expr ← match u with
    | .error e => pure (.error s!"the term built for the denotation does not build: {e}")
    | .ok u => if u.1 == A && u.2.1 == B then .ok <$> ofExcept ((Expand.tmE #[] u.2.2).run' {}) else
      throwError "rel_program: {c}: the term built for the denotation is at {repr u.1} ⟶ {repr u.2.1}, the run term at {repr A} ⟶ {repr B}"
  -- implicit: a `lean` theorem writes `moves ≫ trans`, the objects read off the types its neighbours meet
  Meta.withLocalDecls (atoms.toArray.mapIdx fun i _ => (Name.mkSimple s!"X{i}", .implicit, fun _ => pure (mkConst ``Rel.Obj))) fun xs₀ => do
  let sub (xs : Array Lean.Expr) (e : Lean.Expr) : Lean.Expr :=
    (atoms.zip xs.toList).foldl (fun e (a, x) => e.replace fun s => if s == a then some x else none) e
  -- generic over its objects where the term stays well-typed with a variable for each placeholder; a node whose
  -- proof reads the placeholder (a `decide` on its atom) keeps the definition at its placeholders
  let gen ← try Meta.check (sub xs₀ te) *> pure true catch _ => pure false
  let xs := if gen then xs₀ else #[]
  let o (A : Obj) := sub xs (Expand.oE A)
  let lhs := mkAppN (mkConst `Rel.Lang.Tm.den) #[ρ, o A, o B, sub xs te]
  -- twice: a simproc that answers `.done` (`rowDen`) leaves its result to no other rule (`mapDen_eq_listRelator`)
  let simp2 (e : Lean.Expr) : TermElabM (Except String Meta.Simp.Result) := tryCatchRuntimeEx
    (do let r ← denSimp m e; Except.ok <$> r.mkEqTrans (← denSimp m r.expr))
    fun ex => return .error (← ex.toMessageData.toString)
  let r ← match ← simp2 lhs with
    | .error msg => return some s!"den: simp: {msg.take 200}"
    | .ok r => pure r
  -- `c.rel` is the meaning of the term built for the denotation, where each call reads its callee's `rel`; the run
  -- term meets it once the callees' `rel`s unfold (`isDefEq`), so `r`'s proof states `c.den` of the run term. Where
  -- they do not meet, the run term's meaning, its callees inlined, is `c.rel`
  let fall (why : String) : TermElabM Lean.Expr := do modifyEnv (denFalls.addEntry · (c, why)); pure r.expr
  let dE ← match ue with | .error why => fall why | .ok ue => if ue == te then pure r.expr else
    match ← (try Meta.check (sub xs ue) *> pure none catch ex => some <$> ex.toMessageData.toString) with
    | some msg => fall s!"the term built for the denotation does not type-check: {msg.take 200}"
    | none => match ← simp2 (mkAppN (mkConst `Rel.Lang.Tm.den) #[ρ, o A, o B, sub xs ue]) with
      | .error msg => fall s!"den of the term built for the denotation: simp: {msg.take 200}"
      | .ok d => do
        let d ← instantiateMVars d.expr
        if ← Meta.isDefEq (← instantiateMVars r.expr) d then pure d else fall "its meaning does not meet the run term's"
  -- the parameters are the variables the reduced den reads, at the objects it reads them (`ρ k P Q`): a record kept
  -- beside the term (the placeholder a numeric variable stood at) spelled them otherwise. Ordered as `binds`, the
  -- order the definition declares them (`cond(K, D, R, S)` reads `K, R, D, S`); one declared and unread kept
  let e₀ ← instantiateMVars dE
  let mut w := e₀
  let mut ps := #[]
  repeat
    match w.find? fun s => s.getAppFn == ρ && s.getAppNumArgs == 3 && !s.hasLooseBVars with
    | some p => ps := ps.push p; w := w.replace fun s => if s == p then some (mkConst ``True) else none
    | none => break
  let kOf (p : Lean.Expr) : TermElabM (Option Nat) := match p.getAppArgs[0]? with
    | some a => (Meta.evalNat a).run
    | none => pure none
  let read ← ps.filterMapM kOf
  for (k, P, Q) in params do
    unless read.contains k do ps := ps.push (mkApp3 ρ (toExpr k) (o P) (o Q))
  let pos (p : Lean.Expr) : TermElabM Nat := return ((← kOf p).bind binds.idxOf?).getD binds.length
  ps := ((← ps.toList.mapM fun p => return (← pos p, p)).mergeSort (·.1 ≤ ·.1)).map (·.2) |>.toArray
  Meta.withLocalDeclsDND (← ps.mapIdxM fun i p => return (Name.mkSimple s!"R{i}", ← Meta.inferType p)) fun rs => do
  let e := (ps.zip rs).foldl (fun e (p, R) => e.replace fun s => if s == p then some R else none) e₀
  if let some v := e.find? (·.getAppFn == ρ) then return some s!"den: a variable stays: {← Meta.ppExpr v}"
  -- reduced once no syntax is left: a `Tm`/`Prim` node is what a `Tm.den` or `Prim.den` still reads, while the
  -- semantic defs (`foldDen`, `lamDen`, `σ₁`) are the den's own vocabulary
  let left := e.getUsedConstants.filter fun n => match env.find? n with
    | some (.ctorInfo v) => v.induct == ``Rel.Lang.Tm || v.induct == ``Rel.Lang.Prim
    | _ => false
  unless left.isEmpty do return some s!"den: syntax stays: {left.toList.eraseDups.take 8}"
  -- a relator's map `F.map R` alone, `F` over types (`O = Type`): `c.rel` is `F.map` itself, over any types, so
  -- its functor laws are `F`'s
  let relator := match e.getAppFn, e.getAppArgs, rs with
    | .const `Rel.Core.MonoRelator.map us, #[O, El, mr, _, _, R'], #[R] => match mr with
      | .app (.app (.app (.const `Rel.Core.Relator.toMonoRelator _) _) _) F =>
        if R' == R && !F.hasFVar && O == mkSort Level.one then some (us, O, El, mr, F) else none
      | _ => none
    | _, _, _ => none
  let rhs ← match relator with
    | some (us, O, El, mr, F) => do
      let ty := mkSort Level.one
      Meta.withLocalDecl `α .implicit ty fun α => Meta.withLocalDecl `β .implicit ty fun β => do
      Meta.withLocalDeclD `S (← Meta.mkAppM `Rel #[α, β]) fun S => do
        let v ← Meta.mkLambdaFVars #[α, β, S] (mkAppN (mkConst `Rel.Core.MonoRelator.map us) #[O, El, mr, α, β, S])
        -- typed at `F`'s object map reduced (`List α`, not `listRelator.F α`), the type a Lean term beside it has, so
        -- `simp`/`rw` (reducible) meet one type in `N inl ≫ graph zip`
        let Fo (t : Lean.Expr) := Meta.whnfD (mkAppN (mkConst `Rel.Core.MonoRelator.F us) #[O, El, mr, t])
        let ty ← Meta.mkForallFVars #[α, β, S] (← Meta.mkAppM `Rel #[← Fo α, ← Fo β])
        addRelDef relC v .abbrev (some ty)
        setReducibilityStatus relC .reducible
      genRelatorLaws (mkConst relC) F c
      Meta.mkAppM' (mkConst relC) ps
    | none => do
      let v ← Meta.mkLambdaFVars (xs ++ rs) e
      -- typed at each `Obj.El` reduced (`Set A.El × Set B.El`, not `(A.set.prod B.set).El`): the type a Lean term
      -- beside it in a `lean` theorem meets
      let ty ← elReduce (← Meta.inferType v)
      addRelDef relC v (.regular (getMaxHeight (← getEnv) v + 1)) (some ty)
      pure (mkAppN (mkConst relC) (xs ++ ps))
  let eq ← Meta.mkEq lhs rhs
  let pf ← Meta.mkExpectedTypeHint (← r.getProof) eq
  let denC := c ++ `den
  addThm denC (xs.push ρ) eq pf
  if rs.isEmpty || relator.isSome then return none
  genMono c xs rs e

/-- `denSimp`'s memo with the `rel_den` theorems and simprocs and `callDenProcs`: the reading every `d.den` is proved by. -/
def relDenMemo : MetaM DenMemo := do
  let some ext ← Meta.getSimpExtension? `rel_den |
    throwError "rel_program: the simp set `rel_den` is not declared: import Rel.Run.Lang.DenAttr (Rel.Lang.Den does)"
  let some procs ← Meta.Simp.getSimprocExtension? `rel_den |
    throwError "rel_program: the simproc set of `rel_den` is not declared: import Rel.Run.Lang.DenAttr"
  let m ← DenMemo.new
  return { m with ctx := m.ctx.setSimpTheorems (m.ctx.simpTheorems.push (← ext.getTheorems)),
                  procs := #[← procs.getSimprocs, ← callDenProcs] }

/-- The programs whose names a `lean` theorem of `n` reads by its short name, in shadowing order: those `os` opens,
    then `n`. -/
def scopeProgs (reg : Expand.Registry) (n : Name) (os : List OpenDecl) : List Name :=
  os.filterMap (fun | .simple p _ => if reg.progs.any (·.1 == p) then some p else none | _ => none) ++ [n]

/-- The definitions and objects of the program `p`, each by its short name with its constant. -/
def progNames (reg : Expand.Registry) (p : Name) : List (String × Name) :=
  reg.exts.toList.filterMap fun (c, _, h) => match c with
    | .str q x => if h == p && q == p then some (x, c) else none
    | _ => none

/-- The `rel` each short name of the programs `progs` reads as: one per name, a later program's shadowing an
    earlier one's. -/
def scopeRels (env : Environment) (reg : Expand.Registry) (progs : List Name) : Std.HashMap String Name :=
  progs.foldl (fun m p => (progNames reg p).foldl (fun m (x, c) =>
    if env.contains (c ++ `rel) then m.insert x (c ++ `rel) else m.erase x) m) ∅

/-- Whether `e`'s type is a relation `α → β → Prop`. -/
def isRelation (e : Lean.Expr) : MetaM Bool := do
  Meta.forallTelescopeReducing (← Meta.inferType e) fun as b => pure (as.size == 2 && b.isProp)

/-- Whether `e` holds a relation that reads none of the parameters `rs` (`inl`, `graph f`, `𝟙`, `⦇…⦈` over them):
    a body with none is an operator on its parameters alone (`unenum(I, D) ≜ I D`), whose fold would rename every
    composite of its shape. -/
partial def holdsRel (rs : Array Lean.Expr) (e : Lean.Expr) : MetaM Bool := do
  if !e.hasLooseBVars && !e.hasAnyFVar (fun x => rs.contains (.fvar x)) && (e.isApp || e.isConst) then
    if ← isRelation e then return true
  match e with
  | .app f a => holdsRel rs f <||> holdsRel rs a
  | .lam _ _ b _ | .mdata _ b => holdsRel rs b
  | _ => pure false

/-- `n`'s fold set (CALC-LEAN K3): what `genCore` derives, read in the program's vocabulary. `≫` right-nested
    (`denSimp`'s nesting, and most `lean` rows'); a relator's spelling labelled `relator_fold` as its map (`⟨π₁R, π₂S⟩`
    as `R×S`); each definition `c` of `cs` (`junc`, the `rel` of each name the program reads) folded back over its
    body at priority `p`, smaller bodies first so a caller's body is read with its callees folded, and also as the head of a longer chain (`body ≫ Z`). -/
def foldSet (cs : List (Name × Nat)) : MetaM Meta.Simp.Context := withCurrHeartbeats do
  let mut s : Meta.SimpTheorems := {}
  for c in #[`Relation.comp_assoc] ++ (← relatorLabelled `relator_fold) do
    s ← s.addConst c
  let assoc ← Meta.Simp.mkContext (simpTheorems := #[← ({} : Meta.SimpTheorems).addConst `Relation.comp_assoc])
  -- a relator's map is a reducible `abbrev` (`genRel`): the same term to a reducible match, nothing to fold
  -- a theorem's `t.rel` (the scope names it too) has no body to fold
  let defs ← cs.filterMapM fun (c, p) => do
    match ← getConstInfo c with
    | .defnInfo i => return if (← getReducibilityStatus c) == .reducible then none else some (i.value.approxDepth, i, p)
    | .thmInfo _ => return none
    | _ => throwError "rel_program: fold: `{c}` is neither a definition nor a theorem"
  for (_, i, p) in defs.toArray.qsort (·.1 < ·.1) do
    s ← withCurrHeartbeats <| Meta.lambdaTelescope i.value fun bs b => do
      -- the relation parameters, not the objects or types the body is over (`junc`'s `α β γ`)
      let rs ← bs.filterM isRelation
      unless ← holdsRel rs b do return s
      let (r, _) ← Meta.simp b (← Meta.Simp.mkContext (simpTheorems := #[s]))
      let lhs := r.expr
      -- a binder the folded body does not show is one simp could not assign
      unless bs.all (·.occurs lhs) do return s
      let rhs := mkAppN (.const i.name (i.levelParams.map .param)) bs
      let pf ← Meta.mkExpectedTypeHint (← Meta.mkEqSymm (← r.getProof)) (← Meta.mkEq lhs rhs)
      let ls := i.levelParams.toArray
      let s ← s.add (.other (i.name ++ `fold)) ls (← Meta.mkLambdaFVars bs pf) (prio := p)
      unless lhs.isAppOfArity `Relation.Comp 5 do return s
      let #[α, _, γ, _, _] := lhs.getAppArgs | return s
      -- `body ≫ Z` right-nested: the body as the head of a longer chain, where no subterm is the body alone
      Meta.withLocalDeclD `δ (← Meta.inferType γ) fun δ => do
      Meta.withLocalDeclD `Z (← mkArrow γ (← mkArrow δ (mkSort 0))) fun Z => do
        let (c, _) ← Meta.simp (← Meta.mkAppM `Relation.Comp #[lhs, Z]) assoc
        let f ← Meta.mkAppOptM `Relation.Comp #[some α, some γ, some δ]
        let pf ← Meta.mkEqTrans (← Meta.mkEqSymm (← c.getProof)) (← Meta.mkCongrFun (← Meta.mkCongrArg f pf) Z)
        s.add (.other (i.name ++ `foldChain)) ls (← Meta.mkLambdaFVars (bs ++ #[δ, Z]) pf) (prio := p)
  Meta.Simp.mkContext (simpTheorems := #[s])

/-- The fold set of the program `n` opening `opens`: `junc` and the `rel` of each name in its scope, `n`'s own first
    where two bodies agree. Before `n`'s definitions are registered (`certify`), the opened programs' names alone. -/
def progFold (n : Name) (opens : List OpenDecl) : MetaM Meta.Simp.Context := do
  let env ← getEnv
  let reg := Expand.relRegistry.getState env
  foldSet ((`Rel.Core.Rel.junc, 1000) :: (scopeRels env reg (scopeProgs reg n opens)).toList.map fun (_, c) =>
    (c, if c.getPrefix.getPrefix == n then 1100 else 1000))

/-- The theorem `t`'s Core reading `relC` (CALC-LEAN): `pf = n.proof.t : ∀ σ ρ, ⟦e⟧ρ = ⟦f⟧ρ` read by the same
    `denSimp` as each `d.den`, at the row's object variables `vars` for `σ` and a variable `R` for each parameter read
    `ρ k P Q`, proved by `pf` at the `ρ` binding each `R` (`Val.bind`). Derived, so no row restates it; a `lean`
    theorem reads `t` as it, as it reads a definition `d` as `d.rel`. The reason it is not stated, else. -/
def genCore (m : DenMemo) (fold : Meta.Simp.Context) (pf relC : Name) (vars : List String) : TermElabM (Option String) := withCurrHeartbeats do
  if (← getEnv).contains relC then return some s!"{relC} is declared already"
  let obj := mkConst ``Rel.Obj
  let val := mkConst `Rel.Lang.Val
  let ty := (← getConstInfo pf).type
  Meta.withLocalDecls (vars.toArray.map fun x => (Name.mkSimple x, .implicit, fun _ => pure obj)) fun xs => do
  let (σ, ty) ← match ty with
    | .forallE _ (.app (.const ``List _) _) b _ => do
      let σ ← Meta.mkListLit obj xs.toList
      pure (#[σ], b.instantiate1 σ)
    | t => pure (#[], t)
  let .forallE _ _ b _ := ty | return some s!"core: {pf} binds no valuation"
  Meta.withLocalDeclD `ρ val fun ρ => do
  let t := b.instantiate1 ρ
  let r ← tryCatchRuntimeEx (do let r ← denSimp m t; Except.ok <$> r.mkEqTrans (← denSimp m r.expr))
    fun ex => return .error (← ex.toMessageData.toString)
  let r ← match r with | .error msg => return some s!"core: simp: {msg.take 200}" | .ok r => pure r
  let e₀ ← instantiateMVars r.expr
  let (ps, _) ← match ← paramReads ρ #[e₀] with | .error msg => return some s!"core: {msg}" | .ok r => pure r
  Meta.withLocalDeclsDND (← ps.mapIdxM fun i p => return (Name.mkSimple s!"R{i}", ← Meta.inferType p)) fun rs => do
  let e := (ps.zip rs).foldl (fun e (p, R) => e.replace fun s => if s == p then some R else none) e₀
  -- `ρ` left as an argument: a term `denSimp` does not read (a `Tm.den ρ (cast …)`), the gap a `rel_den` law fills
  if let some v := e.find? (·.getAppArgs.contains ρ) then
    return some s!"core: denSimp leaves {(toString (← Meta.ppExpr v)).take 300}"
  let env ← getEnv
  let left := e.getUsedConstants.filter fun n => match env.find? n with
    | some (.ctorInfo v) => v.induct == ``Rel.Lang.Tm || v.induct == ``Rel.Lang.Prim
    | _ => false
  unless left.isEmpty do return some s!"core: syntax stays: {left.toList.eraseDups.take 8}"
  -- `ρ₀` binds each read; `ρ₀ k P Q = R` by unfolding `Val.bind` (its `j = k` and object tests decided by simp)
  let ρ₀ := (ps.zip rs).foldl (init := mkConst `Rel.Lang.Val.empty) fun v (p, R) =>
    mkAppN (mkConst `Rel.Lang.Val.bind) (#[v] ++ p.getAppArgs ++ #[R])
  let ctx ← Meta.Simp.mkContext (simpTheorems := #[← (← Meta.getSimpTheorems).addDeclToUnfold `Rel.Lang.Val.bind])
  let eqs ← (ps.zip rs).mapM fun (p, R) => do
    let goal ← Meta.mkEq (p.replaceFVar ρ ρ₀) R
    let (res, _) ← Meta.simp goal ctx (simprocs := #[← Meta.Simp.getSimprocs])
    unless res.expr.isConstOf ``True do throwError "rel_program: {relC}: simp leaves {res.expr} for {goal}"
    Meta.mkOfEqTrue (← res.getProof)
  -- `n.proof.t σ ρ₀`, read by `r` at `ρ₀`, its reads then rewritten to the `R`s one at a time
  let h₀ ← Meta.mkEqMP ((← r.getProof).replaceFVar ρ ρ₀) (mkAppN (mkConst pf) (σ.push ρ₀))
  let (_, h) ← (ps.zip (rs.zip eqs)).foldlM (init := (e₀.replaceFVar ρ ρ₀, h₀)) fun (cur, h) (p, R, q) => do
    let p₀ := p.replaceFVar ρ ρ₀
    let motive ← Meta.withLocalDeclD `v (← Meta.inferType R) fun v =>
      Meta.mkLambdaFVars #[v] (cur.replace fun s => if s == p₀ then some v else none)
    pure ((mkApp motive R).headBeta, ← Meta.mkEqNDRec motive h q)
  -- read in the program's vocabulary (`foldSet`), the proof carried over by the fold's equation
  let fr ← tryCatchRuntimeEx (Except.ok <$> (·.1) <$> Meta.simp e fold) fun ex => return .error (← ex.toMessageData.toString)
  let fr ← match fr with | .error msg => return some s!"core: fold: {msg.take 200}" | .ok r => pure r
  -- simp closes `a = a` to `True`: a statement whose two sides fold to one name is a gap, never a vacuous row
  unless ← Meta.forallTelescope fr.expr fun _ b => return b.isAppOfArity ``Eq 3 || b.isAppOfArity ``LE.le 4 do
    return some s!"core: fold: the statement became {← Meta.ppExpr fr.expr}"
  let tyR ← Meta.mkForallFVars rs fr.expr
  let used := xs.filter fun x => x.occurs tyR
  let ty ← Meta.mkForallFVars used tyR
  let v ← Meta.mkLambdaFVars (used ++ rs) (← Meta.mkEqMP (← fr.getProof) (← Meta.mkExpectedTypeHint h e))
  -- a variable `X` the statement does not read is fixed at the placeholder `general`, as `σ`'s default reads it
  let gen := mkApp (mkConst ``Rel.Obj.atom) (mkConst ``Rel.QAtomicType.general)
  let unused := xs.filter fun x => !used.contains x
  let ty ← elReduce (ty.replaceFVars unused (unused.map fun _ => gen))
  let v := v.replaceFVars unused (unused.map fun _ => gen)
  withExporting <| addDecl (.thmDecl { name := relC, levelParams := [], type := ty, value := v })
  return none

/-- `genRel` for each definition of the program `n` (`Expand.emit`'s `Read`): its `Once`s, callees first as they were
    elaborated, then its closed definitions; a definition of `prog` with no `den` recorded in `denGaps` with the
    reason. -/
def genRels (n : Name) (opens : List OpenDecl) (prog : Program) (r : Expand.Read) : TermElabM Unit := do
  -- a module that does not import the denotation states no `den` (a test of the elaborator alone)
  unless (← getEnv).contains `Rel.Lang.Tm.den do return
  let (ds, _, _, _, _, os, _, ks, dens) := r
  -- one simp set, one `ρ` and so one cache for the program: a callee's body, inlined in each caller's run term, is
  -- simplified once
  let m ← relDenMemo
  Meta.withLocalDeclD `ρ (mkConst `Rel.Lang.Val) fun ρ => do
  let gaps ← os.filterMapM (fun o => do
    let ph := o.ph.take o.gen.length
    let ps := o.params.mapIdx fun i (P, Q, _) => (o.gen.length + i, P, Q)
    return (← genRel ρ m o.const (ph.map (Expand.oE ∘ .atom)) o.binds ps o.res o.den).map (o.const, ·))
  let runnable := ds ++ ks
  let gaps := gaps ++ (← dens.filterMapM fun (x, u) => do
    let c := Parse.constOf n x
    let t ← match runnable.lookup x, u with
      | some t, _ | none, .ok t => pure t
      | none, .error e => return some (c, s!"den: {e}")
    return (← genRel ρ m c [] [] [] t u).map (c, ·))
  -- every relation definition is an obligation: one no term was built for has no `rel` and says so
  let env ← getEnv
  let bare := prog.filterMap fun
    | .defn _ x _ (.rel _) _ =>
      let c := Parse.constOf n x
      if env.contains (c ++ `rel) || gaps.any (·.1 == c) then none
      else some (c, "no term: a pair test, or a body expanded at each use")
    | _ => none
  -- each certified theorem `t` read at Core as `n.t.rel`, the name a `lean` theorem reads `t` by (`elabLean`), in the
  -- names it reads, `n`'s own first where two bodies agree
  let fold ← if prog.any (· matches .«theorem» _ _ _ _ _ _ _ _ _ _ false) then progFold n opens else Meta.Simp.mkContext
  let thms ← prog.filterMapM fun
    | .«theorem» p t .. => do
      let c := n.str t
      let some cert := r.2.2.2.1.1.lookup p | return none
      unless env.contains (n ++ `proof ++ .mkSimple t) do return none
      return (← genCore m fold (n ++ `proof ++ .mkSimple t) (c ++ `rel) (cert.sig.vars.map (·.1))).map (c, ·)
    | _ => pure none
  for g in gaps ++ bare ++ thms do modifyEnv (denGaps.addEntry · g)

/-- `n`'s scope `ns`, `os` as a `lean` theorem reads it: a name of `n` or of a program `os` opens reads as its `rel`
    (`moves` is `moves.rel`, own names shadowing opened ones), and every other constant of those programs (a law, a
    `lean` theorem) by its name. -/
def leanOpens (env : Environment) (n : Name) (os : List OpenDecl) : List OpenDecl :=
  let reg := Expand.relRegistry.getState env
  let progs := scopeProgs reg n os
  let rels := scopeRels env reg progs
  let hidden (p : Name) := (progNames reg p).map (Name.mkSimple ·.1)
  let os' := os.map fun | .simple p ex => .simple p (if progs.contains p then ex ++ hidden p else ex) | o => o
  rels.toList.map (fun (x, c) => OpenDecl.explicit (.mkSimple x) c) ++ .simple n (hidden n) :: os'

def leanScope (n ns : Name) (os : List OpenDecl) : CommandElabM (Scope → Scope) := do
  let opens := leanOpens (← getEnv) n os
  return fun sc => { sc with currNamespace := ns, openDecls := opens }

/-- An `open` of `leanOpens` as the command that makes it, its names absolute. -/
def openText (tk : String → Bool) : OpenDecl → String
  | .simple p ex => s!"open _root_.{s p}{if ex.isEmpty then "" else s!" hiding {" ".intercalate (ex.map s)}"}\n"
  | .explicit x c => s!"open _root_.{s c.getPrefix} renaming {s (.mkSimple (c.updatePrefix .anonymous).toString)} → {s x}\n"
where s (n : Name) := n.toStringWithToken (isToken := tk)

/-- The statement `lean theorem t … := proof` of the program `n` (CALC-LEAN L5): Lean elaborates and checks it as the
    theorem `n.t` in `leanScope`, and returns `n.t`. Declared as `_root_.n.t`, since inside the namespace `n` a name
    would read as its `Decl`. -/
def elabLean (n ns : Name) (os : List OpenDecl) (s : Syntax) : CommandElabM Name := do
  let d := s[1]
  unless d[1].getKind == ``Parser.Command.theorem do throwErrorAt d "a program states a Lean `theorem` only"
  let id := d[1][1][0]
  let d := d.setArg 1 (d[1].setArg 1 (d[1][1].setArg 0 (mkIdentFrom id (`_root_ ++ n ++ id.getId))))
  withScope (← leanScope n ns os) (elabCommand d)
  return n ++ id.getId

private partial def projectLawRel (params : List (Lean.Expr × String))
    (heads : NameMap (String × Nat)) (e : Lean.Expr) : MetaM (Option Lang.Expr) := do
  if let some x := params.lookup e then return some (.name {} x)
  let project := projectLawRel params heads
  match e.getAppFnArgs with
  | (``Eq, #[_]) => return some (.op {} .id [] [])
  | (`Relation.Comp, #[_, _, _, l, r]) =>
    let some l ← project l | return none
    let some r ← project r | return none
    return some (.comp l r)
  | (``flip, #[_, _, _, a]) => return (← project a).map (.conv {})
  | (head, args) =>
    let some (name, arity) := heads.find? head | return none
    let args ← args.filterM isRelation
    if args.size != arity then return none
    let mut parts := []
    for arg in args do
      let some part ← project arg | return none
      parts := part :: parts
    return some (if parts.isEmpty then .name {} name else .app {} name parts.reverse)

/-- A denotation can push converse through the body of the relator before printing it.
    Fold that body using the same denotation simplifier, with the actual declaration as its source. -/
private def projectLawSide (params : List (Lean.Expr × String)) (heads : NameMap (String × Nat))
    (e other : Lean.Expr) : MetaM (Option Lang.Expr) := do
  let project := projectLawRel params heads
  if let some side ← project e then return some side
  let (head, _) := other.getAppFnArgs
  let some (_, arity) := heads.find? head | return none
  if arity == 0 then return none
  let .defnInfo info ← getConstInfo head | return none
  let levels := info.levelParams.map Level.param
  let m ← relDenMemo
  let rules ← Meta.lambdaTelescope info.value fun bs body => do
    let r ← denSimp m (← Meta.mkAppM ``flip #[body])
    let r ← r.mkEqTrans (← denSimp m r.expr)
    unless bs.all (·.occurs r.expr) do return ({} : Meta.SimpTheorems)
    let named ← Meta.mkAppM ``flip #[mkAppN (mkConst head levels) bs]
    let eq ← Meta.mkEq r.expr named
    let proof ← Meta.mkExpectedTypeHint (← Meta.mkEqSymm (← r.getProof)) eq
    ({} : Meta.SimpTheorems).add (.other head) info.levelParams.toArray (← Meta.mkLambdaFVars bs proof)
  let ctx ← Meta.Simp.mkContext (simpTheorems := #[rules])
  let (result, _) ← Meta.simp e ctx
  project result.expr

/-- Read a relator law from a kernel-checked theorem type. Its parameters are quantified relations
    and its definition heads are registered denotations. -/
private def lawRow? (n c : Name) : MetaM (Option Expand.LawRow) := Core.withCurrHeartbeats do
  let env ← getEnv
  let some (.thmInfo info) := env.find? c | return none
  let reg := Expand.relRegistry.getState env
  let used := info.type.getUsedConstants
  let heads := reg.exts.toList.foldl (init := ({} : NameMap (String × Nat))) fun map (d, ext, home) =>
    let rel := d ++ `rel
    if !used.contains rel then map else match d, env.find? rel with
    | .str _ key, some (.defnInfo _) =>
      map.insert rel (if home == n then key else d.toString, ext.arity)
    | _, _ => map
  Meta.forallTelescope info.type fun bs concl => do
    let params ← bs.filterM isRelation
    let names := params.toList.zipIdx.map fun (b, i) => (b, s!"R{i}")
    let view : Lean.Expr → Option (Bool × Lean.Expr × Lean.Expr) := fun e =>
      (e.eq?.map fun (_, l, r) => (true, l, r)) <|>
        (e.app4? ``LE.le).map fun (_, _, l, r) => (false, l, r)
    let project := projectLawRel names heads
    let some (eq, l, r) := view concl | return none
    let some left ← projectLawSide names heads l r | return none
    let some right ← projectLawSide names heads r l | return none
    let mut hyps := []
    for b in bs do
      let ty ← Meta.inferType b
      if ← Meta.isProp ty then
        let some (eq, l, r) := view ty | return none
        let some l ← project l | return none
        let some r ← project r | return none
        hyps := (l, some (eq, r)) :: hyps
      else if !params.contains b && !ty.isConstOf ``Rel.Obj && !ty.isSort then
        return none
    return some ⟨names.map (·.2), left, right, eq, hyps.reverse⟩


/-- Format an identifier with Lean's pretty-printer so guillemet names (`«nilF#0»`, `«⊕»`) keep their quotes. -/
def ppIdent (nm : Name) : MetaM String :=
  return (← PrettyPrinter.ppTerm (mkIdent nm)).pretty 100000

/-- Annotate applications of constants that have implicit `Rel.Obj` binders (and no typeclass instance binders) with
    `pp.explicit := true` on the outer application and `false` on their explicit arguments, so `PrettyPrinter.ppExpr`
    with `pp.analyze` prints implicit `Rel.Obj` arguments without unfolding typeclass dictionaries. -/
def markImpObj (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun s => do
    if s.isApp then
      if let .const _ _ := s.getAppFn then
        let cty ← Meta.inferType s.getAppFn
        let args := s.getAppArgs
        let (hasImpObj, hasInst) ← Meta.forallBoundedTelescope cty (some args.size) fun bs _ => do
          let mut impObj := false
          let mut inst := false
          for b in bs do
            let .fvar id := b | throwError "markImpObj: telescope binder {b} is not a free variable"
            let d ← id.getDecl
            if d.binderInfo.isInstImplicit then inst := true
            if !d.binderInfo.isExplicit && (← instantiateMVars d.type).isConstOf ``Rel.Obj then impObj := true
          return (impObj, inst)
        if hasImpObj && !hasInst then
          let args' ← Meta.forallBoundedTelescope cty (some args.size) fun bs _ => do
            (args.zip bs).mapM fun (a, b) => do
              let .fvar id := b | throwError "markImpObj: telescope binder {b} is not a free variable"
              let d ← id.getDecl
              if !d.binderInfo.isExplicit && (← instantiateMVars d.type).isConstOf ``Rel.Obj then
                return a
              else if (match a with | .mdata d _ => d.getBool `pp.explicit false | _ => false) then
                return a
              else
                return a.setPPExplicit false
          return .done ((mkAppN s.getAppFn args').setPPExplicit true)
    return .done s)

/-- Format `.rel` constant `c` as an unambiguous identifier in the current Lean scope: its short name in `rels` if
    that resolves uniquely to `c`, otherwise `unresolveNameGlobalAvoidingLocals c` (or `_root_.` qualified). -/
def resolveDefIdent (rels : Std.HashMap String Name) (c : Name) : MetaM String := do
  if let some (k, _) := rels.toList.find? (·.2 == c) then
    let short := Name.mkSimple k
    if let [(c', [])] ← resolveGlobalName short then
      if c' == c then return ← ppIdent short
  let u ← unresolveNameGlobalAvoidingLocals c
  if let [(c', [])] ← resolveGlobalName u then
    if c' == c then return ← ppIdent u
  ppIdent (`_root_ ++ c)

/-- Names of `isRecipComb` definitions occurring in `es` when `flip` appears, so `rel_step [ds]` unfolds them before
    `rel_recip` pushes `flip` inward. -/
def flipDefs (rels : Std.HashMap String Name) (es : Array Lean.Expr) : MetaM (Array String) := do
  unless es.any fun e => (e.find? (·.isConstOf `flip)).isSome do return #[]
  let out ← IO.mkRef (#[] : Array String)
  for e in es do
    Meta.forEachExpr e fun s => do
      if let .const c _ := s then
        if ← isRecipComb c then
          let nm ← resolveDefIdent rels c
          out.modify fun arr => if arr.contains nm then arr else arr.push nm
  out.get

/-- Map each constant `c ∈ cs` to its unambiguous identifier in the current Lean scope, deduplicated. -/
def shortNames (rels : Std.HashMap String Name) (cs : Array Name) : MetaM (Array String) := do
  let mut out : Array String := #[]
  for c in cs do
    let nm ← resolveDefIdent rels c
    unless out.contains nm do out := out.push nm
  return out

/-- Unfolding a definition can expose the body of another definition that the law still names, as well as internal
    non-scope `.rel` specialisations (e.g. `.form.…` / `.num.…`) referenced inside its own body. Collect both
    transitively so `rel_step [ds]` reaches a fixpoint. -/
private def completeUnfolds (rels : Std.HashMap String Name) (foldedIn : Name → MetaM (Array Name))
    (candidates picked : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let inScope (d : Name) := rels.toList.any (·.2 == d)
  let mut out := picked
  let mut i := 0
  while let some c := out[i]? do
    for d in ← foldedIn c do
      if candidates.contains d && !out.contains d then out := out.push d
    if let some (.defnInfo info) := env.find? c then
      for b in ← relDefsIn info.value do
        if !inScope b && !out.contains b then out := out.push b
    i := i + 1
  return out

/-- Names of definitions to pass to `rel_step [ds]` for a law or hypothesis step (`a ⊑/= b` closed by `lawConcl`),
    covering asymmetric definitions between goal sides and law, definitions explicitly unfolded earlier in the
    theorem, and `isRecipComb` definitions under `flip`. -/
def stepDefs (rels : Std.HashMap String Name) (foldedIn : Name → MetaM (Array Name)) (thUnfolded : Array Name)
    (a b lawConcl : Lean.Expr) : MetaM (Array String) := do
  let aD ← relDefsIn a
  let bD ← relDefsIn b
  let gD := aD ++ bD
  let lD ← relDefsIn lawConcl
  let esConsts := #[a, b, lawConcl].map (·.getUsedConstants)
  let hasFlip := #[a, b, lawConcl].any fun e => (e.find? (·.isConstOf `flip)).isSome
  let mut picked : Array Name := #[]
  for c in gD ++ lD do
    if !picked.contains c then
      let symDiff := aD.contains c != bD.contains c
      if (lD.contains c && !gD.contains c) ||
         (symDiff && !lD.contains c) ||
         (gD.contains c && thUnfolded.contains c && (!lD.contains c || symDiff)) ||
         (hasFlip && (← isRecipComb c)) ||
         (← hasUnfoldedBody c esConsts) then
        picked := picked.push c
  let missing := (gD ++ lD).filter fun d => !(aD.contains d && bD.contains d && lD.contains d)
  shortNames rels (← completeUnfolds rels foldedIn missing picked)

/-- Names of definitions to pass to `rel_step [ds]` for a premise proof `lawConcl ⊢ premTy`. -/
def premDefs (rels : Std.HashMap String Name) (foldedIn : Name → MetaM (Array Name))
    (premTy lawConcl : Lean.Expr) : MetaM (Array String) := do
  let gD ← relDefsIn premTy
  let lD ← relDefsIn lawConcl
  let hasFlip := #[premTy, lawConcl].any fun e => (e.find? (·.isConstOf `flip)).isSome
  let mut picked : Array Name := #[]
  for c in gD ++ lD do
    if !picked.contains c then
      if (gD.contains c != lD.contains c) || (hasFlip && (← isRecipComb c)) then
        picked := picked.push c
  shortNames rels (← completeUnfolds rels foldedIn (gD ++ lD) picked)

/-- Format a `.rel` theorem citation `c` with its explicit `Rel.Obj` arguments, relation arguments, and premise
    proofs (`EmitPrem`), along with its instantiated conclusion `lawConcl`, for `emitText`. Telescope only extracts
    expressions (no `pp`/`premDefs`/recursion inside `forallTelescope`, avoiding binder-name shadowing `✝`). -/
partial def emitLawText (env : Environment) (reg : Expand.Registry) (rels : Std.HashMap String Name)
    (foldedIn : Name → MetaM (Array Name))
    (rename : Name → Option String) (pp : Lean.Expr → TermElabM String) (thmPrems : Array Lean.Expr)
    (c : Name) (objs args : Array Lean.Expr) (prems : Array EmitPrem) :
    TermElabM (Except String (String × Lean.Expr)) := do
  let some ci := env.find? c | return .error s!"`{c}` has no Core reading (`genCore` refused it)"
  let some sig := reg.thms.lookup c.getPrefix | return .error s!"`{c.getPrefix}` has no signature"
  let r : Except String (Array (Name × Lean.Expr) × Array Lean.Expr × Array (Lean.Expr × EmitPrem) × Lean.Expr) ←
      Meta.forallTelescope ci.type fun bs body => do
    let mut objItems : Array (Name × Lean.Expr) := #[]
    let mut relItems : Array Lean.Expr := #[]
    let mut premItems : Array (Lean.Expr × EmitPrem) := #[]
    let mut relIdx := 0
    let mut premIdx := 0
    let mut bVars : Array Lean.Expr := #[]
    let mut bVals : Array Lean.Expr := #[]
    for b in bs do
      let .fvar id := b | throwError "emitLawText: telescope binder {b} is not a free variable"
      let d ← id.getDecl
      let ty ← instantiateMVars d.type
      if !d.binderInfo.isExplicit && ty.isConstOf ``Rel.Obj then
        let some idx := sig.vars.findIdx? (fun (v, _) => Name.mkSimple v == d.userName) |
          return Except.error s!"`{c}`: unknown object binder `{d.userName}`"
        let some o := objs[idx]? |
          return Except.error s!"`{c}`: missing object argument {idx} (`{d.userName}`)"
        bVars := bVars.push b
        bVals := bVals.push o
        objItems := objItems.push (d.userName, o)
      else if !(← Meta.isProp ty) then
        let some a := args[relIdx]? |
          return Except.error s!"`{c}`: missing relation argument {relIdx} (got {args.size})"
        relIdx := relIdx + 1
        bVars := bVars.push b
        bVals := bVals.push a
        relItems := relItems.push a
      else
        let some ep := prems[premIdx]? |
          return Except.error s!"`{c}`: missing premise {premIdx} (got {prems.size})"
        premIdx := premIdx + 1
        let premTy := ty.replaceFVars bVars bVals
        premItems := premItems.push (premTy, ep)
    unless relIdx == args.size && premIdx == prems.size do
      return Except.error s!"`{c}`: unused arguments ({relIdx}/{args.size} rel, {premIdx}/{prems.size} prem)"
    let lawConcl := body.replaceFVars bVars bVals
    return Except.ok (objItems, relItems, premItems, lawConcl)
  match r with
  | .error e => return .error e
  | .ok (objItems, relItems, premItems, lawConcl) =>
    let mut objArgs : Array String := #[]
    for (uNm, o) in objItems do
      objArgs := objArgs.push s!"({← ppIdent uNm} := {← pp o})"
    let mut relArgs : Array String := #[]
    for a in relItems do
      let t ← pp a
      relArgs := relArgs.push (if a.isFVar then t else s!"({t})")
    let mut premArgs : Array String := #[]
    for (premTy, ep) in premItems do
      match ep with
      | .hyp i =>
        let hTy := thmPrems[i]?.getD (mkConst ``True)
        let pDefs ← premDefs rels foldedIn premTy hTy
        premArgs := premArgs.push s!"(by rel_step [{", ".intercalate pDefs.toList}] h{i + 1})"
      | .sib law' objs' args' hyps' =>
        let (sibL, sibConcl) ← match ← emitLawText env reg rels foldedIn rename pp thmPrems law' objs' args' (hyps'.map .hyp) with
          | .ok res => pure res
          | .error e => return .error e
        let pDefs ← premDefs rels foldedIn premTy sibConcl
        premArgs := premArgs.push s!"(by rel_step [{", ".intercalate pDefs.toList}] ({sibL}))"
    let head ← match rename c with
      | some x => pure x
      | none => ppIdent (← unresolveNameGlobalAvoidingLocals c)
    return .ok (" ".intercalate ([head] ++ objArgs.toList ++ relArgs.toList ++ premArgs.toList), lawConcl)

/-- The text of the `lean theorem t'` that replaces the certified calc theorem `th` (CALC-LEAN G1): its statement and
    every step's sides read at Core as `genCore` reads `n.t.rel` (the parameters `ρ k P Q` bound as `R0, R1, …`), printed
    with `pp.analyze` and `pp.proofs` in the scope of the caller, each step closed by `rel_step [ds] L` (`L` applied to
    its explicit `Rel.Obj` arguments, relation arguments, and premise proofs). -/
def emitText (m : DenMemo) (fold : Meta.Simp.Context) (rels : Std.HashMap String Name)
    (traceUnfolds : Bool)
    (rename : Name → Option String) (th : EmitThm) :
    TermElabM (Except String String) := tryCatchRuntimeEx (withCurrHeartbeats do
  let obj := mkConst ``Rel.Obj
  Meta.withLocalDecls (th.vars.toArray.map fun x => (Name.mkSimple x, .implicit, fun _ => pure obj)) fun xs => do
  let σ ← if th.generic then some <$> Meta.mkListLit obj xs.toList else pure none
  Meta.withLocalDeclD `ρ (mkConst `Rel.Lang.Val) fun ρ => do
  let read (e : Lean.Expr) : TermElabM Lean.Expr := do
    let r ← denSimp m (e.beta (σ.toArray.push ρ))
    if r.proof?.isSome then instantiateMVars (← denSimp m r.expr).expr
    else instantiateMVars r.expr
  let readObj (e : Lean.Expr) : TermElabM Lean.Expr := do
    objNorm (← instantiateMVars (e.beta (σ.toArray.push ρ)))
  let stmt ← read th.stmt
  let prems ← th.prems.mapM read
  let readPrem : EmitPrem → TermElabM EmitPrem
    | .hyp i => pure (.hyp i)
    | .sib c os as hs => return .sib c (← os.mapM readObj) (← as.mapM read) hs
  let mut steps : Array (Lean.Expr × Lean.Expr × Array Lean.Expr × Array Lean.Expr × Array EmitPrem) := #[]
  for i in [:th.steps.size] do
    if h : i < th.steps.size then
      let s := th.steps[i]
      let a ← if i == 0 then read s.a else
        match steps[i - 1]? with
        | some (_, prevB, _, _, _) => pure prevB
        | none => read s.a
      let b ← read s.b
      steps := steps.push (a, b, ← s.objs.mapM readObj, ← s.args.mapM read, ← s.prems.mapM readPrem)
  let mut relExprs : Array Lean.Expr := #[stmt] ++ prems
  for i in [:steps.size] do
    if h : i < steps.size then
      let (a, b, _, ar, prs) := steps[i]
      relExprs := (if i == 0 then relExprs.push a else relExprs).push b ++ ar
      for p in prs do
        if let .sib _ _ sar _ := p then relExprs := relExprs ++ sar
  let (ps, _) ← match ← paramReads ρ relExprs with
    | .error e => return .error e
    | .ok r => pure r
  Meta.withLocalDeclsDND (← ps.mapIdxM fun i p => return (Name.mkSimple s!"R{i}", ← normRelTy (← Meta.inferType p))) fun rs => do
  let foldSt ← IO.mkRef ({} : Meta.Simp.State)
  let fin (e : Lean.Expr) : TermElabM Lean.Expr := do
    let e := (ps.zip rs).foldl (fun e (p, R) => e.replace fun s => if s == p then some R else none) e
    if e.find? (·.getAppArgs.contains ρ) |>.isSome then throwError "denSimp leaves `ρ` as an argument"
    let keep := !e.hasMVar
    let (r', s) ← Meta.simpCore e fold (s := ← if keep then foldSt.get else pure {})
    if keep then foldSt.set { cache := s.cache, congrCache := s.congrCache, dsimpCache := s.dsimpCache }
    instantiateMVars r'.expr
  let pp (e : Lean.Expr) : TermElabM String :=
    withOptions (fun o => (((o.setBool `pp.analyze true).setBool `pp.proofs true).setBool `pp.deepTerms true).set `pp.maxSteps (100000 : Nat)) do
      let e ← markImpObj e
      return (← PrettyPrinter.ppExpr e).pretty 100000
  let stmt ← normRelTy (← fin stmt)
  let prems ← prems.mapM fun p => do normRelTy (← fin p)
  let finPrem : EmitPrem → TermElabM EmitPrem
    | .hyp i => pure (.hyp i)
    | .sib c os as hs => return .sib c os (← as.mapM fin) hs
  let mut stepsFin : Array (Lean.Expr × Lean.Expr × Array Lean.Expr × Array Lean.Expr × Array EmitPrem) := #[]
  for i in [:steps.size] do
    if h : i < steps.size then
      let (a, b, os, ar, prs) := steps[i]
      let fa ← if i == 0 then fin a else
        match stepsFin[i - 1]? with
        | some (_, prevB, _, _, _) => pure prevB
        | none => fin a
      let fb ← fin b
      stepsFin := stepsFin.push (fa, fb, os, ← ar.mapM fin, ← prs.mapM finPrem)
  let steps := stepsFin
  let rsTys ← rs.mapM (Meta.inferType ·)
  let used := xs.filter fun x =>
    x.occurs stmt ||
    prems.any x.occurs ||
    rsTys.any x.occurs
  let unused := xs.filter fun x => !used.contains x
  let genObj := mkApp (mkConst ``Rel.Obj.atom) (mkConst ``Rel.QAtomicType.general)
  let dropUnused (e : Lean.Expr) : Lean.Expr :=
    e.replaceFVars unused (unused.map fun _ => genObj)
  let stmt := dropUnused stmt
  let prems := prems.map dropUnused
  let dropPrem : EmitPrem → EmitPrem
    | .hyp i => .hyp i
    | .sib c os as hs => .sib c (os.map dropUnused) (as.map dropUnused) hs
  let steps := steps.map fun (a, b, os, ar, prs) =>
    (dropUnused a, dropUnused b, os.map dropUnused, ar.map dropUnused, prs.map dropPrem)
  let some relTy := stmt.eq?.map (·.1) <|> (stmt.app4? ``LE.le).map (·.1) |
    return .error s!"statement is neither Eq nor LE.le: {← pp stmt}"
  let relTy ← normRelTy relTy
  let relTyTxt ← pp relTy
  let sideTxt (x : Lean.Expr) : TermElabM String := return s!"({← pp x} : {relTyTxt})"
  let env ← getEnv
  let reg := Expand.relRegistry.getState env
  let exposed ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let foldedIn (c : Name) : MetaM (Array Name) := do
    if let some ds := (← exposed.get)[c]? then return ds
    let some (.defnInfo d) := env.find? c | return #[]
    let thms := fold.simpTheorems.map fun s =>
      (s.eraseCore (.other (c ++ `fold))).eraseCore (.other (c ++ `foldChain))
    let fold' := fold.setSimpTheorems thms
    let ds ← Meta.lambdaTelescope d.value fun _ body => do
      let (r, _) ← Meta.simp body fold'
      let proofDefs ← relDefsIn (← r.getProof)
      let bodyDefs ← relDefsIn body
      return proofDefs.filter (!bodyDefs.contains ·)
    exposed.modify (·.insert c ds)
    return ds
  let thUnfolded : Array Name :=
    (th.steps.filterMap fun s => s.unfold >>= rels.get?).toList.eraseDups.toArray
  let mut lines : Array String := #[]
  for (s, (a, b, objs, ar, prs)) in th.steps.zip steps do
    let useLaw (defs : Array String) (law : String) : TermElabM String := do
      let search := s!"rel_step [{", ".intercalate defs.toList}] ({law})"
      let some original := s.tactic | return search
      let original ← original.replaceM fun stx => do
        -- The denotation may already have performed an explicit simplification; parenthesise `try` so `; next` still runs.
        if stx.getKind == ``Lean.Parser.Tactic.simp then
          let simp : TSyntax `tactic := ⟨stx⟩
          let tac ← `(tactic| (try $simp:tactic))
          return some tac.raw
        return none
      let script := (← PrettyPrinter.ppCategory `tacticSeq original).pretty 100000
      let script := script.replace "\n" "\n        "
      return s!"\n      first\n      | have h := ({law})\n        {script}\n        done\n      | {search}"
    let tac ← match s.unfold, s.law with
      | some name, _ =>
        let defs ← if let some c := rels.get? name then do pure #[← resolveDefIdent rels c] else pure #[]
        let fDefs ← flipDefs rels #[a, b]
        let allDefs := (defs ++ fDefs).toList.eraseDups
        pure s!"rel_step [{", ".intercalate allDefs}] rfl"
      | none, none =>
        let hTy := prems[s.hyp]?.getD (mkConst ``True)
        let defs ← stepDefs rels foldedIn thUnfolded a b hTy
        useLaw defs s!"h{s.hyp + 1}"
      | none, some c =>
        let (L, lawConcl) ← match ← emitLawText env reg rels foldedIn rename pp prems c objs ar prs with
          | .error e => return .error e
          | .ok res => pure res
        let defs ← stepDefs rels foldedIn thUnfolded a b lawConcl
        let L ← if traceUnfolds && !defs.isEmpty then
          pure s!"(({L}) : {← pp lawConcl})" else pure L
        useLaw defs L
    lines := lines.push s!"_ {if s.isEq then "=" else "≤"} {← sideTxt b} := by {tac}"
  let some (a1, _, _, _, _) := steps[0]? | return .error "no steps"
  let calcTxt := s!"calc\n    {← sideTxt a1}\n    {"\n    ".intercalate lines.toList}"
  let body := if !th.eq && th.steps.all (·.isEq) then s!"le_of_eq (\n  {calcTxt})" else calcTxt
  let objs ← used.mapM fun x => do
    let .fvar id := x | throwError "emitText: object variable {x} is not a free variable"
    ppIdent (← id.getUserName)
  let rbs ← (rs.zipIdx).mapM fun (R, i) => return s!"(R{i} : {← pp (← Meta.inferType R)})"
  let pbs ← prems.mapIdxM fun i h => return s!"(h{i + 1} : {← pp h})"
  let objB := if objs.isEmpty then "" else s!" \{{" ".intercalate objs.toList} : Obj}"
  return .ok s!"theorem {th.t}'{objB} {" ".intercalate (rbs ++ pbs).toList} : {← pp stmt} := {body}") fun ex =>
    return .error s!"threw: {← ex.toMessageData.toString}"

/-- Citations from direct or transitive importers, indexed by the declarations a migration would remove
    or replace. When `canRewriteImp x` holds, external `n.x.rel` citations are handled by importer rewrites and only
    `n.proof.x` / `n.x'` block the migration. -/
def extCitedByImporters (mainMod : Name) (file : System.FilePath) (n : Name) (ths : Array EmitThm)
    (canRewriteImp : String → Bool) : IO (Std.HashMap String (Array Name)) := do
  -- an unreadable importer would hide its citations, so it stops the emitter, naming the file and its rebuild
  let readOlean (m : Name) (p : System.FilePath) : IO ModuleData := do
    try pure (← readModuleData p).1
    catch e => throw <| IO.userError s!"rel_program: cannot read {p} ({e}); rebuild it: lake build {m}"
  -- compute the reverse import graph from `.lean` source headers so unrelated unbuilt modules (e.g. disk tests)
  -- never fail `readOlean`, while still requiring valid oleans for every transitive importer of `mainMod`
  let root := mainMod.getRoot
  -- the elaborated file is the module's own source: `lake build` sets LEAN_PATH but no LEAN_SRC_PATH; the search
  -- path serves a file elaborated away from its module path
  let file ← IO.FS.realPath file
  let some srcRoot ← (do
      let up := mainMod.components.foldl (fun q _ => q >>= (·.parent)) (some file)
      if let some r := up.filter (modToFilePath · mainMod "lean" == file) then return some r
      (← getSrcSearchPath).findRootWithExt "lean" mainMod : IO (Option System.FilePath))
    | throw <| IO.userError s!"rel_program: {file} is not at the path of {mainMod} and LEAN_SRC_PATH has no root of it"
  let (_, mods) ← (forEachModuleInDir (srcRoot / root.toString) fun m =>
    modify (·.push (root ++ m)) : StateT (Array Name) IO Unit).run #[]
  let mut impGraph : Std.HashMap Name (Array Name) := {}
  for m in mods.erase mainMod do
    let srcPath := m.components.foldl (init := srcRoot) (fun p seg => p / seg.toString) |>.addExtension "lean"
    let input ← IO.FS.readFile srcPath
    let (imps, _, _) ← Lean.Elab.parseImports input srcPath.toString
    impGraph := impGraph.insert m (imps.map (·.module))
  let mut importers : Std.HashSet Name := {}
  importers := importers.insert mainMod
  let mut changed := true
  while changed do
    changed := false
    for (m, imps) in impGraph.toList do
      if !importers.contains m && imps.any (importers.contains ·) then
        importers := importers.insert m
        changed := true
  importers := importers.erase mainMod
  let candidates := ths.foldl (init := ({} : Std.HashMap Name String)) fun cs th =>
    let t := Name.mkSimple th.t
    let cs := cs.insert (n ++ `proof ++ t) th.t
    if canRewriteImp th.t then cs
    else (cs.insert (n ++ t ++ `rel) th.t).insert (n.str s!"{th.t}'") th.t
  let mut cited : Std.HashMap String (Array Name) := {}
  let record (m : Name) (x : String) (acc : Std.HashMap String (Array Name)) :=
    let cur := acc[x]?.getD #[]
    if cur.contains m then acc else acc.insert x (cur.push m)
  for imp in importers.toList do
    let p ← findOLean imp
    let priv := p.addExtension "private"
    let paths := if ← priv.pathExists then #[p, priv] else #[p]
    for path in paths do
      for ci in (← readOlean imp path).constants do
        let mut used : Array Name := ci.type.getUsedConstants
        if let some v := ci.value? (allowOpaque := true) then
          used := used ++ v.getUsedConstants
        for c in used do
          if let some x := candidates[c]? then cited := record imp x cited
  return cited

private initialize modulePatches : EnvExtension (Array Json) ← registerEnvExtension (pure #[])

/-- The generated module so far (imports, sections): a module of several programs is one text, each write the whole. -/
private initialize moduleLean : EnvExtension (List String × String) ← registerEnvExtension (pure ([], ""))

/-- Normalised definitional-equality check (`Meta.isDefEq` after Core simplification and asymmetric `.rel` unfolding)
    for matching a hand-written `X'` against `X.rel`. -/
private def defEqNorm (normCtx : Meta.Simp.Context) (lhs rhs : Lean.Expr) : MetaM Bool := do
  if ← Meta.isDefEq lhs rhs then return true
  let mut l := lhs
  let mut r := rhs
  for _ in [:6] do
    l := (← Meta.simp l normCtx).1.expr
    r := (← Meta.simp r normCtx).1.expr
    if ← Meta.isDefEq l r then return true
    let lD ← relDefsIn l
    let rD ← relDefsIn r
    let asym := (lD.filter (!rD.contains ·)) ++ (rD.filter (!lD.contains ·))
    if asym.isEmpty then break
    l ← Meta.deltaExpand l (fun c => asym.contains c)
    r ← Meta.deltaExpand r (fun c => asym.contains c)
  Meta.isDefEq l r

/-- Whether `t'` has the exact same binder structure (`BinderInfo` and implicit `Rel.Obj` parameter names) and
    definitionally equal type as `tRel`, so `X.rel` call sites can be rewritten to `X'` by name alone. -/
private def isSigCompat (t' tRel : Lean.Expr) : MetaM Bool := do
  Meta.forallTelescope tRel fun bsRel bodyRel => do
    Meta.forallTelescope t' fun bs' body' => do
      if bsRel.size != bs'.size then return false
      for (bRel, b') in bsRel.zip bs' do
        let (.fvar iRel, .fvar i') := (bRel, b') | throwError "isSigCompat: telescope binder {bRel} or {b'} is not a free variable"
        let dRel ← iRel.getDecl
        let d' ← i'.getDecl
        if dRel.binderInfo != d'.binderInfo then return false
        let tyRel ← instantiateMVars dRel.type
        let ty' := (← instantiateMVars d'.type).replaceFVars bs' bsRel
        if !dRel.binderInfo.isExplicit && tyRel.isConstOf ``Rel.Obj then
          if dRel.userName != d'.userName then return false
        unless ← Meta.isDefEq tyRel ty' do return false
      let body'' := body'.replaceFVars bs' bsRel
      Meta.isDefEq bodyRel body''

/-- The line start of the comment lines directly above `row` and `row`'s own line start (equal when there are none),
    read from its leading whitespace in `Syntax.updateLeading`, which the parser holds as whitespace and comments only,
    so every non-blank line of it is a comment; none when `row` does not start a line. -/
private def commentAbove (row : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  let .original lead .. := row.getHeadInfo | none
  -- the first piece ends the previous token's line, the last is `row`'s indentation
  let ls := lead.splitOn "\n"
  let some last := ls.getLast? | none
  guard (ls.length ≥ 2)
  let block := (ls.drop 1).dropLast.reverse.takeWhile (!·.trim.isEmpty)
  pure ((block.getLast?.getD last).startPos, last.startPos)

/-! ### The program as `@[rel]` Lean declarations (CALC-LEAN PRE3)

`REL_CALC_EMIT=<dir>` also writes `<dir>/<n>Lean.lean`: each declaration as the `@[rel]` Lean declaration
`#rel_compile` reads back (`doc/rel-lean-subset.zh.typ` §2–§6), a theorem with a hand-written `X'` as `@[rel den]`
proved by `X'`'s own proof (form B: its statement is `X'`'s up to unfolding), one without by `n.X.rel`. -/

namespace LeanOut
section
variable (tk : String → Bool)

/-- `n` as a Lean identifier, `«»`-quoted where it is no plain one. -/
def id (n : String) : String := (Name.mkSimple n).toStringWithToken (isToken := tk)

/-- A construct with no Lean form yet: an unknown identifier naming it, so the emitted module fails at that row. -/
def no (what : String) : String := s!"«no Lean form: {what}»"

partial def obj : OExp → String
  | .name _ "1" => "Obj.one"
  | .name _ n | .var _ n => id tk n
  | .prod a b => s!"({obj a} × {obj b})"
  | .sum a b => s!"({obj a} + {obj b})"
  | .list a => s!"({obj a}).L"
  | .set a => s!"({obj a}).P"
  | .nonEmpty a => s!"({obj a}).nonEmpty"
  | .bag a => s!"({obj a}).Bag"
  -- `P(A)` is the power object, as `Elab.oty` reads it; any other head a declared parametric object
  | .app _ "P" [a] => s!"({obj a}).P"
  | .app _ n as => s!"({id tk n} {" ".intercalate (as.map obj)})"
  | .each .. => no "each object"
  | .fix .. => no "fix object"

/-- The object variables of `o`, in order of first use. -/
partial def vars : OExp → List String
  | .var _ n => [n]
  | .prod a b | .sum a b | .each _ a b => vars a ++ vars b
  | .list a | .set a | .nonEmpty a | .bag a | .fix _ a => vars a
  | .app _ _ as => as.flatMap vars
  | .name .. => []

partial def tup : Tup → String
  | .leaf "∗" => "()"
  | .leaf w => if w.toInt?.isSome then w else id tk w
  | .pair a b => s!"({tup a}, {tup b})"
  | .arr ts => s!"[{", ".intercalate (ts.map tup)}]"
  | .set _ => no "set literal"

/-- The Lean term of `e`: each operator the `Rel.Prog` law named by its word (`Compile.rel` reads it back). -/
partial def rel : Expr → String
  | .name _ n => id tk n
  | .op _ o _ as =>
    let w := match o with
      | .id => "𝟙" | .zero => "⊥" | .top => "⊤" | .mem => "∋" | .lam => "Λ" | .map => "L"
      | .leq => "(leq 𝟙)" | .lt => "(«<» 𝟙)" | .succ => "(succ 𝟙)" | .index i => s!"(«at» {i})"
      | o => id tk o.sym
    if as.isEmpty then w else s!"({w} {" ".intercalate (as.map rel)})"
  | .app _ n as => s!"({id tk n} {" ".intercalate (as.map rel)})"
  | .comp a b => s!"({rel a} ≫ {rel b})"
  | .bin _ o a b => match o with
    | .meet => s!"({rel a} ⊓ {rel b})"
    | .join => s!"({rel a} ⊔ {rel b})"
    | .diff => s!"({rel a} - {rel b})"
    | .rdiv => s!"({rel a} / {rel b})"
    | .ldiv => s!"({rel a} \\ {rel b})"
    | .prod => s!"({rel a} × {rel b})"
    | .symDiv => s!"(symDiv {rel a} {rel b})"
  | .inf _ n a b => s!"({id tk n} {rel a} {rel b})"
  | .conv _ a => s!"({rel a})°"
  | .compl _ a => s!"({rel a})ᶜ"
  | .pair _ a b => s!"⟨{rel a}, {rel b}⟩"
  | .junc _ a b => s!"[{rel a}, {rel b}]"
  | .fold _ r (.junc _ e s) => s!"⦇{rel e}, {rel s}⦈" ++ (if r then "ʳ" else "")
  | .fold _ r s => if r then no "right fold of one relation" else s!"⦇{rel s}⦈"
  | .lit _ ps _ => "{" ++ ", ".intercalate (ps.map fun (a, v) => s!"({tup tk a}, {tup tk v})") ++ "}"
  | .fix _ m x b => s!"(Core.Rel.{if m then "mu" else "nu"} fun {id tk x} => {rel b})"
  | .whr _ x e b => s!"(let {id tk x} := {rel e}; {rel b})"
  | .col .. => no "column"
  | .each .. => no "each"
  -- `Expr.lift` is only made by `#rel_compile`, which reads it back from this term; `ι` the key
  | .lift _ t b => s!"({if t then "famTest" else "fam"} fun ι => {rel b})"
  | .fibre _ F => s!"(fib {rel F} ι)"

/-- `{A B : Obj}` for the object variables of `os`. -/
def objs (os : List OExp) : String :=
  let vs := (os.flatMap vars).eraseDups
  if vs.isEmpty then "" else " {" ++ " ".intercalate (vs.map (id tk)) ++ " : Obj}"

def params (ps : List Param) : String := String.join <| ps.map fun p => match p.ty with
  | some (a, b) => s!" ({id tk p.name} : {obj tk a} ⟶ {obj tk b})"
  | none => s!" ({id tk p.name} : {no "untyped parameter"})"

end

/-! A definition printed from its elaborated term `t` (`c.den : ⟦t⟧ρ = c.rel …`), each node at the objects it stands
    at, so a body reads at the types the elaborator gave it where its source text leaves them open (`𝟙`, `∋` on a
    set, a literal). -/

/-- The objects `(A, B)` of a `Tm A B`. -/
def ends (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match (← Meta.whnfR (← Meta.inferType e)).getAppArgs with
  | #[a, b] => return (a, b)
  | _ => throwError "LeanOut: not a Tm: {e}"

def pp (e : Lean.Expr) : MetaM String := return toString (← withOptions (pp.fullNames.set · true) (Meta.ppExpr e))

unsafe def litStrImpl (t x : Lean.Expr) : MetaM String := do
  -- a float carrier's numeral means the float, not its word (`Dep.F64Bits`'s `OfNat`): print the float itself
  let w? := if t.isConstOf ``Rel.QAtomicType.f64 then some 8
    else if t.isConstOf ``Rel.QAtomicType.f32 then some 4 else none
  if let (some w, some b) := (w?, x.rawNatLit? <|> x.nat?) then return floatText w b.toUInt64
  let e ← Meta.mkAppM ``Rel.QAtomicType.ofBits #[t, ← Meta.mkAppM ``UInt64.ofNat #[x]]
  let ty ← Meta.whnfD (← Meta.inferType e)
  let some i ← Meta.synthInstance? (mkApp (mkConst ``ToString [levelZero]) ty)
    | throwError "LeanOut: no ToString on {ty}, the carrier of the literal's atom {t}"
  Meta.evalExpr String (mkConst ``String) (mkApp3 (mkConst ``toString [levelZero]) ty i e)

/-- A literal's stored word `x` as its atom `t` reads it (`ofBits`, then the carrier's `toString`): the `i64` word
    `2^64-1` is `-1`, which `Compile.tup` reads back; a float word is the decimal that reads back to it (`floatText`). -/
@[implemented_by litStrImpl] opaque litStr (t x : Lean.Expr) : MetaM String

/-- The first of `pool` not in `used`: the name of a variable the source does not name. -/
def freshName (pool used : List String) : String := (pool.find? (!used.contains ·)).getD (no s!"fresh name beyond {pool}")

/-- `k` with each fvar of `xs` shown as its name in `ns`, which `tobj` prints. -/
def withNames {α : Type} (xs : Array (Lean.Expr × String)) (k : MetaM α) : MetaM α := do
  let lctx ← xs.foldlM (init := ← getLCtx) fun l (x, n) => do
    let .fvar f := x | throwError "LeanOut: withNames: {x} is no variable"
    pure (l.setUserName f (.mkSimple n))
  Meta.withLCtx lctx (← Meta.getLocalInstances) k

/-- `String.intercalate` over an `Array`: the strings `xs` with `sep` between each two. -/
def sepBy (sep : String) (xs : Array String) : String := xs.zipIdx.foldl (fun s (x, i) => if i == 0 then x else s ++ sep ++ x) ""

/-- The object `e`; `plain` spells `×`, `+` as `Obj.prod`, `Obj.sum`: `Hom`'s `×` and `+` overload core's, and Lean
    elaborates each reading, so a node's ascription with `×` cost 334 `Hom` unfoldings against 5 (`chess`'s `Pin'`). -/
partial def tobj (e : Lean.Expr) (plain := false) : MetaM String := do
  if let .fvar f := e then return (← f.getUserName).toString
  let go (e : Lean.Expr) := tobj e plain
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Rel.Obj.arr, #[a] => return s!"({← go a}).L"
  | some ``Rel.Obj.set, #[a] => return s!"({← go a}).P"
  | some ``Rel.Obj.prod, #[a, b] => let (a, b) := (← go a, ← go b); return if plain then s!"(Obj.prod {a} {b})" else s!"({a} × {b})"
  | some ``Rel.Obj.sum, #[a, b] => let (a, b) := (← go a, ← go b); return if plain then s!"(Obj.sum {a} {b})" else s!"({a} + {b})"
  | some ``Rel.Obj.atom, #[t] => if t.isConstOf ``Rel.QAtomicType.i64 then return "Obj.long" else return s!"(Obj.atom {← pp t})"
  | _, _ => return s!"({← pp e})"

/-- `USize.ofNat k` as `k`: the row count a rebuilt column (`Gen.atom`, …) is written with. -/
def usize? (e : Lean.Expr) : MetaM (Option Nat) :=
  match e with | .app (.const ``USize.ofNat _) k => Meta.evalNat k | _ => return none

/-- The `n` words of the text `l` of a `Gen.atom` (`Gen.word`: 64 words to a `Nat` chunk). -/
def words (n l : Lean.Expr) : MetaM (Option (Array UInt64)) := do
  let (some n, some (_, ws)) := (← usize? n, l.listLit?) | return none
  let some ws := (← ws.mapM Meta.evalNat).mapM _root_.id | return none
  return (Array.range n).map (Rel.Lang.Gen.word ws)

/-- The rows of a rebuilt column `(Gen.x …)` (`ValsB`) as a literal's side writes them: an atom's word read by `litStr`,
    `1`'s `()`, a pair's `(a, b)`, an array's cells `[lo, hi)` of its payload; none for a column of any other kind. -/
partial def rows (c : Lean.Expr) : MetaM (Option (Array String)) := do
  match c.getAppFn.constName?, c.getAppArgs with
  | some ``Rel.Lang.Gen.atom, #[t, n, l, _] =>
    let some ws ← words n l | return none
    some <$> ws.mapM fun w => litStr t (mkNatLit w.toNat)
  | some ``Rel.Lang.Gen.oneV, #[_, n] => return (← usize? n).map (Array.replicate · "()")
  | some ``Rel.Lang.Gen.pairV, #[_, _, _, _, x, y] =>
    let (some xs, some ys) := (← rows x, ← rows y) | return none
    return (xs.zip ys).map fun (a, b) => s!"({a}, {b})"
  | some ``Rel.Lang.Gen.arrV, #[_, _, _, _, lo, hi, p] =>
    let (some lo, some hi, some ps) := (← bounds lo, ← bounds hi, ← rows p) | return none
    return (lo.zip hi).map fun (a, b) => "[" ++ sepBy ", " (ps.extract a b) ++ "]"
  | _, _ => return none
where
  bounds (c : Lean.Expr) : MetaM (Option (Array Nat)) := do
    let #[_, n, l, _] := c.getAppArgs | return none
    return (← words n l).map (·.map UInt64.toNat)

/-- A literal `(Gen.relV A B n keys vals).1` as its pairs `{(k, v), …}`. -/
def tlit (R : Lean.Expr) : MetaM (Option String) := do
  let R ← Meta.whnfR R
  let R := match R with | .proj _ _ b => b | .app _ a => a | R => R
  match R.getAppFn.constName?, R.getAppArgs with
  | some ``Rel.Lang.Gen.relV, #[_, _, _, k, v] =>
    let (some ks, some vs) := (← rows k, ← rows v) | return none
    return some ("{" ++ sepBy ", " ((ks.zip vs).map fun (a, b) => s!"({a}, {b})") ++ "}")
  | _, _ => return none

/-- `range lo hi` where the `i64` values `vs` are the run `lo, lo + 1, …, hi`: the coreflexive `uni` of them is. -/
def run? (vs : Array UInt64) : Option String :=
  let is : Array Int := vs.map (·.toInt64.toInt)
  let arg (i : Int) := if i < 0 then s!"({i})" else toString i
  match is[0]? with
  | some lo => if is == (Array.range is.size).map fun k : Nat => lo + (k : Int) then some s!"(range {arg lo} {arg (lo + is.size - 1)})" else none
  | none => none

/-- The universe `uni U` as the word of its coreflexive: an `i64` column holding a run is `range lo hi` (an object
    `lo…hi` as its source declares it), a band `1 + t` column `[N ≫ inl, V ≫ inr]`, `N` `𝟙` where a row is null and `V`
    the run of the others; none for any other column (`1`'s one row is `uni_one`'s). -/
def univ (U : Lean.Expr) : MetaM (Option String) := do
  let U := match U with | .proj _ _ b => b | .app (.app (.app (.const ``Prod.fst _) _) _) a => a | U => U
  match U.getAppFn.constName?, U.getAppArgs with
  | some ``Rel.Lang.Gen.atom, #[t, n, l, _] =>
    unless t.isConstOf ``Rel.QAtomicType.i64 do return none
    return (← words n l).bind run?
  | some ``Rel.Lang.Gen.range, #[t, n, lo, _] =>
    unless t.isConstOf ``Rel.QAtomicType.i64 do return none
    let (some k, some lo) := (← usize? n, ← Meta.getUInt64Value? lo) | return none
    return run? ((Array.range k).map fun i => lo + i.toUInt64)
  | some ``Rel.Lang.Gen.optV, #[_, _, _, t, _, n, l, nl, _] =>
    unless t.isConstOf ``Rel.QAtomicType.i64 do return none
    let (some ws, some k) := (← words n l, ← usize? n) | return none
    let some (_, nl) := nl.listLit? | return none
    let some nl := (← nl.mapM Meta.evalNat).mapM _root_.id | return none
    let nul (i : Nat) := (Rel.Lang.Gen.word nl (i / 64) >>> (i % 64).toUInt64) &&& 1 == 1
    let vs := ((Array.range k).zip ws).filterMap fun (i, w) => if nul i then none else some w
    let v := if vs.isEmpty then some "⊥" else run? vs
    return v.map fun v => s!"[{if (Array.range k).any nul then "𝟙" else "⊥"} ≫ inl, {v} ≫ inr]"
  | _, _ => return none

/-- `f x₁ … xₙ` of nested `Tm.arg`s: the head and its arguments. -/
partial def spine (e : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr × List Lean.Expr :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Rel.Lang.Tm.arg, #[_, _, _, _, f, x] => spine f (x :: xs)
  | _, _ => (e, xs)

/-- The Lean term of the `Tm` `e`, `vs` naming its variables: a builtin row the `Rel.Prog` word `Tm.den` reads it as
    (`Row.x` first: the row's meaning, where the word `x` takes a universe), a call of a definition of `defs` by its
    name, any other call its body; a node with no word (`𝟙`, `∋`, a literal) at its objects. -/
partial def tm (id : String → String) (call : Name → Option (String × Name)) (known : Std.HashMap Lean.Expr String)
    (vs : List (Nat × String)) (e : Lean.Expr) : MetaM String := do
  -- a closed constant's run term, which a run term holds inlined (`Expand`'s `.tm res (some c)`), by its name
  if let some s := known[e]? then if !vs.any (·.2 == s) then return s
  let go := tm id call known vs
  let ann (s : String) : MetaM String := do
    let (a, b) ← ends e
    return s!"({s} : {← tobj a true} ⟶ {← tobj b true})"
  let some c := e.getAppFn.constName? | throwError "LeanOut: not a Tm node: {e}"
  match c, e.getAppArgs with
  | ``Rel.Lang.Tm.val, #[_, _, R] => match ← tlit R with
    | some s => ann s
    | none => return no s!"value {← pp R}"
  | ``Rel.Lang.Tm.uni, #[_, _, U] => match ← univ U with
    | some s => ann s
    | none => ann s!"(uni {← withOptions (pp.proofs.set · true) (pp U)})"
  | ``Rel.Lang.Tm.zero, _ => ann "⊥"
  | ``Rel.Lang.Tm.id, _ => ann "𝟙"
  | ``Rel.Lang.Tm.top, #[_, _, V] => return s!"({← ann "⊤"} ≫ {← go V})"
  | ``Rel.Lang.Tm.outl, _ => ann "π₁"
  | ``Rel.Lang.Tm.outr, _ => ann "π₂"
  | ``Rel.Lang.Tm.comp, #[_, _, _, R, S] =>
    -- `Λ(X)` at the set object is elaborated `lam X ≫ setify` (`Tm.toSet`): printed back as Hom's `Λ X`
    if R.isAppOfArity ``Rel.Lang.Tm.lam 3 && S.isAppOfArity ``Rel.Lang.Tm.prim 3 then
      if (← Meta.whnf (mkApp (mkConst ``Rel.Lang.Prim.sym) S.appArg!)) == .lit (.strVal "setify") then
        return s!"(Λ {← go R.appArg!})"
    -- the guard `dom A × dom B` before a product `A×B` is dropped, as `denRules` drops it (`Tm.prodUni_dom_comp_den`)
    if ← prodGuard R S then go S else return s!"({← go R} ≫ {← go S})"
  | ``Rel.Lang.Tm.conv, #[_, _, R] => return s!"({← go R})°"
  | ``Rel.Lang.Tm.meet, #[_, _, R, S] => return s!"({← go R} ⊓ {← go S})"
  | ``Rel.Lang.Tm.join, #[_, _, R, S] => return s!"({← go R} ⊔ {← go S})"
  | ``Rel.Lang.Tm.diff, #[_, _, R, S] => return s!"({← go R} - {← go S})"
  | ``Rel.Lang.Tm.rdiv, #[_, _, _, R, S, U, V] => return s!"(Lang.rdivDen {← go R} {← go S} {← go U} {← go V})"
  | ``Rel.Lang.Tm.ldiv, #[_, _, _, R, S, U, V] => return s!"(Lang.ldivDen {← go R} {← go S} {← go U} {← go V})"
  | ``Rel.Lang.Tm.pair, #[_, _, _, R, S] => return s!"⟨{← go R}, {← go S}⟩"
  -- `Tm.lam` is `Λ`'s array: Hom's `Λ R ≫ elems` (`Λ_elems`)
  | ``Rel.Lang.Tm.lam, #[_, _, R] => return s!"(Λ {← go R} ≫ Row.elems)"
  | ``Rel.Lang.Tm.mem, _ => ann "∋"
  | ``Rel.Lang.Tm.inl, _ => ann "inl"
  | ``Rel.Lang.Tm.inr, _ => ann "inr"
  | ``Rel.Lang.Tm.fold, #[_, _, e0, S] => fold "" e0 S
  | ``Rel.Lang.Tm.foldr, #[_, _, e0, S] => fold "ʳ" e0 S
  | ``Rel.Lang.Tm.var, #[_, _, k] =>
    let some k ← Meta.evalNat k | throwError "LeanOut: variable index {k}"
    return (vs.lookup k).getD (no s!"variable {k}")
  -- a hylo means its least fixed point, as `μ` (`Tm.den`); `ν` meets each round with its seed `S`
  | ``Rel.Lang.Tm.mu, #[_, _, k, _, _, b] | ``Rel.Lang.Tm.hylo, #[_, _, k, _, b] => fix "mu" k "" b
  | ``Rel.Lang.Tm.nu, #[_, _, k, S, b] => fix "nu" k s!"{← go S} ⊓ " b
  | _, _ =>
    let (f, xs) := spine e []
    let args ← xs.mapM fun x => return s!"({← go x})"
    let head ← match f.getAppFn.constName?, f.getAppArgs with
      | some ``Rel.Lang.Tm.prim, #[_, _, r] =>
        let s ← match ← Meta.whnf (mkApp (mkConst ``Rel.Lang.Prim.sym) r) with
          | .lit (.strVal s) => pure s
          | s => throwError "LeanOut: row symbol {s}"
        -- `Rel.Lang.Hom`'s `Row.x`, which the emitting module does not import: a row with no word fails at its use
        let w := s!"Row.{id s}"
        if xs.isEmpty then ann w else pure w
      | some ``Rel.Lang.Tm.call, #[_, _, ks, c, _, _, b] =>
        let some c := c.name? | throwError "LeanOut: call of {c}"
        let some (_, ks) := ks.listLit? | throwError "LeanOut: call variables {ks}"
        let ks ← ks.mapM fun k => do
          let some k ← Meta.evalNat k | throwError "LeanOut: call variable {k}"
          pure k
        let some (s, k) := call c | return ← tm id call known (ks.zip args) b
        unless ← isCall f do return ← tm id call known (ks.zip args) b
        let xs ← callArgs k (ks.zip args) b
        return if xs.isEmpty then s else s!"({" ".intercalate (s :: xs)})"
      | _, _ => return no s!"node {f.getAppFn}"
    return if args.isEmpty then head else s!"({" ".intercalate (head :: args)})"
where
  -- the arguments of the call of `k` whose body at the call is `b`, in `k`'s printed parameters' order (`defnTm`): each
  -- the node of `b` where `k`'s own body reads that parameter, so a universe the call fixed, which no argument binds, too
  callArgs (k : Name) (vs : List (Nat × String)) (b : Lean.Expr) : MetaM (List String) := do
    let some d := (← getEnv).find? (k ++ `den) | throwError "LeanOut: the callee {k} has no `den` to read its parameters from"
    Meta.forallTelescope d.type fun xs ty => do
      let (some (_, l, r), some ρ) := (ty.eq?, xs.back?) | throwError "LeanOut: {k}.den is no equation"
      let ps ← (r.getAppArgs.filter fun p => p.isApp && p.getAppFn == ρ).toList.mapM fun p => do
        let some j ← (match p.getAppArgs with | #[j, _, _] => Meta.evalNat j | _ => pure none)
          | throwError "LeanOut: {k}: parameter {p}"
        pure j
      let m ← meet k ps l.appArg! b {}
      ps.mapM fun j => do
        let some x := m[j]? | throwError "LeanOut: the call of {k} reads no node for its parameter {j}"
        tm id call known vs x
  -- the nodes of `e` at the variables `ps` of `g`, `e` being `g` at other objects and arguments, where the call may have
  -- an error where a `Tm` node of `e` is no instance of `g`'s (`isCall` decided it is one). A call's body (its own
  -- variables) is not read
  meet (k : Name) (ps : List Nat) (g e : Lean.Expr) (m : Std.HashMap Nat Lean.Expr) : MetaM (Std.HashMap Nat Lean.Expr) := do
    let isTm (x : Lean.Expr) := x.getAppFn.constName?.any (``Rel.Lang.Tm).isPrefixOf
    if g.isAppOfArity ``Rel.Lang.Tm.var 3 then
      let some j ← Meta.evalNat g.appArg! | return m
      return if ps.contains j && !m.contains j then m.insert j e else m
    unless isTm g && isTm e do return m
    let (f, ga, ea) := (g.getAppFn, g.getAppArgs, e.getAppArgs)
    let err : MetaM _ := throwError "LeanOut: the call of {k}: its body's node{indentExpr e}\nis no instance of {k}'s{indentExpr g}"
    unless f.constName? == e.getAppFn.constName? && ga.size == ea.size do return ← err
    if f.isConstOf ``Rel.Lang.Tm.call then return m
    (ga.zip ea).foldlM (init := m) fun m (x, y) => meet k ps x y m
  -- a call reads as its callee's `X.rel` exactly where `callDen` rewrites it (its body an instance of the callee's at
  -- the call's objects, not a monomorphised one): elsewhere the den reads the body, and so does the printed side
  isCall (t : Lean.Expr) : MetaM Bool := do
    let (`Rel.Lang.Tm.call, #[A, B, ks, c, _, _, b]) := t.getAppFnArgs | return false
    let some c := c.name? | return false
    let some d := (← getEnv).find? (c ++ `den) | return false
    Meta.withNewMCtxDepth do
      let (_, _, ty) ← Meta.forallMetaTelescope d.type
      let some (_, l, _) := ty.eq? | return false
      let ss ← Meta.mkAppOptM ``List.nil #[mkConst `Rel.Lang.Sem]
      Meta.withReducible (Meta.isDefEq l (mkAppN (mkConst `Rel.Lang.Tm.den) #[← Meta.mkAppM `Rel.Lang.Val.args #[ks, ss], A, B, b]))
  -- whether `R ≫ S` is `ran⟨dom A, ⊤ ≫ dom B⟩ ≫ ⟨π₁ ≫ A, π₂ ≫ B⟩`, the guard `Tm.prodUni_dom_comp_den` drops
  prodGuard (R S : Lean.Expr) : MetaM Bool := do
    let last (x : Lean.Expr) (c : Name) (n : Nat) : Option (Array Lean.Expr) :=
      if x.getAppFn.isConstOf c then some (x.getAppArgs.extract (x.getAppNumArgs - n) x.getAppNumArgs) else none
    let row (x : Lean.Expr) (s : String) : MetaM (Option Lean.Expr) := do
      let some #[f, a] := last x ``Rel.Lang.Tm.arg 2 | return none
      let some #[p] := last f ``Rel.Lang.Tm.prim 1 | return none
      return if (← Meta.whnf (mkApp (mkConst ``Rel.Lang.Prim.sym) p)) == .lit (.strVal s) then some a else none
    let some g ← row R "ran" | return false
    let (some #[da, tb], some #[l, r]) := (last g ``Rel.Lang.Tm.pair 2, last S ``Rel.Lang.Tm.pair 2) | return false
    let (some #[db], some #[ol, A'], some #[or, B']) :=
      (last tb ``Rel.Lang.Tm.top 1, last l ``Rel.Lang.Tm.comp 2, last r ``Rel.Lang.Tm.comp 2) | return false
    let (some A, some B) := (← row da "dom", ← row db "dom") | return false
    return ol.getAppFn.isConstOf ``Rel.Lang.Tm.outl && or.getAppFn.isConstOf ``Rel.Lang.Tm.outr &&
      (← Meta.isDefEq A A') && (← Meta.isDefEq B B')
  -- `Core.Rel.w fun Yk => s b`, `b` read with the variable `k` bound to `Yk`
  fix (w : String) (k : Lean.Expr) (s : String) (b : Lean.Expr) : MetaM String := do
    let some k ← Meta.evalNat k | throwError "LeanOut: {w} index {k}"
    return s!"(Core.Rel.{w} fun Y{k} => {s}{← tm id call known ((k, s!"Y{k}") :: vs) b})"
  -- `⦇e, S⦈` where the seed is a point `ran(x)` of `1`, as the word reads it; any other seed by its den
  fold (r : String) (e0 S : Lean.Expr) : MetaM String := do
    let (f, xs) := spine e0 []
    if let (some ``Rel.Lang.Tm.prim, #[_, _, p], [x]) := (f.getAppFn.constName?, f.getAppArgs, xs) then
      if (← Meta.whnf (mkApp (mkConst ``Rel.Lang.Prim.sym) p)) == .lit (.strVal "ran") then
        if (← Meta.whnfR (← ends x).1).isConstOf ``Rel.Obj.one then
          return s!"⦇{← tm id call known vs x}, {← tm id call known vs S}⦈{r}"
    return s!"(Lang.{if r.isEmpty then "foldDen" else "foldrDen"} {← tm id call known vs e0} {← tm id call known vs S})"

/-- The run term `t` of `c.den : ∀ ρ, ⟦t⟧ρ = c.rel` where `c` is a definition with no object variable and no parameter. -/
def closedTm (c : Name) : MetaM (Option Lean.Expr) := do
  let some ci := (← getEnv).find? (c ++ `den) | return none
  let .forallE _ _ (b : Lean.Expr) _ := ci.type | return none
  if b.isForall then return none
  let some (_, l, r) := b.eq? | return none
  -- a parameter is a `ρ k P Q` on the right, the bound `ρ`'s `.bvar 0` there
  let .app _ t := l | return none
  if r.getAppArgs.any (·.hasLooseBVars) || t.hasLooseBVars then return none
  return some t

/-- The definition `x` printed from `c.den : ∀ {X…} ρ, ⟦t⟧ρ = c.rel (ρ k P Q)…`: each `ρ k P Q` a parameter `P ⟶ Q`,
    the object variables those and the ends of `t` read. Each named as the source `os`, `pn` names it: the object
    variable `i` is `os`'s `i`-th (`Expand.varsOf`'s order), the variable `k` of `ρ` past them the parameter
    `pn[k - |os|]`; one below, the universe of an object variable, which the source does not name, a fresh letter.
    With it its equation against `c.rel` at the same parameters: the one check that the printed body is `c`'s. -/
def defnTm (id : String → String) (call : Name → Option (String × Name)) (known : Std.HashMap Lean.Expr String)
    (c : Name) (os pn : List String) :
    MetaM (String × String) := do
  Meta.forallTelescope (← getConstInfo (c ++ `den)).type fun xs ty => do
    let some (_, l, r) := ty.eq? | throwError "LeanOut: {c}.den is no equation"
    let some ρ := xs.back? | throwError "LeanOut: {c}.den binds no `ρ`"
    let ps := r.getAppArgs.filter fun p => p.isApp && p.getAppFn == ρ
    let mut used := os ++ pn
    let mut ns := #[]
    for (o, i) in xs.pop.zipIdx do
      -- an object the source names like a parameter (`steps {A D} (D : A ⟶ D)`) gets a fresh letter: the parameter keeps its name
      let n := (os[i]?.filter (!pn.contains ·)).getD (freshName ["X", "Y", "Z"] used)
      used := used ++ [n]; ns := ns.push (o, n)
    withNames ns do
    let mut used := used
    let mut vs := []
    let mut bs := ""
    for p in ps do
      let #[k, a, b] := p.getAppArgs | throwError "LeanOut: {c}: parameter {p}"
      let some k ← Meta.evalNat k | throwError "LeanOut: {c}: parameter index {k}"
      let n := if k < os.length then freshName ["R", "S", "T", "U"] used else pn[k - os.length]?.getD (no s!"parameter {k}")
      used := used ++ [n]
      vs := vs ++ [(k, id n)]
      bs := bs ++ s!" ({id n} : {← tobj a} ⟶ {← tobj b})"
    let .app _ t := l | throwError "LeanOut: {c}.den's left side {l} is no `⟦t⟧ρ`"
    let (a, b) ← ends t
    -- the def binds the objects its parameters and ends read; its equation also those only `c.rel` reads (a phantom)
    let obs (es : Array Lean.Expr) : Array String := ns.filterMap fun (o, n) => if es.any (o.occurs ·) then some (id n) else none
    let bind (os : Array String) := if os.isEmpty then "" else s!" \{{sepBy " " os} : Obj}"
    let (ob, obE) := (bind (obs (ps.push a |>.push b)), bind (obs ((ps.push a |>.push b) ++ r.getAppArgs)))
    let x := id (c.updatePrefix .anonymous).toString
    let args := String.join (vs.map (" " ++ ·.2))
    -- `c.rel` at the den's own arguments: its objects, which no parameter's type need fix, given explicitly
    let rargs ← r.getAppArgs.foldlM (init := "") fun s p => do
      pure (s ++ " " ++ (← match ps.findIdx? (· == p) with | some i => pure (vs[i]?.map (·.2) |>.getD "") | none => pure s!"({← tobj p})"))
    -- the ascription fixes the objects of both sides, which neither side's arguments may name
    return (s!"@[rel] def {x}{ob}{bs} : {← tobj a} ⟶ {← tobj b} :=\n  {← tm id call known vs t}\n\n",
      -- the def by its full name: a parameter may share its name (`R (R : …)`)
      s!"theorem {x}.eq_rel{obE}{bs} : ({c.getPrefix}Lean.{x}{args} : {← tobj a} ⟶ {← tobj b}) = @{c ++ `rel}{rargs} := by\n  simp only [rel_den, rel_hom]\n\n")

/-- The simp set a printed theorem and a definition's bridge are proved by: `rel_den`'s laws, which state `X.rel`, and
    `rel_hom`'s, which read each Hom word and each printed definition (its bridge `X_rel`) as the den term `X.rel` names. -/
def homSimp : String := "simpa only [rel_den, rel_hom] using"

/-- The theorem `t` printed from its certificate `proof.t : ∀ σ ρ, h… → ⟦l⟧ρ ~ ⟦r⟧ρ`, `σ` the object binders of `t.rel`
    and `ps` naming its `Tm.var`s: the binder names, each hypothesis and the statement, each `Λ`, `∋` and `𝟙` as the
    elaborator resolved it (the text's `Λ(R)` is a set, `∋` a set's or a list's, which the source text cannot tell). -/
def thmTm (id : String → String) (call : Name → Option (String × Name)) (known : Std.HashMap Lean.Expr String) (n : Name)
    (t : String) (ps src : List String) :
    MetaM (List String × List String × String × String × List Nat) := do
  Meta.forallTelescope (← getConstInfo (Parse.constOf n t ++ `rel)).type fun xs _ => do
    let os ← xs.filterM fun x => return (← Meta.inferType x).isConstOf ``Rel.Obj
    -- the certificate's names, read before `withNames` renames the binders for printing
    let us ← os.mapM fun o => return (← Meta.getFVarLocalDecl o).userName
    -- an object the source names (`src`) keeps its name, one only the certificate has (`t#i`) a fresh letter
    let mut used := src ++ ps
    let mut names := []
    for (o, u) in os.zip us do
      let u := u.toString
      let m := if src.contains u then u else freshName ["X", "Y", "Z"] used
      used := used ++ [m]; names := names ++ [m]
    withNames (os.zip names.toArray) do
    let names := names.map id
    -- `σ` by position in the certificate's `vars`: a variable `t.rel` dropped (unread) is the placeholder `genCore` fixed
    let some sig := (Expand.relRegistry.getState (← getEnv)).thms.lookup (n.str t) | throwError "LeanOut: {t} has no signature"
    let gen := mkApp (mkConst ``Rel.Obj.atom) (mkConst ``Rel.QAtomicType.general)
    let σ ← Meta.mkListLit (mkConst ``Rel.Obj) (← sig.vars.mapM fun (v, _) => return ((os.zip us).find? (·.2 == .mkSimple v)).elim gen (·.1))
    -- a certificate with no object variable binds no `σ` (`genCore`'s match): its first binder is then `ρ`
    let ty ← match (← getConstInfo (n ++ `proof ++ .mkSimple t)).type with
      | .forallE _ (.app (.const ``List _) _) b _ => pure (b.instantiate1 σ)
      | ty => pure ty
    Meta.forallTelescope ty fun hs st => do
      -- each object `Obj.inst ph σ o` read at the binders; a `cast` between `Tm`s at equal objects is its term
      let sides (p : Lean.Expr) : MetaM (String × String × String) := do
        let p ← Meta.transform p (post := fun x =>
          if x.isAppOfArity ``Rel.Obj.inst 3 then return .done (← Meta.reduce x)
          else match x.getAppFn.constName?, x.getAppArgs with
            | some ``cast, #[_, _, _, a] => return .visit a
            | _, _ => return .continue)
        let side (e : Lean.Expr) := do
          let .app _ a := e | throwError "LeanOut: {t}'s certificate side {e} is no `⟦t⟧ρ`"
          tm id call known (ps.zipIdx.map fun (p, k) => (k, id p)) a
        let rl := if p.isAppOf ``Eq then "=" else "≤"
        match p.getAppArgs.pop.back?, p.getAppArgs.back? with
        | some l, some r => return (← side l, rl, ← side r)
        | _, _ => throwError "LeanOut: {t}'s certificate states no relation: {p}"
      let hyps ← hs[1:].toArray.foldlM (init := []) fun acc h => do let (l, rl, r) ← sides (← Meta.inferType h); pure (acc ++ [s!"{l} {rl} {r}"])
      let (l, _, r) ← sides st
      -- the parameters `t.rel` binds, in `k` order (`paramReads`): those the certificate reads as `Tm.var k`
      let ks ← IO.mkRef ([] : List Nat)
      for e in (← hs.mapM Meta.inferType).push st do
        Meta.forEachExpr e fun x => do
          if let .app (.app (.app (.const ``Rel.Lang.Tm.var _) _) _) k := x then
            if let some k ← Meta.evalNat k then if k < ps.length && !(← ks.get).contains k then ks.modify (· ++ [k])
      let reads := (← ks.get).mergeSort
      let rels ← xs.filterM fun x => return !(← Meta.inferType x).isConstOf ``Rel.Obj && !(← Meta.isProp (← Meta.inferType x))
      unless reads.length == rels.size do throwError "LeanOut: {t} reads parameters {reads}, {t}.rel binds {rels.size}"
      return (names, hyps, l, r, reads)

def pobjs (ps : List Param) : List OExp := ps.flatMap fun p => match p.ty with | some (a, b) => [a, b] | none => []

/-- The type of the emitted twin of a `.rel` constant of type `t`: its leading implicit `Obj` binders kept, a `Type`
    binder read as an `Obj`'s carrier `X.El` (`N.rel {α β : Type}` is `N {A B : Obj}`); per binder, whether it was a
    `Type`. -/
partial def homType (t : Lean.Expr) (os : Array Lean.Expr := #[]) (tys : Array Bool := #[]) :
    MetaM (Lean.Expr × Array Bool) := do
  match t with
  | .forallE nm d b .implicit =>
    if !d.isSort && !d.isConstOf ``Rel.Obj then return (← Meta.mkForallFVars os t, tys)
    Meta.withLocalDecl nm .implicit (mkConst ``Rel.Obj) fun o =>
      homType (b.instantiate1 (if d.isSort then mkApp (mkConst ``Rel.Obj.El) o else o)) (os.push o) (tys.push d.isSort)
  | _ => return (← Meta.mkForallFVars os t, tys)

/-- The `lean theorem` row `c` of `n` (`rows` all of them) as a theorem of `nLean`: its elaborated statement with each
    constant that has an emitted twin replaced (`p.x.rel` by `pLean.x`, `p` this program or one it opens, its objects explicit since `X.El` does not
    determine `X`; a sibling `n.Y'` by `nLean.Y'`), printed by the delaborator; its proof `c` read by `homSimp`. -/
def leanRow (tk : String → Bool) (n : Name) (progs : List Name) (rows : Array Name) (c : Name) : MetaM String := do
  let env ← getEnv
  let reg := Expand.relRegistry.getState env
  let twin (p : Name) := p.getPrefix ++ .mkSimple ((p.updatePrefix .anonymous).toString ++ "Lean")
  let ci ← getConstInfo c
  let ks ← ci.type.getUsedConstants.filterMapM fun k => do
    let p := k.getPrefix.getPrefix
    if k.componentsRev.head? == some `rel && reg.progs.any (·.1 == p) then
      let t := twin p ++ k.getPrefix.updatePrefix .anonymous
      if p == n || progs.contains p then return some (k, t, ← homType (← getConstInfo k).type) else return none
    else if rows.contains k && k != c then return some (k, twin n ++ k.updatePrefix .anonymous, ((← getConstInfo k).type, #[]))
    else return none
  Meta.withLocalDecls (ks.map fun (_, t, ty, _) => (t, .default, fun _ => pure ty)) fun fs => do
    let tab := ks.zip fs |>.map fun ((k, _, _, tys), f) => (k, f, tys)
    let explicit := KVMap.empty.insert `pp.explicit (.ofBool true)
    -- bottom-up, so a replaced constant's arguments are replaced too (`dom (R ≫ dom S)`)
    let ty ← Core.transform ci.type (post := fun e => pure <| match e.getAppFn with
      | .const k _ => ((tab.find? (·.1 == k)).bind fun (_, f, tys) =>
        let as := e.getAppArgs
        if as.size < tys.size then none else
        let objs := ((as.extract 0 tys.size).zip tys).mapM fun (a, isTy) =>
          if !isTy then some a else match a with | .app (.const ``Rel.Obj.El _) o => some o | _ => none
        objs.map fun os => mkAppN (.mdata explicit (mkAppN f os)) (as.extract tys.size as.size)).elim
          (.continue) .done
      | _ => .continue)
    let pp (e : Lean.Expr) : MetaM String := withOptions (fun o => ((((o.setBool `pp.analyze true).setBool `pp.proofs true).setBool
        `pp.deepTerms true).setBool `pp.fullNames true).set `pp.maxSteps (100000 : Nat)) do
      return (← PrettyPrinter.ppExpr (← markImpObj e)).pretty 100000
    Meta.forallTelescope ty fun xs st => do
      let bs ← xs.mapM fun x => do
        let d ← Meta.getFVarLocalDecl x
        let (l, r) := match d.binderInfo with
          | .implicit => ("{", "}") | .instImplicit => ("[", "]") | .strictImplicit => ("⦃", "⦄") | _ => ("(", ")")
        return s!" {l}{d.userName} : {← pp d.type}{r}"
      -- a hypothesis names the twins where `c` names the source constants: `homSimp` brings it to `c`'s form
      let args ← xs.mapM fun x => do
        let d ← Meta.getFVarLocalDecl x
        return if ← Meta.isProp d.type then s!"(by {homSimp} {d.userName})" else toString d.userName
      -- a `.rel` constant with no twin (an inlined form, `cor.form.«1».rel`) is printed as its body: unfold it in `c` too
      -- reached through the bodies of the replaced constants too, as `est.rel` reaches `cor.form.«1».rel`
      let isRel (k : Name) := k.componentsRev.head? == some `rel
      let mut keep : Array Name := #[]
      let mut todo := ci.type.getUsedConstants.filter isRel
      while h : todo.size > 0 do
        let k := todo[todo.size - 1]; todo := todo.pop
        if (tab.find? (·.1 == k)).isNone then if keep.contains k then continue else keep := keep.push k
        for k' in (((← getEnv).find? k).bind (·.value?)).map (·.getUsedConstants) |>.getD #[] do
          if isRel k' && !keep.contains k' && k' != k then todo := todo.push k'
      let close := if keep.isEmpty then homSimp else s!"simpa only [rel_den, rel_hom, {sepBy ", " (keep.map toString)}] using"
      return s!"theorem {(Name.mkSimple (c.updatePrefix .anonymous).toString).toStringWithToken (isToken := tk)}{sepBy "" bs} :\n    {← pp st} :=\n  by {close} @{c} {sepBy " " args}\n\n"

/-- The imports and the section of the program `n` of the module `mod`, `leans` its `lean theorem X'` rows. -/
def module (n mod : Name) (os : List OpenDecl) (leans : Array Syntax) (prog : Program) : TermElabM (List String × String) := do
  let env ← getEnv
  let tk (s : String) := ((Parser.getTokenTable env).find? s).isSome
  let id := id tk; let obj := obj tk; let rel := rel tk; let objs := objs tk; let params := params tk
  let objs' (os : List OExp) := (os.flatMap vars).eraseDups
  let own := prog.filterMap fun | .defn _ x .. | .«theorem» _ x .. | .obj _ x _ => some x | _ => none
  -- every emitted name is the constant's last component (`Parse.constOf`: the key `_⊕_` is `⊕`), never the row key
  let nm (x : String) : String := ((Parse.constOf n x).updatePrefix .anonymous).toString
  let hide := own.map nm |>.filter fun x => env.contains (`Rel.Prog ++ .mkSimple x)
  let defs := prog.filterMap fun | .defn _ x .. => some (Parse.constOf n x) | _ => none
  -- a program's namespace holds its `Lang.Decl` rows, which would shadow the `Rel.Prog` words of the same names
  let reg := Expand.relRegistry.getState env
  -- a pair test's constant (`Once.tst`, §a) is no relation its calls read (`callDen` leaves them to their bodies), so a
  -- call of one prints its body, never the name of that constant
  let named := defs.filter fun c => !reg.calls.any fun (_, o) => o.const == c && o.tst
  let opens := os.filterMap fun | .simple ns [] => if reg.progs.any (·.1 == ns) then none else some s!"open {ns}\n" | _ => none
  -- the programs the source opens: a callee resolves in them as Lean resolves a name under `open`
  let progs := os.filterMap fun | .simple ns [] => if reg.progs.any (·.1 == ns) then some ns else none | _ => none
  -- a callee of the program by its name; one of an opened program `p` by its full name in `p`'s emitted module (never
  -- opened: `Rel.Prog` holds words of the same names), whose `attribute [rel_hom]` reads it and its `X.rel` as one body
  let printed (k : Name) : Option (String × Name) := do
    let (e, h) ← reg.exts[k]?
    if e.obj || e.thm then none
    let x := id (k.updatePrefix .anonymous).toString
    if h == n then (if named.contains k then some (x, k) else none)
    else if reg.calls.any (fun (_, o) => o.const == k && o.tst) then none else some (s!"{h}Lean.{x}", k)
  let call (c : Name) : Option (String × Name) := do
    let .str q s := c | none
    printed (← (n :: progs ++ [Name.anonymous]).findSome? fun p =>
      let k := Parse.constOf (p ++ q) s; if reg.exts.contains k then some k else none)
  -- each closed constant's run term (`closedTm`) by its printed name: an opened program's from the start, this
  -- program's once its row is printed, since Lean reads a name only after its declaration
  let mut known : Std.HashMap Lean.Expr String := {}
  for (k, _, h) in reg.exts.toList do
    if progs.contains h then
      if let (some (s, _), some t) := (printed k, ← closedTm k) then known := known.insert t s
  -- each opened program's emitted module, beside the module that declares it (`Aop/A5_7` → `Aop/A5_7Lean`)
  let imps ← progs.mapM fun p => do
    let some (k, _) := reg.exts.toList.find? (·.2.2 == p) | throwError "LeanOut: the program {p} declares nothing"
    -- a program of this module (`frameStat` opens `frameGroup`) has its section earlier in this module's own text
    let some i := env.getModuleIdxFor? k | if env.contains k then pure none else throwError "LeanOut: {k} is declared by no module"
    let some (.str m s) := env.header.moduleNames[i.toNat]? | throwError "LeanOut: module of {p}"
    pure (some s!"import {Name.str m (s ++ "Lean")}\n")
  -- the printed words are `Hom`'s (through `HomLit`); a program's rows come from its own generated module
  let imps := ["import Rel.Lang.HomLit\n", "import Rel.Lang.PreludeBridge\n", s!"import {mod}\n"] ++ imps.filterMap (·)
  let mut out := s!"/-! `{n}` as `@[rel]` Lean declarations, generated by `REL_CALC_EMIT` (`Embed.LeanOut`). -/\n\n" ++
    s!"namespace {n}Lean\n{String.join opens}open Rel Rel.Prog" ++
    (if hide.isEmpty then "" else s!" hiding {" ".intercalate (hide.map id)}") ++ "\n\n"
  -- a constant `call` names nothing for (a pair test, a form) prints as its body, so its `X.rel`, which a caller's
  -- `Y.rel` names, reads as that body
  let tsts := (reg.calls.filterMap fun (_, o) => if (call o.const).isNone && n.isPrefixOf o.const && env.contains (o.const ++ `rel) then some (o.const ++ `rel) else none).eraseDups
  unless tsts.isEmpty do out := out ++ s!"attribute [rel_hom] {" ".intercalate (tsts.map toString)}\n\n"
  -- each def's equation, printed after its `attribute [rel_hom]` line, which its proof reads
  let mut eqs : Array String := #[]
  for d in prog do
    match d with
    | .obj _ x (.alias o) => out := out ++ s!"@[rel] abbrev {id x} : Obj := {obj o}\n\n"
    -- a parametric object is no declaration: `tobj` prints each use as the elaborated object (`F(A,X)` as `A + (A × X)`)
    | .obj _ _ (.pf ..) => pure ()
    -- an object the printer already names by a builtin (`1` is `Obj.one`) is no declaration of its own
    | .obj _ x (.schema ..) => out := out ++ s!"@[rel] abbrev {id x} : Obj := {no "schema object"}\n\n"
    -- every other object as the elaborator stores it (`objInfo`: `0…40` is `Obj.long`, one element `Obj.one`)
    | .obj _ x d => unless obj (.name {} x) != id x do
      let o ← match ← (Rel.Lang.objInfo {} x d).run with
        | .ok i => tobj (toExpr i.obj)
        | .error _ => pure (no s!"object declaration {x}")
      out := out ++ s!"@[rel] abbrev {id x} : Obj := {o}\n\n"
    -- from its elaborated term where it has one (`c.den`), else as written
    | .defn _ x ps (.rel e) (some (a, b)) =>
      let c := Parse.constOf n x
      if env.contains (c ++ `den) then
        let (dt, et) ← defnTm id call known c (objs' (pobjs ps ++ [a, b])) (ps.map (·.name)); out := out ++ dt; eqs := eqs.push et
      else
        out := out ++ s!"@[rel] def {id (nm x)}{objs (pobjs ps ++ [a, b])}{params ps} : {obj a} ⟶ {obj b} :=\n  {rel e}\n\n"
        logInfo m!"LeanOut: {c} has no den, so no equation against {c}.rel"
      if let (some (s, _), some t) := (call (.mkSimple x), ← closedTm c) then known := known.insert t s
    | .defn _ x ps (.test e f) _ =>
      out := out ++ s!"@[rel] def {id (nm x)}{objs (pobjs ps)}{params ps} : Prop :=\n  {rel e} ≤ {rel f}\n\n"
    | .defn _ x .. => out := out ++ s!"@[rel] def {id (nm x)} := {no "untyped definition"}\n\n"
    -- from its certificate (`thmTm`); one proof for every row: `X.rel`, each hypothesis and the statement brought to
    -- `X.rel`'s normal form by `homSimp`
    | .«theorem» _ t ps _ _ eq .. =>
      let (os, hs, l, r, ks) ← thmTm id call known n t (ps.map (·.name)) (objs' (pobjs ps))
      -- only the parameters `t.rel` binds: one the statement does not read (`fmapId`'s `R`) is no argument of it
      let ps := ks.filterMap (ps[·]?)
      let ob := if os.isEmpty then "" else s!" \{{" ".intercalate os} : Obj}"
      let hyps := (hs.zipIdx 1).map fun (h, i) => s!" (h{i} : {h})"
      let args := " ".intercalate (ps.map (id ·.name) ++ (hs.zipIdx 1).map fun (_, i) => s!"(by {homSimp} h{i})")
      -- the constant `thmTm` read, so the proof cannot cite one absent from the environment
      out := out ++ s!"@[rel den] theorem {id (nm t)}{ob}{params ps}{String.join hyps} :\n    {l} {if eq then "=" else "≤"} {r} :=\n  by {homSimp} {Parse.constOf n t ++ `rel} {args}\n\n"
    | _ => pure ()
    -- a definition read as its body by `homSimp`, as a Hom word is, from the next row on
    match d with
    | .defn _ x _ (.rel _) (some _) | .defn _ x _ (.test ..) _ =>
      -- and `X.rel`, which a theorem's `Y.rel` names where it calls `X`: both sides then read the one body
      let c := Parse.constOf n x
      out := out ++ s!"attribute [rel_hom] {id (c.updatePrefix .anonymous).toString}{if env.contains (c ++ `rel) then s!" {c ++ `rel}" else ""}\n\n"
    | _ => pure ()
    out := out ++ String.join eqs.toList; eqs := #[]
  -- the `lean` rows in their program's scope (`leanOpens`), outside `Rel.Prog`'s notation, which clashes with Core's
  -- a row with no constant (its elaboration failed) is an error here, not a row missing from the module
  let rows ← leans.mapM fun s => do
    let c := n ++ s[1][1][1][0].getId
    unless env.contains c do throwErrorAt s "LeanOut: the lean row {c} is not in the environment; the module would omit it"
    pure c
  unless rows.isEmpty do
    out := out ++ s!"end {n}Lean\n\nnamespace {n}Lean\nopen scoped Rel.Core.Rel\n{String.join ((leanOpens env n os).map (openText tk))}\n"
    for c in rows do out := out ++ (← leanRow tk n progs rows c)
  return (imps, out ++ s!"end {n}Lean\n")

end LeanOut

/-- `emitText` for each certified calc theorem of the program `n` (`REL_CALC_EMIT`), each text elaborated by `elabLean` as
    its gate and the state restored; a theorem kept as a Rel row is the reason it was refused (external importer
    citations, `relatorLaws`, and transitive closure over citations and premise siblings). Written to `dir`/`<module>.patch.json`:
    for each migrated row the byte range of its `theorem` syntax and the `lean theorem` text replacing it, a deletion
    patch for each row `X` a hand-written `lean theorem X'` specialises to, with a `move` patch inserting `X`'s comment
    lines above `X'`, and `X.rel` → `X'` rewrites in remaining `lean` rows. -/
def emitPatches (stx : Syntax) (n ns : Name) (os : List OpenDecl) (leans : Array Syntax) (prog : Program)
    (ths : Array EmitThm) (dir : String) : CommandElabM Unit := do
  if ths.isEmpty && leans.isEmpty then return
  let sc ← leanScope n ns os
  let fm ← getFileMap
  let rows := stx[4].getArgs
  let env ← getEnv
  let reg := Expand.relRegistry.getState env
  let progs := scopeProgs reg n os
  let rels := scopeRels env reg progs
  let mut extPfs : List (String × (List String × OExp)) := []
  for p in progs do
    if p != n && env.contains p then
      for d in ← programOf p do
        if let .obj _ m (.pf xs body) := d then
          extPfs := ((p ++ Name.mkSimple m).toString, (xs, body)) :: extPfs
  let env₀ : Env := {
    res := (resolverAt env (← getOptions) reg ns os).1
    defs := prog.filterMap fun | .defn _ x ps _ _ => some (x, ⟨ps.length, fun q _ => throw ⟨q, ""⟩, []⟩) | _ => none
    pfs := (prog.filterMap fun | .obj _ m (.pf xs body) => some (m, (xs, body)) | _ => none) ++ extPfs
  }
  let (m, fold, normCtx) ← liftTermElabM do
    let thmArr ← [`rel_norm, `rel_recip].toArray.mapM fun e => do
      let some ext ← Meta.getSimpExtension? e | throwError "emitPatches: simp attribute {e} is not registered; the emitted `rel_step` needs it: import Rel.Core.Step"
      ext.getTheorems
    -- the identity-division and `dom` folds live in `Rel` (above `RelRun`): absent when the program does not import them
    let mut extra : Meta.SimpTheorems := {}
    for nm in [`Rel.Lang.ldivDen_id, `Rel.Lang.rdivDen_id, `Rel.Programs.prelude.domDef'] do
      if (← getEnv).contains nm then extra ← extra.addConst nm
    let normCtx ← Meta.Simp.mkContext (simpTheorems := thmArr.push extra)
    pure ((← relDenMemo), (← progFold n os), normCtx)
  let gen (traceUnfolds : Bool) (rename : Name → Option String) (th : EmitThm) : CommandElabM (Except String String) :=
    withScope sc (liftTermElabM (emitText m fold rels traceUnfolds rename th))
  let gate (th text : String) : CommandElabM (Except String (Option Expand.LawRow)) := do
    let st ← get
    let r ← match Parser.runParserCategory (← getEnv) `command text with
      | .error e => pure (.error s!"parse: {e}")
      | .ok d => do
        modify fun s => { s with messages := {} }
        let run := withScope (fun s => { s with opts := s.opts.setBool `Elab.async false })
          (elabLean n ns os (.node .none ``sLean #[.missing, d]))
        let r : Except String Name ← try .ok <$> run catch e => pure (.error (← e.toMessageData.toString))
        match r, (← get).messages.toList.filter (·.severity == .error) with
        | .error e, _ => pure (.error e)
        | .ok _, e :: _ => pure (.error (← e.data.toString))
        | .ok c, [] =>
          let ax ← if (← getEnv).contains c then liftCoreM (collectAxioms c) else pure #[]
          if ax.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) && (← getEnv).contains c then
            .ok <$> liftTermElabM (lawRow? n c)
          else pure (.error s!"{c}: unexpected axioms or missing declaration: {ax}")
    set st
    return r
  -- does the hand-written `l` (`X'`) specialise to `X.rel`: its conclusion unifies with `X.rel`'s (modulo Core
  -- normalisation), each premise by a hypothesis of `X.rel`; also report whether `X'` has exact signature
  -- compatibility with `X.rel`. Elaborated in a saved state, as `define` elaborates it after this.
  let specialises (x : String) (l : Syntax) : CommandElabM (Bool × Bool) := do
    let st ← get
    let c ← withScope (fun s => { s with opts := s.opts.setBool `Elab.async false }) (elabLean n ns os l)
    let r ← liftTermElabM do
      let t' := (← getConstInfo c).type
      let tRel := (← getConstInfo ((n.str x).str "rel")).type
      let spec ← Meta.forallTelescope tRel fun hs goal => do
        let (ms, _, concl) ← Meta.forallMetaTelescope t'
        unless ← defEqNorm normCtx concl goal do return false
        for m in ms do
          let ty ← instantiateMVars (← Meta.inferType m)
          let .mvar mid := m | throwError "emitPatches: telescope argument {m} is not a metavariable"
          if (← mid.isAssigned) || !(← Meta.isProp ty) then continue
          let some h ← hs.findM? fun h => do defEqNorm normCtx (← Meta.inferType h) ty | return false
          mid.assign h
        return true
      let compat ← if spec then isSigCompat t' tRel else pure false
      return (spec, compat)
    set st
    return r
  let mut why : Array (String × String) := #[]
  let mut ok : List String := []
  let mut used : List String := []
  let mut usedCompat : List String := []
  let mut lawRows : List (String × Expand.LawRow) := []
  let mut qualify : Std.HashSet String := {}
  let qualified {α : Type} (a : CommandElabM α) : CommandElabM α :=
    withScope (fun sc => { sc with opts := (sc.opts.setBool `pp.fullNames true).setBool `pp.fieldNotation false }) a
  for th in ths do
    -- a hand-written `X'` is never overwritten: `X` goes in its favour when it specialises, else stays a Rel row
    if let some l := leans.find? (·[1][1][1][0].getId == Name.mkSimple s!"{th.t}'") then
      let (spec, compat) ← specialises th.t l
      if spec then
        used := th.t :: used
        if compat then usedCompat := th.t :: usedCompat
      else why := why.push (th.t, s!"hand-written {th.t}' does not specialise to {th.t}.rel")
      continue
    if prog.any (fun
      | .«theorem» _ t _ _ _ _ (some _) .. => t == th.t
      | _ => false) then
      why := why.push (th.t, "its `on` clause runs each calc step as a check")
      continue
    let probe (full : Bool) : CommandElabM (Except String (Option Expand.LawRow)) := do
      let render := gen full (fun _ => none) th
      match ← if full then qualified render else render with
      | .error e => return .error e
      | .ok text =>
        let result ← gate th.t text
        if let .error error := result then
          if (← IO.getEnv "REL_CALC_EMIT_DEBUG") == some "1" then
            IO.eprintln s!"EMIT rejected {n}.{th.t} (qualified={full})\n{text}\n{error}"
        return result.mapError (fun e => s!"gate: {e.take 600}")
    let result : Except String (Option Expand.LawRow) ← match ← probe false with
      | .ok law => pure (.ok law)
      | .error e => match ← probe true with
        | .ok law => qualify := qualify.insert th.t; pure (.ok law)
        | .error _ => pure (.error e)
    match result with
    | .error e => why := why.push (th.t, e)
    | .ok law =>
      ok := th.t :: ok
      if let some row := law then lawRows := (th.t, row) :: lawRows
  -- theorems cited externally by any module importing this module (`n.proof.x`, `n.x.rel`, or `n.x'`) stay Rel rows
  let rewriteImporters := (← IO.getEnv "REL_CALC_EMIT_IMPORTERS") == some "1"
  let canRewriteImp (x : String) := rewriteImporters && (ok.contains x || usedCompat.contains x)
  let extCited ← if ok.isEmpty && used.isEmpty then pure {} else
    extCitedByImporters (← getMainModule) (← getFileName) n ths canRewriteImp
  for x in ok ++ used do
    if let some mods := extCited[x]? then
      why := why.push (x, s!"externally cited by {", ".intercalate (mods.toList.map toString)}")
      ok := ok.filter (· != x); used := used.filter (· != x); usedCompat := usedCompat.filter (· != x)
  -- theorems required by `relatorLaws` for non-delegating parametric relators stay Rel rows
  let relators : List (String × List String) := prog.filterMap fun
    | .defn _ g ps b _ => do
      let xs ← prog.findSome? fun | .obj _ m (.pf xs _) => if m == g then some xs else none | _ => none
      let params (as : List Expr) := as.length == xs.length && as.length == ps.length &&
        (as.zip ps).all fun | (.name _ y, q) => y == q.name | _ => false
      let delegates := match b with
        | .rel (.op _ .map _ as) => params as
        | .rel (.app _ h as) => h != g && (env₀.pf? h).isSome && (env₀.def? h).isSome && params as
        | _ => false
      if delegates then none else some (g, xs)
    | _ => none
  let mut progCurr := prog
  let mut evidence := ((Expand.relatorEvidence.getState env).find? n).getD []
  if !relators.isEmpty && !leans.isEmpty && evidence.isEmpty then
    let st ← get
    for l in leans do
      let c ← withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) (elabLean n ns os l)
      if let some row ← liftTermElabM (lawRow? n c) then
        let axioms ← liftCoreM (collectAxioms c)
        unless axioms.contains ``sorryAx do evidence := row :: evidence
    set st
  let mut relDrop : List String := []
  for x in ok ++ used do
    let prog' := progCurr.filter fun | .«theorem» _ nm .. => nm != x | _ => true
    let evidence' := (lawRows.lookup x).toList ++ evidence
    let missing := relators.flatMap fun (g, xs) => Expand.relatorLaws env₀ prog' g xs evidence'
    if !missing.isEmpty then
      why := why.push (x, "required by relatorLaws")
      if (← IO.getEnv "REL_CALC_EMIT_DEBUG") == some "1" then
        if let some th := ths.find? (·.t == x) then
          if let .ok text ← gen false (fun _ => none) th then
            IO.eprintln s!"EMIT missing law after replacing {n}.{x}: {missing}\n{text}"
      relDrop := x :: relDrop
    else
      progCurr := prog'
      evidence := evidence'
  ok := ok.filter (!relDrop.contains ·); used := used.filter (!relDrop.contains ·); usedCompat := usedCompat.filter (!relDrop.contains ·)
  -- collect constants cited in hand-written `lean` rows before the joint closure loop
  let rec idents : Syntax → Array Syntax
    | s@(.ident ..) => #[s]
    | .node _ _ as => as.flatMap idents
    | _ => #[]
  let mut leanCited : NameSet := {}
  let mut leanIdentRes : Array (Syntax × Name) := #[]
  for l in leans do
    for i in idents l do
      let resolved ← withScope sc <| liftTermElabM do
        try some <$> resolveGlobalConstNoOverload i
        catch _ => pure none
      if let some c := resolved then
        leanCited := leanCited.insert c
        leanIdentRes := leanIdentRes.push (i, c)
  -- joint fixpoint closure over `ok` and `used`: only remaining Rel rows keep cited theorems; non-compat `used` rows
  -- also stay if cited by `ok` rows or `lean` rows
  let cites (th : EmitThm) (c : Name) := th.steps.any fun s =>
    s.law == some c || s.prems.any fun | .sib l .. => l == c | _ => false
  let mut go := true
  while go do
    let dropOk := ok.filter fun x => ths.any fun th => !ok.contains th.t && !used.contains th.t && cites th ((n.str x).str "rel")
    let dropUsed := used.filter fun x =>
      let c := (n.str x).str "rel"
      ths.any (fun th => !ok.contains th.t && !used.contains th.t && cites th c) ||
      leanCited.contains ((n ++ `proof).str x) ||
      (!usedCompat.contains x && (ths.any (fun th => ok.contains th.t && cites th c) || leanCited.contains c))
    go := !dropOk.isEmpty || !dropUsed.isEmpty
    for x in dropOk do why := why.push (x, "cited by a theorem that stays a Rel row")
    for x in dropUsed do why := why.push (x, s!"{x}' specialises to it, but {x} is cited")
    ok := ok.filter (!dropOk.contains ·)
    used := used.filter (!dropUsed.contains ·)
    usedCompat := usedCompat.filter (!dropUsed.contains ·)
  -- cross-program migrated theorems read from prior `<dir>/*.patch.json` files
  let parseName (s : String) : Name :=
    (s.splitOn ".").foldl (fun acc seg => if seg.isEmpty then acc else .str acc seg) .anonymous
  let ownFile := s!"{← getMainModule}.patch.json"
  let mut extMigrated : Array (Name × String) := #[]
  if ← (System.FilePath.mk dir).pathExists then
    for entry in ← (System.FilePath.mk dir).readDir do
      if entry.fileName != ownFile && entry.fileName.endsWith ".patch.json" then
        let txt ← IO.FS.readFile entry.path
        if let .ok (.arr items) := Json.parse txt then
          for item in items do
            let isMig := (item.getObjValAs? String "kind" matches .ok "replace") ||
              ((item.getObjValAs? String "kind" matches .ok "delete") && (item.getObjValAs? Bool "compat" matches .ok true))
            if isMig then
              if let (.ok pStr, .ok thNm) := (item.getObjValAs? String "prog", item.getObjValAs? String "thm") then
                let p := parseName pStr
                if progs.contains p && p != n then
                  extMigrated := extMigrated.push (p, thNm)
  let extOk := extMigrated.filter fun (p, x) =>
    !ths.any fun th => !ok.contains th.t && !used.contains th.t && cites th ((p.str x).str "rel")
  let localNames : List String := (ths.map (·.t)).toList ++
    leans.toList.filterMap fun l =>
      match l[1][1][1][0].getId with | .str .anonymous s => some s | _ => none
  let rename (c : Name) : Option String := match c with
    | .str (.str p x) "rel" =>
      if p == n && (ok.contains x || (used.contains x && usedCompat.contains x)) then some s!"{x}'"
      else if extOk.contains (p, x) then
        let nm := s!"{x}'"
        let ambig := (progs.filter fun q => env.contains ((q.str x).str "rel") || extOk.contains (q, x)).length > 1
        some (if ambig || localNames.contains x || localNames.contains nm then s!"_root_.{p}.{nm}" else nm)
      else none
    | _ => none
  let mut patches : Array Json := #[]
  for th in ths do
    unless ok.contains th.t do continue
    let some row := rows.find? fun s => s.getKind == ``sTheorem && (fm.toPosition (s.getPos?.getD 0)).line == th.p.line
      | why := why.push (th.t, s!"no `theorem` syntax at {th.p}"); continue
    let render := gen (qualify.contains th.t) rename th
    match ← if qualify.contains th.t then qualified render else render with
    | .error e => why := why.push (th.t, e)
    | .ok text =>
      let (some a, some z) := (row.getPos?, row.getTailPos?) | continue
      patches := patches.push <| Json.mkObj [
        ("prog", n.toString), ("thm", th.t), ("kind", "replace"),
        ("start", a.byteIdx), ("stop", z.byteIdx),
        ("text", "\n    ".intercalate (("lean " ++ text).splitOn "\n"))]
  -- a remaining `lean` row citing a replaced or compat-deleted `X` by `X.rel` cites `X'`
  for (i, c) in leanIdentRes do
    if let some newNm := rename c then
      if let (some a, some z) := (i.getPos?, i.getTailPos?) then
        patches := patches.push <| Json.mkObj [
          ("thm", c.toString), ("kind", "rewrite"),
          ("start", a.byteIdx), ("stop", z.byteIdx), ("text", newNm)]
  -- the rows with the comments before each as their leading (`commentAbove`)
  let rowsL := stx.updateLeading[4].getArgs
  let above (s : Syntax) := (rowsL.find? (·.getPos? == s.getPos?)).bind commentAbove
  for th in ths do
    unless used.contains th.t do continue
    let some row := rows.find? fun s => s.getKind == ``sTheorem && (fm.toPosition (s.getPos?.getD 0)).line == th.p.line
      | why := why.push (th.t, s!"no `theorem` syntax at {th.p}"); continue
    let (some a, some z) := (row.getPos?, row.getTailPos?) | continue
    let some l := leans.find? (·[1][1][1][0].getId == Name.mkSimple s!"{th.t}'")
      | throwError "emitPatches: {th.t} is deleted for its hand-written {th.t}', which is not a `lean` row of {n}"
    -- the row's comment lines go with it, above `X'` and its own comment lines; a replace keeps them in place
    let a ← match above row, above l with
      | some (b, e), some (b', _) =>
        if b != e then
          patches := patches.push <| Json.mkObj [("prog", n.toString), ("thm", th.t), ("kind", "move"),
            ("start", b'.byteIdx), ("stop", b'.byteIdx), ("text", String.Pos.Raw.extract fm.source b e)]
        pure b
      | _, _ => pure a
    let fields : List (String × Json) := [("prog", n.toString), ("thm", th.t), ("kind", "delete"),
      ("start", a.byteIdx), ("stop", z.byteIdx), ("text", "")]
    let fields := if usedCompat.contains th.t then fields ++ [("compat", Json.bool true)] else fields
    patches := patches.push <| Json.mkObj fields
  let file := s!"{dir}/{(← getMainModule)}.patch.json"
  let allPatches := modulePatches.getState (← getEnv) ++ patches
  modifyEnv (modulePatches.setState · allPatches)
  IO.FS.writeFile file (Json.arr allPatches).pretty
  for (t, e) in why do IO.eprintln s!"EMIT kept {t}: {e.take 700}"
  IO.eprintln s!"EMIT {ok.length} of {ths.size} theorems replaced, patch {file}"

/-- The program `n` named by `id`, read in the scope `s` that left `used`, what it reads (`Expand.emit`): each closed
    definition as the Lean definition `n.x`, its prints, its checks; then its definitions and objects registered,
    each a constant (`n.x : Decl`, its declaration, where it is not built once), with its scope and homes; the doc
    comment `stx[0]`, when written, is `n`'s; last, its `lean` theorems `leans` (`elabLean`). -/
def define (stx id : Syntax) (prog : Program) (uses : List (Name × Lang.Pos × Nat)) (more : List Name := [])
    (scope : Option (Name × List OpenDecl) := none) (leans : Array Syntax := #[]) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ id.getId
  let (ns, os) := scope.getD (← getCurrNamespace, ← getOpenDecls)
  liftTermElabM do
    addCut n (mkConst ``Program) (toExpr (α := List Decl) prog)
    addDocString' n mkNullNode (stx[0].getOptional?.map (⟨·⟩))
    Term.addTermInfo' id (mkConst n) (isBinder := true)
  addDeclarationRangesFromSyntax n stx id
  let fm ← getFileMap
  for (c, p, k) in uses.eraseDups do addConstInfo (identAt fm p k c) c
  let used := uses.map (·.1)
  let env ← getEnv
  let opts ← getOptions
  let reg := Expand.relRegistry.getState env
  -- `nil` starts at the `1` in scope (`Env.one`) though no token names it, so its home is read too
  let one := match (resolverAt env opts reg ns os).1 "1" with | .ext e => [e.const] | _ => []
  let homes := (reg.progs.toList.map (·.1)).filter ((more ++ homesOf reg (one ++ used)).contains ·)
  let pending ← if leans.isEmpty then pure none else some <$> IO.mkRef (#[] : Array Expand.RelatorObligation)
  let r ← withRef stx (readAt n prog homes ns os pending)
  let emitTo ← do
    let thms := r.2.2.2.1
    let inScope := reg.thms.filterMap fun (c, sig) =>
      match c with
      | .str home t => if homes.contains home then some ((home ++ `proof).str t, sig) else none
      | _ => none
    -- CALC-LEAN Y pilot: `REL_CALC_TAC=1` hands certifyCalc genCore's reading for its tactic steps
    -- CALC-LEAN G1: `REL_CALC_EMIT=<dir>` collects certified calcs without changing their proof search.
    let emitDir ← IO.getEnv "REL_CALC_EMIT"
    let emit ← if emitDir.isSome && stx.getKind == ``relProgram then some <$> IO.mkRef (#[] : Array EmitThm) else pure none
    liftTermElabM do
      let tm ← if (← IO.getEnv "REL_CALC_TAC") == some "1" then
        pure (some { ← relDenMemo with fold := some (← progFold n os, ← IO.mkRef {}), emit })
      else if emit.isSome then pure (some { ← DenMemo.new with emit })
      else pure none
      certify n prog r.2.2.1 thms inScope tm
    liftTermElabM (Expand.emit n r)
    let objects := prog.filterMap fun | .obj _ o _ => some o | _ => none
    for d in prog do
      if let some (_, e) := Parse.extOf n d then
        unless (← getEnv).contains e.const do
          -- the constant `e.const : Decl` of a declaration not built to a constant of its own
          liftTermElabM (addCut e.const (mkConst ``Decl) (toExpr d))
        modifyEnv (Expand.relRegistry.addEntry · (.ext e n))
      if let .«theorem» p t .. := d then
        if (← getEnv).contains (n ++ `proof ++ Name.mkSimple t) then
          if let some cert := thms.1.lookup p then
            modifyEnv (Expand.relRegistry.addEntry · (.thm (n.str t) (cert.sig.qualify n objects)))
    modifyEnv (Expand.relRegistry.addEntry · (.prog n ns os))
    modifyEnv (Expand.relRegistry.addEntry · (.chain n homes))
    -- once the registry holds `n`'s names: its theorems read in its scope (`scopeRels`), its own names in it
    liftTermElabM (genRels n os prog r)
    -- `REL_LEAN_EMIT=<dir>` writes the module alone: its text reads the program, the patches every importer's olean,
    -- so a stale importer (the generated module itself) cannot block its own regeneration
    let leanDir ← IO.getEnv "REL_LEAN_EMIT"
    if let some dir := if stx.getKind == ``relProgram then emitDir <|> leanDir else none then
      -- the path of the module's file plus `Lean` (`Rel/Programs/Aop/A5_2Lean.lean`): `make gen-lean` copies the tree as is
      let path : System.FilePath := (dir / System.mkFilePath ((← getMainModule).components.map (·.toString))).toString ++ "Lean.lean"
      if let some p := path.parent then IO.FS.createDirAll p
      if let some e := emit then emitPatches stx n ns os leans prog (← e.get) dir
      pure (some path)
    else pure none
  let obligations ← pending.elim (pure #[]) (·.get)
  if obligations.isEmpty then
    for s in leans do discard <| elabLean n ns os s
  else
    let mut evidence := []
    for s in leans do
      let c ← withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) (elabLean n ns os s)
      if let some row ← liftTermElabM (lawRow? n c) then
        let axioms ← liftCoreM (collectAxioms c)
        unless axioms.contains ``sorryAx do evidence := row :: evidence
    for obligation in obligations do
      let missing := Expand.relatorLaws obligation.env prog obligation.name obligation.vars evidence
      unless missing.isEmpty do throwErrorAt stx "{obligation.error missing}"
    modifyEnv (Expand.relatorEvidence.addEntry · (n, evidence))
  -- after the `lean` rows, which the module prints from their constants
  if let some path := emitTo then
    let (is, b) ← liftTermElabM (LeanOut.module n (← getMainModule) os leans prog)
    let (is₀, b₀) := moduleLean.getState (← getEnv)
    let is := (is₀ ++ is).eraseDups; let b := if b₀.isEmpty then b else b₀ ++ "\n" ++ b
    modifyEnv (moduleLean.setState · (is, b))
    IO.FS.writeFile path (String.join is ++ "\n" ++ b)

/-- `rel_program n where …`, read in the current namespace and `open`s (module design §2.3): no program is in
    scope that is not `open`ed or written qualified. -/
@[command_elab relProgram] def elabRelProgram : CommandElab := fun stx => do
  let (leans, ss) := stx[4].getArgs.partition (·.getKind == ``sLean)
  match program (← getFileMap) (← diskOf ss (← scopeHere)) ss with
  | .error e => throwErrorAt stx "{e}"
  | .ok (prog, s) => define stx stx[2] prog s.used (leans := leans)

/-- `rel_program n from base upto x where …`: the replacements read in `base`'s scope and objects. -/
@[command_elab relVariant] def elabRelVariant : CommandElab := fun stx => do
  let b ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[4])
  let base ← programOf b
  let reg := Expand.relRegistry.getState (← getEnv)
  let some (_, bns, bos) := reg.progs.find? (·.1 == b) | throwErrorAt stx[4] "`{b}` is no rel_program"
  let (res, ns) := resolverAt (← getEnv) (← getOptions) reg bns bos
  let s := Parse.after { cs := #[], res, ns } (base.filter fun | .obj .. => true | _ => false)
  let named : Decl → Option String := fun | .defn _ x .. => some x | _ => none
  let (leans, ss) := stx[7].getArgs.partition (·.getKind == ``sLean)
  match program (← getFileMap) (← diskOf ss s) ss with
  | .error e => throwErrorAt stx "{e}"
  | .ok (news, s') => do
    for d in news do
      match named d with
      | some x => unless base.any (named · == some x) do throwErrorAt stx "`{x}` is no definition of `{b}`"
      | none => throwErrorAt stx "a variant only replaces definitions"
    let kept := base.filter fun | .check .. | .test .. | .«theorem» .. => false | _ => true
    let kept ← if stx[5].getNumArgs == 0 then pure kept else do
      let x ← match (wordOf stx[5][1]).run (← getFileMap) |>.run' s with
        | .ok x => pure x
        | .error e => throwErrorAt stx[5] "{e}"
      match kept.findIdx? (named · == some x) with
      | some k => pure (kept.take (k + 1))
      | none => throwErrorAt stx[5] "`{x}` is no definition of `{b}`"
    define stx stx[2] (kept.map fun d => ((named d).bind fun x => news.find? (named · == some x)).getD d) s'.used
      ((reg.chains.lookup b).getD []) (some (bns, bos)) leans

/-- `decl_line% c`: the line the declaration `c` is named at, so a test writes a position in `c`'s text as `c`'s line
    plus an offset, which holds wherever `c` moves in its file. -/
elab "decl_line% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let some r ← findDeclarationRanges? n | throwErrorAt c "`{n}` has no declaration range to read its line from"
  pure (mkNatLit r.selectionRange.pos.line)

end Rel.Lang.Embed
