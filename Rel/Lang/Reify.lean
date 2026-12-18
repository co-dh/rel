import Rel.Lang.RelCompile

/-! `reify` (den-functor design §1.3): a definition's body read as its own syntax tree `s : Tm A B`, with a proof of
    `s.den ρ = body` built node by node. Den is a functor, so each node is the image of one `Tm` constructor and its
    clause of `Tm.den` holds by unfolding; only a leaf no clause reaches (a row, `⊤`, `×`, a call) cites one law.
    The objects are the Lean term's own (`Hom A B`, a word's `Obj` arguments), solved by unification, never inferred
    a second time. -/

namespace Rel.Lang.Reify
open Lean Meta Rel.Prog

/-- The term read at a node and a proof of `s.den ρ = e`; `none` where the clauses of `Tm.den` give it. -/
-- Clauses by unfolding, not the equation lemmas `Tm.den.eq_N`: `Tm.den` is structural, so the kernel unfolds a clause
-- at a constructor at once (a 200-node chain checks in under 1 ms), and an equation lemma per node only adds terms.
structure Out where
  s : Lean.Expr
  p : Option Lean.Expr := none

/-- An own definition already read: its term `n.c.s` and its theorem `c.src`. -/
structure Src where
  s : Name
  src : Name

structure Ctx where
  /-- the definition read, named in every error -/
  d : Name
  /-- the valuation: a parameter `k : X ⟶ Y` is read as `ρ k X Y` -/
  ρ : Lean.Expr
  srcs : NameMap Src
  /-- the laws `Prim.den r A B ss = D …` of the environment, keyed by the head constant of `D …` -/
  leaves : NameMap (List Name)

/-- The row laws of the environment, `Prim.den r A B ss = D …` with `r` a constant, by the head constant of `D …`:
    a row is the leaf whose meaning `D` is no constructor's image. -/
def leafLaws : MetaM (NameMap (List Name)) := do
  return (← getEnv).constants.fold (init := {}) fun m n ci => Id.run do
    let .thmInfo i := ci | return m
    let some (_, l, r) := i.type.getForallBody.eq? | return m
    unless l.isAppOfArity ``Prim.den 4 && (l.getArg! 0).isConst do return m
    let some h := r.getAppFn.constName? | return m
    return m.insert h (n :: (m.find? h).getD [])

/-- `f as` with the arguments `kids` (position ↦ what was read there) replaced by their terms' meanings: the proof
    `f …(sᵢ.den ρ)… = f …eᵢ…`, `none` where every `kid` holds by the clauses. -/
def cong (e : Lean.Expr) (kids : List (Nat × Out)) : MetaM (Option Lean.Expr) := do
  let (f, as) := (e.getAppFn, e.getAppArgs)
  let mut acc : Option Lean.Expr := none
  for (a, i) in as.toList.zipIdx do
    match (kids.lookup i).bind (·.p), acc with
    | some p, none => acc := some (← mkCongrArg (mkAppN f (as.extract 0 i)) p)
    | some p, some q => acc := some (← mkCongr q p)
    | none, some q => acc := some (← mkCongrFun q a)
    | none, none => pure ()
  return acc

def trans? (p : Lean.Expr) : Option Lean.Expr → MetaM Lean.Expr
  | none => pure p
  | some q => mkEqTrans p q

/-- `⟨X, Y, T⟩ : Sem`. -/
def sem (X Y T : Lean.Expr) : Lean.Expr :=
  let o := mkConst ``Obj
  let rel (x y : Lean.Expr) := mkApp2 (mkConst ``_root_.Rel [0, 0]) (mkApp (mkConst ``Obj.El) x) (mkApp (mkConst ``Obj.El) y)
  let inner := Lean.mkLambda `Y .default o (rel X (.bvar 0))
  let outer := Lean.mkLambda `X .default o (mkApp2 (mkConst ``Sigma [0, 0]) o (Lean.mkLambda `Y .default o (rel (.bvar 1) (.bvar 0))))
  mkApp4 (mkConst ``Sigma.mk [0, 0]) o outer X (mkApp4 (mkConst ``Sigma.mk [0, 0]) o inner Y T)

/-- The sides `(X, Y, T)` of a list literal of `Sem`s. -/
partial def sems (ss : Lean.Expr) : MetaM (List (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let ss ← whnfR ss
  match ss.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, h, t]) =>
    let (``Sigma.mk, #[_, _, X, i]) := (← whnfR h).getAppFnArgs | throwError "reify: {h} is no `⟨X, Y, T⟩`"
    let (``Sigma.mk, #[_, _, Y, T]) := (← whnfR i).getAppFnArgs | throwError "reify: {i} is no `⟨Y, T⟩`"
    return (X, Y, T) :: (← sems t)
  | _ => throwError "reify: {ss} is no list literal of arguments"

def obj : MetaM Lean.Expr := mkFreshExprMVar (mkConst ``Obj)

/-- The object `X` when `t` is `Obj.El X` as written; a carrier Lean unfolded names none. -/
def elObj? (t : Lean.Expr) : Option Lean.Expr := match t.consumeMData.getAppFnArgs with
  | (``Obj.El, #[x]) => some x
  | _ => none

/-- `e : A ⟶ B` read as a term `s : Tm A B` with `s.den ρ = e`; a subterm no rule reads is an error naming `c.d`. -/
partial def go (c : Ctx) (e : Lean.Expr) (A B : Lean.Expr) : MetaM Out := do
  let e := e.consumeMData.headBeta
  let fail {α : Type} (why : MessageData) : MetaM α := throwError "#rel_compile reify: `{c.d}`: {why}: {e}"
  let at_ (x y : Lean.Expr) : MetaM Unit := do
    unless ← isDefEq x y do fail m!"its object {← instantiateMVars y} is not {← instantiateMVars x}"
  let tm (k : Name) (as : Array Lean.Expr) : Lean.Expr := mkAppN (mkConst k) as
  if e.getAppFn == c.ρ then
    let #[k, X, Y] := e.getAppArgs | fail "a read of the valuation with other than three arguments"
    at_ A X; at_ B Y
    return { s := tm ``Tm.var #[A, B, k] }
  let (f, as) := (e.getAppFn, e.getAppArgs)
  let some h := f.constName? | fail "no constructor of `Tm` reads it"
  let ex ← Compile.explicit f as
  let pos (x : Lean.Expr) : Nat := (as.toList.idxOf? x).getD as.size
  let node (s : Lean.Expr) (kids : List (Lean.Expr × Out)) : MetaM Out := do
    return { s, p := ← cong e (kids.map fun (x, o) => (pos x, o)) }
  if h == ``Relation.Comp then if let a :: b :: List.nil := ex then return ← do
    let M ← obj
    if let some x := as[1]?.bind elObj? then at_ x M
    let (oa, ob) := (← go c a A M, ← go c b M B)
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
    let (ms, _, ty) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels ``Relation.comp_eq))
    let some (_, _, r) := ty.eq? | fail "Relation.comp_eq is no equation"
    at_ r e
    return { s, p := some (mkAppN (← mkConstWithFreshMVarLevels ``Relation.comp_eq) (← ms.mapM instantiateMVars)) }
  if h == ``Eq then if let List.nil := ex then return ← do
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
    leaf c e A B fail
  if h == ``Rel.Lang.lamDen then if let r :: List.nil := ex then return ← do
    let X ← obj
    at_ (mkApp (mkConst ``Obj.arr) X) B
    let o ← go c r A X
    node (tm ``Tm.lam #[A, X, o.s]) [(r, o)]
  if h == ``Rel.Lang.memDen then if let List.nil := ex then return ← do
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
  -- `R × S` is the definition `⟨π₁R, π₂S⟩` (`Tm.prod`), equal by `Tm.prod_den`
  if h == ``Rel.Core.Rel.rprodMap then if let R :: S :: List.nil := ex then return ← do
    let (X, Y, Z, W) := (← obj, ← obj, ← obj, ← obj)
    at_ (mkApp2 (mkConst ``Obj.prod) X Z) A; at_ (mkApp2 (mkConst ``Obj.prod) Y W) B
    let (oR, oS) := (← go c R X Y, ← go c S Z W)
    let law := mkAppN (mkConst ``Tm.prod_den) #[c.ρ, X, Y, Z, W, oR.s, oS.s]
    return { s := tm ``Tm.prod #[X, Y, Z, W, oR.s, oS.s], p := some (← trans? law (← cong e [(pos R, oR), (pos S, oS)])) }
  if let some src := c.srcs.find? h then return ← call c e src A B fail
  if c.leaves.contains h then return ← leaf c e A B fail
  -- a word of the language (`@[rel law]`) or of a program is read as its definition: its body is the syntax tree
  if isRel (← getEnv) h || (relModExt.getState (← getEnv)).contains (((← getEnv).getModuleIdxFor? h).bind
      ((← getEnv).header.moduleNames[·.toNat]?) |>.getD (← getEnv).mainModule) then
    if let some b ← unfoldDefinition? e then return ← go c b A B
  fail "no constructor of `Tm`, row law or definition reads it"
where
  /-- A row: the law `Prim.den r A B ss = D …` whose right side is `e`, its arguments `ss` read as `arg` nodes. -/
  leaf (c : Ctx) (e A B : Lean.Expr) (fail : ∀ {α : Type}, MessageData → MetaM α) : MetaM Out := do
    let some h := e.getAppFn.constName? | fail "no row law reads it"
    for t in (c.leaves.find? h).getD [] do
      let st ← saveState
      let (ms, _, ty) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels t))
      let some (_, l, r) := ty.eq? | st.restore; continue
      unless ← isDefEq r e do st.restore; continue
      let #[row, A', B', ss] := l.getAppArgs | st.restore; continue
      unless (← isDefEq A' A) && (← isDefEq B' B) do st.restore; continue
      let args ← sems (← instantiateMVars ss)
      let os ← args.mapM fun (X, Y, T) => do return (X, Y, T, ← go c T X Y)
      let s := os.foldl (fun f (X, Y, _, o) => mkAppN (mkConst ``Tm.arg) #[A, B, X, Y, f, o.s])
        (mkAppN (mkConst ``Tm.prim) #[A, B, row])
      let law := mkAppN (← mkConstWithFreshMVarLevels t) (← ms.mapM instantiateMVars)
      -- the arguments' meanings replaced one by one, front to back: `Prim.den r A B [⟨…, sᵢ.den ρ⟩, …]` to `ss`
      let mut steps : List Lean.Expr := []
      for (X, Y, T, o) in os, j in [0:os.length] do
        let some p := o.p | continue
        let cur := os.zipIdx.map fun ((X, Y, T, o), i) =>
          if i < j then sem X Y T else sem X Y (mkApp2 (mkConst ``Tm.den) c.ρ o.s |> fun d => mkAppN (mkConst ``Tm.den) #[c.ρ, X, Y, o.s])
        let ty ← inferType T
        let f ← withLocalDeclD `T ty fun v => do
          let l := cur.set j (sem X Y v)
          mkLambdaFVars #[v] (mkAppN (mkConst ``Prim.den) #[row, A, B, ← mkListLit (← inferType (sem X Y T)) l])
        steps := steps ++ [← mkCongrArg f p]
      let p ← steps.foldrM (fun q acc => mkEqTrans q acc) law
      return { s, p := some p }
    fail "no row law's right side is it"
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
    let objs ← fixed.filterM fun a => return (← whnfR (← inferType a)).isConstOf ``Obj
    let ks ← mkListLit (mkConst ``Nat) (pars.toList.zipIdx.map fun (_, k) => mkNatLit k)
    let os ← mkListLit (mkConst ``Obj) objs.toList
    let some n := f.constName? | fail "a call of no constant"
    let b := mkAppN (mkConst src.s) fixed
    let cv := mkApp (mkConst ``Option.none [0]) (mkConst ``Name)
    let mut s := mkAppN (mkConst ``Tm.call) #[A, B, ks, toExpr n, cv, os, b]
    let mut read : Array (Lean.Expr × Lean.Expr × Lean.Expr × Out) := #[]
    for (_, x) in pars do
      let (``Hom, #[X, Y]) := (← instantiateMVars (← inferType x)).consumeMData.getAppFnArgs
        | fail m!"its argument {x} is no relation `X ⟶ Y`"
      let o ← go c x X Y
      s := mkAppN (mkConst ``Tm.arg) #[A, B, X, Y, s, o.s]
      read := read.push (X, Y, x, o)
    let semT := mkConst ``Sem
    let ss := read.toList.map fun (X, Y, _, o) => sem X Y (mkAppN (mkConst ``Tm.den) #[c.ρ, X, Y, o.s])
    let val := mkApp2 (mkConst ``Val.args) ks (← mkListLit semT ss)
    let law := mkAppN (mkConst src.src) (fixed.push val)
    -- each slot `Val.args ks ss j X Y` read back as its argument: `bind_of_ne` past the earlier ones, then `bind_self`
    let mut slots : Array Lean.Expr := #[]
    for (X, Y, _, o) in read, j in [0:read.size] do
      let rest (i : Nat) : MetaM Lean.Expr := do
        return mkApp2 (mkConst ``Val.args) (← mkListLit (mkConst ``Nat) ((List.range read.size).drop i |>.map mkNatLit))
          (← mkListLit semT (ss.drop i))
      let mut pre : Option Lean.Expr := none
      for i in [0:j] do
        let some (X', Y', _, o') := read[i]? | fail "a slot past the arguments"
        let ne ← mkDecideProof (mkNot (← mkEq (mkNatLit j) (mkNatLit i)))
        let step := mkAppN (mkConst ``Val.bind_of_ne) #[← rest (i + 1), mkNatLit i, mkNatLit j, X', Y', X, Y,
          mkAppN (mkConst ``Tm.den) #[c.ρ, X', Y', o'.s], ne]
        pre := some (← match pre with | none => pure step | some a => mkEqTrans a step)
      let self := mkAppN (mkConst ``Val.bind_self) #[← rest (j + 1), mkNatLit j, X, Y, mkAppN (mkConst ``Tm.den) #[c.ρ, X, Y, o.s]]
      let q ← match pre with | none => pure self | some a => mkEqTrans a self
      slots := slots.push (← trans? q o.p)
    -- `d' … slotᵢ …` to `d' … eᵢ …`
    let kids := (pars.toList.zip slots.toList).map fun ((j, _), p) => (j, ({ s := law, p := some p } : Out))
    return { s, p := some (← trans? law (← cong e kids)) }

/-- The definition `d` read: `(n.d.s, d.src)` added, `n.d.s : ∀ objects, Tm A B` its body's term and
    `d.src : ∀ objects ρ, (n.d.s …).den ρ = d … (ρ 0 X₀ Y₀) …`, its parameter `k : Xₖ ⟶ Yₖ` read at the slot `ρ k Xₖ Yₖ`. -/
def reifyDef (srcs : NameMap Src) (leaves : NameMap (List Name)) (n d : Name) : MetaM Src := do
  let .defnInfo i ← getConstInfo d | throwError "#rel_compile reify: `{d}` is no definition"
  let sName := n ++ `s
  let srcName := d ++ `src
  lambdaTelescope i.value fun xs body => do
    let t ← instantiateForall i.type xs
    let (``Hom, #[A, B]) := t.consumeMData.getAppFnArgs | throwError "#rel_compile reify: `{d}`: its type {t} is no `A ⟶ B`"
    let mut fixed : Array Lean.Expr := #[]
    let mut pars : Array Lean.Expr := #[]
    for x in xs do
      let ld ← getFVarLocalDecl x
      if ld.binderInfo.isExplicit && !(← whnfR ld.type).isConstOf ``Obj then pars := pars.push x else fixed := fixed.push x
    withLocalDeclD `ρ (mkConst ``Val) fun ρ => do
      let slots ← pars.toList.zipIdx.mapM fun (p, k) => do
        let (``Hom, #[X, Y]) := (← inferType p).consumeMData.getAppFnArgs
          | throwError "#rel_compile reify: `{d}`: its parameter {p} is no relation `X ⟶ Y`"
        return mkApp3 ρ (mkNatLit k) X Y
      let e := body.replaceFVars pars slots.toArray
      let o ← go { d, ρ, srcs, leaves } e A B
      let s ← instantiateMVars o.s
      if s.hasExprMVar then throwError "#rel_compile reify: `{d}`: no object of the term {s} is fixed by the Lean term"
      let sv ← mkLambdaFVars fixed s
      let sty ← mkForallFVars fixed (← inferType s)
      addDecl <| .defnDecl <| mkDefinitionValEx sName [] sty sv .abbrev .safe []
      let lhs := mkAppN (mkConst ``Tm.den) #[ρ, A, B, mkAppN (mkConst sName) fixed]
      let rhs := mkAppN (mkConst d) (xs.map fun x => (pars.idxOf? x).elim x fun k => slots.getD k x)
      let goal ← mkEq lhs rhs
      let pf ← match o.p with
        | some p => mkExpectedTypeHint (← instantiateMVars p) goal
        | none => mkExpectedTypeHint (← mkEqRefl lhs) goal
      let ty ← mkForallFVars (fixed.push ρ) goal
      let pv ← mkLambdaFVars (fixed.push ρ) pf
      try addDecl <| .thmDecl <| { name := srcName, levelParams := [], type := ty, value := pv }
      catch ex => throwError "#rel_compile reify: `{d}`: the kernel refuses {srcName}: {ex.toMessageData}"
      return { s := sName, src := srcName }

/-- Each relation definition of `ds`, in order, read by `reifyDef` for the program `n` (`n.d.s` beside `n.d`); an
    earlier one is cited at its calls. The definitions no rule reads, each with the error. -/
def reifyAll (n : Name) (ds : List Name) : MetaM (List (Name × MessageData)) := do
  let leaves ← leafLaws
  let mut srcs : NameMap Src := {}
  let mut gaps := []
  for d in ds do
    let .defnInfo i ← getConstInfo d | continue
    unless (← forallTelescope i.type fun _ t => pure (t.consumeMData.isAppOf ``Hom)) do continue
    let st ← saveState
    try srcs := srcs.insert d (← reifyDef srcs leaves (match d with | .str _ s => n.str s | _ => n ++ d) d)
    catch ex => st.restore; gaps := gaps ++ [(d, ex.toMessageData)]
  return gaps

end Rel.Lang.Reify
