/-
  `⟦r⟧` of a row `r` read off its `rowDens` entry: the simproc `rowDen` rewrites `Prim.den r A B ss` to the entry's
  meaning `D σ ss` (and a `Sem.one`/`Sem.two` entry further to `f T`), so one `simp only` reads every row's meaning
  from the one registry, whatever the row's spelling (`rowOf "cat"`, `elemsRow`, the elaborator's literal).
-/
module

public import Rel.Lang.Den
public meta import Rel.Lang.Den

open Lean Meta

namespace Rel.Lang

/-- `e` evaluated to a constructor application whose head is `c`, by whnf at default transparency. -/
meta def whnfCtor? (c : Name) (e : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let w ← withTransparency .default (whnf e)
  return if w.isAppOf c then some w.getAppArgs else none

/-- `f T` for `Sem.one f [⟨X', Y', T⟩]` (`Sem.two f [⟨X', Y', T⟩, ⟨X₂', Y₂', U⟩]` alike: `f T U`) where each argument's
    objects are the ones `f` reads at, so the casts `h ▸` of `Sem.one`'s `dite` are the identity; else `none`. -/
meta def semApp? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let (n, f, ss, objs) ← if e.isAppOfArity ``Sem.one 6 then pure (1, e.getArg! 4, e.getArg! 5, #[e.getArg! 0, e.getArg! 1])
    else if e.isAppOfArity ``Sem.two 8 then
      pure (2, e.getArg! 6, e.getArg! 7, #[e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3])
    else return none
  let mut ss := ss
  let mut ts := #[]
  for i in [0:n] do
    let some #[_, s, rest] ← whnfCtor? ``List.cons ss | return none
    let some #[_, _, X, yT] ← whnfCtor? ``Sigma.mk s | return none
    let some #[_, _, Y, T] ← whnfCtor? ``Sigma.mk yT | return none
    unless ← withTransparency .default (isDefEq X objs[2 * i]!) <&&> withTransparency .default (isDefEq Y objs[2 * i + 1]!) do
      return none
    ts := ts.push T
    ss := rest
  let some _ ← whnfCtor? ``List.nil ss | return none
  return some (mkAppN f ts).headBeta

/-- `Prim.den r A B ss` is its `rowDens` entry `D σ ss` where the registry has `r`'s symbol and `r.objs` reads `A ⟶ B`
    at `σ`: both evaluated (the objects must be closed), and the equation is `rfl`. Rows stuck on a free object stay. -/
simproc_decl rowDen (Prim.den _ _ _ _) := fun e => do
  let #[r, A, B, ss] := e.getAppArgs | return .continue
  if r.hasFVar || A.hasFVar || B.hasFVar then return .continue
  let some #[_, sym, _, _, _] ← whnfCtor? ``Prim.mk r | return .continue
  let pred ← withLocalDeclD `x (← inferType (mkConst ``rowDens)).appArg! fun x => do
    mkLambdaFVars #[x] (← mkAppM ``BEq.beq #[← mkAppM ``RowCode.sym #[← mkAppM ``Sigma.fst #[x]], sym])
  let some #[_, entry] ← whnfCtor? ``Option.some (← mkAppM ``List.find? #[pred, mkConst ``rowDens]) | return .continue
  let some #[_, _, _, D] ← whnfCtor? ``Sigma.mk entry | return .continue
  let ps ← mkAppM ``List.map #[← withLocalDeclD `s (mkConst ``Sem) fun s => do
    mkLambdaFVars #[s] (← mkAppM ``Prod.mk #[← mkAppM ``Sigma.fst #[s], ← mkAppM ``Sigma.fst #[← mkAppM ``Sigma.snd #[s]]]), ss]
  let some #[_, σ] ← whnfCtor? ``Option.some (← mkAppM ``Prim.objs #[r, A, B, ps]) | return .continue
  let σ ← withTransparency .default (Meta.reduce σ)
  let rhs := (mkApp2 D σ ss).headBeta
  let rhs := (← semApp? rhs).getD rhs
  unless ← withTransparency .default (isDefEq e rhs) do return .continue
  return .done { expr := rhs, proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e rhs)) }

end Rel.Lang
