import Rel.Programs.Prelude

/-! FIXF-6g: the elaboration of `⦇h⦈` on a `fix F` and of `α`. A fold whose left factor ends at `fix F` is
    `hylo(α°, h)`, `h : F(B) ⟶ B`; on any other source it stays the array's fold; `α` is the array's `[nil, cons]`
    until its target is a `fix F`. Terms are elaborated directly: no program names a `fix` object before FIXF-8. -/

namespace Rel.Lang.TestFixFold

/-- `fix(1 + X)`, the natural numbers, as the elaborator holds it. -/
def F : PF OTy true := .sum (.const (.base "1")) (.X 0) rfl

/-- `x ⦇h⦈` elaborates to `x ≫ hylo(α°, h)`, `α` at `fix F`, the objects `fix F ⟶ N`. -/
def isFixFold : Arg → Bool
  | .rel (.comp _ (.hylo _ _ (.comp (.comp (.conv (.close _ (.alpha (.fix G) none) _ _)) _) (.zero ..)) a b)) s t =>
    G.beq F && a == .fix F && b == .base "N" && s == .fix F && t == .base "N"
  | _ => false

run_meta do
  let a : OTy := .fix F
  let s : OTy := .sum (.base "1") (.base "N")
  let env : Env := { params := [("x", .rel (.id a) a a), ("h", .rel (.zero s (.base "N")) s (.base "N"))] }
  let r ← ((elabE env none (.comp (.name {} "x") (.fold {} false (.name {} "h")))).run {}).run
  match r with
  | .ok (r, _) => unless isFixFold r do throwError "⦇h⦈ on fix F is not hylo(α°, h)"
  | .error e => throwError "⦇h⦈ on fix F: {e.msg}"

-- the fold of an array source is not read as `fix F`'s: `fixSource` finds no `F`, so `elabE` takes its array path
run_meta do
  let arr : OTy := .arr (.base "N")
  let r ← ((fixSource none (.rel (.id arr) arr arr)).run {}).run
  match r with
  | .ok (none, _) => pure ()
  | _ => throwError "an array source is read as a fix F"

-- `α` with no explicit objects defaults to the array's: `1 + B×[B] ⟶ [B]`, its `Pre` the `[nil, cons]` of the list
run_meta do
  let r ← ((elabE {} none (.op {} .alpha [] [])).run {}).run
  match r with
  | .ok (.rel (.alpha _ (some _)) s t, _) =>
    let mc ← Lean.getMCtx
    match zonk mc s, zonk mc t with
    | .sum _ (.prod b (.arr b')), .arr b'' => unless b == b' && b == b'' do throwError "α's element objects differ"
    | s, t => throwError "α is not 1 + B×[B] ⟶ [B]: {s} ⟶ {t}"
  | .ok _ => throwError "α elaborated to something but the array's [nil, cons] under Pre.alpha"
  | .error e => throwError "α: {e.msg}"

-- LF-6b: the declared view fixes the direction: the step π₂ (the accumulator) keeps the seed under cons, the last element under snoc
open Rel.Programs.prelude in
rel_program fixFoldDir where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = 1 + (A×X)
    obj R(A, X) = 1 + (X×A)
    x : K ⟶ [N] ≜ {(a,1 2 3)}
    sR : fix(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₂]⦈
    sL : fix(R(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₂]⦈
    test x sR = {(a,0)}
    test x sL = {(a,3)}

-- LISTFIX-SUGAR: `⦇e, S⦈` is `⦇[e, S]⦈` (and `ʳ`), the same node
open Rel.Programs.prelude in
rel_program fixFoldSugar where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = 1 + (A×X)
    obj R(A, X) = 1 + (X×A)
    x : K ⟶ [N] ≜ {(a,1 2 3)}
    sR : fix(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₂]⦈
    sR' : fix(L(N)) ⟶ N ≜ ⦇{(∗,0)}, π₂⦈
    sL : fix(R(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₂]⦈
    sL' : fix(R(N)) ⟶ N ≜ ⦇{(∗,0)}, π₂⦈
    test x sR = x sR'
    test x sL = x sL'

end Rel.Lang.TestFixFold
