/-
  `⟦r⟧` of a row `r` read off its `rowDens` entry: the simproc `rowDen` rewrites `Prim.den r A B ss` to the entry's
  meaning `D σ ss`, and a `Sem.one`/`Sem.two` entry further to `f T`, so one `simp only` reads every row's meaning
  from the one registry, whatever the row's spelling (`rowOf "cat"`, `elemsRow`, the elaborator's literal).
-/
module

public import Rel.Lang.Den
public meta import Rel.Lang.Den

open Lean Meta

@[expose] public section

namespace Rel.Lang

/-- `Prim.den r A B ss` is the registry's `D σ ss` where `rowDens` has `r`'s symbol and `r.objs` reads `A ⟶ B` at
    `σ`. -/
theorem Prim.den_of_find {r : Prim} {A B : Obj} {ss : List Sem} {c : RowCode} {D : RowDen c} {σ : List Obj}
    (hf : rowDens.find? (·.1.sym == r.sym) = some ⟨c, D⟩) (ho : r.objs A B (ss.map fun s => (s.1, s.2.1)) = some σ)
    (h : (c.ty σ).1 = A ∧ (c.ty σ).2 = B) : Prim.den r A B ss = h.1 ▸ h.2 ▸ D σ ss := by
  unfold Prim.den; rw [hf, ho]; exact dif_pos h

/-- `Sem.one D` at its one argument read at `X ⟶ Y`. -/
theorem Sem.one_of {X Y A B X' Y' : Obj} (D : _root_.Rel (Obj.El X) (Obj.El Y) → _root_.Rel (Obj.El A) (Obj.El B))
    (T : _root_.Rel (Obj.El X') (Obj.El Y')) (h : X' = X ∧ Y' = Y) : Sem.one D [⟨X', Y', T⟩] = D (h.1 ▸ h.2 ▸ T) :=
  dif_pos h

/-- `Sem.two D` at its two arguments read at `X ⟶ Y` and `X₂ ⟶ Y₂`. -/
theorem Sem.two_of {X Y X₂ Y₂ A B X' Y' X₂' Y₂' : Obj}
    (D : _root_.Rel (Obj.El X) (Obj.El Y) → _root_.Rel (Obj.El X₂) (Obj.El Y₂) → _root_.Rel (Obj.El A) (Obj.El B))
    (T : _root_.Rel (Obj.El X') (Obj.El Y')) (U : _root_.Rel (Obj.El X₂') (Obj.El Y₂'))
    (h : X' = X ∧ Y' = Y ∧ X₂' = X₂ ∧ Y₂' = Y₂) :
    Sem.two D [⟨X', Y', T⟩, ⟨X₂', Y₂', U⟩] = D (h.1 ▸ h.2.1 ▸ T) (h.2.2.1 ▸ h.2.2.2 ▸ U) :=
  dif_pos h

/-- `e` evaluated to a constructor application whose head is `c`, by whnf at default transparency. -/
meta def whnfCtor? (c : Name) (e : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let w ← withTransparency .default (whnf e)
  return if w.isAppOf c then some w.getAppArgs else none

/-- A proof of the conjunction `p` of equations `a = b` whose sides are definitionally equal, `rfl` each; else `none`.
    The proof is typed `p`, so a law's cast `h ▸ x` at it is `x` by `Eq`'s K rule. -/
meta partial def rflAnd? (p : Lean.Expr) : MetaM (Option Lean.Expr) := withTransparency .default do
  if let some (a, b) := p.and? then
    let (some ha, some hb) := (← rflAnd? a, ← rflAnd? b) | return none
    return some (mkApp4 (mkConst ``And.intro) a b ha hb)
  let some (_, a, b) := p.eq? | return none
  unless ← isDefEq a b do return none
  return some (← mkExpectedTypeHint (← mkEqRefl a) p)

/-- The law `n` (`Prim.den_of_find`, `Sem.one_of`, `Sem.two_of`) at the arguments its left side is `e` at (`fill`
    assigns those the left side does not determine), its last argument `h` by `rflAnd?`: `e = rhs`, `rhs` the right
    side with its casts at `h` dropped. -/
meta def lawAt? (n : Name) (e : Lean.Expr) (fill : Array Lean.Expr → MetaM Bool) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (ms, _, ty) ← forallMetaTelescope (← inferType (mkConst n))
  let some h := ms.back? | return none
  unless ← fill ms do return none
  let some (_, lhs, _) := (← instantiateMVars ty).eq? | return none
  unless ← withTransparency .default (isDefEq lhs e) do return none
  let some hp ← rflAnd? (← instantiateMVars (← inferType h)) | return none
  let .mvar hid := h | return none
  hid.assign hp
  let proof ← instantiateMVars (mkAppN (mkConst n) ms)
  if proof.hasExprMVar then return none
  let some (_, _, rhs) := (← instantiateMVars ty).eq? | return none
  -- a cast at `h`'s `rfl` proofs is the identity (K): drop it, the equation then typed by `mkExpectedTypeHint`
  let rhs ← Meta.transform rhs (pre := fun x => do
    if let (true, some y) := (x.isAppOfArity ``Eq.rec 6 || x.isAppOfArity ``Eq.ndrec 6, x.getArg? 3) then
      return .visit y
    if let (true, some y) := (x.isAppOfArity ``Eq.mpr 4 || x.isAppOfArity ``cast 4, x.getArg? 3) then return .visit y
    -- an object the entry computes from `σ` (`σ₁ σ`), evaluated: the meaning then reads `elemsDen (B := A)`
    if x.hasFVar || x.hasMVar || !x.isApp || (← getEnv).isConstructor (x.getAppFn.constName?.getD .anonymous) then
      return .continue
    if (← whnfR (← inferType x)).isConstOf ``Obj then return .done (← withTransparency .default (Meta.reduce x))
    return .continue)
  let rhs := rhs.headBeta
  return some (rhs, ← mkExpectedTypeHint proof (← mkEq e rhs))

/-- `e` with every object-valued part whnf'd to its constructor, recursively; a part stuck on a free `σ`
    (`Obj.inst ph σ (atom t)`) kept as written, so the `σ` read back is in the caller's spelling. -/
meta partial def objCtors (e : Lean.Expr) : MetaM Lean.Expr := do
  if e.hasLooseBVars || !e.isApp then return e
  unless (← whnfR (← inferType e)).isConstOf ``Obj do
    return mkAppN (← objCtors e.getAppFn) (← e.getAppArgs.mapM objCtors)
  let w ← withTransparency .default (whnf e)
  unless (← getEnv).isConstructor (w.getAppFn.constName?.getD .anonymous) do return e
  return mkAppN w.getAppFn (← w.getAppArgs.mapM objCtors)

/-- The maximal object-valued parts of `e` not headed by a constructor, each once. -/
meta partial def stuckObjs (e : Lean.Expr) (acc : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let ctor := (← getEnv).isConstructor (e.getAppFn.constName?.getD .anonymous)
  if !ctor && (e.isApp || e.isFVar) && !e.hasLooseBVars then
    if (← whnfR (← inferType e)).isConstOf ``Obj then return if acc.contains e then acc else acc.push e
  match e with
  | .app f a => stuckObjs a (← stuckObjs f acc)
  | .mdata _ b => stuckObjs b acc
  | _ => return acc

/-- `e : List Obj` evaluated to its elements, each by `objCtors`, where every part left stuck is one of `stuck` (an
    object of the caller's, kept in its spelling); `none` where the spine or a comparison is stuck. -/
meta partial def objList? (stuck : Array Lean.Expr) (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let w ← withTransparency .default (whnf e)
  if w.isAppOfArity ``List.nil 1 then return some []
  let #[_, h, t] := w.getAppArgs | return none
  unless w.isAppOfArity ``List.cons 3 do return none
  let h ← objCtors h
  unless (← stuckObjs h #[]).all stuck.contains do return none
  return (← objList? stuck t).map (h :: ·)

/-- `D σ ss` for `Prim.den r A B ss` (`Prim.den_of_find`): `r` evaluated to its literal, the registry lookup by
    `rfl`, `r.objs` by whnf where that reaches a list of the caller's objects (`objList?`), else by simp (it compares
    objects, which `rfl` does not decide on a stuck one): simp with the default set costs tens of ms a row. -/
meta def primDen? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let #[r, A, B, ss] := e.getAppArgs | return none
  if r.hasFVar then return none
  let some _ ← whnfCtor? ``Prim.mk r | return none
  let r ← withTransparency .default (whnf r)
  lawAt? ``Prim.den_of_find e fun ms => do
    let #[r', A', B', ss', _, _, _, hf, ho, _] := ms | return false
    unless ← isDefEq r' r <&&> isDefEq A' A <&&> isDefEq B' B <&&> isDefEq ss' ss do return false
    let some (_, find, found) := (← instantiateMVars (← inferType hf)).eq? | return false
    let some #[_, entry] ← whnfCtor? ``Option.some find | return false
    unless ← withTransparency .default (isDefEq found (mkApp2 (mkConst ``Option.some [0]) (← inferType entry) entry)) do
      return false
    let (.mvar hfid, .mvar hoid) := (hf, ho) | return false
    hfid.assign (← mkExpectedTypeHint (← mkEqRefl find) (← instantiateMVars (← inferType hf)))
    let some (_, objs, σ) := (← instantiateMVars (← inferType ho)).eq? | return false
    let objs ← objCtors objs
    let stuck ← stuckObjs objs #[]
    if let some #[_, v] ← whnfCtor? ``Option.some objs then
      if let some l ← objList? stuck v then
        if ← isDefEq σ (← mkAppM ``Option.some #[← mkListLit (mkConst ``Obj) l]) then
          hoid.assign (← mkExpectedTypeHint (← mkEqRefl objs) (← instantiateMVars (← inferType ho)))
          return true
    let unfold := [``Prim.objs, ``Option.orElse, ``OExp.unify, ``Prim.vars, ``OExp.vars, ``List.eraseDups,
      ``List.eraseDupsBy, ``List.eraseDupsBy.loop, ``List.lookup]
    let thms ← unfold.foldlM (·.addDeclToUnfold ·) (← getSimpTheorems)
    -- objects with constructors outermost (`objCtors`), each stuck part then a variable `X`, one per definitional
    -- class: `OExp.unify` meets the constructors, its `X = X` is `rfl`, and simp cannot respell an `X` (`σ[0]?` for
    -- `σ.get?Internal 0`), so the `σ` read back is the caller's objects, as the generic laws' `B` is
    let reps ← withTransparency .default <|
      stuck.foldlM (fun rs s => do return if ← rs.anyM (isDefEq · s) then rs else rs.push s) #[]
    withLocalDeclsDND (reps.map fun _ => (`X, mkConst ``Obj)) fun xs => do
      let cls ← stuck.mapM fun s => do return (s, (← (reps.zip xs).findM? (isDefEq ·.1 s)).map (·.2))
      let objsX := objs.replace fun x => (cls.find? (·.1 == x)).bind (·.2)
      let (res, _) ← Meta.simp objsX (← Simp.mkContext (simpTheorems := #[thms]))
        (simprocs := #[← Simp.getSimprocs])
      unless ← isDefEq σ (res.expr.replaceFVars xs reps) do return false
      let p := (mkAppN (← mkLambdaFVars xs (← res.getProof)) reps).headBeta
      hoid.assign (← mkExpectedTypeHint p (← instantiateMVars (← inferType ho)))
      return true

/-- `f T` for `Sem.one f [⟨X', Y', T⟩]` (`Sem.two`: `f T U`) where each argument is at the objects `f` reads. -/
meta def semDen? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (n, k) ← match e.getAppFn.constName? with
    | some ``Sem.one => pure (``Sem.one_of, 6)
    | some ``Sem.two => pure (``Sem.two_of, 8)
    | _ => return none
  unless e.getAppNumArgs == k do return none
  lawAt? n e fun _ => pure true

/-- `⟦r⟧` read off `rowDens` (`primDen?`), its `Sem.one`/`Sem.two` then applied (`semDen?`). -/
simproc_decl rowDen (Prim.den _ _ _ _) := fun e => do
  let some (rhs, p) ← primDen? e | return .continue
  let some (rhs', p') ← semDen? rhs | return .done { expr := rhs, proof? := some p }
  return .done { expr := rhs', proof? := some (← mkEqTrans p p') }

-- every generated `d.den` (`Embed.genRel`) reads a row through it
attribute [rel_den] rowDen

end Rel.Lang
