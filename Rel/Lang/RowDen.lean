/-
  `⟦r⟧` of a row `r` read off its `rowDens` entry: the simproc `rowDen` rewrites `Prim.den r A B ss` to the entry's
  meaning `D σ ss`, and a `Sem.one`/`Sem.two` entry further to `f T`, so one `simp only` reads every row's meaning
  from the one registry, whatever the row's spelling (`rowOf "cat"`, `elemsRow`, the elaborator's literal).
-/
module

public import Rel.Lang.Den
public meta import Rel.Lang.Den public import Rel.ObjOrder public meta import Rel.ObjOrder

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

/-- The object `e` evaluated to constructors and free variables as far as whnf takes it, a part stuck elsewhere
    kept: `Meta.reduce` would unfold a stuck part's definition into a term no law matches. -/
meta partial def objEval (e : Lean.Expr) : MetaM Lean.Expr := do
  let w ← withTransparency .default (whnf e)
  if w.isFVar then return w
  unless (← getEnv).isConstructor (w.getAppFn.constName?.getD .anonymous) do return e
  return mkAppN w.getAppFn (← w.getAppArgs.mapM fun a => do
    if (← whnfR (← inferType a)).isConstOf ``Obj then objEval a else pure a)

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
    -- an object the entry computes from `σ` (`σ₁ σ`), evaluated: the meaning then reads `elemsDen (B := A)`; one
    -- holding a variable (`σ₁ [X, i64]`) evaluated as far as whnf takes it (`objEval`), so `Val.bind` meets `X`
    if x.hasMVar || !x.isApp || (← getEnv).isConstructor (x.getAppFn.constName?.getD .anonymous) then
      return .continue
    unless (← whnfR (← inferType x)).isConstOf ``Obj do return .continue
    if !x.hasFVar then return .done (← withTransparency .default (Meta.reduce x))
    let y ← objEval x
    return if y == x then .continue else .done y)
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

/-- `ss : List Sem` evaluated to its elements' object pairs `(s.1, s.2.1)`; `none` where its spine or an element is
    stuck. -/
meta partial def semObjs? (ss : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let w ← withTransparency .default (whnf ss)
  if w.isAppOfArity ``List.nil 1 then return some []
  let_expr List.cons _ h tl := w | return none
  let_expr Sigma.mk _ _ a b := (← withTransparency .default (whnf h)) | return none
  let_expr Sigma.mk _ _ c _ := (← withTransparency .default (whnf b)) | return none
  let some rest ← semObjs? tl | return none
  return some ((← mkAppM ``Prod.mk #[a, c]) :: rest)

/-- The maximal object-valued parts of `e` not headed by a constructor, each once. -/
meta partial def stuckObjs (e : Lean.Expr) (acc : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let ctor := (← getEnv).isConstructor (e.getAppFn.constName?.getD .anonymous)
  if !ctor && (e.isApp || e.isFVar) && !e.hasLooseBVars then
    if (← whnfR (← inferType e)).isConstOf ``Obj then return if acc.contains e then acc else acc.push e
  match e with
  | .app f a => stuckObjs a (← stuckObjs f acc)
  | .mdata _ b => stuckObjs b acc
  | _ => return acc

/-- The definitions `Prim.objs` is written in that simp unfolds, and the lemmas and simprocs that evaluate the rest of
    its code (`Option`'s bind, `List.mapM`/`foldlM`/`zip`/`flatMap`, the `String` and `Obj` comparisons): the
    theorems simp used (`Simp.Stats.usedTheorems`) over the `rowDen` calls of `Rel.Programs.CSP` and `Bench.Chess`.
    The default set reached the same results at 20–40 ms a call (Chess up to 1.2 s), a heartbeat timeout in Chess. -/
meta def objsUnfold : List Name := [``Prim.objs, ``Option.orElse, ``OExp.unify, ``Prim.vars, ``OExp.vars,
  ``List.eraseDups, ``List.eraseDupsBy, ``List.eraseDupsBy.loop, ``List.lookup]
meta def objsLemmas : List Name := [``Prod.mk.eta, ``Option.pure_def, ``Option.bind_some, ``Option.bind_eq_bind,
  ``Option.bind_fun_some, ``Option.some.injEq, ``List.zip_nil_right, ``List.zip_cons_cons, ``List.reverse_nil,
  ``List.reverse_cons, ``List.nil_append, ``List.cons_append, ``List.append_nil, ``List.map_nil, ``List.map_cons,
  ``List.mapM_nil, ``List.mapM_cons, ``List.foldlM_nil, ``List.foldlM_cons, ``List.flatMap_nil, ``List.flatMap_cons,
  ``List.any_nil, ``List.any_cons, ``BEq.rfl, ``beq_iff_eq, ``eq_self, ``Bool.or_false, ``Bool.or_true,
  ``Bool.or_self, ``Bool.false_eq_true]
/-- `(name, post)`: `reduceIte` runs before its branches are visited, as in the default set. -/
meta def objsProcs : List (Name × Bool) := [(``reduceIte, false), (``String.reduceBEq, true), (``reduceCtorEq, true)]

/-- `D σ ss` for `Prim.den r A B ss` (`Prim.den_of_find`): `r` evaluated to its literal, the registry lookup by
    `rfl`, `r.objs` by simp over `objsUnfold`/`objsLemmas`/`objsProcs` (it compares objects, which neither `rfl` nor
    whnf decides on a stuck one: `List.mapM.loop` stays stuck at `Obj.decEq X X`). -/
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
    -- `ss.map fun s => (s.1, s.2.1)` as the literal of its objects: `r.objs` reads no relation `s.2.2`, and simp and
    -- `objCtors` walking one cost more than all the rest (Blocks: a heartbeat timeout)
    let objs ← match ← semObjs? ss with
      | some ps => do
        pure (mkApp4 (mkConst ``Prim.objs) r A B (← mkListLit (← mkAppM ``Prod #[mkConst ``Obj, mkConst ``Obj]) ps))
      | none => pure objs
    let objs ← objCtors objs
    let stuck ← stuckObjs objs #[]
    let thms ← objsUnfold.foldlM (·.addDeclToUnfold ·) {}
    let thms ← objsLemmas.foldlM (·.addConst ·) thms
    let procs ← objsProcs.foldlM (fun s (n, post) => s.add n post) {}
    -- objects with constructors outermost (`objCtors`), each stuck part then a variable `X`, one per definitional
    -- class: `OExp.unify` meets the constructors, its `X = X` is `rfl`, and simp cannot respell an `X` (`σ[0]?` for
    -- `σ.get?Internal 0`), so the `σ` read back is the caller's objects, as the generic laws' `B` is
    let reps ← withTransparency .default <|
      stuck.foldlM (fun rs s => do return if ← rs.anyM (isDefEq · s) then rs else rs.push s) #[]
    withLocalDeclsDND (reps.map fun _ => (`X, mkConst ``Obj)) fun xs => do
      let cls ← stuck.mapM fun s => do return (s, (← (reps.zip xs).findM? (isDefEq ·.1 s)).map (·.2))
      let objsX := objs.replace fun x => (cls.find? (·.1 == x)).bind (·.2)
      let (res, _) ← Meta.simp objsX (← Simp.mkContext (simpTheorems := #[thms])) (simprocs := #[procs])
      unless ← isDefEq σ (res.expr.replaceFVars xs reps) do
        throwError "rowDen: simp over objsUnfold/objsLemmas/objsProcs left {objsX} at {res.expr}, not the objects \
          {σ}: a theorem it needs is missing from the set"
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

/-- `⟦cast h t⟧` as `⟦t⟧` for any constructor `t` (`Tm.den_cast`), its objects equal by defeq: a table or universe
    `Tm.instObj` keeps at a call's objects then reads by its own law. -/
simproc_decl tmDenCast (Tm.den _ (cast _ _)) := fun e => do
  let some (rhs, p) ← lawAt? ``Tm.den_cast e fun _ => pure true | return .continue
  return .visit { expr := rhs, proof? := some p }

attribute [rel_den] tmDenCast

open scoped Rel.Core.Rel

/-- Power allegory: `Λ R ≫ Λ ∋ = Λ R` — the set `Λ R` gives, read back through `∋`, is `Λ R` again. -/
theorem lamDen_comp_lamDen_mem {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    lamDen T ≫ lamDen (memDen (A := B)) = lamDen T := by
  ext a zs; simp only [Relation.Comp, lamDen_iff]
  exact ⟨fun ⟨ys, ⟨_, h⟩, hp, h'⟩ => ⟨hp, fun b => (h' b).trans (h b)⟩, fun h => ⟨zs, h, h.1, fun _ => Iff.rfl⟩⟩

theorem lamDen_comp_lamDen_mem_comp {A B : Obj} {γ : Type} (T : _root_.Rel (Obj.El A) (Obj.El B))
    (S : _root_.Rel (Obj.El (.arr B)) γ) : lamDen T ≫ (lamDen (memDen (A := B)) ≫ S) = lamDen T ≫ S := by
  rw [← Relation.comp_assoc, lamDen_comp_lamDen_mem]

/-- `lamDen_comp_lamDen_mem`, also before a further `≫ S` (`lamDen_comp_lamDen_mem_comp`), at whatever spelling of
    the objects the run side has (`List X.El` or `X.arr.El`): a simp theorem keys on its implicit types, missing one. -/
simproc_decl lamMem (Relation.Comp _ _) := fun e => do
  let_expr Relation.Comp α β γ r s := e | return .continue
  let isLam (x : Lean.Expr) := x.isAppOfArity ``lamDen 3
  let isMem (x : Lean.Expr) := isLam x && x.appArg!.isAppOf ``memDen
  unless isLam r do return .continue
  if isMem s then
    return .visit { expr := r, proof? := some (← mkExpectedTypeHint (mkAppN (mkConst ``lamDen_comp_lamDen_mem) r.getAppArgs) (← mkEq e r)) }
  let_expr Relation.Comp _ _ _ s₁ S := s | return .continue
  unless isMem s₁ do return .continue
  let rhs := mkApp5 e.getAppFn α β γ r S
  let pf := mkAppN (mkConst ``lamDen_comp_lamDen_mem_comp) #[r.getArg! 0, r.getArg! 1, γ, r.appArg!, S]
  return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

attribute [rel_den] lamMem

/-! ### The rows of the words at every object (`#rel_compile` reify reads a word by the law whose right side it is) -/

/-- The word `succ`'s row at any `A`: `succRow` means `succOn A` (`Prog.succ U = U ≫ succOn A ≫ U`). -/
theorem Prim.den_succRow_on (A : Obj) : Prim.den succRow A A [] = succOn A := by
  have ho : succRow.objs A A [] = some [A] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, succRow]
  exact Prim.den_of_find (c := ⟨"succ", fun σ => (σ₁ σ, σ₁ σ)⟩) (D := fun σ _ => succOn (σ₁ σ)) rfl ho ⟨rfl, rfl⟩

/-- The row name of the value verb `k` of `arithOps`: the reader of `stepOn k A` is given `k`, the row is named by it. -/
def arithSym (k : UInt8) : String := ((arithOps.find? (·.2 == k)).map (·.1)).getD ""

/-- A value verb `k` of `arithOps` at any `A` (`plus`, `*`, `div`, …): `stepOn k A`; `hf` and `ho` hold by unfolding
    at each verb and object (the kernel checks them where `#rel_compile` reify cites the law). -/
theorem Prim.den_arithRow_on (k : UInt8) (A : Obj)
    (hf : rowDens.find? (·.1.sym == (arithRow (arithSym k)).sym) =
      some ⟨⟨arithSym k, fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₁ σ)⟩, fun σ _ => stepOn k (σ₁ σ)⟩)
    : Prim.den (arithRow (arithSym k)) (.prod A A) A [] = stepOn k A := by
  have ho : (arithRow (arithSym k)).objs (.prod A A) A [] = some [A] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, arithRow]
  exact Prim.den_of_find hf ho ⟨rfl, rfl⟩

/-- `mix` at any `A`: `mixOn A`. -/
theorem Prim.den_mixRow_on (A : Obj)
    (hf : rowDens.find? (·.1.sym == mixRow.sym) = some ⟨⟨"mix", fun σ => (σ₁ σ, σ₁ σ)⟩, fun σ _ => mixOn (σ₁ σ)⟩)
    : Prim.den mixRow A A [] = mixOn A := by
  have ho : mixRow.objs A A [] = some [A] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, mixRow]
  exact Prim.den_of_find hf ho ⟨rfl, rfl⟩

/-- `cmpRelRow s` (`≤`, `<` on a universe) at any `A` given `U`: `ordRelDen s A U` (`Prog.leq`, `Prog.lt`). -/
theorem Prim.den_cmpRelRow_on (s : Bool) (A : Obj) (U : _root_.Rel (Obj.El A) (Obj.El A)) :
    Prim.den (cmpRelRow s) A A [⟨A, A, U⟩] = ordRelDen s A U := by
  have ho : (cmpRelRow s).objs A A [(A, A)] = some [A] := by
    simp [Prim.objs, Option.orElse, cmpRelRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (cmpRelRow s).sym) =
      some ⟨⟨ordSym s, fun σ => (σ₁ σ, σ₁ σ)⟩, fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) (ordRelDen s (σ₁ σ))⟩ := by
    cases s <;> rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  exact Sem.one_of _ U ⟨rfl, rfl⟩

/-- `splitAt`/`rsplitAt` at any `B`, `N`: `splitOn r B N`. -/
theorem Prim.den_splitRow_on (r : Bool) (B N : Obj)
    (hf : rowDens.find? (·.1.sym == (splitRow r).sym) = some ⟨⟨(splitRow r).sym, fun σ =>
      (.prod (.arr (σ₁ σ)) (σ₂ σ), .prod (.arr (σ₁ σ)) (.arr (σ₁ σ)))⟩, fun σ _ => splitOn r (σ₁ σ) (σ₂ σ)⟩)
    : Prim.den (splitRow r) (.prod (.arr B) N) (.prod (.arr B) (.arr B)) [] = splitOn r B N := by
  have ho : (splitRow r).objs (.prod (.arr B) N) (.prod (.arr B) (.arr B)) [] = some [B, N] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, splitRow]
  exact Prim.den_of_find hf ho ⟨rfl, rfl⟩

/-- The bare order of `long` (`Obj.instLinearOrder`, an object variable `A` read at `.long`) is the row `cmpRelRow` at
    the universe `𝟙`: `<` is `ordRelDen true A 𝟙`, `≤` is `ordRelDen false A 𝟙`, `>` its converse (the right sides
    are what the prelude's `asc` writes). Only at `i64`, where `ltAt` is Lean's order; other atoms order by `ordNum`. -/
theorem ordRelDen_one_lt (A : Obj) (h : A = .long) : ordRelDen true A (𝟙 _) = fun x y : A.El => x < y := by
  subst h; funext a b; apply propext
  refine (ltDen_iff .i64 (𝟙 _) a b).trans ?_
  exact ⟨fun ⟨_, _, h⟩ => (Obj.lt_atom .i64 a b).2 h, fun h => ⟨⟨a, rfl⟩, ⟨b, rfl⟩, (Obj.lt_atom .i64 a b).1 h⟩⟩

theorem ordRelDen_one_le (A : Obj) (h : A = .long) : ordRelDen false A (𝟙 _) = fun x y : A.El => x ≤ y := by
  subst h; funext a b; apply propext
  refine (leqDen_iff .i64 (𝟙 _) a b).trans ?_
  show _ ↔ (a = b ∨ Obj.lt .long a b)
  refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ?_⟩⟩
  · rcases lt_or_eq_of_le (show a ≤ b from h) with h | h
    exacts [.inr ((Obj.lt_atom .i64 a b).2 h), .inl h]
  · rcases h with rfl | h
    exacts [le_rfl, ((Obj.lt_atom .i64 a b).1 h).le]

/-- `<` / `≤` of `long` as the row `cmpRelRow s` given the universe `𝟙` (`#rel_compile` reify reads a bare order by it; `>`
    is read as the converse of its `<`). `hf` holds by unfolding at the literal flag. -/
theorem Prim.den_cmpRelRow_one_lt (A : Obj) (hA : A = .long)
    (hf : rowDens.find? (·.1.sym == (cmpRelRow true).sym) = some ⟨⟨ordSym true, fun σ => (σ₁ σ, σ₁ σ)⟩,
      fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) (ordRelDen true (σ₁ σ))⟩) :
    Prim.den (cmpRelRow true) A A [⟨A, A, 𝟙 _⟩] = fun x y : A.El => x < y := by
  subst hA
  have ho : (cmpRelRow true).objs .long .long [(.long, .long)] = some [.long] := by
    simp [Prim.objs, Option.orElse, cmpRelRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact ((dif_pos ⟨rfl, rfl⟩).trans rfl).trans (ordRelDen_one_lt _ rfl)

theorem Prim.den_cmpRelRow_one_le (A : Obj) (hA : A = .long)
    (hf : rowDens.find? (·.1.sym == (cmpRelRow false).sym) = some ⟨⟨ordSym false, fun σ => (σ₁ σ, σ₁ σ)⟩,
      fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) (ordRelDen false (σ₁ σ))⟩) :
    Prim.den (cmpRelRow false) A A [⟨A, A, 𝟙 _⟩] = fun x y : A.El => x ≤ y := by
  subst hA
  have ho : (cmpRelRow false).objs .long .long [(.long, .long)] = some [.long] := by
    simp [Prim.objs, Option.orElse, cmpRelRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact ((dif_pos ⟨rfl, rfl⟩).trans rfl).trans (ordRelDen_one_le _ rfl)

/-- `<` / `≤` of `long` as Lean elaborates them at an object it unfolds to `long` (`abbrev Cnt : Obj := Obj.long`):
    `Int64`'s own order, the one `den_cmpRelRow_one_lt`/`_le` state through `Obj.instLinearOrder` (`Obj.lt_atom`). -/
theorem Prim.den_cmpRelRow_long_lt
    (hf : rowDens.find? (·.1.sym == (cmpRelRow true).sym) = some ⟨⟨ordSym true, fun σ => (σ₁ σ, σ₁ σ)⟩,
      fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) (ordRelDen true (σ₁ σ))⟩) :
    Prim.den (cmpRelRow true) .long .long [⟨.long, .long, 𝟙 _⟩] = fun x y : Int64 => x < y :=
  (Prim.den_cmpRelRow_one_lt .long rfl hf).trans (funext fun a => funext fun b => propext (Obj.lt_atom .i64 a b))

theorem Prim.den_cmpRelRow_long_le
    (hf : rowDens.find? (·.1.sym == (cmpRelRow false).sym) = some ⟨⟨ordSym false, fun σ => (σ₁ σ, σ₁ σ)⟩,
      fun σ => Sem.one (X := σ₁ σ) (Y := σ₁ σ) (ordRelDen false (σ₁ σ))⟩) :
    Prim.den (cmpRelRow false) .long .long [⟨.long, .long, 𝟙 _⟩] = fun x y : Int64 => x ≤ y :=
  (Prim.den_cmpRelRow_one_le .long rfl hf).trans (funext fun a => funext fun b => propext <| by
    show a = b ∨ Obj.lt .long a b ↔ _; rw [Obj.lt_atom .i64 a b]; exact le_iff_eq_or_lt.symm)

/-- `$` at any `A`, `B`: `castDen A B` (`x $ F`, `QAtomicType.embed`). -/
theorem Prim.den_castRow_on (A B : Obj)
    (hf : rowDens.find? (·.1.sym == castRow.sym) = some ⟨RowCode.cast, fun σ _ => castDen (σ₁ σ) (σ₂ σ)⟩)
    : Prim.den castRow A B [] = castDen A B := by
  have ho : castRow.objs A B [] = some [A, B] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, castRow]
  exact Prim.den_of_find hf ho ⟨rfl, rfl⟩

/-- `ymd` at `[char] ⟶ date`: `ymdDen` (`Db.Csv.ymd`), the objects its `num` admits. -/
theorem Prim.den_ymdRow_on
    (hf : rowDens.find? (·.1.sym == ymdRow.sym) = some ⟨RowCode.ymd, fun σ _ => ymdDen (.arr (σ₁ σ)) (σ₂ σ)⟩) :
    Prim.den ymdRow (.arr (.atom .char)) (.atom .date) [] = ymdDen (.arr (.atom .char)) (.atom .date) := by
  have ho : ymdRow.objs (.arr (.atom .char)) (.atom .date) [] = some [Obj.atom .char, Obj.atom .date] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, ymdRow]
  exact Prim.den_of_find hf ho ⟨rfl, rfl⟩

/-- `sums(T)` at any `K`, `P`, `V`: `sumsAt K P V T`. -/
theorem Prim.den_sumsRow_on (K P V : Obj) (T : _root_.Rel (Obj.El (.prod K P)) (Obj.El V))
    (hf : rowDens.find? (·.1.sym == sumsRow.sym) = some ⟨RowCode.sums, fun σ =>
      Sem.one (X := .prod (σ₁ σ) (σ₂ σ)) (Y := σ.getD 2 .long) (sumsAt (σ₁ σ) (σ₂ σ) (σ.getD 2 .long))⟩)
    : Prim.den sumsRow (.prod K P) V [⟨.prod K P, V, T⟩] = sumsAt K P V T := by
  have ho : sumsRow.objs (.prod K P) V [(.prod K P, V)] = some [K, P, V] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, sumsRow]
  refine (Prim.den_of_find (A := .prod K P) (B := V) (ss := [⟨.prod K P, V, T⟩]) (σ := [K, P, V]) hf ho ⟨rfl, rfl⟩).trans ?_
  exact Sem.one_of _ T ⟨rfl, rfl⟩

/-- The `floatOps` entry of the verb `o`: the reader of `floatDen o A B` is given `o`, the row is named by it. -/
def floatEnt (o : Rel.Kernel.Op) : String × Rel.Kernel.Op × QAtomicType :=
  (floatOps.find? (·.2.1 == o)).getD ("", o, .f64)

/-- A float verb `o` of `floatOps` reading one operand, at any `A ⟶ D`: `floatDen o A D`. -/
theorem Prim.den_floatRow₁_on (o : Rel.Kernel.Op) (A D : Obj) (hr : o.readsAcc = false)
    (hf : rowDens.find? (·.1.sym == (floatRow (floatEnt o).1 o (floatEnt o).2.2).sym) = some ⟨⟨(floatEnt o).1, fun σ =>
      (if o.readsAcc then .prod (σ₁ σ) (σ₁ σ) else σ₁ σ, σ₂ σ)⟩, fun _ _ => floatDen o _ _⟩)
    : Prim.den (floatRow (floatEnt o).1 o (floatEnt o).2.2) A D [] = floatDen o A D := by
  have ho : (floatRow (floatEnt o).1 o (floatEnt o).2.2).objs A D [] = some [A, D] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, floatRow, hr]
  have h1 : (if o.readsAcc then Obj.prod (σ₁ [A, D]) (σ₁ [A, D]) else σ₁ [A, D]) = A := by simp [hr, σ₁]
  have h2 : σ₂ [A, D] = D := rfl
  have key : ∀ (X Y A' B' : Obj) (e1 : X = A') (e2 : Y = B'), e1 ▸ e2 ▸ floatDen o X Y = floatDen o A' B' := by
    intro X Y A' B' e1 e2; subst e1 e2; rfl
  rw [Prim.den_of_find hf ho ⟨h1, h2⟩]; exact key _ _ _ _ h1 h2

/-- A float verb `o` of `floatOps` reading two operands, at any `F×F ⟶ D`: `floatDen o (F×F) D`. -/
theorem Prim.den_floatRow₂_on (o : Rel.Kernel.Op) (F D : Obj) (hr : o.readsAcc = true)
    (hf : rowDens.find? (·.1.sym == (floatRow (floatEnt o).1 o (floatEnt o).2.2).sym) = some ⟨⟨(floatEnt o).1, fun σ =>
      (if o.readsAcc then .prod (σ₁ σ) (σ₁ σ) else σ₁ σ, σ₂ σ)⟩, fun _ _ => floatDen o _ _⟩)
    : Prim.den (floatRow (floatEnt o).1 o (floatEnt o).2.2) (.prod F F) D [] = floatDen o (.prod F F) D := by
  have ho : (floatRow (floatEnt o).1 o (floatEnt o).2.2).objs (.prod F F) D [] = some [F, D] := by
    simp [Prim.objs, Option.orElse, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup, floatRow, hr]
  have h1 : (if o.readsAcc then Obj.prod (σ₁ [F, D]) (σ₁ [F, D]) else σ₁ [F, D]) = .prod F F := by simp [hr, σ₁]
  have h2 : σ₂ [F, D] = D := rfl
  have key : ∀ (X Y A' B' : Obj) (e1 : X = A') (e2 : Y = B'), e1 ▸ e2 ▸ floatDen o X Y = floatDen o A' B' := by
    intro X Y A' B' e1 e2; subst e1 e2; rfl
  rw [Prim.den_of_find hf ho ⟨h1, h2⟩]; exact key _ _ _ _ h1 h2

end Rel.Lang
