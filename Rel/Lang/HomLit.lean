import Rel.Lang.Hom
import Rel.Lang.DfnLaw
import Rel.Run.Lang.Embed
import Rel.Lang.PreludeBridge

/-! A literal of a body as the term the emitter prints for it (`Embed.LeanOut`): a table `Gen.relV` whose columns are
    literal words is the join of its one-pair literals `{(k, v), …}`. The rule `relVLit` is a simproc in `rel_hom`,
    since the pairs are read off the words, not off the left side's shape. -/

namespace Rel.Prog
open Rel.Lang

/-- The join of the one-pair literals `ps`, as Lean reads `{p, q, …}` (`insert p (singleton q)`). -/
def lits {α β : Type} : List (α × β) → _root_.Rel α β
  | [] => ⊥
  | [p] => {p}
  | p :: ps => insert p (lits ps)

theorem mem_lits {α β : Type} : ∀ ps : List (α × β), (fun a b => (a, b) ∈ ps) = lits ps
  | [] => by funext a b; simp [lits]
  | [p] => by funext a b; simp [lits, Singleton.singleton, lit]
  | p :: q :: ps => by
    show _ = insert p (lits (q :: ps))
    rw [← mem_lits (q :: ps)]; funext a b; simp [Insert.insert, lit]

/-- `xs` lists the rows of the column `c` front to back. -/
def RowsOf {o : Bool} {A : Obj} {n : USize} (c : ValsB o A n) (xs : List A.El) : Prop :=
  ∃ h : xs.length = n.toNat, ∀ i : Fin n.toNat, ValsB.row c i = xs[i.1]'(by have := i.2; omega)

/-- An atom literal's rows are its words read at `t` (`Gen.atom_get`); `h`, `hx` are decided on the text. -/
theorem atom_rowsOf {t : QAtomicType} {N : Nat} {ws : List Nat} {hw : t.width.isSome = true}
    (hN : N < 4294967296) (hg : t ≠ .general)
    (h : Gen.fits (64 * N) ws = true ∧ (t = .u1 → ∀ i (h : i < (Gen.words N ws).size), (Gen.words N ws)[i] < 2)) :
    RowsOf (o := false) (A := .atom t) (Gen.atom t (USize.ofNat N) ws hw).1
      ((List.range N).map fun i => t.ofBits (Gen.word ws i)) := by
  have hn : (USize.ofNat N).toNat = N := USize.toNat_ofNat_of_lt_32 hN
  refine ⟨by simp [hn], fun i => ?_⟩
  rw [Vals.row_atom, (Gen.atom_get (by rw [hn]; exact h) hg i).1]
  simp

theorem oneV_rowsOf {o : Bool} {N : Nat} (hN : N < 4294967296) :
    RowsOf (A := .one) (Gen.oneV o (USize.ofNat N)).1 (List.replicate N ()) :=
  ⟨by simp [USize.toNat_ofNat_of_lt_32 hN], fun _ => rfl⟩

theorem pairV_rowsOf {o : Bool} {A B : Obj} {n : USize} {x : ValsB o A n × Bool} {y : ValsB o B n × Bool}
    {as : List A.El} {bs : List B.El} (hx : RowsOf x.1 as) (hy : RowsOf y.1 bs) :
    RowsOf (A := .prod A B) (Gen.pairV o A B n x y).1 (as.zip bs) := by
  obtain ⟨ha, hx⟩ := hx; obtain ⟨hb, hy⟩ := hy
  refine ⟨by simp [ha, hb], fun i => ?_⟩
  simp only [Gen.pairV, ValsB.row, hx, hy, List.getElem_zip]

/-- **A table literal is its pairs**: `(Gen.relV A B n k v).1` is `{(k₀, v₀), …}` where `ks`, `vs` list its columns. -/
theorem relV_lits {A B : Obj} {n : USize} {k : Vals A n × Bool} {v : Vals B n × Bool}
    {ks : List A.El} {vs : List B.El} (hk : RowsOf k.1 ks) (hv : RowsOf v.1 vs) (ps : List (A.El × B.El))
    (hp : ks.zip vs = ps) : Rep.rep (Gen.relV A B n k v).1 = lits ps := by
  subst hp
  obtain ⟨hka, hk⟩ := hk; obtain ⟨hvb, hv⟩ := hv
  rw [← mem_lits]; funext a b; apply propext
  show (∃ i, ValsB.row k.1 i = a ∧ ValsB.row v.1 i = b) ↔ _
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i.1, by simp [hka, hvb], by simp [List.getElem_zip, hk, hv]⟩
  · rintro ⟨j, hj, he⟩
    have hj' : j < n.toNat := by simp [hka, hvb] at hj; omega
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    exact ⟨⟨j, hj'⟩, by simp [hk, he.1], by simp [hv, he.2]⟩

/-- **A universe of a run is its range**: the `i64` words `lo, lo + 1, …, hi` are the coreflexive `range lo hi`. -/
theorem uni_range {N : Nat} {ws : List Nat} {hw : QAtomicType.i64.width.isSome = true} (lo hi : Int)
    (hN : N < 4294967296)
    (h : Gen.fits (64 * N) ws = true ∧ (QAtomicType.i64 = .u1 → ∀ i (h : i < (Gen.words N ws).size), (Gen.words N ws)[i] < 2))
    (hr : ∀ i : Fin N, Int64.toInt (QAtomicType.i64.ofBits (Gen.word ws i)) = lo + i) (hhi : lo + N - 1 = hi) :
    (uni (Gen.atom .i64 (USize.ofNat N) ws hw).1 : Obj.long ⟶ Obj.long) = range lo hi := by
  obtain ⟨hl, hrow⟩ := atom_rowsOf (hw := hw) hN (by decide) h
  funext a b; apply propext
  have hn : (USize.ofNat N).toNat = N := USize.toNat_ofNat_of_lt_32 hN
  have hv (i : Fin (USize.ofNat N).toNat) :
      Int64.toInt (ValsB.row (o := false) (A := Obj.long) (Gen.atom .i64 (USize.ofNat N) ws hw).1 i) = lo + i.1 := by
    rw [hrow i, List.getElem_map, List.getElem_range]; exact hr ⟨i.1, by have := i.2; omega⟩
  simp only [uni, range, Core.Rel.corefl, Core.Rel.graph, Function.flip_def]
  constructor
  · rintro ⟨i, h1, h2⟩
    subst h1 h2
    have := hv i; have := i.2
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  · rintro ⟨rfl, h1, h2⟩
    have hk : (a.toInt - lo).toNat < (USize.ofNat N).toNat := by rw [hn]; omega
    have e : ValsB.row (o := false) (A := Obj.long) (Gen.atom .i64 (USize.ofNat N) ws hw).1 ⟨_, hk⟩ = a := by
      apply Int64.toInt_inj.mp; rw [hv]; simp only; omega
    exact ⟨⟨_, hk⟩, e.symm, e.symm⟩

/-! ### The rule: a literal's printed text (`Embed.LeanOut`) elaborated, proved by the theorems above -/

open Lean Meta Elab in
/-- The printed text `s` elaborated at `ty` under `open Rel Rel.Prog`, the scope the emitter prints a Hom word in: a
    `lean` row's section opens only `Rel.Core.Rel`, where `{(k, v)}` (`Rel.Prog`'s scoped `Singleton`) has no reading. -/
def elabText (s : String) (ty : Lean.Expr) : MetaM Lean.Expr := withoutModifyingEnv do
  activateScoped `Rel.Prog
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term s)
  withTheReader Core.Context (fun c => { c with openDecls := .simple `Rel [] :: .simple `Rel.Prog [] :: c.openDecls }) <|
  Term.TermElabM.run' do
    let e ← Term.elabTermEnsuringType stx ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

open Lean Meta in
/-- `f` applied to a `decide` proof of each hypothesis it still takes: the side conditions on a literal's words. -/
partial def decideArgs (f : Lean.Expr) : MetaM Lean.Expr := do
  match ← whnfR (← inferType f) with
  | .forallE _ d _ _ => decideArgs (mkApp f (← mkDecideProof d))
  | _ => return f

open Lean Meta in
/-- A proof of `RowsOf c xs` for a rebuilt literal column `c` (`Gen.atom`, `oneV`, `pairV`); none for any other. -/
partial def rowsOf (c : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let n? (n : Lean.Expr) := if n.isAppOfArity ``USize.ofNat 1 then some n.appArg! else none
  match c.getAppFn.constName?, c.getAppArgs with
  | some ``Gen.atom, #[t, n, l, hw] =>
    let some N := n? n | return none
    some <$> decideArgs (mkApp4 (mkConst ``atom_rowsOf) t N l hw)
  | some ``Gen.oneV, #[o, n] =>
    let some N := n? n | return none
    some <$> decideArgs (mkApp2 (mkConst ``oneV_rowsOf) o N)
  | some ``Gen.pairV, #[o, A, B, n, x, y] =>
    let (some px, some py) := (← rowsOf x, ← rowsOf y) | return none
    return some (mkAppN (mkConst ``pairV_rowsOf) #[o, A, B, n, x, y, ← rowsList px, ← rowsList py, px, py])
  | _, _ => return none
where rowsList (p : Lean.Expr) : MetaM Lean.Expr := return (← inferType p).appArg!

open Lean Meta Simp in
/-- A table literal `Rep.rep (Gen.relV A B n k v).1` is the set `{(k₀, v₀), …}` the emitter prints (`relV_lits`). -/
simproc ↓ [rel_hom] relVLit (Rep.rep _) := fun e => do
  let R := e.appArg!
  let_expr Prod.fst _ _ c := R | return .continue
  let some (A, B, n, k, v) := (match c.getAppFn.constName?, c.getAppArgs with
    | some ``Gen.relV, #[A, B, n, k, v] => some (A, B, n, k, v) | _, _ => none) | return .continue
  let (some hk, some hv, some s) := (← rowsOf k, ← rowsOf v, ← Embed.LeanOut.tlit R) | return .continue
  let rhs ← elabText s (← inferType e)
  let (ks, vs) := ((← inferType hk).appArg!, (← inferType hv).appArg!)
  let ps ← mkAppM ``List.zip #[ks, vs]
  let pf := mkAppN (mkConst ``relV_lits) #[A, B, n, k, v, ks, vs, hk, hv, ps, ← mkEqRefl ps]
  return .done { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

/-- `uni U` unfolded inside a chain, as a den term states it: `(graph U.row)° ≫ (graph U.row ≫ Y)`. -/
-- `Y` a plain relation: the den term's codomain is a Lean type, and no `Obj` `B` is read back from `B.El`
theorem uni_comp {A : Obj} {β : Type} {m : USize} {U : Vals A m} {R : A ⟶ A} (h : uni U = R) (Y : A.El → β → Prop) :
    (Core.Rel.graph (ValsB.row U))° ≫ (Core.Rel.graph (ValsB.row U) ≫ Y) = R ≫ Y := by
  rw [← h, uni]; funext a b; apply propext
  exact ⟨fun ⟨c, h1, d, h2, h3⟩ => ⟨d, ⟨c, h1, h2⟩, h3⟩, fun ⟨d, ⟨c, h1, h2⟩, h3⟩ => ⟨c, h1, d, h2, h3⟩⟩

open Lean Meta in
/-- `uni U = range lo hi` for the `i64` run `U = (Gen.atom .i64 n ws _).1` (`uni_range`), `range lo hi` the text the
    emitter prints; none for any other `U`. -/
def uniRangeOf (U : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let_expr Prod.fst _ _ c := U | return none
  let_expr Gen.atom t n l hw := c | return none
  unless t.isConstOf ``QAtomicType.i64 && n.isAppOfArity ``USize.ofNat 1 do return none
  let some ws ← Embed.LeanOut.words n l | return none
  let some s := Embed.LeanOut.run? ws | return none
  let rhs ← elabText s (← mkAppM ``Hom #[mkConst ``Obj.long, mkConst ``Obj.long])
  let_expr range lo hi := rhs | throwError "uniRangeOf: {s} elaborated to {rhs}, not `range lo hi`"
  return some (rhs, ← decideArgs (mkApp5 (mkConst ``uni_range) n.appArg! l hw lo hi))

open Lean Meta Simp in
/-- A universe of an `i64` run is the `range lo hi` the emitter prints, as `uni U` or unfolded in a chain. -/
simproc ↓ [rel_hom] uniRange (uni _) := fun e => do
  let some (rhs, pf) ← uniRangeOf e.appArg! | return .continue
  return .done { expr := rhs, proof? := some pf }

open Lean Meta Simp in
/-- `uniRange` where a den term unfolded `uni U` inside a chain (`uni_comp`). -/
simproc ↓ [rel_hom] uniRangeComp ((Core.Rel.graph _)° ≫ _) := fun e => do
  let some (r, p) := (if e.getAppNumArgs ≥ 2 then some (e.getArg! (e.getAppNumArgs - 2), e.appArg!) else none) | return .continue
  let some U := (do let g ← r.getAppArgs.back?; let f ← g.getAppArgs.back?; f.getAppArgs.back?) | return .continue
  let some (_, h) ← uniRangeOf U | return .continue
  let p' := if p.getAppNumArgs ≥ 2 then p.getArg! (p.getAppNumArgs - 2) else p
  let pf ← if ← isDefEq p (r.appArg!) then pure h else
    if ← isDefEq p' r.appArg! then mkAppM ``uni_comp #[h, p.appArg!] else return .continue
  let rhs := (← inferType pf).appArg!
  return .done { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

open Lean Meta Simp in
/-- `ordRelDen_prelude` where the atom is integer-stored, decided on the atom: a certificate's fused `≤`/`<` row
    meets the printed prelude text; a float atom keeps the row (its `ltAt` is IEEE's, not the prelude's). -/
simproc ↓ [rel_hom] ordRelPrelude (Lang.ordRelDen _ _ _) := fun e => do
  let #[s, A, U] := e.getAppArgs | return .continue
  -- `whnfR`: a printed row names the atom by its reducible alias (`Obj.long`)
  let_expr Obj.atom t := (← whnfR A) | return .continue
  let hi ← mkEq (mkApp (mkConst ``QAtomicType.intOrd) t) (mkConst ``Bool.true)
  unless (← whnfD (← mkDecide hi)).isConstOf ``Bool.true do return .continue
  let some b := (if s.isConstOf ``Bool.true then some 3 else if s.isConstOf ``Bool.false then some 4 else none) | return .continue
  let law := mkApp3 (mkConst ``Lang.ordRelDen_prelude) t s (← mkDecideProof hi)
  -- the law's `if s` taken at the literal `s` before `U` enters: `simp only` with `rel_hom` does not decide `false = true`
  let .forallE _ _ ty _ ← inferType law | throwError "ordRelPrelude: {law} is no function of U"
  let rhs := (ty.replace fun x => if x.isAppOfArity ``ite 5 then x.getAppArgs[b]? else none).instantiate1 U |>.appArg!
  let pf := mkApp law U
  return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

end Rel.Prog
