module

public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp

/-! Simp attributes `rel_norm` and `rel_recip` for `Rel.Core.Step`:
    `rel_norm` normalises `≫` associativity/identity and `rpair`-to-`rprodMap` folds (matching `Rel.Lang.Embed.denFold`);
    `rel_recip` pushes converse `°` through composition, union, products and pairs. -/

register_simp_attr rel_norm
register_simp_attr rel_recip

public section
/-- `@[relator]` on a relator instance (`BiRelator`, `Relator`, `MonoRelator`) states its laws at its own head. -/
syntax (name := relator) "relator" : attr
end

public meta section

/-- The converse laws `flip (F R …) = F (flip R) …` that `@[relator]` stated at an instance's head `F` (`Rel.rprodMap`,
    `Sum.LiftRel`): `Rel.Lang.Embed.isRecipComb` reads `F` off them, so a new relator needs no case there. -/
register_label_attr relator_recip
/-- How a program spells a relator's map, folded to it (`⟨π₁R, π₂S⟩ = R×S`): `Rel.Lang.Embed.foldSet` reads them, so a
    relator needs a tag, not a case there. Tag only a fold `rel_norm` also rewrites: `rel_step` must normalise what
    `foldSet` emits (the sum's `[R inl, S inr] = R+S` is not, and tagged breaks `CylinderList`'s rows). -/
register_label_attr relator_fold

namespace Rel.Core.RelatorLaws
open Lean Meta

-- the field lemmas key on the projection `BiRelator.map`, while a goal carries the instance's head (`Rel.rprodMap`,
-- `Sum.LiftRel`) that neither simp nor gcongr unfolds back to it: so each law is stated once more at that head
/-- The law fields read, each with the attribute its instance-headed statement goes to and whether it is reversed:
    identity normalises, converse is pushed inward, order is a congruence. `map_comp` goes nowhere (no direction). -/
def laws : List (Name × Name × Bool) :=
  [(`map_id, `rel_norm, false), (`map_recip, `rel_recip, true), (`map_mono, `gcongrAttr, false)]

/-- For each law field of the instance `decl`, the theorem `decl_<field>`: the field's statement with `decl` unfolded
    and its projections reduced (so its head is the instance's own), proved by the field itself. -/
def add (decl : Name) (kind : AttributeKind) : MetaM Unit := do
  let info ← getConstInfo decl
  let inst := mkConst decl (info.levelParams.map mkLevelParam)
  let some s := (← whnf (← inferType inst)).getAppFn.constName?
    | throwError "@[relator] {decl}: its type {← inferType inst} is no structure"
  let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addDeclToUnfold decl])
  let env ← getEnv
  let fields := getStructureFieldsFlattened env s (includeSubobjectFields := false)
  unless laws.any (fields.contains ·.1) do throwError "@[relator] {decl}: {s} has none of the fields {laws.map (·.1)}"
  for (f, attr, rev) in laws do
    unless fields.contains f do continue
    let p ← mkProjection inst f
    let (ty, _) ← dsimp (← inferType p) ctx
    let (ty, val) ← forallTelescope ty fun xs b => do
      let some (_, l, r) := b.eq? | return (ty, p)
      if rev then return (← mkForallFVars xs (← mkEq r l), ← mkLambdaFVars xs (← mkEqSymm (mkAppN p xs)))
      return (ty, p)
    let n := decl.appendAfter s!"_{f}"
    addDecl <| .thmDecl { name := n, levelParams := info.levelParams, type := ty, value := val }
    if attr == `rel_recip then Attribute.add n `relator_recip mkNullNode kind
    if attr == `gcongrAttr then
      Attribute.add n attr (mkNode `gcongr #[mkAtom "gcongr", mkNullNode, mkNullNode, mkNullNode]) kind
    else
      let some ext ← getSimpExtension? attr | throwError "@[relator] {decl}: simp set {attr} is not registered"
      addSimpTheorem ext n (post := true) (inv := false) kind (prio := 1000)

initialize registerBuiltinAttribute {
  name := `relator
  descr := "state a relator instance's identity, converse and order laws at its own head, for rel_norm, rel_recip, gcongr"
  applicationTime := .afterCompilation
  add := fun decl _ kind => (add decl kind).run' }

end Rel.Core.RelatorLaws
