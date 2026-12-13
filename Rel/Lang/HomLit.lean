import Rel.Lang.LitDen
import Rel.Lang.PreludeBridge

/-! `ordRelPrelude`: the fused row `≤`/`<` read as the old prelude's text. Apart from `Rel.Lang.LitDen` because it
    reads `Rel.Programs.Prelude.Source` (`PreludeBridge`), which a `rel_module` may not import. -/

namespace Rel.Prog
open Rel.Lang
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
  let .app _ rhs := (ty.replace fun x => if x.isAppOfArity ``ite 5 then x.getAppArgs[b]? else none).instantiate1 U
    | throwError "ordRelPrelude: {law} at {U} states no equation"
  let pf := mkApp law U
  return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

end Rel.Prog
