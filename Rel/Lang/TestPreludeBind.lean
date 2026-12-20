module

public import Rel.Lang.PreludeBind
public meta import Rel.Lang.RelCompile

/-! The obligations of design step 4d enumerated from `prims`: every row whose `prelude` names a definition needs a
    binding theorem, an equation `Prim.den … = …` whose right side names a definition `d` the compiler reads as that
    row (`Compile.rowsOf d`). The pin lists the rows still without one, so it may only shrink; a row with no such
    `d` in scope is listed with its `prelude` name. -/

namespace Rel.Lang.TestPreludeBind
open Lean Elab Command

/-- Each fused row of `prims` with no binding theorem in the environment, and why. -/
meta def unbound : MetaM (List String) := do
  let env ← getEnv
  -- the definitions the compiler reads as a row (a `Row.x` word is the row itself, no definition)
  let defs := env.constants.fold (init := ([] : List (Name × String))) fun acc c ci =>
    if ci matches .defnInfo _ && !(`Rel.Prog.Row).isPrefixOf c then (Compile.rowsOf c).map (c, ·.sym) ++ acc else acc
  -- each theorem `Prim.den x … = e`: the row `x`'s symbol, read by reducing `x.sym`, and the constants `e` names;
  -- an imported theorem may be exported as an axiom (`Compile.leafLaws` reads it so too)
  let laws := env.constants.fold (init := []) fun acc c ci =>
    if wasOriginallyTheorem env c && (ci.type.getForallBody.eq?.any fun (_, l, _) => l.isAppOf ``Prim.den) then ci.type :: acc
    else acc
  let bound ← laws.filterMapM fun ty => Meta.forallTelescope ty fun _ b => do
    let some (_, l, r) := b.eq? | return none
    let some x := l.getAppArgs[0]? | return none
    let .lit (.strVal s) ← Meta.whnf (mkApp (mkConst ``Prim.sym) x) | return none
    return some (s, r.getUsedConstants)
  return prims.filterMap fun r => r.prelude.bind fun p =>
    match defs.filter (·.2 == r.sym) with
    | [] => some s!"{r.sym}: no definition in scope the compiler reads as it ({p})"
    | ds => if bound.any fun (s, cs) => s == r.sym && ds.any (cs.contains ·.1) then none else some s!"{r.sym}: no `Prim.den … = {ds.map (·.1)} …`"

/--
info: τ: no `Prim.den … = [Rel.Prelude.τ] …`
filter: no `Prim.den … = [Rel.Prelude.filter] …`
takewhile: no `Prim.den … = [Rel.Prelude.takewhile] …`
thinL: no `Prim.den … = [Rel.Prelude.thinL] …`
merge: no `Prim.den … = [Rel.Prelude.merge] …`
loop: no `Prim.den … = [Rel.Prelude.loop] …`
length: no `Prim.den … = [Rel.Prelude.length] …`
sum: no `Prim.den … = [Rel.Prelude.sum] …`
inits: no `Prim.den … = [Rel.Prelude.inits] …`
tails: no `Prim.den … = [Rel.Prelude.tails] …`
prefix: no `Prim.den … = [Rel.Prelude.prefix] …`
suffix: no `Prim.den … = [Rel.Prelude.suffix] …`
concat: no `Prim.den … = [Rel.Prelude.concat] …`
cat: no `Prim.den … = [Rel.Prelude.cat] …`
snoc: no `Prim.den … = [Rel.Prelude.snoc] …`
positions: no `Prim.den … = [Rel.Prelude.positions] …`
iasc: no `Prim.den … = [Rel.Prelude.iasc] …`
distinct: no definition in scope the compiler reads as it (Rel.Programs.FrameGroupCalc.prog.distinct)
lastBy: no definition in scope the compiler reads as it (Rel.Programs.FrameGroupCalc.prog.lastBy)
sumBy: no definition in scope the compiler reads as it (Rel.Programs.FrameGroupCalc.prog.sumBy)
groups: no definition in scope the compiler reads as it (Rel.Programs.FrameGroupCalc.prog.groups)
flat: no `Prim.den … = [Rel.Prelude.flat] …`
foldI: no `Prim.den … = [Rel.Prelude.foldI] …`
star: no `Prim.den … = [Rel.Prelude.star] …`
front: no `Prim.den … = [Rel.Prelude.front] …`
lt: no definition in scope the compiler reads as it (Rel.Prelude.prelude.lt)
le: no definition in scope the compiler reads as it (Rel.Prelude.prelude.le)
-/
#guard_msgs in
run_cmd do logInfo m!"{"\n".intercalate (← liftTermElabM unbound)}"

end Rel.Lang.TestPreludeBind
