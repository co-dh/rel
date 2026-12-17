import Rel.Diag.Walk
import Rel.Diag.Emit
import Rel.Run.Lang.Embed
import Rel.Programs.Prelude.Source

open Lean Elab Command Rel.Lang Rel.Diag

-- a remaining Rel theorem of the prelude, `pEst`, read as a diagram: the walk builds at least one bead and `panelCode` draws it
#eval show CommandElabM Unit from do
  let (prog, homes, _, _, _, thms, _, specs, _) ← Embed.reread `Rel.Programs.prelude
  let pick (d : Decl) : Option (Pos × List Param × Rel.Lang.Expr) := match d with
    | .«theorem» p n ps e _ _ _ _ _ _ _ => if n == "pEst" then some (p, ps, e) else none
    | _ => none
  let some (p, ps, e) := prog.findSome? pick | throwError "prelude has no theorem pEst"
  let some cert := thms.1.lookup p | throwError "no checks for pEst at {p}"
  let some env := cert.env | throwError "pEst's checks carry no environment"
  match ← liftTermElabM (walk { env, params := ps, progs := prog :: homes.map (·.2) } specs e) with
  | .error msg => throwError "{msg}"
  | .ok (d, _) =>
    unless d.rows.size ≥ 1 do throwError "the diagram of `{e.show}` has no row"
    match panelCode d none with
    | .error msg => throwError "{msg}"
    | .ok _ => pure ()
