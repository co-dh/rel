import Rel.Diag.Walk
import Rel.Diag.Emit
import Rel.Run.Lang.Embed

open Lean Elab Command Rel.Lang Rel.Diag

namespace Rel.Diag

/-- A typst string literal: the only characters it escapes are `\` and `"`. -/
def typStr (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- A step's reason as the calc line writes it: `n(args)` for a cited theorem, `≜ n` for an unfolded definition. -/
def Why.text : Why → String
  | .thm _ n _ [] => n
  | .thm _ n _ args => n ++ "(" ++ ", ".intercalate (args.map (·.show)) ++ ")"
  | .unfold _ n => "≜ " ++ n

/-- The panels of the calc line `e`: one, or the operands of its branching node set side by side in a dashed box with the
    symbol between, its error naming the line. -/
def panelOf (sc : Scope) (specs : List Once) (what : String) (e : Rel.Lang.Expr) : CommandElabM String := do
  match ← liftTermElabM (walks sc specs e) with
  | .error msg => throwError "{what} `{e.show}`: {msg}"
  | .ok (sym, ds) =>
    let cs ← ds.mapM fun d => match panelCode d none with
      | .error msg => throwError "{what} `{e.show}`: {msg}"
      | .ok c => pure c
    if sym.isEmpty then pure (cs.getD 0 "") else
      pure ("box(stroke: (dash: \"dashed\", paint: gray), inset: 4pt, stack(dir: ltr, spacing: 8pt,\n"
        ++ (",\nsep(" ++ typStr sym ++ "),\n").intercalate cs.toList ++ "))")

/-- `#rel_diagram C to "path"`: the theorem constant `C` (`<program>.<theorem>`) drawn as one panel per calc line, the
    relation symbol and the reason between two panels, written as one typst file. -/
elab "#rel_diagram " c:ident " to " path:str : command => do
  let full := c.getId
  let prog := full.getPrefix
  let tn := full.getString!
  let (prg, homes, _, _, _, thms, _, specs, _) ← Embed.reread prog
  let pick (d : Decl) := match d with
    | .«theorem» p n ps e _ eq _ _ steps _ => if n == tn then some (p, ps, e, eq, steps) else none
    | _ => none
  let some (p, ps, e, _, steps) := prg.findSome? pick | throwError "{prog} has no theorem {tn}"
  let some cert := thms.1.lookup p | throwError "no checks for {tn} at {p}"
  let some env := cert.env | throwError "{tn}'s checks carry no environment"
  let sc : Scope := { env, params := ps, progs := prg :: homes.map (·.2) }
  let first ← panelOf sc specs s!"{tn}, the statement's left side" e
  let mut items := #[first]
  let mut i := 0
  for (_, eq, x, why) in steps do
    i := i + 1
    items := items.push s!"between({typStr (if eq then "=" else "⊑")}, {typStr (Why.text why)})"
    items := items.push (← panelOf sc specs s!"{tn}, step {i}" x)
  let body := "#set page(width: auto, height: auto, margin: 12pt)\n"
    ++ "#let sep(s) = align(horizon, text(size: 14pt, s))\n"
    ++ "#let between(s, r) = align(horizon, stack(dir: ttb, spacing: 4pt, text(size: 14pt, s), text(size: 6pt, r)))\n"
    ++ "#stack(dir: ltr, spacing: 10pt,\n" ++ ",\n".intercalate items.toList ++ ")\n"
  IO.FS.writeFile path.getString (fileHead "../" ++ body)

end Rel.Diag
