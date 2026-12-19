module public import Rel.Diag.Walk
public import Rel.Diag.Emit
public import Rel.Run.Lang.Embed public meta import Rel.Run.Lang.Expand public meta import Lean.Message public meta import Rel.Run.Lang.Elab public meta import Rel.Run.Lang.Syntax public meta import Lean.Elab.Exception public meta import Rel.Run.Lang.Tm public meta import Lean.Meta.Basic public meta import Lean.Elab.Term.TermElabM public meta import Rel.Diag.Emit public meta import Rel.Diag.Walk public meta import Lean.CoreM public meta import Rel.Diag.Panel public meta import Lean.Data.Name public meta import Lean.Log public meta import Lean.Exception public meta import Lean.Elab.Command @[expose] public section

open Lean Elab Command Rel.Lang Rel.Diag

namespace Rel.Diag

/-- A typst string literal: the only characters it escapes are `\` and `"`. -/
meta def typStr (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

/-- A step's reason as the calc line writes it: `n(args)` for a cited theorem, `≜ n` for an unfolded definition. -/
meta def Why.text : Why → String
  | .thm _ n _ [] _ => n
  | .thm _ n _ args _ => n ++ "(" ++ ", ".intercalate (args.map (·.show)) ++ ")"
  | .unfold _ n => "≜ " ++ n
  | .hyp _ n _ _ => n

/-- The panels of the calc line `e`: one, or the operands of its branching node, and the symbol between them. -/
meta def panelsOf (sc : Scope) (specs : List Once) (what : String) (e : Rel.Lang.Expr) :
    CommandElabM (String × Array Diagram) := do
  match ← liftTermElabM (walks sc specs e) with
  | .error msg => throwError "{what} `{e.show}`: {msg}"
  | .ok r => pure r

/-- The beads of `ds` that carry a mark. -/
meta def markedIn (ds : Array Diagram) : Nat := ds.foldl (fun n d => n + (d.rows.filter (·.nat.isSome)).size) 0

/-- The panels as typst: one, or the operands set side by side in a dashed box with the symbol between, its error naming
    the line. -/
meta def panelOf (what : String) (e : Rel.Lang.Expr) (sym : String) (ds : Array Diagram) : CommandElabM String := do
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
    | .«theorem» p n ps e _ eq _ _ steps _ _ => if n == tn then some (p, ps, e, eq, steps) else none
    | _ => none
  let some (p, ps, e, _, steps) := prg.findSome? pick | throwError "{prog} has no theorem {tn}"
  let some cert := thms.1.lookup p | throwError "no checks for {tn} at {p}"
  let some env := cert.env | throwError "{tn}'s checks carry no environment"
  let sc : Scope := { env, params := ps, progs := prg :: homes.map (·.2) }
  -- law `k` joins line `k` and line `k+1` (line 0 the statement's left side) and marks its η on both
  let lines := #[e] ++ steps.toArray.map (·.2.2.1)
  let laws := steps.toArray.map fun (_, _, _, why) => lawMark sc.progs why
  let draw (j : Nat) : CommandElabM String := do
    let what := if j == 0 then s!"{tn}, the statement's left side" else s!"{tn}, step {j}"
    let x := lines.getD j e
    let ms := (if j == 0 then none else (laws[j - 1]?).bind id).toList ++ ((laws[j]?).bind id).toList
    let (sym, ds) ← panelsOf { sc with marks := ms } specs what x
    panelOf what x sym ds
  let mut items := #[← draw 0]
  let mut i := 0
  for (_, eq, _, why) in steps do
    i := i + 1
    items := items.push s!"between({typStr (if eq then "=" else "⊑")}, {typStr (Why.text why)})"
    items := items.push (← draw i)
    -- a recognised law whose η is no bead of either line it joins is told, never drawn
    if let some (η, m) := (laws[i - 1]?).bind id then
      let mut n := 0
      for y in [lines.getD (i - 1) e, lines.getD i e] do
        n := n + markedIn (← panelsOf { sc with marks := [(η, m)] } specs s!"{tn}, step {i}" y).2
      if n == 0 then logInfo m!"{tn}, step {i}: the law `{Why.text why}` marks `{η.show}` {m.key}, but no bead of either line is that term"
  let body := "#set page(width: auto, height: auto, margin: 12pt)\n"
    ++ "#let sep(s) = align(horizon, text(size: 14pt, s))\n"
    ++ "#let between(s, r) = align(horizon, stack(dir: ttb, spacing: 4pt, text(size: 14pt, s), text(size: 6pt, r)))\n"
    ++ "#stack(dir: ltr, spacing: 10pt,\n" ++ ",\n".intercalate items.toList ++ ")\n"
  IO.FS.writeFile path.getString (fileHead "../" ++ body)

end Rel.Diag
