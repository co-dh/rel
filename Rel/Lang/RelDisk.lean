module

public import Rel.Run.Lang.Embed
public import Rel.Lang.Hom

@[expose] public section

/-! `schema% "dir"` (`doc/rel-lean-subset.zh.typ` 其它语句): `schema S from "dir"` as a Lean term, the schema of a table
    directory read at elaboration as `include_str%` reads a file. -/

namespace Rel.Lang
open Lean Elab Term Meta

/-- `schema% "dir"`: `Schema.obj [("c", K), …]` of the columns of the table directory `dir` (`Embed.diskSchema`), each
    at its object as a program writes it (`Embed.LeanOut.obj`, in the scope of `open Rel.Prog`), an atom at the object
    named by it, which the program declares before (`def f64 : Obj := .atom .f64`). Read now: the program is
    elaborated again when the data changes. -/
syntax (name := schemaDisk) "schema% " str : term

@[term_elab schemaDisk] meta def elabSchemaDisk : TermElab := fun stx _ => do
  let some f := stx[1].isStrLit? | throwErrorAt stx[1] "schema%: expected the path as a string literal"
  let (cs, ts) ← match ← (Embed.diskSchema f).toBaseIO with
    | .ok r => pure r
    | .error e => throwErrorAt stx[1] "schema% {f}: {e}"
  -- `schema S from` declared each atom's object itself (`Embed.schemaFrom`); here the program does
  for t in ts do
    let a := atomName t
    unless (← resolveGlobalName (.mkSimple a)).any (·.2.isEmpty) do
      throwErrorAt stx[1] "schema% {f}: a column is at the atom {a}, so at the object `{a}`, which is not declared; \
        declare it before: `def {a} : Obj := .atom .{a}`"
  let env ← getEnv
  let tk (s : String) := ((Parser.getTokenTable env).find? s).isSome
  let txt := s!"Rel.Lang.Schema.obj [{", ".intercalate (cs.map fun (c, o) => s!"({repr c}, {Embed.LeanOut.obj tk o})")}]"
  match Parser.runParserCategory env `term txt with
  -- the text's positions are no source positions: the term is placed at `schema%`
  | .ok t => elabTerm (t.rewriteBottomUp (·.setInfo (SourceInfo.fromRef stx))) (some (mkConst ``Rel.Obj))
  | .error e => throwErrorAt stx "schema% {f}: the schema {txt} does not parse: {e}"

end Rel.Lang
