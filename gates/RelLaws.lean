import Rel.Lang.RelAttr

/-! `make relcore`, first step: print every `@[rel]` name of the package (`Rel.Lang.relExt`), one per line, for
    `gates/RelCore.lean`, which elaborates a Core module again and cannot import the modules marking them. Reads
    `REL_MODS`, a file of every package module (`lake query`), imported here in one `importModules`; writes the file
    `REL_LAWS` names. -/

open Lean Rel.Lang

#eval show IO Unit from do
  let some p ← IO.getEnv "REL_MODS" | throw <| .userError "rellaws: REL_MODS is unset; run it as `make relcore`"
  let mods := ((← IO.FS.readFile p).split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty)
  if mods.isEmpty then throw <| .userError s!"rellaws: {p} (REL_MODS) lists no module"
  enableInitializersExecution
  let env ← importModules (mods.toArray.map ({ module := ·.toName })) {} (loadExts := true)
  let names := (relExt.getState env).foldl (fun a n _ => a.push n) #[]
  if names.isEmpty then throw <| .userError "rellaws: the package marks no @[rel] name: relExt not loaded"
  let some out ← IO.getEnv "REL_LAWS" | throw <| .userError "rellaws: REL_LAWS is unset; run it as `make relcore`"
  IO.FS.writeFile out ("".intercalate ((names.qsort Name.lt).map (s!"{·}\n")).toList)
  IO.println s!"rellaws: {names.size} @[rel] names into {out}"
