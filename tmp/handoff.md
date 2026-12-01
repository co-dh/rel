# SET-TYPE handoff (agent a61e5a9ca260d8f3f)

Step 1 (`Obj.set` with every match arm) is half done; nothing past it is started.

Green: `Rel.Run.Core` and all of RelRun, `Rel.ObjOrder`, `Rel.Lang.Den`, `Rel.Run.Lang.Tm`, `Rel.Run.Lang.Syntax`.
- Core: `Obj.set`, `atomKey`/`atomKeyAt`, `KT`, `ordVia`, `Obj.ElK`/`Lang.PF.ShK`, `Obj.El` (+ `.set`),
  `Obj.key`/`Lang.PF.shKey`/`Obj.lt` (moved from ObjOrder), `setK`, `Obj.bridge`/`Lang.PF.shBridge`,
  `Obj.ordVia_iff`, `Obj.set_pw`, `Obj.setOf`, `Obj.set_sorted`, `Obj.setRd`; `.set` arms in `dflt`, `ValsB`,
  `ValsB.row` (`Obj.setRd b (sliceRows …)`), `ValsB.rowsImpl`, `ValsB.rowsImpl_eq`.
- Run path: Gather, Tree, Asc, Canon, Cols, Struct, Table, Pack, SetOps, Syntax (`Obj.decEq`), Elab, Expand, Plan, EmitC.
- `Obj.key_prefix` (ObjOrder) and `Obj.key_inj` (Laws/Cylinder, not yet built) have their `.set` case.

Red: `Rel/RepCanon.lean` "Missing cases: (Obj.set _)" at 481, 567, 623, 668, 955, 1530, 1748, 1884. Then the
importers of RepCanon (index `uses Rel.Obj.fix` lists them). Build:
`CAP_JOB=settype2 CAP_MEM_MB=20000 cap lake -d <wt> build Rel.RepCanon` then the modules after it.
