SET-TYPE step 2 handoff (WIP, not yet built)

Done (unbuilt): `OExp.set` (Syntax.lean; unify Tm.lean, OExp.at TmGen.lean, Elab `oty` throws on it, open/pmatch);
`elemsRow` in `prims`; `RowCode.elems`, `elemsDen := graph Subtype.val`, `rowDens` entry, `Prim.den_elemsRow` (Den.lean);
`Tab.elems` (Run/Power.lean: same columns at `[B]`, no canon); `Tab.elems_wf`, `Tab.elems_holds` (RepTabDiv.lean);
`kernRows` entry (GenK.lean); `rowOK_elems` + rowsProved + by_cases h44 (GenSound.lean).

Left: build `Rel.Lang.GenSound`; laws module (elems elems° = 𝟙, elems° elems = corefl sorted, set_ext, set_of_list,
lam elimination) importing Rel.Lang.Laws.Cylinder (`Obj.key_inj`) and Eunion (`pw_eq`, `sort_pw`); elems° run path;
surface retype (OTy.set, Λ = lam ≫ elems°) not started.
