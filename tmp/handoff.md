# VEC-N2 handoff
Done: step 1 (8430662). Step 2 in progress: /data/tmp/vecn2/S2.lean compiles (vecMap_iff, tau_iff, setInsert_iff, zipN_iff,
setifyNLax, TSpec, transSpec, transTotal, transDen, transLax) against the worktree lib.
Left: move S2 into Laws (setify/trans lax + laxNat instances), vec up/down/moves in ListFixCalc (calc via toListNNat,
upLax, toListNConvNat), moves dom (simplicity), zip instance (fork: no Obj prodRelator section), (7.13) alpha lemma,
whiskering law in RelatorCat; step 3 CylinderList fusion calc; gates.
Errors: lean outside cap refused (leanW helper: cap env LEAN_PATH=<W lib>:<main lib> lean); beam MCP down; graph f a b is b = f a.
