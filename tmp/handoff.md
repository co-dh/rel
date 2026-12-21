# den-k-chess handoff

Done (sha in git log): kstar projection rule (18 -> 0), zip row to PreludeRows (10 -> 6 zip reason; 6 now list-length),
SudokuPC K0 positive form (6 -> 0), INT1 keyed spine lift port (chess family 17 -> 0; also FoldsLifted.pF, Kern68,
Wumpus.Compile pins). Full 133-module build: red 0 after re-pin (logs /data/tmp/job/den-k-chess-full1.log, full2).
Total gap names 178 -> 133 (/data/tmp/den-k-chess/full1, full2 for the three re-pinned modules).

Left for owner: Rel/Core/Fix.lean gained conv_keyOf, inter_keyOf (from INT1) with no relcore-allow.txt line;
range composed at run time does not restrict (SudokuPC rows/cols/boxes are literals).
