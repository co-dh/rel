# FIXF-10-c2r handoff (WIP)

Scratch proof: `tmp/c2r-S.lean` (copy of /data/tmp/FIXF-10/c2r/S.lean). Check with
`CAP_MEM_MB=20000 /home/dh/.local/bin/cap lake -d <wt> env lean <file>` (~1 min).

Done (compiles): `Vals.rowsAt`, `Vals.rowsAt_add`; `Lang.PF.rollGo_row` cases one, const, X (both o), prod.

Left in `rollGo_row`, sum case:
- `.opt` view: final simp leaves `match scView … s with` unrewritten (dependent match); compute
  `Lang.PF.row s i` first with `simp only [Lang.PF.row]; rw [hv]` and then simp with that.
- `.gen` view: `hw` true branch needs UInt64 `w + (k - w) * 1 = k` and `k - (k - w) * 1 = w`;
  `cases ht : tag.get i` fails (generalize not type correct): use `by_cases ht : tag.get i = true`.
- band `some t` at F(B) with none at F(1): forces g = X, B = atom t, f ∈ {one, const one}; row from
  `ValsB.gather_row Bt`, owned (`wB`) when tag true, filler = none (`Opt.filler_ne`) at index k when false.
Then `Tab.rollF_row` from `Tab.rollF_unfold` (RepCata 229–279) with P = True; port to Rel/RepCata.lean
(needs `public import Rel.Lang.Laws.Lambek`).
