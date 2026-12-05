# RUNONLY S19 follow-up handoff (List Nat literal text)

Done (WIP, unbuilt): Gen.lean (`word`, `fits`, `words n : Nat`, `words_getElem`, `bytes`, atom/opt/optV on List Nat;
unhex machinery deleted); Expand.lean `natE` replaces `hex`/`hexE`; DfnLaw `atom_get`/`atom_zero`; RepAtomBound
`atom_get_bound`/`atom_row_mem` over `i < n.toNat` of `Gen.word`.

Left: MssFused (`bnd_size` -> `simp only [USize.toNat_ofNat']` so both sizes rewrite; `atom_bnd` h1 fits, h2 over word),
MssEst `atom_mem`, PartyCost `atom_nonneg`, PreludeTakeDrop `relVLit_den` he + pins `[0]`,`[1]`,`[18446744073709551615]`,
PreludeMerge pins, Laws/Map rows_decide; GenSoundTest; build; gates; timings.
