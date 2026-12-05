# Gates of the relk crate

Moved from qlean `rust/GATES.md` (the parts about the crate that now lives in `crate/`); paths rewritten to this repo.
This repo's own gates are the `Makefile` targets (`make check`); `make syms` is `sh crate/build.sh syms` below.
`CAP` = `/home/dh/.local/bin/cap`, `T` = a scratch directory under `/data/tmp`,
`CARGO_TARGET_DIR` defaults to `/data/tmp/relk/target/<checkout name>` in `crate/build.sh`. Never piped into `tail`,
never `|| true`.

## symbols

`crate/RELK.txt` lists the kernel `qlean_*` exports of this crate and `crate/RELIO.txt` the IO ones (no copy anywhere
else). `sh crate/build.sh syms` builds the crate alone and requires its defined `qlean_*` to equal the union of the two
files exactly (an extra name and a missing name both fail, exit 1), the two files to be disjoint (a name in both fails,
naming it), that the extern_lib object has no `DW.ref.rust_eh_personality`, and that `--no-default-features` defines no
`qlean_*`.

## unsafe

```
grep -L 'forbid(unsafe_code)\|deny(unsafe_code)' crate/src/*.rs      # relk: c ffi lean lib os pod pool rt simd
grep -l 'allow(unsafe_code)' crate/src/*.rs crate/src/ffi/*.rs       # crate/src/lean.rs only
grep -cw unsafe crate/src/ffi/*.rs                                   # 0 for every file (`unsafe_code` is not the word)
```

## G1R — golden metadata at the 24-byte trailer

`crate/testdata/alp.bin` keeps the C encoder's old trailer: the stream's records are parsed only by
`alp::tests::differential`, so the 24-byte trailer insertion is done there by `old_trailer` while it reads each metadata
blob (regenerating the file means a second copy of that parser). The `testdata/col{1,2,4,8}.meta` goldens are qlean's.
