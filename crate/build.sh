#!/bin/sh
# Builds relk's link objects from crate/ alone.
#   build.sh OUT.o  relk's staticlib partial-linked into ONE object OUT.o with only the `qlean_*` Lean externs global,
#                   everything else local, so `libleanshared`'s and the C library's names cannot collide with relk's
#                   internals. The lakefile's `extern_lib relk` archives it as `librelk.a`.
#   build.sh syms   builds relk ALONE and diffs its staticlib's defined `qlean_*` against RELK.txt (kernels)
#                   + RELIO.txt (IO), which must be disjoint, then builds it with
#                   --no-default-features (no `ffi`) and requires zero `qlean_*` defined.
# Any failing step stops the script.
set -eu
# Two Rust objects in one link share the COMDAT signed by DW.ref.rust_eh_personality and the linker keeps one copy, which
# breaks the other's unwind references; each object renames its own signature, so no downstream Rust object has to.
eh=DW.ref.rust_eh_personality
# (the group signature and the symbol; the member sections keep their .data.DW.ref.* names, which collide with nothing)
noeh() { if { readelf -g "$1" | grep -F "[$eh]"; nm "$1" | grep -F " $eh"; } >&2; then echo "build.sh: $1 still has $eh" >&2; exit 1; fi; }
here=$(cd "$(dirname "$0")" && pwd)
# one target dir per checkout, keyed on its full path: keyed on the basename, every /data/tmp/*/wt shared one dir and
# syms read another worktree's librelk.a
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/data/tmp/relk/target$(dirname "$here")}"
cd "$here"

# frame pointers let `perf record -g` walk from a relk kernel into the Lean caller that paid for it; measured cost within
# noise (FrameQuery, MuGrow, canon microbench at 1 and 10 threads: min-of-5 wall -0.8%..+1.6%, 2026-12-13)
RUSTFLAGS="-C target-cpu=native -C force-frame-pointers=yes -D warnings" cargo build --release --lib
lib="$CARGO_TARGET_DIR/release/librelk.a"

if [ "${1:-}" = syms ]; then
    nm -g --defined-only --format=just-symbols "$lib" | grep '^qlean_' | sort -u > "$CARGO_TARGET_DIR/relk.have"
    sort -u "$here/RELK.txt" > "$CARGO_TARGET_DIR/relk.kernels"
    sort -u "$here/RELIO.txt" > "$CARGO_TARGET_DIR/relk.io"
    # a name in both files would be counted twice as "wanted" and hide that the lists overlap
    comm -12 "$CARGO_TARGET_DIR/relk.kernels" "$CARGO_TARGET_DIR/relk.io" > "$CARGO_TARGET_DIR/relk.both"
    [ ! -s "$CARGO_TARGET_DIR/relk.both" ] || { echo "build.sh syms: listed in both RELK.txt and RELIO.txt:" >&2; cat "$CARGO_TARGET_DIR/relk.both" >&2; exit 1; }
    sort -u "$CARGO_TARGET_DIR/relk.kernels" "$CARGO_TARGET_DIR/relk.io" > "$CARGO_TARGET_DIR/relk.want"
    diff "$CARGO_TARGET_DIR/relk.want" "$CARGO_TARGET_DIR/relk.have" || { echo "build.sh syms: relk's defined qlean_* differ from RELK.txt + RELIO.txt (< wanted, > defined)" >&2; exit 1; }
    echo "build.sh syms: $(wc -l < "$CARGO_TARGET_DIR/relk.have") qlean_* defined = $(wc -l < "$CARGO_TARGET_DIR/relk.kernels") in RELK.txt + $(wc -l < "$CARGO_TARGET_DIR/relk.io") in RELIO.txt, disjoint"
    sh "$here/build.sh" "$CARGO_TARGET_DIR/relk.syms.o"
    echo "build.sh syms: no $eh in the extern_lib object"
    # a crate that links beside the rel package's object (which defines every qlean_*) must define none
    # no export is a root here, so every item is dead: the default build above, with -D warnings, is the dead-code gate.
    # Every other warning (an import or variable only this configuration leaves unused) still fails here.
    RUSTFLAGS="-C target-cpu=native -C force-frame-pointers=yes -D warnings -A dead_code" cargo build --release --lib --no-default-features
    nm -g --defined-only --format=just-symbols "$lib" | { grep '^qlean_' || true; } | sort -u > "$CARGO_TARGET_DIR/relk.nofeat"
    [ ! -s "$CARGO_TARGET_DIR/relk.nofeat" ] || { echo "build.sh syms: --no-default-features still defines qlean_*:" >&2; cat "$CARGO_TARGET_DIR/relk.nofeat" >&2; exit 1; }
    echo "build.sh syms: --no-default-features defines 0 qlean_*"
    exit 0
fi

out="${1:?usage: build.sh OUT.o | syms}"
syms=$(nm -g --defined-only --format=just-symbols "$lib" | grep '^qlean_' | sed 's/^/-u /')
[ -n "$syms" ] || { echo "build.sh: no qlean_* symbol defined in $lib" >&2; exit 1; }
# shellcheck disable=SC2086 # one `-u sym` word pair per export
ld -r $syms -o "$out.r" "$lib"
objcopy --wildcard -G 'qlean_*' --redefine-sym $eh=DW.ref.relk_eh_personality "$out.r" "$out"
rm "$out.r"
noeh "$out"
