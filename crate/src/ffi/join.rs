//! join.rs's Lean export, `Kernel.kjoin1` (Rel/Kernel/Join1.lean): `(type, foR)` key columns in, read as `kasc` reads
//! them (`ascCol`), and `none` or the two `foR` answers `join::join1` writes.
#![deny(unsafe_code)]
use crate::lean::export;
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
use {alloc::{format, string::String, vec::Vec}, crate::{join, exports::{asc::key, scatter::except},
    lean::{B, O, boxed, ctor, nat}}};

/// `kjoin1`'s body in its order of failure: each of `es` left to right, `ascCol`'s checks, its place in `es` naming
/// it; then `n > N`. `none` is `Option.none`, a scalar; `some (k, iR, iS)` constructor 1 around the triple.
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
fn kjoin1(nn: usize, n: usize, es: B) -> Result<O, String> {
    let (mut ks, mut i, mut l) = (Vec::new(), 0usize, es);
    while !l.is_scalar() {
        ks.push(key(nn, l.field(0)).map_err(|s| format!("join1: es[{i}]: {s}"))?.0);
        (i, l) = (i + 1, l.field(1));
    }
    Ok(match join::join1(crate::c::pool(), &ks, nn, n)? {
        None => boxed(0),
        Some((k, r, s)) => ctor(1, [ctor(0, [nat(k), ctor(0, [r, s], &[])], &[])], &[]),
    })
}

export! {
    /// Spec: `kjoin1 N n es` reads the `N` words of each `(type, foR)` of `es` as `kasc` does, rows `[0, n)` `R`'s and
    /// `[n, N)` `S`'s, and answers `none` where two `S` rows have one key, else `(k, iR, iS)`: the pairs of an `R` row
    /// and the `S` row (less `n`) with its key, `R`'s ascending, as `Coc.encode 8` writes them; the first column that
    /// does not read is the error, then `n > N`.
    fn qlean_k_join1(nn: usize, n: usize, es: B) -> O { except(kjoin1(nn, n, es)) }
}
