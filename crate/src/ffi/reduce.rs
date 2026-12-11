//! reduce.rs's Lean exports: the reductions over a byte payload, whole, grouped (by id or by segment) and per bit row.
//! Each unboxes its arguments, allocates the answer and makes one call into `reduce.rs`, which owns the loops and the
//! split over the pool (`c::pool()`). Lean passes `Int64` as C's `uint64_t` and `Bool` as `uint8_t`.
#![deny(unsafe_code)]
use crate::lean::export;
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
use {crate::lean::{B, O}, crate::{c, reduce}, alloc::{format, string::String},
     crate::{exports::scatter::{blocks_view, except, for_view}, ffi::Sink}};



/// `Kernel.kbitrows` (Rel/Kernel/BitRows.lean): its size check and the three layouts in the model's order, then
/// `reduce::bit_rows` over `m`'s bitmap (`col_bits`), answered as `Sink::bools` writes a `u1` column
/// (`Coc.encodeAt lgEnc 1 _ false`).
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
#[allow(clippy::too_many_arguments)]
fn bitrows(all: bool, w: usize, na: usize, ni: usize, g: usize, ends: B, idx: B, m: B) -> Result<O, String> {
    let (Some(nm), Some(no)) = (na.checked_mul(w).filter(|&x| x < 1 << 32), g.checked_mul(w).filter(|&x| x < 1 << 32)) else {
        return Err(format!("bitrows: {na} or {g} rows of {w} bits reach 2^32"))
    };
    let es = blocks_view("bitrows: ends", g, ends)?;
    let is = blocks_view("bitrows: idx", ni, idx)?;
    let c = for_view("bitrows: m", nm, m)?;
    let out = reduce::bit_rows(c::pool(), all, w, na, &es, &is, &reduce::col_bits(&c, nm))?;
    Sink::new(no, 1)?.enc().bools(crate::QLEAN_COST_COPY, &|lo, hi, o| {
        o[..(hi - lo).div_ceil(8)].copy_from_slice(&out[lo / 8..hi.div_ceil(8)])
    })
}

export! {



    /// Spec: `kbitrows all w na ni g ends idx m` (Rel/Kernel/BitRows.lean): bit `r·w + j` of the `g·w`-bit `u1` answer
    /// is the `|` (`&` under `all`) of bit `idx[k]·w + j` of `m` over `k` in `[ends[r-1], ends[r])`, or the model's error.
    fn qlean_k_bitrows(all: u8, w: usize, na: usize, ni: usize, g: usize, ends: B, idx: B, m: B) -> O {
        except(bitrows(all != 0, w, na, ni, g, ends, idx, m))
    }



}
