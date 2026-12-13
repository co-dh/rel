#![forbid(unsafe_code)]
//! sort.rs: an encoded column's keys through a window of two blocks, each decoded on first touch, and the
//! column's key range from its metadata.

use crate::coc::{load_lanes, Coc};
use crate::key::{SK_C8, SK_I8, SK_F32, SK_F64, SK_I16, SK_I32, SK_I64, SK_U64, SK_U8};


/// `sk_dense_width` (coc.rs) in bits; C exits at the kinds with no dense width, which an encoded column never has.
pub fn dense_bits(kind: u8) -> u32 {
    match kind {
        SK_U8 | SK_C8 | SK_I8 => 8,
        SK_I16 => 16,
        SK_I32 | SK_F32 => 32,
        SK_I64 | SK_F64 | SK_U64 => 64,
        _ => panic!("qlean: element kind {kind} has no dense width (impossible: an encoded column is never a bit or key payload)"),
    }
}



/// sort.rs: the bit `keys_of` flips at `kind`'s width.
pub fn key_flip(kind: u8) -> u64 {
    match kind { SK_I8 => 0x80, SK_I16 => 0x8000, SK_I32 => 0x8000_0000, SK_I64 => 0x8000_0000_0000_0000, _ => 0 }
}

pub fn mask(kind: u8) -> u64 { let w = dense_bits(kind); if w == 64 { !0 } else { (1 << w) - 1 } }

/// `keys_blk_foR` (sort.rs): block `b`'s `k.len()` keys.
pub fn keys_blk(kind: u8, c: &Coc, b: usize, k: &mut [u64]) {
    let (mask, flip) = (mask(kind), key_flip(kind));
    let (cnt, at, mut w) = (k.len(), c.meta.off[b] as usize, c.meta.w(b));
    // an odd width is read at the next wider power-of-two lane, unpacked off the residuals, never decoded
    let mut lb = crate::pod::Scr::<u64>::new();
    let p = crate::coc::lanes(&c.pack[at..at + c.meta.blk() * w as usize / 8], &mut w, cnt, crate::pod::bytes_mut(lb.uninit(c.meta.blk())));
    let (base, step) = (c.meta.base[b] as u64, c.meta.step);
    // the decoder's bulk lane load (sub-byte lanes by byte, step 1 with no multiply), then the key bits in place
    crate::by_width!(w, load_lanes::<u64>(p, base, step, k));
    for x in k.iter_mut() { *x = *x & mask ^ flip }
}

/// Block `b`'s least and greatest word as signed metadata bounds them. A flagged block's base is one below its least
/// value (an all-null block, width 0, has base = max = 0).
pub fn ends(c: &Coc, b: usize) -> (i64, i64) {
    (c.meta.base[b].wrapping_add((c.meta.nul(b) && c.meta.w(b) != 0) as i64), c.meta.maxv[b])
}

/// Block `b`'s least and greatest key at `kind`, or None where the metadata cannot bound them: the writer's base and
/// maximum are signed, so an `SK_U64` block holding words on both sides of `2^63` has its unsigned ends elsewhere.
pub fn key_ends(kind: u8, c: &Coc, b: usize) -> Option<(u64, u64)> {
    let ((lo, hi), mask, flip) = (ends(c, b), mask(kind), key_flip(kind));
    (kind != SK_U64 || (lo < 0) == (hi < 0)).then_some(((lo as u64 & mask) ^ flip, (hi as u64 & mask) ^ flip))
}

/// `range_foR` (sort.rs): the least and greatest key, from the bases and the maxima (`key_ends`; every key of the
/// width where a block has none).
pub fn range(kind: u8, c: &Coc) -> (u64, u64) {
    let (mut mn, mut mx) = (!0u64, 0u64);
    for (b, ..) in crate::blocks::Blocks::from(*c).walk() {
        let (lo, hi) = key_ends(kind, c, b).unwrap_or((0, mask(kind)));
        (mn, mx) = (mn.min(lo), mx.max(hi));
    }
    (mn, mx)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn flip() {
        assert_eq!([SK_U8, SK_I8, SK_I16, SK_I32, SK_I64, SK_F32, SK_U64].map(key_flip), [0, 0x80, 0x8000, 0x8000_0000, 1 << 63, 0, 0]);
    }
}
