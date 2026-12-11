#![forbid(unsafe_code)]
//! sort.rs: an encoded column's keys through a window of two blocks, each decoded on first touch, and the
//! column's key range from its metadata.

use crate::coc::{load_lanes, Coc};
use crate::key::{SK_C8, SK_I8, SK_F32, SK_F64, SK_I16, SK_I32, SK_I64, SK_U8};


/// `sk_dense_width` (coc.rs) in bits; C exits at the kinds with no dense width, which an encoded column never has.
pub fn dense_bits(kind: u8) -> u32 {
    match kind {
        SK_U8 | SK_C8 | SK_I8 => 8,
        SK_I16 => 16,
        SK_I32 | SK_F32 => 32,
        SK_I64 | SK_F64 => 64,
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

/// `range_foR` (sort.rs): the least and greatest key, from the bases and the maxima. A flagged block's base
/// is one below its least value (an all-null block, width 0, has base = max = 0).
pub fn range(kind: u8, c: &Coc) -> (u64, u64) {
    let (mask, flip) = (mask(kind), key_flip(kind));
    let (mut mn, mut mx) = (!0u64, 0u64);
    for (b, ..) in crate::blocks::Blocks::from(*c).walk() {
        let lo = c.meta.base[b].wrapping_add((c.meta.nul(b) && c.meta.w(b) != 0) as i64);
        mn = mn.min((lo as u64 & mask) ^ flip);
        mx = mx.max((c.meta.maxv[b] as u64 & mask) ^ flip);
    }
    (mn, mx)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn flip() {
        assert_eq!([SK_U8, SK_I8, SK_I16, SK_I32, SK_I64, SK_F32].map(key_flip), [0, 0x80, 0x8000, 0x8000_0000, 1 << 63, 0]);
    }
}
