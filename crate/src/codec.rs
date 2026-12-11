#![forbid(unsafe_code)]
//! Column (a), coc.rs: the threaded passes behind the `qlean_coc_*` entries (A15) and the `qlean_alp_*` ones (A18).
//! The entries themselves unbox and allocate, and stay C (§1); each calls the pass here through its `qrs_*` shim.
use crate::c::{run_map, Runner};
use crate::coc::{lanes, Coc};
use crate::cocops::{EQ, GE, GT, LE, LT, NE};
use crate::enc;
use crate::simd::res_vcmp;
use crate::pod::{self, Elt};
use crate::QLEAN_COST_ARITH;

// ---- A15: coc.rs ----
/// coc.rs `qlean_coc_decode_{i16,i32,i64}` past the unboxing: the whole column into `out`, by blocks.
pub fn decode<T: Elt + Send>(run: Runner, c: &Coc, out: &mut [T]) {
    let unit = c.meta.blk() * size_of::<T>();
    run_map(run, pod::bytes_mut(out), c.meta.nblk, unit, QLEAN_COST_ARITH, unit, &|lo, hi, o: &mut [u8]| {
        let o = pod::cast_mut::<T>(o).expect("qlean_coc_decode: output misaligned for its element");
        enc::decode(&c.blocks(lo, hi), o)
    });
}

/// coc.rs `coc_blk_cmp`: 1 when every pair passes `x op y` for x anywhere in [ba, ma] and y anywhere in [bb, mb], 0 when
/// none does, -1 when the residuals decide. An atom on the right is `bb = mb = v`, so one rule serves it and `x op y`.
pub fn blk_cmp(op: i32, ba: i64, ma: i64, bb: i64, mb: i64) -> i32 {
    match op {
        LT => if ma < bb { 1 } else if mb <= ba { 0 } else { -1 },
        LE => if ma <= bb { 1 } else if mb < ba { 0 } else { -1 },
        GT => if mb < ba { 1 } else if ma <= bb { 0 } else { -1 },
        GE => if mb <= ba { 1 } else if ma < bb { 0 } else { -1 },
        EQ => if ma < bb || mb < ba { 0 } else if ba == ma && bb == mb { 1 } else { -1 },
        _ => if ma < bb || mb < ba { 1 } else if ba == ma && bb == mb { 0 } else { -1 },
    }
}
/// coc.rs:~885 `coc_mask_fill`: the first `nb` bits of `w` set. Only the last block can be partial, and its last word is
/// written masked so no bit past the column is set.
pub fn mask_fill(w: &mut [u64], nb: usize) {
    let full = nb >> 6;
    w[..full].fill(!0);
    if nb & 63 != 0 { w[full] = !0 >> (64 - (nb & 63)) }
}

/// coc.rs `res_expand`: the residuals of width `W` < 8, `8 / W` to a byte, one to a byte of `out`.
pub fn expand<const W: u32>(p: &[u8], nb: usize, out: &mut [u8]) {
    let w = W as usize;
    for (o, &b) in out.chunks_mut(8 / w).zip(&p[..(nb * w).div_ceil(8)]) {
        for (t, x) in o.iter_mut().enumerate() { *x = (b >> (t * w)) & ((1u16 << W) - 1) as u8 }
    }
}
/// `lo <= r <= hi`, flipped when `inv`, in the unsigned type of the residual lanes. Both bounds fit the lane.
#[inline(always)]
fn words<T: Elt, const E: usize>(p: &[u8], nb: usize, lo: u64, hi: u64, inv: bool, out: &mut [u64], read: impl Fn([u8; E]) -> T) {
    let (lo, hi) = (T::wrap(lo), T::wrap(hi));
    for (o, ch) in out.iter_mut().zip(p[..nb * E].chunks(64 * E)) {
        let mut word = 0u64;
        for (j, &lane) in ch.as_chunks::<E>().0.iter().enumerate() {
            let r = read(lane);
            word |= (((lo <= r && r <= hi) ^ inv) as u64) << j;
        }
        *o |= word;
    }
}
/// `res_mask_cmp` at the lane width `W`: a sub-byte lane spread a byte to a residual first (`scratch`), a whole one
/// tested where it lies.
#[inline(always)]
fn mask_at<const W: u32>(p: &[u8], nb: usize, lo: u64, hi: u64, inv: bool, out: &mut [u64], scratch: &mut [u8]) {
    match W {
        0 => if !inv { mask_fill(out, nb) },
        1 | 2 | 4 => { expand::<W>(p, nb, scratch); words(scratch, nb, lo, hi, inv, out, u8::from_le_bytes) }
        8 => words(p, nb, lo, hi, inv, out, u8::from_le_bytes),
        16 => words(p, nb, lo, hi, inv, out, u16::from_le_bytes),
        32 => words(p, nb, lo, hi, inv, out, u32::from_le_bytes),
        _ => words(p, nb, lo, hi, inv, out, u64::from_le_bytes),
    }
}
/// coc.rs `res_mask_cmp`: block residuals `p` at width `w` tested against an unsigned range, into the zeroed `out`. `scratch` is
/// `blk * 8` bytes the caller owns, so a kilobyte is not declared inside the loop over blocks.
pub(crate) fn res_mask_cmp(p: &[u8], nb: usize, w: u8, lo: u64, hi: u64, inv: bool, out: &mut [u64], scratch: &mut [u8]) {
    let max = ((1u128 << w) - 1) as u64;
    let hi = hi.min(max);
    if lo > hi || (lo == 0 && hi == max) {
        if (lo <= hi) ^ inv { mask_fill(out, nb) }
        return
    }
    if res_vcmp(p, w, nb, lo, hi - lo, inv, out) { return }
    if w & w.wrapping_sub(1) == 0 { return crate::by_width!(w, mask_at(p, nb, lo, hi, inv, out, scratch)) }
    // an odd width unpacked to its lane (8 bits or more) in `scratch`
    let mut w = w;
    let p = lanes(p, &mut w, nb, scratch);
    crate::by_width!(w, mask_at(p, nb, lo, hi, inv, out, &mut []))
}
/// coc.rs `coc_mask_cmp_blk`: block `b`'s first `nb` elements of `x op v` into its zeroed words `w64`. A block whose range the threshold `v` leaves is a window on the residuals: `r - lo <= hi - lo`, inverted for
/// `<>`, which is never empty there.
pub fn mask_blk(c: &Coc, b: usize, nb: usize, op: i32, v: i64, w64: &mut [u64], scratch: &mut [u8]) {
    let m = &c.meta;
    match blk_cmp(op, m.base[b], m.maxv[b], v, v) {
        1 => mask_fill(w64, nb),
        0 => {}
        _ if c.bit_blk(b).is_some_and(|p| { crate::bitblk::mask_cmp(p, nb, op, v, w64); true }) => {}
        _ => {
            let f = m.base[b];
            // `v >= f` here: below the frame every arm of `blk_cmp` answers 0 or 1
            let (t, s) = ((v as u64).wrapping_sub(f as u64), m.step);
            // a row is `f + s * r`, so `s * r < t` is `r <= (t - 1) / s`, `s * r <= t` is `r <= t / s`, `s * r > t` is
            // `r > t / s` and `s * r >= t` is `r >= ceil(t / s)`; `=` holds for no residual unless `s` divides `t`
            let (q, rem) = if s == 1 { (t, 0) } else { (t / s, t % s) };
            // Upper bounds and their complements share the same lane comparison. For strict less-than, a
            // threshold on the lattice excludes q itself. Off the lattice, equality has no matching residual.
            let (lo, hi, inv) = match op {
                LT | GE => match q.checked_sub((rem == 0) as u64) {
                    Some(hi) => (0, hi, op == GE),
                    None => { if op == GE { mask_fill(w64, nb) } return }
                },
                LE | GT => (0, q, op == GT),
                _ if rem == 0 => (q, q, op == NE),
                _ => { if op == NE { mask_fill(w64, nb) } return }
            };
            let (at, w) = (m.off[b] as usize, m.w(b));
            res_mask_cmp(&c.pack[at..at + m.blk() * w as usize / 8], nb, w, lo, hi, inv, w64, scratch);
        }
    }
}

// ---- A18: coc.rs ----




#[cfg(test)]
mod tests {
    use super::*;
    use crate::BLK;
    // `x op v` over a block of step 3 against the rows read through `get`, every op, thresholds on and between the lattice
    #[test] fn mask_blk_at_a_step_reads_base_plus_step_times_residual() {
        // every lane class (sub-byte, whole lanes 8/16/32/64, odd widths) at step 1 and off it, where the block fits i64
        let ws = [1u8, 2, 3, 4, 5, 7, 8, 9, 13, 15, 16, 17, 24, 31, 32, 33, 47, 48, 63];
        let all = ws.iter().flat_map(|&w| [(5i64, 1u64), (-40, 3), (7, 1000), (0, 2)].map(|(b, s)| (w, b, s)));
        for (w, base, step) in all.filter(|&(w, b, s)| b as i128 + s as i128 * ((1i128 << w) - 1) <= i64::MAX as i128) {
            let mut s = 0x9E37_79B9_7F4A_7C15u64;
            let res: Vec<u64> = (0..BLK).map(|_| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s & ((1u64 << w) - 1) }).collect();
            let mut pack = vec![0u8; BLK * w as usize / 8];
            // LSB-first bits at every width; the answer is checked against `get` over the same bytes
            for (i, &r) in res.iter().enumerate() { for j in 0..w as usize { pack[(i * w as usize + j) / 8] |= ((r >> j & 1) as u8) << ((i * w as usize + j) % 8) } }
            let (maxv, off, z, wd) = ([base + step as i64 * ((1i64 << w) - 1)], [0u64], [0i64], [w]);
            let meta = crate::coc::Meta { lg: crate::DEFAULT_LG, base: &[base], maxv: &maxv, off: &off, bsum: &z, width: &wd, step, n: BLK, nblk: 1, mblk: 1 };
            let c = Coc { meta, pack: &pack };
            let mut scratch = vec![0u8; BLK * 8];
            for op in [EQ, NE, LT, LE, GT, GE] {
                let mid = base + step as i64 * (1i64 << (w - 1));
                for v in (base - 2..base + step as i64 * 40).chain([maxv[0] - 1, maxv[0], maxv[0] + 1, mid - 1, mid, mid + 1]) {
                    let mut got = [0u64; BLK / 64];
                    mask_blk(&c, 0, BLK, op, v, &mut got, &mut scratch);
                    for i in 0..BLK {
                        let x = c.get(i);
                        let want = match op { EQ => x == v, NE => x != v, LT => x < v, LE => x <= v, GT => x > v, _ => x >= v };
                        assert_eq!(got[i / 64] >> (i % 64) & 1 == 1, want, "w {w} step {step} op {op} v {v} row {i}");
                    }
                }
            }
        }
    }
}
