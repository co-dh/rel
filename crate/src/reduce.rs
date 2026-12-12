#![forbid(unsafe_code)]
//! Column (a), reduce.rs: whole-vector reductions of a byte payload (A12; the byte sum is `simd::u8_sum`) and the
//! segmented reductions and bit-row folds (A13).
use alloc::vec::Vec;
use alloc::vec;
use crate::c::{run_map, Runner};
use crate::blocks::{Blocks, Src};
use crate::res::res_get;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use alloc::{format, string::String};

// ---- A12: reduce.rs ----




// ---- A13: reduce.rs ----
/// The first `n` elements of the `u1` `foR` column `c` as one bitmap, LSB first, bit `i` bit 0 of element `i`, then
/// `PAD` zero bytes, so a 64-bit read from any bit below `n` stays inside (`load64`): a block is its width-1 residuals
/// copied (complemented under an odd base), a constant at width 0, bit 0 of each residual read in place at any other
/// width. No element is widened to a word (`kbitrows`).
pub fn col_bits(c: &crate::coc::Coc, n: usize) -> Vec<u8> {
    let (lg, blk) = (c.meta.lg, c.meta.blk());
    let mut out = vec![0u8; n.div_ceil(8) + PAD];
    for b in 0..n.div_ceil(blk) {
        let (lo, nb) = (b << lg, (n - (b << lg)).min(blk));
        let o = &mut out[lo / 8..(lo + nb).div_ceil(8)];
        let (w, f) = (c.meta.w(b) as usize, (c.meta.base[b] & 1) as u8);
        let at = c.meta.off[b] as usize;
        let p = &c.pack[at..at + blk * w / 8];
        match w {
            0 => o.fill(0u8.wrapping_sub(f)),
            1 => for (x, &y) in o.iter_mut().zip(p) { *x = y ^ 0u8.wrapping_sub(f) },
            _ => for k in 0..nb { o[k / 8] |= (((p[k * w / 8] >> (k * w % 8)) & 1) ^ f) << (k % 8) },
        }
    }
    out
}
/// The zero bytes `col_bits` puts past its bits: a read of 9 bytes from the byte of any bit below `n`.
const PAD: usize = 9;
/// 64 bits of the bitmap `m` from bit `bit`, whose byte and the 8 after it lie in `m` (`col_bits`' padding).
fn load64(m: &[u8], bit: usize) -> u64 {
    let (b, s) = (bit >> 3, bit & 7);
    let lo = u64::from_le_bytes(m[b..b + 8].try_into().expect("load64: an 8-byte slice"));
    if s == 0 { lo } else { (lo >> s) | ((m[b + 8] as u64) << (64 - s)) }
}

/// A block source read at ascending elements, one decoded block at a time: the walk `bit_rows` makes over `ends` and
/// `idx`, which never holds more of either than one block.
struct Seq<'s, 'a> { src: &'s Blocks<'a>, b: usize, buf: Vec<i64> }
impl<'s, 'a> Seq<'s, 'a> {
    fn new(src: &'s Blocks<'a>) -> Self { Seq { src, b: usize::MAX, buf: vec![0; src.blk()] } }
    fn get(&mut self, k: usize) -> i64 {
        let b = k >> self.src.lg();
        if b != self.b { let nb = self.src.span(b).1; self.src.load(b, nb, &mut self.buf[..nb]); self.b = b }
        self.buf[k - (b << self.src.lg())]
    }
    /// Elements `k ..` up to `end` or the end of `k`'s block, whichever is first.
    fn rest(&mut self, k: usize, end: usize) -> &[i64] {
        self.get(k);
        let at = k - (self.b << self.src.lg());
        &self.buf[at..at + (end - k).min(self.src.span(self.b).1 - at)]
    }
}
/// The AND (`all`) or OR of bits `k0 .. k1` of the bitmap `m`, a word at a time.
fn span(m: &[u8], k0: usize, k1: usize, all: bool) -> bool {
    let mut p = k0;
    while p < k1 {
        let (c, x) = ((k1 - p).min(64), load64(m, p));
        let mask = ((1u128 << c) - 1) as u64;
        if all { if x & mask != mask { return false } } else if x & mask != 0 { return true }
        p += c;
    }
    all
}

/// The low `run` bits of every `period` bits of a word; `run < 64`, both powers of two.
const fn every(run: u32, period: u32) -> u64 {
    let (mut m, mut p) = ((1u64 << run) - 1, period);
    while p < 64 { m |= m << p; p *= 2 }
    m
}
/// The OR of each `K`-bit field of `x`, field `f` at bit `f` of the answer; `K` a power of two, at most 64.
fn or_fields<const K: u32>(mut x: u64) -> u64 {
    if K == 1 { return x }
    let mut t = 1;
    while t < K { x |= x >> t; t *= 2 }
    x &= every(1, K);
    // close the gaps: runs of `run` answer bits every `run * K` pair up
    let mut run = 1;
    while run * K < 64 { x = (x | (x >> (run * (K - 1)))) & every(2 * run, 2 * run * K); run *= 2 }
    x
}
/// The answers of `n` segments of `K` bits each, from bit `s` of `m`, 64 to a word of `o`: `K` input words make one,
/// AND as the complement of the OR of the complements.
fn fixed<const K: u32>(m: &[u8], s: usize, n: usize, all: bool, o: &mut [u8]) {
    let (k, flip) = (K as usize, 0u64.wrapping_sub(all as u64));
    for (j, o) in o[..n.div_ceil(64) * 8].chunks_exact_mut(8).enumerate() {
        let (c, at) = ((n - 64 * j).min(64), s + 64 * j * k);
        let v = (0..(c * k).div_ceil(64)).fold(0, |v, i| v | or_fields::<K>(load64(m, at + 64 * i) ^ flip) << (i as u32 * (64 / K)));
        o.copy_from_slice(&((v ^ flip) & (!0u64 >> (64 - c))).to_le_bytes());
    }
}
/// `ends` block `b` as `(first, k)`, its element `i` being `first + i * k` (the caller rules out wrapping) with `k` a
/// power of two at most 64 (`fixed`'s fields): proven by its packed residuals equalling those of `0, d, 2d, …`, built in
/// `pat` once per `(w, d)`. `None` for any other block, which the caller decodes.
fn fixed_len(ends: &Blocks, b: usize, pat: &mut (usize, u64, Vec<u8>)) -> Option<(u64, u32)> {
    let (lo, nb) = ends.span(b);
    let c = match ends.src { Src::For(c) => c, Src::Pos => return Some((lo as u64, 1)), Src::Dense(_) => return None };
    let w = c.meta.w(b) as usize;
    if nb < 2 || !(1..=64).contains(&w) { return None }
    let (at, len) = (c.meta.off[b] as usize, c.meta.blk() * w / 8);
    let p = &c.pack[at..at + len];
    let res = |i| res_get(p, w as u8, i);
    let d = res(1);
    let k = c.meta.step.checked_mul(d).filter(|&k| k.is_power_of_two() && k <= 64)?;
    // the two ends first, so that an irregular block builds and compares nothing
    if res(0) != 0 || res(nb - 1) != d * (nb - 1) as u64 { return None }
    if (pat.0, pat.1) != (w, d) {
        (pat.0, pat.1) = (w, d);
        pat.2.clear();
        pat.2.resize(len, 0);
        for i in 0..c.meta.blk() { store(&mut pat.2, i * w, (i as u64 * d) & (!0u64 >> (64 - w)), w as u32) }
    }
    let (whole, rest) = (nb * w / 8, nb * w % 8);
    let same = p[..whole] == pat.2[..whole] && (rest == 0 || (p[whole] ^ pat.2[whole]) & ((1 << rest) - 1) == 0);
    same.then_some((c.meta.base[b] as u64, k as u32))
}

/// The end before segment `r`, `0` before the first; `ends` is `foR` or `pos` (`fixed_len`).
fn before(ends: &Blocks, r: usize) -> u64 {
    match (r, ends.src) { (0, _) => 0, (r, Src::For(c)) => c.get(r - 1) as u64, (r, _) => r as u64 - 1 }
}
/// The one length of every segment of `ends` block `b`, if `fixed_len` proves the block, its first segment is that long
/// too and its last ends by `ni` — so no segment of it is in error.
fn fixed_block(ends: &Blocks, pat: &mut (usize, u64, Vec<u8>), b: usize, ni: usize) -> Option<u32> {
    let (first, k) = fixed_len(ends, b, pat)?;
    let (lo, n) = ends.span(b);
    // the end before the block, unchecked here (its own block proves it), hence the `u128`
    let (s, k1) = (before(ends, lo) as u128, k as u128);
    (first as u128 == s + k1 && s + n as u128 * k1 <= ni as u128).then_some(k)
}

/// The first element of `idx` not below `na` (as a word), with its row: a block whose metadata bounds it below `na`
/// (`Blocks::bounds`) is passed unread, and only a block the metadata cannot clear is decoded, to find the row.
fn idx_over(idx: &Blocks, na: usize) -> Option<(usize, u64)> {
    let mut buf = Vec::new();
    for (b, lo, nb) in idx.walk() {
        if idx.bounds(b).is_some_and(|(l, h)| l.max(h) < na as u64) { continue }
        buf.resize(nb, 0i64);
        idx.load(b, nb, &mut buf);
        if let Some(j) = buf.iter().position(|&i| i as u64 >= na as u64) { return Some((lo + j, buf[j] as u64)) }
    }
    None
}

/// `bit_rows` over positions at `w = 1` when every `ends` block is proven (`fixed_block`) to cut segments of one length:
/// no block is decoded, the answers come from whole words of `m` (`fixed`). All blocks are proven before any answer is
/// written, so `None`, for any block not proven, has cost the comparisons alone.
#[inline(never)]
fn bit_rows_fixed(run: Runner, all: bool, ends: &Blocks, ni: usize, m: &[u8]) -> Option<Vec<u8>> {
    let (g, units) = (ends.n, ends.n.div_ceil(64));
    let (mut ks, miss) = (vec![0u8; ends.nblk()], AtomicBool::new(false));
    run_map(run, &mut ks, ends.nblk(), 1, crate::QLEAN_COST_MATH, 8 * ends.blk(), &|lo: usize, hi: usize, ks: &mut [u8]| {
        let mut pat = (0, 0, Vec::new());
        for (b, x) in (lo..hi).zip(ks) {
            if miss.load(Relaxed) { return }
            match fixed_block(ends, &mut pat, b, ni) { Some(k) => *x = k as u8, None => miss.store(true, Relaxed) }
        }
    });
    if miss.into_inner() { return None }
    let mut out = vec![0u8; units * 8];
    run_map(run, &mut out, units, 8, crate::QLEAN_COST_MATH, 8 * 64, &|lo: usize, hi: usize, o: &mut [u8]| {
        let (end, mut r) = ((hi * 64).min(g), lo * 64);
        while r < end {
            // a block holds a multiple of 64 segments, so `r` starts a unit
            let (b, next) = (r >> ends.lg(), (((r >> ends.lg()) + 1) << ends.lg()).min(end));
            let (s, n, o) = (before(ends, r) as usize, next - r, &mut o[r / 8 - lo * 8..]);
            match ks[b] {
                1 => fixed::<1>(m, s, n, all, o), 2 => fixed::<2>(m, s, n, all, o), 4 => fixed::<4>(m, s, n, all, o),
                8 => fixed::<8>(m, s, n, all, o), 16 => fixed::<16>(m, s, n, all, o), 32 => fixed::<32>(m, s, n, all, o),
                _ => fixed::<64>(m, s, n, all, o),
            }
            r = next;
        }
    });
    out.truncate(g.div_ceil(8));
    Some(out)
}

/// `kbitrows` past its layout checks (`bitRowsOf`, Rel/Kernel/BitRows.lean) on `ends` (`g` segment ends), `idx` (`ni`
/// row numbers) and `m`, the `na * w`-bit matrix as `col_bits` reads it: the first segment out of order, then the first
/// row number `>= na`, is the error; else the `g * w` answer bits, bit `r * w + j` the AND (`all`) or OR of bit
/// `idx[k] * w + j` over `k` in segment `r`. Neither source is decoded whole: `idx` is checked on its blocks' metadata
/// (`idx_over`), and `ends` and `idx` are read a block at a time (`Seq`) by the segments that need their values, the
/// segment check fused into that one pass. Threaded over runs of 64 segments, each owning `8 * w` answer bytes.
/// Owner approval S (PLAN 6.10): one block decoded into an L1 scratch (`BLK` words, 8 KiB) counts as computing on the
/// block, so `Seq`'s per-block decode of `ends` and `idx` is per-block work, never a whole decoded column.
pub fn bit_rows(run: Runner, all: bool, w: usize, na: usize, ends: &Blocks, idx: &Blocks, m: &[u8]) -> Result<Vec<u8>, String> {
    if w == 1 && matches!(idx.src, Src::Pos) && idx_over(idx, na).is_none()
        && let Some(out) = bit_rows_fixed(run, all, ends, idx.n, m) { return Ok(out) }
    bit_rows_decoded(run, all, w, na, ends, idx, m)
}

/// `bit_rows` on any input; its own function so that `bit_rows_fixed` leaves this loop's code generation alone.
#[inline(never)]
fn bit_rows_decoded(run: Runner, all: bool, w: usize, na: usize, ends: &Blocks, idx: &Blocks, m: &[u8]) -> Result<Vec<u8>, String> {
    let (g, ni) = (ends.n, idx.n);
    let over = idx_over(idx, na);
    let (nw, units, pos) = (w.div_ceil(64), g.div_ceil(64), matches!(idx.src, Src::Pos));
    let bad = AtomicUsize::new(usize::MAX);
    let f = |lo: usize, hi: usize, o: &mut [u8]| {
        let (mut es, mut is, mut acc) = (Seq::new(ends), (!pos).then(|| Seq::new(idx)), vec![0u64; nw]);
        let mut s = if lo == 0 { 0 } else { es.get(lo * 64 - 1) as u64 };
        let (end, mut r, mut word) = ((hi * 64).min(g), lo * 64, 0u64);
        while r < end {
            let run = es.rest(r, end);
            for (j, &e) in run.iter().enumerate() {
                let (e, r) = (e as u64, r + j);
                // the first bad segment of this run is the least of it: record it and stop
                if !(s <= e && e <= ni as u64) { bad.fetch_min(r, Relaxed); return }
                // no answer is read once a row number fails, so none is computed
                if over.is_some() || w == 0 { s = e; continue }
                let (k0, k1, at) = (s as usize, e as usize, (r - lo * 64) * w);
                if pos && w == 1 {
                    // the rows are bits `k0 .. k1` of `m` itself: one masked word for a segment of at most 64, its answer
                    // gathered into a word of 64 segments
                    let c = k1 - k0;
                    let v = if c <= 64 {
                        let mask = ((1u128 << c) - 1) as u64;
                        let x = load64(m, k0) & mask;
                        if all { x == mask } else { x != 0 }
                    } else { span(m, k0, k1, all) };
                    word |= (v as u64) << (at & 63);
                    if at & 63 == 63 || r + 1 == end { o[(at >> 6) * 8..(at >> 6) * 8 + 8].copy_from_slice(&word.to_le_bytes()); word = 0 }
                } else {
                    acc.fill(if all { !0 } else { 0 });
                    for k in k0..k1 {
                        let i = is.as_mut().map_or(k, |q| q.get(k) as usize);
                        // `idx_over` trusts the writer's `maxv`: a row it let past `na` reads zeros, as past `m` it does
                        if i >= na { if all { acc.fill(0) } continue }
                        for (t, a) in acc.iter_mut().enumerate() {
                            let v = load64(m, i * w + 64 * t);
                            if all { *a &= v } else { *a |= v }
                        }
                    }
                    for (t, &a) in acc.iter().enumerate() {
                        let nbits = (w - 64 * t).min(64) as u32;
                        let v = if nbits == 64 { a } else { a & ((1u64 << nbits) - 1) };
                        if v != 0 { store(o, at + 64 * t, v, nbits) }
                    }
                }
                s = e;
            }
            r += run.len();
        }
    };
    let mut out = vec![0u8; units * 8 * w];
    run_map(run, &mut out, units, 8 * w, crate::QLEAN_COST_MATH, 8 * nw * 64, &f);
    let r = bad.into_inner();
    if r != usize::MAX {
        let mut es = Seq::new(ends);
        let (lo, hi) = (if r == 0 { 0 } else { es.get(r - 1) as u64 }, es.get(r) as u64);
        return Err(format!("bitrows: segment {r} ends at {hi}, not in [{lo}, {ni}]"))
    }
    if let Some((k, i)) = over { return Err(format!("bitrows: idx {i} at row {k} is not below na = {na}")) }
    out.truncate((g * w).div_ceil(8));
    Ok(out)
}
/// The low `nbits` of `v` at bit `bit` of `o`.
fn store(o: &mut [u8], bit: usize, v: u64, nbits: u32) {
    let (b, s) = (bit >> 3, (bit & 7) as u32);
    let x = (v as u128) << s;
    for t in 0..(s + nbits).div_ceil(8) as usize { o[b + t] |= (x >> (8 * t)) as u8 }
}

// ---- K1: reduce.rs, the grouped fold ----











// reduce.rs `GC_*`: the cell kinds of `groupCells`.
// kind 0 (wrap) is every kind the arms below do not name



// q reduces floats in lanes and the lane count shows up in the answer: eight double lanes and sixteen float lanes,
// the tail folded in AFTER the lanes, and no split below two full groups (`sum (1e16),(k#1f),-1e16` is the strict left
// fold's 0f through n = 15 and lane-split from n = 16). The lane count is part of the specification (`Coc.Over.lanes`,
// `overFold`). A NaN is q's null and contributes nothing. Every add is a plain `+`, no FMA, so the association order
// written here is the one that runs.







/// The float verb table of `qlean_over_groups_float` and `qlean_over_segments_float`: one left fold from 0, 1, `inf`,
/// `-inf` at accumulator type `A`, the element widened to `A` first (a `real` fold in `double` widens each element).
#[macro_export]
macro_rules! of_verbs {
    ($op:expr, $go:ident) => { match $op {
        1 => $go!(A::ONE, |a: A, v: A| a * v),
        2 => $go!(A::HI, |a: A, v: A| if v < a { v } else { a }),
        3 => $go!(A::LO, |a: A, v: A| if v > a { v } else { a }),
        _ => $go!(A::ZERO, |a: A, v: A| a + v),
    } };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{coc, ffi::Sink, pod};

    // HEAD's `kbitrows` past its layout checks, kept as the oracle: `ends` and `idx` decoded whole, the checks over the
    // words, then the per-segment loop over `offs`
    mod head {
        use alloc::{vec, vec::Vec};
        use crate::c::{run_map, Runner};
        /// reduce.rs `seg_at`: segment `k`'s start (`o` the `n` starts; `k == n` answers the end).
        pub fn seg_at(o: &[i64], n: usize, k: usize) -> usize {
            let x = o[k];
            if x < 0 { 0 } else if x as u64 > n as u64 { n } else { x as usize }
        }



        /// reduce.rs `br_load`: 64 bits of the bit matrix `m` (`nb` bytes) from bit `bit`.
        pub fn br_load(m: &[u8], bit: usize) -> u64 {
            let (b, s) = (bit >> 3, bit & 7);
            let mut x = [0u8; 8];
            let t = m.get(b..).unwrap_or(&[]);
            let t = &t[..t.len().min(8)];
            x[..t.len()].copy_from_slice(t);
            let lo = u64::from_le_bytes(x);
            if s == 0 { return lo }
            let hi = if b + 8 < m.len() { m[b + 8] as u64 } else { 0 };
            (lo >> s) | (hi << (64 - s))
        }
        /// reduce.rs `br_store`: the low `nbits` of `v` at bit `bit`.
        pub fn br_store(o: &mut [u8], bit: usize, v: u64, nbits: u32) {
            let (b, s) = (bit >> 3, (bit & 7) as u32);
            let x = (v as u128) << s;
            for t in 0..(s + nbits).div_ceil(8) as usize { o[b + t] |= (x >> (8 * t)) as u8 }
        }
        /// The first `n` elements of the `u1` `foR` column `c` as one bitmap, LSB first, bit `i` bit 0 of element `i`: a block
        /// is its width-1 residuals copied (complemented under an odd base), a constant at width 0, bit 0 of each residual
        /// read in place at any other width. No element is widened to a word (`kbitrows`).
        pub fn col_bits(c: &crate::coc::Coc, n: usize) -> Vec<u8> {
            let (lg, blk) = (c.meta.lg, c.meta.blk());
            let mut out = vec![0u8; n.div_ceil(8)];
            for b in 0..n.div_ceil(blk) {
                let (lo, nb) = (b << lg, (n - (b << lg)).min(blk));
                let o = &mut out[lo / 8..(lo + nb).div_ceil(8)];
                let (w, f) = (c.meta.w(b) as usize, (c.meta.base[b] & 1) as u8);
                let at = c.meta.off[b] as usize;
                let p = &c.pack[at..at + blk * w / 8];
                match w {
                    0 => o.fill(0u8.wrapping_sub(f)),
                    1 => for (x, &y) in o.iter_mut().zip(p) { *x = y ^ 0u8.wrapping_sub(f) },
                    _ => for k in 0..nb { o[k / 8] |= (((p[k * w / 8] >> (k * w % 8)) & 1) ^ f) << (k % 8) },
                }
            }
            out
        }

        /// `qlean_k_bitrows` past its checks: per row of `w` bits, the AND (`all`) or OR of the rows
        /// `idx[offs[g] .. offs[g + 1]]` of `m`, into `out`; threaded (`bit_rows_pass`).
        pub fn bit_rows(run: Runner, all: bool, w: usize, offs: &[i64], idx: &[i64], m: &[u8], out: &mut [u8]) {
            let ng = offs.len().saturating_sub(1);
            let bytes = (ng * w).div_ceil(8);
            if bytes == 0 { return }
            let (nw, rows, ni) = (w.div_ceil(64), m.len() * 8 / w, idx.len());
            // a block is 64 rows, so it starts on a byte and owns `8 * w` bytes; the last is padded, then cut to `bytes`
            let blocks = ng.div_ceil(64);
            let f = |lo: usize, hi: usize, o: &mut [u8]| {
                let mut acc = vec![0u64; nw];
                for g in lo * 64..(hi * 64).min(ng) {
                    acc.fill(if all { !0 } else { 0 });
                    for k in seg_at(offs, ni, g)..seg_at(offs, ni, g + 1) {
                        let r = idx[k].max(0) as usize;
                        // a row wholly past `m` reads zeros: nothing for `|`, everything cleared for `&`
                        if r > rows { if all { acc.fill(0) } continue }
                        for (t, a) in acc.iter_mut().enumerate() {
                            let v = br_load(m, r * w + 64 * t);
                            if all { *a &= v } else { *a |= v }
                        }
                    }
                    for (t, &a) in acc.iter().enumerate() {
                        let nbits = (w - 64 * t).min(64) as u32;
                        let v = if nbits == 64 { a } else { a & ((1u64 << nbits) - 1) };
                        if v != 0 { br_store(o, (g - lo * 64) * w + 64 * t, v, nbits) }
                    }
                }
            };
            let mut buf = vec![0u8; blocks * 8 * w];
            run_map(run, &mut buf, blocks, 8 * w, crate::QLEAN_COST_MATH, 8 * nw * 64, &f);
            out[..bytes].copy_from_slice(&buf[..bytes]);
        }


    }
    fn head(all: bool, w: usize, na: usize, ends: &Blocks, idx: &Blocks, c: &coc::Coc, nm: usize) -> Result<Vec<u8>, String> {
        let words = |b: &Blocks| { let mut v = vec![0i64; b.n]; for (k, lo, nb) in b.walk() { b.load(k, nb, &mut v[lo..lo + nb]) } v };
        let (es, is, ni, g) = (words(ends), words(idx), idx.n, ends.n);
        for r in 0..g {
            let (lo, hi) = (if r == 0 { 0 } else { es[r - 1] as u64 }, es[r] as u64);
            if !(lo <= hi && hi <= ni as u64) { return Err(format!("bitrows: segment {r} ends at {hi}, not in [{lo}, {ni}]")) }
        }
        if let Some((k, &i)) = is.iter().enumerate().find(|&(_, &i)| i as u64 >= na as u64) {
            return Err(format!("bitrows: idx {} at row {k} is not below na = {na}", i as u64))
        }
        let offs: Vec<i64> = core::iter::once(0).chain(es.iter().copied()).collect();
        let mut out = vec![0u8; (g * w).div_ceil(8)];
        head::bit_rows(crate::c::qlean_run_c, all, w, &offs, &is, &head::col_bits(c, nm), &mut out);
        Ok(out)
    }

    struct Rng(u64);
    impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn below(&mut self, n: usize) -> usize { if n == 0 { 0 } else { (self.next() % n as u64) as usize } } }

    /// `ws` as a `foR` column's `(meta, pack)`, at `step`, the rows set in `nul` null
    fn enc(ws: &[i64], step: u64, nul: &[u8]) -> [Vec<u8>; 2] {
        let s = Sink::new(ws.len(), 8).expect("test: Sink allocation").step(step).expect("test: step");
        let o = s.answer_nul(&Blocks::dense(pod::bytes(ws), 8), nul).expect("test: Sink allocation");
        [0, 1].map(|i| o.borrow().field(i).bytes().to_vec())
    }
    fn bits(n: usize, p: &(dyn Fn(usize) -> bool + Sync)) -> [Vec<u8>; 2] {
        let o = Sink::new(n, 1).expect("test: Sink allocation").bools(crate::QLEAN_COST_COPY, &|lo, hi, out| for i in lo..hi { if p(i) { out[(i - lo) >> 3] |= 1 << (i & 7) } }).expect("test: Sink allocation");
        [0, 1].map(|i| o.borrow().field(i).bytes().to_vec())
    }

    // the fixed-length path against HEAD's kernel: every field size and two it does not take, AND and OR, partial last
    // words and blocks, `ends` at step 1, 2 and 3, and each way out of it: one interior end moved (the block's min and max
    // unchanged), a first end moved, `ends` past `ni`, `ni` past `na`
    #[test] fn fixed_len_matches_whole_decode() {
        let mut rng = Rng(0x2545f4914f6cdd1d);
        let mut proven = 0;
        for k in [1usize, 2, 3, 4, 8, 16, 32, 64, 128] {
            for g in [1usize, 2, 63, 64, 65, 1023, 1024, 1025, 2047, 2049, 4200] {
                for kind in 0..7 {
                    let mut ev: Vec<i64> = (1..=g).map(|r| (r * k) as i64).collect();
                    let (mut ni, mut na) = (g * k + rng.below(3), g * k + 3);
                    match kind {
                        1 if g > 2 => { let r = 1 + rng.below(g.min(1023) - 1 - (g <= 1024) as usize); ev[r] += if k == 1 || rng.next() & 1 == 0 { -1 } else { 1 } }
                        2 => ev[0] -= 1,
                        3 => ni = g * k - 1,
                        4 => na = ni - 1,
                        // one longer segment anywhere: every block from its own on fails the proof
                        5 => { let r = rng.below(g); for e in &mut ev[r..] { *e += 1 } ni += 1; na += 1 }
                        // one end moved near the last: the block holding it fails, the last one for most `g`
                        6 if g > 2 => ev[g - 2] -= 1,
                        _ => {}
                    }
                    for step in [1u64, 2, 3] {
                        // a step that does not divide the differences moves the values, so it is the values that are encoded
                        if ev.iter().any(|&e| (e - ev[0]) % step as i64 != 0) { continue }
                        let eb = enc(&ev, step, &[]);
                        let ends = Blocks::from(coc::view(&eb[0], &eb[1], g).unwrap_or_else(|_| panic!("test: ends view")));
                        let mut pat = (0, 0, Vec::new());
                        for (b, lo, nb) in ends.walk() {
                            let got = fixed_len(&ends, b, &mut pat);
                            // the block's own difference, which kinds 1 and 2 can make other than `k`
                            let x = &ev[lo..lo + nb];
                            let e = if nb > 1 { x[1] - x[0] } else { 0 };
                            let even = e > 0 && e <= 64 && (e as u64).is_power_of_two() && x.windows(2).all(|x| x[1] - x[0] == e);
                            assert_eq!(got, even.then(|| (x[0] as u64, e as u32)), "k {k} g {g} kind {kind} step {step} block {b}");
                            proven += even as usize;
                        }
                        for (all, sparse) in [(false, 97), (true, 97), (false, 2), (true, 2)] {
                            let mb = bits(na, &move |i| (i % sparse == 0) != all);
                            let mc = coc::view(&mb[0], &mb[1], na).unwrap_or_else(|_| panic!("test: m view"));
                            let idx = Blocks::pos(ni);
                            let want = head(all, 1, na, &ends, &idx, &mc, na);
                            let got = bit_rows(crate::c::qlean_run_c, all, 1, na, &ends, &idx, &col_bits(&mc, na));
                            assert_eq!(got, want, "k {k} g {g} kind {kind} step {step} all {all} sparse {sparse}");
                        }
                    }
                }
            }
        }
        assert!(proven > 300, "proven blocks: {proven}");
    }

    // `bit_rows` against HEAD's whole-decode kernel on every source kind (`pos`, `foR` at step 1 and 3, with null blocks,
    // negative and stale-free bases) and every outcome: the answer bytes, a bad segment (out of order, past `ni`,
    // negative) taking precedence over a bad row number, and the least bad row of each
    #[test] fn bit_rows_matches_whole_decode() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        let mut seen = [0usize; 3];
        for trial in 0..1500 {
            let w = [0, 1, 1, 1, 2, 7, 8, 63, 64, 65, 130][rng.below(11)];
            let all = rng.next() & 1 == 1;
            let na = [0, 1, 5, 700, 1024, 2049, 3100][rng.below(7)];
            let ni: usize = [0, 1, 3, 1023, 1024, 1500, 4100][rng.below(7)];
            let g = [0, 1, 2, 64, 65, 1024, 1500, 2100][rng.below(8)];
            let nm = na * w;
            let dense = rng.below(4);
            let mb = bits(nm, &move |i| match dense { 0 => false, 1 => true, _ => (i.wrapping_mul(0x9e37) >> 5) % 3 == 0 });
            let mc = coc::view(&mb[0], &mb[1], nm).unwrap_or_else(|_| panic!("test: m view"));
            // idx
            let ik = rng.below(8);
            let mut iv: Vec<i64> = (0..ni).map(|_| rng.below(na) as i64).collect();
            let mut nul = Vec::new();
            let mut step = 1;
            match ik {
                2 => { step = 3; for v in iv.iter_mut() { *v = (*v / 3) * 3 + (na as i64 > 1) as i64 } }
                3 | 4 => {
                    nul = vec![0u8; ni.div_ceil(8)];
                    for k in 0..ni { if rng.below(5) == 0 { nul[k >> 3] |= 1 << (k & 7) } }
                    // 3: every value at least 1, so a null's base (min - 1) is still a row; 4: min 0, base -1
                    if ik == 3 { for v in iv.iter_mut() { *v = (*v).max(1) } }
                }
                5 if ni > 0 => { let k = rng.below(ni); iv[k] = (na + rng.below(3)) as i64 }
                6 if ni > 0 => { let k = rng.below(ni); iv[k] = -1 - rng.below(5) as i64 }
                _ => {}
            }
            let ib = enc(&iv, step, &nul);
            let idx = if ik == 0 { Blocks::pos(ni) } else { Blocks::from(coc::view(&ib[0], &ib[1], ni).unwrap_or_else(|_| panic!("test: idx view"))) };
            // ends
            let ek = rng.below(7);
            let mut ev: Vec<i64> = (0..g).map(|_| rng.below(ni + 1) as i64).collect();
            ev.sort_unstable();
            match ek {
                3 if g > 1 => { let r = 1 + rng.below(g - 1); ev[r] = ev[r - 1] - 1 - rng.below(2) as i64 }
                4 if g > 0 => { let r = rng.below(g); ev[r] = (ni + 1 + rng.below(3)) as i64 }
                5 if g > 0 => { let r = rng.below(g); ev[r] = -1 }
                _ => {}
            }
            let eb = enc(&ev, 1, &[]);
            let ends = if ek == 0 { Blocks::pos(g) } else { Blocks::from(coc::view(&eb[0], &eb[1], g).unwrap_or_else(|_| panic!("test: ends view"))) };
            let want = head(all, w, na, &ends, &idx, &mc, nm);
            let got = bit_rows(crate::c::qlean_run_c, all, w, na, &ends, &idx, &col_bits(&mc, nm));
            seen[match &want { Ok(_) => 0, Err(e) if e.contains("segment") => 1, Err(_) => 2 }] += 1;
            assert_eq!(got, want, "trial {trial}: w {w} all {all} na {na} ni {ni} g {g} idx kind {ik} ends kind {ek}");
        }
        // each outcome is exercised
        assert!(seen.iter().all(|&k| k > 100), "outcomes (answer, segment, idx): {seen:?}");
    }
}
