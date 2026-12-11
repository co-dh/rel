#![forbid(unsafe_code)]
//! Column (a), reduce.rs: whole-vector reductions of a byte payload (A12; the byte sum is `simd::u8_sum`) and the
//! segmented reductions and bit-row folds (A13).
use alloc::vec::Vec;
use alloc::vec;
use crate::c::{run_map, Runner};
use crate::blocks::{Blocks, Src};
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};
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

/// `kbitrows` past its layout checks (`bitRowsOf`, Rel/Kernel/BitRows.lean) on `ends` (`g` segment ends), `idx` (`ni`
/// row numbers) and `m`, the `na * w`-bit matrix as `col_bits` reads it: the first segment out of order, then the first
/// row number `>= na`, is the error; else the `g * w` answer bits, bit `r * w + j` the AND (`all`) or OR of bit
/// `idx[k] * w + j` over `k` in segment `r`. Neither source is decoded whole: `idx` is checked on its blocks' metadata
/// (`idx_over`), and `ends` and `idx` are read a block at a time (`Seq`) by the segments that need their values, the
/// segment check fused into that one pass. Threaded over runs of 64 segments, each owning `8 * w` answer bytes.
/// Owner approval S (PLAN 6.10): one block decoded into an L1 scratch (`BLK` words, 8 KiB) counts as computing on the
/// block, so `Seq`'s per-block decode of `ends` and `idx` is per-block work, never a whole decoded column.
pub fn bit_rows(run: Runner, all: bool, w: usize, na: usize, ends: &Blocks, idx: &Blocks, m: &[u8]) -> Result<Vec<u8>, String> {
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
