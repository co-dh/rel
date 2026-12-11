#![forbid(unsafe_code)]
//! `gather`, the kernel that reads data at computed positions (design §4, `Kernel.kgather` in Rel/Kernel/Gather.lean):
//! `out[i] = e[ix[i]]`. The Lean body is the composition concat → asc → scan fill → scatter; this is its fused form, one
//! read per row (`Rel.Verify.gatherWords_eq`). An index `>= n` is an error naming it, never a fill.
use alloc::{format, string::String, vec::Vec};
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use crate::{blocks::{Blocks, Src}, coc::Coc, codec, enc::Producer, ffi::Sink, lean, pod, simd::prefetch, structural};

/// The most blocks of `e` an index block may span and still read `e` through one decode of them (`Take::local`): 4
/// blocks of 1024 words is a 32 KiB scratch, where a wider span (a random index) reads the dense `e` instead.
const LOCAL: usize = 4;


/// `words` on the encoded columns `ix` (`ix.meta.n` rows) and `e` (`e.meta.n` elements), answered as `Coc.encode 8`
/// writes `words`' result (`Enc.foR`), with `words`' error text.
///
/// Per block (owner approval S, PLAN 6.10: one block decoded into an L1 scratch of 8 KiB at a time is per-block work):
/// answer block `b` decodes index rows `b`'s span only, reads `e` only where they point (`structural::enc`: a flat
/// address where `e` has one width, else `Coc::get` by address, a long run in one block decoding that block
/// into the scratch), and goes to the encoder's block step through `Sink`. The index column is never decoded whole and
/// no per-row `Result` is collected: a row past `n` is read as 0 and marked, and the first marked row is the error.
///
/// Decodes the source once when #idx ≥ #src and the source is not flat (approved 2026-11-18: the decode is O(n) ≤ the
/// O(m) output, and a flat column already reads in one load): each read is then one load from the dense words. Not flat
/// is `structural::enc`'s own test, `one_width() == 255` (blocks of unequal widths).
pub fn enc(ix: &Blocks, e: &Coc) -> Result<lean::O, String> {
    let sw = e.one_width();
    // the dense `e` only where some index block is not local: a sorted index reads only the blocks it touches
    let d = if ix.n >= e.meta.n && sw == 255 && !(0..ix.nblk()).all(|b| Take::local(ix, e, b).is_some()) {
        let mut d = pod::zeros::<i64>("gather", "the dense e", e.meta.n)?;
        codec::decode(crate::c::pool(), e, &mut d);
        Some(d)
    } else { None };
    let t = Take { ix: *ix, e: *e, sw, d, bad: AtomicUsize::new(usize::MAX) };
    // a null of `e` is a value: its bit (`Coc::nuls`, read on the flagged blocks) is gathered by the same indices, a
    // block of `ix` at a time; an index past `e` reads no bit, and is the error below
    let nul = match e.nuls() {
        None => None,
        Some(en) => {
            let (mut o, mut st) = (pod::zeros::<u8>("gather", "the answer's null bits", ix.n.div_ceil(8))?, pod::Scr::<u64>::new());
            let buf = st.uninit(ix.blk());
            for (b, lo, _) in ix.walk() {
                let x = pod::cast::<i64>(ix.view(b, 8, pod::bytes_mut(buf))).expect("qlean gather: an index block buffer is misaligned for i64");
                for (k, &u) in x.iter().enumerate() {
                    if (u as u64) < e.meta.n as u64 && crate::enc::is_nul(&en, u as usize) { o[(lo + k) >> 3] |= 1 << ((lo + k) & 7) }
                }
            }
            Some(o)
        }
    };
    let o = Sink::new(ix.n, 8)?.enc().write_nul(&t, false, nul.as_deref().unwrap_or(&[]))?.expect("qlean gather: a write with no size test has an answer");
    match t.bad.into_inner() {
        usize::MAX => Ok(o),
        k => Err(format!("gather: index {} at row {k} is not below n = {}", row(ix, k), e.meta.n)),
    }
}

/// Row `k` of `ix` as a word.
fn row(ix: &Blocks, k: usize) -> u64 { let mut b = [0u8; 8]; ix.range(k, 1, 8, &mut b); u64::from_le_bytes(b) }

/// `words` where `e` is the positions `0 .. n` (`Enc.pos`), law G2: `e[ix[i]] = ix[i]`, so the answer is `ix` re-encoded
/// as `Coc.encode 8` writes it, once a walk over `ix`'s blocks finds every index below `n`; else `words`' error.
pub fn of_pos(ix: &Blocks, n: usize) -> Result<lean::O, String> {
    let mut st = pod::Scr::<u64>::new();
    let buf = st.uninit(ix.blk());
    for (b, lo, _) in ix.walk() {
        let x = pod::cast::<i64>(ix.view(b, 8, pod::bytes_mut(buf))).expect("qlean gather: an index block buffer is misaligned for i64");
        if let Some(k) = x.iter().position(|&u| u as u64 >= n as u64) {
            return Err(format!("gather: index {} at row {} is not below n = {n}", x[k] as u64, lo + k))
        }
    }
    Sink::new(ix.n, 8)?.enc().answer(ix)
}
/// `enc`'s producer: answer block `lo .. lo + nb` is `e` at index rows `lo .. lo + nb`; `d` the decoded `e` when there
/// is one; `bad` the first row past `e`.
struct Take<'a> { ix: Blocks<'a>, e: Coc<'a>, sw: u8, d: Option<Vec<i64>>, bad: AtomicUsize }
impl Take<'_> {
    // `i` the index rows' scratch (`8 * nb` bytes), `o` the answer's `nb * w` bytes
    fn fill(&self, b: usize, lo: usize, nb: usize, w: usize, i: &mut [u8], o: &mut [u8]) {
        let n = self.e.meta.n;
        // `ix`'s metadata bound every row below `n` (`Blocks::bounds`): no row to test
        let below = self.ix.bounds(b).is_some_and(|(_, hi)| hi < n as u64);
        let mut sc = pod::Scr::new();
        let local = Self::local(&self.ix, &self.e, b).map(|(p0, p1)| self.local_e(p0, p1, &mut sc));
        // a local block whose rows are all below `n`: its residuals unpacked straight to 4-byte offsets into the scratch
        // (`base - at`, below `LOCAL` blocks), where the rows were unpacked to words and then offset
        if let (Some((at, rd)), Src::For(c), true) = (&local, self.ix.src, below) {
            let r = pod::cast_mut::<i32>(&mut i[..4 * nb]).expect("qlean gather: an index block buffer is misaligned for i32");
            c.unpack_blk(b, nb, (c.meta.base[b] as u64).wrapping_sub(*at as u64), c.meta.step, r);
            return put(w, o, r, |_, k| rd(k as u32 as usize))
        }
        let x = pod::cast::<i64>(self.ix.block(b, lo, nb, 8, i)).expect("qlean gather: an index block buffer is misaligned for i64");
        if !below && !structural::all_below(n, x) {
            let k = x.iter().position(|&u| u as u64 >= n as u64).expect("qlean gather: all_below found a row past n");
            self.bad.fetch_min(lo + k, Relaxed);
        }
        // a row past `n` (negative included) reads 0, as `structural::enc`'s fill
        if let Some((at, rd)) = &local { return put(w, o, x, |_, i| rd((i as usize).wrapping_sub(*at))) }
        match &self.d {
            // the next rows' words are fetched `GATHER_AHEAD` rows early: a random index misses the cache on every row
            Some(d) => put(w, o, x, |j, i| {
                if let Some(&a) = x.get(j + 64) && let Some(r) = usize::try_from(a as u64).ok().and_then(|k| d.get(k)) { prefetch(r) }
                usize::try_from(i as u64).ok().and_then(|k| d.get(k)).map_or(0, |&v| v as u64)
            }),
            None => structural::enc(w, &self.e, self.sw, 0, x, o),
        }
    }
    /// Blocks `p0 .. p1` of `e` decoded into a scratch of `m` words, their span rounded up to a power of two: the row of its
    /// first word, and the read of offset `i` as word `i & (m - 1)`, in bounds by its mask, so the loop has no branch and
    /// vectorises to gathers; a row past `n` reads some word of it, unread, as it is marked in `bad` and the answer is the error.
    fn local_e<'s>(&self, p0: usize, p1: usize, s: &'s mut pod::Scr<i64, { LOCAL << crate::DEFAULT_LG }>) -> (usize, impl Fn(usize) -> u64 + 's) {
        let (at, lg, n) = (p0 << self.e.meta.lg, self.e.meta.lg, self.e.meta.n);
        let m = ((p1 - p0) << lg).next_power_of_two();
        let (d, k) = (s.uninit(m), n.min(p1 << lg) - at);
        crate::enc::decode(&self.e.blocks(p0, p1), &mut d[..k]);
        d[k..].fill(0);
        let d = &*d;
        // a miss past the scratch reads 0: never taken (`i & (len - 1)` is below `len`), but it leaves the loop no panic edge
        (at, move |i| d.get(i & (d.len() - 1)).map_or(0, |&v| v as u64))
    }
    /// The blocks `p0 .. p1` of `e` that index block `b` reads, from `ix`'s metadata alone (a `foR` block with no null
    /// and a least index not negative bounds its rows), where they are at most `LOCAL`; a row past `n` reads none.
    fn local(ix: &Blocks, e: &Coc, b: usize) -> Option<(usize, usize)> {
        let Src::For(c) = ix.src else { return None };
        let (base, maxv, n) = (c.meta.base[b], c.meta.maxv[b], e.meta.n as i64);
        if c.meta.nul(b) || base < 0 || base >= n || maxv < base { return None }
        let (p0, p1) = ((base >> e.meta.lg) as usize, ((maxv.min(n - 1) >> e.meta.lg) + 1) as usize);
        (p1 - p0 <= LOCAL).then_some((p0, p1))
    }
}
/// The `w`-byte cells of `o`, row `j`'s the low bytes of `rd(j, x[j])`; a literal width makes each copy one store.
#[inline(always)]
fn put<X: Copy>(w: usize, o: &mut [u8], x: &[X], rd: impl Fn(usize, X) -> u64) {
    #[inline(always)]
    fn at<const W: usize, X: Copy>(o: &mut [u8], x: &[X], rd: impl Fn(usize, X) -> u64) {
        for (j, (o, &i)) in o.as_chunks_mut::<W>().0.iter_mut().zip(x).enumerate() { *o = structural::word::<W>(rd(j, i)) }
    }
    match w {
        1 => at::<1, X>(o, x, rd), 2 => at::<2, X>(o, x, rd), 4 => at::<4, X>(o, x, rd), 8 => at::<8, X>(o, x, rd),
        _ => for (j, (o, &i)) in o.chunks_exact_mut(w).zip(x).enumerate() { o.copy_from_slice(&structural::word::<16>(rd(j, i))[..w]) },
    }
}
impl Producer for Take<'_> {
    fn block<'s>(&'s self, b: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] {
        let (i, o) = buf.split_at_mut(8 * nb);
        let o = &mut o[..nb * w];
        self.fill(b, lo, nb, w, i, o);
        o
    }
    /// An index block reading one whole block of `e` in order, `i0 .. i0 + nb` from a block start: that block. A `foR`
    /// index block is decoded only where its metadata already say so (bounds `nb - 1` apart, the sum of a run).
    fn take(&self, b: usize) -> Option<(Coc<'_>, usize)> {
        let (lo, nb) = self.ix.span(b);
        let lg = crate::DEFAULT_LG;
        if self.ix.lg() != lg { return None }
        let i0 = match self.ix.src {
            crate::blocks::Src::Pos => lo,
            crate::blocks::Src::For(c) => {
                let (base, maxv, s) = (c.meta.base[b], c.meta.maxv[b], c.meta.bsum[b]);
                let run = (nb as i64).wrapping_mul(base).wrapping_add((nb as i64) * (nb as i64 - 1) / 2);
                if c.meta.nul(b) || base < 0 || maxv.wrapping_sub(base) != nb as i64 - 1 || s != run || base as usize & ((1 << lg) - 1) != 0 { return None }
                let mut buf = pod::Scr::<u64>::new();
                let x = pod::cast::<i64>(self.ix.block(b, lo, nb, 8, pod::bytes_mut(buf.uninit(nb)))).expect("qlean gather: an index block buffer is misaligned for i64");
                if !x.iter().enumerate().all(|(k, &u)| u == base + k as i64) { return None }
                base as usize
            }
            crate::blocks::Src::Dense(_) => return None,
        };
        let pb = i0 >> lg;
        (i0 & ((1 << lg) - 1) == 0 && crate::enc::movable(&self.e, pb, b, self.ix.n, 8)).then_some((self.e, pb))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Kernel.gatherWords is es`: `es[is[i]]` for each row `i`; the first row whose index is not below `es.len()` is the
    /// error.
    fn words(is: &[u64], es: &[u64]) -> Result<Vec<u64>, String> {
        is.iter().enumerate().map(|(k, &i)| if i < es.len() as u64 { Ok(es[i as usize]) }
            else { Err(format!("gather: index {i} at row {k} is not below n = {}", es.len())) }).collect()
    }

    // an index reading whole blocks of `e` in order (the positions, the same as a `foR`, blocks rotated: 3 blocks and a
    // tail) answers by moving them; the bytes are those of `words` encoded, for `e` smooth and with low outliers
    #[test] fn moved_blocks_are_words() {
        use crate::{coc, enc::MOVED, testutil::{column, enc_words, parts}};
        use core::sync::atomic::Ordering::Relaxed;
        let n = 3500usize;
        let rot: Vec<u64> = (1024..3072u64).chain(0..1024).chain(3072..n as u64).collect();
        for outliers in [false, true] {
            let es = column(n, outliers);
            let [me, pe] = enc_words(&es);
            let ce = coc::view(&me, &pe, n).unwrap_or_else(|e| panic!("test column does not view: {e}"));
            let ids: Vec<u64> = (0..n as u64).collect();
            for (k, is) in [&ids, &rot].into_iter().enumerate() {
                let [mi, pi] = enc_words(is);
                let ci = coc::view(&mi, &pi, n).unwrap_or_else(|e| panic!("test column does not view: {e}"));
                for ix in [Blocks::from(ci), Blocks::pos(n)] {
                    if k == 1 && matches!(ix.src, crate::blocks::Src::Pos) { continue }
                    let t = Take { ix, e: ce, sw: ce.one_width(), d: None, bad: AtomicUsize::new(usize::MAX) };
                    assert!(t.take(0).is_some() && t.take(1).is_some() && t.take(2).is_some(), "outliers {outliers} ix {k}");
                    let before = MOVED.load(Relaxed);
                    let o = enc(&ix, &ce).expect("gather");
                    assert!(MOVED.load(Relaxed) > before);
                    assert_eq!(parts(&o), enc_words(&words(is, &es).expect("rows below n")), "outliers {outliers} ix {k}");
                }
            }
        }
    }
    // an index whose blocks each span few blocks of `e` (sorted, sorted with rows swapped inside a block, mixed with
    // random blocks) reads those blocks only; the bytes are `words`', and a row past `n` is its error
    #[test] fn local_is_words() {
        use crate::{coc, testutil::{enc_words, parts}};
        let n = 60_000usize;
        let mut s = 0x2545f4914f6cdd1du64;
        let mut rnd = || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); s >> 17 };
        // blocks of unequal widths, so `e` is not flat
        let es: Vec<u64> = (0..n as u64).map(|i| if (i >> 10) % 2 == 0 { i } else { i * 1_000_003 }).collect();
        let mut sorted: Vec<u64> = (0..n + 5000).map(|_| rnd() % n as u64).collect();
        sorted.sort_unstable();
        let swapped: Vec<u64> = sorted.chunks(1024).flat_map(|c| c.iter().rev().copied()).collect();
        let mixed: Vec<u64> = sorted.iter().enumerate().map(|(k, &u)| if (k >> 10) % 4 == 1 { rnd() % n as u64 } else { u }).collect();
        let [me, pe] = enc_words(&es);
        let ce = coc::view(&me, &pe, n).unwrap_or_else(|e| panic!("test column does not view: {e}"));
        assert_eq!(ce.one_width(), 255);
        // rows ending at `n - 1`, in `e`'s short last block (the scratch's zeroed tail past it)
        let tail: Vec<u64> = (0..3000u64).map(|k| n as u64 - 1500 + k / 2).collect();
        for mut is in [sorted, swapped, mixed, tail] {
            for past in [false, true] {
                if past { let k = is.len().min(30_001) - 1; is[k] = n as u64 + 7 }
                let [mi, pi] = enc_words(&is);
                let ci = coc::view(&mi, &pi, is.len()).unwrap_or_else(|e| panic!("test column does not view: {e}"));
                assert_eq!(enc(&Blocks::from(ci), &ce).map(|o| parts(&o)), words(&is, &es).map(|w| enc_words(&w)), "past {past}");
            }
        }
    }
    #[test] fn index_past_n_is_an_error() {
        assert_eq!(words(&[1, 3, 9], &[1, 2, 3]), Err("gather: index 3 at row 1 is not below n = 3".into()));
        // above `usize::MAX` on a 32-bit target too: the `u64` comparison, not the cast, decides
        assert_eq!(words(&[u64::MAX], &[1]), Err(format!("gather: index {} at row 0 is not below n = 1", u64::MAX)));
    }
}
