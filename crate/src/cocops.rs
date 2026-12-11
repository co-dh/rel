#![forbid(unsafe_code)]
//! Column (a), coc.rs: the whole-column reads of a `Coc` (A1), its sums (A3), product, any/all, min and max (A4)
//! and the in-place shift (A6), plus `CocMut`, the writable form of the same `coc`.
use alloc::{vec, vec::Vec};
use crate::coc::{Coc, Meta};
use crate::res::res_get_in;
use crate::simd::prefetch;

/// coc.rs, the comparison codes in QLean.Kernel.Ew's constructor order
pub const EQ: i32 = 0;
pub const NE: i32 = 1;
pub const LT: i32 = 2;
pub const LE: i32 = 3;
pub const GT: i32 = 4;
pub const GE: i32 = 5;



// ---- A1: coc.rs, 2043-2165 ----

/// `coc_meta_view` (coc.rs) and `coc_attach` (coc.rs) are `Meta::new` and `Coc::attach`; `coc_blocks`
/// (coc.rs) is `Coc::blocks`; `coc_res_end`, `coc_grid`, `coc_std` are `Meta::res_end`, `Meta::grid`, `Coc::std`.
impl<'a> Coc<'a> {
    /// coc.rs `coc_get`: element `i`. Per element: C keeps its body while a C caller remains.
    pub fn get(&self, i: usize) -> i64 {
        let (b, j) = (i >> self.meta.lg, i & (self.meta.blk() - 1));
        (self.meta.base[b] as u64).wrapping_add(self.meta.step.wrapping_mul(self.res(b, j))) as i64
    }
    /// The residual of row `j` of block `b`, Lean `resAt`.
    fn res(&self, b: usize, j: usize) -> u64 {
        let p = self.pack.get(self.meta.off[b] as usize..).unwrap_or(&[]);
        res_get_in(p, self.meta.w(b), j, p.len())
    }
    /// Lean `foRNul`: row `i` is the null of a nullable column, tested on the encoding and never decoded: its block
    /// flagged (`Meta::nul`), its residual 0.
    pub fn is_nul(&self, i: usize) -> bool {
        let (b, j) = (i >> self.meta.lg, i & (self.meta.blk() - 1));
        self.meta.nul(b) && self.res(b, j) == 0
    }
    /// The null bitmap of rows `0 .. n`, bit `i` (LSB first) row `i`, the form `Sink::write_nul` takes; `None` where no
    /// block is flagged (Lean `hasNul`). Only flagged blocks are read, one residual compare each (`nul_find`).
    pub fn nuls(&self) -> Option<Vec<u8>> {
        let m = &self.meta;
        if !(0..m.mblk).any(|b| m.nul(b)) { return None }
        let mut o = vec![0u8; m.n.div_ceil(8)];
        // lg >= 6 (`MIN_LG`), so block `b`'s bits start at byte `(b << lg) / 8` and its words are its bytes
        self.nul_find(0..m.mblk, |b, w| {
            let at = ((b << m.lg) / 8).min(o.len());
            for (d, s) in o[at..].iter_mut().zip(w.iter().flat_map(|x| x.to_le_bytes())) { *d = s }
            None::<()>
        });
        Some(o)
    }
    /// Blocks `bs` (each below `mblk`) in order, each one's residuals below row `rows` tested `lo <= r <= hi` (flipped
    /// when `inv`) in one compare on the packed block (`res_mask_cmp`), handed to `f` as words (bit `j` of word `j / 64`
    /// row `(b << lg) + j`) until `f` answers. A block the pack does not hold, which only a view no `std` check passed
    /// can name, is read a row at a time as `res` reads it, so no bytes past the pack are sliced.
    pub fn res_find<T>(&self, bs: impl IntoIterator<Item = usize>, rows: usize, (lo, hi, inv): (u64, u64, bool),
                       mut f: impl FnMut(usize, &[u64]) -> Option<T>) -> Option<T> {
        let (m, blk) = (&self.meta, self.meta.blk());
        let (mut ws, mut sc) = (crate::pod::Scr::<u64, { (1 << crate::MAX_LG) / 64 }>::new(), crate::pod::Scr::<u64>::new());
        let (wd, sc) = (ws.uninit(blk / 64), crate::pod::bytes_mut(sc.uninit(blk)));
        bs.into_iter().find_map(|b| {
            let (nb, w, at) = (rows.saturating_sub(b << m.lg).min(blk), m.w(b), m.off[b] as usize);
            let o = &mut wd[..nb.div_ceil(64)];
            o.fill(0);
            match at.checked_add(blk * w as usize / 8).and_then(|e| self.pack.get(at..e)) {
                Some(p) if w <= 64 && nb != 0 => {
                    crate::codec::res_mask_cmp(p, nb, w, lo, hi, inv, o, sc);
                    if nb & 63 != 0 { o[nb >> 6] &= !0 >> (64 - (nb & 63)) }
                }
                _ => for j in 0..nb { if (lo <= self.res(b, j) && self.res(b, j) <= hi) ^ inv { o[j >> 6] |= 1 << (j & 63) } },
            }
            f(b, o)
        })
    }
    /// `res_find` over the flagged blocks of `bs`, its rows below `n` tested residual 0 (Lean `foRNul`): an
    /// unflagged block is passed on its width byte, unread.
    pub fn nul_find<T>(&self, bs: impl IntoIterator<Item = usize>, f: impl FnMut(usize, &[u64]) -> Option<T>) -> Option<T> {
        let m = &self.meta;
        self.res_find(bs.into_iter().filter(|&b| b < m.mblk && m.nul(b)), m.n, (0, 0, false), f)
    }
    /// The first null row below `n` (Lean `noNul`'s `findIdx?` of `foRNuls`): the flagged blocks in order, going on past
    /// one with no null below `n`, which only `own::fit` refuses (a writer flags a block only for a null it holds).
    pub fn first_nul(&self) -> Option<usize> {
        let lg = self.meta.lg;
        self.nul_find(0..self.meta.mblk, |b, w| w.iter().position(|&x| x != 0).map(|k| (b << lg) + 64 * k + w[k].trailing_zeros() as usize))
    }
    /// The first word of rows `0 .. n`, as `u64`, at least `k` (an index column's bound check): a block whose `[base,
    /// maxv]` lies in `[0, k)` (`Coc.blockOf`) passes on its metadata, any other is read a row at a time to name the row.
    pub fn first_ge(&self, k: u64) -> Option<u64> {
        let m = &self.meta;
        (0..m.nblk.min(m.mblk)).filter(|&b| m.base[b] < 0 || m.maxv[b] as u64 >= k)
            .find_map(|b| (b << m.lg..((b + 1) << m.lg).min(m.n)).map(|i| self.get(i) as u64).find(|&r| r >= k))
    }
    /// coc.rs `coc_get_w`: `get` for a column whose every block has residual width `uw` (`one_width`).
    pub fn get_w(&self, uw: u8, i: usize) -> i64 {
        let (base, step, p) = (self.meta.base[i >> self.meta.lg] as u64, self.meta.step, self.pack);
        if uw == 255 { return self.get(i) }
        // a lane width through `by_width!`; an odd width is flat too, so the residual is read at `i * uw` bits of the pack
        base.wrapping_add(step.wrapping_mul(if uw <= 64 && uw & uw.wrapping_sub(1) == 0 { use crate::ids::lane; crate::by_width!(uw, lane(p, i)) }
            else { res_get_in(p, uw, i, p.len()) })) as i64
    }
    /// coc.rs `coc_prefetch`: element `i`'s residual into cache.
    pub fn prefetch(&self, i: usize) {
        if i >= self.meta.n { return }
        let b = i >> self.meta.lg;
        // a hint: an address the pack does not hold is skipped, where C's never faults
        if let Some(r) = self.pack.get(self.meta.off[b] as usize + (i & (self.meta.blk() - 1)) * self.meta.w(b) as usize / 8) { prefetch(r) }
    }
    /// coc.rs `coc_one_width`: the width every block shares, as C answers when they differ.
    pub fn one_width(&self) -> u8 {
        let mut w = (0..self.meta.nblk).map(|b| self.meta.w(b));
        match w.next() { None => 0, Some(w0) if w.all(|x| x == w0) => w0, _ => 255 }
    }
}
impl<'a> Meta<'a> {
    /// coc.rs `coc_offsets` over the metadata alone: `off[b]` from the widths; answers the residuals' end.
    pub fn offsets(lg: u32, width: &[u8], nblk: usize, off: &mut [u64]) -> u64 {
        let mut at = 0u64;
        for (o, &w) in off[..nblk].iter_mut().zip(&width[..nblk]) { *o = at; at += ((1u64 << lg) * (w & crate::coc::WIDTH_MASK) as u64) / 8 }
        at
    }
}

// ---- A3: coc.rs (the residual sums are res.rs) ----
impl<'a> Coc<'a> {
}

// ---- A4: coc.rs ----
impl<'a> Coc<'a> {
}

// ---- A6: coc.rs ----
impl<'a> Coc<'a> {
}

// ---- K24b: coc.rs `vv_fill` and `scale_fill`, the producers of `x op y` and `x * k` ----

#[cfg(test)]
mod tests {
    use super::*;
    // expected values: /data/tmp/qrs/A1/ex.c (coc.rs's own functions at 152d98f), run; the 24600-case C differential
    // is /data/tmp/qrs/A1/{gen.c,diff_test.rs}; only the `std` and `one_width` assertions of that test have a live subject
    #[test] fn std_grid_and_one_width_of_a_constant_column() {
        let (z, base, off, width) = ([0i64], [7i64], [0u64], [0u8]);
        let meta = Meta { lg: crate::DEFAULT_LG, base: &base, maxv: &z, off: &off, bsum: &z, width: &width, step: 1, n: 3, nblk: 1, mblk: 1 };
        let c = Coc { meta, pack: &[] };
        assert_eq!((c.std(3), c.std(1025), c.std(0)), (true, false, false));
        assert_eq!(c.one_width(), 0);
    }
    // doc/null-zero.zh.typ's example: a 6-bit block, base 99, flagged; residual 0 is the null, the other residuals
    // read as values, and the flag leaves the width, the offsets and `get` of a value unchanged
    #[test] fn in_band_null_is_the_flagged_residual_zero() {
        let (z, base, off, width) = ([0i64], [99i64], [0u64], [6u8 | crate::coc::NUL_FLAG]);
        let mut pack = [0u8; (1 << crate::DEFAULT_LG) * 6 / 8];
        (pack[0], pack[1]) = (1, 6 << 4); // residuals 1, 0 (bits 6..12), 6 (bits 12..18)
        let meta = Meta { lg: crate::DEFAULT_LG, base: &base, maxv: &z, off: &off, bsum: &z, width: &width, step: 1, n: 3, nblk: 1, mblk: 1 };
        let c = Coc { meta, pack: &pack };
        assert_eq!((c.meta.w(0), c.meta.nul(0), c.meta.res_end(), c.one_width()), (6, true, pack.len(), 6));
        assert_eq!((c.is_nul(0), c.is_nul(1), c.is_nul(2), c.get(0), c.get(2)), (false, true, false, 100, 105));
        let plain = Coc { meta: Meta { width: &[6u8], ..meta }, ..c };
        assert_eq!((plain.meta.nul(0), plain.is_nul(1), plain.get(1)), (false, false, 99));
    }
    // the writer (`Sink::write_nul`) over three blocks — mixed, all null, no null — read back through `coc::view`: a
    // flagged block's null rows hold residual 0, every other row `get`s its value, and an unflagged block is plain
    #[test] fn encode_nul_puts_nulls_in_band() {
        let bk = 1usize << crate::DEFAULT_LG;
        let n = 2 * bk + 5;
        let val = |i: usize| (i % 7) as i64 * 3 - 4;
        let nulr = |i: usize| i < bk && i % 5 == 1 || (bk..2 * bk).contains(&i);
        let x: alloc::vec::Vec<i64> = (0..n).map(val).collect();
        let mut nul = alloc::vec![0u8; n.div_ceil(8)];
        for i in (0..n).filter(|&i| nulr(i)) { nul[i >> 3] |= 1 << (i & 7) }
        let o = crate::ffi::Sink::new(n, 8).expect("test: Sink allocation").write_nul(&crate::blocks::Blocks::dense(crate::pod::bytes(&x), 8), false, &nul).expect("test: Sink allocation")
            .expect("encode_nul: a write with no size test has an answer");
        let [m, p] = [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
        let c = crate::coc::view(&m, &p, n).unwrap_or_else(|e| panic!("encode_nul: {e}"));
        assert_eq!((c.meta.nul(0), c.meta.nul(1), c.meta.nul(2)), (true, true, false));
        assert_eq!((c.meta.w(0), c.meta.w(1), c.meta.w(2)), (5, 0, 5));
        for i in (0..n).filter(|&i| !nulr(i)) { assert_eq!(c.get(i), val(i), "row {i}") }
        let w = c.meta.w(0);
        for i in (0..bk).filter(|&i| nulr(i)) { assert_eq!(res_get_in(&p, w, i, p.len()), 0, "row {i}") }
    }
    // Lean `CocTest`'s pair: in a nullable block `i64::MIN` reads as null, so the base is `i64::MAX - 1`
    #[test] fn encode_nul_reads_min_as_null() {
        let x = [i64::MIN, i64::MAX, 0];
        let o = crate::ffi::Sink::new(3, 8).expect("test: Sink allocation").write_nul(&crate::blocks::Blocks::dense(crate::pod::bytes(&x), 8), false, &[0b100]).expect("test: Sink allocation")
            .expect("encode_nul: a write with no size test has an answer");
        let [m, p] = [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
        let c = crate::coc::view(&m, &p, 3).unwrap_or_else(|e| panic!("encode_nul: {e}"));
        assert_eq!((c.meta.nul(0), c.meta.w(0)), (true, 1));
        assert_eq!(c.get(1), i64::MAX);
        assert_eq!((c.is_nul(0), c.is_nul(1), c.is_nul(2)), (true, false, true));
    }
    // Lean `CocTest`'s `{MIN, 5, null}`, and the width-64 block, where `i64::MIN`'s distance from the base fits the width
    #[test] fn encode_nul_min_is_residual_0() {
        let read = |x: &[i64]| {
            let o = crate::ffi::Sink::new(x.len(), 8).expect("test: Sink allocation").write_nul(&crate::blocks::Blocks::dense(crate::pod::bytes(x), 8), false, &[1 << (x.len() - 1)]).expect("test: Sink allocation")
                .expect("encode_nul: a write with no size test has an answer");
            let [m, p] = [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
            let c = crate::coc::view(&m, &p, x.len()).unwrap_or_else(|e| panic!("encode_nul: {e}"));
            (c.meta.w(0), (0..x.len()).map(|i| (!c.is_nul(i)).then(|| c.get(i))).collect::<alloc::vec::Vec<_>>())
        };
        assert_eq!(read(&[i64::MIN, 5, 0]), (1, alloc::vec![None, Some(5), None]));
        let (a, b) = (-(1i64 << 62), 1i64 << 62);
        assert_eq!(read(&[i64::MIN, a, b, 0]), (64, alloc::vec![None, Some(a), Some(b), None]));
    }
    // HEAD's row-by-row readers, the oracle of the block-compare ones: `nuls`, `noNul`, own's two checks, the bound check
    fn nuls_rows(c: &Coc) -> Option<alloc::vec::Vec<u8>> {
        let (lg, n) = (c.meta.lg, c.meta.n);
        if !(0..c.meta.mblk).any(|b| c.meta.nul(b)) { return None }
        let mut o = alloc::vec![0u8; n.div_ceil(8)];
        for b in (0..c.meta.mblk).filter(|&b| c.meta.nul(b)) {
            for i in (b << lg..((b + 1) << lg).min(n)).filter(|&i| c.is_nul(i)) { o[i >> 3] |= 1 << (i & 7) }
        }
        Some(o)
    }
    // every width 0 ..= 64 at lg 6, 10 and 13, four blocks — flagged with some nulls, unflagged, flagged all null, flagged
    // with none — read whole, at a partial last block (n % 8 != 0), and as a view of fewer rows than blocks
    #[test] fn nul_blocks_agree_with_rows() {
        use crate::testutil::{Hand, mix};
        for lg in [6u32, 10, 13] {
            let blk = 1usize << lg;
            for w in 0..=64u8 {
                let mask = if w >= 64 { !0 } else { (1u64 << w) - 1 };
                // mode 0: a null every 7th row, 2: every row, 3: none (residual 0 kept off by setting bit 0)
                let modes = [(0usize, true), (0, false), (2, true), (3, true), (3, false)];
                let blocks: alloc::vec::Vec<(u8, bool)> = modes.iter().map(|&(_, f)| (w, f)).collect();
                let r = |b: usize, j: usize| match modes[b].0 { 0 => if j % 7 == 3 { 0 } else { mix(b, j) }, 2 => 0, _ => mix(b, j) | 1 };
                let h = Hand::new(lg, &blocks, |b| b as i64 * 3 - 4, r);
                for n in [5 * blk, 5 * blk - 3, 2 * blk + 5, 3 * blk + 1, 0] {
                    let c = h.coc(n);
                    let want = nuls_rows(&c);
                    assert_eq!(c.nuls(), want, "nuls lg {lg} w {w} n {n}");
                    let first = want.as_ref().and_then(|o| (0..n).find(|&i| crate::enc::is_nul(o, i)));
                    assert_eq!(c.first_nul(), first, "first_nul lg {lg} w {w} n {n}");
                    // own.rs:334: the first flagged block with no null below n
                    let empty = (0..c.meta.mblk).find(|&b| c.meta.nul(b) && !(b << lg..((b + 1) << lg).min(n)).any(|i| c.is_nul(i)));
                    assert_eq!(c.nul_find(0..c.meta.mblk, |b, x| x.iter().all(|&v| v == 0).then_some(b)), empty, "flag w/o null lg {lg} w {w} n {n}");
                }
                // own.rs:326: residual > 2 anywhere in the block, every row of it
                let h3 = Hand::new(lg, &[(w, true), (w, true), (w, true)], |_| -1, |b, j| match b { 0 => mix(b, j) % 3, 1 => if j == blk - 1 { 3 } else { 1 }, _ => mix(b, j) });
                let c = h3.coc(3 * blk - 5);
                for b in 0..3 {
                    let rows = (0..blk).all(|j| c.res(b, j) < 3);
                    assert_eq!(c.res_find([b], 3 * blk, (0, 2, true), |_, x| Some(x.iter().all(|&v| v == 0))), Some(rows), "u1 lg {lg} w {w} b {b}");
                }
                // ffi/asc.rs:38: the first word at least k, against every row read
                let hb = Hand::new(lg, &[(w, false), (w, false), (w, false)], |b| [0, -2, 9][b], |b, j| mix(b, j) % (blk as u64 + 3) & mask);
                let c = hb.coc(3 * blk - 1);
                for k in [0u64, 1, 9, blk as u64, blk as u64 + 9, blk as u64 + 12, u64::MAX] {
                    assert_eq!(c.first_ge(k), (0..c.meta.n).map(|i| c.get(i) as u64).find(|&v| v >= k), "first_ge lg {lg} w {w} k {k}");
                }
            }
        }
    }
    // a flagged block whose offset runs past the pack (a view no `std` check passed) is read row by row, never sliced
    #[test] fn nul_block_past_the_pack_reads_rows() {
        let h = crate::testutil::Hand::new(6, &[(5, true)], |_| 0, |_, j| (j % 4) as u64);
        // 16 rows of 5 bits are the first 10 bytes, inside the 20 kept; the block's 40 are not
        let c = h.coc(16);
        let short = Coc { pack: &c.pack[..20], ..c };
        assert_eq!(short.nuls(), nuls_rows(&short));
        assert_eq!(short.first_nul(), Some(0));
    }
    // every u8 value and a null: residuals 1 ..= 256 under base -1, one bit wider than the element
    #[test] fn encode_nul_widens_past_the_element() {
        let mut x: alloc::vec::Vec<u8> = (0..=255).collect();
        x.push(0);
        let mut nul = [0u8; 33];
        nul[32] = 1;
        let o = crate::ffi::Sink::new(257, 1).expect("test: Sink allocation").write_nul(&crate::blocks::Blocks::dense(&x, 1), false, &nul).expect("test: Sink allocation")
            .expect("encode_nul: a write with no size test has an answer");
        let [m, p] = [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
        let c = crate::coc::view(&m, &p, 257).unwrap_or_else(|e| panic!("encode_nul: {e}"));
        assert_eq!((c.meta.nul(0), c.meta.w(0), c.meta.base[0]), (true, 9, -1));
        for i in 0..256 { assert_eq!((c.get(i), c.is_nul(i)), (i as i64, false), "row {i}") }
        assert!(c.is_nul(256));
        assert_eq!(crate::kwin::range(crate::key::SK_U8, &c), (0, 255));
    }
}
