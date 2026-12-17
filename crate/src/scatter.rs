#![forbid(unsafe_code)]
//! `scatter`, the primitive that writes data to computed positions (design §4, `Kernel.kscatter` in
//! Rel/Kernel/Scatter.lean): `out[ix[k]] := op(out[ix[k]], e[k])` in row order over `n` cells that start as `fill`, `op`
//! an `Op` constructor index (`scan::op_eval`); `last` (19) is the plain write. An index `>= n` is an error naming
//! it, never dropped; a composition that discards a row sends it to a spare cell and cuts that cell off (WHERE,
//! doc/finished/rel-kernels.md). Its `foR` arguments are read a block at a time (`blocks`) and its answer written by the encoder's
//! block step (`ffi::Sink`), so no column is decoded whole.
use alloc::{boxed::Box, format, string::String, vec::Vec};
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed};
use crate::blocks::{Blocks, Grid, Src};
use crate::enc::Producer;
use crate::ffi::Sink;
use crate::scan::{op_eval, op_word};

/// `Op.last`'s constructor index (Rel/Kernel/Op.lean), the plain write: the one op that moves a null.
pub const LAST: u8 = 19;
use crate::{lean, pod};


/// Rows `lo .. lo + nb` of `bl` as words, in `buf` (`16 * nb` bytes, 8-aligned) unless they lie in place.
fn rows<'s>(bl: &'s Blocks, lo: usize, nb: usize, buf: &'s mut [u8]) -> &'s [u64] {
    pod::cast(bl.block(0, lo, nb, 8, buf)).expect("qlean scatter: a block of words is misaligned")
}

/// `blocks` in one pass over `ix` and `e` where `ix`'s metadata orders its blocks (each block's greatest index at most the
/// next block's least): answer block `b` takes its rows from the `ix` blocks whose bounds meet its cells, found by binary
/// search on the metadata, and cuts them out of each decoded block by binary search. The answer block holding a block's
/// least index checks that block ascends; `None` where one does not (nothing is answered, the caller's general path runs).
/// The first error is the least row among the op's failures, which the answer blocks record, and the first index `>= n`.
fn ordered(op: u8, ix: &Blocks, e: &Blocks, n: usize, fill: u64) -> Option<Result<lean::O, String>> {
    let sp = (0..ix.nblk()).map(|k| ix.bounds(k)).collect::<Option<alloc::vec::Vec<_>>>()?;
    if sp.iter().any(|s| s.0 > s.1) || sp.windows(2).any(|w| w[0].1 > w[1].0) { return None }
    let (sc, fails) = (ix.blk().max(e.blk()), op_eval(op, 0, 0).is_err());
    let (bad, err) = (AtomicBool::new(false), AtomicUsize::new(usize::MAX));
    // a plain write through the positions `0 ..` puts block `b` of `e` at answer block `b` as it stands
    let t = |b: usize| match (ix.src, e.src) {
        (Src::Pos, Src::For(c)) if op == LAST && ix.lg() == crate::DEFAULT_LG && b < ix.nblk()
            && ix.span(b) == Grid { n, lg: crate::DEFAULT_LG }.span(b) && crate::enc::movable(&c, b, b, n, 8) => Some((c, b)),
        _ => None,
    };
    // an answer block no block of `ix` reaches holds `fill` on every cell: one word, no row written (`colConst`)
    let g = Grid { n, lg: crate::DEFAULT_LG };
    let k = |b: usize| { let (c0, nb) = g.span(b); let c1 = (c0 + nb) as u64;
        (sp.partition_point(|s| s.1 < c0 as u64) == sp.partition_point(|s| s.0 < c1)).then_some(fill as i64) };
    let o = match Sink::new(n, 8).and_then(|s| s.enc().answer(&crate::enc::Moving { t: &t, k: &k, f: |o: &mut [i64], i0: usize| {
        o.fill(fill as i64);
        let (c0, c1) = (i0 as u64, (i0 + o.len()) as u64);
        let (mut bi, mut be) = (pod::Scr::<u64, 0>::new(), pod::Scr::<u64, 0>::new());
        for k in sp.partition_point(|s| s.1 < c0)..sp.partition_point(|s| s.0 < c1) {
            let (lo, nb) = ix.span(k);
            // a width-0 block is its base on every row (no payload to read): under a plain write only its last row's
            // element stays, so WHERE's destinations, constant across a run of dropped rows, cost one word per block
            if let Src::For(c) = ix.src { if op == LAST && c.meta.w(k) == 0 && sp[k].0 == sp[k].1 {
                if (c0..c1).contains(&sp[k].0) { o[(sp[k].0 - c0) as usize] = rows(e, lo + nb - 1, 1, pod::bytes_mut(be.uninit(sc)))[0] as i64 }
                continue
            } }
            let is = rows(ix, lo, nb, pod::bytes_mut(bi.uninit(sc)));
            // a binary-search cut is sound only on rows this worker has itself seen ascend between the bounds the
            // search over `sp` trusted; another worker's check of the same block may not have run yet
            if !is.is_sorted() || (is[0], is[nb - 1]) != sp[k] { return bad.store(true, Relaxed) }
            let (r0, r1) = (is.partition_point(|&i| i < c0), is.partition_point(|&i| i < c1));
            let es = rows(e, lo + r0, r1 - r0, pod::bytes_mut(be.uninit(sc)));
            for (j, (&i, &x)) in is[r0..r1].iter().zip(es).enumerate() {
                if fails && op_eval(op, 0, x).is_err() { err.fetch_min(lo + r0 + j, Relaxed); continue }
                let c = &mut o[(i - c0) as usize]; *c = op_word(op, *c as u64, x) as i64
            }
        }
    }})) { Ok(o) => o, Err(m) => return Some(Err(m)) };
    if bad.load(Relaxed) { return None }
    // the first index `>= n`: in the first block reaching `n` (every earlier block was cut and seen below `n`), found by
    // position, since a block whose least index is `>= n` was cut by no answer block and nothing saw it ascend
    let kb = sp.partition_point(|s| s.1 < n as u64);
    let past = if kb < sp.len() {
        let (lo, nb) = ix.span(kb);
        let mut bi = pod::Scr::<u64, 0>::new();
        let is = rows(ix, lo, nb, pod::bytes_mut(bi.uninit(sc)));
        // none `>= n` here: the block's metadata disagrees with its rows, which the general path reads instead
        let r = is.iter().position(|&i| i >= n as u64)?;
        // cut by no answer block, so the rows before it were never seen (an op may fail there): the general path reads them
        if r > 0 && sp[kb].0 >= n as u64 { return None }
        Some((lo + r, is[r]))
    } else { None };
    let r = err.load(Relaxed);
    Some(match past {
        Some((p, i)) if p < r => Err(format!("scatter: index {i} at row {p} is not below n = {n}")),
        _ if r != usize::MAX => {
            let mut be = pod::Scr::<u64, 0>::new();
            let x = rows(e, r, 1, pod::bytes_mut(be.uninit(sc)))[0];
            Err(format!("scatter: {} at row {r}", op_eval(op, 0, x).expect_err("qlean scatter: a recorded failure fails again")))
        }
        _ => Ok(o),
    })
}

/// `kscatter` past its layout checks: `scatterWords op` of the rows of `ix` and `e` (one length), encoded as
/// `Coc.encode 8` (`Enc.foR`), which the encoder's block step writes byte for byte. An index whose metadata orders its
/// blocks is written in one pass (`ordered`). Else pass 1 reads `ix` a block at a time (and `e`, for an op that can fail)
/// for the first error, the rows of each answer block and whether `ix` ascends; pass 2 writes each answer block from its
/// rows alone, each cell `fill` folded under `op_word` over its rows.
/// Owner approvals (PLAN 6.10): S, one block decoded into an L1 scratch (8 KiB) counts as per block; V, an index that
/// does not ascend is grouped by answer block first (two passes, `m` rows of 8 bytes where the value packs with its
/// offset, else of 10, no dense array of `n` cells), each answer block then written in row order, so every cell folds
/// its rows under `op` in row order.
pub fn blocks(op: u8, ix: &Blocks, e: &Blocks, n: usize, fill: u64, nul: Option<&[u8]>) -> Result<lean::O, String> {
    // `ordered` writes no null bits, so a column with nulls takes the general path
    if nul.is_none() { if let Some(r) = ordered(op, ix, e, n, fill) { return r } }
    let g = Grid { n, lg: crate::DEFAULT_LG };
    let (lg, nbl, sc) = (g.lg, g.nblk(), ix.blk().max(e.blk()));
    // `Op.eval` fails on the element alone (`div`/`mod` by 0), never on the cell, so pass 1 finds the first failing row
    // from `e` without the cells; `e` is read here only for an op that can fail at all
    let fails = op_eval(op, 0, 0).is_err();
    // passes 1 and V run per chunk of `kc` blocks of `ix` on the pool: 32 chunks feed 24 threads at any row count, and
    // at least `2^16` rows a chunk keeps the chunks' answer block counts (`nbl + 1` words each) below the rows' bytes
    let kc = ix.nblk().div_ceil(32).max((1usize << 16) >> ix.lg()).max(1);
    let (nc, w1) = (ix.nblk().div_ceil(kc), nbl + 1);
    let (run, wide) = (crate::c::pool(), 8 * ix.n.div_ceil(nc.max(1)));
    // pass 1: `pre[c][b]`, chunk `c`'s rows in answer blocks before `b`; the first error row; whether each chunk ascends,
    // and its first and last index
    let mut pre = pod::zeros::<u32>("scatter", "the chunks' answer block counts", nc * w1)?;
    let (err, desc) = (AtomicUsize::new(usize::MAX), AtomicBool::new(false));
    let ends: Vec<AtomicU64> = (0..2 * nc).map(|_| AtomicU64::new(0)).collect();
    crate::c::run_map(run, pod::bytes_mut(&mut pre), nc, 4 * w1, crate::QLEAN_COST_ARITH, wide, &|c0, c1, o: &mut [u8]| {
        let ps = pod::cast_mut::<u32>(o).expect("qlean scatter: the chunk counts are misaligned");
        let (mut bi, mut be) = (pod::Scr::<u64, 0>::new(), pod::Scr::<u64, 0>::new());
        for (c, p) in (c0..c1).zip(ps.chunks_exact_mut(w1)) {
            let (mut asc, mut prev) = (true, 0u64);
            'rows: for k in c * kc..((c + 1) * kc).min(ix.nblk()) {
                let (lo, nb) = ix.span(k);
                let es: &[u64] = if fails { rows(e, lo, nb, pod::bytes_mut(be.uninit(sc))) } else { &[] };
                let is = rows(ix, lo, nb, pod::bytes_mut(bi.uninit(sc)));
                if k == c * kc { ends[2 * c].store(is[0], Relaxed) }
                if !fails && is.iter().fold(0u64, |m, &i| m.max(i)) < n as u64 {
                    for &i in is { (asc, prev) = (asc && prev <= i, i); p[(i >> lg) as usize + 1] += 1 }
                    continue
                }
                for (j, &i) in is.iter().enumerate() {
                    if i >= n as u64 || fails && op_eval(op, 0, es[j]).is_err() { err.fetch_min(lo + j, Relaxed); break 'rows }
                    (asc, prev) = (asc && prev <= i, i);
                    p[(i >> lg) as usize + 1] += 1;
                }
            }
            if !asc { desc.store(true, Relaxed) }
            ends[2 * c + 1].store(prev, Relaxed);
            for b in 0..nbl { p[b + 1] += p[b] }
        }
    });
    let mut sb = pod::Scr::<u64, 0>::new();
    match err.into_inner() {
        usize::MAX => {}
        r => {
            let i = rows(ix, r, 1, pod::bytes_mut(sb.uninit(sc)))[0];
            if i >= n as u64 { return Err(format!("scatter: index {i} at row {r} is not below n = {n}")) }
            let x = rows(e, r, 1, pod::bytes_mut(sb.uninit(sc)))[0];
            return Err(format!("scatter: {} at row {r}", op_eval(op, 0, x).expect_err("qlean scatter: a recorded failure fails again")))
        }
    }
    let asc = !desc.into_inner() && (1..nc).all(|c| ends[2 * c - 1].load(Relaxed) <= ends[2 * c].load(Relaxed));
    // `on`: the answer's null bits, `e`'s null bit `nul` scattered as `last` writes it, in row order (a cell keeps the
    // flag of the row it keeps); none where `e` has no null
    let on = match nul {
        None => None,
        Some(en) => {
            let mut on = pod::zeros::<u8>("scatter", "the answer's null bits", n.div_ceil(8))?;
            for (_, lo, nb) in ix.walk() {
                for (k, &i) in rows(ix, lo, nb, pod::bytes_mut(sb.uninit(sc))).iter().enumerate() {
                    let (c, bit) = (i as usize, 1u8 << (i & 7));
                    if crate::enc::is_nul(en, lo + k) { on[c >> 3] |= bit } else { on[c >> 3] &= !bit }
                }
            }
            Some(on)
        }
    };
    if asc {
        let s = Sink::new(n, 8)?.enc();
        // `at[b] .. at[b + 1]`: the rows answer block `b` takes, the chunks' counts summed
        let mut at = pod::zeros::<usize>("scatter", "the answer blocks' row starts", w1)?;
        for p in pre.chunks_exact(w1) { for (a, &x) in at.iter_mut().zip(p) { *a += x as usize } }
        // an ascending index hands answer block `b` the contiguous rows `at[b] .. at[b + 1]`, cut on `ix`'s own grid
        return Ok(s.write_nul(&|o: &mut [i64], i0: usize| {
            o.fill(fill as i64);
            let (b, mut bi, mut be) = (i0 >> lg, pod::Scr::<u64, 0>::new(), pod::Scr::<u64, 0>::new());
            for (_, _, r0, r1) in ix.tiles(at[b], at[b + 1]) {
                let (is, es) = (rows(ix, r0, r1 - r0, pod::bytes_mut(bi.uninit(sc))), rows(e, r0, r1 - r0, pod::bytes_mut(be.uninit(sc))));
                for (&i, &x) in is.iter().zip(es) { let c = &mut o[i as usize - i0]; *c = op_word(op, *c as u64, x) as i64 }
            }
        }, false, on.as_deref().unwrap_or(&[]))?.expect("qlean scatter: a write with no size test has an answer"))
    }
    // a value and its offset in one word where the value's distance from `base` leaves the offset its bits
    match e.word_span() {
        Some((base, bits)) if bits <= u64::BITS - LARGE => grouped::<(), LARGE>(op, ix, e, g, fill, &pre, kc, base, on.as_deref()),
        Some((base, bits)) if bits <= u64::BITS - OFF => grouped::<(), OFF>(op, ix, e, g, fill, &pre, kc, base, on.as_deref()),
        _ => grouped::<u16, OFF>(op, ix, e, g, fill, &pre, kc, 0, on.as_deref()),
    }
}

/// The bits of pass V's offset, a cell's place in its group of `2^OFF` cells.
const OFF: u32 = 16;
// Four times fewer concurrent write streams when the value leaves two more bits free.
const LARGE: u32 = 18;

/// A row of pass V, a value `x` and its offset: a word and its `Self`, the offset beside the value (`u16`), or both in the
/// word (`()`), `x - base` above the offset.
trait Side<const SHIFT: u32>: Copy + Send + Sync {
    /// `len` rows' words and sides in `b`, of `len * (8 + size_of::<Self>())` bytes or more
    fn split(b: &mut [u8], len: usize) -> (&mut [u64], &mut [Self]);
    fn parts(b: &[u8], len: usize) -> (&[u64], &[Self]);
    fn row(x: u64, off: u64, base: u64) -> (u64, Self);
    fn off(w: u64, s: Self) -> u64;
    fn val(w: u64, s: Self, base: u64) -> u64;
}

impl Side<OFF> for u16 {
    fn split(b: &mut [u8], len: usize) -> (&mut [u64], &mut [u16]) {
        let (v, p) = b[..10 * len].split_at_mut(8 * len);
        (pod::cast_mut(v).expect("qlean scatter: the values are misaligned"), pod::cast_mut(p).expect("qlean scatter: the offsets are misaligned"))
    }
    fn parts(b: &[u8], len: usize) -> (&[u64], &[u16]) {
        let (v, p) = b[..10 * len].split_at(8 * len);
        (pod::cast(v).expect("qlean scatter: the values are misaligned"), pod::cast(p).expect("qlean scatter: the offsets are misaligned"))
    }
    #[inline(always)] fn row(x: u64, off: u64, _: u64) -> (u64, u16) { (x, off as u16) }
    #[inline(always)] fn off(_: u64, s: u16) -> u64 { s as u64 }
    #[inline(always)] fn val(w: u64, _: u16, _: u64) -> u64 { w }
}

impl<const SHIFT: u32> Side<SHIFT> for () {
    // a slice of `()` has no storage: the boxed one allocates nothing, so leaking it leaks nothing
    fn split(b: &mut [u8], len: usize) -> (&mut [u64], &mut [()]) {
        (pod::cast_mut(&mut b[..8 * len]).expect("qlean scatter: the rows are misaligned"), Box::leak(alloc::vec![(); len].into_boxed_slice()))
    }
    fn parts(b: &[u8], len: usize) -> (&[u64], &[()]) {
        (pod::cast(&b[..8 * len]).expect("qlean scatter: the rows are misaligned"), &[(); usize::MAX][..len])
    }
    #[inline(always)] fn row(x: u64, off: u64, base: u64) -> (u64, ()) { (x.wrapping_sub(base) << SHIFT | (off & ((1 << SHIFT) - 1)), ()) }
    #[inline(always)] fn off(w: u64, _: ()) -> u64 { w & ((1 << SHIFT) - 1) }
    #[inline(always)] fn val(w: u64, _: (), base: u64) -> u64 { (w >> SHIFT).wrapping_add(base) }
}

/// Pass V of `blocks` and its write: `pre` pass 1's counts per chunk of `kc` blocks of `ix`, `on` the answer's null bits.
#[allow(clippy::too_many_arguments)]
fn grouped<S: Side<SHIFT>, const SHIFT: u32>(op: u8, ix: &Blocks, e: &Blocks, g: Grid, fill: u64, pre: &[u32], kc: usize, base: u64, on: Option<&[u8]>) -> Result<lean::O, String> {
    // a group of `2^gb` answer blocks holds the `2^SHIFT` cells an offset reaches
    let gb = SHIFT - crate::DEFAULT_LG;
    let (lg, blk, nbl, sc) = (g.lg, g.blk(), g.nblk(), ix.blk().max(e.blk()));
    let (nc, w1, w) = (ix.nblk().div_ceil(kc), nbl + 1, 8 + size_of::<S>());
    let row = |c: usize| if c * kc < ix.nblk() { ix.span(c * kc).0 } else { ix.n };
    let (run, wide) = (crate::c::pool(), 8 * ix.n.div_ceil(nc.max(1)));
    // V, per chunk: its rows grouped by answer block in row order in the chunk's own place of `vb`: first by group of
    // `2^SHIFT` cells straight into place (few streams), then each group by block through a scratch
    let mut vb = pod::try_uninit::<u64>("scatter", "the rows' values and offsets", (w * ix.n).div_ceil(8))?;
    let ng = nbl.div_ceil(1 << gb);
    crate::c::map_at(run, &mut pod::bytes_mut(&mut vb)[..w * ix.n], nc, &|c| w * row(c), crate::QLEAN_COST_COPY, wide, &|c0, c1, mut o: &mut [u8]| {
        let (mut bi, mut be, mut st, mut gc) = (pod::Scr::<u64, 0>::new(), pod::Scr::<u64, 0>::new(), pod::Scr::<u64, 0>::new(), alloc::vec![0u32; ng]);
        for c in c0..c1 {
            let len = row(c + 1) - row(c);
            let (here, rest) = core::mem::take(&mut o).split_at_mut(w * len);
            o = rest;
            let (v, p) = S::split(here, len);
            let pr = &pre[c * w1..(c + 1) * w1];
            for (k, q) in gc.iter_mut().enumerate() { *q = pr[k << gb] }
            for k in c * kc..((c + 1) * kc).min(ix.nblk()) {
                let (lo, nb) = ix.span(k);
                let (is, es) = (rows(ix, lo, nb, pod::bytes_mut(bi.uninit(sc))), rows(e, lo, nb, pod::bytes_mut(be.uninit(sc))));
                for (&i, &x) in is.iter().zip(es) { let q = &mut gc[(i >> SHIFT) as usize]; let (a, s) = S::row(x, i, base); (v[*q as usize], p[*q as usize], *q) = (a, s, *q + 1) }
            }
            for k in 0..ng {
                let (b0, b1) = (k << gb, ((k + 1) << gb).min(nbl));
                let (s0, s1) = (pr[b0] as usize, pr[b1] as usize);
                if s1 == s0 { continue }
                let (tv, tp) = S::split(pod::bytes_mut(st.uninit((w * (s1 - s0)).div_ceil(8))), s1 - s0);
                tv.copy_from_slice(&v[s0..s1]);
                tp.copy_from_slice(&p[s0..s1]);
                let mut bc = [0u32; 1 << (LARGE - crate::DEFAULT_LG)];
                bc[..b1 - b0].copy_from_slice(&pr[b0..b1]);
                for (&a, &s) in tv.iter().zip(tp.iter()) { let d = &mut bc[(S::off(a, s) >> lg) as usize]; (v[*d as usize], p[*d as usize], *d) = (a, s, *d + 1) }
            }
        }
    });
    let vb = pod::bytes(&vb);
    let parts: Vec<(&[u64], &[S])> = (0..nc).map(|c| S::parts(&vb[w * row(c)..w * row(c + 1)], row(c + 1) - row(c))).collect();
    Ok(Sink::new(g.n, 8)?.enc().write_nul(&|o: &mut [i64], i0: usize| {
        o.fill(fill as i64);
        let b = i0 >> lg;
        for (pr, &(v, p)) in pre.chunks_exact(w1).zip(&parts) {
            let r = pr[b] as usize..pr[b + 1] as usize;
            let it = v[r.clone()].iter().zip(&p[r]).map(|(&a, &s)| (S::off(a, s) as usize & (blk - 1), S::val(a, s, base)));
            if op == LAST { for (j, x) in it { o[j] = x as i64 } } else { for (j, x) in it { let c = &mut o[j]; *c = op_word(op, *c as u64, x) as i64 } }
        }
    }, false, on.unwrap_or(&[]))?.expect("qlean scatter: a write with no size test has an answer"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coc;
    use alloc::{vec, vec::Vec};

    /// `Kernel.scatterWords op is es n fill`: rows in order, each cell becoming `op_eval(op, cell, e)`; the first row whose
    /// index is not below `n`, or whose step fails, is the error. The word model `blocks` is tested against.
    fn words(op: u8, is: &[u64], es: &[u64], n: usize, fill: u64) -> Result<Vec<u64>, String> {
        let mut o = vec![fill; n];
        for (k, (&i, &x)) in is.iter().zip(es).enumerate() {
            if i >= n as u64 { return Err(format!("scatter: index {i} at row {k} is not below n = {n}")) }
            o[i as usize] = op_eval(op, o[i as usize], x).map_err(|s| format!("scatter: {s} at row {k}"))?;
        }
        Ok(o)
    }

    // `Op` constructor indices (Rel/Kernel/Op.lean)
    const DIV: u8 = 3;

    #[test] fn index_past_n_is_an_error() {
        assert_eq!(words(LAST, &[1, 5, 9], &[1, 2, 3], 3, 0), Err("scatter: index 5 at row 1 is not below n = 3".into()));
    }
    #[test] fn op_error_names_its_row() {
        assert_eq!(words(DIV, &[0, 0], &[5, 0], 1, 100), Err("scatter: Op.div: integer division by 0 at row 1".into()));
    }
    /// `Coc.encode 8` of `ws` as `(meta, pack)`, the form a `foR` argument holds
    fn enc(ws: &[u64]) -> [Vec<u8>; 2] {
        let o = Sink::new(ws.len(), 8).expect("test: Sink allocation").answer(&Blocks::dense(pod::bytes(ws), 8)).expect("test: Sink allocation");
        [0, 1].map(|i| o.borrow().field(i).bytes().to_vec())
    }
    fn answer(o: &lean::O) -> [Vec<u8>; 2] { [0, 1].map(|i| o.borrow().field(i).bytes().to_vec()) }
    fn run(op: u8, is: &[u64], es: &[u64], n: usize, fill: u64) -> Result<[Vec<u8>; 2], String> {
        let ([mi, pi], [me, pe]) = (enc(is), enc(es));
        let ci = coc::view(&mi, &pi, is.len()).unwrap_or_else(|e| panic!("test column does not view: {e}"));
        let ce = coc::view(&me, &pe, es.len()).unwrap_or_else(|e| panic!("test column does not view: {e}"));
        blocks(op, &Blocks::from(ci), &Blocks::from(ce), n, fill, None).map(|o| answer(&o))
    }
    /// The scatter bench (PLAN 6.10 scatter-once): `blocks` over 2^24 cells, 2^23 rows, ascending and unordered, `last`;
    /// `cargo test --release scatter::tests::bench -- --ignored --nocapture` prints the median wall time of each.
    #[test] #[ignore] fn bench() {
        extern crate std;
        let (n, m) = (1usize << 24, 1usize << 23);
        let es: Vec<u64> = (0..m as u64).map(|k| k * 3 + 1).collect();
        for (name, is) in [("asc", (0..m as u64).map(|k| 2 * k).collect::<Vec<_>>()), ("unordered", (0..m as u64).map(|k| (k * 7919) % n as u64).collect())] {
            let ([mi, pi], [me, pe]) = (enc(&is), enc(&es));
            let ci = coc::view(&mi, &pi, m).unwrap_or_else(|e| panic!("bench index does not view: {e}"));
            let ce = coc::view(&me, &pe, m).unwrap_or_else(|e| panic!("bench values do not view: {e}"));
            let mut ts: Vec<u128> = (0..15).map(|_| {
                let t = std::time::Instant::now();
                let o = blocks(LAST, &Blocks::from(ci), &Blocks::from(ce), n, 0, None).expect("bench scatter");
                core::hint::black_box(&o);
                t.elapsed().as_micros()
            }).collect();
            ts.sort();
            std::println!("scatter bench {name}: median {} us, min {} us", ts[7], ts[0]);
        }
    }
    // `blocks` against `words` on indices `ordered` answers (ascending, repeated, ending past `n`, sparse) and on ones it
    // hands back (a block out of order inside under ordered metadata), the answer or the first error alike
    #[test] fn ordered_is_words() {
        let (n, m) = (30000usize, 20000u64);
        let ups: Vec<u64> = (0..m).map(|k| k * 3 / 2).collect();
        let mut inside = ups.clone();
        inside.swap(5000, 5001);
        // rows 2048 .. 3072 (one `ix` block) descend over indices 3072 .. 4606, cells of two answer blocks: the second
        // takes rows from a block it does not hold the least index of
        let mut down = ups.clone();
        down[2048..3072].reverse();
        let cases = [ups.clone(), (0..m).map(|k| k / 7).collect(), (0..m).map(|k| if k < 19990 { k } else { n as u64 + k }).collect(),
                     (0..m / 100).map(|k| k * 297).collect(), inside, down, (0..m).map(|k| k * k % 29989).collect(),
                     // WHERE's destinations: constant runs across whole `ix` blocks (width 0), a kept stretch between
                     (0..m).map(|k| (k / 3000) * 2).collect(), (0..m).map(|k| k.clamp(7000, 9100) - 7000).collect()];
        let ess = [(0..m).map(|k| k + 1).collect::<Vec<u64>>(), (0..m).map(|k| if k == 12345 { 0 } else { k + 1 }).collect()];
        // the cases reach `ordered`: an ascending index is answered there, one descending inside a block is handed back
        let taken = |is: &[u64]| {
            let ([mi, pi], [me, pe]) = (enc(is), enc(&ess[0][..is.len()]));
            let ci = coc::view(&mi, &pi, is.len()).unwrap_or_else(|e| panic!("test column does not view: {e}"));
            let ce = coc::view(&me, &pe, is.len()).unwrap_or_else(|e| panic!("test column does not view: {e}"));
            ordered(LAST, &Blocks::from(ci), &Blocks::from(ce), n, 7).is_some()
        };
        assert!(taken(&cases[0]) && !taken(&cases[5]) && taken(&cases[7]) && taken(&cases[8]));
        for (c, is) in cases.iter().enumerate() {
            for es in &ess {
                for op in [LAST, DIV] {
                    let want = words(op, is, es, n, 7).map(|w| enc(&w));
                    assert_eq!(run(op, is, es, n, 7), want, "case {c} op {op}");
                }
            }
        }
    }
    // a plain write through the positions `0 .. m` moves the blocks of `e` that fill their answer block (3 blocks and a
    // tail; smooth and with low outliers); the answer is the bytes `words` encodes, which no block was moved into
    #[test] fn moved_blocks_are_words() {
        use crate::{enc::MOVED, testutil::{column, enc_words, parts}};
        use core::sync::atomic::Ordering::Relaxed;
        let n = 3500usize;
        for outliers in [false, true] {
            for m in [n, 3200, 1024, 700] {
                let es = column(m, outliers);
                let [me, pe] = enc_words(&es);
                let ce = coc::view(&me, &pe, m).unwrap_or_else(|e| panic!("test column does not view: {e}"));
                let (before, is) = (MOVED.load(Relaxed), (0..m as u64).collect::<Vec<_>>());
                let o = blocks(LAST, &Blocks::pos(m), &Blocks::from(ce), n, 7, None);
                // a block moves where `e`'s and the answer's rows agree: the whole blocks, and the tail when `m = n`
                assert!(MOVED.load(Relaxed) > before || m < 1024, "outliers {outliers} m {m}: no block moved");
                let want = words(LAST, &is, &es, n, 7).map(|w| enc_words(&w));
                assert_eq!(o.map(|o| parts(&o)), want, "outliers {outliers} m {m}");
            }
        }
    }
    // indices whose `ix` blocks are ordered by their metadata but scrambled inside, each block's cells spanning several
    // answer blocks (BitsTest's shape): every answer block must cut only rows of a block it has itself seen ascend
    #[test] fn scrambled_inside_ordered_blocks_is_words() {
        let mut s = 0x9e3779b97f4a7c15u64;
        let mut rnd = |b: u64| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (s >> 33) % b };
        for t in 0..40 {
            let (n, m) = (4000 + rnd(8000) as usize, 1000 + rnd(6000) as usize);
            let mut is: Vec<u64> = (0..m).map(|_| rnd(n as u64 + if t % 4 == 0 { 50 } else { 0 })).collect();
            is.sort();
            // scramble a window of one block, which keeps the block's least and greatest index
            let (b, nb) = (rnd(m.div_ceil(1024) as u64) as usize, 1024usize);
            let (lo, hi) = (b * nb, ((b + 1) * nb).min(m));
            for k in lo..hi { let j = lo + rnd((hi - lo) as u64) as usize; is.swap(k, j) }
            let es: Vec<u64> = (0..m as u64).map(|k| if t % 3 == 0 && k == m as u64 / 2 { 0 } else { k + 1 }).collect();
            for op in [LAST, DIV] {
                assert_eq!(run(op, &is, &es, n, 7), words(op, &is, &es, n, 7).map(|w| enc(&w)), "trial {t} op {op}");
            }
        }
    }
    // the first error in row order, the bounds and the op's alike, on an ascending and on an unordered index
    // several chunks (`kc` blocks of `ix` each): unordered with repeats, ascending across chunk ends, each chunk ascending
    // but not the whole, widths varying by block; and the first error the least row when chunks fail in either order
    #[test] fn chunked_is_words() {
        let (m, n) = (300_000usize, 200_000usize);
        let mut s = 0x9e3779b97f4a7c15u64;
        let mut rnd = || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); s >> 17 };
        let es: Vec<u64> = (0..m).map(|k| { let r = rnd(); if (k >> 10) % 3 == 0 { r & 0xff } else if (k >> 10) % 3 == 1 { r } else { 7 } }).collect();
        let un: Vec<u64> = (0..m).map(|_| rnd() % n as u64).collect();
        let asc: Vec<u64> = (0..m as u64).map(|k| k * 2 / 3).collect();
        let saw: Vec<u64> = (0..m as u64).map(|k| k % 70_000).collect();
        for is in [&un, &asc, &saw] {
            for op in [LAST, 0] { assert_eq!(run(op, is, &es, n, 5), words(op, is, &es, n, 5).map(|w| enc(&w))) }
            for (bad, zero) in [(250_000usize, 100_000usize), (90_000, 280_000)] {
                let mut is = is.clone();
                is[bad] = n as u64;
                let mut es = es.clone();
                es[zero] = 0;
                for op in [LAST, DIV] { assert_eq!(run(op, &is, &es, n, 5), Err(words(op, &is, &es, n, 5).unwrap_err()), "op {op} bad {bad}") }
            }
        }
    }
    // pass 1's counting loop (no failing op, every index below `n`) and the final `last` loop write what `words` writes:
    // empty input, `n = 0`, one block and several, repeated indices (the last write wins), the greatest index at `n - 1`
    // (counted) and at `n` (an error naming its row, first or last row of a block, first or later block), ops other than `last`
    #[test] fn counting_and_last_loops_are_words() {
        let un = |m: usize, n: usize| (0..m as u64).map(|k| k * 7919 % n as u64).collect::<Vec<_>>();
        let es = |m: usize| (0..m as u64).map(|k| if k % 997 == 5 { 0 } else { k + 1 }).collect::<Vec<_>>();
        for (m, n) in [(0usize, 0usize), (0, 5), (1, 1), (100, 10), (1024, 700), (1025, 1025), (5000, 3000), (3000, 5000)] {
            let is = if n == 0 { vec![] } else { un(m, n) };
            for op in [LAST, 0, DIV] { assert_eq!(run(op, &is, &es(m), n, 7), words(op, &is, &es(m), n, 7).map(|w| enc(&w)), "m {m} n {n} op {op}") }
        }
        // the answer's `i`th cell is the last row writing it, and one index at `n` is the error in every position
        assert_eq!(run(LAST, &[3, 3, 3], &[1, 2, 3], 4, 0), words(LAST, &[3, 3, 3], &[1, 2, 3], 4, 0).map(|w| enc(&w)));
        assert_eq!(run(LAST, &[0, 0, 0], &[1, 2, 3], 0, 0), Err("scatter: index 0 at row 0 is not below n = 0".into()));
        let (m, n) = (5000usize, 3000usize);
        for bad in [0usize, 1023, 1024, 2047, 2048, 4999] {
            for past in [n as u64, n as u64 + 1, u64::MAX >> 1] {
                let mut is = un(m, n);
                is[bad] = past;
                for op in [LAST, 0, DIV] { assert_eq!(run(op, &is, &es(m), n, 7), Err(words(op, &is, &es(m), n, 7).unwrap_err()), "bad {bad} past {past} op {op}") }
            }
        }
    }
    // a null of `e` is moved as a value under `last`: the answer's values and null bits are the rows' in row order, on an index
    // that ascends (pass 1's count, then the ascending write) and on one that does not (the grouped write)
    #[test] fn nullable_last_is_words() {
        let (m, n) = (5000usize, 3000usize);
        let es: Vec<u64> = (0..m as u64).map(|k| k + 1).collect();
        let is_nul = |k: usize| k % 3 == 1;
        let en: Vec<u8> = (0..m.div_ceil(8)).map(|b| (0..8).fold(0u8, |a, j| a | ((b * 8 + j < m && is_nul(b * 8 + j)) as u8) << j)).collect();
        for is in [(0..m as u64).map(|k| k * 3 / 5).collect::<Vec<_>>(), (0..m as u64).map(|k| k * 7919 % n as u64).collect()] {
            let (mut w, mut on) = (vec![0u64; n], vec![0u8; n.div_ceil(8)]);
            for (k, (&i, &x)) in is.iter().zip(&es).enumerate() {
                w[i as usize] = x;
                if is_nul(k) { on[i as usize >> 3] |= 1 << (i & 7) } else { on[i as usize >> 3] &= !(1 << (i & 7)) }
            }
            let want = Sink::new(n, 8).expect("test: Sink allocation").enc().write_nul(&Blocks::dense(pod::bytes(&w), 8), false, &on)
                .expect("test: write_nul").expect("test: no size test");
            let ([mi, pi], [me, pe]) = (enc(&is), enc(&es));
            let ci = coc::view(&mi, &pi, m).unwrap_or_else(|e| panic!("test column does not view: {e}"));
            let ce = coc::view(&me, &pe, m).unwrap_or_else(|e| panic!("test column does not view: {e}"));
            let o = blocks(LAST, &Blocks::from(ci), &Blocks::from(ce), n, 0, Some(&en)).expect("nullable scatter");
            assert_eq!(answer(&o), answer(&want));
        }
    }
    // the fit test at its boundary (distances of 48 bits pack, of 49 do not), and both of pass V's row forms against
    // `words` on an unordered index over several groups of `2^OFF` cells, repeated indices, values negative, spanning the
    // `i64` ends, in steps, all one, and positions; a dense source has no metadata and takes the split form
    #[test] fn packed_and_split_rows_are_words() {
        let (m, n) = (200_000usize, (1usize << LARGE) + 150_000);
        let mut s = 0x9e3779b97f4a7c15u64;
        let mut rnd = |b: u64| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (s >> 16) % b };
        let is: Vec<u64> = (0..m).map(|_| rnd(n as u64)).collect();
        // `lo + d` with `d` in `0 .. span`, both ends in every block: the bound is each block's least plus its whole width
        let mut col = |lo: i64, span: u64, step: u64| (0..m).map(|k| {
            let d = match k % crate::BLK { 0 => 0, 1 => 1.min(span - 1), 2 => span - 1, _ => rnd(span) };
            (lo as u64).wrapping_add(step * d)
        }).collect::<Vec<u64>>();
        // name, rows, the encoder's step, whether they pack
        let cases = [
            ("46 bits", col(0, 1 << 46, 1), 1, true), ("47 bits", col(0, 1 << 47, 1), 1, true),
            ("48 bits", col(0, 1 << 48, 1), 1, true), ("49 bits", col(0, (1 << 48) + 1, 1), 1, false),
            ("48 bits, negative", col(-(1 << 47), 1 << 48, 1), 1, true), ("48 bits to i64::MAX", col(i64::MAX - (1 << 48) + 1, 1 << 48, 1), 1, true),
            ("48 bits from i64::MIN + 1", col(i64::MIN + 1, 1 << 48, 1), 1, true), ("whole words", col(i64::MIN + 1, u64::MAX - 1, 1), 1, false),
            ("40 bits in steps", col(-5_000_000, 1 << 20, 1 << 20), 1 << 20, true), ("50 bits in steps", col(-5_000_000, 1 << 20, 1 << 30), 1 << 30, false),
            ("one value", col(-7, 1, 1), 1, true),
        ];
        let [mi, pi] = enc(&is);
        let ci = coc::view(&mi, &pi, m).unwrap_or_else(|e| panic!("test column does not view: {e}"));
        for (name, es, step, packs) in &cases {
            let sink = Sink::new(m, 8).expect("test: Sink allocation").enc().step(*step).expect("test: a step");
            let [me, pe] = answer(&sink.answer(&Blocks::dense(pod::bytes(es), 8)).expect("test: Sink allocation"));
            let ce = coc::view(&me, &pe, m).unwrap_or_else(|e| panic!("test column does not view: {e}"));
            assert_eq!(ce.meta.step, *step, "{name}");
            let bits = Blocks::from(ce).word_span().map(|s| s.1);
            assert_eq!(bits.is_some_and(|b| b <= u64::BITS - OFF), *packs, "{name}: {bits:?} bits");
            for op in [LAST, 0] {
                let o = blocks(op, &Blocks::from(ci), &Blocks::from(ce), n, 5, None).map(|o| answer(&o));
                assert!(o == words(op, &is, es, n, 5).map(|w| enc(&w)), "{name} op {op}");
            }
        }
        assert_eq!(Blocks::pos(0).word_span(), Some((0, 0)));
        assert_eq!(Blocks::pos((1 << 20) + 1).word_span(), Some((0, 21)));
        let pos: Vec<u64> = (0..m as u64).collect();
        assert_eq!(Blocks::dense(pod::bytes(&pos), 8).word_span(), None);
        for op in [LAST, 0] {
            for e in [Blocks::pos(m), Blocks::dense(pod::bytes(&pos), 8)] {
                let o = blocks(op, &Blocks::from(ci), &e, n, 5, None).map(|o| answer(&o));
                assert!(o == words(op, &is, &pos, n, 5).map(|w| enc(&w)), "positions op {op}");
            }
        }
    }
    // block 1's metadata puts its least index at `n`, so no answer block cuts it, while its rows start below `n` (they wrap
    // under the base at width 64): the zero divisor on its first row precedes its first index `>= n`
    #[test] fn lying_least_index_keeps_the_earlier_op_error() {
        use crate::testutil::Hand;
        let (m, n) = (2048usize, 3000u64);
        let is: Vec<u64> = (0..m as u64).map(|k| if k < 1024 { k } else if k == 1024 { 5 } else { n + (k - 1025) }).collect();
        let base = [0i64, n as i64];
        let h = Hand::new(crate::DEFAULT_LG, &[(10, false), (64, false)], |b| base[b], |b, j| is[b * 1024 + j].wrapping_sub(base[b] as u64));
        // `Hand`'s own `maxv` of block 1 wraps below its base, which `ordered` refuses before reading a row
        let mx = [1023i64, n as i64 + 1022];
        let mut ci = h.coc(m);
        ci.meta.maxv = &mx;
        let ix = Blocks::from(ci);
        assert_eq!(ix.bounds(1), Some((n, n + 1022)));
        let mut buf = vec![0u8; 8 * m];
        assert_eq!(ix.range(0, m, 8, &mut buf), pod::bytes(&is));
        let es: Vec<u64> = (0..m as u64).map(|k| if k == 1024 { 0 } else { k + 1 }).collect();
        let [me, pe] = enc(&es);
        let ce = coc::view(&me, &pe, m).unwrap_or_else(|e| panic!("test column does not view: {e}"));
        for op in [DIV, LAST] {
            let got = blocks(op, &ix, &Blocks::from(ce), n as usize, 7, None).map(|o| answer(&o));
            assert_eq!(got, words(op, &is, &es, n as usize, 7).map(|w| enc(&w)), "op {op}");
        }
    }
    #[test] fn empty_input_is_the_fill() {
        for n in [0usize, 5, 3000] {
            for op in [LAST, DIV] {
                let want = Ok(enc(&vec![7; n]));
                assert_eq!(run(op, &[], &[], n, 7), want, "n {n} op {op}");
                let before = crate::enc::KONST.load(Relaxed);
                assert_eq!(blocks(op, &Blocks::pos(0), &Blocks::pos(0), n, 7, None).map(|o| answer(&o)), want, "positions, n {n} op {op}");
                // every block untouched: each written as the one word `fill` from no row
                assert!(n == 0 || crate::enc::KONST.load(Relaxed) >= before + n.div_ceil(1024), "n {n} op {op}: a fill block was packed row by row");
            }
        }
    }
    // one row with an index at `n` and a zero divisor, on an ascending index (`ordered`) and an unordered one
    // indices in block 1 only, and in blocks 0 and 2 only: the blocks no index reaches are the fill from no row, the
    // others the rows `words` writes
    #[test] fn unreached_blocks_are_the_fill() {
        let n = 3 * 1024 + 7;
        for is in [vec![1030u64, 1500, 2047], vec![3, 900, 2048, 2900]] {
            let es: Vec<u64> = (0..is.len() as u64).map(|k| k + 5).collect();
            for op in [LAST, DIV] {
                let before = crate::enc::KONST.load(Relaxed);
                assert_eq!(run(op, &is, &es, n, 7), words(op, &is, &es, n, 7).map(|w| enc(&w)), "{is:?} op {op}");
                // `is` is one `ix` block, so a block is reached when it meets that block's bounds (min, max)
                let (lo, hi) = (is[0] as usize / 1024, *is.last().unwrap() as usize / 1024);
                let unreached = (0..n.div_ceil(1024)).filter(|b| *b < lo || *b > hi).count();
                let got = crate::enc::KONST.load(Relaxed) - before;
                assert!(got >= unreached, "{is:?} op {op}: {got} of {unreached} unreached blocks written as one word");
            }
        }
    }
    #[test] fn index_error_wins_on_its_row() {
        let (m, n, k) = (3000usize, 5000usize, 2999usize);
        for mut is in [(0..m as u64).collect::<Vec<_>>(), (0..m as u64).map(|j| j * 7919 % m as u64).collect()] {
            is[k] = n as u64;
            let es: Vec<u64> = (0..m).map(|j| if j == k { 0 } else { j as u64 + 1 }).collect();
            assert_eq!(run(DIV, &is, &es, n, 7), Err(format!("scatter: index {n} at row {k} is not below n = {n}")));
        }
    }
    #[test] fn blocks_errors_are_words_errors() {
        let n = 5000usize;
        let es: Vec<u64> = (0..3000u64).map(|k| if k == 1500 { 0 } else { k + 1 }).collect();
        for bad in [1000u64, 2100] {
            for is in [(0..3000u64).collect::<Vec<_>>(), (0..3000u64).map(|k| (k * 7919) % 3000).collect()] {
                let is: Vec<u64> = is.iter().enumerate().map(|(k, &i)| if k as u64 == bad { n as u64 + 3 } else { i }).collect();
                for op in [LAST, DIV] {
                    let want = words(op, &is, &es, n, 0).unwrap_err();
                    assert_eq!(run(op, &is, &es, n, 0), Err(want), "op {op} bad {bad}");
                }
            }
        }
    }
}
