#![forbid(unsafe_code)]
//! Column (a), sort.rs: keys and their range (A19), the grades (A20–A22), pair and id grouping (A23–A24), symbol
//! sorts and groups (A25–A26). The `qlean_sort_*` entries unbox and allocate and stay C (§1).
//! A grade answers into `out: &mut [i64]` of `n`; `kind` is sort.rs's `SK_*`.
use alloc::string::String;
use alloc::vec::Vec;
use crate::blocks::{Blocks, Src};

use core::ops::Range;
use crate::c::{map_at, run_map, shared, Runner, Shared};
use crate::coc::{lanes, Coc};
use crate::key::{self, Keys, Pass, SK_C8, SK_I8, SK_I16, SK_I32, SK_I64, SK_U64, SK_U8};
use crate::pod::Elt;
use crate::{kwin, pod, QLEAN_COST_ARITH};

/// sort.rs `ksrc`: the keys of a dense payload `p` or of an encoded column `c`, `n` of them.
#[derive(Clone, Copy)]
pub struct Ksrc<'a> { pub kind: u8, pub p: &'a [u8], pub c: Option<Coc<'a>>, pub n: usize }

// ---- A19: sort.rs (key_flip, keys_blk_foR, kwin_* are kwin.rs, B11) ----
/// sort.rs:`SK_MM_*`: the least and greatest key in four independent accumulators, because one `lo`/`hi` pair makes the
/// compare a loop-carried chain a cycle long per element (measured in sort.rs, kept for the same reason).
pub struct Mm { lo: [u64; 4], hi: [u64; 4] }
impl Mm {
    fn new() -> Self { Mm { lo: [!0; 4], hi: [0; 4] } }
    #[inline(always)]
    fn four(&mut self, v: [u64; 4]) { for j in 0..4 { self.lo[j] = self.lo[j].min(v[j]); self.hi[j] = self.hi[j].max(v[j]) } }
    #[inline(always)]
    fn one(&mut self, v: u64) { self.lo[0] = self.lo[0].min(v); self.hi[0] = self.hi[0].max(v) }
    fn done(&self) -> (u64, u64) { (self.lo.into_iter().min().unwrap(), self.hi.into_iter().max().unwrap()) }
}
/// sort.rs `keys_range`: the same reduction over keys already written; `(0, 0)` for none.
pub fn keys_range(k: &[u64]) -> (u64, u64) {
    let (mut m, mut c) = (Mm::new(), k.chunks_exact(4));
    if k.is_empty() { return (0, 0) }
    for v in c.by_ref() { m.four([v[0], v[1], v[2], v[3]]) }
    for &v in c.remainder() { m.one(v) }
    m.done()
}
/// sort.rs:`SK_DENSE_BLK`: keys `[at, at + k.len())` of a dense payload.
pub struct Blk<'k> { at: usize, k: &'k mut [u64] }
impl Pass for Blk<'_> {
    type Out = ();
    #[inline(always)]
    fn run<K: Keys>(self, mut s: K, _: usize) { for (j, o) in self.k.iter_mut().enumerate() { *o = s.at(self.at + j) } }
}
impl<'a> Ksrc<'a> {
    /// This source's grid: the column's own blocks, or the writer's for a dense payload.
    pub fn grid(&self) -> Blocks<'a> { self.c.map_or(Blocks::new(Src::Dense(self.p), self.n), Blocks::from) }
    /// sort.rs `ksrc_blk`: block `b`'s keys into `k` (`grid().blk()` long); answers their count. A dense payload of any
    /// kind that is not an element kind (`SK_KEY`) is read as keys already.
    pub fn blk(&self, b: usize, k: &mut [u64]) -> usize {
        let (at, cnt) = self.grid().span(b);
        match &self.c {
            Some(c) => kwin::keys_blk(self.kind, c, b, &mut k[..cnt]),
            None => key::each(self.kind, &self.p[..key::bytes(self.kind, self.n).expect("ksrc_blk: dense kind")], self.n, Blk { at, k: &mut k[..cnt] })
                .unwrap_or_else(|| panic!("ksrc_blk: the payload of kind {} is misaligned", self.kind)),
        }
        cnt
    }
    /// sort.rs `ksrc_range`: off the block metadata for a pack, one pass over the keys for a dense payload;
    /// `(u64::MAX, 0)` for none, which is what the C's untouched accumulators answered.
    pub fn range(&self) -> (u64, u64) {
        if let Some(c) = &self.c { return kwin::range(self.kind, c) }
        if self.n == 0 { return (!0, 0) }
        key::each(self.kind, &self.p[..key::bytes(self.kind, self.n).expect("ksrc_range: dense kind")], self.n, key::Range)
            .unwrap_or_else(|| panic!("ksrc_range: the payload of kind {} is misaligned", self.kind))
    }
}

// ---- A20: sort.rs ----
/// sort.rs:`SK_KSRC_EACH`, a block at a time over the blocks `bs` (one chunk of a pass cut across the pool): `f(i, keys)`
/// for the keys `i ..` in order. A key array is read in place; a pack or a dense payload of elements goes through
/// `Ksrc::blk`, so an encoded column's keys never exist whole.
#[inline(always)]
pub fn ksrc_part(s: &Ksrc, bs: Range<usize>, mut f: impl FnMut(usize, &[u64])) {
    let g = s.grid();
    if s.c.is_none() && s.kind == key::SK_KEY {
        let k = crate::pod::cast::<u64>(s.p).expect("ksrc_part: the key array is misaligned");
        for b in bs { let (at, cnt) = g.span(b); f(at, &k[at..at + cnt]) }
    } else {
        let mut st = pod::Scr::<u64>::new();
        let kb = st.uninit(g.blk());
        for b in bs { let c = s.blk(b, kb); f(g.span(b).0, &kb[..c]) }
    }
}
/// sort.rs `grade_runs`: the grade when the keys are a few ascending runs; false = not that shape. A run in the
/// asked-for order answers the identity, one strictly the other way the reversed identity (strictly: `2 2 1` is
/// non-increasing but its ascending grade is `2 0 1`, so a tie inside a descending run has to reach the sort).
pub fn grade_runs(k: &[u64], desc: bool, out: &mut [i64]) -> bool {
    let n = k.len();
    if k.windows(2).all(|w| if desc { w[1] <= w[0] } else { w[1] >= w[0] }) { for (i, o) in out[..n].iter_mut().enumerate() { *o = i as i64 } return true }
    if k.windows(2).all(|w| if desc { w[1] > w[0] } else { w[1] < w[0] }) { for (i, o) in out[..n].iter_mut().enumerate() { *o = (n - 1 - i) as i64 } return true }
    false
}
/// sort.rs:`SK_COUNT_MAX`: a counting table past this many buckets costs two cache misses an element to save a pass.
pub const SK_COUNT_MAX: u64 = 1 << 16;
/// sort.rs:`SK_COUNTABLE`: a table with one bucket per key is affordable (within twice the column and in cache).
pub fn sk_countable(span: u64, n: usize) -> bool { span < n as u64 * 2 + 1024 && span < SK_COUNT_MAX }
/// How many chunks a grade's counting passes cut its `n` rows into, whole blocks of `bl`: one a pool thread where the
/// pool would split a pass over them, each at least four times the `nb` counters it carries. Every pass is stable, so
/// the grade does not depend on it, only the time does.
fn chunks(run: Runner, n: usize, bl: usize, nb: usize) -> usize {
    // the runner's own answer, the slice count of an empty pass of this size: a serial runner or a declined split says 1
    let w = map_at(run, &mut [0u8; 0][..], n, &|_| 0, QLEAN_COST_ARITH, 8, &|_, _, _: &mut [u8]| {}) as usize;
    w.min(n / (4 * nb)).min(n.div_ceil(bl)).max(1)
}
/// The blocks of chunk `k` of `ch` of `s`.
fn part(s: &Ksrc, ch: usize, k: usize) -> Range<usize> { let (a, b) = crate::pool::cut(s.grid().nblk(), ch as u32, k as u32); a..b }
/// Counters `c` (`ch` rows of `len`, chunk `k`'s count of digit `v` at `k * len + v`) turned in place into each chunk's
/// first slot for each digit, digit-major: chunk `k`'s rows of digit `v` land after every earlier chunk's, which keeps
/// a pass stable however it is cut. Only the first `nb` digits can be nonzero.
fn starts<T: Elt>(c: &mut [T], len: usize, nb: usize) {
    let mut at = 0;
    for v in 0..nb { for k in 0..c.len() / len { let x = &mut c[k * len + v]; let t = x.bits(); *x = T::wrap(at); at += t } }
}
/// `f(k, row)` for each chunk `k` and its own row of `len` counters in `c`, the chunks across the pool (`wide` bytes each).
fn chunked<T: Elt>(run: Runner, c: &mut [T], len: usize, wide: usize, f: &(impl Fn(usize, &mut [T]) + Sync)) {
    let ch = c.len() / len;
    // one chunk runs here, inlined: through the runner's slice it cost 6-27% at one thread
    if ch == 1 { return f(0, c) }
    map_at(run, c, ch, &|k| k * len, QLEAN_COST_ARITH, wide, &|lo, hi, o: &mut [T]| for k in lo..hi { f(k, &mut o[(k - lo) * len..][..len]) });
}
/// The slot a counter holds, which it then moves past.
#[inline(always)]
fn bump<T: Elt>(x: &mut T) -> usize { let r = x.bits() as usize; *x = T::wrap(r as u64 + 1); r }
/// One bucket per value of `d(key)`: a single stable pass, no comparisons, each chunk of rows (`chunks`) counted and
/// then written by one worker. `d` is recomputed from the key, not read out of an array: the subtraction is one
/// instruction, the array eight bytes an element written once and read twice.
/// `N` is the table length when it is one of the literals `grade_count` picks (0 = `nb`): `d(k) < nb <= N`, so masking
/// the index with `N - 1` changes nothing and lets the compiler see the index is in range (no bounds check).
pub fn count<C: Elt, const N: usize>(run: Runner, s: &Ksrc, nb: usize, rank: bool, d: impl Fn(u64) -> u64 + Sync + Copy, out: &mut [i64]) -> Result<Vec<u64>, String> {
    // Every closure is `move` and names `N` itself: a pass may run out of line (a pool slice), where a captured
    // reference is reloaded each element and a captured length is no constant, so the bounds check stays.
    let len = if N == 0 { nb } else { N };
    let ix = move |x: u64| d(x) as usize & if N == 0 { usize::MAX } else { N - 1 };
    let tab = move || if N == 0 { nb } else { N };
    let ch = chunks(run, s.n, s.grid().blk(), len);
    let wide = s.n / ch * 8;
    let mut cnt = pod::zeros::<C>("asc", "a counting sort's buckets", ch * len)?;
    chunked(run, &mut cnt, len, wide, &move |k, c| { let c = &mut c[..tab()]; ksrc_part(s, part(s, ch, k), |_, ks| for &x in ks { let c = &mut c[ix(x)]; *c = C::wrap(c.bits() + 1) }) });
    starts(&mut cnt, len, nb);
    let o = shared(out);
    // the rank is where the grade would have put `i`: the same counter, stored the other way
    if rank { chunked(run, &mut cnt, len, wide, &move |k, c| { let c = &mut c[..tab()]; ksrc_part(s, part(s, ch, k), |at, ks| for (i, &x) in (at..).zip(ks) { i64::put(&o[i], bump(&mut c[ix(x)]) as i64) }) }) }
    else { chunked(run, &mut cnt, len, wide, &move |k, c| { let c = &mut c[..tab()]; ksrc_part(s, part(s, ch, k), |at, ks| for (i, &x) in (at..).zip(ks) { i64::put(&o[bump(&mut c[ix(x)])], i as i64) }) }) }
    // the last chunk's counters moved past every row of their bucket and the buckets before
    pod::collect_of("asc", "a counting sort's bucket ends", nb, cnt[(ch - 1) * len..][..nb].iter().map(|c| c.bits()))
}
/// `count` at the table length that holds `nb` buckets: 256, 4096 or 65536 (what `sk_countable` allows), else `nb`.
pub fn count_by<C: Elt>(run: Runner, s: &Ksrc, nb: usize, rank: bool, d: impl Fn(u64) -> u64 + Sync + Copy, out: &mut [i64]) -> Result<Vec<u64>, String> {
    if nb <= 256 { count::<C, 256>(run, s, nb, rank, d, out) }
    else if nb <= 4096 { count::<C, 4096>(run, s, nb, rank, d, out) }
    else if nb <= 65536 { count::<C, 65536>(run, s, nb, rank, d, out) }
    else { count::<C, 0>(run, s, nb, rank, d, out) }
}
/// sort.rs `grade_count`: counting sort over the key span `span`; `rank` answers ranks instead of the grade. Returns the
/// histogram as running totals: bucket `v` is the rows of the order before `ends[v]` and at or past `ends[v - 1]`.
pub fn grade_count(run: Runner, s: &Ksrc, mn: u64, mx: u64, desc: bool, rank: bool, span: u64, out: &mut [i64]) -> Result<Vec<u64>, String> {
    let nb = span as usize + 1;
    match (s.n <= u32::MAX as usize, desc) {
        (true, true) => count_by::<u32>(run, s, nb, rank, move |k| mx - k, out),
        (true, false) => count_by::<u32>(run, s, nb, rank, move |k| k - mn, out),
        (false, true) => count_by::<usize>(run, s, nb, rank, move |k| mx - k, out),
        (false, false) => count_by::<usize>(run, s, nb, rank, move |k| k - mn, out),
    }
}
/// sort.rs `grade_perm`: the keys are a permutation of `mn ..= mx`; false = they are not. Inverting the permutation
/// reads each element once and writes each answer once; `seen` is a bitmap (125 KB at a million, stays in L2) and a
/// column that is not a permutation exits at its first repeated key. Under `rank` the answer is the narrowed key itself.
pub fn grade_perm(s: &Ksrc, mn: u64, mx: u64, desc: bool, rank: bool, out: &mut [i64]) -> Result<bool, String> {
    let mut seen = pod::zeros::<u64>("asc", "a permutation test's bitmap", s.n.div_ceil(64))?;
    let (mut st, mut ok, bl) = (pod::Scr::<u64>::new(), true, s.grid().blk());
    let kb = st.uninit(bl);
    'blocks: for b in 0..s.n.div_ceil(bl) {
        let cnt = s.blk(b, kb);
        for j in 0..cnt {
            let v = if desc { mx - kb[j] } else { kb[j] - mn }; // <= span == n-1, so `seen` holds it
            let w = &mut seen[(v >> 6) as usize];
            if (*w >> (v & 63)) & 1 != 0 { ok = false; break 'blocks }
            *w |= 1 << (v & 63);
            if rank { out[b * bl + j] = v as i64 } else { out[v as usize] = (b * bl + j) as i64 }
        }
    }
    Ok(ok)
}
/// sort.rs `sk_digit`: the radix digit width for `bits`-bit keys and `n` of them: 8 below 65536 elements (the
/// counter table is then the larger array), 14 above 48 bits, else the narrowest digit that takes the same number of
/// passes, rounded up into the closed set 10, 13, 16 (each a literal in `grade_radix`, so `nb` and `mask` are constants).
pub fn sk_digit(bits: u32, n: usize) -> u32 {
    if n < 65536 { return 8 }
    if bits > 48 { return 14 }
    let np = bits.div_ceil(16);
    let dig = bits.div_ceil(np);
    if dig <= 10 { 10 } else if dig <= 13 { 13 } else { 16 }
}
/// What an ascending grade leaves beside (or instead of) `out` that gives the sorted keys with no gather.
pub enum Keyed {
    /// The radix's records, answer row `i` in word `i` as `(key - mn) << ixb | row`: the grade too, `out` unwritten.
    Records { w: Vec<u64>, ixb: u32, mn: u64 },
    /// The counting sort's running totals (`grade_count`), bucket `v` the key `mn + v`; the grade is in `out`.
    Counts { ends: Vec<u64>, mn: u64 },
}
/// The bits of a row index below `n` (`n >= 2`).
fn index_bits(n: usize) -> u32 { 64 - (n as u64 - 1).leading_zeros() }

/// sort.rs `grade_radix`: LSD radix grade of the keys' distances from `base`, `k - base`, or `base - k` when `DESC`
/// (`n >= 2`, `span` their range); `DESC` a literal, so the distance is one subtraction in every pass.
/// Every digit's histogram is taken in one read of the keys, which names the surviving passes first: the last writes
/// only the answer, and once what is left of the key fits beside the index (`ixb` bits) the two travel as one word.
/// `CARRY` (the whole distance beside the index, `span`'s bits + `index_bits(n)` <= 64): every pass moves those words
/// and they are the answer; `out` is not written. Else the answer is empty.
pub fn grade_radix<const DESC: bool, const CARRY: bool>(run: Runner, s: &Ksrc, span: u64, base: u64, out: &mut [i64]) -> Result<Vec<u64>, String> {
    let (bits, wid) = (64 - span.leading_zeros(), sk_digit(64 - span.leading_zeros(), s.n));
    if s.n > u32::MAX as usize { return radix::<usize, 0, DESC, CARRY>(run, s, wid, bits, base, out) }
    match wid {
        16 => radix::<u32, 16, DESC, CARRY>(run, s, wid, bits, base, out),
        14 => radix::<u32, 14, DESC, CARRY>(run, s, wid, bits, base, out),
        13 => radix::<u32, 13, DESC, CARRY>(run, s, wid, bits, base, out),
        10 => radix::<u32, 10, DESC, CARRY>(run, s, wid, bits, base, out),
        _ => radix::<u32, 0, DESC, CARRY>(run, s, wid, bits, base, out),
    }
}
/// `D` is the digit width as a literal (0 = run-time `wid`), so the common widths compile to constants. Each pass cuts
/// its rows into `chunks`, each counted and then written in row order by one worker, at the slots `starts` gives it.
pub fn radix<T: Elt + Shared, const D: u32, const DESC: bool, const CARRY: bool>(run: Runner, s: &Ksrc, wid: u32, bits: u32, base: u64, out: &mut [i64]) -> Result<Vec<u64>, String> {
    let n = s.n;
    // as in `count`: closures are `move` and read the digit off `D`, so a literal width stays a constant out of line
    let dig = move || if D == 0 { wid } else { D };
    let (nb, mask) = (1usize << dig(), (1u64 << dig()) - 1);
    let tab = move || 1usize << dig();
    let dg0 = dig;
    let dig = dig();
    let np = bits.div_ceil(dig) as usize;
    let ixb = index_bits(n); // n >= 2: a run answered above
    let d = move |k: u64| if DESC { base.wrapping_sub(k) } else { k.wrapping_sub(base) };
    let (bl, ch) = (s.grid().blk(), chunks(run, n, s.grid().blk(), nb));
    let (wide, rows) = (n / ch * 8, move |k: usize| { let b = part(s, ch, k); b.start * bl..(b.end * bl).min(n) });
    // chunk `k`'s count of digit `p` at `(k * np + p) * nb`
    let mut cnt = pod::zeros::<T>("asc", "a radix sort's digit counts", ch * np * nb)?;
    let v0 = { let mut st = pod::Scr::<u64>::new(); let kb = st.uninit(s.grid().blk()); s.blk(0, kb); d(kb[0]) };
    // one loop per digit over a block that is in L1, not np updates an element: the shift is a constant of its loop
    chunked(run, &mut cnt, np * nb, wide, &move |k, cs| ksrc_part(s, part(s, ch, k), |_, ks| for (p, c) in cs.chunks_exact_mut(1 << dg0()).enumerate() {
        let c = &mut c[..tab()];
        for &k in ks { let x = &mut c[((d(k) >> (p as u32 * dg0())) & ((1 << dg0()) - 1)) as usize]; *x = T::wrap(x.bits() + 1) }
    }));
    let all = |p: usize| (0..ch).map(|k| cnt[(k * np + p) * nb + ((v0 >> (p as u32 * dig)) & mask) as usize].bits()).sum::<u64>();
    let act: alloc::vec::Vec<usize> = (0..np).filter(|&p| all(p) as usize != n).collect();
    let na = act.len();
    if na == 0 {
        if CARRY { return pod::collect_of("asc", "a radix sort's records", n, (0..n as u64).map(|i| (v0 << ixb) | i)) }
        for (i, o) in out[..n].iter_mut().enumerate() { *o = i as i64 }
        return Ok(Vec::new())
    }
    let mut jp = (0..na - 1).find(|&j| bits as i32 - act[j + 1] as i32 * dig as i32 + ixb as i32 <= 64).unwrap_or(na - 1);
    let ixm = if jp + 1 < na { (((1u64 << (ixb - 1)) << 1)) - 1 } else { jp = na; 0 };
    // Two buffers serve both: a packed word is as wide as the key it replaces.
    let key = |m: usize| pod::zeros::<u64>("asc", "a radix sort's key buffer", m);
    // one record pass needs its destination alone
    let (mut ba, mut bb) = if na >= 2 { (key(n)?, key(n)?) } else if CARRY { (Vec::new(), key(n)?) } else { Default::default() };
    let (mut ia, mut ib) = if jp > 0 && na >= 2 { (pod::zeros::<T>("asc", "a radix sort's index buffer", n)?, pod::zeros::<T>("asc", "a radix sort's index buffer", n)?) } else { Default::default() };
    let mut h = pod::zeros::<T>("asc", "a radix pass's chunk counts", ch * nb)?;
    let (mut psh, mut packed) = (0u32, false);
    for j in 0..na {
        let sh = (act[j] as u32 * dig - psh) + if packed { ixb } else { 0 };
        let dg = move |v: u64| ((v >> sh) & ((1 << dg0()) - 1)) as usize;
        let (a, ix) = (&ba[..], &ia[..]);
        // this pass's counts by chunk: the first read's while the rows are in key order or one chunk holds them all (a
        // count does not see the order), else the source's chunks counted again
        if j == 0 || ch == 1 { for k in 0..ch { h[k * nb..][..nb].copy_from_slice(&cnt[(k * np + act[j]) * nb..][..nb]) } }
        else { chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; c.fill(T::wrap(0)); for &v in &a[rows(k)] { let x = &mut c[dg(v)]; *x = T::wrap(x.bits() + 1) } }) }
        starts(&mut h, nb, nb);
        if packed {
            if j + 1 == na && !CARRY { let o = shared(out); chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; for &w in &a[rows(k)] { i64::put(&o[bump(&mut c[dg(w)])], (w & ixm) as i64) } }) }
            else { let o = shared(&mut bb); chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; for &w in &a[rows(k)] { u64::put(&o[bump(&mut c[dg(w)])], w) } }); core::mem::swap(&mut ba, &mut bb) }
        } else if j + 1 == na && !CARRY {
            let o = shared(out);
            if j > 0 { chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; for i in rows(k) { i64::put(&o[bump(&mut c[dg(a[i])])], ix[i].bits() as usize as i64) } }) }
            else { chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; ksrc_part(s, part(s, ch, k), |at, ks| for (i, &x) in (at..).zip(ks) { i64::put(&o[bump(&mut c[dg(d(x))])], i as i64) }) }) }
        } else if CARRY || j == jp {
            // the key bits below `p` are dropped: none where the records are the answer
            let p = if CARRY { 0 } else { act[j + 1] as u32 * dig };
            let o = shared(&mut bb);
            if j > 0 { chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; for i in rows(k) { let v = a[i]; u64::put(&o[bump(&mut c[dg(v)])], ((v >> p) << ixb) | ix[i].bits() as usize as u64) } }) }
            else { chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; ksrc_part(s, part(s, ch, k), |at, ks| for (i, &x) in (at..).zip(ks) { let v = d(x); u64::put(&o[bump(&mut c[dg(v)])], ((v >> p) << ixb) | i as u64) }) }) }
            core::mem::swap(&mut ba, &mut bb);
            (psh, packed) = (p, true);
        } else {
            let (o, oi) = (shared(&mut bb), shared(&mut ib));
            if j > 0 { chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; for i in rows(k) { let v = a[i]; let t = bump(&mut c[dg(v)]); u64::put(&o[t], v); T::put(&oi[t], ix[i]) } }) }
            else { chunked(run, &mut h, nb, wide, &move |k, c| { let c = &mut c[..tab()]; ksrc_part(s, part(s, ch, k), |at, ks| for (i, &x) in (at..).zip(ks) { let v = d(x); let t = bump(&mut c[dg(v)]); u64::put(&o[t], v); T::put(&oi[t], T::wrap(i as u64)) }) }) }
            core::mem::swap(&mut ba, &mut bb);
            core::mem::swap(&mut ia, &mut ib);
        }
    }
    Ok(if CARRY { ba } else { Vec::new() })
}
/// sort.rs `grade_src`: the grade (or ranks) of a key source whose presorted shapes the caller has ruled out, by the
/// key range `mn ..= mx` alone (the caller's: whoever built the keys had them in a register): a counting sort where
/// `sk_countable` says the table is affordable, else the radix. Only the radix's rank needs its grade inverted.
pub fn grade_src(run: Runner, s: &Ksrc, desc: bool, rank: bool, mn: u64, mx: u64, out: &mut [i64]) -> Result<(), String> { grade_keyed(run, s, desc, rank, mn, mx, out, false).map(drop) }
/// `grade_src`; `keyed` (an ascending grade, not ranks) also asks for what `Keyed` holds, where the engine has it: the
/// counting sort, or the radix when a key's distance and row fit one word.
fn grade_keyed(run: Runner, s: &Ksrc, desc: bool, rank: bool, mn: u64, mx: u64, out: &mut [i64], keyed: bool) -> Result<Option<Keyed>, String> {
    let (n, span) = (s.n, mx - mn);
    if span == 0 { for (i, o) in out[..n].iter_mut().enumerate() { *o = if rank { 0 } else { i as i64 } } return Ok(None) }
    if span == n as u64 - 1 && grade_perm(s, mn, mx, desc, rank, out)? { return Ok(None) }
    if sk_countable(span, n) { return grade_count(run, s, mn, mx, desc, rank, span, out).map(|ends| (keyed && !desc && !rank).then_some(Keyed::Counts { ends, mn })) }
    if keyed && !desc && !rank && 64 - span.leading_zeros() + index_bits(n) <= 64 {
        return Ok(Some(Keyed::Records { w: grade_radix::<false, true>(run, s, span, mn, &mut [])?, ixb: index_bits(n), mn }))
    }
    let mut g = if rank { pod::zeros::<i64>("asc", "a rank's grade", n)? } else { Vec::new() };
    let o = if rank { &mut g[..] } else { &mut *out };
    if desc { grade_radix::<true, false>(run, s, span, mx, o)?; } else { grade_radix::<false, false>(run, s, span, mn, o)?; }
    if rank { for (i, &x) in g.iter().enumerate() { out[x as usize] = i as i64 } }
    Ok(None)
}
/// sort.rs `grade_keys`: `grade_src` over keys already made.
pub fn grade_keys(run: Runner, k: &[u64], desc: bool, mn: u64, mx: u64, out: &mut [i64]) -> Result<(), String> {
    if k.is_empty() || grade_runs(k, desc, out) { return Ok(()) }
    grade_src(run, &Ksrc { kind: key::SK_KEY, p: crate::pod::bytes(k), c: None, n: k.len() }, desc, false, mn, mx, out)
}

// ---- A21: sort.rs ----



// ---- A22: sort.rs ----
/// sort.rs `sk_ends`: a block's first and last key and whether it is ordered inside.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Ends { pub fst: i64, pub lst: i64, pub ok: bool }



/// sort.rs `asc_blk_foR`: block `b`'s own order at `kind` and its ends, read off the residuals without decoding. A
/// block's base is the same for all of it and is its least word in signed order, so the residuals ascend exactly when
/// the signed words do; an `SK_U64` block holding words on both sides of `2^63` (`kwin::key_ends` None) is walked
/// over its decoded words instead. `ok` false = out of order (the ends are then 0).
pub fn asc_blk(kind: u8, c: &Coc, b: usize, desc: bool, strict: bool) -> Ends {
    /// the walk of `cnt` residuals through `rd`, a closure of the index so the width switch stays out of the loop
    fn walk(cnt: usize, desc: bool, strict: bool, rd: impl Fn(usize) -> u64) -> Option<(u64, u64)> {
        let bad = (1..cnt).fold(false, |x, j| x | match (desc, strict) {
            (true, true) => rd(j - 1) <= rd(j), (true, false) => rd(j - 1) < rd(j),
            (false, true) => rd(j - 1) >= rd(j), (false, false) => rd(j - 1) > rd(j),
        });
        if bad { None } else { Some((rd(0), rd(cnt - 1))) }
    }
    let cnt = crate::blocks::Blocks::from(*c).span(b).1;
    let at = c.meta.off[b] as usize;
    let mut w = c.meta.w(b);
    let mut lb = pod::Scr::<u64>::new();
    let p = lanes(&c.pack[at..at + c.meta.blk() * w as usize / 8], &mut w, cnt, pod::bytes_mut(lb.uninit(c.meta.blk())));
    let (base, step) = (c.meta.base[b] as u64, c.meta.step);
    let dec = |r: u64| base.wrapping_add(step.wrapping_mul(r));
    // the walk reads words (`dec`) only where the residual order is not the key order
    let words = kwin::key_ends(kind, c, b).is_none();
    fn ends_at<const W: u32>(p: &[u8], cnt: usize, desc: bool, strict: bool, f: impl Fn(u64) -> u64) -> Option<(u64, u64)> {
        walk(cnt, desc, strict, |j| f(crate::ids::lane::<W>(p, j)))
    }
    // a zero-width block is its base repeated, which is not a strict order past one element
    let r = if w == 0 && strict && cnt > 1 { None }
        else if words { crate::by_width!(w, ends_at(p, cnt, desc, strict, dec)) }
        else { crate::by_width!(w, ends_at(p, cnt, desc, strict, |r| r)).map(|(a, z)| (dec(a), dec(z))) };
    match r {
        Some((f0, fl)) => Ends { fst: f0 as i64, lst: fl as i64, ok: true },
        None => Ends { fst: 0, lst: 0, ok: false },
    }
}
/// sort.rs `qlean_sort_ascending_foR` past the unboxing, threaded (`asc_run`). The blocks are checked apart, by
/// block across the pool, and the pairs between them afterwards from their ends; the first block goes alone and first,
/// so a column that is not sorted still leaves inside it. `kind` is one `ffi::sort::for_kind` admits.
pub fn ascending_enc(run: Runner, kind: u8, desc: bool, strict: bool, c: &Coc) -> Result<bool, String> {
    debug_assert!(matches!(kind, SK_U8 | SK_C8 | SK_I8 | SK_I16 | SK_I32 | SK_I64 | SK_U64));
    // pairs compare as keys, so an `SK_U64` word past `2^63` is above every word below it
    let (mask, flip) = (kwin::mask(kind), kwin::key_flip(kind));
    let key = |w: i64| (w as u64 & mask) ^ flip;
    let nb = c.meta.nblk;
    if c.meta.n == 0 { return Ok(true) }
    let bad = |pl: u64, nf: u64| match (desc, strict) { (true, true) => pl <= nf, (true, false) => pl < nf, (false, true) => nf <= pl, (false, false) => nf < pl };
    // the metadata refutes a neighbour pair with no residual read: a block's greatest and least keys are attained
    // (`kwin::key_ends`), where it bounds them
    let ke = |b: usize| kwin::key_ends(kind, c, b);
    if (1..nb).any(|b| match (ke(b - 1), ke(b)) { (Some((l0, h0)), Some((l1, h1))) => if desc { bad(l0, h1) } else { bad(h0, l1) }, _ => false }) { return Ok(false) }
    let f = asc_blk(kind, c, 0, desc, strict);
    if !f.ok || nb == 1 { return Ok(f.ok) }
    // block `b >= 1` lands at words `3(b-1)..3b` as (fst, lst, ok); `ok` is written last, so a block a worker never
    // reached (it stops at its first block out of order) reads as out of order
    let mut e = pod::zeros::<u64>("asc", "the key blocks' ends", 3 * (nb - 1))?;
    let rest = c.blocks(1, nb);
    run_map(run, pod::bytes_mut(&mut e), nb - 1, 24, QLEAN_COST_ARITH, c.meta.blk() * 8, &|lo, hi, o: &mut [u8]| {
        let o = pod::cast_mut::<u64>(o).expect("ascending_enc: the block ends are misaligned");
        for (k, b) in (lo..hi).enumerate() {
            let r = asc_blk(kind, &rest, b, desc, strict);
            if !r.ok { return }
            o[3 * k] = r.fst as u64; o[3 * k + 1] = r.lst as u64; o[3 * k + 2] = 1;
        }
    });
    // between each pair of neighbours: the last of one against the first of the next
    let ends = |b: usize| if b == 0 { (key(f.fst), key(f.lst), true) } else { (key(e[3 * b - 3] as i64), key(e[3 * b - 2] as i64), e[3 * b - 1] != 0) };
    Ok((1..nb).all(|b| {
        let ((_, pl, _), (nf, _, ok)) = (ends(b - 1), ends(b));
        ok && !bad(pl, nf)
    }))
}
/// sort.rs `order_runs`: the grade of an already ordered column (`asc`), or reversed (`desc_strict`); both are
/// involutions, so they are their own rank as well.
pub fn order_runs(asc: bool, desc_strict: bool, out: &mut [i64]) -> bool {
    let n = out.len();
    if asc { out.iter_mut().enumerate().for_each(|(i, o)| *o = i as i64); true }
    else if desc_strict { out.iter_mut().enumerate().for_each(|(i, o)| *o = (n - 1 - i) as i64); true }
    else { false }
}
/// sort.rs `order_foR` past the allocation: `order` off the pack. The range is the block metadata's, so the only
/// passes over the residuals are the ones the chosen engine makes, each decoding a block at a time into L1.
pub fn order_enc(run: Runner, kind: u8, desc: bool, rank: bool, c: &Coc, out: &mut [i64]) -> Result<(), String> { order_keyed(run, kind, desc, rank, c, out, false).map(drop) }
/// `order_enc`, `keyed` as `grade_keyed`'s.
pub fn order_keyed(run: Runner, kind: u8, desc: bool, rank: bool, c: &Coc, out: &mut [i64], keyed: bool) -> Result<Option<Keyed>, String> {
    if c.meta.n == 0 { return Ok(None) }
    let a = ascending_enc(run, kind, desc, false, c)?;
    if !order_runs(a, !a && ascending_enc(run, kind, !desc, true, c)?, out) {
        let s = Ksrc { kind, p: &[], c: Some(*c), n: c.meta.n };
        let (mn, mx) = s.range();
        return grade_keyed(run, &s, desc, rank, mn, mx, out, keyed)
    }
    Ok(None)
}



// ---- A23: sort.rs, 2293-2400, 3386 ----
// `ids_keys` at the constant width `W`; from a byte up the range is taken in the unpacking pass, as sort.rs's `KEY_PUT`.

// ---- A24: sort.rs ----

// ---- A25: sort.rs ----
/// `f::<G>(args)` for `G` the `gid_lane(n)` lane: switched once for the call, never per element.
#[macro_export]
macro_rules! by_gid {
    ($n:expr, $f:ident($($a:expr),*)) => { if $crate::sort::gid_lane($n) == 4 { $f::<u32>($($a),*) } else { $f::<u64>($($a),*) } };
}



// ---- A26: sort.rs ----














// ---- K13: sort.rs `radix_values`, `take_graded`, `sort_values` ----
