#![forbid(unsafe_code)]
//! `asc`, the stable sort (design §4, `Kernel.kasc` in Rel/Kernel/Asc.lean): rows ordered lexicographically by the order
//! codes of several key columns, ties in row order. The Lean body is an insertion sort followed by two scatters; this is
//! the fused form over the encoded key columns: a sorted test off the block metadata, then sort.rs's grades.
//!
//! Owner approvals (PLAN 6.10): a key block is decoded into an L1 scratch one block at a time (S); the grade keeps a
//! permutation work array, and a dense array of order codes for a key that is not graded off its blocks: a column whose
//! codes do not ascend with its words, or several columns, which become one mixed-radix code per row (X).
//! Owner approval 2026-11-20 (R12): a `cells` key column's `lo`/`hi` are read once per distinct cell into a span
//! array; it counts as the dense working array of (X), not as a decoded copy of the column.
//! No comparison reads a word at its address: every key column is first its working key, one code a row read a block at
//! a time (`work`; a `cells` column's is its cell's rank, `Cells::codes`), and the sort compares those.
use alloc::{format, string::String, vec, vec::Vec};
use core::ops::Range;
use crate::blocks::Blocks;
use crate::c::{map_at, Runner};
use crate::coc::Coc;
use crate::enc::Producer;
use crate::key::{SK_I64, SK_U64};
use crate::{kwin, pod, sort};

/// `Rel.Kernel.ordCode` (Rel/Kernel/Asc.lean): the unsigned code of the `w`-byte word `v`, one to one on that word. A
/// signed integer flips its sign bit; a float takes IEEE 754 totalOrder (non-negative: set the sign bit; negative: flip
/// every bit), so `-0.0` and `0.0`, and every two NaNs, keep codes of their own.
pub fn ord_key(w: usize, float: bool, signed: bool, v: u64) -> u64 {
    let mask = if w == 8 { u64::MAX } else { (1u64 << (8 * w)) - 1 };
    let top = 1u64 << (8 * w - 1);
    let u = v & mask;
    if float { if u & top != 0 { u ^ mask } else { u | top } } else if signed { u ^ top } else { u }
}

/// `Kernel.ascOrd` at the `QAtomicType` constructor index `t` (Rel/Kernel/Value.lean's order): `ordCode`'s width, float
/// and signed flags at `orderKind t`; `sym` (9) is its id at `i64`, `None` at `general` (12), `nat` (13) unsigned at 8 bytes.
pub fn order(t: u8) -> Option<(usize, bool, bool)> {
    match t {
        0 | 1 | 7 => Some((1, false, false)),
        8 => Some((1, false, true)),
        2 => Some((2, false, true)),
        3 | 10 => Some((4, false, true)),
        4 | 9 | 11 => Some((8, false, true)),
        5 => Some((4, true, false)),
        6 => Some((8, true, false)),
        13 => Some((8, false, false)),
        _ => None,
    }
}

/// `Kernel.ascWords`' bound on a `pos` key of `m` rows: its `i64` order code `i ^ 2^63` ascends with `i` only up to
/// `2^63` rows (laws A1, A2), so past that the column is the error, word for word the Lean body's.
pub fn pos_rows(m: usize) -> Result<(), String> {
    if m as u128 <= 1 << 63 { Ok(()) } else { Err(format!("asc: a pos column of {m} rows is past 2^63, where its order codes wrap")) }
}

/// One key column of `kasc`: the encoded column, its type's `order`, and the least and greatest word as its block
/// metadata bounds them (`kwin::range`, no residual read).
#[derive(Clone, Copy)]
pub struct Key<'a> { pub c: Coc<'a>, w: usize, float: bool, signed: bool, lo: i64, hi: i64, pub kind: u8 }
impl<'a> Key<'a> {
    pub fn new(c: Coc<'a>, (w, float, signed): (usize, bool, bool)) -> Self {
        // an unsigned 8-byte word is its own code, so its column is sorted at `SK_U64`, every other at `SK_I64`
        let kind = if w == 8 && !float && !signed { SK_U64 } else { SK_I64 };
        let ((mn, mx), flip) = (kwin::range(kind, &c), kwin::key_flip(kind));
        Key { c, w, float, signed, lo: (mn ^ flip) as i64, hi: (mx ^ flip) as i64, kind }
    }
    pub(crate) fn code(&self, v: u64) -> u64 { ord_key(self.w, self.float, self.signed, v) }
    /// Every word lies where `ord_key` is `v + s` for one `s`: the type's signed range (`s` its sign bit), its unsigned
    /// range (`s = 0`), or for a float every word with the sign bit clear, `+0.0 ..= +NaN` (`s` the sign bit, which
    /// `ord_key` sets there). There the column's own order is its code order.
    fn linear(&self) -> bool {
        if self.kind == SK_U64 { return true }
        let top = 1i128 << (8 * self.w - 1);
        let (a, b) = if self.float { (0, top - 1) } else if self.signed { (-top, top - 1) } else { (0, 2 * top - 1) };
        a <= self.lo as i128 && self.hi as i128 <= b
    }
    /// The least and greatest code: the bounds' codes where `linear`, else every code of the type's width.
    pub(crate) fn span(&self) -> (u64, u64) {
        if self.linear() { (self.code(self.lo as u64), self.code(self.hi as u64)) }
        else { (0, if self.w == 8 { !0 } else { (1 << (8 * self.w)) - 1 }) }
    }
    /// The one code rows `at .. at + nb` (`nb > 0`) hold, where they lie in one block whose width byte is 0: no
    /// residual and no null flag, every word its base.
    pub(crate) fn konst(&self, at: usize, nb: usize) -> Option<u64> {
        let m = &self.c.meta;
        let b = at >> m.lg;
        (at + nb <= m.n && (at + nb - 1) >> m.lg == b && m.width[b] == 0).then(|| self.code(m.base[b] as u64))
    }
    /// The codes of rows `at .. at + out.len()`, the blocks they cross decoded into `buf` one at a time (S).
    pub(crate) fn codes(&self, at: usize, out: &mut [u64], buf: &mut [u64]) { words(&self.c, at, out, buf, |v| self.code(v)) }
}

/// `f` of the words of `c` at rows `at .. at + out.len()`, the blocks they cross decoded into `buf` one at a time (S).
fn words(c: &Coc, at: usize, out: &mut [u64], buf: &mut [u64], f: impl Fn(u64) -> u64) {
    let src = Blocks::from(*c);
    let x = src.block(0, at, out.len(), 8, pod::bytes_mut(buf));
    let x = pod::cast::<u64>(x).expect("asc: a decoded block is misaligned");
    for (o, &v) in out.iter_mut().zip(x) { *o = f(v) }
}

/// `f` of every word of `c`, read a block at a time (S) into the sort's dense working array (X).
fn dense(c: &Coc, m: usize, f: impl Fn(u64) -> u64) -> Result<Vec<u64>, String> {
    let g = Blocks::from(*c).g;
    let (mut o, mut buf) = (pod::zeros::<u64>("asc", "a key column's working codes", m)?, vec![0u64; 2 * g.blk()]);
    for (_, at, cnt) in g.walk() { words(c, at, &mut o[at..at + cnt], &mut buf, &f) }
    Ok(o)
}

/// A column of words read at its address: a `pos` column (word `i` is `i`) or a `foR` one (`Coc::get_w`).
#[derive(Clone, Copy)]
pub enum Ix<'a> { Pos, For(Coc<'a>, u8) }
impl<'a> Ix<'a> {
    pub fn of(c: Option<Coc<'a>>) -> Self { c.map_or(Ix::Pos, |c| Ix::For(c, c.one_width())) }
    pub fn get(&self, i: usize) -> i64 { match self { Ix::Pos => i as i64, Ix::For(c, uw) => c.get_w(*uw, i) } }
    /// Row `i` null (Lean `foRNuls`), tested on its block (`Coc::is_nul`); a `pos` column has none.
    fn nul(&self, i: usize) -> bool { match self { Ix::Pos => false, Ix::For(c, _) => c.is_nul(i) } }
    /// Words `0 .. m`, a block at a time (`dense`).
    fn dense(&self, m: usize) -> Result<Vec<u64>, String> { match self { Ix::Pos => pod::collect_of("asc", "a pos column's words", m, 0..m as u64), Ix::For(c, _) => dense(c, m, |v| v) } }
}

/// One answer column of `kasc`: the `m` words of `c` in the order `p` (answer row `i` is input row `p[i]`; `None`: the
/// rows are in order), its null bits `nb` (where it holds a null) moved with them, as `Coc.encodeAt lgEnc 8` writes it.
pub fn permuted(c: &Ix, p: Option<&[i64]>, m: usize, nb: Option<&[u8]>) -> Result<crate::lean::O, String> {
    use crate::ffi::Sink;
    let on: Option<alloc::borrow::Cow<[u8]>> = match (nb, p) {
        (None, _) => None,
        (Some(b), None) => Some(b.into()),
        (Some(b), Some(p)) => { let mut o = pod::zeros::<u8>("asc", "the answer's null bits", m.div_ceil(8))?; for (i, &r) in p.iter().enumerate() { if crate::enc::is_nul(b, r as usize) { o[i >> 3] |= 1 << (i & 7) } } Some(o.into()) }
    };
    let nul = on.as_deref().unwrap_or(&[]);
    let sink = Sink::new(m, 8)?.enc();
    let put = "qlean asc: a write with no size test has an answer";
    match (c, p) {
        (Ix::Pos, None) => sink.answer(&Blocks::pos(m)),
        (Ix::Pos, Some(p)) => sink.answer(&Blocks::dense(pod::bytes(p), 8)),
        (Ix::For(c, _), None) => Ok(sink.write_nul(&Blocks::from(*c), false, nul)?.expect(put)),
        // a gather by `p` (`kgather`'s row loop: one width hoisted, the source prefetched ahead); `p` is a permutation of
        // the rows, so the fill for an index past the end is never written
        (Ix::For(c, uw), Some(p)) => Ok(sink.write_nul(&|buf: &mut [i64], i0: usize| crate::structural::enc(8, c, *uw, 0, &p[i0..i0 + buf.len()], pod::bytes_mut(buf)), false, nul)?.expect(put)),
    }
}

/// The word of a raw key at `kind` (`Key::kind`): `word ^ 2^63` at `SK_I64`, the word at `SK_U64`.
fn word(kind: u8, key: u64) -> i64 { (key ^ kwin::key_flip(kind)) as i64 }
/// The writer's span of block `b` over `n` rows.
fn span(n: usize, b: usize) -> (usize, usize) { crate::blocks::Grid { n, lg: crate::DEFAULT_LG }.span(b) }

/// The sorted key column off the radix's records, no gather: a record's distance above `mn` is its key.
struct RecordKeys<'a> { w: &'a [u64], ixb: u32, mn: u64, kind: u8 }
impl RecordKeys<'_> {
    fn word(&self, w: u64) -> i64 { word(self.kind, (w >> self.ixb).wrapping_add(self.mn)) }
}
impl Producer for RecordKeys<'_> {
    fn block<'s>(&'s self, _: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] {
        crate::enc::filled(|o: &mut [i64], i0: usize| for (o, &r) in o.iter_mut().zip(&self.w[i0..]) { *o = self.word(r) }, lo, nb, w, buf)
    }
    // sorted: equal ends, one value
    fn konst(&self, b: usize) -> Option<i64> {
        let (lo, nb) = span(self.w.len(), b);
        let v = self.word(self.w[lo]);
        (v == self.word(self.w[lo + nb - 1])).then_some(v)
    }
}

/// The sorted key column off the counting sort's histogram: `n` rows, bucket `v` ending before row `ends[v]`.
struct CountKeys<'a> { ends: &'a [u64], mn: u64, n: usize, kind: u8 }
impl CountKeys<'_> {
    /// The bucket row `i` lies in (`i < n`, the last end).
    fn bucket(&self, i: usize) -> usize { self.ends.partition_point(|&e| e <= i as u64) }
}
impl Producer for CountKeys<'_> {
    fn block<'s>(&'s self, _: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] {
        crate::enc::filled(|o: &mut [i64], i0: usize| {
            let (mut v, mut at) = (self.bucket(i0), 0);
            while at < o.len() {
                let end = (self.ends[v] as usize - i0).min(o.len());
                o[at..end].fill(word(self.kind, self.mn + v as u64));
                (v, at) = (v + 1, end);
            }
        }, lo, nb, w, buf)
    }
    fn konst(&self, b: usize) -> Option<i64> {
        let (lo, nb) = span(self.n, b);
        let v = self.bucket(lo);
        (self.ends[v] >= (lo + nb) as u64).then(|| word(self.kind, self.mn + v as u64))
    }
}

/// `kasc` past its columns: the rows of the keys `ks` graded (a `pos` key, law A1, and every later one decide nothing),
/// then each of `cs` (`ks[i]`'s column) sorted, written from the last, and the permutation. A lone atom key in code order
/// has its sorted column off the grade itself where `sort::Keyed` says so.
pub fn answers(run: Runner, ks: &[Col], cs: &[Ix], m: usize) -> Result<(Vec<crate::lean::O>, crate::lean::O), String> {
    use crate::ffi::Sink;
    use sort::Keyed;
    let nk = ks.iter().position(|k| matches!(k, Col::Pos)).unwrap_or(ks.len());
    let (mut p, mut keyed) = (None, None);
    match &ks[..nk] {
        [] => {}
        [Col::Atom(k)] if k.linear() => if !sorted(run, &[*k], m)? {
            // zeroed pages, untouched where the records are the grade
            let mut o = pod::zeros::<i64>("asc", "a grade", m)?;
            keyed = sort::order_keyed(run, k.kind, false, false, &k.c, &mut o, true)?.map(|r| (r, k.kind));
            if !matches!(keyed, Some((Keyed::Records { .. }, _))) { p = Some(o) }
        },
        ks => p = grade_cols(run, ks, m)?,
    }
    let row = |w: u64, ixb: u32| (w & ((1 << ixb) - 1)) as i64;
    // a column carried beside the key reads the grade as words
    if let Some((Keyed::Records { w, ixb, .. }, _)) = &keyed && cs.len() > 1 { p = Some(pod::collect_of("asc", "a grade", m, w.iter().map(|&w| row(w, *ixb)))?) }
    let mut vs = pod::collect_of("asc", "the sorted columns", cs.len(), core::iter::empty())?;
    for (i, (c, k)) in cs.iter().zip(ks).enumerate().rev() {
        let sink = || Sink::new(m, 8).map(Sink::enc);
        vs.push(match &keyed {
            Some((Keyed::Records { w, ixb, mn }, kind)) if i == 0 => sink()?.answer(&RecordKeys { w, ixb: *ixb, mn: *mn, kind: *kind })?,
            Some((Keyed::Counts { ends, mn }, kind)) if i == 0 => sink()?.answer(&CountKeys { ends, mn: *mn, n: m, kind: *kind })?,
            _ => permuted(c, p.as_deref(), m, match k { Col::Nul(_, b) => Some(&b[..]), _ => None })?,
        });
    }
    vs.reverse();
    let perm = match &keyed {
        Some((Keyed::Records { w, ixb, .. }, _)) => Sink::new(m, 8)?.enc().answer(&|o: &mut [i64], i0: usize| for (o, &w) in o.iter_mut().zip(&w[i0..]) { *o = row(w, *ixb) })?,
        _ => permuted(&Ix::Pos, p.as_deref(), m, None)?,
    };
    Ok((vs, perm))
}

/// A `cells` key column (`Kernel.AscKey.cells`): row `i` names the cell `ix[i]`, that cell the payload rows
/// `lo .. hi`, inside `0 .. c` (`Vals.WF`, checked once by `readVals`), each payload row keyed by `els` (`Kernel.cellFns`).
pub struct Cells<'a> { pub ix: Ix<'a>, pub c: usize, pub lo: Ix<'a>, pub hi: Ix<'a>, pub els: Vec<Col<'a>> }
impl Cells<'_> {
    /// Cell `q`'s payload rows (`Kernel.cellStart`, `cellLen`: a word below `0` reads as `0`, as `Int.toNat` does);
    /// none where its `lo` or `hi` is null (`Kernel.ascCol`'s `nulWords`: a sum summand's side off its own rows).
    fn span(&self, q: usize) -> Range<usize> {
        if self.lo.nul(q) || self.hi.nul(q) { return 0..0 }
        let s = self.lo.get(q).max(0) as usize;
        let e = self.hi.get(q).max(0) as usize;
        // an empty cell is `0..0` wherever its `lo` points (`cellLen = 0`: no element is read), so it indexes no payload
        if e <= s { 0..0 } else { s..e }
    }
    /// The working key of rows `0 .. m`: the rank of each row's cell in `cellFns`' `lexLe` order (the first element
    /// that differs decides, else a proper prefix first). The payload rows are ranked once (`rank`), each row's cell
    /// reads its `lo`/`hi` once, the distinct spans come off one radix grade of `(lo, hi)`, and only those are ranked
    /// (`lex_ranks`): rows that share a span cost nothing past their one rank, and nothing searches or compares.
    pub fn codes(&self, run: Runner, m: usize) -> Result<Vec<u64>, String> {
        let (r, ix) = (rank(run, &self.els, self.c)?, self.ix.dense(m)?);
        let mut vs = vec![pod::zeros::<u64>("asc", "a cells column's starts", m)?, pod::zeros::<u64>("asc", "a cells column's ends", m)?];
        for (i, &x) in ix.iter().enumerate() { let s = self.span(x as usize); (vs[0][i], vs[1][i]) = (s.start as u64, s.end as u64) }
        drop(ix);
        let p = lsd(run, &vs, m)?;
        let at = |w: usize| p.as_ref().map_or(w, |p| p[w] as usize);
        let (mut id, mut u) = (pod::zeros::<u64>("asc", "a cells column's span ids", m)?, pod::collect_of("asc", "a cells column's distinct spans", m, core::iter::empty())?);
        for w in 0..m {
            let i = at(w);
            if w == 0 || vs[0][i] != vs[0][at(w - 1)] || vs[1][i] != vs[1][at(w - 1)] { u.push((vs[0][i] as usize, vs[1][i] as usize)) }
            id[i] = (u.len() - 1) as u64;
        }
        let rk = lex_ranks(run, &r, &u)?;
        pod::collect_of("asc", "a cells column's codes", m, id.iter().map(|&k| rk[k as usize]))
    }
}

/// Below this many cells still tied, a comparison sort of each tied group costs less than another radix round.
const TIED: usize = 64;

/// The dense ranks of the cells `r[s..e]`, `(s, e)` of `u`, in `lex` order (equal contents one rank). A tied group
/// shares its first `d` elements; each round reads every tied cell against its group's leader (the longest cell) to
/// their first difference `l` (`lcp`), and grades all groups at once with `lsd` by `(group, side, element l)`: below
/// the leader by ascending `l`, the leader's equals, above it by descending `l` (a cell that leaves the leader at `l`
/// is beside every cell that follows it further). Cells tied on that key go on at depth `l + 1`. A family of
/// prefixes or of one repeated value settles in one round, where a round per element paid `Σ lcp` radix rounds
/// (perf, FrameQuery's running frames: 10⁴ rounds, each shedding one cell). `ord` holds the cells, a tied group a
/// contiguous block of it; `brk[w]` is set once cell `ord[w]` is known to differ from `ord[w - 1]`.
fn lex_ranks(run: Runner, r: &[u64], u: &[(usize, usize)]) -> Result<Vec<u64>, String> {
    let cell = |k: usize| &r[u[k].0..u[k].1];
    let (n, top) = (u.len(), u.iter().map(|&(s, e)| (e - s) as u64).max().unwrap_or(0));
    let (mut ord, mut brk) = (pod::collect_of("asc", "a cells column's span order", n, 0..n)?, pod::vec_of("asc", "a cells column's span breaks", n, false)?);
    let (mut a, mut gid) = (pod::collect_of("asc", "a cells column's tied positions", n, 0..n)?, pod::zeros::<u64>("asc", "a cells column's tied groups", n)?);
    let mut dep = pod::zeros::<usize>("asc", "a cells column's tied depths", n)?;
    while !a.is_empty() {
        let ends = |s: usize| (s + 1..a.len()).find(|&k| gid[k] != gid[s]).unwrap_or(a.len());
        if a.len() < TIED {
            let mut s = 0;
            while s < a.len() {
                let (e, d) = (ends(s), dep[s]);
                let (w0, w1) = (a[s], a[e - 1] + 1);
                ord[w0..w1].sort_by(|&x, &y| lex(&cell(x)[d..], &cell(y)[d..]));
                for w in w0 + 1..w1 { brk[w] = lex(&cell(ord[w - 1])[d..], &cell(ord[w])[d..]).is_ne() }
                s = e;
            }
            break;
        }
        let mut lead = pod::zeros::<usize>("asc", "a cells column's tied leaders", a.len())?;
        let mut s = 0;
        while s < a.len() {
            let e = ends(s);
            let p = (s..e).map(|k| ord[a[k]]).max_by_key(|&c| u[c].1 - u[c].0).unwrap_or(ord[a[s]]);
            lead[s..e].fill(p);
            s = e;
        }
        let x = |k: usize| cell(ord[a[k]]);
        let l = pod::collect_of("asc", "a cells column's tied prefixes", a.len(), (0..a.len()).map(|k| dep[k] + lcp(&x(k)[dep[k]..], &cell(lead[k])[dep[k]..])))?;
        // below the leader `l`, its equals `top + 1`, above it `2 top + 2 - l` (`l ≤ top`)
        let side = |k: usize| { let (p, v) = (cell(lead[k]), x(k).get(l[k])); match v { None if p.len() == l[k] => top + 1, Some(v) if p.get(l[k]).is_none_or(|w| v > w) => 2 * top + 2 - l[k] as u64, _ => l[k] as u64 } };
        let vs = vec![core::mem::take(&mut gid),
                      pod::collect_of("asc", "a cells column's tied sides", a.len(), (0..a.len()).map(side))?,
                      pod::collect_of("asc", "a cells column's tied present", a.len(), (0..a.len()).map(|k| x(k).len() > l[k]).map(u64::from))?,
                      pod::collect_of("asc", "a cells column's tied elements", a.len(), (0..a.len()).map(|k| x(k).get(l[k]).copied().unwrap_or(0)))?];
        let p = lsd(run, &vs, a.len())?;
        let at = |k: usize| p.as_ref().map_or(k, |p| p[k] as usize);
        let ls = pod::collect_of("asc", "a cells column's tied prefixes", a.len(), (0..a.len()).map(|k| l[at(k)]))?;
        if let Some(p) = &p {
            let cs = pod::collect_of("asc", "a cells column's tied order", a.len(), p.iter().map(|&j| ord[a[j as usize]]))?;
            for (k, c) in cs.into_iter().enumerate() { ord[a[k]] = c }
        }
        let same = |i: usize, j: usize| vs.iter().all(|v| v[i] == v[j]);
        let (mut na, mut ngid, mut nd) = (pod::collect_of("asc", "a cells column's tied positions", a.len(), core::iter::empty())?, pod::collect_of("asc", "a cells column's tied groups", a.len(), core::iter::empty())?, pod::collect_of("asc", "a cells column's tied depths", a.len(), core::iter::empty())?);
        let mut s = 0;
        while s < a.len() {
            let i = at(s);
            let e = (s + 1..a.len()).find(|&k| !same(i, at(k))).unwrap_or(a.len());
            // a run's first cell differs from the one before it unless that is of another group (a break already)
            if s > 0 && vs[0][i] == vs[0][at(s - 1)] { brk[a[s]] = true }
            // one cell, or cells past their end (equal), are settled
            if e - s > 1 && vs[2][i] == 1 { for k in s..e { na.push(a[k]); ngid.push(s as u64); nd.push(ls[k] + 1) } }
            s = e;
        }
        (a, gid, dep) = (na, ngid, nd);
    }
    let mut rk = pod::zeros::<u64>("asc", "a cells column's span ranks", n)?;
    for w in 1..n { rk[ord[w]] = rk[ord[w - 1]] + brk[w] as u64 }
    Ok(rk)
}

/// The length of the common prefix of `a` and `b`: nothing read where they are one slice (cells of one start), else
/// 64 words at a time by slice `==`, a `memcmp`, where a loop compares word by word.
fn lcp(a: &[u64], b: &[u64]) -> usize {
    let n = a.len().min(b.len());
    if a.as_ptr() == b.as_ptr() { return n }
    let mut i = 0;
    while i + 64 <= n && a[i..i + 64] == b[i..i + 64] { i += 64 }
    i + a[i..n].iter().zip(&b[i..n]).take_while(|(x, y)| x == y).count()
}

/// `a.cmp(b)` (`lexLe`): the common prefix skipped by `lcp` (perf: long equal cells made the sort's compare most of
/// `kasc`).
fn lex(a: &[u64], b: &[u64]) -> core::cmp::Ordering { let i = lcp(a, b); a[i..].cmp(&b[i..]) }

/// A key column of `kasc` and `kseen`: an atom column, a `pos` atom column (word `i` is `i`), or a `cells` one.
/// `Nul`: an atom column holding a null (`Coc::nuls`, its bitmap beside it), keyed by Lean `nulCodes`' two columns.
pub enum Col<'a> { Atom(Key<'a>), Pos, Cells(Cells<'a>), Nul(Key<'a>, Vec<u8>) }

/// The atom keys of `cs`, where every column is a `foR` atom.
pub fn atoms<'a>(cs: &[Col<'a>]) -> Option<Vec<Key<'a>>> { cs.iter().map(|c| match c { Col::Atom(k) => Some(*k), _ => None }).collect() }

/// Column `c`'s working keys at rows `0 .. m`, Lean `ascCol`'s code columns, read a block at a time: one code a row
/// whose order is `c`'s order; a `Nul` atom two (`Kernel.nulCodes`): `0` at a null and `1` elsewhere, so a null sorts
/// first as in q, then its code with `0` at a null, so all nulls are one value.
pub fn work(run: Runner, c: &Col, m: usize) -> Result<Vec<Vec<u64>>, String> {
    Ok(match c {
        Col::Atom(k) => vec![dense(&k.c, m, |v| k.code(v))?],
        Col::Pos => vec![pod::collect_of("asc", "a pos column's codes", m, 0..m as u64)?],
        Col::Cells(a) => vec![a.codes(run, m)?],
        Col::Nul(k, b) => {
            let nul = |i: usize| crate::enc::is_nul(b, i);
            let c = dense(&k.c, m, |v| k.code(v))?;
            vec![pod::collect_of("asc", "a null column's flags", m, (0..m).map(|i| !nul(i) as u64))?,
                 pod::collect_of("asc", "a null column's codes", m, c.into_iter().enumerate().map(|(i, x)| if nul(i) { 0 } else { x }))?]
        }
    })
}

/// `work` of every column, flattened: the working keys of `cs` in `lexLe` order.
fn works(run: Runner, cs: &[Col], m: usize) -> Result<Vec<Vec<u64>>, String> {
    Ok(cs.iter().map(|c| work(run, c, m)).collect::<Result<Vec<_>, String>>()?.into_iter().flatten().collect())
}

/// The stable grade of `0 .. m` by the working keys `vs` in `lexLe` order: `None` where every row is no later than
/// the next, else LSD, the last key first, each a stable grade (`sort::grade_keys`) of its keys read through the
/// permutation so far.
fn lsd(run: Runner, vs: &[Vec<u64>], m: usize) -> Result<Option<Vec<i64>>, String> {
    let le = |i: usize, j: usize| vs.iter().map(|v| v[i].cmp(&v[j])).find(|o| o.is_ne()).is_none_or(|o| o.is_lt());
    if (1..m).all(|i| le(i - 1, i)) { return Ok(None) }
    let mut p: Option<Vec<i64>> = None;
    for v in vs.iter().rev() {
        let k = match &p { None => None, Some(p) => Some(gather(run, "a key's codes", m, |i| v[p[i] as usize])?) };
        let k = k.as_deref().unwrap_or(v);
        let ((mn, mx), mut o) = (sort::keys_range(k), pod::zeros::<i64>("asc", "a grade", m)?);
        sort::grade_keys(run, k, false, mn, mx, &mut o)?;
        p = Some(match p { None => o, Some(p) => gather(run, "a grade", m, |i| p[o[i] as usize])? });
    }
    Ok(p)
}

/// The dense rank of each of rows `0 .. m` under `cs`' `lexLe` order: equal rows one rank, the least 0.
pub fn rank(run: Runner, cs: &[Col], m: usize) -> Result<Vec<u64>, String> {
    let mut vs = works(run, cs, m)?;
    if vs.len() == 1 { return Ok(vs.swap_remove(0)) }
    let p: Vec<usize> = match lsd(run, &vs, m)? {
        None => pod::collect_of("asc", "a rank's grade", m, 0..m)?,
        Some(p) => pod::collect_of("asc", "a rank's grade", m, p.into_iter().map(|i| i as usize))?,
    };
    let mut r = pod::zeros::<u64>("asc", "a rank", m)?;
    for w in 1..m { let (a, b) = (p[w - 1], p[w]); r[b] = r[a] + vs.iter().any(|v| v[a] != v[b]) as u64 }
    Ok(r)
}

/// `grade` over any key columns: all `foR` atoms go to `grade`; else `lsd` over every column's working key (`work`).
pub fn grade_cols(run: Runner, cs: &[Col], m: usize) -> Result<Option<Vec<i64>>, String> {
    if let Some(ks) = atoms(cs) { return grade(run, &ks, m) }
    lsd(run, &works(run, cs, m)?, m)
}

/// The rows of `ks` a block at a time on the first column's grid: `f(at, codes)` with column `c`'s codes of rows
/// `at ..` at `codes[c * blk ..]`; false from `f` stops the walk.
fn blocks(ks: &[Key], bs: Range<usize>, mut f: impl FnMut(usize, usize, &[u64]) -> bool) {
    let g = Blocks::from(ks[0].c).g;
    let (blk, mut buf) = (g.blk(), vec![0u64; 2 * g.blk()]);
    let mut t = vec![0u64; ks.len() * blk];
    for b in bs {
        let (at, cnt) = g.span(b);
        for (k, o) in ks.iter().zip(t.chunks_exact_mut(blk)) { k.codes(at, &mut o[..cnt], &mut buf) }
        if !f(at, cnt, &t) { return }
    }
}

/// The rows already in `lexLe` order: for a first column in code order (`Key::linear`) first `sort::ascending_enc`, off
/// the metadata and the residuals, which decides one key alone; else one pass a block at a time over every key's codes,
/// each row against the one before it.
pub fn sorted(run: Runner, ks: &[Key], m: usize) -> Result<bool, String> {
    let Some(k0) = ks.first() else { return Ok(true) };
    if m < 2 { return Ok(true) }
    if k0.linear() {
        if !sort::ascending_enc(run, k0.kind, false, false, &k0.c)? { return Ok(false) }
        if ks.len() == 1 { return Ok(true) }
    }
    let (blk, nk) = (Blocks::from(k0.c).g.blk(), ks.len());
    let (mut prev, mut ok) = (vec![0u64; nk], true);
    // lexicographic `a <= b` of two rows given by their code at each column: the first column where they differ decides
    let le = |a: &dyn Fn(usize) -> u64, b: &dyn Fn(usize) -> u64| (0..nk).find(|&c| a(c) != b(c)).is_none_or(|c| a(c) < b(c));
    blocks(ks, 0..Blocks::from(k0.c).g.nblk(), |at, cnt, t| {
        ok = (at == 0 || le(&|c| prev[c], &|c| t[c * blk])) && (1..cnt).all(|j| le(&|c| t[c * blk + j - 1], &|c| t[c * blk + j]));
        for (c, p) in prev.iter_mut().enumerate() { *p = t[c * blk + cnt - 1] }
        ok
    });
    Ok(ok)
}

/// `ks` cut left to right into runs whose code spans multiply into 64 bits: each run is one mixed-radix code a row
/// (`mixed`), so one grade sorts by all of its columns.
fn groups(ks: &[Key]) -> Vec<Range<usize>> {
    let (mut g, mut at, mut p) = (Vec::new(), 0, 1u128);
    for (i, k) in ks.iter().enumerate() {
        let (a, b) = k.span();
        let s = (b - a) as u128 + 1;
        match p.checked_mul(s).filter(|&q| q <= 1 << 64) { Some(q) => p = q, None => { g.push(at..i); (at, p) = (i, s) } }
    }
    g.push(at..ks.len());
    g
}

/// The mixed-radix code of the run `ks` (its first column the most significant) at each row `i`, a block at a time, or
/// at row `p[i]` under a permutation (the row-order codes read through it), with the least and greatest of them.
fn mixed(run: Runner, ks: &[Key], m: usize, p: Option<&[i64]>) -> Result<(Vec<u64>, u64, u64), String> {
    let sp: Vec<(u64, u64)> = ks.iter().map(Key::span).collect();
    // a span of every 64-bit code is a run of its own (`groups`), so its radix `2^64` wraps to 0 against an `acc` of 0
    let mix = |acc: u64, (a, b): (u64, u64), x: u64| acc.wrapping_mul((b - a).wrapping_add(1)).wrapping_add(x - a);
    let mut c = pod::zeros::<u64>("asc", "a run's mixed-radix codes", m)?;
    let g = Blocks::from(ks[0].c).g;
    // `move`: run out of line through the pool's slice, a by-reference capture is reloaded at every row
    map_at(run, &mut c, g.nblk(), &move |b| b * g.blk(), crate::QLEAN_COST_ARITH, g.blk() * 8 * ks.len(), &move |lo, hi, o: &mut [u64]| {
        let (sp, blk) = (&sp[..], g.blk());
        blocks(ks, lo..hi, move |at, cnt, t| {
            for (j, x) in o[at - lo * blk..][..cnt].iter_mut().enumerate() { *x = sp.iter().enumerate().fold(0, |acc, (k, &s)| mix(acc, s, t[k * blk + j])) }
            true
        })
    });
    if let Some(p) = p { c = gather(run, "a run's permuted codes", m, |i| c[p[i] as usize])? }
    let (mn, mx) = sort::keys_range(&c);
    Ok((c, mn, mx))
}

/// `Kernel.ascGrade` over the key columns `ks` of `m` rows each: `None` where the rows are already in order (`sorted`),
/// else the permutation. LSD over the runs of `groups`, the least significant first, each a stable grade of its codes
/// read through the permutation so far; a lone column in code order with no permutation yet is graded straight off
/// its blocks (`sort::order_enc`), every other run through its dense codes (`sort::grade_keys`).
pub fn grade(run: Runner, ks: &[Key], m: usize) -> Result<Option<Vec<i64>>, String> {
    if sorted(run, ks, m)? { return Ok(None) }
    let mut p: Option<Vec<i64>> = None;
    for g in groups(ks).into_iter().rev() {
        let mut o = pod::zeros::<i64>("asc", "a grade", m)?;
        match (&p, &ks[g.clone()]) {
            (None, [k]) if k.linear() => sort::order_enc(run, k.kind, false, false, &k.c, &mut o)?,
            (_, ks) => { let (c, mn, mx) = mixed(run, ks, m, p.as_deref())?; sort::grade_keys(run, &c, false, mn, mx, &mut o)? }
        }
        p = Some(match p { None => o, Some(p) => gather(run, "a grade", m, |i| p[o[i] as usize])? });
    }
    Ok(p)
}

/// `f(i)` at each row `i < m`, the rows cut across the pool: a grade's gathers (codes read through a permutation, one
/// permutation through another) are random reads, one row a unit.
fn gather<T: pod::Pod + Send>(run: Runner, what: &str, m: usize, f: impl Fn(usize) -> T + Sync) -> Result<Vec<T>, String> {
    let mut o = pod::zeros::<T>("asc", what, m)?;
    map_at(run, &mut o, m, &|i| i, crate::QLEAN_COST_ARITH, 16, &|lo, hi, o: &mut [T]| for (x, i) in o.iter_mut().zip(lo..hi) { *x = f(i) });
    Ok(o)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ffi::Sink;
    // a column block size other than the walker's: rows that cross two of its blocks are not one constant
    #[test] fn konst_is_one_block_of_width_0() {
        let (base, z, off) = ([5i64, 9], [0i64; 2], [0u64; 2]);
        for (width, second) in [([0u8, 0], Some(9)), ([0, crate::coc::NUL_FLAG], None), ([0, 1], None)] {
            let meta = crate::coc::Meta { lg: 6, base: &base, maxv: &z, off: &off, bsum: &z, width: &width, step: 1, n: 100, nblk: 2, mblk: 2 };
            let k = Key::new(Coc { meta, pack: &[0; 8] }, (8, false, false));
            assert_eq!((k.konst(0, 64), k.konst(64, 36), k.konst(0, 100), k.konst(64, 64)), (Some(5), second, None, None));
        }
    }
    #[test] fn codes_order_as_q_does() {
        assert_eq!(ord_key(4, false, true, 5), 0x8000_0005);
        assert_eq!(ord_key(4, false, true, 0xffff_ffff), 0x7fff_ffff);
        assert_eq!(ord_key(8, false, true, u64::MAX), 0x7fff_ffff_ffff_ffff);
        // totalOrder: -NaN below -inf below -1.0 below -0.0 below 0.0 below 1.0 below NaN
        let f = |x: f64| ord_key(8, true, false, x.to_bits());
        let g = |b: u64| ord_key(8, true, false, b);
        assert!(f(-1.0) < f(-0.0) && f(-0.0) < f(0.0) && f(0.0) < f(1.0) && f(1.0) < f(f64::NAN));
        assert!(g(0xfff8_0000_0000_0000) < f(f64::NEG_INFINITY) && f(f64::NEG_INFINITY) < f(-1.0));
        // f32 at its 4 bytes: the same order, the high word ignored
        let h = |x: f32| ord_key(4, true, false, x.to_bits() as u64);
        assert!(h(-1.0) < h(-0.0) && h(-0.0) < h(0.0) && h(0.0) < h(1.0) && h(1.0) < h(f32::NAN));
    }
    /// `lex_ranks` is the dense rank under `lex`, on small and large alphabets, short and long cells, and tied groups both
    /// below and above the `TIED` cutoff (many copies of one prefix).
    #[test] fn lex_ranks_are_dense_lex_ranks() {
        let check = |r: &[u64], u: &[(usize, usize)], what: &str| {
            let got = lex_ranks(crate::c::pool(), r, u).expect("lex_ranks");
            let mut o: Vec<usize> = (0..u.len()).collect();
            o.sort_by(|&a, &b| r[u[a].0..u[a].1].cmp(&r[u[b].0..u[b].1]));
            let mut want = vec![0u64; u.len()];
            for w in 1..o.len() { want[o[w]] = want[o[w - 1]] + (r[u[o[w - 1]].0..u[o[w - 1]].1] != r[u[o[w]].0..u[o[w]].1]) as u64 }
            assert_eq!(got, want, "{what}");
        };
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        for (alpha, len, cnt) in [(2u64, 3u64, 40usize), (2, 6, 500), (3, 12, 3000), (1 << 40, 5, 3000), (1, 70, 400), (4, 200, 300)] {
            let r: Vec<u64> = (0..cnt as u64 * len).map(|_| xs(&mut s) % alpha).collect();
            let u: Vec<(usize, usize)> = (0..cnt).map(|_| { let a = xs(&mut s) as usize % (r.len() / 2); (a, a + xs(&mut s) as usize % len as usize) }).collect();
            check(&r, &u, &format!("alpha {alpha} len {len} cnt {cnt}"));
        }
        // running frames (one start, every length) and overlapping windows of few values, each far past `TIED`
        for alpha in [1u64, 2, 1 << 40] {
            let r: Vec<u64> = (0..2000).map(|_| xs(&mut s) % alpha).collect();
            check(&r, &(0..700).map(|i| (0, i)).collect::<Vec<_>>(), &format!("frames alpha {alpha}"));
            check(&r, &(0..700).map(|i| (i % 13, i % 13 + i)).collect::<Vec<_>>(), &format!("windows alpha {alpha}"));
            check(&r, &(0..700).map(|i| (i % 5, 1300 - i % 3)).collect::<Vec<_>>(), &format!("suffixes alpha {alpha}"));
        }
    }
    /// The `pos` bound with no rows allocated: `2^63` rows are in order, one more is `ascWords`' error.
    #[test] fn pos_rows_bound() {
        assert_eq!(pos_rows(1 << 63), Ok(()));
        assert_eq!(pos_rows((1 << 63) + 1).unwrap_err(),
            "asc: a pos column of 9223372036854775809 rows is past 2^63, where its order codes wrap");
    }
    /// The words `x` as a `foR` column's metadata and pack, `Coc::view`ed by `col`.
    fn enc(x: &[i64]) -> [Vec<u8>; 2] {
        let o = Sink::new(x.len(), 8).expect("test: Sink allocation").answer(&Blocks::dense(pod::bytes(x), 8)).expect("test: Sink allocation");
        [0, 1].map(|i| o.borrow().field(i).bytes().to_vec())
    }
    fn col(e: &[Vec<u8>; 2], m: usize) -> Coc<'_> { crate::coc::view(&e[0], &e[1], m).ok().expect("asc test: view") }
    fn xs(s: &mut u64) -> u64 { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; *s }

    /// A `cells` table: `m` rows naming cells `ix`, the cells `lo .. hi` of a payload of atom columns `els` (type 4).
    struct T { m: usize, c: usize, ix: Vec<i64>, lo: Vec<i64>, hi: Vec<i64>, els: Vec<Vec<i64>>, atoms: Vec<(u8, Vec<i64>)> }
    struct E { ix: [Vec<u8>; 2], lo: [Vec<u8>; 2], hi: [Vec<u8>; 2], els: Vec<[Vec<u8>; 2]>, atoms: Vec<(u8, [Vec<u8>; 2])> }
    impl T {
        fn enc(&self) -> E {
            E { ix: enc(&self.ix), lo: enc(&self.lo), hi: enc(&self.hi), els: self.els.iter().map(|x| enc(x)).collect(),
                atoms: self.atoms.iter().map(|(t, x)| (*t, enc(x))).collect() }
        }
        /// the key list: the atom columns first and last around the `cells` column (none where `atoms` is empty)
        fn cols<'a>(&self, e: &'a E) -> Vec<Col<'a>> {
            let n = self.lo.len();
            let cells = Col::Cells(Cells { ix: Ix::of(Some(col(&e.ix, self.m))), c: self.c, lo: Ix::of(Some(col(&e.lo, n))),
                hi: Ix::of(Some(col(&e.hi, n))),
                els: e.els.iter().map(|x| Col::Atom(Key::new(col(x, self.c), order(4).expect("asc test: order")))).collect() });
            let atom = |(t, x): &'a (u8, [Vec<u8>; 2])| Col::Atom(Key::new(col(x, self.m), order(*t).expect("asc test: order")));
            let mut cs: Vec<Col> = e.atoms.iter().take(1).map(atom).collect();
            cs.push(cells);
            cs.extend(e.atoms.iter().skip(1).map(atom));
            cs
        }
        /// `n` cells over a payload of `nel` columns: each cell a shared prefix (one of `np`, `pl` long, drawn from
        /// `alpha` symbols) and a random tail up to `tl` long; row `i` names a random cell.
        fn make(s: &mut u64, m: usize, n: usize, np: usize, pl: usize, tl: usize, alpha: u64, nel: usize) -> T {
            let pre: Vec<Vec<Vec<i64>>> = (0..np).map(|_| (0..pl).map(|_| (0..nel).map(|_| (xs(s) % alpha) as i64).collect()).collect()).collect();
            let (mut els, mut lo, mut hi) = (vec![Vec::new(); nel], Vec::new(), Vec::new());
            for _ in 0..n {
                let p = &pre[xs(s) as usize % np];
                let cut = if pl == 0 { 0 } else { xs(s) as usize % (pl + 1) };
                let t = if tl == 0 { 0 } else { xs(s) as usize % (tl + 1) };
                lo.push(els[0].len() as i64);
                for e in p[..cut].iter().cloned().chain((0..t).map(|_| (0..nel).map(|_| (xs(s) % alpha) as i64).collect())) {
                    for (c, v) in els.iter_mut().zip(e) { c.push(v) }
                }
                hi.push(els[0].len() as i64);
            }
            let c = els[0].len();
            T { m, c, ix: (0..m).map(|_| (xs(s) % n as u64) as i64).collect(), lo, hi, els, atoms: Vec::new() }
        }
    }

    /// `SK_U64` over words on both sides of `2^63` in one block and across blocks: the order is the unsigned one where
    /// `SK_I64` puts every word past `2^63` first (the writer's metadata is signed, `kwin::key_ends`).
    #[test] fn u64_order_spans_the_sign_bit() {
        let (mut s, n) = (0x9e37_79b9_7f4a_7c15u64, 5_000usize);
        for shape in 0..3 {
            let mut x: Vec<u64> = (0..n).map(|_| xs(&mut s) >> (xs(&mut s) % 3)).collect();
            if shape > 0 { x.sort() }
            if shape == 2 { x.reverse() }
            let o = Sink::new(n, 8).and_then(|k| k.answer_nul(&Blocks::dense(pod::bytes(&x), 8), &[])).expect("test: Sink");
            let e: [Vec<u8>; 2] = [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
            let c = col(&e, n);
            assert_eq!(sort::ascending_enc(crate::c::pool(), SK_U64, false, false, &c), Ok(shape == 1), "ascending_enc shape {shape}");
            let (mn, mx) = crate::kwin::range(SK_U64, &c);
            assert!(x.iter().all(|&v| mn <= v && v <= mx), "range shape {shape}");
            let mut want: Vec<i64> = (0..n as i64).collect();
            want.sort_by_key(|&i| x[i as usize]);
            let mut g = vec![0i64; n];
            sort::order_enc(crate::c::pool(), SK_U64, false, false, &c, &mut g).expect("order_enc");
            assert_eq!(g, want, "order_enc shape {shape}");
        }
    }

    /// The threaded grades against a stable sort: `order_enc` (grade and rank, ascending and descending) over columns whose
    /// spans reach the permutation, each counting table length, each radix digit width and the full 64 bits (the
    /// unpacked passes), mixed block widths among them, and `grade_keys` over the same words as keys. Under `cargo test`
    /// the pool cuts every pass three ways, so the chunked passes run on real threads.
    /// `keys_blk` and `ascending_enc` read the residuals (an odd width at its power-of-two lane, the order refuted from the
    /// block metadata first) and agree with the decoded column at every width, at a step above 1 and with null rows.
    #[test] fn keys_and_order_read_the_residuals() {
        let (mut s, n) = (0x243f_6a88_85a3_08d3u64, 20_000usize);
        for bits in 1..=40u32 { for (step, nuls) in [(1u64, 0u8), (3, 0), (1, 1), (1, 2)] { for shape in 0..3 {
            let mut x: Vec<i64> = (0..n).map(|_| ((xs(&mut s) >> (64 - bits)) * step) as i64).collect();
            if shape > 0 { x.sort() }
            if shape == 2 { x.reverse() }
            // null rows: none, about a quarter scattered, or the first row alone
            let nul: Vec<u8> = (0..n.div_ceil(8)).map(|i| match nuls { 1 => xs(&mut s) as u8 & 0x11, 2 => (i == 0) as u8, _ => 0 }).collect();
            let o = Sink::new(n, 8).and_then(|k| k.step(step)).and_then(|k| k.answer_nul(&Blocks::dense(pod::bytes(&x), 8), &nul)).expect("test: Sink");
            let e: [Vec<u8>; 2] = [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
            let c = col(&e, n);
            assert!(c.meta.nblk >= 3, "test: {} blocks, want 3 or more", c.meta.nblk);
            let mut dec = vec![0i64; n];
            for (b, at, cnt) in (0..c.meta.nblk).map(|b| (b, b * c.meta.blk(), Blocks::from(c).span(b).1)) {
                c.decode_blk(b, cnt, &mut dec[at..at + cnt]);
                let mut k = vec![0u64; cnt];
                crate::kwin::keys_blk(SK_I64, &c, b, &mut k);
                assert!(k.iter().zip(&dec[at..at + cnt]).all(|(&k, &d)| k == d as u64 ^ (1 << 63)), "keys_blk bits {bits} step {step} nuls {nuls} block {b}");
            }
            for (desc, strict) in [(false, false), (false, true), (true, false), (true, true)] {
                let want = dec.windows(2).all(|p| match (desc, strict) { (false, false) => p[0] <= p[1], (false, true) => p[0] < p[1], (true, false) => p[0] >= p[1], (true, true) => p[0] > p[1] });
                assert_eq!(sort::ascending_enc(crate::c::pool(), SK_I64, desc, strict, &c), Ok(want), "ascending_enc bits {bits} step {step} nuls {nuls} shape {shape} desc {desc} strict {strict}");
            }
        } } }
    }
    #[test] fn grades_are_the_stable_sort() {
        let mut s = 0x6a09_e667_f3bc_c909u64;
        for n in [70_000usize, 300_000, 1_100_000] {
            let spans: [&dyn Fn(&mut u64, usize) -> i64; 9] = [&|s, _| (xs(s) % 200) as i64 - 100, &|s, _| (xs(s) % 3000) as i64,
                &|s, _| (xs(s) % 60_000) as i64, &|s, _| (xs(s) >> 44) as i64, &|s, _| (xs(s) >> 34) as i64 - (1 << 29),
                &|s, _| (xs(s) >> 24) as i64, &|s, _| xs(s) as i64, &|s, i| (xs(s) >> (64 - [8, 24, 40, 63][(i >> 10) % 4])) as i64,
                &|s, i| if i % 7 == 0 { (xs(s) >> 40) as i64 } else { (xs(s) % 5) as i64 }];
            let mut perm: Vec<i64> = (0..n as i64).collect();
            for i in (1..n).rev() { perm.swap(i, xs(&mut s) as usize % (i + 1)) }
            let cols: Vec<Vec<i64>> = core::iter::once(perm).chain(spans.iter().map(|f| (0..n).map(|i| f(&mut s, i)).collect())).collect();
            for (ci, x) in cols.iter().enumerate() {
                let e = enc(x);
                let c = col(&e, n);
                for desc in [false, true] {
                    let mut want: Vec<usize> = (0..n).collect();
                    want.sort_by(|&a, &b| if desc { x[b].cmp(&x[a]) } else { x[a].cmp(&x[b]) });
                    let mut inv = vec![0i64; n];
                    for (r, &i) in want.iter().enumerate() { inv[i] = r as i64 }
                    let want: Vec<i64> = want.into_iter().map(|i| i as i64).collect();
                    for rank in [false, true] {
                        let mut o = vec![-1i64; n];
                        sort::order_enc(crate::c::pool(), SK_I64, desc, rank, &c, &mut o).expect("order_enc");
                        assert!(&o == if rank { &inv } else { &want }, "order_enc n {n} column {ci} desc {desc} rank {rank}");
                    }
                    let k: Vec<u64> = x.iter().map(|&v| (v as u64) ^ (1 << 63)).collect();
                    let (mn, mx) = sort::keys_range(&k);
                    let mut o = vec![-1i64; n];
                    sort::grade_keys(crate::c::pool(), &k, desc, mn, mx, &mut o).expect("grade_keys");
                    assert!(o == want, "grade_keys n {n} column {ci} desc {desc}");
                }
            }
        }
    }
    /// `answers` against the generic path (`grade_cols`, then `permuted` for each column and the permutation), bytes equal.
    fn answers_as_generic(ks: &[Col], cs: &[Ix], m: usize, what: &str) {
        let parts = |o: &crate::lean::O| [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
        let run = crate::c::pool();
        let (vs, perm) = answers(run, ks, cs, m).expect("answers");
        let nk = ks.iter().position(|k| matches!(k, Col::Pos)).unwrap_or(ks.len());
        let p = if nk == 0 { None } else { grade_cols(run, &ks[..nk], m).expect("grade_cols") };
        assert_eq!(vs.len(), cs.len(), "{what}");
        for (i, (c, v)) in cs.iter().zip(&vs).enumerate() {
            assert!(parts(v) == parts(&permuted(c, p.as_deref(), m, None).expect("permuted")), "{what}: column {i}");
        }
        assert!(parts(&perm) == parts(&permuted(&Ix::Pos, p.as_deref(), m, None).expect("permuted")), "{what}: permutation");
    }
    /// The sorted column and permutation off the radix records, and each shape beside them: spans at the 64-bit record
    /// bound and one past it, one varying digit, a constant middle digit, negatives, heavy ties (stability), runs longer
    /// than a block, counting and permutation spans, a `pos` key with a carried column, row counts off the block.
    #[test] fn answers_are_the_generic_answers() {
        let mut s = 0x1319_8a2e_0370_7344u64;
        for n in [2usize, 1000, 70_001, 300_000] {
            // `n` in (2^16, 2^17] has 17 index bits: 47 key bits make a 64-bit record, 48 do not fit
            let mut shapes: Vec<(&str, Vec<i64>)> = Vec::new();
            for (name, hi) in [("47 bits", 1u64 << 46), ("48 bits", 1 << 47), ("45 bits", 1 << 44), ("46 bits", 1 << 45), ("64 bits", 1 << 63)] {
                let mut x: Vec<i64> = (0..n).map(|_| (xs(&mut s) % hi.saturating_mul(2).max(1)) as i64).collect();
                (x[0], x[n - 1]) = (hi.saturating_mul(2).wrapping_sub(1) as i64, 0);
                shapes.push((name, x));
            }
            shapes.push(("one digit", (0..n).map(|_| ((xs(&mut s) % 7) << 40) as i64).collect()));
            shapes.push(("constant middle digit", (0..n).map(|_| ((xs(&mut s) % 5) << 26 | xs(&mut s) % 100) as i64 - 3).collect()));
            shapes.push(("negative", (0..n).map(|_| (xs(&mut s) % (1 << 33)) as i64 - (1 << 32)).collect()));
            shapes.push(("ties, constant blocks", (0..n).map(|_| [-(1i64 << 30), 0, 5, 1 << 30][xs(&mut s) as usize % 4]).collect()));
            shapes.push(("countable", (0..n).map(|_| (xs(&mut s) % 300) as i64 - 100).collect()));
            shapes.push(("countable, empty buckets", (0..n).map(|_| [-5i64, 0, 900][xs(&mut s) as usize % 3]).collect()));
            shapes.push(("countable, one large bucket", (0..n).map(|_| if xs(&mut s) % 100 == 0 { (xs(&mut s) % 1000) as i64 } else { 7 }).collect()));
            shapes.push(("permutation", (0..n).map(|i| ((i * 7919 + 3) % n) as i64).collect()));
            shapes.push(("span n - 1, repeats", (0..n).map(|i| if i == 0 { n as i64 - 1 } else { (xs(&mut s) % n as u64 / 2) as i64 }).collect()));
            shapes.push(("sorted", (0..n as i64).map(|i| i / 3 * 100_000).collect()));
            shapes.push(("reversed", (0..n as i64).rev().map(|i| i * 100_000).collect()));
            shapes.push(("nearly sorted", (0..n as i64).map(|i| (i ^ 1) * 100_000).collect()));
            let carried = enc(&(0..n).map(|_| xs(&mut s) as i64 >> 20).collect::<Vec<_>>());
            for (name, x) in &shapes {
                let e = enc(x);
                let k = Key::new(col(&e, n), order(4).expect("order"));
                if n == 70_001 && name.ends_with("bits") {
                    let mut o = vec![0i64; n];
                    let r = sort::order_keyed(crate::c::pool(), SK_I64, false, false, &k.c, &mut o, true).expect("order_keyed");
                    assert_eq!(r.is_some(), matches!(*name, "45 bits" | "46 bits" | "47 bits"), "{name}: records");
                }
                if n == 70_001 && name.starts_with("countable") {
                    let mut o = vec![0i64; n];
                    let r = sort::order_keyed(crate::c::pool(), SK_I64, false, false, &k.c, &mut o, true).expect("order_keyed");
                    assert!(matches!(r, Some(sort::Keyed::Counts { .. })), "{name}: counts");
                }
                let kc = Ix::of(Some(col(&e, n)));
                answers_as_generic(&[Col::Atom(k)], &[kc], n, &format!("n {n} {name}"));
                answers_as_generic(&[Col::Atom(k), Col::Pos, Col::Atom(Key::new(col(&carried, n), order(4).expect("order")))],
                    &[kc, Ix::Pos, Ix::of(Some(col(&carried, n)))], n, &format!("n {n} {name}, carried"));
            }
        }
    }

    /// `permuted` against the column's definition, row `i` read by `Coc::get` at `p[i]` through the same writer: equal bytes
    /// for one width (odd, a lane, 0), mixed widths (64-bit words among them), flagged null blocks, row counts off the
    /// block, and a permutation of single rows (`runs`' short path) or of whole runs (its decoded-block path).
    #[test] fn permuted_is_the_gather_by_get() {
        let mut s = 0x2545_f491_4f6c_dd1du64;
        for m in [1usize, 1023, 1031, 5000, 3 * crate::BLK] {
            let ws: [&dyn Fn(usize) -> u32; 4] = [&|_| 24, &|_| 16, &|_| 0, &|i| [8, 40, 64, 3][(i >> 10) % 4]];
            for (wi, w) in ws.iter().enumerate() {
                let x: Vec<i64> = (0..m).map(|i| match w(i) { 0 => 7, b => (xs(&mut s) >> (64 - b)) as i64 }).collect();
                // nulls in block 1 only (every 7th row), or none
                let nb: Vec<u8> = (0..m.div_ceil(8)).map(|k| (0..8).fold(0u8, |a, j| a | (((k * 8 + j) >> 10 == 1 && (k * 8 + j) % 7 == 0) as u8) << j)).collect();
                for nul in [&[][..], &nb[..]] {
                    let o = Sink::new(m, 8).expect("test: Sink").answer_nul(&Blocks::dense(pod::bytes(&x), 8), nul).expect("test: Sink");
                    let e = [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
                    let c = col(&e, m);
                    let fl = c.nuls();
                    let mut shuf: Vec<i64> = (0..m as i64).collect();
                    for i in (1..m).rev() { shuf.swap(i, xs(&mut s) as usize % (i + 1)) }
                    // runs of 300 rows in order, the runs last first
                    let runs: Vec<i64> = (0..m.div_ceil(300)).rev().flat_map(|k| (k * 300) as i64..((k + 1) * 300).min(m) as i64).collect();
                    for p in [shuf, runs] {
                        let got = permuted(&Ix::of(Some(c)), Some(&p), m, fl.as_deref()).expect("permuted");
                        let on: Vec<u8> = fl.as_deref().map_or(Vec::new(), |b| { let mut o = vec![0u8; m.div_ceil(8)]; for (i, &r) in p.iter().enumerate() { if crate::enc::is_nul(b, r as usize) { o[i >> 3] |= 1 << (i & 7) } } o });
                        let want = Sink::new(m, 8).expect("test: Sink").enc().write_nul(&|buf: &mut [i64], i0: usize| for (o, &i) in buf.iter_mut().zip(&p[i0..]) { *o = c.get(i as usize) }, false, &on).expect("test: Sink").expect("test: no size test");
                        let parts = |o: &crate::lean::O| [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
                        assert_eq!(parts(&got), parts(&want), "m {m} widths {wi} nul {} p[0] {}", !nul.is_empty(), p[0]);
                        let pos = Sink::new(m, 8).expect("test: Sink").enc().answer(&Blocks::dense(pod::bytes(&p), 8)).expect("test: Sink");
                        assert_eq!(parts(&permuted(&Ix::Pos, Some(&p), m, None).expect("permuted")), parts(&pos), "pos, m {m}");
                    }
                }
            }
        }
    }

    /// `kasc`'s phases on synthetic data: two columns of random words below `2^ASC_BITS` (24) at `ASC_M` rows (3·2^24, the
    /// size of `≫`'s expansion at 2^24), the grade, then the columns and the permutation written through it.
    /// `QLEAN_THREADS=24 cargo test --release --features std -- --ignored bench_perm --nocapture`
    /// `ASC_MIX=1`: the words of block `b` below `2^(8, 24, 40)[b % 3]`, so the blocks' widths differ (`one_width` 255).
    #[test] #[ignore] fn bench_perm() {
        let env = |k: &str, d: usize| std::env::var(k).ok().map(|s| s.parse().expect("bench_perm: ASC_M/ASC_BITS/ASC_MIX not a number")).unwrap_or(d);
        let (m, bits, mix) = (env("ASC_M", 3 << 24), env("ASC_BITS", 24), env("ASC_MIX", 0) != 0);
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let e: Vec<_> = (0..2).map(|_| enc(&(0..m).map(|i| (xs(&mut s) >> (64 - if mix { [8, 24, 40][(i >> 10) % 3] } else { bits })) as i64).collect::<Vec<_>>())).collect();
        let cs: Vec<Coc> = e.iter().map(|e| col(e, m)).collect();
        let ks: Vec<Col> = cs.iter().map(|&c| Col::Atom(Key::new(c, order(4).expect("order")))).collect();
        for r in 0..3 {
            let t0 = std::time::Instant::now();
            let p = grade_cols(crate::c::pool(), &ks, m).expect("grade").expect("unsorted");
            let t1 = std::time::Instant::now();
            for c in &cs { core::hint::black_box(permuted(&Ix::of(Some(*c)), Some(&p), m, None).expect("permuted")); }
            let t2 = std::time::Instant::now();
            core::hint::black_box(permuted(&Ix::Pos, Some(&p), m, None).expect("permuted"));
            std::println!("run {r}: grade {:?} cols {:?} perm {:?}", t1 - t0, t2 - t1, t2.elapsed());
        }
    }

    /// `grade_cols` of one i64 column read from a raw little-endian file: `GRADE_FILE`, its first `GRADE_N` words; prints
    /// the code span, the median of 5 runs in ns/row and an FNV hash of the grade (the A/B byte-identity check).
    /// `GRADE_FILE=.. GRADE_N=.. QLEAN_THREADS=24 cargo test --release --features std -- --ignored bench_grade_file --nocapture`
    #[test] #[ignore] fn bench_grade_file() {
        use std::io::Read;
        let f = std::env::var("GRADE_FILE").expect("bench_grade_file: GRADE_FILE unset");
        let n: usize = std::env::var("GRADE_N").expect("bench_grade_file: GRADE_N unset").parse().expect("bench_grade_file: GRADE_N not a number");
        let mut b = vec![0u8; n * 8];
        std::fs::File::open(&f).unwrap_or_else(|e| panic!("bench_grade_file: open {f}: {e}")).read_exact(&mut b).unwrap_or_else(|e| panic!("bench_grade_file: read {n} words of {f}: {e}"));
        let x: Vec<i64> = b.chunks_exact(8).map(|w| i64::from_le_bytes(w.try_into().expect("8 bytes"))).collect();
        let e = enc(&x);
        let k = Key::new(col(&e, n), order(4).expect("order"));
        let (lo, hi) = k.span();
        let mut h = 0u64;
        let mut t: Vec<_> = (0..5).map(|_| {
            let t0 = std::time::Instant::now();
            let p = grade_cols(crate::c::pool(), &[Col::Atom(k)], n).expect("grade");
            let d = t0.elapsed();
            h = p.map_or(0, |p| p.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &v| (h ^ v as u64).wrapping_mul(0x100_0000_01b3)));
            d
        }).collect();
        t.sort();
        std::println!("GRADE file {f} n {n} span {} ns/row {:.2} hash {h:016x}", hi - lo, t[2].as_nanos() as f64 / n as f64);
    }

    /// `cargo test --release --features std -- --ignored bench_asc --nocapture`: (a) 1e6 scalar i64 rows, (b) 2e5
    /// cells of ~50 with long shared prefixes, (c) 2e5 short cells; each the median of 5 runs of `grade_cols`.
    #[test] #[ignore] fn bench_asc() {
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let time = |what: &str, cs: &[Col], m: usize| {
            let mut t: Vec<_> = (0..5).map(|_| { let t0 = std::time::Instant::now(); core::hint::black_box(grade_cols(crate::c::pool(), cs, m)); t0.elapsed() }).collect();
            t.sort();
            std::println!("{what}: {:?}", t[2]);
        };
        let which = std::env::var("ASC_BENCH").unwrap_or_default();
        if which.is_empty() || which.contains('a') {
            let x: Vec<i64> = (0..1_000_000).map(|_| xs(&mut s) as i64).collect();
            let e = enc(&x);
            time("(a) 1e6 scalar i64", &[Col::Atom(Key::new(col(&e, x.len()), order(4).expect("order")))], x.len());
        }
        if which.is_empty() || which.contains('b') {
            let t = T::make(&mut s, 200_000, 200_000, 50, 48, 4, 3, 1);
            let e = t.enc();
            time("(b) 2e5 cells ~50, shared prefixes", &t.cols(&e), t.m);
        }
        if which.is_empty() || which.contains('c') {
            let t = T::make(&mut s, 200_000, 200_000, 1, 0, 4, 1000, 1);
            let e = t.enc();
            time("(c) 2e5 cells 0..4", &t.cols(&e), t.m);
        }
    }
}
