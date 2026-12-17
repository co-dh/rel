#![forbid(unsafe_code)]
//! Column (a), scan.rs (A14): the running scans (sums, prds, mins, maxs, fills) over a dense payload and
//! the block skips over an encoded one. `scan_fill` and `scan_any_null` are AVX-512 in C: their vector bodies are in
//! `simd.rs`, which this module calls and finishes (the groups that hold a null, the tail).
use crate::pod::{self};
use crate::blocks::{Blocks, Grid, Src, tag};
use crate::coc::Coc;
use crate::cocops::{EQ, GE, GT, LE, LT, NE};
use crate::ffi::Sink;

use crate::lean::{B, O};
use alloc::{format, string::String, vec::Vec};

// the verb, as QLean/Kernel/Scan.lean's `Verb` in constructor order


// ---- readers: the signed widths sign-extend and `byte` zero-extends; a boolean is one bit, LSB first ----

// ---- null tests: `0N` is the minimum of each signed width, byte and boolean have none, `char`'s is the blank ----

// ---- writers: an element's bytes. Truncating (the wrap of rules 3 and 4); `ws_i32` the narrowing `sums` answering
// `0N` on overflow ----














// ---- K3 (scan.rs `sc_bits_run`, `ema_*`, `mw_sent`, `mw_seed`, `mw_open`, `mw_close`) ----







// ---- the moving-window engine: scan.rs `mw_run` and its window macros (K4) ----















// ---- B7/B8: the column entry points of scan.rs's twelve Lean exports (ffi/scan.rs), over the payloads' bytes ----











#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{vec, vec::Vec};
    // `Col::nuls` against HEAD's row reads (`Coc::is_nul`): flagged blocks with some and all rows null and an unflagged
    // one, windows that start mid-block and cross blocks or the column's end, alone and as a `Cat` segment
    #[test] fn col_nuls_reads_flagged_blocks() {
        use crate::testutil::{Hand, mix};
        for w in [0u8, 1, 3, 7, 8, 13, 16, 31, 32, 33, 63, 64] {
            let h = Hand::new(10, &[(w, true), (w, false), (w, true)], |_| 0, |b, j| if b == 2 || j % 5 == 1 { 0 } else { mix(b, j) | 1 });
            let (c, a) = (h.coc(3 * BLK - 7), h.coc(100));
            let row = |c: &crate::coc::Coc, i: usize| (i < c.meta.n && c.is_nul(i)) as u64;
            let segs = [(0usize, 100usize, Col::Blk(Blocks::from(a), 8, !0)), (100, 100 + c.meta.n, Col::Blk(Blocks::from(c), 8, !0))];
            for (lo, len) in [(0, BLK), (3, 70), (BLK - 5, BLK), (2 * BLK + 1, BLK), (3 * BLK, 9)] {
                let mut out = vec![7u64; len];
                Col::Blk(Blocks::from(c), 8, !0).nuls(lo, &mut out);
                assert_eq!(out, (lo..lo + len).map(|i| row(&c, i)).collect::<Vec<_>>(), "w {w} lo {lo}");
                Col::Cat(&segs).nuls(lo, &mut out);
                let cat = |i: usize| if i < 100 { row(&a, i) } else { row(&c, i - 100) };
                assert_eq!(out, (lo..lo + len).map(cat).collect::<Vec<_>>(), "cat w {w} lo {lo}");
            }
        }
    }

    // `Op.fto` (Rel/Kernel/Op.lean's `#guard`s): rounding to `f32`, `-0` and an underflow to `-0` as `+0`, NaN as `2^63`
    #[test]
    fn fto() {
        let b = f64::to_bits;
        assert_eq!(op_word(FTO + 6, 0, b(2.5)), b(2.5));
        assert_eq!(op_word(FTO + 6, 0, b(-0.0)), 0);
        assert_eq!(op_word(FTO + 6, 0, b(f64::NAN)), 1 << 63);
        assert_eq!(op_word(FTO + 5, 0, b(0.1)), 0x3dcc_cccd);
        assert_eq!(op_word(FTO + 5, 0, b(-1e-50)), 0);
        assert_eq!(op_word(FTO + 5, 0, b(1e300)), 0x7f80_0000);
        assert_eq!(op_word(FTO + 4, 0, b(1.0)), 1 << 63);
    }

    // `2 msum 0W 0N 1 5 7`: the prefix past `O`'s range is null and stays null at both ends of the window; at 64 bits
    // the prefix wraps instead, onto the null and then past it
}

// ---------------------------------------------------------------- `kscan` (Rel/Kernel/Scan.lean, design §4)

/// `QAtomicType`'s constructor indices `kscan` tells apart (Rel/Kernel/Value.lean's order).
pub const QT_BOOLEAN: u8 = 0;
/// `QAtomicType.width` at the constructor index `t`: `None` at `sym` (9) and `general` (12).
pub fn qtype_width(t: u8) -> Option<usize> {
    match t { 0 | 1 | 7 | 8 => Some(1), 2 => Some(2), 3 | 5 | 10 => Some(4), 4 | 6 | 9 | 11 => Some(8), _ => None }
}

/// `Int.fdiv` and `Int.fmod` cut to 64 bits (`Int64.ofInt`): floored, so `i64::MIN / -1` wraps to `i64::MIN`; `y != 0`.
fn fdivmod(x: i64, y: i64) -> (u64, u64) {
    let (mut q, mut r) = (x.wrapping_div(y), x.wrapping_rem(y));
    if r != 0 && (r < 0) != (y < 0) {
        q = q.wrapping_sub(1);
        r = r.wrapping_add(y);
    }
    (q as u64, r as u64)
}
/// `Op.widen32`: an `f32` word widened, a NaN keeping its sign as the quiet `f64` NaN.
fn widen32(x: u64) -> u64 {
    let b = x as u32;
    let v = f32::from_bits(b);
    if v.is_nan() { ((b >> 31) as u64) << 63 | 0x7ff8_0000_0000_0000 } else { (v as f64).to_bits() }
}

/// `Op.eval` (Rel/Kernel/Op.lean) at the constructor index `op`, one scan step on raw words: the integer ops on `i64`
/// wrapping, the `f` ops on `f64` bits, a boolean the word 0 or 1. `Err` is the Lean `.error` text, word for word.
pub fn op_eval(op: u8, a: u64, x: u64) -> Result<u64, &'static str> {
    match (op, a, x) {
        (3, _, 0) => Err("Op.div: integer division by 0"), (4, _, 0) => Err("Op.mod: integer remainder by 0"),
        (47, 0, _) => Err("Op.rdiv: integer division by 0"), (48, 0, _) => Err("Op.rmod: integer remainder by 0"),
        _ => Ok(op_word(op, a, x)),
    }
}
/// `Op.readsDivisor`: `rdiv` and `rmod`, whose failure depends on the running value, not on the element.
pub fn reads_divisor(op: u8) -> bool { matches!(op, 47 | 48) }
/// `Op.stepFails`: the chain step `(o, c)` fails at some word.
fn step_fails(o: u8, c: u64) -> bool { o == 3 || o == 4 || (reads_divisor(o) && c == 0)
}
/// `op_eval` where it has an answer: its errors (`div`, `mod` by 0; `rdiv`, `rmod` by a 0 carry) are excluded by the caller (`kscan`'s `zero`
/// test runs before any row), so the loop over a block's rows carries no `Result`.
#[inline(always)]
pub fn op_word(op: u8, a: u64, x: u64) -> u64 {
    use crate::c as m;
    let (i, f, w, fw) = (|v: u64| v as i64, f64::from_bits, |b: bool| b as u64, f64::to_bits);
    // a NaN is the least value (`Op.fle'`), so `fmin`/`fmax` choose under a total order
    let fle = |a: u64, x: u64| f(a).is_nan() || (!f(x).is_nan() && f(a) <= f(x));
    // which NaN operand `+ - * /` return is unspecified (LLVM commutes `fadd`/`fmul` freely, so release and debug
    // differ): fixed here as IEEE 754's recommendation and x86's scalar rule, the first NaN operand quieted
    let ar = |r: f64| if !r.is_nan() { fw(r) } else if f(a).is_nan() { a | 1 << 51 } else if f(x).is_nan() { x | 1 << 51 } else { fw(r) };
    match op {
        0 => a.wrapping_add(x), 1 => a.wrapping_sub(x), 2 => a.wrapping_mul(x),
        3 => fdivmod(i(a), i(x) | (x == 0) as i64).0,
        4 => fdivmod(i(a), i(x) | (x == 0) as i64).1,
        47 => fdivmod(i(x), i(a) | (a == 0) as i64).0, 48 => fdivmod(i(x), i(a) | (a == 0) as i64).1,
        5 => if i(x) < i(a) { x } else { a }, 6 => if i(a) < i(x) { x } else { a },
        7 => x.wrapping_neg(), 8 => if i(x) < 0 { x.wrapping_neg() } else { x },
        9 => w(a == x), 10 => w(a != x), 11 => w(i(a) < i(x)), 12 => w(i(a) <= i(x)), 13 => w(i(x) < i(a)), 14 => w(i(x) <= i(a)),
        15 => a & x, 16 => a | x, 17 => x ^ 1, 18 => a, 19 => x,
        20 => ar(f(a) + f(x)), 21 => ar(f(a) - f(x)), 22 => ar(f(a) * f(x)), 23 => ar(f(a) / f(x)), 24 => fw(m::pow(f(a), f(x))),
        25 => if fle(a, x) { a } else { x }, 26 => if fle(a, x) { x } else { a },
        27 => x ^ 0x8000_0000_0000_0000, 28 => x & 0x7fff_ffff_ffff_ffff,
        29 => fw(m::sqrt(f(x))), 30 => fw(m::exp(f(x))), 31 => fw(m::log(f(x))), 32 => fw(m::sin(f(x))), 33 => fw(m::cos(f(x))),
        34 => fw(m::tan(f(x))), 35 => fw(m::asin(f(x))), 36 => fw(m::acos(f(x))), 37 => fw(m::atan(f(x))),
        38 => fw(crate::ew::floor64(f(x))), 39 => crate::ew::round_even(x),
        40 => w(f(a) == f(x)), 41 => w(f(a) != f(x)), 42 => w(f(a) < f(x)), 43 => w(f(a) <= f(x)), 44 => w(f(x) < f(a)), 45 => w(f(x) <= f(a)),
        46 => widen32(x), 49 => mix_word(x), NULL => a,
        // `fto t`, the last constructor: its code is `FTO + t`; `cast s t`: `CAST + 13 s + t` (`op_code`)
        c if c >= FTO => fto_word(c - FTO, x),
        _ => cast_word(op, x),
    }
}

/// `Op.mixWord` (Rel/Kernel/Op.lean): splitmix64 at the counter `x`, the finaliser of `(x + 1)·γ`, halved into `[0, 2^63)`.
pub fn mix_word(x: u64) -> u64 {
    let z = x.wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (z ^ (z >> 31)) >> 1
}

/// The code of `Op.fto t` is `FTO + t` (`t` a `QAtomicType` index), past every cast's code.
pub const FTO: u8 = CAST + 13 * 13;

/// `Op.eval (.fto t)` (Rel/Kernel/Op.lean `ftoWord`): the `f64` word `x` as the word of the float atom `t` nearest it
/// (`as f32` rounds to nearest even, as Lean's `Float.toFloat32`), a zero as `+0`; `2^63` at a NaN or a `t` holding
/// no float.
pub fn fto_word(t: u8, x: u64) -> u64 {
    const NONE: u64 = 1 << 63;
    let f = f64::from_bits(x);
    if f.is_nan() { return NONE }
    match t {
        6 => if f == 0.0 { 0 } else { x },
        5 => { let g = f as f32; if g == 0.0 { 0 } else { g.to_bits() as u64 } }
        _ => NONE,
    }
}

/// `Op.null` (code 50): the row's null flag, read from the seed's block metadata and residuals (`Col::nuls`); as a step it keeps the carry, like `first`.
pub const NULL: u8 = 50;

/// The code of `Op.cast s t` is `CAST + 13 * s + t` (`s`, `t` `QAtomicType` indices, below 13): one `u8` names every op.
pub const CAST: u8 = 51;

/// The op code of the Lean `Op` `o`: a nullary op is the scalar of its constructor index, `cast s t` (tag 51) a ctor
/// whose two `QAtomicType` fields are its scalar bytes 0 and 1, `fto t` (tag 52) one whose field is byte 0.
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
pub fn op_code(o: crate::lean::B) -> u8 {
    if o.is_scalar() { o.unbox() as u8 }
    else if o.tag() == CAST as u32 { CAST + 13 * o.u8_field(0) + o.u8_field(1) }
    else { FTO + o.u8_field(0) }
}

/// `Op.eval (.cast s t)` (Rel/Kernel/Cast.lean `castWord`) at the code `CAST + 13 s + t`: the word `x` read at `s`
/// (`ofBits`), its value, and the word of `t` holding exactly that value (`QAtomicType.embed`, `word`: an integer
/// sign-extended, a float's bits, `+0` the one zero); `2^63` where there is none (a null, an infinity, a NaN, a value
/// `t` does not hold exactly, an atom holding no number). Lean's rounding-free `floatBits` is the native conversion
/// checked exact by converting back.
pub fn cast_word(code: u8, x: u64) -> u64 {
    const NONE: u64 = 1 << 63;
    #[derive(Clone, Copy)] enum V { I(i64), F(f64) }
    // an ordered atom holding no number reads as the number atom it is stored as (`ordNum`, `storeFmt?`):
    // `char` as `u8`, `date` as `i32`, `datetime` as `i64`
    let store = |a: u8| match a { 7 => 1, 10 => 3, 11 => 4, a => a };
    let (s, t) = (store((code - CAST) / 13), store((code - CAST) % 13));
    let int = |k: i64, nul: i64| if k == nul { None } else { Some(V::I(k)) };
    let v = match s {
        1 => Some(V::I(x as u8 as i64)),
        8 => int(x as u8 as i8 as i64, i8::MIN as i64),
        2 => int(x as u16 as i16 as i64, i16::MIN as i64),
        3 => int(x as u32 as i32 as i64, i32::MIN as i64),
        4 => int(x as i64, i64::MIN),
        5 => Some(f32::from_bits(x as u32) as f64).filter(|f| f.is_finite()).map(V::F),
        6 => Some(f64::from_bits(x)).filter(|f| f.is_finite()).map(V::F),
        _ => None,
    };
    // an integer `t` holds `k` where `k` is in its range; a float holds `k` where the conversion back is `k`
    let at = |lo: i64, hi: i64| v.and_then(|v| match v {
        V::I(k) => Some(k),
        // `f as i64` is exact below 2^63 in magnitude; converting back tests integrality without `fract` (not in `core`)
        V::F(f) => (-9223372036854775808.0 <= f && f < 9223372036854775808.0 && f as i64 as f64 == f).then_some(f as i64),
    }).filter(|k| lo <= *k && *k <= hi).map(|k| k as u64);
    let zero = |b: u64, z: bool| if z { 0 } else { b };
    let r = match t {
        1 => at(0, 255),
        8 => at(-(i8::MAX as i64), i8::MAX as i64),
        2 => at(-(i16::MAX as i64), i16::MAX as i64),
        3 => at(-(i32::MAX as i64), i32::MAX as i64),
        4 => at(-i64::MAX, i64::MAX),
        5 => v.and_then(|v| match v {
            V::I(k) => { let g = k as f32; (g as i128 == k as i128).then(|| zero(g.to_bits() as u64, g == 0.0)) }
            V::F(f) => { let g = f as f32; (g.is_finite() && g as f64 == f).then(|| zero(g.to_bits() as u64, g == 0.0)) }
        }),
        6 => v.and_then(|v| match v {
            V::I(k) => { let g = k as f64; (g as i128 == k as i128).then(|| zero(g.to_bits(), g == 0.0)) }
            V::F(f) => Some(zero(f.to_bits(), f == 0.0)),
        }),
        _ => None,
    };
    r.unwrap_or(NONE)
}

/// `body` with the const `$k` bound to the op `op` (0 ..= 46, `CAST` for every cast), so a loop over rows is compiled
/// once per op and its `op_word` folds to that op's arm: the `match` on the op runs once per block, not once per row.
macro_rules! by_op { ($op:expr, $k:ident => $body:expr) => { by_op!(@ $op, $k, $body; 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17
    18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48) };
    (@ $op:expr, $k:ident, $body:expr; $($n:literal)*) => { match $op { $($n => { const $k: u8 = $n; $body })* _ => { const $k: u8 = CAST; $body } } } }

/// The writer's block size, `kscan`'s answer grid: a block of rows is computed whole in one scratch of this many words.
const BLK: usize = 1 << crate::DEFAULT_LG;
/// A block's `seg` bits as words.
type Seg = [u64; BLK / 64];

/// One column of `kscan` as `Enc.raw s n` reads it, a block of rows at a time: a dense payload of `w`-byte elements,
/// or a block source of `w`-byte elements cut by the mask `m` (`!0`, or `1` for a boolean `foR`, which `raw` reads at
/// its one bit). Each form reads 0 past what it holds, as `raw` does. `Cat` is sources read one after the other: rows
/// `a .. e` of the stream are rows `0 ..` of its source, so a `kscan` stream is read a block at a time like one column.
#[derive(Clone, Copy)]
pub(crate) enum Col<'a> { Dense(&'a [u8], usize), Blk(Blocks<'a>, usize, u64), Cat(&'a [(usize, usize, Col<'a>)]) }

/// `rawAll t n e` (Rel/Kernel/Scan.lean): `e` read as `Enc.raw t n`, whose every arm holds `n` words but the `#[]` ones,
/// which are the refusal unless `n = 0`. The CSV writer reads its columns through it too.
pub(crate) fn raw_all<'a>(t: u8, n: usize, e: B<'a>) -> Result<Col<'a>, String> {
    match Col::of(t, n, e) {
        Some(c) => Ok(c),
        None if n == 0 => Ok(Col::Dense(&[], 8)),
        None => Err(format!("kscan: a column holds 0 raw elements, not {n}")),
    }
}

impl<'a> Col<'a> {
    /// `Enc.raw s n e`'s arms; `None` where `raw` is `#[]`.
    fn of(s: u8, n: usize, e: B<'a>) -> Option<Col<'a>> {
        let (w, boolean) = (qtype_width(s), s == QT_BOOLEAN);
        match (e.tag(), w) {
            (tag::FOR, Some(w)) if boolean => Some(Col::Blk(Blocks::of(e, n, "qlean_k_scan"), w, 1)),
            (tag::FOR, Some(w)) if !boolean => Some(Col::Blk(Blocks::of(e, n, "qlean_k_scan"), w, !0)),
            // `pos` is `raw`'s at `i64` (type 4) only: the loop index
            (tag::POS, _) if s == 4 => Some(Col::Blk(Blocks::pos(n), 8, !0)),
            _ => None,
        }
    }
    /// Rows `lo .. lo + out.len()` as words into `out`, each zero-extended from its width. `tmp` holds a block at 8
    /// bytes a row; a source on the writer's grid is decoded one block straight into it (or into `out` at 8 bytes).
    pub(crate) fn load(&self, lo: usize, out: &mut [u64], tmp: &mut [u8]) {
        match *self {
            Col::Dense(p, w) => widen(p.get(lo * w..).unwrap_or(&[]), w, out),
            Col::Cat(segs) => for &(a, e, c) in segs {
                let (x, y) = (lo.max(a), (lo + out.len()).min(e));
                if x < y { c.load(x - a, &mut out[x - lo..y - lo], tmp) }
            },
            Col::Blk(bl, w, m) => {
                let got = (lo + out.len()).min(bl.n).saturating_sub(lo);
                // a source's rows start mid-block in a stream, so only a block-aligned `lo` is on the grid
                let on_grid = bl.lg() == crate::DEFAULT_LG && lo & (BLK - 1) == 0;
                if on_grid && w == 8 {
                    bl.load_w(lo >> bl.lg(), got, 8, pod::bytes_mut(&mut out[..got]));
                    return out[got..].fill(0)
                }
                let x = if got == 0 { &[][..] } else if on_grid { bl.load_w(lo >> bl.lg(), got, w, tmp) } else { bl.range(lo, got, w, tmp) };
                widen(x, w, out);
                if m != !0 { for o in out.iter_mut() { *o &= m } }
            }
        }
    }
    /// Rows `lo .. lo + out.len()`'s null flags as words (`foRNuls`): `1` at a null (residual 0 of a flagged block,
    /// only a flagged block read), `0` elsewhere and in every column that is not a `foR`.
    pub(crate) fn nuls(&self, lo: usize, out: &mut [u64]) {
        out.fill(0);
        match *self {
            Col::Cat(segs) => for &(a, e, c) in segs {
                let (x, y) = (lo.max(a), (lo + out.len()).min(e));
                if x < y { c.nuls(x - a, &mut out[x - lo..y - lo]) }
            },
            Col::Blk(Blocks { src: Src::For(c), .. }, _, _) => {
                let (lg, hi) = (c.meta.lg, (lo + out.len()).min(c.meta.n));
                // each flagged block's null words (`Coc::nul_find`, one residual compare), their set bits in `lo .. hi` written
                c.nul_find(lo >> lg..hi.div_ceil(1 << lg), |b, w| {
                    for (k, &x) in w.iter().enumerate() {
                        let mut x = x;
                        while x != 0 {
                            let i = (b << lg) + 64 * k + x.trailing_zeros() as usize;
                            if (lo..hi).contains(&i) { out[i - lo] = 1 }
                            x &= x - 1;
                        }
                    }
                    None::<()>
                });
            }
            _ => {}
        }
    }
    /// Whether some block of the column is flagged as holding a null (`hasNul`): the metadata only, no row read.
    fn has_nul(&self) -> bool {
        match *self {
            Col::Cat(segs) => segs.iter().any(|s| s.2.has_nul()),
            Col::Blk(Blocks { src: Src::For(c), .. }, _, _) => (0..c.meta.mblk).any(|b| c.meta.nul(b)),
            _ => false,
        }
    }
    /// The first null row of the column's `n` rows (`noNul`'s `findIdx?` of `foRNuls`), read a block at a time.
    fn first_nul(&self, n: usize) -> Option<usize> {
        if !self.has_nul() { return None }
        let mut st = pod::Scr::<u64>::new();
        let v = st.uninit(n.min(BLK));
        (0..n).step_by(BLK).find_map(|lo| {
            let nb = (n - lo).min(BLK);
            self.nuls(lo, &mut v[..nb]);
            v[..nb].iter().position(|&x| x != 0).map(|k| lo + k)
        })
    }
    /// The FoR column behind block `b` of the writer's grid where its metadata are its rows' words read as `i64`: 8
    /// bytes, or a block whose minimum is at least 0, where zero- and sign-extension agree. `[base, maxv]` bounds
    /// every element of the block (`Coc.blockOf`); under a mask, only where `maxv` is within it.
    /// Null-flagged blocks are excluded so metadata fast paths never skip a null test.
    #[inline]
    fn coc(&self, b: usize) -> Option<&Coc<'a>> {
        match *self {
            Col::Blk(Blocks { src: Src::For(ref c), g }, w, m)
                if g.lg == crate::DEFAULT_LG && b < c.meta.mblk && !c.meta.nul(b)
                    && (w == 8 || (c.meta.base[b] >= 0 && (c.meta.maxv[b] as u64) <= (1u64 << (8 * w)) - 1))
                    && (c.meta.maxv[b] as u64) <= m => Some(c),
            _ => None,
        }
    }
    /// Block `b`'s one word where its metadata say every row holds it.
    fn konst(&self, b: usize) -> Option<u64> { self.coc(b).filter(|c| c.meta.base[b] == c.meta.maxv[b]).map(|c| c.meta.base[b] as u64) }
    /// Block `b` of the positions (`Enc.pos`) on the writer's grid: its first row and row count.
    fn pos_blk(&self, b: usize) -> Option<(usize, usize)> {
        match *self { Col::Blk(Blocks { src: Src::Pos, g }, _, _) if g.lg == crate::DEFAULT_LG && b < g.nblk() => Some(g.span(b)), _ => None }
    }
    /// Block `b`'s least and greatest word from metadata alone: a `foR` block's `[base, maxv]` (`coc`), the positions'
    /// first and last row.
    fn ends(&self, b: usize) -> Option<(i64, i64)> {
        match self.pos_blk(b) { Some((lo, nb)) => Some((lo as i64, (lo + nb - 1) as i64)), None => self.coc(b).map(|k| ends(k, b)) }
    }
    /// Block `b`'s rows as the run `a + c·k` (`k` the row within the block) where metadata alone give it: a constant
    /// block (`c = 0`) or the positions (`c = 1`, `a` the block's first row).
    fn run(&self, b: usize) -> Option<(i64, i64)> {
        match self.pos_blk(b) { Some((lo, _)) => Some((lo as i64, 1)), None => self.konst(b).map(|v| (v as i64, 0)) }
    }
    /// The column of 8-byte words on the writer's grid, whose blocks a map may move whole.
    fn words(&self) -> Option<Coc<'a>> {
        match *self { Col::Blk(Blocks { src: Src::For(c), g }, 8, _) if g.lg == crate::DEFAULT_LG => Some(c), _ => None }
    }
}
/// The `w`-byte elements of `x` zero-extended into `out`, 0 past `x`; an element `x` cuts short reads its low bytes, as
/// `raw`'s `rd` does.
fn widen(x: &[u8], w: usize, out: &mut [u64]) {
    fn at<const W: usize>(x: &[u8], out: &mut [u64]) {
        for (o, c) in out.iter_mut().zip(x.as_chunks::<W>().0) { let mut a = [0u8; 8]; a[..W].copy_from_slice(c); *o = u64::from_le_bytes(a) }
    }
    let k = (x.len() / w).min(out.len());
    match w { 1 => at::<1>(x, &mut out[..k]), 2 => at::<2>(x, &mut out[..k]), 4 => at::<4>(x, &mut out[..k]), _ => at::<8>(x, &mut out[..k]) }
    out[k..].fill(0);
    if let Some(o) = out.get_mut(k) { for (j, &b) in x[k * w..].iter().take(w).enumerate() { *o |= (b as u64) << (8 * j) } }
}

/// `for $p in $it $body`, walking `$it` from its end where `$rev`: a block's rows in the order `kscan` folds them.
macro_rules! rows { ($rev:expr, $it:expr, $p:pat => $body:block) => { if $rev { for $p in $it.rev() $body } else { for $p in $it $body } } }

/// Per-block effective segment-start classification (after forcing the scan's first row to 1).
#[derive(Clone, Copy, PartialEq, Eq)]
enum SegCls { None, All, Mixed }

/// `kscan`'s columns, read a block of rows at a time, and the carry into each block (`carry[b]`, the answer of the row
/// the fold reaches the block from: `lo - 1`, or `lo + nb` under `rev`).
/// `fill` is `nulFillOf`: the word standing for a null row of any column.
struct Scan<'a> { op: u8, rev: bool, n: usize, seg: Option<Col<'a>>, seed: Col<'a>, xs: &'a [Col<'a>], pre: &'a [(u8, u64)], pre_divisors: &'a [ChainDivisor], fill: Option<u64>, carry: Vec<u64>, seg_cls: Vec<(SegCls, bool)> }

/// `Op.nulFold` (Rel/Kernel/Op.lean): how `min` (5) and `max` (6) order null, as the op folding the null flags (`or` 16,
/// `and` 15) and the identity word a null row is read as (`i64` max, `i64` min); `None` where the op refuses a null row.
fn nul_fold(op: u8) -> Option<(u8, u64)> { match op { 5 => Some((16, i64::MAX as u64)), 6 => Some((15, i64::MIN as u64)), _ => None } }

/// What a step (or a chain) does on the words `[lo, hi]` read as `i64`: `Aff(c, d)` is `c·x + d`, `Up`/`Down` are
/// monotone (both: `lo`, `hi` of the image are values it takes), `Env` only bounds the image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape { Aff(i64, i64), Up, Down, Env }
/// The image's bounds and the shape from the words the first step read.
#[derive(Clone, Copy, Debug)]
struct Span { lo: i64, hi: i64, shape: Shape }

impl Span {
    fn of(lo: i64, hi: i64) -> Span { Span { lo, hi, shape: Shape::Aff(1, 0) } }
    /// `self` then the step `span(op, acc, k, ..)`.
    // inlined down to `span`: a `Span` returned through memory is reloaded wide, a store-forwarding stall per block
    #[inline(always)]
    fn then(self, op: u8, acc: bool, k: u64) -> Option<Span> {
        use Shape::{Aff, Down, Env, Up};
        let t = span(op, acc, k, self.lo, self.hi)?;
        let down = |s| matches!(s, Down) || matches!(s, Aff(c, _) if c < 0);
        let mono = || if down(self.shape) != down(t.shape) { Down } else { Up };
        let shape = match (self.shape, t.shape) {
            (Env, _) | (_, Env) => Env,
            // `match`, not the `Option` combinators: those stay out of line and return the `Span` through memory
            (Aff(c, d), Aff(e, g)) => match (e.checked_mul(c), e.checked_mul(d).and_then(|x| x.checked_add(g))) {
                (Some(c), Some(d)) => Aff(c, d),
                _ => mono(),
            },
            _ => mono(),
        };
        Some(Span { shape, ..t })
    }
}

/// The step `x ↦ o.eval k x` (`acc = false`, a chain's step) or `a ↦ o.eval a k` (`acc = true`) on `[lo, hi]`, `None`
/// where nothing is known: the Rust side of `Op.span` (Rel/Kernel/Op.lean).
#[inline(always)]
fn span(op: u8, acc: bool, k: u64, lo: i64, hi: i64) -> Option<Span> {
    use Shape::{Aff, Down, Env, Up};
    let k = k as i64;
    let f = |x: i64| (if acc { op_word(op, x as u64, k as u64) } else { op_word(op, k as u64, x as u64) }) as i64;
    let keep = Some(Span::of(lo, hi));
    // an end past `i64`, or at `i64::MIN`, gives no shape: `span_bounds_every_word` finds bounds that miss rows there
    let end = |v: i128| i64::try_from(v).ok().filter(|&v| v != i64::MIN);
    let aff = |c: i64, d: i128| {
        if (c, d) == (1, 0) { return keep }
        let at = |x: i64| end(c as i128 * x as i128 + d);
        let (a, b) = (at(lo)?, at(hi)?);
        let shape = i64::try_from(d).map_or(if c < 0 { Down } else { Up }, |d| Aff(c, d));
        Some(Span { lo: a.min(b), hi: a.max(b), shape })
    };
    let mono = || {
        let (a, b) = (end(f(lo) as i128)?, end(f(hi) as i128)?);
        let shape = if a < b { Up } else if a > b { Down } else { Aff(0, a) };
        Some(Span { lo: a.min(b), hi: a.max(b), shape })
    };
    let env = |lo, hi| Some(Span { lo, hi, shape: Env });
    let bit = 0 <= lo && hi <= 1;
    // the varying word is the dividend: `div`/`mod` with it the carry, `rdiv`/`rmod` with it the element
    let by_k = acc == matches!(op, 3 | 4);
    match op {
        0 => aff(1, k as i128),
        1 => if acc { aff(1, -(k as i128)) } else { aff(-1, k as i128) },
        2 => aff(k, 0),
        3 | 47 if by_k => match k { 0 => None, 1 => keep, _ => mono() },
        3 | 47 => if lo > 0 || hi < 0 { mono() } else { None },
        4 | 48 if by_k && k != 0 && lo != i64::MIN => {
            let q = fdivmod(lo, k).0;
            if q == fdivmod(hi, k).0 { aff(1, -(k as i128 * q as i64 as i128)) } else if k > 0 { env(0, k - 1) } else { None }
        }
        5 => if lo >= k { aff(0, k as i128) } else if hi <= k { keep } else { mono() },
        6 => if hi <= k { aff(0, k as i128) } else if lo >= k { keep } else { mono() },
        7 if !acc => aff(-1, 0),
        8 if !acc => if lo >= 0 { keep } else if hi <= 0 { aff(-1, 0) } else { env(0, end(-(lo as i128))?.max(hi)) },
        9 | 10 => if k < lo || k > hi { aff(0, f(lo) as i128) } else if k == lo || k == hi { mono() } else { env(0, 1) },
        11..=14 => mono(),
        // `and -1` and `or 0` keep every word; the other constants are decided on 0/1 words only
        15 if k == -1 => keep,
        16 if k == 0 => keep,
        15 if bit && k == 1 => keep,
        15 if bit && k == 0 => aff(0, 0),
        16 if bit && k == 1 => aff(0, 1),
        17 if bit && !acc => aff(-1, 1),
        18 => if acc { keep } else { aff(0, k as i128) },
        19 => if acc { aff(0, k as i128) } else { keep },
        // between integer atoms the words a cast keeps are an interval, so its ends decide (not so a float's, 5 and 6)
        CAST..FTO if !acc && lo != i64::MIN && ![(op - CAST) / 13, (op - CAST) % 13].iter().any(|a| matches!(a, 5 | 6))
            && f(lo) == lo && f(hi) == hi => keep,
        _ => None,
    }
}

/// `chainAll`'s steps over a span, each step's condition read on the span it receives.
#[inline(always)]
fn chain_span(steps: &[(u8, u64)], mut s: Span) -> Option<Span> {
    for &(o, k) in steps { s = s.then(o, false, k)? }
    Some(s)
}

/// A reciprocal for a constant divisor in `rdiv` or `rmod`.
struct ChainDivisor { divisor: i64, reciprocal: u64 }

impl ChainDivisor {
    fn prepare(steps: &[(u8, u64)]) -> Vec<Self> {
        steps.iter().filter(|&&(op, _)| reads_divisor(op)).map(|&(_, word)| {
            // A zero divisor is rejected for nonempty scans. Match op_word's stand-in for empty scans.
            let divisor = (word | (word == 0) as u64) as i64;
            Self { divisor, reciprocal: u64::MAX / divisor.unsigned_abs() }
        }).collect()
    }

    fn apply<const REM: bool>(&self, v: &mut [u64]) {
        // words in [0, 2^51) take an f64 quotient, within one of the exact one, so the loop vectorises (no u128 product)
        if v.iter().fold(0, |a, &x| a | x) >> 51 == 0 { self.map::<REM, true>(v) } else { self.map::<REM, false>(v) }
    }

    #[inline(always)]
    fn map<const REM: bool, const SMALL: bool>(&self, v: &mut [u64]) {
        let (d, inv) = (self.divisor.unsigned_abs(), 1.0 / self.divisor.unsigned_abs() as f64);
        for x in v {
            // Work with x when nonnegative and -x-1 otherwise. This also handles i64::MIN.
            let sign = ((*x as i64) >> 63) as u64;
            let n = *x ^ sign;
            let (q, r) = if SMALL {
                // n < 2^51: n·fl(1/d) is within 1/2 of n/d, so its nearest integer is floor(n/d) or one above. Both
                // conversions go through 2^52's exponent bits, as `as` between f64 and integers does not vectorise
                const M: u64 = 0x4330_0000_0000_0000;
                let q = ((f64::from_bits(n | M) - f64::from_bits(M)) * inv + f64::from_bits(M)).to_bits() - M;
                let r = n.wrapping_sub(q.wrapping_mul(d));
                let lo = ((r as i64) < 0) as u64;
                let (q, r) = (q.wrapping_sub(lo), r.wrapping_add(lo * d));
                let hi = (r >= d) as u64;
                (q + hi, r - hi * d)
            } else {
                // floor((2^64-1)/d) gives a quotient at most one below the exact quotient.
                let q = ((n as u128 * self.reciprocal as u128) >> 64) as u64;
                let r = n - q * d;
                let adjust = (r >= d) as u64;
                (q + adjust, r - adjust * d)
            };
            // For x = -n-1, floor(x/d) = -floor(n/d)-1, and the remainder is d-1-r.
            let r = (r ^ sign).wrapping_add(d & sign);
            *x = if REM {
                if self.divisor < 0 && r != 0 { r.wrapping_sub(d) } else { r }
            } else {
                let q = q ^ sign;
                if self.divisor < 0 { q.wrapping_neg().wrapping_sub((r != 0) as u64) } else { q }
            };
        }
    }
}

/// `chainAll c` (Rel/Kernel/Scan.lean) on a block in place. Each step maps the block with a loop compiled for its op.
fn chain(c: &[(u8, u64)], divisors: &[ChainDivisor], v: &mut [u64]) {
    let mut divisors = divisors.iter();
    for &(op, k) in c {
        by_op!(op, OP => {
            if reads_divisor(OP) {
                divisors.next().expect("constant chain divisor").apply::<{ OP == 48 }>(v);
            } else {
                let o = if OP == CAST { op } else { OP };
                for x in v.iter_mut() { *x = op_word(o, k, *x) }
            }
        })
    }
}

/// The integer ops whose step is a wrapping monoid's (`-` as `c - Σ`), so a block's rows regroup exactly.
const MONOID: [u8; 7] = [0, 1, 2, 5, 6, 15, 16];

/// Blocks summarised by P8 (`pre = [(cmp, k)]` under `.add`/`.sub`: the count of the rows that compare true).
#[cfg(test)]
static PRE_SUMMARY: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

// For `seed op x` the comparison on x reverses the operand order.
const CMP_ON_X: [i32; 6] = [EQ, NE, GT, GE, LT, LE];
const CMP_ON_SEED: [i32; 6] = [EQ, NE, LT, LE, GT, GE];

fn cmp_words(bits: &Seg, out: &mut [u64]) {
    for (&word, chunk) in bits.iter().zip(out.chunks_mut(64)) {
        for (j, x) in chunk.iter_mut().enumerate() { *x = (word >> j) & 1 }
    }
}

impl Scan<'_> {
    /// `Col::load` of a folded column through `chain pre`, a null row then the word `fill` (`fillNul` after `chainAll pre`).
    fn col(&self, c: &Col, lo: usize, out: &mut [u64], tmp: &mut [u8]) {
        c.load(lo, out, tmp);
        chain(self.pre, self.pre_divisors, out);
        if let Some(k) = self.fill && c.has_nul() {
            let mut st = pod::Scr::<u64>::new();
            let f = st.uninit(out.len());
            c.nuls(lo, f);
            for (o, &x) in out.iter_mut().zip(f.iter()) { if x != 0 { *o = k } }
        }
    }
    /// The `seg` bits of the `nb` rows from `lo` (block `b` of the writer's grid), the first row the fold reaches always a
    /// segment start (`kscanRow`'s `0 < i`): row 0, or row `n - 1` under `rev`.
    fn seg_bits(&self, b: usize, lo: usize, nb: usize) -> Seg {
        let mut g = [0u64; BLK / 64];
        match &self.seg {
            Some(s) => {
                if let Some(v) = s.konst(b) {
                    if v & 1 == 1 { g.fill(!0) }
                } else if let Col::Blk(Blocks { src: Src::For(c), g: cg }, _, _) = s
                    && cg.lg == crate::DEFAULT_LG && b < c.meta.mblk
                    && c.meta.off[b] as usize + c.meta.blk() / 8 <= c.pack.len()
                    && let Some(p) = c.bit_blk(b)
                {
                    for (o, i) in g[..nb.div_ceil(64)].iter_mut().zip(0..nb.div_ceil(64)) {
                        *o = crate::bitblk::word(p, i);
                    }
                } else {
                    let (mut sv, mut st) = (pod::Scr::<u64>::new(), pod::Scr::<u64>::new());
                    let v = sv.uninit(nb);
                    s.load(lo, v, pod::bytes_mut(st.uninit(nb)));
                    for (k, &x) in v.iter().enumerate() { g[k >> 6] |= (x & 1) << (k & 63) }
                }
            }
            // `segAll none`: every row starts a segment
            None => g.fill(!0),
        }
        if nb & 63 != 0 { g[nb >> 6] &= !0 >> (64 - (nb & 63)) }
        if self.rev { if lo + nb == self.n { g[(nb - 1) >> 6] |= 1 << ((nb - 1) & 63) } } else if lo == 0 { g[0] |= 1 }
        g
    }
    /// Classify every block's effective `seg` bits once (`SegCls` and whether the fold's entry row starts a segment),
    /// skipping decoding on constant `seg` blocks.
    fn classify_seg(&mut self) {
        let grid = Grid { n: self.n, lg: crate::DEFAULT_LG };
        let Some(seg) = &self.seg else {
            self.seg_cls = alloc::vec![(SegCls::All, true); grid.nblk()];
            return;
        };
        self.seg_cls = grid.walk().map(|(b, lo, nb)| {
            if let Some(v) = seg.konst(b) {
                if v & 1 == 1 { return (SegCls::All, true) }
                let scan_first = if self.rev { lo + nb == self.n } else { lo == 0 };
                return if scan_first { (if nb == 1 { SegCls::All } else { SegCls::Mixed }, true) } else { (SegCls::None, false) };
            }
            let g = self.seg_bits(b, lo, nb);
            let none = g.iter().all(|&w| w == 0);
            let all = (0..nb.div_ceil(64)).all(|k| g[k] == crate::bitblk::live(nb, k));
            let fi = if self.rev { nb - 1 } else { 0 };
            let first = (g[fi >> 6] >> (fi & 63) & 1) == 1;
            (if all { SegCls::All } else if none { SegCls::None } else { SegCls::Mixed }, first)
        }).collect();
    }
    /// The answer's null bitmap (`Sink::write_nul`'s): every column's null flags folded exactly as its words are
    /// (`kscan`'s `kscanRow` over the flags, with `Op.nulFold`'s op, `first` where the op has none), a segment start
    /// taking the row's own flag, so a carried row keeps the flag of the row it carries. Empty where no column holds
    /// a flag. The blocks are walked in the fold's order, each read once.
    fn nul_bits(&self) -> Vec<u8> {
        let mut bs: Vec<(usize, usize, usize)> = Grid { n: self.n, lg: crate::DEFAULT_LG }.walk().collect();
        if self.rev { bs.reverse() }
        let fo = nul_fold(self.op).map_or(18, |f| f.0);
        let (mut bits, mut c, mut st, mut any, m) = (alloc::vec![0u8; self.n.div_ceil(8)], 0u64, pod::Scr::<u64>::new(), false, self.n.min(BLK));
        // the folded columns' flags, `m` words a column
        let mut sf = pod::Scr::<u64, 0>::new();
        let (v, xf) = (st.uninit(m), sf.uninit(self.xs.len() * m));
        for (b, lo, nb) in bs {
            let cls = self.seg_cls[b].0;
            let g = if cls == SegCls::Mixed { self.seg_bits(b, lo, nb) } else { [0u64; BLK / 64] };
            let at = |i: usize| match cls { SegCls::None => false, SegCls::All => true, SegCls::Mixed => g[i >> 6] >> (i & 63) & 1 == 1 };
            self.seed.nuls(lo, &mut v[..nb]);
            for (x, u) in self.xs.iter().zip(xf.chunks_mut(m)) { x.nuls(lo, &mut u[..nb]) }
            any |= v[..nb].iter().chain(xf.chunks(m).flat_map(|u| &u[..nb])).any(|&f| f != 0);
            rows!(self.rev, 0..nb, i => {
                let mut a = if at(i) { v[i] } else { c };
                for &u in xf.iter().skip(i).step_by(m) { a = op_word(fo, a, u) }
                c = a;
                if c != 0 { bits[(lo + i) >> 3] |= 1 << ((lo + i) & 7) }
            });
        }
        if any { bits } else { Vec::new() }
    }
    /// Rows `lo .. lo + out.len()` into `out`, from `c`, row `lo - 1`'s answer.
    fn block(&self, lo: usize, c: u64, out: &mut [u64]) {
        let b = lo >> crate::DEFAULT_LG;
        let cls = self.seg_cls[b].0;
        let g = if cls == SegCls::Mixed { self.seg_bits(b, lo, out.len()) } else { [0u64; BLK / 64] };
        by_op!(self.op, OP => self.fold::<OP>(cls, &g, lo, c, out))
    }
    /// `kscanRow` over one block at the op `OP`: the shapes that need no per-row `seg` test (every row a segment, or
    /// none) and one folded column are loops of their own, so the map shape vectorises.
    #[inline(always)]
    fn fold<const OP: u8>(&self, cls: SegCls, g: &Seg, lo: usize, mut c: u64, out: &mut [u64]) {
        // a cast's code carries its two atoms, so `CAST` stands for all of them and the row reads `self.op`
        let (nb, f) = (out.len(), |a, x| op_word(if OP == CAST { self.op } else { OP }, a, x));
        let at = |i: usize| match cls { SegCls::None => false, SegCls::All => true, SegCls::Mixed => g[i >> 6] >> (i & 63) & 1 == 1 };
        let (none, all) = (cls == SegCls::None, cls == SegCls::All);
        let (mut st, mut ss) = (pod::Scr::<u64>::new(), pod::Scr::<u64>::new());
        // A scalar residual unpack can write the last group of eight lanes in full.
        let tmp = st.uninit(nb.next_multiple_of(8));
        // the seed is read only at a segment start
        let sd = ss.uninit(if none { 0 } else { nb });
        // `null`: the seed is its null flags, read off the block's flag and residual 0, not the words
        if !none { if self.op == NULL { self.seed.nuls(lo, sd) } else { self.col(&self.seed, lo, sd, pod::bytes_mut(tmp)) } }
        let Some((x0, rest)) = self.xs.split_first() else {
            if none { out.fill(c) }
            else if all { out.copy_from_slice(sd) }
            else { rows!(self.rev, out.iter_mut().enumerate(), (i, o) => { if at(i) { c = sd[i] } *o = c }) }
            return
        };
        self.col(x0, lo, out, pod::bytes_mut(tmp));
        if rest.is_empty() {
            if all { for (o, &a) in out.iter_mut().zip(&*sd) { *o = f(a, *o) } }
            else if none && matches!(OP, 0 | 1) { crate::simd::prefix_add(self.rev, OP == 1, out, c); }
            else if none { rows!(self.rev, out.iter_mut(), o => { c = f(c, *o); *o = c }) }
            else { rows!(self.rev, out.iter_mut().enumerate(), (i, o) => { c = f(if at(i) { sd[i] } else { c }, *o); *o = c }) }
            return
        }
        // the other columns' words, `nb` a column
        let mut sr = pod::Scr::<u64, 0>::new();
        let xr = sr.uninit(rest.len() * nb);
        for (x, v) in rest.iter().zip(xr.chunks_mut(nb)) { self.col(x, lo, v, pod::bytes_mut(tmp)) }
        rows!(self.rev, out.iter_mut().enumerate(), (i, o) => {
            let mut a = f(if at(i) { sd[i] } else { c }, *o);
            for &x in xr.iter().skip(i).step_by(nb) { a = f(a, x) }
            (*o, c) = (a, a);
        });
    }
    /// Block `b`'s last row from `c` where no row of it starts a segment and the folded columns' metadata give it
    /// through `pre` (`blockOf_chain`): `+` and `-` move the carry by `c·bsum + d·nb` at an affine `pre`, or by the count
    /// of a single-compare one; `min` and `max` by the images of the block's ends; `first` and an empty fold leave it.
    fn summary(&self, b: usize, nb: usize, c: u64) -> Option<u64> {
        let m = |f: &dyn Fn(u64, &Coc) -> Option<u64>| self.xs.iter().try_fold(c, |a, x| f(a, x.coc(b)?));
        match self.op {
            _ if self.xs.is_empty() => Some(c),
            0 | 1 if matches!(self.pre, &[(9..=14, _)]) => {
                let (cmp, kv) = self.pre[0];
                let cop = CMP_ON_X[(cmp - 9) as usize];
                let r = m(&|a, k| {
                    let cnt = match crate::codec::blk_cmp(cop, k.meta.base[b], k.meta.maxv[b], kv as i64, kv as i64) {
                        0 => 0u64,
                        1 => nb as u64,
                        _ => {
                            let (mut w64, mut scr) = ([0u64; BLK / 64], pod::Scr::<u64>::new());
                            crate::codec::mask_blk(k, b, nb, cop, kv as i64, &mut w64, pod::bytes_mut(scr.uninit(nb.next_multiple_of(8))));
                            (0..nb.div_ceil(64)).map(|i| (w64[i] & crate::bitblk::live(nb, i)).count_ones() as u64).sum()
                        }
                    };
                    Some(op_word(self.op, a, cnt))
                });
                #[cfg(test)]
                if r.is_some() { PRE_SUMMARY.fetch_add(1, core::sync::atomic::Ordering::Relaxed); }
                r
            }
            // `bsum` is the sum of every row of an unflagged block
            0 | 1 => m(&|a, k| match self.pre_span(ends(k, b))?.shape {
                Shape::Aff(c, d) => {
                    let sum = (c as u64).wrapping_mul(k.meta.bsum[b] as u64).wrapping_add((d as u64).wrapping_mul(nb as u64));
                    Some(op_word(self.op, a, sum))
                }
                _ => None,
            }),
            // an envelope's ends need not be words of the block
            5 | 6 => m(&|a, k| {
                let s = self.pre_span(ends(k, b)).filter(|s| s.shape != Shape::Env)?;
                Some(op_word(self.op, a, (if self.op == 5 { s.lo } else { s.hi }) as u64))
            }),
            // on 0/1 words `and` is moved by their least and `or` by their greatest
            15 | 16 => m(&|a, k| {
                let s = self.pre_span(ends(k, b)).filter(|s| s.shape != Shape::Env && s.lo >= 0 && s.hi <= 1)?;
                Some(op_word(self.op, a, (if self.op == 16 { s.hi } else { s.lo }) as u64))
            }),
            18 => Some(c),
            _ => None,
        }
    }
    /// A block's last row from `c` where no row of it starts a segment and one column is folded at a `MONOID` op: the
    /// column's words through `pre` reduced (commutative, so in either direction), no running answer per row.
    fn reduce(&self, lo: usize, c: u64, v: &mut [u64]) -> Option<u64> {
        let ([x], true) = (self.xs, MONOID.contains(&self.op)) else { return None };
        let mut st = pod::Scr::<u64>::new();
        self.col(x, lo, v, pod::bytes_mut(st.uninit(v.len())));
        // each arm its own loop: one closure over a runtime op compiles to a jump table a word
        let r = match self.op {
            0 | 1 => v.iter().fold(0, |a: u64, &x| a.wrapping_add(x)),
            2 => v.iter().fold(1, |a: u64, &x| a.wrapping_mul(x)),
            5 => v.iter().fold(i64::MAX, |a, &x| a.min(x as i64)) as u64,
            6 => v.iter().fold(i64::MIN, |a, &x| a.max(x as i64)) as u64,
            15 => v.iter().fold(!0, |a, &x| a & x),
            _ => v.iter().fold(0, |a, &x| a | x),
        };
        Some(op_word(self.op, c, r))
    }
    /// Block `b`'s least and greatest word before `post` where it is one prefix fold that never turns back: no row but the
    /// one the fold enters by starts a segment, and the steps are `+`, `-` of one sign that cannot wrap, `max`, `min`, or
    /// `or`, `and` of 0/1 words. The two are then the fold's first row and its last (`carries`' or `summary`'s).
    fn fold_ends(&self, b: usize, lo: usize, nb: usize) -> Option<(i64, i64)> {
        if self.op == NULL || self.xs.is_empty() { return None }
        let enter = lo + if self.rev { nb - 1 } else { 0 };
        let c = match self.seg_cls[b] {
            (SegCls::None, _) => self.carry[b],
            (SegCls::Mixed, true) if self.seg_bits(b, lo, nb).iter().map(|w| w.count_ones()).sum::<u32>() == 1 => {
                let (mut v, mut tmp) = ([0u64], pod::Scr::<u64>::new());
                self.col(&self.seed, enter, &mut v, pod::bytes_mut(tmp.uninit(BLK)));
                v[0]
            }
            _ => return None,
        };
        // each folded column's range and its word at `enter`, read in place: no scratch block for one row
        let mut spans = self.xs.iter().map(|x| {
            let k = x.coc(b)?;
            Some((self.pre_span(ends(k, b))?, self.pre.iter().fold(k.get(enter) as u64, |a, &(o, v)| op_word(o, v, a))))
        });
        let (mut sl, mut sh, mut l, mut h, mut bit, mut first) = (0i128, 0i128, 0i128, 0i128, true, c);
        spans.try_for_each(|x| {
            let (s, at) = x?;
            // each step adds a word of `[a, z]`; `l`, `h` are their signs, `sl`, `sh` a row's least and greatest total
            let (a, z) = if self.op == 1 { (-(s.hi as i128), -(s.lo as i128)) } else { (s.lo as i128, s.hi as i128) };
            (l, h, sl, sh) = (a.min(l), z.max(h), sl + a, sh + z);
            bit &= s.lo >= 0 && s.hi <= 1;
            first = op_word(self.op, first, at);
            Some(())
        })?;
        let up = match self.op {
            0 | 1 => {
                let (c, nb) = (c as i64 as i128, nb as i128);
                if l >= 0 && c + nb * sh <= i64::MAX as i128 { true } else if h <= 0 && c + nb * sl >= i64::MIN as i128 { false } else { return None }
            }
            5 => false,
            6 => true,
            15 | 16 if c <= 1 && bit => self.op == 16,
            _ => return None,
        };
        // where the next block continues this one, `carries` already took the last row: its `carry`. `summary` (which may
        // run the compare kernel) only where it did not
        let last = match self.next(b) { Some(n) if !self.seg_cls[n].1 => self.carry[n], _ => self.summary(b, nb, c)? };
        let (first, last) = (first as i64, last as i64);
        Some(if up { (first, last) } else { (last, first) })
    }
    /// The block the fold walks after block `b`.
    fn next(&self, b: usize) -> Option<usize> { if self.rev { b.checked_sub(1) } else { (b + 1 < self.seg_cls.len()).then_some(b + 1) } }
    /// Block `b`'s last row in the fold's order from `c`, where the next block's row continues it (`None` where `seg`
    /// starts a segment there, the carry then unread): from the metadata where `summary` answers, else by `reduce` (a
    /// `MONOID` op's column total), else by folding the block.
    fn moved(&self, b: usize, lo: usize, nb: usize, c: u64, tmp: &mut [u64]) -> Option<u64> {
        if self.next(b).is_none_or(|x| self.seg_cls[x].1) { return None }
        let quiet = self.seg_cls[b].0 == SegCls::None;
        Some(match quiet.then(|| self.summary(b, nb, c).or_else(|| self.reduce(lo, c, &mut tmp[..nb]))).flatten() {
            Some(v) => v,
            None => { self.block(lo, c, &mut tmp[..nb]); tmp[if self.rev { 0 } else { nb - 1 }] }
        })
    }
    /// The carry's monoid `(e, m)` where the fold's step is an action of one: a block no row of which starts a segment
    /// moves the carry `c` to `m(c, t)`, `t` the block folded from `e` (`-` moves it by `+` of `e - Σx`); any other
    /// block sets it, whatever `c` was. `None` where the step is no such action (`div`, a compare, a float op).
    fn monoid(&self) -> Option<(u64, u8)> {
        if self.xs.is_empty() { return Some((0, 18)) }
        match self.op {
            0 | 1 => Some((0, 0)), 2 => Some((1, 2)), 5 => Some((i64::MAX as u64, 5)), 6 => Some((i64::MIN as u64, 6)),
            15 => Some((!0, 15)), 16 => Some((0, 16)), 18 | NULL => Some((0, 18)),
            _ => None,
        }
    }
    /// Each block's carry in, in the fold's order (the blocks walked backwards under `rev`). Where the step is a monoid's
    /// action, every block's move is found on the pool from `e` (`moved`), and the moves are then composed in order, one
    /// word a block; otherwise each block is moved from the carry before it, one after the other.
    fn carries(&mut self) {
        self.classify_seg();
        let nblk = self.seg_cls.len();
        // A segment start takes the seed, so no block can read a carry when they all start segments.
        if self.seg_cls.iter().all(|&(_, first)| first) {
            self.carry = alloc::vec![0; nblk];
            return;
        }
        let g = Grid { n: self.n, lg: crate::DEFAULT_LG };
        // block `at(j)` is the `j`-th the fold walks
        let at = |j: usize| if self.rev { nblk - 1 - j } else { j };
        let mut cs = alloc::vec![0u64; nblk];
        let Some((e, m)) = self.monoid() else {
            let (mut c, mut st) = (0u64, pod::Scr::<u64>::new());
            let tmp = st.uninit(self.n.min(BLK));
            for b in (0..nblk).map(at) {
                cs[b] = c;
                let (lo, nb) = g.span(b);
                c = self.moved(b, lo, nb, c, tmp).unwrap_or(c);
            }
            self.carry = cs;
            return;
        };
        // the `j`-th block's move as two words: `(1, v)` sets the carry to `v`, `(0, t)` moves it to `m(c, t)`; `(0, e)` keeps it
        let mut mv = alloc::vec![0u64; 2 * nblk];
        crate::c::run_map(crate::c::pool(), pod::bytes_mut(&mut mv), nblk, 16, crate::QLEAN_COST_ARITH, 8 << crate::DEFAULT_LG, &|j0, _, o| {
            let mut st = pod::Scr::<u64>::new();
            let tmp = st.uninit(self.n.min(BLK));
            for (j, w) in (j0..).zip(pod::cast_mut::<u64>(o).expect("kscan: a move is two words").chunks_exact_mut(2)) {
                let (b, sets) = (at(j), self.seg_cls[at(j)].0 != SegCls::None);
                let (lo, nb) = g.span(b);
                w.copy_from_slice(&match self.moved(b, lo, nb, e, tmp) { Some(t) => [sets as u64, t], None => [0, e] });
            }
        });
        let mut c = 0u64;
        for (j, w) in mv.chunks_exact(2).enumerate() {
            cs[at(j)] = c;
            c = if w[0] != 0 { w[1] } else { op_word(m, c, w[1]) };
        }
        self.carry = cs;
    }
    /// Whether some row of a folded column reads 0: `div` and `mod` then fail, and every row folds every column.
    fn zero(&self) -> bool {
        let g = Grid { n: self.n, lg: crate::DEFAULT_LG };
        let (mut sv, mut st) = (pod::Scr::<u64>::new(), pod::Scr::<u64>::new());
        let (v, tmp) = (sv.uninit(self.n.min(BLK)), st.uninit(self.n.min(BLK)));
        self.xs.iter().any(|x| g.walk().any(|(b, lo, nb)| match x.coc(b).and_then(|k| self.pre_span(ends(k, b))) {
            Some(s) if s.lo > 0 || s.hi < 0 => false,
            _ => { x.load(lo, &mut v[..nb], pod::bytes_mut(tmp)); chain(self.pre, self.pre_divisors, &mut v[..nb]); v[..nb].contains(&0) }
        }))
    }
    /// Block `b` of a boolean answer straight from the compare kernel where it is a map of one column against a
    /// block the metadata make constant: `codec::mask_blk`, which settles the block from `[base, maxv]` when it can and
    /// tests the residuals in place when not. `false` where the block is not of that shape.
    fn cmp_blk(&self, b: usize, nb: usize, w64: &mut [u64], scratch: &mut [u8]) -> bool {
        let ([x], 9..=14, []) = (self.xs, self.op, self.pre) else { return false };
        if self.seg_cls[b].0 != SegCls::All { return false }
        let k = (self.op - 9) as usize;
        let (c, op, v) = match (x.coc(b), self.seed.konst(b), self.seed.coc(b), x.konst(b)) {
            (Some(c), Some(v), _, _) => (c, CMP_ON_X[k], v),
            (_, _, Some(c), Some(v)) => (c, CMP_ON_SEED[k], v),
            _ => return false,
        };
        crate::codec::mask_blk(c, b, nb, op, v as i64, w64, scratch);
        true
    }
    /// A folded column's words in `[lo, hi]` after `pre`: the range through the chain; a constant the chain has no shape
    /// for is evaluated.
    #[inline(always)]
    fn pre_span(&self, (lo, hi): (i64, i64)) -> Option<Span> {
        match chain_span(self.pre, Span::of(lo, hi)) {
            None if lo == hi => {
                let v = self.pre.iter().fold(lo as u64, |a, &(o, k)| op_word(o, k, a)) as i64;
                Some(Span { lo: v, hi: v, shape: Shape::Aff(0, v) })
            }
            s => s,
        }
    }
    /// Block `b`'s single constant word after `self.pre`, where metadata prove every row holds it.
    #[inline]
    fn col_konst(&self, col: &Col, b: usize) -> Option<u64> {
        self.konst_in(col.ends(b)?)
    }
    /// `col`'s block `b` after `pre` as the run `a + c·k` (`Col::run`), where `pre` is affine on the block's words: every
    /// row's word is then that integer, none wrapping (`span` keeps an affine image's ends inside `i64`).
    fn pre_run(&self, col: &Col, b: usize) -> Option<(i64, i64)> {
        let (a, c) = col.run(b)?;
        match self.pre_span(col.ends(b)?)?.shape {
            Shape::Aff(p, q) => Some((i64::try_from(p as i128 * a as i128 + q as i128).ok()?, p.checked_mul(c)?)),
            _ => None,
        }
    }
    /// `col_konst` of a column whose words are in `e`.
    #[inline(always)]
    fn konst_in(&self, e: (i64, i64)) -> Option<u64> { self.pre_span(e).filter(|s| s.lo == s.hi).map(|s| s.lo as u64) }
    /// Block `b`'s constant pre-`post`, pre-`low` answer word when metadata prove every row of block `b` equals it.
    fn konst_blk(&self, b: usize) -> Option<u64> {
        match self.seg_cls[b].0 {
            SegCls::None => {
                let c = self.carry[b];
                if self.xs.is_empty() || self.op == 18 || self.op == NULL { return Some(c) }
                // every `x` of every column keeps the carry: `c op x = c`
                self.xs.iter().all(|x| x.coc(b).and_then(|k| self.pre_span(ends(k, b))).is_some_and(|s| if s.lo == s.hi {
                    op_word(self.op, c, s.lo as u64) == c
                } else {
                    s.then(self.op, false, c).is_some_and(|t| (t.lo, t.hi) == (c as i64, c as i64))
                })).then_some(c)
            }
            SegCls::All => {
                if (9..=14).contains(&self.op) && self.pre.is_empty() && let [x] = self.xs {
                    if let (Some(cs), Some(cx)) = (self.seed.ends(b), x.ends(b)) {
                        let r = crate::codec::blk_cmp(CMP_ON_SEED[(self.op - 9) as usize], cs.0, cs.1, cx.0, cx.1);
                        if r >= 0 { return Some(r as u64) }
                    }
                }
                // two runs of one slope (the positions against themselves or a shift of them): `seed_k - x_k` is one
                // integer on every row, so a compare or `-` answers the block's first row's word on all of them
                if matches!(self.op, 1 | 9..=14) && let [x] = self.xs
                    && let (Some((a, c)), Some((e, d))) = (self.pre_run(&self.seed, b), self.pre_run(x, b)) && c == d {
                    return Some(op_word(self.op, a as u64, e as u64));
                }
                if self.op == 18 { return self.col_konst(&self.seed, b) }
                if self.op != NULL && let Some(sv) = self.col_konst(&self.seed, b) {
                    if let Some(v) = self.xs.iter().try_fold(sv, |a, x| self.col_konst(x, b).map(|xv| op_word(self.op, a, xv))) {
                        return Some(v);
                    }
                }
                None
            }
            SegCls::Mixed => None,
        }
    }
    /// A map as operand `i`'s (0 the seed, 1 `x`) range through `pre`, the op against the other operand's constant word,
    /// and `post`: that column and the span of the answer words, where each column's words are in `of(col)`. The caller
    /// names `i`, so which operand is the source never depends on one block's constancy; `of` one block or the column.
    #[inline(always)]
    fn map_span<'s>(&'s self, i: usize, post: &[(u8, u64)], of: impl Fn(&Col) -> Option<(i64, i64)>) -> Option<(&'s Col<'s>, Span)> {
        if self.op == NULL { return None }
        // the main step `(acc, k)`: `acc` where the seed varies and `x` is the constant `k`
        let (col, step) = match (self.xs, i) {
            ([], 0) => (&self.seed, None),
            ([_], 0) if self.op == 18 => (&self.seed, None),
            ([x], 1) if self.op == 19 => (x, None),
            ([x], 0) => (&self.seed, Some((true, self.konst_in(of(x)?)?))),
            ([x], 1) => (x, Some((false, self.konst_in(of(&self.seed)?)?))),
            _ => return None,
        };
        let mut s = self.pre_span(of(col)?)?;
        if let Some((acc, k)) = step { s = s.then(self.op, acc, k)? }
        Some((col, chain_span(post, s)?))
    }
    /// `map_span` on block `b`, where the segments leave it a map.
    #[inline(always)]
    fn block_span(&self, i: usize, b: usize, post: &[(u8, u64)]) -> Option<(&Col<'_>, Span)> {
        if self.seg_cls[b].0 != SegCls::All { return None }
        self.map_span(i, post, |c| c.ends(b))
    }
    /// Operand `i`'s column and the `(c, d)` of a span that answers it as `c·x + d` of that column's words `x`.
    fn aff_of<'s>(&self, (col, s): (&Col<'s>, Span)) -> Option<(Coc<'s>, i64, i64)> {
        match s.shape { Shape::Aff(c, d) => Some((col.words()?, c, d)), _ => None }
    }
    /// The one word every row of `col` holds after `pre` (`kscanStep`'s `one`; 0 at `n = 0`), `None` where two differ. A
    /// block's metadata settle it where they are the writer's (`base`, `maxv` words its rows hold); any other block is read.
    fn one(&self, col: &Col) -> Option<u64> {
        let (mut sv, mut st) = (pod::Scr::<u64>::new(), pod::Scr::<u64>::new());
        let (v, tmp) = (sv.uninit(self.n.min(BLK)), st.uninit(self.n.min(BLK)));
        let mut w = None;
        for (b, lo, nb) in (Grid { n: self.n, lg: crate::DEFAULT_LG }).walk() {
            let k = match col.ends(b).and_then(|e| self.pre_span(e)) {
                Some(s) if s.lo == s.hi => s.lo as u64,
                Some(s) if s.shape != Shape::Env => return None,
                _ => {
                    col.load(lo, &mut v[..nb], pod::bytes_mut(tmp));
                    chain(self.pre, self.pre_divisors, &mut v[..nb]);
                    if v[1..nb].iter().any(|&x| x != v[0]) { return None }
                    v[0]
                }
            };
            if *w.get_or_insert(k) != k { return None }
        }
        Some(w.unwrap_or(0))
    }
    /// Per block: true where no metadata-only answer exists, so `konst_blk` and `block_span` are `None`. That is a map of
    /// one `x` by an op whose span needs one operand constant (`map_span`'s steps; `konst_blk`'s runs take `-` and the
    /// compares), neither operand's block constant after `pre`. Empty where the op or shape leaves every block open.
    fn varies(&self) -> Vec<bool> {
        let [x] = self.xs else { return Vec::new() };
        if matches!(self.op, 1 | 9..=14 | 18 | 19) || self.op == NULL { return Vec::new() }
        (0..self.seg_cls.len()).map(|b| self.seg_cls[b].0 == SegCls::All
            && self.col_konst(&self.seed, b).is_none() && self.col_konst(x, b).is_none()).collect()
    }
    /// Operand `i`'s column and the `delta` of a span that answers it as that column `+ delta`.
    fn shift_of<'s>(&self, (col, s): (&Col<'s>, Span)) -> Option<(Coc<'s>, i64)> {
        match s.shape { Shape::Aff(1, d) => Some((col.words()?, d)), _ => None }
    }
}

/// Block `b`'s `[base, maxv]`.
#[inline(always)]
fn ends(c: &Coc, b: usize) -> (i64, i64) { (c.meta.base[b], c.meta.maxv[b]) }

/// Whole-column shift shares the source `pack` via `lean::B::to_owned` instead of copying (P9).
#[cfg(test)]
static SHARED: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// Try to answer a whole-column map `c·x + d` by allocating new metadata and sharing `src_e.field(1)` (`pack`): at the
/// step `want` names (`kscanStep`'s source `i` and step `k = c·step`), or with none a shift (`c = 1`) of a step-1 column.
/// The residuals are the source's: block `b` reads `c·base + d + c·step·r`, its own words mapped.
fn try_share_shift<'a>(
    r: &Scan<'a>, es: &[(usize, B<'a>)], post: &[(u8, u64)],
    n: usize, low: u64, cut: u64, last: usize, has_nul: bool, stream: bool, no_min: bool, want: Option<(usize, u64)>,
) -> Option<(O, Option<u64>)> {
    if n == 0 || low != !0 || has_nul || stream { return None }
    let grid = Grid { n, lg: crate::DEFAULT_LG };
    let nblk = grid.nblk();
    let k = want.map_or(1, |w| w.1);
    // one operand every block of which is the answer's block mapped by one `c`
    let (c, src_e, mul, deltas) = (0..2).filter(|&i| want.is_none_or(|w| w.0 == i)).find_map(|i| {
        let aff = |b| r.block_span(i, b, post).and_then(|s| r.aff_of(s));
        let (c, mul, _) = aff(0)?;
        let src_e = es.get(i)?.1;
        // `c·bsum + d·nb` holds only where the source's block sums are its own `n` rows' at 8 bytes
        if src_e.tag() != tag::FOR || mul < 1 || (mul as u64).checked_mul(c.meta.step) != Some(k) || c.meta.mblk != nblk || c.meta.lg != crate::DEFAULT_LG || c.pack.len() != c.meta.res_end()
            || (mul != 1 && crate::coc::Meta::sum_info(src_e.field(0).bytes()) != Some((crate::enc::coc_sumnul(8), n as u64))) {
            return None;
        }
        // one derivation on the column's hull where it holds (a step that holds on a range holds on every sub-range), and
        // the hull is a point exactly where the column is one constant; block by block where it does not
        let hull = |c: &Col| (0..nblk).try_fold((i64::MAX, i64::MIN), |h, b| c.coc(b).map(|k| (h.0.min(k.meta.base[b]), h.1.max(k.meta.maxv[b]))));
        let whole = r.seg_cls.iter().all(|s| s.0 == SegCls::All).then(|| r.map_span(i, post, hull)).flatten().and_then(|s| r.aff_of(s));
        let mut deltas = Vec::with_capacity(nblk);
        let mut cur_off = 0u64;
        for b in 0..nblk {
            let (m, d) = match whole { Some((_, m, d)) => (m, d), None => aff(b).map(|a| (a.1, a.2))? };
            // a span `Aff(c, d)` keeps both ends in `(i64 min, i64 max]`, so `c ≠ 1` needs no overflow test of its own
            let fits = if m == 1 { crate::enc::shiftable(&c, b, b, n, 8, d) } else { crate::enc::movable(&c, b, b, n, 8) };
            if m != mul || !fits || c.meta.w(b) > 64 || c.meta.off[b] != cur_off { return None }
            // a block whose minimum is the word goes to the `Sink`, which names the row
            if no_min && c.meta.base[b].wrapping_mul(mul).wrapping_add(d) == i64::MIN { return None }
            cur_off += (BLK * c.meta.w(b) as usize / 8) as u64;
            deltas.push(d);
        }
        (cur_off as usize == c.pack.len()).then_some((c, src_e, mul, deltas))
    })?;
    let mut meta = crate::lean::SArr::new(1, 33 * nblk + 32);
    let mb = meta.bytes_mut();
    for (b, &d) in deltas.iter().enumerate() {
        let (_, nb) = grid.span(b);
        let f = |v: i64| v.wrapping_mul(mul).wrapping_add(d).to_le_bytes();
        mb[8 * b..8 * (b + 1)].copy_from_slice(&f(c.meta.base[b]));
        mb[8 * (nblk + b)..8 * (nblk + b + 1)].copy_from_slice(&f(c.meta.maxv[b]));
        mb[8 * (2 * nblk + b)..8 * (2 * nblk + b + 1)].copy_from_slice(&c.meta.off[b].to_le_bytes());
        mb[8 * (3 * nblk + b)..8 * (3 * nblk + b + 1)].copy_from_slice(&c.meta.bsum[b].wrapping_mul(mul).wrapping_add(d.wrapping_mul(nb as i64)).to_le_bytes());
    }
    mb[32 * nblk..32 * nblk + 8].copy_from_slice(&crate::enc::coc_sumnul(8).to_le_bytes());
    mb[32 * nblk + 8..32 * nblk + 16].copy_from_slice(&(n as u64).to_le_bytes());
    mb[32 * nblk + 16..32 * nblk + 24].copy_from_slice(&(crate::DEFAULT_LG as u64).to_le_bytes());
    mb[32 * nblk + 24..33 * nblk + 24].copy_from_slice(&c.meta.width[..nblk]);
    mb[33 * nblk + 24..33 * nblk + 32].copy_from_slice(&k.to_le_bytes());
    let fin = (c.get(last) as u64).wrapping_mul(mul as u64).wrapping_add(deltas[last >> crate::DEFAULT_LG] as u64) & cut;
    #[cfg(test)]
    {
        SHARED.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        crate::enc::MOVED.fetch_add(nblk, core::sync::atomic::Ordering::Relaxed);
    }
    Some((crate::lean::ctor(tag::FOR as u8, [meta.into(), src_e.field(1).to_owned()], &[]), Some(fin)))
}

/// `Op.factor` (Rel/Kernel/Scan.lean): the `c` of a step that is `x ↦ c·x + d` on every word, `acc` as `span`'s.
fn factor(op: u8, acc: bool, k: u64) -> Option<i128> {
    match (op, acc) { (0, _) | (1, true) | (18, true) | (19, false) => Some(1), (1, false) | (7, false) => Some(-1), (2, _) => Some(k as i64 as i128), _ => None }
}

/// `Kernel.kscanStep` up to its divisibility test, which the writer makes (`ScanProd::rows`): the source operand and the
/// step `c·s` a map `x ↦ c·x + d` of it answers at; `None` where the step is 1.
fn step_cand(r: &Scan, es: &[(usize, B)], post: &[(u8, u64)], t: u8, stream: bool) -> Option<(usize, u64)> {
    if r.seg.is_some() || stream || r.fill.is_some() || t == QT_BOOLEAN { return None }
    // an overflow past `i128` is a factor past `2^63`, which no step admits
    let chain_f = |c: &[(u8, u64)]| c.iter().try_fold(1i128, |a, &(o, k)| a.checked_mul(factor(o, false, k)?));
    let (i, f) = match r.xs {
        [] => (0, 1),
        [x] => match r.one(x) {
            Some(k) => (0, factor(r.op, true, k)?),
            None => (1, factor(r.op, false, r.one(&r.seed)?)?),
        },
        _ => return None,
    };
    let c = chain_f(r.pre)?.checked_mul(f)?.checked_mul(chain_f(post)?)?;
    let s = match es.get(i).map(|e| (e.1.tag(), [&r.seed].into_iter().chain(r.xs).nth(i))) {
        Some((tag::FOR, Some(Col::Blk(Blocks { src: Src::For(c), .. }, _, _)))) => c.meta.step as i128,
        _ => 1,
    };
    let k = c.checked_mul(s)?;
    (c >= 1 && (2..1i128 << 63).contains(&k)).then_some((i, k as u64))
}

/// `Kernel.kscan op s t n seg es` (Rel/Kernel/Scan.lean) on the columns' blocks, in its order of failure: `seg`, each of
/// `es` left to right, the rows (`div`/`mod` by 0), the width. The answer is the `Enc` the model's `Except` holds.
///
/// Owner approval S (PLAN 6.10): one block decoded into an L1 scratch (`BLK` words, 8 KiB) counts as computing on the
/// block, so each column is read here a block at a time through `Col::load`, never as a whole decoded column. A compare
/// against a constant block goes to `codec::mask_blk` on the residuals; the carry between blocks comes from block
/// metadata where `Scan::summary` gives it. The answer is written by the encoder's block step (`Sink`), a block at
/// a time, so its bytes are `Coc.encode 8` of the rows (at a boolean `t` each cut to its low bit, a `foR` of `u1`).
/// Under `rev` the blocks are walked backwards and each block's rows from its end: no column is reversed in memory.
/// The fold result is the row the fold visits last (row `n - 1`, row 0 under `rev`), taken from the block the writer
/// fills and cut to `t`'s width as `Enc.raw t` reads it back; `None` at `n = 0`, where no row is visited.
/// `no_min`: the answer is nullable, so a row not null holding the word 2^63 is the error (`Sink::no_min`).
pub fn kscan<'a>(op: u8, rev: bool, s: u8, t: u8, n: usize, seg: Option<B<'a>>, es: &[(usize, B<'a>)], pre: &'a [(u8, u64)], post: &[(u8, u64)], ends: bool, no_min: bool)
    -> Result<(O, Option<u64>), String> {
    if n != 0 && (reads_divisor(op) && es.len() > 1 || pre.iter().chain(post).any(|&(o, c)| step_fails(o, c))) { return Err("kscan: the op is rdiv or rmod, or a chain step fails at some word (div, mod, or rdiv/rmod by 0)".into()) }
    let g = seg.map(|e| raw_all(QT_BOOLEAN, n, e)).transpose()?;
    let cols = es.iter().map(|&(m, e)| raw_all(s, m, e)).collect::<Result<Vec<_>, _>>()?;
    // `kscanStream`: `first` over several sources and no chain reads them as one column, joined (`kscanCols`)
    let stream = op == 18 && pre.is_empty() && post.is_empty() && es.len() > 1;
    let mut a = 0;
    let segs: Vec<(usize, usize, Col)> = if stream { es.iter().zip(&cols).map(|(&(m, _), &c)| { a += m; (a - m, a, c) }).collect() } else { Vec::new() };
    let cols = if stream {
        if a != n { return Err(format!("kscan: the sources do not hold n = {n} rows in all")) }
        alloc::vec![Col::Cat(&segs)]
    } else {
        if es.iter().any(|e| e.0 != n) { return Err(format!("kscan: a source holds a row count other than n = {n}")) }
        // no op but a stream's `first` has an answer at a null (`noNul`), `null` being the one that reads the first column's
        // and `min`/`max` (`nul_fold`) ordering it
        if let Some(k) = cols.iter().skip((op == NULL) as usize).filter(|_| nul_fold(op).is_none()).find_map(|c| c.first_nul(n)) { return Err(format!("kscan: row {k} is null, and a null names no row")) }
        cols
    };
    let Some((&seed, xs)) = cols.split_first() else { return Err("kscan: es is empty; its first column is the seed".into()) };
    // `nulFillOf`: only where some source holds a null; a stream's op is `first`, which has no `nul_fold`
    let fill = nul_fold(op).map(|f| f.1).filter(|_| cols.iter().any(|c| c.has_nul()));
    let pre_divisors = ChainDivisor::prepare(pre);
    let mut r = Scan { op, rev, n, seg: g, seed, xs, pre, pre_divisors: &pre_divisors, fill, carry: Vec::new(), seg_cls: Vec::new() };
    if let Err(m) = op_eval(op, 0, 0) && r.zero() { return Err(m.into()) }
    let tw = qtype_width(t).ok_or("kscan: the answer type has no fixed width")?;
    r.carries();
    let (r, low) = (&r, if t == QT_BOOLEAN { 1 } else { !0u64 });
    // `raw t`'s cut: one bit at a boolean, `8 * tw` bits otherwise
    let cut = if t == QT_BOOLEAN { 1 } else if tw < 8 { (1u64 << (8 * tw)) - 1 } else { !0u64 };
    // the writer may fill blocks on several threads, so the one block holding `last` stores it atomically
    let (fin, last) = (core::sync::atomic::AtomicU64::new(0), if rev { 0 } else { n.wrapping_sub(1) });
    let nul = if (stream && seed.has_nul()) || r.fill.is_some() { r.nul_bits() } else { Vec::new() };
    let has_nul = !nul.is_empty() || r.fill.is_some();
    // `ends` with every row its own segment keeps every row, so it is the plain scan
    let ends = ends && r.seg.is_some();
    // the answer's step (`kscanStep`): where it is not 1 the writer tests each block's words against it (`ScanProd::rows`)
    let want = step_cand(r, es, post, t, stream);
    if !ends && let Some(ans) = try_share_shift(r, es, post, n, low, cut, last, has_nul, stream, no_min, want) {
        return Ok(ans);
    }
    let sink = |m: usize, k: u64| Sink::new(m, 8).and_then(|s| s.step(k)).map(|s| if no_min { s.enc().no_min("kscan") } else { s.enc() });
    // A block sum covers the encoded column's own live rows. A view may have a different length.
    let scale: [bool; 2] = core::array::from_fn(|i| low == !0 && !has_nul && es.get(i).is_some_and(|&(_, e)| e.tag() == tag::FOR
        && crate::coc::Meta::sum_info(e.field(0).bytes()) == Some((crate::enc::coc_sumnul(8), n as u64))));
    struct ScanProd<'a, 'b> {
        r: &'b Scan<'a>,
        post: &'b [(u8, u64)],
        post_divisors: &'b [ChainDivisor],
        low: u64,
        cut: u64,
        last: usize,
        fin: &'b core::sync::atomic::AtomicU64,
        has_nul: bool,
        /// operand `i` may be the source of `scale`: its block sums are its own rows'
        scale: [bool; 2],
        /// the answer's step; a block word off its first word's lattice sets `off`, and the answer is written again at 1
        step: u64,
        off: &'b core::sync::atomic::AtomicBool,
        /// block `b` has no metadata-only answer (`Scan::varies`), so every probe declines it at one read
        varies: Vec<bool>,
        /// the answer is written at the widths of the operands' envelopes (`bound`, Lean `kscanFloor`): `x*y` of two `i64`
        /// `foR` columns, every row a segment, no chain, no null, an answer neither boolean nor segment ends
        env: bool,
    }
    impl ScanProd<'_, '_> {
        /// The answer words of the rows `lo ..` (one block) into `o`, each cut by `low`.
        fn rows(&self, lo: usize, o: &mut [u64]) {
            let (b, mut w64) = (lo >> crate::DEFAULT_LG, [0u64; BLK / 64]);
            // a compare against a constant block: the compare kernel's bits, each a row's word
            if (9..=14).contains(&self.r.op) && self.r.cmp_blk(b, o.len(), &mut w64, pod::bytes_mut(pod::Scr::<u64>::new().uninit(o.len().next_multiple_of(8)))) {
                cmp_words(&w64, o);
            } else {
                self.r.block(lo, self.r.carry[b], o);
            }
            // `post` maps the answer words, never the carry `r.block` folds from
            chain(self.post, self.post_divisors, o);
            if self.low != !0 { for v in o.iter_mut() { *v &= self.low } }
            if self.step != 1 && let Some(&f) = o.first() && o.iter().any(|&v| (v as i64 as i128 - f as i64 as i128) % self.step as i128 != 0) {
                self.off.store(true, core::sync::atomic::Ordering::Relaxed);
            }
        }
        /// Block `b`'s one answer word where metadata prove every row holds it.
        fn word(&self, b: usize) -> Option<u64> {
            if self.has_nul || self.varies.get(b) == Some(&true) { return None }
            Some(match self.r.konst_blk(b) {
                Some(w) => self.post.iter().fold(w, |acc, &(o, k)| op_word(o, k, acc)),
                None => (0..2).find_map(|i| self.r.block_span(i, b, self.post).filter(|(_, s)| s.lo == s.hi))?.1.lo as u64,
            } & self.low)
        }
    }
    impl<'a> crate::enc::Producer for ScanProd<'a, '_> {
        fn block<'s>(&'s self, _b: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] {
            crate::enc::filled(|o: &mut [i64], lo: usize| {
                let o = pod::cast_mut::<u64>(pod::bytes_mut(o)).expect("kscan: an i64 block is a u64 block");
                self.rows(lo, o);
                if (lo..lo + o.len()).contains(&self.last) { self.fin.store(o[self.last - lo] & self.cut, core::sync::atomic::Ordering::Relaxed) }
            }, lo, nb, w, buf)
        }
        fn shift(&self, b: usize) -> Option<(Coc<'_>, usize, i64)> {
            if self.has_nul || self.low != !0 || self.varies.get(b) == Some(&true) { return None }
            let (c, delta) = (0..2).find_map(|i| self.r.block_span(i, b, self.post).and_then(|s| self.r.shift_of(s)).filter(|(c, d)| crate::enc::shiftable(c, b, b, self.r.n, 8, *d)))?;
            if b == self.last >> crate::DEFAULT_LG {
                let v = (c.get(self.last) as u64).wrapping_add(delta as u64);
                self.fin.store(v & self.cut, core::sync::atomic::Ordering::Relaxed);
            }
            Some((c, b, delta))
        }
        fn scale(&self, b: usize) -> Option<crate::enc::ScaledBlock<'_>> {
            if self.varies.get(b) == Some(&true) { return None }
            // any map whose span on the block is `c·x + d` (pre, the op against a constant, post), `c = 1` being `shift`'s
            let (col, c, d, s) = (0..2).filter(|&i| self.scale[i]).find_map(|i| self.r.block_span(i, b, self.post).and_then(|(col, s)| match s.shape {
                Shape::Aff(c, d) if c != 0 && c != 1 => Some((col, c, d, s)),
                _ => None,
            }))?;
            let src = col.words()?;
            if !crate::enc::movable(&src, b, b, self.r.n, 8) { return None }
            if b == self.last >> crate::DEFAULT_LG {
                let v = (c as u64).wrapping_mul(src.get(self.last) as u64).wrapping_add(d as u64);
                self.fin.store(v & self.cut, core::sync::atomic::Ordering::Relaxed);
            }
            Some(crate::enc::ScaledBlock { src, c, d, min: s.lo, max: s.hi })
        }
        fn konst(&self, b: usize) -> Option<i64> {
            let v = self.word(b)?;
            if b == self.last >> crate::DEFAULT_LG {
                self.fin.store(v & self.cut, core::sync::atomic::Ordering::Relaxed);
            }
            Some(v as i64)
        }
        fn bits(&self, b: usize, lo: usize, nb: usize, w64: &mut [u64]) -> bool {
            if self.has_nul || !self.post.is_empty() || !(9..=14).contains(&self.r.op) { return false }
            if !self.r.cmp_blk(b, nb, w64, pod::bytes_mut(pod::Scr::<u64>::new().uninit(nb.next_multiple_of(8)))) { return false }
            if (lo..lo + nb).contains(&self.last) {
                let j = self.last - lo;
                let bit = (w64[j >> 6] >> (j & 63)) & 1;
                self.fin.store(bit & self.cut, core::sync::atomic::Ordering::Relaxed);
            }
            true
        }
        /// The product's envelope from the operands' block ends: the least and greatest of the four corner products, none
        /// where one overflows `i64` (then the whole answer is written exactly).
        fn bound(&self, b: usize) -> Option<(i64, i64)> {
            if !self.env || self.step != 1 { return None }
            let ((a, c), (d, e)) = (crate::scan::ends(self.r.seed.coc(b)?, b), crate::scan::ends(self.r.xs.first()?.coc(b)?, b));
            let k = [a.checked_mul(d)?, a.checked_mul(e)?, c.checked_mul(d)?, c.checked_mul(e)?];
            Some((k.into_iter().min()?, k.into_iter().max()?))
        }
        fn ends(&self, b: usize) -> Option<(i64, i64)> {
            if self.has_nul || self.varies.get(b) == Some(&true) { return None }
            if let Some(s) = self.scale(b) { return Some((s.min, s.max)) }
            if let Some(v) = self.word(b) { return Some((v as i64, v as i64)) }
            let r = self.r;
            // both operands answer only where both are constant, which `word` took
            let s = if r.seg_cls[b].0 == SegCls::All { (0..2).find_map(|i| r.block_span(i, b, self.post))?.1 } else {
                let (lo, nb) = Grid { n: r.n, lg: crate::DEFAULT_LG }.span(b);
                let (mn, mx) = r.fold_ends(b, lo, nb)?;
                chain_span(self.post, Span::of(mn, mx))?
            };
            // an envelope's ends need not be taken; a boolean answer's cut keeps 0 and 1 only
            ((s.shape != Shape::Env || s.lo == s.hi) && (self.low == !0 || s.lo >= 0 && s.hi <= 1)).then_some((s.lo, s.hi))
        }
    }
    let post_divisors = ChainDivisor::prepare(post);
    let off = core::sync::atomic::AtomicBool::new(false);
    let mut prod = ScanProd { r, post, post_divisors: &post_divisors, low, cut, last, fin: &fin, has_nul, scale, step: want.map_or(1, |w| w.1), off: &off,
        varies: r.varies(), env: op == 2 && s == 4 && t != QT_BOOLEAN && !ends && r.seg.is_none() && pre.is_empty() && post.is_empty() && !has_nul
            && es.len() == 2 && es.iter().all(|&(_, e)| e.tag() == tag::FOR) };
    if ends {
        // only the blocks holding a segment's last row are folded (from their carry), and only those rows are kept
        let bs: Vec<(usize, usize, usize)> = Grid { n, lg: crate::DEFAULT_LG }.walk().collect();
        let bit = |g: &Seg, i: usize| g[i >> 6] >> (i & 63) & 1 == 1;
        // row `i` of block `bi` ends a segment: the row after it (before it under `rev`) starts one; the fold's first row is
        // never that neighbour, so `seg_bits`' forcing of it is never read
        let kept = |bi: usize| -> Seg {
            let (b, lo, nb) = bs[bi];
            // a block where no row starts a segment ends one only at its edge row, which the neighbour's entry bit
            // (`seg_cls`) or the column's end decides: no row walked, so a fold of one segment reads headers only
            let edge = if rev { lo == 0 || r.seg_cls[bs[bi - 1].0].1 } else { lo + nb == n || r.seg_cls[bs[bi + 1].0].1 };
            if r.seg_cls[b].0 == SegCls::None && !edge { return [0u64; BLK / 64] }
            let g = r.seg_bits(b, lo, nb);
            let nbr = |bj: usize, i: usize| { let (b, lo, nb) = bs[bj]; bit(&r.seg_bits(b, lo, nb), i.min(nb - 1)) };
            // `g` shifted one row a word at a time (`seg_bits` holds no bit past `nb`), then the row the neighbour decides
            let (mut k, nw) = ([0u64; BLK / 64], nb.div_ceil(64));
            for w in 0..nw {
                k[w] = if rev { g[w] << 1 | if w > 0 { g[w - 1] >> 63 } else { 0 } } else { g[w] >> 1 | if w + 1 < nw { g[w + 1] << 63 } else { 0 } };
            }
            if nb & 63 != 0 { k[nw - 1] &= !0 >> (64 - (nb & 63)) }
            if rev { if lo == 0 || nbr(bi - 1, usize::MAX) { k[0] |= 1 } else { k[0] &= !1 } }
            else if lo + nb == n || nbr(bi + 1, 0) { k[(nb - 1) >> 6] |= 1 << ((nb - 1) & 63) }
            k
        };
        let (mut words, mut nb_bits) = (Vec::<u64>::new(), Vec::<u8>::new());
        let mut st = pod::Scr::<u64>::new();
        for (bi, &(_, lo, nb)) in bs.iter().enumerate() {
            let k = kept(bi);
            if k.iter().all(|&w| w == 0) { continue }
            let o = st.uninit(nb);
            prod.rows(lo, o);
            for i in (0..nb).filter(|&i| bit(&k, i)) {
                if !nul.is_empty() {
                    if words.len() & 7 == 0 { nb_bits.push(0) }
                    if nul[(lo + i) >> 3] >> ((lo + i) & 7) & 1 == 1 { *nb_bits.last_mut().expect("kscan ends: a byte was pushed") |= 1 << (words.len() & 7) }
                }
                words.push(o[i]);
                if lo + i == last { fin.store(o[i] & cut, core::sync::atomic::Ordering::Relaxed) }
            }
        }
        let e = sink(words.len(), 1)?.answer_nul(&Blocks::dense(pod::bytes(&words), 8), &nb_bits)?;
        return Ok((e, (n > 0).then(|| fin.load(core::sync::atomic::Ordering::Relaxed))));
    }
    let mut e = sink(n, prod.step)?.answer_nul(&prod, &nul)?;
    if off.load(core::sync::atomic::Ordering::Relaxed) {
        prod.step = 1;
        e = sink(n, 1)?.answer_nul(&prod, &nul)?;
    }
    // every row is written, so at `n > 0` the block holding `last` stored it
    Ok((e, (n > 0).then(|| fin.load(core::sync::atomic::Ordering::Relaxed))))
}

#[cfg(test)]
mod kscan_tests {
    use super::*;
    use crate::lean::{self, SArr};
    use alloc::{vec, vec::Vec};
    /// `kscanRow` folded over the rows on words, the first error stopping it: the model the kernel answers.
    fn rows(op: u8, rev: bool, seg: &[u64], seed: &[u64], xs: &[Vec<u64>]) -> Result<Vec<u64>, &'static str> {
        if rev {
            let r = |v: &[u64]| v.iter().rev().copied().collect::<Vec<u64>>();
            return rows(op, false, &r(seg), &r(seed), &xs.iter().map(|x| r(x)).collect::<Vec<_>>()).map(|o| r(&o))
        }
        let mut out: Vec<u64> = Vec::with_capacity(seed.len());
        for i in 0..seed.len() {
            let mut a = if i > 0 && seg[i] == 0 { out[i - 1] } else { seed[i] };
            for x in xs { a = op_eval(op, a, x[i])? }
            out.push(a);
        }
        Ok(out)
    }
    fn bytes(v: &[u64], w: usize) -> Vec<u8> { v.iter().flat_map(|e| e.to_le_bytes()[..w].to_vec()).collect() }
    fn enc_for(v: &[u64], w: usize) -> O { Sink::new(v.len(), w).expect("test: Sink allocation").enc().answer(&Blocks::dense(&bytes(v, w), w)).expect("test: Sink allocation") }
    fn enc_bits(v: &[u64]) -> O { enc_for(&v.iter().map(|b| b & 1).collect::<Vec<_>>(), 1) }
    fn parts(o: &O) -> Vec<Vec<u8>> {
        let b = o.borrow();
        (0..2).map(|i| b.field(i).bytes().to_vec()).collect()
    }
    #[test]
    fn kscan_scales_stepped_blocks_byte_for_byte() {
        // `c·x + d` with `c` not 0 or 1, both operand orders: `times` either sign, `k - x`, a load and an answer chain, `neg`
        const MAPS: [(u8, u64, &[(u8, u64)], &[(u8, u64)]); 8] = [(2, 2, &[], &[]), (2, 3, &[], &[]), (2, 4, &[], &[]), (2, -3i64 as u64, &[], &[]), (1, 5, &[], &[]),
            (2, 2, &[(2, 3), (0, 7)], &[(0, 11), (2, -2i64 as u64)]), (0, 4, &[(7, 0)], &[]), (0, 0, &[], &[(7, 0)])];
        let mut scaled = [0usize; MAPS.len()];
        let n = BLK + 3;
        let seg = vec![1; n];
        for step in [1u64, 3] {
            for width in [0, 1, 2, 3, 4, 7, 8, 11, 16, 19, 32, 41, 62, 63, 64] {
                let top = u64::MAX >> (64 - width).min(63);
                let top = if width == 0 { 0 } else { top };
                let Some(span) = top.checked_mul(step) else { continue };
                let base = span.div_ceil(2).wrapping_neg();
                let source: Vec<_> = (0..n).map(|i| {
                    base.wrapping_add([0, top / 3, top][i % 3] * step)
                }).collect();
                let enc = Sink::new(n, 8).unwrap().enc().step(step).unwrap()
                    .answer(&Blocks::dense(pod::bytes(&source), 8)).unwrap();
                for (i, (op, k, pre, post)) in MAPS.into_iter().enumerate() {
                    let before = crate::enc::SCALED.with(|c| c.get()) + SHARED.load(core::sync::atomic::Ordering::Relaxed);
                    let constant = vec![k; n];
                    let fixed = enc_for(&constant, 8);
                    let args = [(enc.borrow().to_owned(), source.clone()), (fixed, constant)];
                    check1(op, false, 6, 6, n, &seg, None, &args, pre, post);
                    let [a, b] = args;
                    check1(op, true, 6, 6, n, &seg, None, &[b, a], pre, post);
                    scaled[i] += crate::enc::SCALED.with(|c| c.get()) + SHARED.load(core::sync::atomic::Ordering::Relaxed) - before;
                }
            }
        }
        assert!(scaled.iter().all(|&s| s > 0), "kscan: a map took neither the scale nor the shared path, blocks scaled per map {scaled:?}");
    }
    /// A column of `n` words: a smooth run, an outlier every 97th row, negatives, a null every 301st, `0n`
    /// every 211th.
    fn column(n: usize, k: u64) -> Vec<u64> {
        (0..n as u64).map(|i| match i % 301 { 7 => i64::MIN as u64, _ if i % 211 == 11 => 0xfff8_0000_0000_0000, _ if i % 97 == 5 => i.wrapping_mul(1_000_003 * k), _ => (1000 + (i * 7919 * k) % 8000).wrapping_sub(3000) }).collect()
    }
    /// Chains `kscan` is checked under beside the empty one: `f32to64` on load and a compare against `2^63` on the
    /// answer; `neg` then `+ 3` on load and `fsqrt` then `fto f64` on the answer.
    const CHAINS: [(&[(u8, u64)], &[(u8, u64)]); 3] = [(&[(46, 0)], &[(10, 1 << 63)]), (&[(7, 0), (0, 3)], &[(29, 0), (FTO + 6, 0)]), (&[(47, 3)], &[(48, 5), (47, 2)])];
    /// `chain` on words, as `chainAll` states it.
    fn chained(c: &[(u8, u64)], v: &[u64]) -> Vec<u64> { v.iter().map(|&x| c.iter().fold(x, |x, &(o, k)| op_word(o, k, x))).collect() }
    /// Both directions, `seg` as bits and as a boolean `foR` (`kscan`'s own boolean answer, at 8 bytes), as `none` where
    /// every row starts a segment, and under each of `CHAINS`.
    fn check(op: u8, s: u8, t: u8, n: usize, seg: &[u64], es: &[(O, Vec<u64>)]) {
        for rev in [false, true] {
            for g in [enc_bits(seg), enc_for(seg, 8)] { check1(op, rev, s, t, n, seg, Some(&g), es, &[], &[]) }
            if seg.iter().all(|&b| b & 1 == 1) { check1(op, rev, s, t, n, seg, None, es, &[], &[]) }
            for (pre, post) in CHAINS { check1(op, rev, s, t, n, seg, Some(&enc_bits(seg)), es, pre, post) }
        }
    }
    /// `kscanStep` on words, as Rel/Kernel/Scan.lean states it: `map` is `seg = none` and no stream, `xs` the folded
    /// columns after `pre`, `ws` the answer words.
    #[allow(clippy::too_many_arguments)]
    fn model_step(op: u8, s: u8, t: u8, n: usize, map: bool, es: &[(O, Vec<u64>)], xs: &[Vec<u64>], pre: &[(u8, u64)], post: &[(u8, u64)], ws: &[u64]) -> u64 {
        let fac = |o: u8, acc: bool, k: u64| -> Option<i128> { match (o, acc) { (0, _) | (1, true) | (18, true) | (19, false) => Some(1), (1, false) | (7, false) => Some(-1), (2, _) => Some(k as i64 as i128), _ => None } };
        let chain_f = |c: &[(u8, u64)]| c.iter().try_fold(1i128, |a, &(o, k)| a.checked_mul(fac(o, false, k)?));
        let one = |a: &[u64]| a.iter().all(|&v| v == a.first().copied().unwrap_or(0));
        let first = |a: &[u64]| a.first().copied().unwrap_or(0);
        let fill = nul_fold(op).is_some() && es.iter().any(|e| raw_all(s, e.1.len(), e.0.borrow()).is_ok_and(|c| c.has_nul()));
        if !map || fill || t == QT_BOOLEAN { return 1 }
        let seed = chained(pre, &es[0].1);
        let src = match xs { [] => Some((0, 1)), [x] => if one(x) { fac(op, true, first(x)).map(|f| (0, f)) } else if one(&seed) { fac(op, false, first(&seed)).map(|f| (1, f)) } else { None }, _ => None };
        let Some((i, f)) = src else { return 1 };
        let (Some(p), Some(q)) = (chain_f(pre), chain_f(post)) else { return 1 };
        let Some(c) = p.checked_mul(f).and_then(|c| c.checked_mul(q)) else { return 1 };
        let e = es[i].0.borrow();
        let s = if e.tag() == tag::FOR { crate::coc::Meta::new(e.field(0).bytes(), n).ok().expect("test: a source's metadata").step as i128 } else { 1 };
        let Some(k) = c.checked_mul(s) else { return 1 };
        let dc = (0..ws.len()).all(|j| (ws[j] as i64 as i128 - ws[j / BLK * BLK] as i64 as i128) % k.max(1) == 0);
        if c >= 1 && (2..1i128 << 63).contains(&k) && dc { k as u64 } else { 1 }
    }
    #[allow(clippy::too_many_arguments)]
    fn check1(op: u8, rev: bool, s: u8, t: u8, n: usize, seg: &[u64], g: Option<&O>, es: &[(O, Vec<u64>)], pre: &[(u8, u64)], post: &[(u8, u64)]) {
        let xs: Vec<Vec<u64>> = es.iter().skip(1).map(|e| chained(pre, &e.1)).collect();
        // `kscanStream`: `first` over several sources reads them as one column, whose rows must be the `n`
        let stream = op == 18 && pre.is_empty() && post.is_empty() && es.len() > 1;
        let model = |ends: bool, no_min: bool| match es.first() {
            None => Err("kscan: es is empty; its first column is the seed".into()),
            Some(_) if stream && es.iter().map(|e| e.1.len()).sum::<usize>() != n => Err(format!("kscan: the sources do not hold n = {n} rows in all")),
            Some(sd) => rows(op, rev, seg, &chained(pre, &if stream { es.iter().flat_map(|e| e.1.clone()).collect() } else { sd.1.clone() }), if stream { &[] } else { &xs }).map(|r| chained(post, &r)).map_err(String::from).and_then(|r| match qtype_width(t) {
                None => Err("kscan: the answer type has no fixed width".into()),
                Some(w) => { let ws: Vec<u64> = r.iter().map(|v| if t == QT_BOOLEAN { v & 1 } else { *v }).collect(); let fin = if rev { ws.first() } else { ws.last() }.map(|v| if w < 8 { v & ((1 << (8 * w)) - 1) } else { *v }); let m = ws.len(); let ws: Vec<u64> = if ends && g.is_some() { (0..m).filter(|&i| if rev { i == 0 || seg[i - 1] & 1 == 1 } else { i + 1 == m || seg[i + 1] & 1 == 1 }).map(|i| ws[i]).collect() } else { ws };
                    // `wordsOpt`; no row is null here, every source being unflagged
                    match ws.iter().position(|&v| no_min && v == 1 << 63) {
                        Some(i) => Err(format!("kscan: row {i} holds the word 2^63, which a nullable column reads as null")),
                        None => Ok((parts(&Sink::new(ws.len(), 8).unwrap().enc().step(model_step(op, s, t, n, g.is_none() && !stream, es, &xs, pre, post, &ws)).unwrap().answer(&Blocks::dense(&bytes(&ws, 8), 8)).unwrap()), fin)),
                    } }
            }),
        };
        let bs: Vec<(usize, B)> = es.iter().map(|e| (e.1.len(), e.0.borrow())).collect();
        for (ends, no_min) in [(false, false), (true, false), (false, true), (true, true)] {
            assert_eq!(kscan(op, rev, s, t, n, g.map(|g| g.borrow()), &bs, pre, post, ends, no_min).map(|(o, v)| (parts(&o), v)), model(ends, no_min), "op {op} rev {rev} s {s} t {t} n {n} ends {ends} no_min {no_min}");
        }
    }
    /// The tick notional map (`colArr .mul`: `price * size`) over the tick table's own column files, 1 thread:
    /// `TICK_DIR=/data/tmp/rel-tick-bench/1e7/tick QLEAN_THREADS=1 cargo test --release -- --ignored kscan_mul_bench --nocapture`
    #[test] #[ignore] fn kscan_mul_bench() {
        extern crate std;
        let d = std::env::var("TICK_DIR").expect("kscan_mul_bench: TICK_DIR names the tick table directory");
        let col = |c: &str| -> (usize, O) {
            let p = std::ffi::CString::new(std::format!("{d}/{c}")).expect("kscan_mul_bench: a path");
            let t = crate::own::head_at(&p).ok().and_then(|h| h.0).unwrap_or_else(|| panic!("kscan_mul_bench: head of {d}/{c}"));
            std::println!("kscan_mul_bench {c} type {t}");
            let m = crate::own::map_at(&p, t, false).unwrap_or_else(|_| panic!("kscan_mul_bench: map {d}/{c}"));
            let parts: Vec<O> = m.spans.iter().map(|&(o, l)| { let mut a = SArr::new(1, l); a.bytes_mut().copy_from_slice(&m.map[o..o + l]); a.into() }).collect();
            let [meta, pack]: [O; 2] = parts.try_into().unwrap_or_else(|_| panic!("kscan_mul_bench: {c} is not a foR of two parts"));
            (m.n as usize, lean::ctor(tag::FOR as u8, [meta, pack], &[]))
        };
        let ((n, a), (_, b)) = (col("price"), col("size"));
        let es = [(n, a.borrow()), (n, b.borrow())];
        let mul = || kscan(2, false, 4, 4, n, None, &es, &[], &[], false, false).expect("kscan_mul_bench: kscan").0;
        let r = mul();
        for (nm, o) in [("price", &a), ("size", &b), ("notional", &r)] {
            let m = crate::coc::Meta::new(o.borrow().field(0).bytes(), n).ok().expect("kscan_mul_bench: meta");
            let mut h = [0usize; 65];
            for b in 0..m.mblk { h[m.w(b) as usize] += 1 }
            std::println!("kscan_mul_bench {nm} step {} widths {:?} pack {}", m.step, h.iter().enumerate().filter(|x| *x.1 > 0).collect::<Vec<_>>(), o.borrow().field(1).bytes().len());
        }
        let ts: Vec<u128> = (0..std::env::var("KREPS").map_or(7, |r| r.parse::<usize>().expect("KREPS"))).map(|_| {
            let t0 = std::time::Instant::now();
            core::hint::black_box(mul());
            t0.elapsed().as_micros()
        }).collect();
        std::println!("kscan_mul_bench n {n} us min {} {ts:?}", ts.iter().min().copied().unwrap_or(0));
        let rows = |o: &O| {
            let (c, mut v, mut tmp) = (raw_all(4, n, o.borrow()).expect("kscan_mul_bench: raw"), vec![0u64; n], vec![0u8; 8 * BLK]);
            for lo in (0..n).step_by(BLK) { c.load(lo, &mut v[lo..(lo + BLK).min(n)], &mut tmp) }
            v
        };
        let (x, y) = (rows(&a), rows(&b));
        assert_eq!(parts(&r), parts(&enc_for(&x.iter().zip(&y).map(|(p, q)| p.wrapping_mul(*q)).collect::<Vec<_>>(), 8)), "kscan_mul_bench: the answer is not the rows' products");
    }
    // every shape (map, scan, segmented, fill) and op against the row model, over FoR columns with outliers and nulls at
    // each width, a dense column cut short, and a constant seed (the compare kernel's path) beside a varying one
    #[test] fn kscan_agrees_with_its_rows() {
        for n in [0usize, 1, 1000, 1024, 2500] {
            let segs = [vec![1u64; n], vec![0; n], (0..n as u64).map(|i| (i % 1000 == 0 || i % 37 == 3) as u64).collect()];
            for (s, w) in [(6u8, 8usize), (5, 4), (2, 2)] {
                let m = |v: Vec<u64>| -> Vec<u64> { v.into_iter().map(|x| if w == 8 { x } else { x & ((1 << (8 * w)) - 1) }).collect() };
                let (x, y, c) = (m(column(n, 3)), m(column(n, 5)), m(vec![column(n.max(3), 3)[2]; n]));
                let col = |v: &Vec<u64>| (enc_for(v, w), v.clone());
                for op in [0u8, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 25, 40, 42, 46] {
                    for g in &segs {
                        for t in [QT_BOOLEAN, 6] {
                            check(op, s, t, n, g, &[col(&c), col(&x)]);
                            check(op, s, t, n, g, &[col(&x), col(&c)]);
                        }
                        check(op, s, 6, n, g, &[col(&y), col(&x)]);
                        check(op, s, 5, n, g, &[col(&y), col(&x)]);
                        check(op, s, 6, n, g, &[col(&x)]);
                    }
                }
                check(0, s, 6, n, &segs[0], &[]);
                check(0, s, 12, n, &segs[0], &[col(&x)]);
            }
            // `div` by a 0 anywhere fails
            let z: Vec<u64> = (0..n as u64).map(|i| (i != n as u64 / 2) as u64 * 7).collect();
            check(3, 6, 6, n, &segs[0], &[(enc_for(&z, 8), z.clone()), (enc_for(&z, 8), z.clone())]);
            let (a, b): (Vec<u64>, Vec<u64>) = ((0..n as u64).map(|i| i % 3 & 1).collect(), (0..n as u64).map(|i| i % 5 & 1).collect());
            // a boolean column as bits, as a `foR` of `u1`, and as a `foR` holding 0..3, which reads its low bit
            let q: Vec<u64> = (0..n as u64).map(|i| i % 4).collect();
            let ql: Vec<u64> = q.iter().map(|v| v & 1).collect();
            for op in [15u8, 16, 0, 9, 11] {
                check(op, QT_BOOLEAN, QT_BOOLEAN, n, &segs[2], &[(enc_bits(&a), a.clone()), (enc_bits(&b), b.clone())]);
                check(op, QT_BOOLEAN, QT_BOOLEAN, n, &segs[2], &[(enc_for(&a, 8), a.clone()), (enc_for(&q, 8), ql.clone())]);
                check(op, QT_BOOLEAN, 6, n, &segs[1], &[(enc_for(&q, 1), ql.clone()), (enc_bits(&b), b.clone())]);
            }
            check_spans(n);
        }
    }
    /// Blocks of each segment class side by side (none, a start mid-block, a start on a block's first row, every row,
    /// a short tail), so the carries `carries` composes on the pool meet every kind of move under each op it composes.
    #[test] fn kscan_carries_across_block_kinds() {
        let n = 5 * BLK + 5;
        let seg: Vec<u64> = (0..n).map(|i| (i == BLK + 500 || i == 2 * BLK || (3 * BLK..4 * BLK).contains(&i)) as u64).collect();
        let (x, y, z) = (column(n, 3), column(n, 5), column(n, 7));
        // positive words, where a wrong identity for `min` or `and` shows
        let p: Vec<u64> = (0..n as u64).map(|i| 1000 + i * 7919 % 8000).collect();
        let col = |v: &Vec<u64>| (enc_for(v, 8), v.clone());
        for op in [0u8, 1, 2, 5, 6, 15, 16, 18] {
            check(op, 6, 6, n, &seg, &[col(&p), col(&p)]);
            check(op, 6, 6, n, &seg, &[col(&x)]);
            check(op, 6, 6, n, &seg, &[col(&x), col(&y)]);
            check(op, 6, 6, n, &seg, &[col(&x), col(&y), col(&z)]);
        }
    }
    /// The block-metadata paths (`span`'s table): smooth columns, each in one sign and one period or across them, and at
    /// the ends of `i64`, under each step as a `pre` and a `post` chain and as the main op against a constant side.
    fn check_spans(n: usize) {
        for (s, w) in [(6u8, 8usize), (3, 4), (2, 2), (8, 1)] { check_spans_at(n, s, w) }
    }
    /// A narrow column's words are its elements zero-extended while its block metadata is sign-extended, and `w`'s
    /// minimum (q's null word, a value in an unflagged block) is counted in `bsum`: both are in every width's columns.
    fn check_spans_at(n: usize, s: u8, w: usize) {
        let col = |f: &dyn Fn(i64) -> i64| { let v: Vec<u64> = (0..n as i64).map(|i| f(i) as u64 & (!0u64 >> (64 - 8 * w))).collect(); (enc_for(&v, w), v) };
        let dup = |e: &(O, Vec<u64>)| col(&|i| e.1[i as usize] as i64);
        let min = i64::MIN >> (64 - 8 * w);
        let cols = [col(&|i| 5_000_000 + i * 17 % 500), col(&|i| -1000 - i * 17 % 500), col(&|i| i * 7 % 11 - 5), col(&|i| i % 3 & 1),
            col(&|i| -(i % 2)), col(&|_| -1), col(&|i| if i % 97 == 5 { min } else { i % 50 }), col(&|_| min),
            col(&|i| i64::MAX - i % 50), col(&|i| min + i % 50), col(&|i| min + 5 + i % 50), col(&|_| 7)];
        let (k, ones, zeros) = (|v: i64| v as u64, vec![1u64; n], vec![0u64; n]);
        let cast = |s: u8, t: u8| CAST + 13 * s + t;
        let mut chains: Vec<Vec<(u8, u64)>> = Vec::new();
        for (op, ks) in [(0u8, &[0, 1, 7, -5, i64::MAX, i64::MIN][..]), (1, &[0, 7, i64::MIN]), (2, &[0, 1, -1, 3, -3]), (47, &[1, -1, 7, -7]),
            (48, &[1 << 20, -(1 << 20), 64, -1]), (5, &[0, -1, 5_000_200, 1 << 30]), (6, &[0, -1, 5_000_200, -1200]), (9, &[0, -1, 7, 5_000_000, 5_000_200]),
            (10, &[0, 7, 5_000_000]), (11, &[0, 5_000_200]), (12, &[0, -1200]), (13, &[0, 5_000_200]), (14, &[0]), (15, &[-1, 0, 1]), (16, &[0, 1]),
            (18, &[5]), (19, &[5])] {
            chains.extend(ks.iter().map(|&v| vec![(op, k(v))]));
        }
        for op in [7u8, 8, 17, 46, cast(4, 3), cast(4, 2), cast(2, 4), cast(4, 1), cast(8, 4)] { chains.push(vec![(op, 0)]) }
        chains.push(vec![(0, k(-1000)), (2, 3), (47, 1000)]);
        chains.push(vec![(0, 5), (13, 5_000_200)]);
        chains.push(vec![(48, 1 << 20), (0, 3)]);
        chains.push(vec![(7, 0), (7, 0)]);
        for rev in [false, true] {
            for x in &cols {
                let es = [dup(x)];
                for c in &chains {
                    check1(18, rev, s, 6, n, &ones, None, &es, c, &[]);
                    check1(18, rev, s, 6, n, &ones, None, &es, &[], c);
                }
            }
            for x in &cols[..8] {
                for v in [0i64, 1, -1, 5, 5_000_200] {
                    let c = col(&|_| v);
                    for op in [0u8, 1, 2, 3, 4, 5, 6, 9, 11, 13, 15, 16, 18, 19] {
                        check1(op, rev, s, 6, n, &ones, None, &[dup(x), dup(&c)], &[], &[]);
                        check1(op, rev, s, 6, n, &ones, None, &[dup(&c), dup(x)], &[], &[]);
                    }
                }
                // no segment start: with no `pre` the block summary (a sum from `bsum`); else the carry kept where every
                // block's `x` gives `c op x = c`
                for op in [0u8, 2, 5, 6, 15, 16] {
                    for pre in [&[][..], &[(5u8, 0u64)], &[(2, 0)], &[(9, 999)], &[(48, 1 << 20)]] {
                        check1(op, rev, s, 6, n, &zeros, Some(&enc_bits(&zeros)), &[dup(&cols[11]), dup(x)], pre, &[]);
                    }
                }
            }
            // `summary` through a `pre` chain: no segment start, so at 2500 rows block 1's carry comes from its metadata
            // (the other two blocks are the fold's ends). Every column, the ends of `i64` among them, under affine steps
            // (the sentinel kept, an end overflowing), monotone ones, an envelope and no shape; one and two folded columns
            let pres: [&[(u8, u64)]; 28] = [&[], &[(0, 0)], &[(0, 7)], &[(0, k(-5))], &[(0, k(i64::MAX))], &[(0, k(i64::MIN))], &[(1, 7)],
                &[(2, 1)], &[(2, 3)], &[(2, k(-3))], &[(2, 0)], &[(2, k(i64::MAX))], &[(7, 0)], &[(8, 0)], &[(47, 7)], &[(47, k(-7))], &[(5, 0)],
                &[(6, 0)], &[(11, 0)], &[(9, 7)], &[(48, 64)], &[(46, 0)], &[(0, k(-1000)), (2, 3), (47, 1000)], &[(7, 0), (0, 3)],
                &[(2, 3), (0, 5)], &[(48, 64), (2, 0)], &[(9, 7), (17, 0)], &[(18, 5)]];
            let sg = enc_bits(&zeros);
            for op in [0u8, 1, 5, 6, 18] {
                for pre in pres {
                    for (i, x) in cols.iter().enumerate() {
                        check1(op, rev, s, 6, n, &zeros, Some(&sg), &[dup(&cols[11]), dup(x)], pre, &[]);
                        check1(op, rev, s, 6, n, &zeros, Some(&sg), &[dup(&cols[11]), dup(x), dup(&cols[(i + 1) % cols.len()])], pre, &[]);
                    }
                }
            }
        }
        // one period, one sign, a clamp outside the block, a composed identity: the source's pack is the answer's
        if n > 0 && w == 8 {
            let (e, _) = &cols[0];
            for pre in [&[(48u8, 1u64 << 20)][..], &[(5, 1 << 30)], &[(6, 0)], &[(8, 0)], &[(2, 1)], &[(47, 1)], &[(7, 0), (7, 0)], &[(0, 9), (1, 3), (7, 0)], &[(cast(4, 3), 0)]] {
                let got = kscan(18, false, 6, 6, n, None, &[(n, e.borrow())], pre, &[], false, false).expect("kscan span").0;
                // `(.sub, 3)` is `3 - x`: `3 - (x + 9)` negated is `x + 6`
                assert_eq!(got.borrow().field(1).bytes().as_ptr(), e.borrow().field(1).bytes().as_ptr(), "n {n} pre {pre:?}: not moved");
            }
            // constants no row is read for: a compare outside the block, one decided by `mod`'s envelope, a clamp past it
            for pre in [&[(9u8, 7u64)][..], &[(48, 64), (11, 1000)], &[(5, 7)]] {
                let before = crate::enc::KONST.load(core::sync::atomic::Ordering::Relaxed);
                kscan(18, false, 6, 6, n, None, &[(n, e.borrow())], pre, &[], false, false).expect("kscan span");
                assert!(crate::enc::KONST.load(core::sync::atomic::Ordering::Relaxed) > before, "n {n} pre {pre:?}: no constant block");
            }
        }
    }
    // `span` and `chain_span` against `op_word` on every word of small intervals, the ends of `i64` among them
    // D4: the shapes whose every block's ends metadata give are written into place (`Sink::direct`), a sum within one
    // segment among them, and `ends_meta` holds each pair of ends against the rows
    #[test] fn kscan_writes_known_ends_into_place() {
        use core::sync::atomic::Ordering::Relaxed;
        let _narrow = crate::enc::Narrow::set();
        for n in [1usize, 1000, 1024, 2500] {
            let col = |f: &dyn Fn(u64) -> i64| { let v: Vec<u64> = (0..n as u64).map(|i| f(i) as u64).collect(); (enc_for(&v, 8), v) };
            let (up, down) = (col(&|i| 100 + (i * 7919 % 500) as i64), col(&|i| -100 - (i * 7919 % 500) as i64));
            let (zero, bit) = (col(&|_| 0), col(&|i| (i % 3 == 0) as i64));
            let (zeros, ones) = (vec![0u64; n], vec![1u64; n]);
            let sg = enc_bits(&zeros);
            let dup = |e: &(O, Vec<u64>)| col(&|i| e.1[i as usize] as i64);
            // in place = a sink wrote straight into the answer, or the answer shares its source's pack (P9: a shift, or c·x+d at
            // the scaled step) and no sink ran; a staged write moves neither counter
            let direct = |f: &dyn Fn()| { let (d, s) = (crate::enc::DIRECT.load(Relaxed), SHARED.load(Relaxed)); f(); crate::enc::DIRECT.load(Relaxed) > d || SHARED.load(Relaxed) > s };
            for rev in [false, true] {
                for (op, x) in [(0u8, &up), (0, &down), (1, &up), (1, &down), (6, &up), (5, &up), (15, &bit), (16, &bit), (0, &zero)] {
                    for post in [&[][..], &[(0u8, 5u64)], &[(2, 3)], &[(7, 0)]] {
                        let es = [dup(&zero), dup(x)];
                        assert!(direct(&|| check1(op, rev, 6, 6, n, &zeros, Some(&sg), &es, &[], post)), "n {n} rev {rev} op {op} post {post:?}: staged");
                    }
                }
                // a count of the rows a compare holds, and maps
                let es = [dup(&zero), dup(&up)];
                assert!(direct(&|| check1(0, rev, 6, 6, n, &zeros, Some(&sg), &es, &[(11, 300)], &[])), "n {n} rev {rev}: sums(v>k) staged");
                let three = col(&|_| 3);
                for (op, post) in [(2u8, &[][..]), (0, &[(2u8, 3u64)])] {
                    let es = [dup(&three), dup(&up)];
                    assert!(direct(&|| check1(op, rev, 6, 6, n, &ones, None, &es, &[], post)),"n {n} rev {rev} op {op}: map staged");
                }
            }
        }
    }
    #[test] fn span_bounds_every_word() {
        // the integer atoms' edges among them: each interval below reaches 7 past its `lo`
        let los = [i64::MIN, i64::MIN + 1, -2147483648, -2147483647, -32768, -32767, -200, -131, -128, -127, -9, -3, -1, 0, 1, 5, 60, 120, 248, 250,
            32760, 32764, 2147483640, i64::MAX - 7];
        let ks = [i64::MIN, i64::MIN + 1, -64, -7, -3, -1, 0, 1, 2, 3, 7, 64, 200, i64::MAX];
        let ops: Vec<u8> = (0..20).chain([46, 47, 48, NULL]).chain(CAST..FTO).collect();
        let ok = |s: Option<Span>, lo: i64, hi: i64, f: &dyn Fn(i64) -> i64, what: &dyn Fn() -> alloc::string::String| {
            let Some(s) = s else { return };
            let ys: Vec<(i64, i64)> = (lo..=hi).map(|x| (x, f(x))).collect();
            assert!(ys.iter().all(|&(_, y)| s.lo <= y && y <= s.hi), "{}: bounds {s:?}", what());
            let ends = (f(lo).min(f(hi)), f(lo).max(f(hi))) == (s.lo, s.hi);
            match s.shape {
                Shape::Aff(c, d) => assert!(ends && ys.iter().all(|&(x, y)| y == c.wrapping_mul(x).wrapping_add(d)), "{}: {s:?}", what()),
                Shape::Up => assert!(ends && ys.windows(2).all(|w| w[0].1 <= w[1].1), "{}: {s:?}", what()),
                Shape::Down => assert!(ends && ys.windows(2).all(|w| w[0].1 >= w[1].1), "{}: {s:?}", what()),
                Shape::Env => {}
            }
        };
        for &lo in &los {
            for hi in [0, 1, 2, 7].map(|d| lo.saturating_add(d)) {
                for &op in &ops {
                    for &k in &ks {
                        for acc in [false, true] {
                            let f = |x: i64| (if acc { op_word(op, x as u64, k as u64) } else { op_word(op, k as u64, x as u64) }) as i64;
                            // a zero divisor fails the kernel before any word is read
                            if (matches!(op, 3 | 4) && !acc) || (matches!(op, 47 | 48) && acc) { if lo <= 0 && 0 <= hi { continue } }
                            if k == 0 && ((matches!(op, 3 | 4) && acc) || (matches!(op, 47 | 48) && !acc)) { continue }
                            ok(span(op, acc, k as u64, lo, hi), lo, hi, &f, &|| alloc::format!("op {op} acc {acc} k {k} [{lo}, {hi}]"));
                        }
                    }
                }
                for c1 in [(0u8, -5i64), (0, i64::MAX), (2, -3), (47, -1), (5, 3), (8, 0), (9, 0)] {
                    for c2 in [(0u8, -5i64), (0, i64::MAX), (2, -3), (2, i64::MAX), (47, 7), (48, 64), (6, 3), (8, 0)] {
                        let c = [(c1.0, c1.1 as u64), (c2.0, c2.1 as u64)];
                        let f = |x: i64| chained(&c, &[x as u64])[0] as i64;
                        ok(chain_span(&c, Span::of(lo, hi)), lo, hi, &f, &|| alloc::format!("chain {c:?} [{lo}, {hi}]"));
                    }
                }
            }
        }
    }
    // a map against its op's unit (`+`/`-`/`*` with a seed of 0/0/1 or an `x` of 0/0/1, `first`, `last`) answers whole blocks
    // of the other column by moving them: 3 blocks and a tail, `x` smooth and with low outliers, the unit on either side and
    // on some blocks only; the bytes are the row model's
    #[test] fn kscan_moves_blocks_of_the_other_side() {
        use crate::enc::MOVED;
        use core::sync::atomic::Ordering::Relaxed;
        let n = 3500usize;
        let ones = vec![1u64; n];
        for outliers in [false, true] {
            let x = crate::testutil::column(n, outliers);
            // the unit on blocks 0 and 2 only (the rest is `x` itself, so the map is not a copy there)
            let half: Vec<u64> = (0..n).map(|i| if (i >> 10) % 2 == 0 { 0 } else { x[i] }).collect();
            for (op, u) in [(0u8, 0u64), (1, 0), (2, 1), (19, 0)] {
                let unit = vec![u; n];
                for (k, (a, b)) in [(&unit, &x), (&x, &unit), (&half, &x), (&x, &half)].into_iter().enumerate() {
                    let es = [(enc_for(a, 8), a.clone()), (enc_for(b, 8), b.clone())];
                    let before = MOVED.load(Relaxed);
                    check(op, 6, 6, n, &ones, &es);
                    // `sub` has a right unit only, and `half` is 0 where it is no unit of `mul`
                    let moves = op >= 18 || k == 1 || (k == 0 && op != 1) || (k == 3 && op != 2);
                    assert!(!moves || MOVED.load(Relaxed) > before, "op {op} case {k} outliers {outliers}: no block moved")
                }
            }
        }
    }
    /// The bitmap `Sink::write_nul` takes of the flag words `f`.
    fn nul_map(f: &[u64]) -> Vec<u8> {
        let mut b = vec![0u8; f.len().div_ceil(8)];
        for (i, &x) in f.iter().enumerate() { if x != 0 { b[i >> 3] |= 1 << (i & 7) } }
        b
    }
    fn enc_nul(v: &[u64], f: &[u64]) -> O {
        Sink::new(v.len(), 8).expect("test: Sink allocation").enc().write_nul(&Blocks::dense(&bytes(v, 8), 8), false, &nul_map(f)).expect("test: Sink allocation").expect("kscan test: no size test")
    }
    // `first` over two sources is one scan of x then y (`kscanStream`): the concatenated words and null flags, each carried
    // as `kscanRow` carries them, written as `Coc.encode` of the words and the flag bitmap — with a null in neither
    // source, in x only, in y only and in both, from block-aligned and mid-block joins, both directions, `seg` every row
    // and some rows; a null source under any other op is refused
    #[test] fn kscan_streams_its_sources() {
        for (na, nb) in [(5usize, 0usize), (0, 5), (1000, 1500), (1024, 1024), (2500, 37)] {
            let n = na + nb;
            let flags = |m: usize, k: u64| (0..m as u64).map(|i| (i % k == 2) as u64).collect::<Vec<_>>();
            let (zx, zy, fx, fy) = (vec![0u64; na], vec![0u64; nb], flags(na, 7), flags(nb, 13));
            let word = |v: Vec<u64>, f: &[u64]| v.iter().zip(f).map(|(&w, &f)| if f != 0 { 0 } else { w }).collect::<Vec<_>>();
            for (nx, ny) in [(&zx, &zy), (&fx, &zy), (&zx, &fy), (&fx, &fy)] {
                let (x, y) = (word(column(na, 3), nx), word(column(nb, 5), ny));
                let (a, b) = (enc_nul(&x, nx), enc_nul(&y, ny));
                let (ws, fl) = ([x.clone(), y.clone()].concat(), [nx.clone(), ny.clone()].concat());
                for rev in [false, true] {
                    for sg in [vec![1u64; n], (0..n as u64).map(|i| (i % 1000 == 0 || i % 37 == 3) as u64).collect()] {
                        let (w2, f2) = (rows(18, rev, &sg, &ws, &[]).expect("rows: first folds nothing"), rows(18, rev, &sg, &fl, &[]).expect("rows: first folds nothing"));
                        // a carried null's word is what its flag hides, the encoder reading none
                        let want = enc_nul(&w2, &f2);
                        let g = enc_bits(&sg);
                        let got = kscan(18, rev, 6, 6, n, Some(g.borrow()), &[(na, a.borrow()), (nb, b.borrow())], &[], &[], false, false).expect("kscan stream");
                        assert_eq!(parts(&got.0), parts(&want), "stream na {na} nb {nb} rev {rev}");
                        assert_eq!(got.1, if rev { w2.first() } else { w2.last() }.copied(), "stream fold result na {na} nb {nb} rev {rev}");
                    }
                }
            }
        }
        let (x, f) = (vec![5u64; 4], vec![0u64, 0, 1, 0]);
        let a = enc_nul(&x, &f);
        let e = Err("kscan: row 2 is null, and a null names no row".to_string());
        assert_eq!(kscan(0, false, 6, 6, 4, None, &[(4, a.borrow()), (4, a.borrow())], &[], &[], false, false).map(|_| ()), e);
        assert_eq!(kscan(18, false, 6, 6, 4, None, &[(4, a.borrow())], &[], &[], false, false).map(|_| ()), e);
    }
    // `min`/`max` order null below every value (`Op.nulFold`): a null row reads as `i64` max (`min`) or `i64` min (`max`)
    // after `pre`, its flag folding with `or` (`min(0N,5) = 0N`) or `and` (`max(0N,5) = 5`, `max(0N,0N) = 0N`); a null
    // on the seed side, the other side, both, all rows, one block and across the boundary, both directions, `seg` every
    // row and some rows, with and without a `pre` step
    #[test] fn kscan_orders_null_in_min_max() {
        let run = |op: u8, a: &[u64], fa: &[u64], b: &[u64], fb: &[u64]| {
            let (n, (k, fo)) = (a.len(), (nul_fold(op).expect("min or max").1, nul_fold(op).expect("min or max").0));
            let any = fa.iter().chain(fb).any(|&f| f != 0);
            let fill = |w: &[u64], f: &[u64]| w.iter().zip(f).map(|(&w, &f)| if f != 0 { k } else { w }).collect::<Vec<_>>();
            let zero = |w: &[u64], f: &[u64]| w.iter().zip(f).map(|(&w, &f)| if f != 0 { 0 } else { w }).collect::<Vec<_>>();
            let (ea, eb) = (enc_nul(&zero(a, fa), fa), enc_nul(&zero(b, fb), fb));
            for pre in [&[][..], &[(0u8, 3u64)][..], &[(48, 1 << 20)], &[(5, 100)], &[(8, 0)], &[(7, 0)], &[(2, (-3i64) as u64)]] {
                for rev in [false, true] {
                    // no segment start last: block 1's carry comes from its metadata where it holds no null
                    for sg in [vec![1u64; n], (0..n as u64).map(|i| (i % 1000 == 0 || i % 37 == 3) as u64).collect(), vec![0; n]] {
                        let (wa, wb) = (fill(&chained(pre, &zero(a, fa)), fa), fill(&chained(pre, &zero(b, fb)), fb));
                        let w = rows(op, rev, &sg, &wa, &[wb]).expect("rows: min and max fail nowhere");
                        let f = rows(fo, rev, &sg, fa, &[fb.to_vec()]).expect("rows: and, or fail nowhere");
                        let want = if any { enc_nul(&w, &f) } else { enc_for(&w, 8) };
                        let got = kscan(op, rev, 6, 6, n, Some(enc_bits(&sg).borrow()), &[(n, ea.borrow()), (n, eb.borrow())], pre, &[], false, false).expect("kscan min/max");
                        assert_eq!(parts(&got.0), parts(&want), "op {op} rev {rev} n {n} pre {}", pre.len());
                        assert_eq!(got.1, if rev { w.first() } else { w.last() }.copied(), "op {op} rev {rev} n {n} fold result");
                    }
                }
            }
        };
        for op in [5u8, 6] {
            for (fa, fb) in [([0u64], [1u64]), ([1], [0]), ([1], [1]), ([0], [0])] { run(op, &[7], &fa, &[5], &fb) }
            for n in [0usize, 1, 3, 1000, 1024, 1025, 2500] {
                let small = |k: u64| (0..n as u64).map(|i| ((i * 7919 * k) % 8000).wrapping_sub(3000)).collect::<Vec<_>>();
                let fl = |k: u64| (0..n as u64).map(|i| (i % k == 2) as u64).collect::<Vec<_>>();
                let (none, all) = (vec![0u64; n], vec![1u64; n]);
                // one block flagged, the others answered from metadata: block 1, then block 0 (block 1 unflagged in a column
                // with nulls)
                let at = |k: usize| (0..n).map(|i| (i == k) as u64).collect::<Vec<u64>>();
                let (one, first) = (at(1030), at(5));
                for (fa, fb) in [(&none, &fl(7)), (&fl(7), &none), (&fl(7), &fl(5)), (&all, &fl(5)), (&fl(7), &all), (&none, &none), (&one, &none), (&none, &one), (&none, &first)] { run(op, &small(3), fa, &small(5), fb) }
            }
        }
    }
    // `null` answers 1 at a null row and 0 elsewhere (`foRNuls`), from the flagged block's residual 0 and not the
    // decoded word (`[5, null, 7]` is `[0, 1, 0]`: the null's residual is 3, which with the frame 5 reads 8, a value);
    // a column with no null, some, and all, one block and across the block boundary, both directions, `seg` every row
    #[test] fn kscan_null_reads_the_flag() {
        for n in [1usize, 3, 1000, 1024, 1025, 2500] {
            for fl in [vec![0u64; n], (0..n as u64).map(|i| (i % 7 == 2) as u64).collect(), vec![1u64; n]] {
                // `column`'s `i64::MIN` reads as null in a nullable block, which is not this test's subject
                let x: Vec<u64> = column(n, 3).iter().zip(&fl).map(|(&w, &f)| if f != 0 || w == i64::MIN as u64 { 0 } else { w }).collect();
                let (a, want) = (enc_nul(&x, &fl), parts(&enc_for(&fl, 8)));
                for rev in [false, true] {
                    let got = kscan(NULL, rev, 6, 6, n, None, &[(n, a.borrow())], &[], &[], false, false).expect("kscan null");
                    assert_eq!(parts(&got.0), want, "null n {n} rev {rev}");
                }
            }
        }
        let a = enc_nul(&[5, 0, 7], &[0, 1, 0]);
        let got = kscan(NULL, false, 6, 6, 3, None, &[(3, a.borrow())], &[], &[], false, false).expect("kscan null");
        assert_eq!(parts(&got.0), parts(&enc_for(&[0, 1, 0], 8)));
    }
    // a step that can fail (`div`, `mod`, `rdiv`/`rmod` by 0) and an op reading its divisor from the carry are refused
    // before any column is read
    #[test] fn kscan_refuses_a_failing_chain_step() {
        let x = enc_for(&[1, 2], 8);
        for c in [[(3u8, 1u64)], [(4, 1)], [(47, 0)], [(48, 0)]] {
            let e = Err("kscan: the op is rdiv or rmod, or a chain step fails at some word (div, mod, or rdiv/rmod by 0)".into());
            assert_eq!(kscan(0, false, 6, 6, 2, None, &[(2, x.borrow())], &c, &[], false, false).map(|_| ()), e);
            assert_eq!(kscan(0, false, 6, 6, 2, None, &[(2, x.borrow())], &[], &c, false, false).map(|_| ()), e);
        }
        for op in [47u8, 48] {
            let e = Err("kscan: the op is rdiv or rmod, or a chain step fails at some word (div, mod, or rdiv/rmod by 0)".into());
            assert_eq!(kscan(op, false, 6, 6, 2, None, &[(2, x.borrow()), (2, x.borrow())], &[], &[], false, false).map(|_| ()), e);
            assert_eq!(kscan(0, false, 6, 6, 2, None, &[(2, x.borrow())], &[], &[(op, 2)], false, false).map(|_| ()), Ok(()));
            // no column folded, or no row: nothing is evaluated, so nothing is refused (`kscanRefuses`)
            assert!(kscan(op, false, 6, 6, 2, None, &[(2, x.borrow())], &[], &[], false, false).is_ok());
            assert!(kscan(0, false, 6, 6, 0, None, &[(0, enc_for(&[], 8).borrow())], &[], &[(op, 0)], false, false).is_ok());
        }
    }
    #[test] fn op_eval_floors_and_types_its_errors() {
        assert_eq!(op_eval(3, -1i64 as u64, 2), Ok(-1i64 as u64));
        assert_eq!(op_eval(4, -7i64 as u64, 3), Ok(2));
        assert_eq!(op_eval(4, 7, -3i64 as u64), Ok(-2i64 as u64));
        assert_eq!(op_eval(3, i64::MIN as u64, -1i64 as u64), Ok(i64::MIN as u64));
        assert_eq!(op_eval(3, 7, 0), Err("Op.div: integer division by 0"));
        assert_eq!(op_eval(4, 7, 0), Err("Op.mod: integer remainder by 0"));
        assert_eq!(op_eval(47, 2, -1i64 as u64), Ok(-1i64 as u64));
        assert_eq!(op_eval(48, 3, -7i64 as u64), Ok(2));
        assert_eq!(op_eval(47, 0, 7), Err("Op.rdiv: integer division by 0"));
        assert_eq!(op_eval(48, 0, 7), Err("Op.rmod: integer remainder by 0"));
        assert_eq!(op_eval(46, 0, 0x3fc0_0000), Ok(0x3ff8_0000_0000_0000));
        assert_eq!(op_eval(25, f64::NAN.to_bits(), 1f64.to_bits()), Ok(f64::NAN.to_bits()));
        assert_eq!(op_eval(38, 0, 2.5f64.to_bits()), Ok(2f64.to_bits()));
        // `fround` at the words Op.lean's `#guard` checks the Lean body on
        let r = |x: f64| op_word(39, 0, x.to_bits());
        assert_eq!([0.5, 1.5, 2.5, -0.5, -1.5, 2.4, 2.6, -0.3, 4503599627370497.0, f64::INFINITY, f64::NEG_INFINITY].map(r),
            [0, 0x4000000000000000, 0x4000000000000000, 0x8000000000000000, 0xc000000000000000, 0x4000000000000000,
             0x4008000000000000, 0x8000000000000000, 0x4330000000000001, 0x7ff0000000000000, 0xfff0000000000000]);
        assert_eq!(op_word(39, 0, 0x7ff8000000000001), 0x7ff8000000000001);
        // `mix` at the counters Op.lean's `#guard` checks the Lean body on
        assert_eq!([0, 1, 2, u64::MAX].map(|x| op_word(49, 0, x)), [0x7110541cbd8ee6d7, 0x373c4f3550dcb2fa, 0x03622e8c4004a2a7, 0]);
    }
    #[test] fn fdivmod_matches_i128() {
        let ref_fdivmod = |x: i64, y: i64| -> (u64, u64) {
            let (x, y) = (x as i128, y as i128);
            let q = x / y - if x % y != 0 && (x < 0) != (y < 0) { 1 } else { 0 };
            (q as i64 as u64, (x - y * q) as i64 as u64)
        };
        let xs = [0, 1, -1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 100, -100, i64::MAX, i64::MIN, i64::MIN + 1, i64::MAX - 1];
        let ys = [1, -1, 2, -2, 3, -3, 5, -5, 7, -7, i64::MAX, i64::MIN, i64::MIN + 1, i64::MAX - 1];
        for &x in &xs {
            for &y in &ys {
                assert_eq!(fdivmod(x, y), ref_fdivmod(x, y), "fdivmod({x}, {y})");
            }
        }
        // Compare the prepared chain across all sign combinations, exact multiples, and random full-width words.
        let mut state = 0x9e3779b97f4a7c15u64;
        let mut word = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as i64
        };
        for y in ys.into_iter().chain((-512..=512).filter(|&y| y != 0)).chain((0..512).map(|_| word() | 1)).collect::<Vec<_>>() {
            let words: Vec<u64> = xs.into_iter().chain((0..64).map(|_| word()))
                .chain([y, -1, 1, y.wrapping_sub(1), y.wrapping_add(1)]).map(|x| x as u64).collect();
            for op in [47, 48] {
                let steps = [(op, y as u64)];
                let mut got = words.clone();
                chain(&steps, &ChainDivisor::prepare(&steps), &mut got);
                assert!(got.into_iter().zip(words.iter().copied()).all(|(a, x)| {
                    let (q, r) = ref_fdivmod(x as i64, y);
                    a == if op == 47 { q } else { r }
                }), "prepared division chain op {op}, divisor {y}");
            }
        }
        assert_eq!(fdivmod(i64::MIN, -1), (i64::MIN as u64, 0));
        assert_eq!(fdivmod(i64::MIN, 1), (i64::MIN as u64, 0));
        for n in [0usize, 1, 1000, 1024, 2500] {
            let a: Vec<u64> = (0..n as u64).map(|i| match i % 97 { 5 => i64::MIN as u64, 11 => i.wrapping_mul(1_000_003), _ => ((i as i64 % 29) - 14) as u64 }).collect();
            let b: Vec<u64> = (0..n as u64).map(|i| { let d = [1i64, -1, 3, -3, 7, -7, i64::MIN][(i as usize) % 7]; if i % 97 == 5 { d.wrapping_neg() as u64 } else { d as u64 } }).collect();
            let seg: Vec<u64> = (0..n as u64).map(|i| (i % 3 == 0) as u64).collect();
            let es = [(enc_for(&a, 8), a), (enc_for(&b, 8), b)];
            for op in [3u8, 4] {
                check(op, 6, 6, n, &seg, &es);
            }
        }
    }
    #[test] fn kscan_seg_boundaries() {
        for n in [0usize, 1, 1000, 1024, 2500] {
            let x = column(n, 3);
            let y = column(n, 5);
            let es = [(enc_for(&x, 8), x.clone()), (enc_for(&y, 8), y.clone())];
            let mut at_1024 = vec![0u64; n];
            if n > 1024 { at_1024[1024] = 1; }
            let mut at_1023 = vec![0u64; n];
            if n > 1023 { at_1023[1023] = 1; }
            let mut at_last = vec![0u64; n];
            if n > 0 { at_last[n - 1] = 1; }
            let mut blk_const_mixed = vec![0u64; n];
            for (i, v) in blk_const_mixed.iter_mut().enumerate() { *v = if (i >> 10) == 1 { 1 } else if i % 13 == 0 { 1 } else { 0 }; }
            for seg in [&vec![0u64; n], &vec![1u64; n], &at_1024, &at_1023, &at_last, &blk_const_mixed] {
                check(0, 6, 6, n, seg, &es);
                check(18, 6, 6, n, seg, &es[..1]);
                // null-flagged `foR` seg: kscan reads a null as its block's base, the least value less one, whose low bit is 1
                // where the block has a 0 and 0 where its values are all 1
                let nf = (0..n).map(|i| (i % 5 == 4) as u64).collect::<Vec<_>>();
                let vals: Vec<u64> = seg.iter().zip(&nf).map(|(&s, &f)| if f != 0 { 0 } else { s }).collect();
                let sg_nul = Sink::new(n, 8).expect("test").enc().write_nul(&Blocks::dense(&bytes(&vals, 8), 8), false, &nul_map(&nf)).expect("test").expect("test");
                let eff_seg: Vec<u64> = seg.chunks(crate::BLK).zip(nf.chunks(crate::BLK)).flat_map(|(s, f)| {
                    let zero = s.iter().zip(f).any(|(&s, &f)| f == 0 && s & 1 == 0);
                    let some = f.contains(&0);
                    let null = (f.contains(&1) && some && zero) as u64;
                    s.iter().zip(f).map(move |(&s, &f)| if f != 0 { null } else { s })
                }).collect();
                for rev in [false, true] {
                    check1(0, rev, 6, 6, n, &eff_seg, Some(&sg_nul), &es, &[], &[]);
                }
            }
        }
    }
    #[test] fn kscan_writes_constant_blocks_from_metadata() {
        use crate::enc::KONST;
        use core::sync::atomic::Ordering::Relaxed;
        for n in [1usize, 1000, 1024, 2500] {
            // column with values mostly in 100..200 and outliers at 100000
            let pat: Vec<u64> = (0..n as u64).map(|i| if i % 97 == 5 { 100_000 } else { 100 + (i * 7) % 100 }).collect();
            let ep = enc_for(&pat, 8);
            // constant k below min (50), at min (100), at max (100000), above max (200000)
            for kv in [50u64, 100, 100_000, 200_000] {
                let kc = vec![kv; n];
                let ek = enc_for(&kc, 8);
                let es = [(ek, kc.clone()), (ep.borrow().to_owned(), pat.clone())];
                let before = KONST.load(Relaxed);
                for op in [9u8, 10, 11, 12, 13, 14] {
                    check(op, 6, QT_BOOLEAN, n, &vec![1u64; n], &es);
                    check(op, 6, 6, n, &vec![1u64; n], &es);
                }
                assert!(KONST.load(Relaxed) > before, "n {n} kv {kv}: compare constant block did not fire");
            }
            // constant block equal to k under EQ
            let c100 = vec![100u64; n];
            let e100 = enc_for(&c100, 8);
            let before = KONST.load(Relaxed);
            check(9, 6, QT_BOOLEAN, n, &vec![1u64; n], &[(e100.borrow().to_owned(), c100.clone()), (e100, c100.clone())]);
            assert!(KONST.load(Relaxed) > before);
            // no-segment-start fill-forward and constant i64::MIN carry
            let seg0 = vec![0u64; n];
            let imin = vec![i64::MIN as u64; n];
            let zeros = vec![0u64; n];
            let before = KONST.load(Relaxed);
            check(18, 6, 6, n, &seg0, &[(enc_for(&imin, 8), imin.clone())]);
            check(0, 6, 6, n, &seg0, &[(enc_for(&imin, 8), imin), (enc_for(&zeros, 8), zeros.clone())]);
            // no-segment-start with rare `pre = [(eq, 999_999)]` under `.add`: `col_konst` settles block to 0
            check1(0, false, 6, 6, n, &seg0, None, &[(enc_for(&zeros, 8), zeros), (ep, pat)], &[(9, 999_999)], &[(0, 5)]);
            assert!(KONST.load(Relaxed) > before);
        }
    }

    /// The positions (`Enc.pos`) as an operand: against themselves every compare and `-` is one word a block (`Col::run`,
    /// one slope), against a constant a compare settles each block the constant does not cut (`Col::ends`); every shape
    /// and chain against the row model, so a block the metadata do not settle is folded row by row.
    #[test] fn kscan_answers_positions_from_metadata() {
        use crate::enc::KONST;
        use core::sync::atomic::Ordering::Relaxed;
        for n in [1usize, 1000, 1024, 2500, 3 * BLK + 7] {
            let p = || (crate::lean::boxed(tag::POS as usize), (0..n as u64).collect::<Vec<u64>>());
            let k = vec![1500u64; n];
            for op in [1u8, 9, 10, 11, 12, 13, 14] {
                for t in [4u8, QT_BOOLEAN] {
                    let before = KONST.load(Relaxed);
                    check1(op, false, 4, t, n, &vec![1u64; n], None, &[p(), p()], &[], &[]);
                    assert!(KONST.load(Relaxed) > before, "n {n} op {op} t {t}: the positions against themselves were folded");
                    check(op, 4, t, n, &vec![1u64; n], &[p(), p()]);
                    check(op, 4, t, n, &vec![1u64; n], &[p(), (enc_for(&k, 8), k.clone())]);
                    check(op, 4, t, n, &vec![1u64; n], &[(enc_for(&k, 8), k.clone()), p()]);
                }
            }
        }
    }

    /// A step-3 answer (`3·x`, `kscanStep`) read back by each reader against the row model: the compare kernel
    /// (`cmp_blk` → `mask_blk` on the residuals), a compare `pre` whose block counts `summary` takes from `mask_blk`, and a
    /// running sum whose carry is the block sums; thresholds on and off the step's lattice, negative words.
    #[test] fn kscan_reads_a_stepped_answer() {
        use core::sync::atomic::Ordering::Relaxed;
        for n in [5usize, BLK + 3, 3 * BLK] {
            let x: Vec<u64> = (0..n as u64).map(|i| (i * 37 % 1001).wrapping_sub(500)).collect();
            let ex = enc_for(&x, 8);
            let (e3, _) = kscan(18, false, 6, 6, n, None, &[(n, ex.borrow())], &[(2, 3)], &[], false, false).expect("kscan mul 3");
            assert_eq!(crate::coc::Meta::new(e3.borrow().field(0).bytes(), n).ok().expect("step-3 metadata").step, 3, "n {n}");
            let y: Vec<u64> = x.iter().map(|v| v.wrapping_mul(3)).collect();
            let (ones, seg0) = (vec![1u64; n], vec![0u64; n]);
            for v in [-1500i64, -3, -2, 0, 1, 3, 299, 300, 1500] {
                let k = vec![v as u64; n];
                for op in 9u8..=14 {
                    check(op, 6, QT_BOOLEAN, n, &ones, &[(enc_for(&k, 8), k.clone()), (e3.borrow().to_owned(), y.clone())]);
                    check(op, 6, QT_BOOLEAN, n, &ones, &[(e3.borrow().to_owned(), y.clone()), (enc_for(&k, 8), k.clone())]);
                    let before = PRE_SUMMARY.load(Relaxed);
                    let z = vec![0u64; n];
                    check1(0, false, 6, 6, n, &seg0, Some(&enc_bits(&seg0)), &[(enc_for(&z, 8), z), (e3.borrow().to_owned(), y.clone())], &[(op, v as u64)], &[]);
                    assert!(n < 2 * BLK || PRE_SUMMARY.load(Relaxed) > before, "n {n} op {op} v {v}: no block count from mask_blk");
                }
            }
            check(0, 6, 6, n, &seg0, &[(enc_for(&vec![0u64; n], 8), vec![0u64; n]), (e3.borrow().to_owned(), y.clone())]);
            check(0, 6, 6, n, &ones, &[(e3.borrow().to_owned(), y.clone()), (e3.borrow().to_owned(), y)]);
        }
    }
    #[test] fn kscan_writes_compare_blocks_from_bitmap() {
        use crate::enc::BITS;
        use core::sync::atomic::Ordering::Relaxed;
        for n in [0usize, 1, 1000, 1024, 2500] {
            // source with mixed values across 0..2000 plus outliers
            let pat: Vec<u64> = (0..n as u64).map(|i| if i % 97 == 5 { 100_000 } else { (i * 13) % 2000 }).collect();
            let ep = enc_for(&pat, 8);
            // sparse (<=12 matches per block), threshold (12 and 13), dense (~50% matches), tie (pc = nb/2)
            let mut sparse_vec = vec![0u64; n];
            for i in (0..n).step_by(100) { sparse_vec[i] = 5; }
            let mut thresh12 = vec![0u64; n];
            for i in 0..n.min(12) { thresh12[i] = 5; }
            let mut thresh13 = vec![0u64; n];
            for i in 0..n.min(13) { thresh13[i] = 5; }
            let mut tie = vec![0u64; n];
            for (i, v) in tie.iter_mut().enumerate() { if i % 2 == 0 { *v = 5; } }
            for (label, data) in [("pat", &pat), ("sparse", &sparse_vec), ("t12", &thresh12), ("t13", &thresh13), ("tie", &tie)] {
                let kc = vec![5u64; n];
                let ed = if label == "pat" { ep.borrow().to_owned() } else { enc_for(data, 8) };
                let ek = enc_for(&kc, 8);
                let es = [(ek, kc), (ed, data.clone())];
                let before = BITS.load(Relaxed);
                for op in [9u8, 10, 11, 12, 13, 14] {
                    for rev in [false, true] {
                        for t in [QT_BOOLEAN, 6] {
                            check1(op, rev, 6, t, n, &vec![1u64; n], None, &es, &[], &[]);
                        }
                    }
                }
                if n > 1 && (label != "pat" || n >= 10) {
                    assert!(BITS.load(Relaxed) > before, "n {n} label {label}: bitmap path did not fire");
                }
            }
        }
    }
    #[test] fn kscan_shifts_blocks() {
        use crate::enc::MOVED;
        use core::sync::atomic::Ordering::Relaxed;
        for n in [0usize, 1, 1000, 1024, 2500] {
            let pat: Vec<u64> = (0..n as u64).map(|i| if i % 97 == 5 { 1_000_000_000 } else { 1000 + (i * 17) % 500 }).collect();
            let ep = enc_for(&pat, 8);
            let seg1 = vec![1u64; n];
            let c5 = vec![5u64; n];
            let e5 = enc_for(&c5, 8);
            // `.add` on either side, `.sub` on right (`x - 5`), `pre`/`post` `(.add, k)`
            let before = MOVED.load(Relaxed);
            for (op, es, pre, post) in [
                (0u8, [(e5.borrow().to_owned(), c5.clone()), (ep.borrow().to_owned(), pat.clone())].as_slice(), &[][..], &[][..]),
                (0u8, [(ep.borrow().to_owned(), pat.clone()), (e5.borrow().to_owned(), c5.clone())].as_slice(), &[], &[]),
                (1u8, [(ep.borrow().to_owned(), pat.clone()), (e5.borrow().to_owned(), c5.clone())].as_slice(), &[], &[]),
                (0u8, [(e5.borrow().to_owned(), c5.clone()), (ep.borrow().to_owned(), pat.clone())].as_slice(), &[(0, 3)], &[(0, (-7i64) as u64)]),
            ] {
                for rev in [false, true] {
                    check1(op, rev, 6, 6, n, &seg1, None, es, pre, post);
                }
            }
            // 1-column `es = [pat]` with `post = [(.add, -1)]`
            for rev in [false, true] {
                check1(18, rev, 6, 6, n, &seg1, None, &[(ep.borrow().to_owned(), pat.clone())], &[], &[(0, (-1i64) as u64)]);
                // `(.sub, k)` in pre/post and left-side `.sub` (`5 - x`) must NOT shift and must match rows
                check1(1, rev, 6, 6, n, &seg1, None, &[(e5.borrow().to_owned(), c5.clone()), (ep.borrow().to_owned(), pat.clone())], &[], &[]);
                check1(18, rev, 6, 6, n, &seg1, None, &[(ep.borrow().to_owned(), pat.clone())], &[(1, 10)], &[]);
                check1(18, rev, 6, 6, n, &seg1, None, &[(ep.borrow().to_owned(), pat.clone())], &[], &[(1, 10)]);
            }
            if n > 1 { assert!(MOVED.load(Relaxed) > before, "n {n}: shift did not move blocks"); }
            // edge cases: overflow (`maxv + c`), `base == i64::MIN`, `base + c == i64::MIN`, partial-column constant, 4-byte source
            let edge: Vec<u64> = (0..n as u64).map(|i| match i {
                0 => i64::MAX as u64,
                1 if n > 1024 => 10,
                1024 => (i64::MIN + 5) as u64,
                _ => (i * 13 % 100) + 10,
            }).collect();
            let e_edge = enc_for(&edge, 8);
            let neg5 = vec![(-5i64) as u64; n];
            let eneg5 = enc_for(&neg5, 8);
            let half: Vec<u64> = (0..n).map(|i| if (i >> 10) % 2 == 0 { 5 } else { pat[i] }).collect();
            let ehalf = enc_for(&half, 8);
            for rev in [false, true] {
                check1(0, rev, 6, 6, n, &seg1, None, &[(e_edge.borrow().to_owned(), edge.clone()), (e5.borrow().to_owned(), c5.clone())], &[], &[]);
                check1(0, rev, 6, 6, n, &seg1, None, &[(e_edge.borrow().to_owned(), edge.clone()), (eneg5.borrow().to_owned(), neg5.clone())], &[], &[]);
                check1(0, rev, 6, 6, n, &seg1, None, &[(ehalf.borrow().to_owned(), half.clone()), (ep.borrow().to_owned(), pat.clone())], &[], &[]);
            }
            let minv: Vec<u64> = (0..n as u64).map(|i| if i == 0 { i64::MIN as u64 } else { 10 + (i % 50) }).collect();
            check1(0, false, 6, 6, n, &seg1, None, &[(enc_for(&minv, 8), minv), (e5.borrow().to_owned(), c5.clone())], &[], &[]);
            // 4-byte source (must not shift, must match rows)
            let w4: Vec<u64> = (0..n as u64).map(|i| (i * 13) & 0xffff_ffff).collect();
            check1(0, false, 5, 6, n, &seg1, None, &[(enc_for(&w4, 4), w4), (e5, c5)], &[], &[]);
        }
    }
    // the f64 quotient of words below 2^51 against the reciprocal one, at every divisor sign and size and both modes
    #[test] fn chain_divisor_small_words_match() {
        let ws: Vec<u64> = (0..4000u64).map(|i| match i % 4 { 0 => i, 1 => (1 << 51) - 1 - i, 2 => i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 13, _ => (i * 7919) % 1000 }).collect();
        for d in [1i64, -1, 2, -2, 3, 7, -7, 10, 1000, 1 << 26, (1 << 51) - 1, 1 << 51, 1 << 52, -(1 << 60), i64::MAX, i64::MIN] {
            let cd = &ChainDivisor::prepare(&[(48, d as u64)])[0];
            let (mut a, mut b, mut q, mut p) = (ws.clone(), ws.clone(), ws.clone(), ws.clone());
            cd.map::<true, true>(&mut a); cd.map::<true, false>(&mut b);
            cd.map::<false, true>(&mut q); cd.map::<false, false>(&mut p);
            assert_eq!(a, b, "rmod {d}"); assert_eq!(q, p, "rdiv {d}");
            assert_eq!(b, chained(&[(48, d as u64)], &ws), "rmod {d} model");
        }
    }
    #[test] fn kscan_summary_counts_predicate_blocks() {
        use core::sync::atomic::Ordering::Relaxed;
        for n in [0usize, 1, 1000, 1024, 2500] {
            let pat: Vec<u64> = (0..n as u64).map(|i| if i % 97 == 5 { 100_000 } else { 100 + (i * 7) % 100 }).collect();
            let pat2: Vec<u64> = (0..n as u64).map(|i| if i % 53 == 1 { 100_000 } else { 100 + (i * 11) % 100 }).collect();
            let zeros = vec![0u64; n];
            let seg0 = vec![0u64; n];
            let seg_mix: Vec<u64> = (0..n as u64).map(|i| (i == 2048) as u64).collect();
            let (ep, ep2, ez) = (enc_for(&pat, 8), enc_for(&pat2, 8), enc_for(&zeros, 8));
            let (sg0, sg_mix) = (enc_bits(&seg0), enc_bits(&seg_mix));
            for kv in [50u64, 100, 150, 100_000, 200_000] {
                let before = PRE_SUMMARY.load(Relaxed);
                for cmp in 9u8..=14 {
                    for rev in [false, true] {
                        for (seg, sg) in [(&seg0, &sg0), (&seg_mix, &sg_mix)] {
                            check1(0, rev, 6, 6, n, seg, Some(sg), &[(ez.borrow().to_owned(), zeros.clone()), (ep.borrow().to_owned(), pat.clone())], &[(cmp, kv)], &[]);
                            check1(1, rev, 6, 6, n, seg, Some(sg), &[(ez.borrow().to_owned(), zeros.clone()), (ep.borrow().to_owned(), pat.clone())], &[(cmp, kv)], &[]);
                            check1(0, rev, 6, 6, n, seg, Some(sg), &[(ez.borrow().to_owned(), zeros.clone()), (ep.borrow().to_owned(), pat.clone()), (ep2.borrow().to_owned(), pat2.clone())], &[(cmp, kv)], &[]);
                        }
                    }
                }
                if n > 1024 {
                    assert!(PRE_SUMMARY.load(Relaxed) > before, "n {n} kv {kv}: PRE_SUMMARY did not fire");
                }
            }
            // a 2-step pre is not P8's: only its constant blocks are summarised, the others folded by rows
            for rev in [false, true] {
                check1(0, rev, 6, 6, n, &seg0, Some(&sg0), &[(ez.borrow().to_owned(), zeros.clone()), (ep.borrow().to_owned(), pat.clone())], &[(9, 100), (17, 0)], &[]);
            }
        }
    }
    // the shared-pack path builds its metadata outside `Sink`: a source block holding the word goes back to the `Sink`
    #[test] fn kscan_no_min_refuses_a_shared_block() {
        use core::sync::atomic::Ordering::Relaxed;
        let n = 2 * BLK;
        let mut v: Vec<u64> = (0..n as u64).map(|i| 10 + i % 50).collect();
        v[BLK + 9] = i64::MIN as u64;
        let e = enc_for(&v, 8);
        let es = [(n, e.borrow())];
        let before = SHARED.load(Relaxed);
        kscan(18, false, 6, 6, n, None, &es, &[], &[], false, false).expect("kscan share");
        assert!(SHARED.load(Relaxed) > before, "the unchecked scan did not share the pack");
        assert_eq!(kscan(18, false, 6, 6, n, None, &es, &[], &[], false, true).map(|_| ()),
                   Err(format!("kscan: row {} holds the word 2^63, which a nullable column reads as null", BLK + 9)));
    }
    // `coc::no_min` answers true on a column whose blocks hold no 2^63, false where a block's range reaches it
    #[test] fn no_min_reads_block_metadata() {
        let n = 3 * BLK;
        let mut v: Vec<u64> = (0..n as u64).map(|i| 10 + i % 50).collect();
        assert!(crate::coc::no_min(&parts(&enc_for(&v, 8))[0], n));
        v[BLK + 9] = i64::MIN as u64;
        assert!(!crate::coc::no_min(&parts(&enc_for(&v, 8))[0], n));
    }
    // `cargo test --release -- --ignored no_min_cost --nocapture`: the metadata test against the `kscan .min` pass it
    // replaced, 50M rows of a smooth column, hot
    #[test] #[ignore] fn no_min_cost() {
        let n = 50_000_000usize;
        let v: Vec<u64> = (0..n as u64).map(|i| (i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 44) + 1000).collect();
        let e = enc_for(&v, 8);
        let m = parts(&e)[0].clone();
        let es = [(n, e.borrow())]; let z = enc_for(&vec![0u64; n], 8);
        let t = |f: &dyn Fn()| { let mut a: Vec<f64> = (0..7).map(|_| { let t0 = std::time::Instant::now(); f(); t0.elapsed().as_secs_f64() * 1e3 }).collect(); a.sort_by(|x, y| x.total_cmp(y)); a[3] };
        let old = t(&|| { kscan(18, false, 6, 6, n, Some(z.borrow()), &es, &[], &[], true, true).expect("old pass"); });
        let new = t(&|| { assert!(crate::coc::no_min(&m, n)); });
        println!("no_min_cost n={n}: kscan .min pass {old:.3} ms, metadata test {new:.4} ms");
    }
    // the source operand is the column's, not a block's: one block where it is constant too (both operands constant
    // there, either could be the source of that block) leaves its pack shared, on either side of the op
    #[test] fn kscan_shares_pack_past_a_constant_block() {
        let n = 3500usize;
        for at in 0..4 {
            let v: Vec<u64> = (0..n).map(|i| if i >> 10 == at { 1200 } else { 1000 + (i as u64 * 17) % 500 }).collect();
            let (ev, c1) = (enc_for(&v, 8), vec![1u64; n]);
            let ec = enc_for(&c1, 8);
            let (col, one) = ((ev.borrow().to_owned(), v.clone()), (ec.borrow().to_owned(), c1.clone()));
            let seed_first = [col, one];
            let [col, one] = &seed_first;
            let x_first = [(one.0.borrow().to_owned(), one.1.clone()), (col.0.borrow().to_owned(), col.1.clone())];
            // `1 + v`, `v + 1`, `v - 1`
            for (op, es) in [(0u8, &x_first), (0, &seed_first), (1, &seed_first)] {
                for rev in [false, true] {
                    let bs: Vec<(usize, B)> = es.iter().map(|e| (n, e.0.borrow())).collect();
                    let got = kscan(op, rev, 6, 6, n, None, &bs, &[], &[], false, false).expect("kscan share").0;
                    assert_eq!(got.borrow().field(1).bytes().as_ptr(), ev.borrow().field(1).bytes().as_ptr(), "block {at} op {op} rev {rev}: pack was not shared");
                    check1(op, rev, 6, 6, n, &vec![1u64; n], None, es, &[], &[]);
                }
            }
        }
    }
    // the other operand one word per block, not one for the column: the hull is no point, so block by block, still shared
    #[test] fn kscan_shares_pack_on_a_blockwise_constant() {
        let n = 3500usize;
        let v: Vec<u64> = (0..n as u64).map(|i| 1000 + (i * 17) % 500).collect();
        let k: Vec<u64> = (0..n as u64).map(|i| 1 + (i >> 10)).collect();
        let (ev, ek) = (enc_for(&v, 8), enc_for(&k, 8));
        let es = [(ev.borrow().to_owned(), v), (ek.borrow().to_owned(), k)];
        for op in [0u8, 1] {
            let bs: Vec<(usize, B)> = es.iter().map(|e| (n, e.0.borrow())).collect();
            let got = kscan(op, false, 6, 6, n, None, &bs, &[], &[], false, false).expect("kscan share").0;
            assert_eq!(got.borrow().field(1).bytes().as_ptr(), ev.borrow().field(1).bytes().as_ptr(), "op {op}: pack was not shared");
            check1(op, false, 6, 6, n, &vec![1u64; n], None, &es, &[], &[]);
        }
    }
    #[test] fn kscan_shares_pack_on_shift() {
        use core::sync::atomic::Ordering::Relaxed;
        for n in [1usize, 1000, 1024, 2500] {
            let v: Vec<u64> = (0..n as u64).map(|i| 1000 + (i * 17) % 500).collect();
            let ev = enc_for(&v, 8);
            let c1 = vec![1u64; n];
            let ec1 = enc_for(&c1, 8);
            let c5 = vec![5u64; n];
            let ec5 = enc_for(&c5, 8);
            let seg1 = vec![1u64; n];
            for rev in [false, true] {
                // `v + 1`, `v - 5`, `v + 0`, `post = [(.add, 7)]`, `pre = [(.add, 3)]`: all share `ev`'s pack pointer
                for (op, es, pre, post) in [
                    (0u8, [(ev.borrow().to_owned(), v.clone()), (ec1.borrow().to_owned(), c1.clone())].as_slice(), &[][..], &[][..]),
                    (1u8, [(ev.borrow().to_owned(), v.clone()), (ec5.borrow().to_owned(), c5.clone())].as_slice(), &[], &[]),
                    (18u8, [(ev.borrow().to_owned(), v.clone())].as_slice(), &[(0, 3)], &[(0, 7)]),
                ] {
                    let before = SHARED.load(Relaxed);
                    let bs: Vec<(usize, B)> = es.iter().map(|e| (e.1.len(), e.0.borrow())).collect();
                    let (got, fin) = kscan(op, rev, 6, 6, n, None, &bs, pre, post, false, false).expect("kscan share");
                    assert!(SHARED.load(Relaxed) > before, "n {n} op {op} rev {rev}: pack was not shared");
                    let got_ptr = got.borrow().field(1).bytes().as_ptr();
                    let matches_src = got_ptr == ev.borrow().field(1).bytes().as_ptr()
                        || (n == 1 && es.len() > 1 && got_ptr == es[1].0.borrow().field(1).bytes().as_ptr());
                    assert!(matches_src, "n {n} op {op} rev {rev}: shared pack pointer mismatch");
                    drop((got, fin));
                    check1(op, rev, 6, 6, n, &seg1, None, es, pre, post);
                }
            }
            // negative cases: must NOT share, must still match rows
            let pat: Vec<u64> = (0..n as u64).map(|i| if i % 97 == 5 { 1_000_000_000 } else { 1000 + (i * 17) % 500 }).collect();
            let epat = enc_for(&pat, 8);
            let ovf: Vec<u64> = (0..n as u64).map(|i| if i == 0 { i64::MAX as u64 } else { 10 + (i % 50) }).collect();
            let eovf = enc_for(&ovf, 8);
            let imin: Vec<u64> = (0..n as u64).map(|i| if i == 0 { i64::MIN as u64 } else { 10 + (i % 50) }).collect();
            let emin = enc_for(&imin, 8);
            let seg_mix: Vec<u64> = (0..n as u64).map(|i| (i % 2 == 0) as u64).collect();
            let sg_mix = enc_bits(&seg_mix);
            let assert_not_shared = |t: u8, g: Option<&O>, es: &[(O, Vec<u64>)], post: &[(u8, u64)]| {
                let bs: Vec<(usize, B)> = es.iter().map(|e| (e.1.len(), e.0.borrow())).collect();
                let (got, _) = kscan(if es.len() == 1 { 18 } else { 0 }, false, 6, t, n, g.map(|g| g.borrow()), &bs, &[], post, false, false).expect("kscan neg");
                let gp = got.borrow().field(1).bytes().as_ptr();
                for (e, _) in es {
                    assert_ne!(gp, e.borrow().field(1).bytes().as_ptr(), "n {n} t {t}: negative case unexpectedly shared pack");
                }
            };
            if n >= 10 {
                // outliers only widen the block and sharing is not asserted: only the rows are checked
                let es = [(epat.borrow().to_owned(), pat.clone()), (ec1.borrow().to_owned(), c1.clone())];
                check1(0, false, 6, 6, n, &seg1, None, &es, &[], &[]);
            }
            {
                let es = [(eovf, ovf), (ec1.borrow().to_owned(), c1.clone())];
                assert_not_shared(6, None, &es, &[]);
                check1(0, false, 6, 6, n, &seg1, None, &es, &[], &[]);
            }
            {
                // a block holding `i64::MIN` shifts like any other (`bsum` counts every row): only the rows are checked
                let es = [(emin.borrow().to_owned(), imin.clone())];
                check1(18, false, 6, 6, n, &seg1, None, &es, &[], &[(0, 1)]);
            }
            if n > 1 {
                let es = [(emin, imin), (ec1.borrow().to_owned(), c1.clone())];
                check1(0, false, 6, 6, n, &seg1, None, &es, &[], &[]);
            }
            {
                let es = [(ev.borrow().to_owned(), v.clone()), (ec1.borrow().to_owned(), c1.clone())];
                assert_not_shared(QT_BOOLEAN, None, &es, &[]);
                check1(0, false, 6, QT_BOOLEAN, n, &seg1, None, &es, &[], &[]);
            }
            if n > 1 {
                let es = [(ev.borrow().to_owned(), v.clone()), (ec1.borrow().to_owned(), c1.clone())];
                assert_not_shared(6, Some(&sg_mix), &es, &[]);
                check1(0, false, 6, 6, n, &seg_mix, Some(&sg_mix), &es, &[], &[]);
            }
        }
        // n = 0 must not share
        let e0 = enc_for(&[], 8);
        let (got0, _) = kscan(0, false, 6, 6, 0, None, &[(0, e0.borrow()), (0, e0.borrow())], &[], &[], false, false).expect("kscan n=0");
        assert_ne!(got0.borrow().field(1).bytes().as_ptr(), e0.borrow().field(1).bytes().as_ptr());
        check1(0, false, 6, 6, 0, &[], None, &[(e0.borrow().to_owned(), vec![]), (e0, vec![])], &[], &[]);
    }
}

