#![forbid(unsafe_code)]
//! Column (a), structural.rs: bit helpers and the encoded-column readers (A34), the encoder sources of reverse,
//! cycle, shift and concat (A35), concat of encoded columns (A36), gathers (A37–A38), cycles, concats and
//! enumerations (A39), the symbol dictionary table (A40), dictionary concat (A41a), `til` and `scatter` (A41b).
//! The `qlean_structural_*` entries and the `sd_*` dictionary cache (which holds `lean_object`s) stay C (§1).
//! An encoder source (`coc_fill`, `coc_hint`, `coc_ints`, coc.rs) is a Rust fn here over views; its C
//! callback keeps a one-line body that unpacks its `ctx` and calls the `qrs_*` shim.

use crate::blocks::Blocks;
use crate::coc::Coc;

// ---- A34: structural.rs ----








// ---- A36: structural.rs (the rest of the concat entries is Lean glue) ----



// ---- A37: structural.rs ----
/// `(T)v` of structural.rs's kernels: the low `W` bytes of `v`, zero-extended past 8.
pub fn word<const W: usize>(v: u64) -> [u8; W] { let b = v.to_le_bytes(); core::array::from_fn(|k| if k < 8 { b[k] } else { 0 }) }
/// structural.rs `GATHER_AHEAD`: how far ahead of the index being read the source is prefetched.
pub const GATHER_AHEAD: usize = 16;
/// structural.rs `qlean_structural_all_below`: every index, read unsigned, is below `n`.
pub fn all_below(n: usize, idx: &[i64]) -> bool { idx.is_empty() || idx.iter().fold(0u64, |m, &x| m.max(x as u64)) < n as u64 }
// One unsigned compare rejects all three of q's misses (past the end, negative, `0N` = 2^63 unsigned), as `get` does.
// One width for the whole column makes the pack a flat array of residuals, so `u * width / 8` is the address and the
// block structure cancels out of it: one scaled index plus the block's base, which stays in L1.
pub fn flat<const W: usize>(c: &Coc, sw: u8, f: [u8; W], ix: &[i64], o: &mut [u8], rd: impl Fn(usize) -> u64) {
    let sn = c.meta.n as u64;
    for (j, (d, &i)) in o.as_chunks_mut::<W>().0.iter_mut().zip(ix).enumerate() {
        // `coc_prefetch`'s reason at the flat address; a wild one is skipped, where C's is a hint that never faults
        if let Some(&a) = ix.get(j + GATHER_AHEAD) {
            if let Some(r) = c.pack.get(((a as u64).wrapping_mul(sw as u64) >> 3) as usize) { crate::simd::prefetch(r) }
        }
        let u = i as u64;
        *d = if u < sn { word(rd(u as usize)) } else { f };
    }
}
// A column whose blocks disagree has no flat form: a run of indices in one block that
// is an eighth of a block long decodes the block once into the scratch (on the source's own grid, whatever its `lg`;
// never zeroed, so a gather of short runs pays nothing for it), a shorter one is read through `get`.
pub fn runs<const W: usize>(c: &Coc, f: [u8; W], ix: &[i64], o: &mut [u8]) {
    let (sn, lg, k) = (c.meta.n, c.meta.lg, c.meta.blk() / 8);
    let mut buf = crate::pod::Scr::<u64>::new();
    let d = o.as_chunks_mut::<W>().0;
    let one = |r: usize| {
        if let Some(&a) = ix.get(r + GATHER_AHEAD) { c.prefetch(a as usize) }
        let u = ix[r] as u64;
        if u < sn as u64 { word(c.get(u as usize) as u64) } else { f }
    };
    let mut j = 0;
    while j < ix.len() {
        // a run of `blk/8` rows has its `blk/8`-th row in its block: while that row is elsewhere the run at `j` is shorter, and
        // the row is read alone. This exit is rare where runs are short, so no branch depends on where a short run ends.
        while let Some(&x) = ix.get(j + k - 1) {
            if (ix[j] ^ x) as u64 >> lg == 0 { break }
            d[j] = one(j);
            j += 1;
        }
        if j == ix.len() { break }
        let u0 = ix[j] as u64;
        if u0 >= sn as u64 { d[j] = f; j += 1; continue }
        let (b, blo) = (u0 as usize >> lg, u0 as usize >> lg << lg);
        let mut e = j + 1;
        while e < ix.len() && ix[e] as u64 >> lg == b as u64 { e += 1 }
        if e - j < k {
            for r in j..e { d[r] = one(r) }
        } else {
            let s = Blocks::new(crate::blocks::Src::For(*c), sn);
            let bb = s.load_w(b, s.span(b).1, W, crate::pod::bytes_mut(buf.uninit(c.meta.blk() * W.div_ceil(8))));
            for r in j..e {
                let u = ix[r] as u64;
                d[r] = if u < sn as u64 { bb[(u as usize - blo) * W..][..W].try_into().unwrap() } else { f };
            }
        }
        j = e;
    }
}
// One slice of `gather_enc`: `sw` is the source's one width, decided by the entry once rather than per slice.
pub fn enc_w<const W: usize>(c: &Coc, sw: u8, fill: u64, ix: &[i64], o: &mut [u8]) {
    let f = word::<W>(fill);
    // the block of `u` on the source's own grid: a column of any `lg` the layout admits
    let (sb, sp, lg) = (c.meta.base, c.pack, c.meta.lg);
    let (step, base) = (c.meta.step, |u: usize| sb[u >> lg] as u64);
    let dec = |u: usize, r: u64| base(u).wrapping_add(step.wrapping_mul(r));
    let at = |k: usize, n: usize| &sp[k..k + n];
    match sw {
        0 => flat(c, sw, f, ix, o, base),
        1 => flat(c, sw, f, ix, o, |u| dec(u, (sp[u >> 3] >> (u & 7) & 1) as u64)),
        2 => flat(c, sw, f, ix, o, |u| dec(u, (sp[u >> 2] >> ((u & 3) * 2) & 3) as u64)),
        4 => flat(c, sw, f, ix, o, |u| dec(u, (sp[u >> 1] >> ((u & 1) * 4) & 15) as u64)),
        8 => flat(c, sw, f, ix, o, |u| dec(u, sp[u] as u64)),
        16 => flat(c, sw, f, ix, o, |u| dec(u, u16::from_ne_bytes(at(2 * u, 2).try_into().unwrap()) as u64)),
        32 => flat(c, sw, f, ix, o, |u| dec(u, u32::from_ne_bytes(at(4 * u, 4).try_into().unwrap()) as u64)),
        64 => flat(c, sw, f, ix, o, |u| dec(u, u64::from_ne_bytes(at(8 * u, 8).try_into().unwrap()))),
        // `check_enc` refused width 16 here at the entry: coc.rs `coc_load_blk_at` decodes at 8 bytes, which C misreads as a `u128`
        255 if W <= 8 => runs(c, f, ix, o),
        255 => unreachable!("an unequal-blocks gather at width {W} is refused at the entry"),
        _ => flat(c, sw, f, ix, o, |u| dec(u, crate::res::res_get_in(sp, sw, u, sp.len()))),
    }
}
pub fn enc(w: usize, c: &Coc, sw: u8, fill: u64, ix: &[i64], o: &mut [u8]) {
    match w {
        1 => enc_w::<1>(c, sw, fill, ix, o),
        2 => enc_w::<2>(c, sw, fill, ix, o),
        4 => enc_w::<4>(c, sw, fill, ix, o),
        8 => enc_w::<8>(c, sw, fill, ix, o),
        _ => enc_w::<16>(c, sw, fill, ix, o),
    }
}

// ---- A38: structural.rs ----
// One width of `expand`: `fill` is the C's `(T)fill`, its low `W` bytes (zero-extended past 8).
// A row past `s` (an unsigned compare: negative and `0N` too) is the empty symbol.
// One id gathered: a miss (an unsigned compare folds past-the-end, negative and `0N`) is `fill`.

// ---- A39: structural.rs ----


// ---- A40: structural.rs, the symbol dictionary's hash table ----

// ---- A41a: structural.rs ----

// ---- A41b: structural.rs, 3005-3030 ----





/// `f::<W, K>` for the widths and column counts that `rows_k` and `cols_k` are instantiated at; false = neither is.
#[macro_export]
macro_rules! by_wk {
    ($w:expr, $k:expr, $f:ident($($a:expr),*)) => { match ($w, $k) {
        (1, 2) => $f::<1, 2>($($a),*), (2, 2) => $f::<2, 2>($($a),*), (4, 2) => $f::<4, 2>($($a),*), (8, 2) => $f::<8, 2>($($a),*),
        (1, 3) => $f::<1, 3>($($a),*), (2, 3) => $f::<2, 3>($($a),*), (4, 3) => $f::<4, 3>($($a),*), (8, 3) => $f::<8, 3>($($a),*),
        (1, 4) => $f::<1, 4>($($a),*), (2, 4) => $f::<2, 4>($($a),*), (4, 4) => $f::<4, 4>($($a),*), (8, 4) => $f::<8, 4>($($a),*),
        _ => return false,
    } };
}













// ---- B28: structural.rs, the part of the Lean boundary that holds no object ----


// ---- K22: structural.rs `amend_index` ----
// ---- K23: structural.rs `fsc_*`, `fsx_check`: scatter into an encoded column ----
// ---- A35: structural.rs, the encoder sources ----

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{coc, testutil::enc_words};
    // The far-row test of `runs`: a row whose `blk/8`-th row is outside its block starts a run shorter than `blk/8`, so it
    // is read alone. The bytes must be those of reading every row (a row past `n`, negative or `0N` included, is the fill 0).
    #[test] fn runs_far_row_test_keeps_the_bytes() {
        let n = 5000usize;
        // blocks of unequal widths, so the column has no flat form; the last block is short
        let es: Vec<u64> = (0..n as u64).map(|i| if (i >> 10) % 2 == 0 { i } else { i * 1_000_003 }).collect();
        let [m, p] = enc_words(&es);
        let ce = coc::view(&m, &p, n).unwrap_or_else(|e| panic!("test column does not view: {e}"));
        assert_eq!(ce.one_width(), 255);
        let (blk, k) = (ce.meta.blk() as i64, ce.meta.blk() as i64 / 8);
        assert!(k >= 8 && (n as i64) % blk > k, "the last block holds a run of blk/8");
        let nn = n as i64;
        let want = |ix: &[i64]| -> Vec<u8> { ix.iter().flat_map(|&i| if (i as u64) < n as u64 { es[i as usize] } else { 0 }.to_le_bytes()).collect() };
        let mut s = 0x2545f4914f6cdd1du64;
        let mut rnd = move |m: i64| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((s >> 17) % m as u64) as i64 };
        let mut cases: Vec<(&str, Vec<i64>)> = vec![
            ("empty", vec![]), ("one row", vec![0]), ("short ix, k-1 rows", (0..k - 1).collect()),
            ("exactly k rows, ix ends at the far row", (0..k).collect()),
            ("k-1 rows then another block", (0..k - 1).chain(2 * blk..2 * blk + k).collect()),
            ("k rows then k-1 rows of another block", (blk..blk + k).chain(3 * blk..3 * blk + k - 1).collect()),
            ("k rows ending at the last row", (nn - k..nn).collect()),
            ("k-1 rows ending at the last row", (nn - k + 1..nn).collect()),
            ("far row in the block, a middle row not", { let mut v: Vec<i64> = (0..k).collect(); v[3] = 3 * blk + 5; v }),
            ("descending run of k", (0..k).rev().collect()),
        ];
        for (name, far) in [("far row n + 3 in the last block's grid", nn + 3), ("far row n + 7 * blk", nn + 7 * blk), ("far row -1", -1),
                            ("far row 0N", i64::MIN), ("far row u64::MAX", i64::MAX)] {
            cases.push((name, (nn - k + 1..nn).chain([far]).collect()));
            cases.push((name, (0..k - 1).chain([far]).collect()));
        }
        // runs of lengths around k at random blocks, ends of ix at every offset from the last run's start
        let rows: Vec<i64> = (0..400).flat_map(|_| { let (b, l) = (rnd(nn / blk), k - 2 + rnd(5)); let lo = (b * blk + rnd(blk - l)).min(nn - l); lo..lo + l }).collect();
        for cut in [0, 1, k as usize - 1, k as usize, rows.len() - 1, rows.len()] { cases.push(("random runs", rows[..rows.len() - cut].to_vec())) }
        for (name, ix) in &cases {
            let mut o = vec![0xA5u8; ix.len() * 8];
            enc(8, &ce, 255, 0, ix, &mut o);
            assert!(o == want(ix), "{name}: ix of {} rows", ix.len());
        }
    }
}
