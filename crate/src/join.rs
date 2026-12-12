#![forbid(unsafe_code)]
//! `join1` (`Kernel.kjoin1` in Rel/Kernel/Join1.lean, owner approval 2026-12-12, KJOIN1 "J"): over the concatenation of
//! `R`'s middle column (rows `[0, n)`) and `S`'s (rows `[n, N)`), the pairs of rows with one key, or `None` where two
//! `S` rows share a key. Decoded working keys are approved for this kernel by the owner 2026-12-12: each column's
//! working keys (`asc::work`) are read once into a dense array, because a hash probe reads a row at random.
//!
//! A repeat among `S`'s keys sends the caller down the general path, so it is looked for as cheaply as possible
//! before any table is built: one pass of `S`'s rows against their neighbours finds an adjacent repeat at once, and
//! where `S` is monotone (a canonical `S` is sorted) proves there is none. Only an `S` in no order is hashed with a
//! repeat test on every insert.
use alloc::{format, string::String, vec::Vec};
use core::cmp::Ordering;
use crate::asc::{self, Col};
use crate::blocks::Blocks;
use crate::ffi::Sink;
use crate::{lean, pod};

const K: u64 = 0x9E37_79B9_7F4A_7C15;

/// The keys of `N` rows: one working column alone is its own key; several are hashed to one word, a match then
/// checked column by column.
struct Keys<'a> { vs: &'a [Vec<u64>] }
impl Keys<'_> {
    #[inline(always)] fn key(&self, i: usize) -> u64 {
        match self.vs { [v] => v[i], vs => vs.iter().fold(0u64, |h, v| (h.rotate_left(23) ^ v[i]).wrapping_mul(K)) }
    }
    #[inline(always)] fn exact(&self) -> bool { self.vs.len() == 1 }
    #[inline(always)] fn eq(&self, i: usize, j: usize) -> bool { self.vs.iter().all(|v| v[i] == v[j]) }
    fn cmp(&self, i: usize, j: usize) -> Ordering { self.vs.iter().map(|v| v[i].cmp(&v[j])).find(|o| o.is_ne()).unwrap_or(Ordering::Equal) }
}

/// What one pass over rows `lo .. hi`, each against the one before, says about repeats: `Some(true)` an adjacent pair
/// is equal (a repeat), `Some(false)` the rows are strictly monotone (none), `None` neither (the hash decides).
fn neighbours(k: &Keys, lo: usize, hi: usize) -> Option<bool> {
    let (mut up, mut down) = (false, false);
    for i in lo + 1..hi {
        match k.cmp(i - 1, i) { Ordering::Equal => return Some(true), Ordering::Less => up = true, Ordering::Greater => down = true }
    }
    (!(up && down)).then_some(false)
}

/// An open-addressing table of `S` rows: slot `(key, row + 1)`, `row + 1 = 0` empty, at least twice the rows.
struct Table { bits: u32, slots: Vec<[u64; 2]> }
impl Table {
    fn new(m: usize) -> Result<Table, String> {
        let bits = (2 * m.max(1)).next_power_of_two().trailing_zeros();
        Ok(Table { bits, slots: pod::vec_of("join1", "the S rows' hash table", 1 << bits, [0u64; 2])? })
    }
    #[inline(always)] fn home(&self, key: u64) -> usize { ((key ^ key >> 29).wrapping_mul(K) >> (64 - self.bits)) as usize }
    /// Insert row `j`; false where an equal row is already in (checked only where `dup`).
    fn insert(&mut self, k: &Keys, j: usize, dup: bool) -> bool {
        let (key, mask) = (k.key(j), self.slots.len() - 1);
        let mut s = self.home(key);
        loop {
            let [x, r] = self.slots[s];
            if r == 0 { self.slots[s] = [key, j as u64 + 1]; return true }
            if dup && x == key && (k.exact() || k.eq(r as usize - 1, j)) { return false }
            s = (s + 1) & mask;
        }
    }
    /// The `S` row with row `i`'s key, plus one; 0 where none.
    #[inline(always)] fn find(&self, k: &Keys, i: usize) -> u64 {
        let (key, mask) = (k.key(i), self.slots.len() - 1);
        let mut s = self.home(key);
        loop {
            let [x, r] = self.slots[s];
            if r == 0 || (x == key && (k.exact() || k.eq(r as usize - 1, i))) { return r }
            s = (s + 1) & mask;
        }
    }
}

/// Over the working keys `vs` of `nn` rows, the first `n` `R`'s: `None` where two `S` rows share a key, else each
/// `R` row's `S` row plus `n + 1`, 0 where none.
fn hits(run: crate::c::Runner, vs: &[Vec<u64>], nn: usize, n: usize) -> Result<Option<Vec<u64>>, String> {
    let k = Keys { vs };
    let dup = match neighbours(&k, n, nn) { Some(true) => return Ok(None), Some(false) => false, None => true };
    let mut t = Table::new(nn - n)?;
    for j in n..nn { if !t.insert(&k, j, dup) { return Ok(None) } }
    let mut hit = pod::zeros::<u64>("join1", "the R rows' matches", n)?;
    crate::c::run_map(run, pod::bytes_mut(&mut hit), n, 8, crate::QLEAN_COST_ARITH, 32, &|lo, _, o: &mut [u8]| {
        let o = pod::cast_mut::<u64>(o).expect("qlean join1: the matches are misaligned");
        for (d, x) in o.iter_mut().enumerate() { *x = t.find(&k, lo + d) }
    });
    Ok(Some(hit))
}

/// `kjoin1` past its column checks, on the key columns `ks` at `nn` rows of which the first `n` are `R`'s:
/// `None` where two `S` rows share a key, else `(k, iR, iS)` as `Coc.encode 8` writes them. `n > nn` is the error.
pub fn join1(run: crate::c::Runner, ks: &[Col], nn: usize, n: usize) -> Result<Option<(usize, lean::O, lean::O)>, String> {
    if n > nn { return Err(format!("join1: {n} R rows past the {nn} rows")) }
    let vs: Vec<Vec<u64>> = ks.iter().map(|c| asc::work(run, c, nn)).collect::<Result<Vec<_>, String>>()?.into_iter().flatten().collect();
    let Some(hit) = hits(run, &vs, nn, n)? else { return Ok(None) };
    let m = hit.iter().filter(|&&r| r != 0).count();
    let words = |v: &[u64]| Sink::new(v.len(), 8)?.enc().answer(&|o: &mut [i64], i0: usize| for (x, &w) in o.iter_mut().zip(&v[i0..]) { *x = w as i64 });
    if m == n {
        let is: Vec<u64> = pod::collect_of("join1", "the S rows met", n, hit.iter().map(|&r| r - 1 - n as u64))?;
        return Ok(Some((n, Sink::new(n, 8)?.enc().answer(&Blocks::pos(n))?, words(&is)?)))
    }
    let ir: Vec<u64> = pod::collect_of("join1", "the R rows met", m, hit.iter().enumerate().filter(|p| *p.1 != 0).map(|p| p.0 as u64))?;
    let is: Vec<u64> = pod::collect_of("join1", "the S rows met", m, hit.iter().filter(|&&r| r != 0).map(|&r| r - 1 - n as u64))?;
    Ok(Some((m, words(&ir)?, words(&is)?)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn keys(cols: &[&[u64]]) -> Vec<Vec<u64>> { cols.iter().map(|c| c.to_vec()).collect() }

    // the plain answer: every R row against every S row; None at a repeat among S
    fn naive(vs: &[Vec<u64>], nn: usize, n: usize) -> Option<Vec<(u64, u64)>> {
        let k = Keys { vs };
        for j in n..nn { for l in n..j { if k.eq(l, j) { return None } } }
        Some((0..n).filter_map(|i| (n..nn).find(|&j| k.eq(i, j)).map(|j| (i as u64, (j - n) as u64))).collect())
    }

    fn fast(vs: &[Vec<u64>], nn: usize, n: usize) -> Option<Vec<(u64, u64)>> {
        let h = hits(crate::c::qlean_run_c, vs, nn, n).expect("join1 test: hits")?;
        Some(h.iter().enumerate().filter(|p| *p.1 != 0).map(|(i, &r)| (i as u64, r - 1 - n as u64)).collect())
    }

    #[test] fn matches_the_plain_answer() {
        let mut s = 0x1234_5678_u64;
        let mut r = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        for (n, m, range) in [(0usize, 0usize, 5u64), (5, 0, 5), (0, 5, 9), (40, 30, 50), (40, 30, 25), (300, 200, 1 << 40)] {
            for cols in 0..3usize {
                let nn = n + m;
                let vs: Vec<Vec<u64>> = (0..cols).map(|_| (0..nn).map(|_| r() % range).collect()).collect();
                assert_eq!(fast(&vs, nn, n), naive(&vs, nn, n), "n {n} m {m} range {range} cols {cols}");
            }
        }
        // sorted, reversed and unordered S with no repeat, then with one at the end
        let s: Vec<u64> = (0..100).collect();
        for sv in [s.clone(), s.iter().rev().copied().collect(), s.iter().map(|x| x * 37 % 100).collect()] {
            let col: Vec<u64> = (0..50u64).map(|i| i * 3).chain(sv.iter().copied()).collect();
            assert_eq!(fast(&keys(&[&col]), 150, 50), naive(&keys(&[&col]), 150, 50));
            let mut dup = col.clone(); dup.push(sv[0]);
            assert_eq!(fast(&keys(&[&dup]), 151, 50), None);
        }
        // two columns equal one at a time but not together are two keys
        let (a, b) = ([1u64, 1, 2, 1, 2], [0u64, 1, 0, 1, 1]);
        assert_eq!(fast(&keys(&[&a, &b]), 5, 2), naive(&keys(&[&a, &b]), 5, 2));
    }
}
