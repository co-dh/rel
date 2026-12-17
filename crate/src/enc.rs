#![forbid(unsafe_code)]
//! Column (a): the Frame of Reference encoder's per-block steps — coc.rs's FoR encode (A7), the whole-column decode
//! (A8), coc.rs's block steps of `coc_enc` (A16) and of the fill/move sources (A17).
//!
//! The orchestration owns `lean_object*`s, so it is in `ffi.rs`. This module gets one block at a time: `EncMeta` is
//! what the meta pass may write for block `b`, `EncPack` what the pack pass may write; `ffi::CEnc` cuts them, so
//! parallel blocks hold disjoint borrows.

use crate::coc::Coc;
use crate::pod::Elt;


/// Block `b`'s metadata slots in a column being written: the meta pass's whole output for that block.
pub struct EncMeta<'a> {
    pub b: usize,
    pub base: &'a mut i64, pub maxv: &'a mut i64, pub width: &'a mut u8, pub bsum: &'a mut i64,
    /// the column's step (Lean `stepAt`): a residual is `(key - base) / step`
    pub step: u64,
    /// the least width the block is written at (Lean `encodeAt`'s `wd`): 0 but where the producer bounds the block
    /// (`Producer::bound`), whose base and maxv stay its rows' own
    pub floor: u8,
}
/// Block `b`'s output region in a column being written: its residuals, from the layout's offsets.
pub struct EncPack<'a> {
    pub nb: usize,
    pub base: i64, pub width: u8, pub step: u64,
    /// `blk * width / 8` bytes at `off[b]`
    pub res: &'a mut [u8],
}

/// A column's order and forbidden word, Lean `Coc.encodeAt`'s `u` and `z`: a `nat` column compares unsigned
/// (Architecture 6′), and a nullable column holds no non-null `z` (`Enc.NoMin`), which it would read as null.
#[derive(Clone, Copy, Debug)]
pub struct Order { pub u: bool, pub z: i64 }
impl Order {
    /// Every column but `nat`: signed, the word 2^63 forbidden.
    pub const SIGNED: Order = Order { u: false, z: i64::MIN };
    /// `k` where `i64`'s order is the column's: the top bit flipped when unsigned (`x ^ 2^63 = x + 2^63`), its own inverse.
    pub fn key(self, k: i64) -> i64 { k ^ ((self.u as i64) << 63) }
    /// Whether `z` lies in `[mn, mx]` in the column's order: a block of those ends may hold it.
    pub fn holds(self, mn: i64, mx: i64) -> bool { (self.key(mn)..=self.key(mx)).contains(&self.key(self.z)) }
    /// `z` as an error names it.
    pub fn word(self) -> alloc::string::String { if self.z == i64::MIN { "2^63".into() } else { alloc::format!("{}", self.z as u64) } }
}

// ---- A7: coc.rs ----
/// coc.rs `pack_block`: `nb` elements of `src` minus `base` into `dst` at `w` bits, the first ⌈nb*w/8⌉ bytes of it.
pub fn pack_block<T: Elt>(dst: &mut [u8], src: &[T], nb: usize, base: i64, w: u8) {
    let r = |v: &T| (v.i() as u64).wrapping_sub(base as u64);
    let src = &src[..nb];
    #[inline(always)]
    fn pack_at<T: Elt, const W: u32>(dst: &mut [u8], src: &[T], base: i64) {
        let (r, w) = (|v: &T| (v.i() as u64).wrapping_sub(base as u64), W as usize);
        match W {
            0 => {}
            // 8/w residuals to a byte, built then stored so the buffer needs no zeroing
            1 | 2 | 4 => {
                let byte = |g: &[T]| g.iter().enumerate().fold(0u8, |a, (t, v)| a | ((r(v) & ((1 << W) - 1)) << (t * w)) as u8);
                let ch = src.chunks_exact(8 / w);
                let (tail, k) = (ch.remainder(), src.len() / (8 / w));
                for (o, g) in dst.iter_mut().zip(ch) { *o = byte(g) }
                if !tail.is_empty() { dst[k] = byte(tail) }
            }
            _ => for (o, v) in dst.chunks_exact_mut(w / 8).zip(src) { o.copy_from_slice(&r(v).to_le_bytes()[..w / 8]) },
        }
    }
    // a lane width through `by_width!`; an odd one packed by `simd::res_pack`
    if w & w.wrapping_sub(1) == 0 { return crate::by_width!(w, pack_at::<T>(dst, src, base)) }
    // words already residuals are packed in place, not copied first
    if base == 0 && T::W == 8 && let Some(v) = crate::pod::cast::<u64>(crate::pod::bytes(src)) { return crate::simd::res_pack(v, w, nb, dst) }
    let mut st = crate::pod::Scr::<u64>::new();
    let v = st.uninit(nb);
    for (o, x) in v.iter_mut().zip(src) { *o = r(x) }
    crate::simd::res_pack(v, w, nb, dst)
}
/// The writer's FoR block, Lean `Coc.blockOf`: base the minimum in `o`'s order, width the bit length of `max - min`, `bsum`
/// the sum of every element: the block holds no null (a null is a flagged block's residual 0, `nul_meta`).
pub fn encode_meta_blk<T: Elt>(m: &mut EncMeta, x: &[T], nb: usize, o: Order) {
    let x = &x[..nb];
    // the extremes of the keys `o.key` maps into `i64`'s order, mapped back
    let (mn, mx, s) = x.iter().fold((o.key(x[0].i()), o.key(x[0].i()), 0i64), |(a, b, s), v| { let v = v.i(); (a.min(o.key(v)), b.max(o.key(v)), s.wrapping_add(v)) });
    let (mn, mx) = (o.key(mn), o.key(mx));
    *m.base = mn; *m.maxv = mx; *m.bsum = s;
    let span = (mx as u64).wrapping_sub(mn as u64);
    *m.width = crate::bits::width_for(if m.step == 1 { span } else { span / m.step }).max(m.floor);
}
/// The first row of the dense `x` (`width`-byte elements, blocks of `BLK`) whose key is not its block's minimum plus a
/// multiple of `step`, with that minimum: `(key - min) / step` would read back as another key (Lean `foROpt_encode`'s
/// `step ∣ key j - key i`). Only an explicit step above 1 pays this pass; the writer's answers (kscan) hold it by construction.
pub fn incongruent(x: &[u8], width: usize, step: u64) -> Option<(usize, i64)> {
    fn go<T: Elt>(x: &[u8], step: u64) -> Option<(usize, i64)> {
        let x = elts::<T>(x, "incongruent");
        x.chunks(1usize << crate::DEFAULT_LG).enumerate().find_map(|(b, blk)| {
            let mn = blk.iter().map(|v| v.i()).min()?;
            blk.iter().position(|v| (v.i() as u64).wrapping_sub(mn as u64) % step != 0).map(|j| (b * (1usize << crate::DEFAULT_LG) + j, mn))
        })
    }
    crate::by_width!(int width, go(x, step))
}
/// `pack_block` where the elements are 8-byte integers, whose bits are their `Elt::i`: at an odd width the vector pack takes
/// the base off in the register (`simd::res_pack_less`), so no residual copy of the block is written first. Narrower
/// elements, which `i` extends, and the lane widths, which `pack_block` reads in place, are `pack_block`'s.
fn pack_words<T: Elt>(dst: &mut [u8], src: &[T], nb: usize, base: i64, w: u8) {
    use core::any::TypeId;
    let word = [TypeId::of::<i64>(), TypeId::of::<u64>(), TypeId::of::<usize>()].contains(&TypeId::of::<T>());
    match crate::pod::cast::<u64>(crate::pod::bytes(&src[..nb])).filter(|_| word && w & w.wrapping_sub(1) != 0) {
        Some(v) => crate::simd::res_pack_less(v, base as u64, w, nb, dst),
        None => pack_block(dst, src, nb, base, w),
    }
}
/// The key whose residual at step 1 is `k`'s at `step`: `pack_block` then packs `(k - base) / step`.
fn stepped(k: i64, base: i64, step: u64) -> i64 { base.wrapping_add(((k.wrapping_sub(base) as u64) / step) as i64) }
// ---- A8: coc.rs ----
/// coc.rs `decode`: the whole column into `out` (`n` long).
pub fn decode<T: Elt>(c: &Coc, out: &mut [T]) {
    let s = crate::blocks::Blocks::from(*c);
    for (b, lo, nb) in s.walk() { s.load(b, nb, &mut out[lo..lo + nb]) }
}

// ---- A16: coc.rs, the block steps of `coc_enc` ----
/// `x` as `nb` elements of `T`; C read them through a typed pointer, so a misaligned source is a bug there too.
pub fn elts<'b, T: crate::pod::Pod>(x: &'b [u8], what: &str) -> &'b [T] {
    crate::pod::cast::<T>(x).unwrap_or_else(|| panic!("qlean {what}: a block of {} bytes is misaligned for {}-byte elements", x.len(), size_of::<T>()))
}
/// coc.rs `coc_enc_for_meta`: the FoR meta step over block `b`'s `nb` elements `x` at `width` bytes each.
pub fn for_meta(m: &mut EncMeta, x: &[u8], width: usize, nb: usize, o: Order) {
    fn go<T: Elt>(m: &mut EncMeta, x: &[u8], nb: usize, o: Order) { encode_meta_blk(m, elts::<T>(x, "coc_enc_for_meta"), nb, o) }
    crate::by_width!(int width, go(m, x, nb, o))
}
/// coc.rs `coc_enc_for_pack`: the residuals of the block `for_meta` planned.
pub fn for_pack(p: &mut EncPack, x: &[u8], width: usize) {
    fn go<T: Elt>(p: &mut EncPack, x: &[u8]) {
        let x = elts::<T>(x, "coc_enc_for_pack");
        if p.step == 1 { return pack_words(p.res, x, p.nb, p.base, p.width) }
        let mut st = crate::pod::Scr::<i64>::new();
        let y = st.uninit(p.nb);
        for (o, v) in y.iter_mut().zip(&x[..p.nb]) { *o = stepped(v.i(), p.base, p.step) }
        pack_words(p.res, y, p.nb, p.base, p.width)
    }
    crate::by_width!(int width, go(p, x))
}
/// coc.rs `coc_sumnul`: the element type's q null word, which the writer's trailer records (Lean `Coc.sumNul`); no
/// block sum skips it.
pub fn coc_sumnul(width: usize) -> i64 {
    if width == 1 || width == 8 { i64::MIN } else if width == 2 { i16::MIN as i64 } else { i32::MIN as i64 }
}
/// Row `i` of a column is null: bit `i` of the bitmap `nul` (Lean `Column.bitAt`; a bit past `nul` is 0).
pub fn is_nul(nul: &[u8], i: usize) -> bool { nul.get(i >> 3).is_some_and(|b| b >> (i & 7) & 1 != 0) }
/// Lean `Coc.nulBlock`, the null branch of the writer's block step `Coc.planBlock`: block `m.b`'s `nb` elements `x`
/// (rows `lo ..`), some null. Its values are the rows not null less `o.z`, which a checked write (`Sink::no_min`) refuses;
/// the base is the least value in `o`'s order less one, wrapping (0 with no value), so every residual is at least 1 and the
/// null is residual 0, the width `width_for(max - base)`, flagged (`coc::NUL_FLAG`). Answers whether a row not null holds `o.z`.
pub fn nul_meta(m: &mut EncMeta, x: &[u8], width: usize, nb: usize, nul: &[u8], lo: usize, o: Order) -> bool {
    fn go<T: Elt>(m: &mut EncMeta, x: &[u8], nb: usize, nul: &[u8], lo: usize, o: Order) -> bool {
        let (mut mn, mut mx, mut s, mut any, mut min) = (0i64, 0i64, 0i64, false, false);
        for (i, v) in elts::<T>(x, "coc_enc_nul_meta")[..nb].iter().enumerate() {
            let k = v.i();
            if is_nul(nul, lo + i) { continue }
            if k == o.z { min = true; continue }
            let c = o.key(k);
            if any { (mn, mx) = (mn.min(c), mx.max(c)) } else { (mn, mx, any) = (c, c, true) }
            s = s.wrapping_add(k);
        }
        // a nat block whose least value is 0 has the base 2^64 - 1
        let (f, mx) = if any { (o.key(mn).wrapping_sub(1), o.key(mx)) } else { (0, 0) };
        let d = crate::bits::width_for((mx as u64).wrapping_sub(f as u64) / m.step);
        (*m.base, *m.maxv, *m.bsum, *m.width) = (f, mx, s, d | crate::coc::NUL_FLAG);
        min
    }
    crate::by_width!(int width, go(m, x, nb, nul, lo, o))
}
/// The residuals of a block `nul_meta` planned: 0 for a null row and for `o.z`, every other row its key less the
/// base, so the null is tested on the block and never decoded.
pub fn nul_pack(p: &mut EncPack, x: &[u8], width: usize, nul: &[u8], lo: usize, o: Order) {
    fn go<T: Elt>(p: &mut EncPack, x: &[u8], nul: &[u8], lo: usize, ord: Order) {
        let (base, d, nb) = (p.base, p.width & crate::coc::WIDTH_MASK, p.nb);
        // packed from `i64`: the base is below the element type's range where the least value is the type's least
        let mut st = crate::pod::Scr::<i64>::new();
        let y = st.uninit(nb);
        for (i, (o, v)) in y.iter_mut().zip(&elts::<T>(x, "coc_enc_nul_pack")[..nb]).enumerate() {
            let k = v.i();
            *o = if !is_nul(nul, lo + i) && k != ord.z { k } else { base };
        }
        // a null's `base` stays `base`: residual 0
        if p.step != 1 { for o in y.iter_mut() { *o = stepped(*o, base, p.step) } }
        if d != 0 { pack_words(p.res, y, nb, base, d) }
    }
    crate::by_width!(int width, go(p, x, nul, lo, o))
}

// ---- A17: coc.rs ----
/// coc.rs `coc_narrow`: `v` narrowed to `width` bytes into `out` (`v` itself when `width` is 8).
pub fn narrow<'b>(width: usize, v: &'b [i64], out: &'b mut [u8]) -> &'b [u8] {
    fn put<'b, T: Elt>(v: &'b [i64], out: &'b mut [u8]) -> &'b [u8] {
        if T::W == 8 { return crate::pod::bytes(v) }
        let out = &mut out[..T::W * v.len()];
        for (o, &x) in out.chunks_exact_mut(T::W).zip(v) { o.copy_from_slice(&x.to_ne_bytes()[..T::W]) }
        out
    }
    assert!(matches!(width, 1 | 2 | 4 | 8), "qlean: a Frame of Reference element of {width} bytes; the writer has 1, 2, 4 and 8");
    crate::by_width!(int width, put(v, out))
}
/// coc.rs `move_meta`, the branch where block `pb` of the column `p` is taken whole (optionally shifted by `+ delta`):
/// its metadata is the block's shifted by `delta`.
pub fn move_meta(m: &mut EncMeta, p: &Coc, pb: usize, nb: usize, delta: i64) {
    (*m.base, *m.maxv, *m.bsum, *m.width) = (
        p.meta.base[pb].wrapping_add(delta),
        p.meta.maxv[pb].wrapping_add(delta),
        p.meta.bsum[pb].wrapping_add(delta.wrapping_mul(nb as i64)),
        p.meta.width[pb],
    );
}
/// coc.rs `move_pack`, the taken branch: block `pb` of `c`'s residuals (`p.res` is the whole `blk * width / 8`
/// bytes, a pack shorter than its widths claim reading zeros past its end, `Column.resAt`'s convention).
pub fn move_pack(p: &mut EncPack, c: &Coc, pb: usize) {
    let (bytes, so) = (c.meta.blk() * c.meta.width[pb] as usize / 8, c.meta.off[pb] as usize);
    let src = c.pack.get(so..).unwrap_or(&[]);
    let avail = src.len().min(bytes);
    p.res[..avail].copy_from_slice(&src[..avail]);
    p.res[avail..bytes].fill(0);
}

// ---- K24b: coc.rs's writer orchestration that needs no raw pointer; ffi.rs keeps the Lean objects, the pool and the C callbacks ----
/// What a `Sink` (`ffi.rs`) writes, a block of its grid at a time: the block's elements, or, where the answer holds whole
/// blocks of a column already in the writer's form, the block itself (`take`).
pub trait Producer: Sync {
    /// Elements `lo .. lo + nb` (block `b` of the writer's grid) at `w` bytes each: a slice of the producer's own memory, or
    /// written into `buf` (`16 * nb` bytes, 8-aligned).
    fn block<'s>(&'s self, b: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8];
    /// Block `pb` of a column in the writer's own form that answer block `b` equals, with `pb`.
    fn take(&self, _b: usize) -> Option<(Coc<'_>, usize)> { None }
    /// Block `pb` of a column in the writer's own form shifted by `+ delta` that answer block `b` equals.
    fn shift(&self, b: usize) -> Option<(Coc<'_>, usize, i64)> { self.take(b).map(|(c, pb)| (c, pb, 0)) }
    /// A block of wide words mapped by `c·x + d` with exact signed endpoints and valid block sums.
    fn scale(&self, _b: usize) -> Option<ScaledBlock<'_>> { None }
    /// Block `b`'s single constant value when every element of answer block `b` is known equal to it from metadata.
    fn konst(&self, _b: usize) -> Option<i64> { None }
    /// Block `b`'s 0/1 elements as a bitmap in the zeroed `bits` (first `nb` bits, LSB first). Returns `true` when filled.
    fn bits(&self, _b: usize, _lo: usize, _nb: usize, _bits: &mut [u64]) -> bool { false }
    /// Block `b`'s least and greatest element, as the writer's element type reads them, where metadata give both: values the
    /// block takes, never a bound, since the layout is made from them before any row is computed (`Sink::direct`).
    fn ends(&self, _b: usize) -> Option<(i64, i64)> { None }
    /// Block `b`'s envelope `[lo, hi]`, a bound on its elements, where the producer has the whole answer written at widths
    /// from bounds (`Sink::direct`): each block at `width_for(hi - lo)`, its base and maxv its rows' own. `None` on every
    /// block of any other producer; one block without it writes the column exactly (Lean `kscanFloor`).
    fn bound(&self, _b: usize) -> Option<(i64, i64)> { None }
}
/// A kernel's `fill` (elements `i0 .. i0 + v.len()` as `i64`) narrowed to the writer's `w` bytes, in `buf`.
pub fn filled<'s>(fill: impl FnOnce(&mut [i64], usize), lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] {
    let (v, o) = buf.split_at_mut(8 * nb);
    let v = crate::pod::cast_mut::<i64>(v).expect("qlean Sink: a block buffer is misaligned for i64");
    fill(v, lo);
    narrow(w, v, o)
}
/// A closure is a producer with no `take`: the form every kernel that computes an answer a block at a time uses.
impl<F: Fn(&mut [i64], usize) + Sync> Producer for F {
    fn block<'s>(&'s self, _: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] { filled(self, lo, nb, w, buf) }
}
/// A column read as the writer's elements: the encoder's input where it is dense, a transcode where it is not. A span on
/// the column's own grid is read in place where it lies, any other is cut from the blocks it crosses.
impl Producer for crate::blocks::Blocks<'_> {
    fn block<'s>(&'s self, _: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] {
        let b = lo >> self.lg();
        if self.span(b) == (lo, nb) { self.view(b, w, buf) } else { self.range(lo, nb, w, buf) }
    }
}
/// Whether block `pb` of `c` stands as answer block `b` of a column of `n` elements of `w` bytes: the writer's grid, the
/// same element count, 8-byte elements and no null (the writer's null bits are its own `nul`'s). An `Enc.foR` is
/// `Coc.encode 8`'s output, so such a block's metadata is what `for_meta` chooses for its elements; a block written wider
/// than its ends need (a floor, `Producer::bound`) is not, so it is re-encoded and the answer keeps the writer's width.
pub fn movable(c: &Coc, pb: usize, b: usize, n: usize, w: usize) -> bool {
    let (g, cg) = (crate::blocks::Grid { n, lg: crate::DEFAULT_LG }, crate::blocks::Grid { n: c.meta.n, lg: c.meta.lg });
    w == 8 && c.meta.lg == crate::DEFAULT_LG && b < g.nblk() && pb < cg.nblk() && cg.span(pb).1 == g.span(b).1 && !c.meta.nul(pb)
        && c.meta.width[pb] == crate::bits::width_for((c.meta.maxv[pb] as u64).wrapping_sub(c.meta.base[pb] as u64) / c.meta.step)
}
/// Whether block `pb` of `c` shifted by `+ delta` preserves `planBlock`'s choice and `bsum` identically: `movable`, and for
/// non-zero `delta` neither `[base, maxv]` nor `[base + delta, maxv + delta]` overflows `i64`.
pub fn shiftable(c: &Coc, pb: usize, b: usize, n: usize, w: usize, delta: i64) -> bool {
    if !movable(c, pb, b, n, w) { return false }
    if delta == 0 { return true }
    let (ba, ma) = (c.meta.base[pb], c.meta.maxv[pb]);
    ba <= ma && ba.checked_add(delta).is_some() && ma.checked_add(delta).is_some()
}
/// A kernel's fill `f` and the blocks it knows from metadata to equal a column block, `t(b)` (`take`): the blocks a plain
/// write of one row per cell or a map against its op's unit answers unchanged, moved instead of decoded and re-encoded.
pub struct Moving<'a, F> { pub f: F, pub t: &'a (dyn Fn(usize) -> Option<(Coc<'a>, usize)> + Sync), pub k: &'a (dyn Fn(usize) -> Option<i64> + Sync) }
impl<F: Fn(&mut [i64], usize) + Sync> Producer for Moving<'_, F> {
    fn block<'s>(&'s self, _: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] { filled(&self.f, lo, nb, w, buf) }
    fn take(&self, b: usize) -> Option<(Coc<'_>, usize)> { (self.t)(b) }
    fn konst(&self, b: usize) -> Option<i64> { (self.k)(b) }
}
/// The blocks `move_blk` moved: a test asserts its path moved some (the counter only grows, so a test reads a before and after).
#[cfg(test)]
pub static MOVED: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
/// The blocks `move_blk` wrote as a source block's affine image (`scale`).
// per thread, so a test counts its own blocks and not a parallel test's
#[cfg(test)]
std::thread_local! { pub static SCALED: core::cell::Cell<usize> = const { core::cell::Cell::new(0) } }
/// The blocks `move_blk` wrote as constant from metadata (P3).
#[cfg(test)]
pub static KONST: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
/// The blocks `move_blk` wrote straight from a 0/1 bitmap (P4).
#[cfg(test)]
pub static BITS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
/// The columns `Sink::direct` wrote (D4).
#[cfg(test)]
pub static DIRECT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
// Set by the D4 tests (`Narrow`): `Sink::direct` takes narrow columns too, so their ends are held against their rows.
// Per thread, as tests run side by side and `direct` reads it on its caller's thread.
#[cfg(test)]
std::thread_local! { pub static NARROW: core::cell::Cell<bool> = const { core::cell::Cell::new(false) }; }
/// `NARROW` set while this lives, restored on drop.
#[cfg(test)]
pub struct Narrow(bool);
#[cfg(test)]
impl Narrow { pub fn set() -> Narrow { Narrow(NARROW.replace(true)) } }
#[cfg(test)]
impl Drop for Narrow { fn drop(&mut self) { NARROW.set(self.0) } }
/// Write a constant block `v` straight into `m` without materialising element words: width 0, `base = maxv = v`,
/// `bsum = v * nb`.
pub fn konst_meta(m: &mut EncMeta, v: i64, nb: usize, width: usize) {
    let v = match width { 1 => v as u8 as i64, 2 => v as i16 as i64, 4 => v as i32 as i64, _ => v };
    *m.base = v;
    *m.maxv = v;
    *m.bsum = v.wrapping_mul(nb as i64);
    *m.width = 0;
}
/// Write a 0/1 block of `nb` rows directly from its bitmap `w64` (`nb <= BLK`) as `for_meta` would: constant (`pc = 0`
/// or `nb`), else base 0, width 1 and the bitmap as residuals.
pub fn bits_blk<'b>(m: &mut EncMeta, pack: impl FnOnce(bool) -> Option<EncPack<'b>>, w64: &[u64], nb: usize, width: usize) {
    let nw = nb.div_ceil(64);
    let pc: usize = (0..nw).map(|wi| (w64[wi] & crate::bitblk::live(nb, wi)).count_ones() as usize).sum();
    if pc == 0 || pc == nb {
        konst_meta(m, (pc == nb) as i64, nb, width);
        return;
    }
    (*m.base, *m.maxv, *m.bsum, *m.width) = (0, 1, pc as i64, 1);
    let Some(k) = pack(false) else { return };
    let mut masked = [0u64; (1usize << crate::DEFAULT_LG) / 64];
    for wi in 0..nw { masked[wi] = w64[wi] & crate::bitblk::live(nb, wi) }
    let nbytes = nb.div_ceil(8);
    k.res[..nbytes].copy_from_slice(&crate::pod::bytes(&masked)[..nbytes]);
}
/// An unflagged source block on the output grid mapped by `c·x + d`, exact on its rows: no signed overflow; `min`, `max` the image's ends.
pub struct ScaledBlock<'a> {
    pub src: Coc<'a>,
    pub c: i64,
    pub d: i64,
    pub min: i64,
    pub max: i64,
}
impl ScaledBlock<'_> {
    fn write<'a>(self, m: &mut EncMeta, nb: usize, pack: impl FnOnce(bool) -> Option<EncPack<'a>>) {
        let (b, c, d) = (m.b, self.c as u64, self.d as u64);
        *m.base = self.min;
        *m.maxv = self.max;
        // a wrapping sum is linear: `Σ(c·x + d) = c·Σx + d·nb`
        *m.bsum = c.wrapping_mul(self.src.meta.bsum[b] as u64).wrapping_add(d.wrapping_mul(nb as u64)) as i64;
        *m.width = crate::bits::width_for((self.max as u64).wrapping_sub(self.min as u64)).max(m.floor);
        if *m.width != 0 && let Some(p) = pack(false) {
            // a row `base + s·r` maps to `min + off + c·s·r`: the new residuals in the unpack's own pass, as `off + mul·r`
            let off = c.wrapping_mul(self.src.meta.base[b] as u64).wrapping_add(d).wrapping_sub(self.min as u64);
            let mut scratch = crate::pod::Scr::<u64>::new();
            let r = scratch.uninit(p.nb);
            self.src.unpack_blk(b, p.nb, off, c.wrapping_mul(self.src.meta.step), r);
            pack_block(p.res, r, p.nb, 0, p.width);
        }
    }
}

/// coc.rs `move_meta` then `move_pack`: block `m.b` of the producer `mv`, its metadata into `m`, then its residuals
/// into `pack(whole)` (asked once, after `m` is written; `whole` for a taken block's full `blk * width / 8` residual region),
/// so whatever the producer computes for the block it computes once. A moved block's metadata and residuals are its
/// column's, which the writer's own step would choose for the same elements: a source block of another step is not moved,
/// and a bitmap (residuals at step 1) is taken only at step 1. Else the
/// writer's own steps, reading `x`, rows `lo ..` null where `nul` says (Lean `Coc.planBlock`): a block holding a null is
/// `nul_meta`'s, any other `for_meta`'s.
///
/// With `check`, a block holding `o.z` in a row not null is refused: answers the first such row and packs nothing.
/// Outside a flagged block the test is the block's ends, in `o`'s order, against `o.z`. Unsigned, only the writer's own steps,
/// `konst` and `bits` run: `scale`, `shift` and `direct` read ends in the signed order.
pub fn move_blk<'a, 'b>(mv: &(impl Producer + ?Sized), m: &mut EncMeta, pack: impl FnOnce(bool) -> Option<EncPack<'b>>, x: impl FnOnce() -> &'a [u8],
                        nb: usize, width: usize, nul: &[u8], lo: usize, check: bool, o: Order) -> Option<usize> {
    // searched only once the block is suspect, so a clean block is not read again
    let min_row = |x: &[u8]| elts::<i64>(x, "coc_enc_min_row")[..nb].iter().enumerate().position(|(i, &v)| v == o.z && !is_nul(nul, lo + i)).map(|i| lo + i);
    // only the rows `nul` has bits for: a column with no null (`nul` empty) tests no row, where testing each cost a
    // pass over every block of every written column
    let has_nul = (lo..(lo + nb).min(nul.len() * 8)).any(|i| is_nul(nul, i));
    if !has_nul {
        // before `konst`: on a constant block both write the same bytes, and `scale` reads the block's metadata alone
        if width == 8 && m.step == 1 && !o.u && let Some(scale) = mv.scale(m.b) {
            #[cfg(test)] SCALED.with(|c| c.set(c.get() + 1));
            scale.write(m, nb, pack);
            return None;
        }
        if m.floor == 0 && let Some(v) = mv.konst(m.b) {
            #[cfg(test)] KONST.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            konst_meta(m, v, nb, width);
            return (check && *m.base == o.z).then_some(lo);
        }
        if let Some((c, pb, delta)) = mv.shift(m.b).filter(|s| s.0.meta.step == m.step && !o.u && m.floor <= s.0.meta.width[s.1]) {
            #[cfg(test)] MOVED.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            move_meta(m, &c, pb, nb, delta);
            if check && o.holds(*m.base, *m.maxv) && let Some(i) = min_row(x()) { return Some(i) }
            if let Some(mut k) = pack(true) { move_pack(&mut k, &c, pb) }
            return None;
        }
        if m.step == 1 && m.floor == 0 && nb <= (1usize << crate::DEFAULT_LG) {
            let mut w64 = [0u64; (1usize << crate::DEFAULT_LG) / 64];
            if mv.bits(m.b, lo, nb, &mut w64) {
                #[cfg(test)] BITS.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                bits_blk(m, pack, &w64, nb, width);
                return None;
            }
        }
    }
    let x = x();
    if has_nul {
        if nul_meta(m, x, width, nb, nul, lo, o) && check { return min_row(x) }
        if let Some(mut k) = pack(false) { nul_pack(&mut k, x, width, nul, lo, o) }
        return None;
    }
    for_meta(m, x, width, nb, o);
    if check && o.holds(*m.base, *m.maxv) && let Some(i) = min_row(x) { return Some(i) }
    if let Some(mut k) = pack(false) { for_pack(&mut k, x, width) }
    None
}

#[cfg(test)]
mod a17_tests {
    use super::*;
    // Expected values come from running the original C (coc_narrow, coc_enc_blk_meta) on these vectors, /data/tmp/qrs/A17/one.c;
    // the random comparison of those and of move_meta, move_pack, alp_patch_blk is /data/tmp/qrs/A17/diff.c.
    #[test] fn narrow_truncates() {
        let v = [1, -1, 0x1_0000_0001, i64::MIN, i64::MAX];
        let mut o = [0u8; 40];
        assert_eq!(narrow(1, &v, &mut o), [1, 255, 1, 0, 255]);
        assert_eq!(narrow(2, &v, &mut o), [1, 0, 255, 255, 1, 0, 0, 0, 255, 255]);
        assert_eq!(narrow(4, &v, &mut o), [1, 0, 0, 0, 255, 255, 255, 255, 1, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255]);
        assert_eq!(narrow(8, &v, &mut o).as_ptr(), v.as_ptr().cast::<u8>());
    }
    #[test] #[should_panic(expected = "a Frame of Reference element of 3 bytes; the writer has 1, 2, 4 and 8")]
    fn narrow_refuses_an_odd_width() { narrow(3, &[0], &mut [0; 8]); }
    /// `encode_meta_blk`'s answer on `v` as elements of `width` bytes: (base, maxv, bsum, residual width)
    fn meta(v: &[i64], width: usize) -> (i64, i64, i64, u8) {
        let (mut base, mut maxv, mut width_, mut bsum) = (0, 0, 0, 0);
        let mut m = EncMeta { b: 0, base: &mut base, maxv: &mut maxv, width: &mut width_, bsum: &mut bsum, step: 1, floor: 0 };
        match width {
            2 => encode_meta_blk(&mut m, &v.iter().map(|&x| x as i16).collect::<Vec<_>>(), v.len(), Order::SIGNED),
            4 => encode_meta_blk(&mut m, &v.iter().map(|&x| x as i32).collect::<Vec<_>>(), v.len(), Order::SIGNED),
            _ => encode_meta_blk(&mut m, v, v.len(), Order::SIGNED),
        }
        (base, maxv, bsum, width_)
    }
    #[test] fn blk_meta_unsigned() {
        let nat = Order { u: true, z: -1 };
        let (mut base, mut maxv, mut width_, mut bsum) = (0, 0, 0, 0);
        let mut m = EncMeta { b: 0, base: &mut base, maxv: &mut maxv, width: &mut width_, bsum: &mut bsum, step: 1, floor: 0 };
        // the nat words 2^63 - 1 and 2^63 are neighbours unsigned: width 1, where signed they span 64 bits
        encode_meta_blk(&mut m, &[i64::MAX, i64::MIN], 2, nat);
        assert_eq!((*m.base, *m.maxv, *m.width), (i64::MAX, i64::MIN, 1));
        // nullable, least value 0: the base wraps to 2^64 - 1, residuals 1 and 6 at width 3, flagged
        assert!(!nul_meta(&mut m, crate::pod::bytes(&[0i64, 5, 9]), 8, 3, &[0b100], 0, nat));
        assert_eq!((*m.base, *m.maxv, *m.bsum, *m.width), (-1, 5, 5, 3 | crate::coc::NUL_FLAG));
        // the forbidden word 2^64 - 1 in a row not null is reported; 2^63 is a value
        assert!(nul_meta(&mut m, crate::pod::bytes(&[-1i64, 5, 9]), 8, 3, &[0b100], 0, nat));
        assert!(!nul_meta(&mut m, crate::pod::bytes(&[i64::MIN, 5, 9]), 8, 3, &[0b100], 0, nat));
        assert_eq!((*m.base, *m.maxv), (4, i64::MIN));
    }
    #[test] fn blk_meta_at_each_width() {
        let u = [i16::MIN as i64, 3, 9, -2];
        // q's null word is a value of an unflagged block, as in `Coc.blockOf`: the width spans it and the sum counts it
        assert_eq!(meta(&u, 2), (-32768, 9, -32758, 16));
        assert_eq!(meta(&[500, 100000, 100003], 4), (500, 100003, 200503, 17));
        assert_eq!(meta(&u, 8), (-32768, 9, -32758, 16));
    }
    #[test] fn move_pack_zero_pads_a_short_pack() {
        // block 0 of width 8 whose pack holds 3 of its 1024 bytes: the rest reads as zeros, `Column.resAt`'s convention
        let (base, z, off, width) = ([5i64], [0i64], [0u64], [8u8]);
        let meta = crate::coc::Meta { lg: crate::DEFAULT_LG, base: &base, maxv: &z, off: &off, bsum: &z, width: &width, step: 1, n: 3, nblk: 1, mblk: 1 };
        let c = Coc { meta, pack: &[1, 2, 3] };
        let mut res = [0xa5u8; crate::BLK];
        let mut p = EncPack { nb: 3, base: 5, width: 8, step: 1, res: &mut res };
        move_pack(&mut p, &c, 0);
        assert_eq!(&res[..4], [1, 2, 3, 0]);
        assert!(res[3..].iter().all(|&x| x == 0));
    }
}

#[cfg(test)]
mod a7_tests {
    use super::*;
    // Expected values come from running the original C (pack_block_i16, frame_pick_i64) on these inputs; the 8M-check
    // comparison over every width, nulls and frames is /data/tmp/qrs/A7/diff.c.
    #[test] fn pack_block_widths() {
        let x: [i16; 10] = [5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
        for (w, want) in [(1u8, &[170u8, 2][..]), (2, &[228, 228, 4]), (3, &[136, 198, 250, 8]), (4, &[16, 50, 84, 118, 152]),
                          (5, &[32, 136, 65, 138, 57, 40, 1])] {
            let mut d = [0u8; 8];
            pack_block(&mut d[..want.len()], &x, 10, 5, w);
            assert_eq!(&d[..want.len()], want, "w {w}");
        }
        let mut d = [0u8; 20];
        pack_block(&mut d, &x, 10, 5, 16);
        assert_eq!(d, [0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0]);
    }
    // `pack_words` against `pack_block` over every width, word type, extreme base and short block: the whole buffer
    #[test] fn pack_words_is_pack_block() {
        fn go<T: Elt>(x: &[T], base: i64, w: u8, nb: usize) {
            let n = (crate::BLK * w as usize).div_ceil(8);
            let (mut a, mut b) = (vec![0xA5u8; n], vec![0xA5u8; n]);
            pack_block(&mut a[..(nb * w as usize).div_ceil(8)], x, nb, base, w);
            pack_words(&mut b[..(nb * w as usize).div_ceil(8)], x, nb, base, w);
            assert_eq!(a, b, "{} w {w} nb {nb} base {base}", core::any::type_name::<T>());
        }
        let mut s = 0x9E3779B97F4A7C15u64;
        let mut rnd = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        for w in 1..=64u8 {
            for base in [0i64, 1, -1, 12345, i64::MIN, i64::MAX, i64::MIN + 1] {
                // residuals inside the width, plus words past it, which both mask
                let x: Vec<i64> = (0..crate::BLK).map(|i| { let r = rnd(); if i % 97 == 5 { r as i64 } else { base.wrapping_add((r & (u64::MAX >> (64 - w as u32))) as i64) } }).collect();
                let u: Vec<u64> = x.iter().map(|&v| v as u64).collect();
                for nb in [1, 7, 8, 9, 17, 31, 33, 63, 64, 65, 1023, crate::BLK] {
                    go(&x, base, w, nb); go(&u, base, w, nb);
                    go(&x.iter().map(|&v| v as i32).collect::<Vec<_>>(), base, w, nb);
                }
            }
        }
    }
    #[test] fn meta_blk_spans_low_outliers() {
        // 24 zeros under 100000 .. 100255: base 0, width 17
        let x: [i64; 1000] = core::array::from_fn(|i| if i < 24 { 0 } else { 100000 + (i & 255) as i64 });
        let (mut base, mut maxv, mut width, mut bsum) = (7, 0, 0, 0);
        let mut m = EncMeta { b: 0, base: &mut base, maxv: &mut maxv, width: &mut width, bsum: &mut bsum, step: 1, floor: 0 };
        encode_meta_blk(&mut m, &x, 1000, Order::SIGNED);
        assert_eq!((base, width), (0, 17));
    }
    #[test] fn encode_meta_blk_nulls() {
        let x: [i16; 4] = [i16::MIN, 3, 9, -2];
        let (mut base, mut maxv, mut width, mut bsum) = (0, 0, 0, 0);
        let mut m = EncMeta { b: 0, base: &mut base, maxv: &mut maxv, width: &mut width, bsum: &mut bsum, step: 1, floor: 0 };
        encode_meta_blk(&mut m, &x, 4, Order::SIGNED);
        // q's null word is a value here (no flag), so the sum counts it
        assert_eq!((base, maxv, width, bsum), (i16::MIN as i64, 9, 16, -32758));
    }
    #[test] fn nul_pack_lane_widths() {
        // row 2 null, base -1: keys {0} give width 1 (residuals 1 1 0 1), keys {0, 1} width 2 (residuals 1 2 0 1)
        for (x, d, want) in [([0i64, 0, 0, 0], 1u8, 0b1011u8), ([0, 1, 0, 0], 2, 0b01_00_10_01)] {
            let mut res = [0u8; 8];
            let mut p = EncPack { nb: 4, base: -1, width: d, step: 1, res: &mut res };
            nul_pack(&mut p, crate::pod::bytes(&x), 8, &[0b0100], 0, Order::SIGNED);
            assert_eq!(res[0], want, "d {d}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BLK;
    // encode, decode the whole column: the round trip for a column of low outliers and nulls
    fn round<T: Elt + PartialEq + core::fmt::Debug>(x: &[T]) {
        let n = x.len();
        let (mut base, mut maxv, mut bsum, mut width) = (vec![0i64; 2], vec![0i64; 2], vec![0i64; 2], vec![0u8; 2]);
        for b in 0..n.div_ceil(BLK) {
            let mut m = EncMeta { b, base: &mut base[b], maxv: &mut maxv[b], width: &mut width[b], bsum: &mut bsum[b], step: 1, floor: 0 };
            encode_meta_blk(&mut m, &x[b * BLK..], BLK.min(n - b * BLK), Order::SIGNED);
        }
        let (mut off, mut pack, mut at) = (vec![0u64; 2], vec![0u8; 2 * BLK * 8], 0usize);
        for b in 0..n.div_ceil(BLK) {
            off[b] = at as u64;
            let nb = BLK.min(n - b * BLK);
            let mut p = EncPack { nb, base: base[b], width: width[b], step: 1, res: &mut pack[at..at + (nb * width[b] as usize).div_ceil(8)] };
            for_pack(&mut p, crate::pod::bytes(&x[b * BLK..][..nb]), size_of::<T>());
            at += BLK * width[b] as usize / 8;
        }
        let nbk = n.div_ceil(BLK);
        let c = Coc { meta: crate::coc::Meta { lg: crate::DEFAULT_LG, base: &base, maxv: &maxv, off: &off, bsum: &bsum, width: &width,
                                                step: 1, n, nblk: nbk, mblk: 2 },
                      pack: &pack };
        let mut out = vec![T::wrap(0); n];
        decode(&c, &mut out);
        assert_eq!(out, x);
    }
    #[test] fn decode_round_trip() {
        let mut x: Vec<i64> = (0..BLK as i64 + 300).map(|i| 1_000_000 + (i * 37) % 500).collect();
        x[3] = -5; x[900] = 1 << 40; x[1100] = i64::MIN; x[1200] = 7;
        round(&x);
        let y: Vec<i16> = (0..2000).map(|i| if i % 97 == 0 { i16::MIN } else { 300 + (i % 11) as i16 }).collect();
        round(&y);
        let z: Vec<u8> = (0..BLK as u32 + 5).map(|i| if i == 5 { 0 } else { 200 + (i % 5) as u8 }).collect();
        round(&z);
        round(&[i32::MIN; 7]);
    }
    // `encode_meta_blk` called `reps` times on `x`, for `perf stat` (`cargo test --release -- --ignored bench_meta_blk_<shape>`)
    fn bench(x: &[i64], reps: usize) -> u64 {
        let (mut base, mut maxv, mut width, mut bsum, mut t) = (0, 0, 0, 0, 0u64);
        for _ in 0..reps {
            let mut m = EncMeta { b: 0, base: &mut base, maxv: &mut maxv, width: &mut width, bsum: &mut bsum, step: 1, floor: 0 };
            encode_meta_blk(&mut m, core::hint::black_box(x), x.len(), Order::SIGNED);
            t += width as u64;
        }
        t
    }
    #[test] #[ignore] fn bench_meta_blk_small() { assert!(bench(&(0..16).map(|i| 100 + i * 3).collect::<Vec<_>>(), 2_000_000) > 0) }
    #[test] #[ignore] fn bench_meta_blk_sorted() { assert!(bench(&(0..BLK as i64).map(|i| 1000 + i / 7).collect::<Vec<_>>(), 100_000) > 0) }
    #[test] #[ignore] fn bench_meta_blk_random() {
        let mut s = 7u64;
        assert!(bench(&(0..BLK).map(|_| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s & 0xfff) as i64 }).collect::<Vec<_>>(), 100_000) > 0)
    }
}

#[cfg(test)]
mod a16_tests {
    use super::*;
    // Expected values come from running the original C loops of coc.rs and coc.rs (/data/tmp/qrs/A16/diff.c
    // compares the block steps over 12,000 columns).
    #[test] fn sumnul() {
        assert_eq!([1, 2, 4, 8].map(coc_sumnul), [i64::MIN, i16::MIN as i64, i32::MIN as i64, i64::MIN]);
    }
    #[test] fn bits_blk_matches_for_meta_every_popcount() {
        struct BitsProd<'a>(&'a [u64]);
        impl Producer for BitsProd<'_> {
            fn block<'s>(&'s self, _: usize, _: usize, _: usize, _: usize, _: &'s mut [u8]) -> &'s [u8] { unreachable!() }
            fn bits(&self, _: usize, _: usize, nb: usize, bits: &mut [u64]) -> bool {
                let nw = nb.div_ceil(64);
                bits[..nw].copy_from_slice(&self.0[..nw]);
                true
            }
        }
        let pair = |o: &crate::lean::O| [0, 1].map(|i| o.borrow().field(i).bytes().to_vec());
        for nb in [1usize, 80, 1000, crate::BLK] {
            for pc in 0..=nb {
                let mut words = vec![0i64; nb];
                let mut bm = [0u64; crate::BLK / 64];
                // place `pc` ones spread across the block so positions/bytes vary
                for k in 0..pc {
                    let idx = (k * 37) % nb;
                    let mut p = idx;
                    while words[p] != 0 { p = (p + 1) % nb; }
                    words[p] = 1;
                    bm[p >> 6] |= 1u64 << (p & 63);
                }
                let got = crate::ffi::Sink::new(nb, 8).expect("test").enc().answer(&BitsProd(&bm)).expect("test");
                let want = crate::ffi::Sink::new(nb, 8).expect("test").enc().answer(&crate::blocks::Blocks::dense(crate::pod::bytes(&words), 8)).expect("test");
                assert_eq!(pair(&got), pair(&want), "nb {nb} pc {pc}");
            }
        }
    }
}

#[cfg(test)]
mod incongruent_tests {
    use super::incongruent;
    // keys [0, 1] at step 3: (1 - 0) / 3 = 0 would read back as 0, so row 1 is named; a lattice of the block minimum passes
    #[test] fn a_key_off_the_step_lattice_is_named() {
        let bytes = |v: &[i64]| v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        assert_eq!(incongruent(&bytes(&[0, 1]), 8, 3), Some((1, 0)));
        assert_eq!(incongruent(&bytes(&[4, 7, 10, 1]), 8, 3), None);
        assert_eq!(incongruent(&bytes(&[4, 7, 10, 2]), 8, 3), Some((0, 2))); // the minimum 2 moves the lattice
    }
}
