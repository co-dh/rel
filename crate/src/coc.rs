#![forbid(unsafe_code)]
//! The read views of coc.rs's `coc`: metadata and the whole column.
use crate::pod::{self, Elt};

/// Bit 7 of a block's width byte: the block holds nulls in band (Lean `nulAt`). Free because a width is at most 64.
pub const NUL_FLAG: u8 = 0x80;
/// The width byte's residual width (Lean `widthAt`).
pub const WIDTH_MASK: u8 = 0x7f;

/// `coc_meta_view`: the 33*mblk + 32 byte buffer (the trailer: sumnul, sumn, lg, then the widths, then the step).
#[derive(Clone, Copy)]
pub struct Meta<'a> {
    pub base: &'a [i64], pub maxv: &'a [i64], pub off: &'a [u64], pub bsum: &'a [i64], pub width: &'a [u8],
    /// Lean `stepAt`: row `i` is `base + step * residual`, `1 <= step < 2^63`
    pub step: u64,
    /// the block size is `1 << lg`, `MIN_LG <= lg <= MAX_LG`
    pub lg: u32,
    /// slices are mblk long; nblk <= mblk is what n reaches
    pub n: usize, pub nblk: usize, pub mblk: usize,
}
#[derive(Clone, Copy)]
pub struct Coc<'a> { pub meta: Meta<'a>, pub pack: &'a [u8] }

impl<'a> Meta<'a> {
    /// Split the stored metadata into the per-block words, the three column words, and the widths and step.
    fn parts(m: &[u8]) -> Option<(&[u8], &[u64; 3], &[u8])> {
        let nb = m.len() / 33;
        if m.len() < 33 * nb + 32 { return None }
        let (head, tail) = m.split_at(32 * nb);
        let (words, tail) = tail.split_at(24);
        Some((head, pod::cast(words)?.try_into().ok()?, tail))
    }
    /// The word excluded from block sums and the stored row count, before any view truncation.
    pub fn sum_info(m: &[u8]) -> Option<(i64, u64)> {
        let (_, &[sumnul, sumn, _], _) = Self::parts(m)?;
        Some((sumnul as i64, sumn))
    }
    /// coc.rs; refuses a misaligned buffer, one shorter than `33 * (len / 33) + 32` where C reads past it, an `lg` outside
    /// `MIN_LG ..= MAX_LG` and a step outside `1 .. 2^63`
    pub fn new(m: &'a [u8], n: usize) -> Result<Self, ViewErr> {
        let (head, &[_, _, lg], tail) = Self::parts(m).ok_or(ViewErr::Meta)?;
        let nb = head.len() / 32;
        let (base, rest) = head.split_at(8 * nb);
        let (maxv, rest) = rest.split_at(8 * nb);
        let (off, bsum) = rest.split_at(8 * nb);
        if !(crate::MIN_LG as u64..=crate::MAX_LG as u64).contains(&lg) { return Err(ViewErr::Meta) }
        let (lg, n) = (lg as u32, n.min(nb << lg));
        // the step follows the widths, so it is unaligned
        let step = u64::from_le_bytes(tail[nb..nb + 8].try_into().map_err(|_| ViewErr::Meta)?);
        if step == 0 || step >= 1 << 63 { return Err(ViewErr::Meta) }
        Ok(Meta {
            base: pod::cast(base).ok_or(ViewErr::Meta)?, maxv: pod::cast(maxv).ok_or(ViewErr::Meta)?,
            off: pod::cast(off).ok_or(ViewErr::Meta)?, bsum: pod::cast(bsum).ok_or(ViewErr::Meta)?,
            width: &tail[..nb],
            step, lg,
            n, nblk: n.div_ceil(1 << lg), mblk: nb,
        })
    }
    /// coc.rs
    pub fn res_end(&self) -> usize {
        if self.mblk == 0 { 0 } else { self.off[self.mblk - 1] as usize + self.blk() * self.w(self.mblk - 1) as usize / 8 }
    }
    /// the block size
    pub fn blk(&self) -> usize { 1 << self.lg }
    /// Lean `widthAt`: block `b`'s residual width, the low seven bits of its width byte; every reader takes it here
    pub fn w(&self, b: usize) -> u8 { self.width[b] & WIDTH_MASK }
    /// Lean `nulAt`: block `b` holds nulls in band, residual 0 the null (Lean `foRNul`)
    pub fn nul(&self, b: usize) -> bool { self.width[b] & NUL_FLAG != 0 }
    /// coc.rs
    pub fn grid(&self, n: usize) -> bool { self.mblk == n.div_ceil(self.blk()) }
}
impl<'a> Coc<'a> {
    /// None unless the pack ends where the residuals do.
    pub fn attach(meta: Meta<'a>, pack: &'a [u8]) -> Option<Self> {
        (pack.len() == meta.res_end()).then_some(Coc { meta, pack })
    }
    /// coc.rs
    pub fn std(&self, n: usize) -> bool {
        let m = &self.meta;
        m.grid(n) && self.pack.len() == m.res_end() && (0..m.mblk).all(|b| m.w(b) <= 64)
    }
    /// coc.rs; off stays absolute into pack
    pub fn blocks(&self, b0: usize, b1: usize) -> Coc<'a> {
        let (m, k) = (&self.meta, b1 - b0);
        let n = m.n.saturating_sub(b0 << m.lg).min(k << m.lg);
        let meta = Meta { base: &m.base[b0..b1], maxv: &m.maxv[b0..b1], off: &m.off[b0..b1], bsum: &m.bsum[b0..b1],
                          width: &m.width[b0..b1], n, nblk: k, mblk: k, ..*m };
        Coc { meta, pack: self.pack }
    }
    /// coc.rs: block `b`'s first `nb` elements into `out`.
    pub fn decode_blk<T: Elt>(&self, b: usize, nb: usize, out: &mut [T]) {
        self.unpack_blk(b, nb, self.meta.base[b] as u64, self.meta.step, out)
    }
    /// Apply a base and step to the packed residuals, with wrapping arithmetic.
    pub(crate) fn unpack_blk<T: Elt>(&self, b: usize, nb: usize, base: u64, step: u64, out: &mut [T]) {
        let (mut w, out) = (self.meta.w(b), &mut out[..nb]);
        let at = self.meta.off[b] as usize;
        let p = &self.pack[at..at + self.meta.blk() * w as usize / 8];
        // an odd width decoded in one pass, the lanes never stored; the SIMD add has no multiply, so it is step 1's
        if !(step == 1 && crate::simd::res_unpack_add(p, w, nb, base, crate::pod::bytes_mut(out), size_of::<T>() as u32)) {
            let mut lb = crate::pod::Scr::<u64>::new();
            let p = lanes(p, &mut w, nb, crate::pod::bytes_mut(lb.uninit(self.meta.blk())));
            crate::by_width!(w, load_lanes::<T>(p, base, step, out))
        }
    }
}

impl Coc<'_> {
}

/// coc.rs's `COC_LOAD_SUB`: residuals of `W` < 8 bits, `8 / W` to a byte, the shift a literal per byte so the loop
/// vectorises.
pub fn load_sub<T: Elt, const W: u32>(p: &[u8], at: impl Fn(u64) -> u64, out: &mut [T]) {
    let (per, m, w) = (8 / W as usize, ((1u16 << W) - 1) as u8, W as usize);
    let g = out.len() / per;
    let mut whole = out.chunks_exact_mut(per);
    for (o, &v) in (&mut whole).zip(p) {
        for (s, x) in o.iter_mut().enumerate() { *x = T::wrap(at(((v >> (s * w)) & m) as u64)) }
    }
    let rest = whole.into_remainder();
    for (s, x) in rest.iter_mut().enumerate() { *x = T::wrap(at(((p[g] >> (s * w)) & m) as u64)) }
}

/// `at(residual)` of each residual of a block at the lane width `W` into `out`: a sub-byte lane by `load_sub`, a whole
/// one through `ids::unpack`'s chunked load.
#[inline(always)]
fn load_at<T: Elt, const W: u32>(p: &[u8], at: impl Fn(u64) -> u64, out: &mut [T]) {
    match W {
        1 | 2 | 4 => load_sub::<T, W>(p, at, out),
        _ => crate::ids::unpack::<W, T>(p, out, |_, o, r| *o = T::wrap(at(r as u64))),
    }
}
/// `base + step * residual` (wrapping, Lean `foRBits`) of each residual of a block at the lane width `W` into `out`. Step
/// 1 is a separate loop, so a column of step 1 pays no multiply.
#[inline(always)]
pub fn load_lanes<T: Elt, const W: u32>(p: &[u8], base: u64, step: u64, out: &mut [T]) {
    if step == 1 { load_at::<T, W>(p, |r| base.wrapping_add(r), out) }
    else { load_at::<T, W>(p, |r| base.wrapping_add(step.wrapping_mul(r)), out) }
}
/// coc.rs: the residuals of a block at a power-of-two width in place, else unpacked into `buf` (`blk * 8` bytes)
/// with `*w` raised to the lane it now has.
pub fn lanes<'b>(p: &'b [u8], w: &mut u8, nb: usize, buf: &'b mut [u8]) -> &'b [u8] {
    if *w & w.wrapping_sub(1) == 0 { return p }
    crate::simd::res_unpack(p, *w, nb, buf);
    *w = if *w < 8 { 8 } else { crate::bits::lane_width(*w) };
    buf
}

/// Why a metadata array and a pack are no column.
pub enum ViewErr { Meta, Pack { pack: usize, end: usize, mblk: usize } }
impl core::fmt::Display for ViewErr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ViewErr::Meta => f.write_str("the metadata array is not a column's 33 * nblk + 32 bytes with 6 <= lg <= 16 and 1 <= step < 2^63"),
            // coc.rs `coc_attach`'s text
            ViewErr::Pack { pack, end, mblk } => write!(f, "a Frame of Reference pack of {pack} bytes, where the residuals of {mblk} blocks end at {end}"),
        }
    }
}
/// Lean `Kernel.knoMin` of a `foR` column of `n` rows, from its metadata alone: every block's rows `base + step * r`, `r` in
/// its residual range (from 1 in a flagged block, whose residual 0 is the null), lie strictly inside the `i64` range, so none
/// is the word 2^63 (`Enc.NoMin`). Sufficient, not exact: `false` is "unknown". A malformed or short metadata is `false`,
/// as Lean's `lgOk`/`stepOk`/cover conjuncts are.
pub fn no_min(m: &[u8], n: usize) -> bool {
    Meta::new(m, n).is_ok_and(|m| m.n == n && (0..m.nblk).all(|b| {
        let (w, bs, s) = (m.w(b) as u32, m.base[b] as i128, m.step as i128);
        w < 64 && bs + if m.nul(b) { s } else { 0 } > -(1i128 << 63) && bs + s * ((1i128 << w) - 1) < 1i128 << 63
    }))
}
/// coc.rs `coc_view` over slices: `mv`, `pv` as a column of at most `n` elements (cut to what the blocks hold).
pub fn view<'a>(mv: &'a [u8], pv: &'a [u8], n: usize) -> Result<Coc<'a>, ViewErr> {
    let m = Meta::new(mv, n)?;
    Coc::attach(m, pv).ok_or(ViewErr::Pack { pack: pv.len(), end: m.res_end(), mblk: m.mblk })
}

#[cfg(test)]
mod tests {
    use crate::BLK;
    // decode_blk at every width 0..=64 and element type against B8's scalar unpack plus the base, on a block of
    // random residuals
    fn check<T: crate::pod::Elt + PartialEq + core::fmt::Debug>(s: u64) { for step in [1u64, 3, 0x1_0000_0001] { check_at::<T>(s, step) } }
    fn check_at<T: crate::pod::Elt + PartialEq + core::fmt::Debug>(mut s: u64, step: u64) {
        for w in 0..=64u8 {
            let pack: Vec<u8> = (0..BLK * w as usize / 8).map(|_| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s as u8 }).collect();
            let base = [s as i64]; let (z, off, width) = ([0i64], [0u64], [w]);
            let meta = super::Meta { lg: crate::DEFAULT_LG, base: &base, maxv: &z, off: &off, bsum: &z, width: &width,
                                     step, n: BLK, nblk: 1, mblk: 1 };
            let c = super::Coc { meta, pack: &pack };
            for nb in [1, 7, 63, 64, 1023, 1024] {
                let mut got = vec![T::wrap(0x5A); nb];
                c.decode_blk(0, nb, &mut got);
                let want: Vec<T> = (0..nb).map(|i| T::wrap((s as u64).wrapping_add(step.wrapping_mul(res_get(&pack, w, i))))).collect();
                assert_eq!(got, want, "w {w} nb {nb} step {step}");
            }
        }
    }
    /// residual i of a block at width w, bit by bit
    fn res_get(p: &[u8], w: u8, i: usize) -> u64 {
        (0..w as usize).map(|k| { let bit = i * w as usize + k; ((p[bit / 8] >> (bit % 8)) & 1) as u64 }).enumerate()
            .fold(0, |a, (k, b)| a | b << k)
    }
    #[test] fn decode_blk_every_width() { check::<u8>(1); check::<i16>(2); check::<i32>(3); check::<i64>(4) }
    // expected values: coc.rs's coc_attach (aborts) and coc_meta_view at 152d98f
    #[test] fn attach_refuses_what_c_aborts_on() {
        let (z, off, width) = ([0i64], [0u64], [8u8]);
        let meta = super::Meta { lg: crate::DEFAULT_LG, base: &z, maxv: &z, off: &off, bsum: &z, width: &width, step: 1, n: 1, nblk: 1, mblk: 1 };
        let res = BLK; // one block of width 8
        assert!(super::Coc::attach(meta, &vec![0u8; res]).is_some());
        assert!(super::Coc::attach(meta, &vec![0u8; res + 8]).is_none());
    }
    #[test] fn meta_new_refuses_a_misaligned_or_short_buffer() {
        let mut v = vec![0u64; 9];
        v[4] = i64::MIN as u64;
        v[5] = 17; // stored rows
        v[6] = 10; // lg
        let b = crate::pod::bytes_mut(&mut v);
        b[57] = 1; // step, after one width byte
        assert!(super::Meta::new(&b[..65], 1).is_ok()); // 33 + 32
        assert_eq!(super::Meta::sum_info(&b[..65]), Some((i64::MIN, 17)));
        assert!(super::Meta::new(&b[1..66], 1).is_err());
        assert!(super::Meta::new(&b[..40], 1).is_err());
        b[57] = 3;
        assert_eq!(super::Meta::new(&b[..65], 1).map(|m| m.step).ok(), Some(3));
        b[57] = 0;
        assert!(matches!(super::Meta::new(&b[..65], 1), Err(super::ViewErr::Meta)));
    }
}
