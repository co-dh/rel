//! Test-only builders shared by the unit tests of more than one module (one copy each): the per-id writers the tests use
//! to make `ids` input, which the kernels themselves never need (they read ids and write through `ids::pack`'s peers).
use crate::by_width;

/// `v` stored as element `i` of `p` at the lane width `W`: `ids::lane`'s inverse; a narrow field is a read-modify-write of
/// its shared byte.
pub fn lane_put<const W: u32>(p: &mut [u8], i: usize, v: u64) {
    match W {
        0 => {}
        1 | 2 | 4 => {
            let (b, s, m) = (i * W as usize >> 3, (i * W as usize & 7) as u32, ((1u16 << W) - 1) as u8);
            p[b] = p[b] & !(m << s) | ((v as u8 & m) << s);
        }
        _ => { let k = W as usize / 8; p[i * k..i * k + k].copy_from_slice(&v.to_le_bytes()[..k]) }
    }
}

/// id `v` at index `i`, `w` bits each.
pub fn id_put(p: &mut [u8], w: u32, i: usize, v: u64) { by_width!(w, lane_put(p, i, v)) }

/// `Coc.encode 8` of `ws` as the `(meta, pack)` field bytes of its `foR`, the form a kernel's answer holds.
pub fn enc_words(ws: &[u64]) -> [alloc::vec::Vec<u8>; 2] {
    parts(&crate::ffi::Sink::new(ws.len(), 8).expect("test: Sink allocation").answer(&crate::blocks::Blocks::dense(crate::pod::bytes(ws), 8)).expect("test: Sink allocation"))
}
/// The `(meta, pack)` field bytes of a kernel's answer.
pub fn parts(o: &crate::lean::O) -> [alloc::vec::Vec<u8>; 2] { [0, 1].map(|i| o.borrow().field(i).bytes().to_vec()) }
/// A column of `n` words whose blocks are all smooth (`outliers` false), or each a run near 100000 under outliers of 0
/// every 50th row, which widen the block to the whole range (`outliers`).
pub fn column(n: usize, outliers: bool) -> alloc::vec::Vec<u64> {
    (0..n as u64).map(|i| if !outliers { 3 * i + 1 } else if i % 50 == 3 { 0 } else { 100000 + (i & 255) }).collect()
}

/// A hand-built `foR` column at block size `2^lg`: block `b` at width `blocks[b].0`, flagged where `blocks[b].1`, base
/// `base(b)`, residual `r(b, j)` (masked to the width) packed LSB first, `maxv` the block's largest row.
pub struct Hand { pub lg: u32, base: alloc::vec::Vec<i64>, maxv: alloc::vec::Vec<i64>, off: alloc::vec::Vec<u64>, z: alloc::vec::Vec<i64>,
                  width: alloc::vec::Vec<u8>, pack: alloc::vec::Vec<u8> }
impl Hand {
    pub fn new(lg: u32, blocks: &[(u8, bool)], base: impl Fn(usize) -> i64, r: impl Fn(usize, usize) -> u64) -> Hand {
        let blk = 1usize << lg;
        let (mut pack, mut off, mut maxv) = (alloc::vec::Vec::new(), alloc::vec::Vec::new(), alloc::vec::Vec::new());
        for (b, &(w, _)) in blocks.iter().enumerate() {
            let (at, wu, mask) = (pack.len(), w as usize, if w >= 64 { !0 } else { (1u64 << w) - 1 });
            off.push(at as u64);
            pack.resize(at + blk * wu / 8, 0);
            let mut mx = 0u64;
            for j in 0..blk {
                let v = r(b, j) & mask;
                mx = mx.max(v);
                for t in 0..wu { let bit = j * wu + t; pack[at + bit / 8] |= ((v >> t & 1) as u8) << (bit % 8) }
            }
            maxv.push(base(b).wrapping_add(mx as i64));
        }
        let k = blocks.len();
        Hand { lg, base: (0..k).map(&base).collect(), maxv, off, z: alloc::vec![0; k],
               width: blocks.iter().map(|&(w, f)| w | if f { crate::coc::NUL_FLAG } else { 0 }).collect(), pack }
    }
    /// The column's first `n` rows (a view of fewer blocks' rows than it holds where `n < mblk << lg`).
    pub fn coc(&self, n: usize) -> crate::coc::Coc<'_> {
        let meta = crate::coc::Meta { lg: self.lg, base: &self.base, maxv: &self.maxv, off: &self.off, bsum: &self.z, width: &self.width,
                                      step: 1, n, nblk: n.div_ceil(1 << self.lg), mblk: self.width.len() };
        crate::coc::Coc { meta, pack: &self.pack }
    }
}
/// xorshift64 of `(b, j)`: a residual stream every test can reproduce.
pub fn mix(b: usize, j: usize) -> u64 { let mut s = 0x9E37_79B9_7F4A_7C15u64 ^ ((b as u64) << 32 | j as u64); for _ in 0..3 { s ^= s << 13; s ^= s >> 7; s ^= s << 17 } s }
