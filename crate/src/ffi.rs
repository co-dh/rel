//! The `#[repr(C)]` column and encoder structs the block encoder and the pool workers share, and the helpers the
//! `ffi/*.rs` exports call. No symbol leaves the object from here: the Lean externs are in `ffi/*.rs`.
use alloc::{format, string::String};
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use core::slice;
use core::sync::atomic::{AtomicI32, AtomicUsize};


use crate::{c, lean};


use crate::DEFAULT_LG;

use crate::enc::{EncMeta, EncPack, Producer};
use crate::blocks::Grid;
use crate::enc;

/// A column's arrays and counts as raw pointers (`coc` of the C it replaced).
#[repr(C)]
pub struct CCoc {
    pub base: *mut i64, pub maxv: *mut i64, pub width: *mut u8, pub off: *mut u64, pub bsum: *mut i64,
    pub sumnul: *mut i64, pub sumn: *mut u64, pub pack: *mut u8,
    pub n: usize, pub nblk: usize, pub packbytes: usize, pub mblk: usize,
}
impl CCoc {
    /// The block size exponent, read from the metadata trailer the `sumnul` slot points into (two words on). A view with no
    /// trailer has no block size, so there is no default to answer with: it aborts naming the slot.
    #[inline(always)]
    pub fn lg(&self) -> u32 { assert!(!self.sumnul.is_null(), "qlean coc view: no metadata trailer (null sumnul), so no block size lg"); unsafe { *self.sumnul.add(2) as u32 } }
}

/// The context `c::run_map` hands the pool worker (`qlean_pass` of the C it replaced).
#[repr(C)]
pub struct CPass {
    pub a: *const core::ffi::c_void, pub b: *const core::ffi::c_void, pub c: *const core::ffi::c_void,
    pub o: *mut core::ffi::c_void,
    pub n: usize, pub at: usize, pub r#priv: usize,
    pub nul: i64,
    pub op: u8, pub cls: u8, pub shape: u8,
}

pub const _: () = assert!(size_of::<CCoc>() == 96);
pub const _: () = assert!(size_of::<CPass>() == 72);






/// Safety: `p` is null or valid for `n` reads of `T` during `'a`.
pub unsafe fn sl<'a, T>(p: *const T, n: usize) -> &'a [T] {
    if p.is_null() || n == 0 { &[] } else { unsafe { slice::from_raw_parts(p, n) } }
}
/// Safety: `p` is null or valid for `n` writes of `T` during `'a`, and nothing else aliases it.
pub unsafe fn sl_mut<'a, T>(p: *mut T, n: usize) -> &'a mut [T] {
    if p.is_null() || n == 0 { &mut [] } else { unsafe { slice::from_raw_parts_mut(p, n) } }
}





// ---- Column (a) scaffold: the mirrors its shims take, asserted by `QRS_ASSERT_COLA` (structural.rs). ----

/// A source of blocks: callbacks take the struct as `void *`.
#[repr(C)]
pub struct CSrc {
    pub ctx: *mut c_void, pub open: Option<unsafe extern "C" fn(*const c_void) -> *mut c_void>,
    pub at: Option<unsafe extern "C" fn(*const c_void, *mut c_void, usize, usize) -> *const c_void>,
    pub close: Option<unsafe extern "C" fn(*const c_void, *mut c_void)>, pub bad: *mut c_int,
}
/// The encoder's state (the `coc_enc` of the C it replaced). The lean objects are opaque here; `lb` and `over` are plain
/// words, read through `AtomicUsize::from_ptr` by whoever fills A16.
#[repr(C)]
pub struct CEnc {
    pub src: *const CSrc, pub n: usize, pub width: usize,
    pub blk: Option<unsafe extern "C" fn(*mut c_void, usize, *const c_void, usize)>,
    pub c: CCoc, pub meta: *mut c_void, pub pack: *mut c_void,
    pub out: *mut u8, pub planned: c_int, pub below: usize, pub lb: usize, pub over: c_int,
}
impl CEnc {
    /// Block `b`'s meta-pass view: its slots of `c`'s four arrays, which `coc_enc_open` set up.
    /// Safety: `self` is an open encoder, `b < c.mblk`, no other view of `b` alive.
    pub unsafe fn meta_blk<'a>(&mut self, b: usize) -> EncMeta<'a> {
        let (c, step) = (&self.c, unsafe { self.step() });
        unsafe { EncMeta { b, base: &mut *c.base.add(b), maxv: &mut *c.maxv.add(b), width: &mut *c.width.add(b), bsum: &mut *c.bsum.add(b), step, floor: 0 } }
    }
    /// The step the metadata records, after its `mblk` width bytes (unaligned). Safety: `self` is an open encoder.
    unsafe fn step(&self) -> u64 { u64::from_le(unsafe { self.c.width.add(self.c.mblk).cast::<u64>().read_unaligned() }) }
    /// Block `b`'s pack view after its meta step, its residuals at `res`: the `nb` elements' `ceil(nb * width / 8)` residual
    /// bytes, or with `whole` the full `blk * width / 8` (`move_pack` copies a whole block). Safety: as `meta_blk`, `res`
    /// large enough.
    unsafe fn pack_at<'a>(&self, b: usize, nb: usize, whole: bool, res: *mut u8) -> EncPack<'a> {
        let c = &self.c;
        unsafe {
            let (base, w) = (*c.base.add(b), *c.width.add(b));
            EncPack { nb, base, width: w, step: self.step(), res: sl_mut(res, (if whole { 1usize << c.lg() } else { nb } * (w & crate::coc::WIDTH_MASK) as usize).div_ceil(8)) }
        }
    }
    /// Block `b` packed in the meta pass, into `st`: its full residual room (`Meta::offsets`' share; the bytes past
    /// the packed residuals zeroed, as `coc_enc_layout` zeroes a short last block's).
    /// The answer is the `pack` of `move_blk` and `Scatter::write`, which reads the block's width when it is called, so it
    /// is called after block `b`'s meta step.
    /// `None` where the allocator has not got the block's room: the error is left in `st.err` and the block writes nothing.
    unsafe fn stage<'a>(&'a self, b: usize, nb: usize, st: &'a mut Staged<'_>) -> impl FnOnce(bool) -> Option<EncPack<'a>> + 'a {
        move |whole| unsafe {
            let w = *self.c.width.add(b) & crate::coc::WIDTH_MASK;
            let room = (1usize << self.c.lg()) * w as usize / 8;
            let res = st.room(room)?;
            // a test build poisons the room, so a byte no packer writes shows in the answer instead of the arena's last pass
            #[cfg(test)] res.fill(0xA5);
            // every packer writes the first ⌈nb·w/8⌉ bytes whole (`pack_block`, `res_pack`'s masked stores, `bits_blk`), and
            // `move_pack` the whole room: only a short block's rest is zeroed, where zeroing every room cost a memset a block
            res[if whole { room } else { (nb * w as usize).div_ceil(8).min(room) }..].fill(0);
            Some(self.pack_at(b, nb, whole, res.as_mut_ptr()))
        }
    }
    /// A `Staged` block copied to where `coc_enc_layout` put block `b`. Safety: after `coc_enc_layout`, `st` block `b`'s.
    unsafe fn place(&mut self, b: usize, st: &Staged<'_>) {
        unsafe { sl_mut(self.c.pack.add(*self.c.off.add(b) as usize), st.res.len()).copy_from_slice(&st.res) }
    }
}
/// A block a `Sink`'s meta pass packed, kept until the layout says where it goes, so its producer runs once: its residuals,
/// a room of the pass's `Arena`.
/// `err`: the room the block's step could not get, or the row it refused (`Sink::no_min`), which fails the pass.
pub struct Staged<'a> { arena: &'a Arena, res: &'a mut [u8], err: Option<String> }
impl Staged<'_> {
    /// `n` bytes of the arena as the block's residuals; `None`, the error left in `err`, where the arena has not got them.
    fn room(&mut self, n: usize) -> Option<&mut [u8]> {
        match self.arena.room(n) { Ok(r) => { self.res = r; Some(&mut *self.res) } Err(e) => { self.err = Some(e); None } }
    }
}
/// The rooms of one `Sink::staged` pass, cut from one allocation by a bump counter. The allocation is kept for the next
/// pass (`ARENA`): a malloc and a free a block, and the first touch of fresh pages every pass, cost more than the packing.
pub struct Arena { buf: alloc::vec::Vec<u8>, at: *mut u8, used: AtomicUsize }
/// The last pass's arena, taken by the next: one allocation, so a pass running beside it allocates its own.
static ARENA: core::sync::atomic::AtomicPtr<alloc::vec::Vec<u8>> = core::sync::atomic::AtomicPtr::new(null_mut());
impl Arena {
    /// An arena of at least `cap` bytes: the kept one where it is large enough.
    fn take(cap: usize) -> Result<Arena, String> {
        let kept = ARENA.swap(null_mut(), core::sync::atomic::Ordering::AcqRel);
        // Safety: `ARENA` holds null or a `Box` that `drop` leaked into it, and the swap made it this pass's alone
        let mut buf = match (!kept.is_null()).then(|| unsafe { *alloc::boxed::Box::from_raw(kept) }) {
            Some(v) if v.len() >= cap => v,
            _ => crate::pod::try_uninit::<u8>("Sink", "the staged blocks' arena", cap)?,
        };
        Ok(Arena { at: buf.as_mut_ptr(), buf, used: AtomicUsize::new(0) })
    }
    /// `n` bytes no other room of this pass shares, or the error naming them.
    fn room<'a>(&'a self, n: usize) -> Result<&'a mut [u8], String> {
        let k = self.used.fetch_add(n, core::sync::atomic::Ordering::Relaxed);
        if k + n > self.buf.len() { return Err(format!("Sink: the staged arena of {} bytes has no room of {n} bytes at {k}", self.buf.len())) }
        // Safety: `k .. k + n` lies in `buf`, and the counter gives each byte to one room
        Ok(unsafe { sl_mut(self.at.add(k), n) })
    }
}
impl Drop for Arena {
    fn drop(&mut self) {
        let old = ARENA.swap(alloc::boxed::Box::into_raw(alloc::boxed::Box::new(core::mem::take(&mut self.buf))), core::sync::atomic::Ordering::AcqRel);
        // two passes ending together: the last one's is kept
        // Safety: as `take`'s
        if !old.is_null() { drop(unsafe { alloc::boxed::Box::from_raw(old) }) }
    }
}
/// A symbol: its bytes and length.
#[repr(C)]
pub struct CSym { pub p: *const u8, pub len: usize }
/// One pass of a fused chain.
#[repr(C)]
pub struct CStage {
    pub f: Option<unsafe extern "C" fn(usize, usize, *const CPass)>, pub p: CPass, pub asrc: u8, pub bsrc: u8, pub osrc: u8,
    pub abits: u16, pub bbits: u16, pub obits: u16, pub bytewise: u8,
}
pub const _: () = assert!(size_of::<CSrc>() == 40 && size_of::<CEnc>() == 184);
pub const _: () = assert!(size_of::<CSym>() == 16 && size_of::<CStage>() == 96);
impl CPass {
}
impl CStage {
}
impl CCoc {
}


// ---- K10: the chain's stage table and builder (ew.rs `ew_stage_worker`, `ew_chain_build`) and the statistics fold ----

impl CCoc {
}



// ---- K24: coc.rs, 764-816, the one writer of an answer column: `Sink` (coc plan §3) ----
// A sink writes its column a block of its grid at a time on the pool, in the form it was opened in. Its blocks come from
// an `enc::Producer` (a `Blocks` source, a kernel's fill, whole blocks it `take`s) or from a step that writes the block
// itself (`each`). Allocation of the scratch is fallible: the error names the bytes, and reaches Lean as `Except.error`
// (or stops the run, at an export whose Lean type has no error).

/// coc.rs `coc_meta_view`: the five sections and the trailer over `metabytes` bytes at `m`, the count cut to what they hold.
pub unsafe fn meta_view(m: *mut u8, metabytes: usize, n: usize) -> CCoc {
    let nblk = metabytes / 33;
    unsafe {
        let lg = *m.add(32 * nblk + 16).cast::<u64>();
        assert!((crate::MIN_LG as u64..=crate::MAX_LG as u64).contains(&lg), "qlean: a column's block size lg {lg} is outside 6 ..= 16");
        let (lg, n) = (lg as u32, n.min(nblk << lg));
        CCoc { base: m.cast(), maxv: m.add(8 * nblk).cast(), off: m.add(16 * nblk).cast(), bsum: m.add(24 * nblk).cast(),
               sumnul: m.add(32 * nblk).cast(), sumn: m.add(32 * nblk + 8).cast(), width: m.add(32 * nblk + 24), pack: null_mut(),
               n, nblk: n.div_ceil(1 << lg), packbytes: 0, mblk: nblk }
    }
}

/// coc.rs `coc_enc_open`: the metadata sarray the meta pass fills.
/// A failure leaves the encoder for `enc_free`, which frees every non-null part.
pub unsafe fn qrs_coc_enc_open(s: *mut CEnc, n: usize, width: usize) -> Result<(), String> {
    unsafe {
        let (nblk, msz) = (n.div_ceil(1 << DEFAULT_LG), 33 * n.div_ceil(1 << DEFAULT_LG) + 32);
        core::ptr::write_bytes(s, 0, 1);
        (*s).n = n;
        (*s).width = width;
        // a size the allocator refuses is an `Err` here, since the Lean allocation aborts; `black_box` keeps the unused
        // block from being optimised away with its success assumed
        core::hint::black_box(crate::pod::try_uninit::<u8>("Sink", "the encoder's block metadata", msz)?);
        let meta = lean::alloc_sarray(1, msz, msz);
        // the trailer's block size, which every reader of this metadata (the encoder's own view first) takes its grid from
        lean::sarray_cptr(meta).add(32 * nblk + 16).cast::<u64>().write(DEFAULT_LG as u64);
        // unaligned, being after the widths; step 1 unless `Sink::step` sets another
        lean::sarray_cptr(meta).add(33 * nblk + 24).cast::<u64>().write_unaligned(1u64.to_le());
        (*s).meta = meta.cast();
        (*s).c = meta_view(lean::sarray_cptr(meta), msz, n);
        Ok(())
    }
}
/// coc.rs `coc_enc_plan`: between the two passes, the offsets; answers the encoded column's whole size. Once per encoder.
pub unsafe extern "C" fn qrs_coc_enc_plan(s: *mut CEnc) -> usize {
    unsafe {
        let nblk = (*s).c.nblk;
        if (*s).planned == 0 {
            (*s).planned = 1;
            (*s).c.packbytes = crate::coc::Meta::offsets((*s).c.lg(), sl((*s).c.width, nblk), nblk, sl_mut((*s).c.off, nblk)) as usize;
        }
        lean::sarray_size((*s).meta.cast()) + (*s).c.packbytes
    }
}
/// coc.rs `coc_enc_layout`: the trailer, then the pack.
pub unsafe extern "C" fn qrs_coc_enc_layout(s: *mut CEnc) {
    unsafe {
        let (nblk, n, width) = ((*s).c.nblk, (*s).n, (*s).width);
        // the trailer is the column's, so it is written here and not inside a block slice
        *(*s).c.sumnul = enc::coc_sumnul(width);
        *(*s).c.sumn = n as u64;
        qrs_coc_enc_plan(s);
        let at = (*s).c.packbytes;
        let pack = lean::alloc_sarray(1, at, at);
        (*s).pack = pack.cast();
        (*s).c.pack = lean::sarray_cptr(pack);
        // a short last block reserves a full block's room and packs only `n % blk` residuals into it; the rest is written
        // here, so equal columns are equal bytes
        if n % (1 << (*s).c.lg()) != 0 { core::ptr::write_bytes((*s).c.pack.add(*(*s).c.off.add(nblk - 1) as usize), 0, at - *(*s).c.off.add(nblk - 1) as usize) }
    }
}
/// Whatever a failed pass leaves: every part allocated so far.
pub unsafe fn enc_free(s: *mut CEnc) {
    unsafe {
        if !(*s).meta.is_null() { lean::dec((*s).meta.cast()) }
        if !(*s).pack.is_null() { lean::dec((*s).pack.cast()) }
    }
}

/// `Sink::direct`'s gain is the staged room it spares, an allocation and a copy of 128 bytes a block per bit of width; its
/// cost, a serial pass over every block's ends. Below this mean width (512 bytes a block) the pass is not repaid.
const DIRECT_BITS: usize = 4;
/// The blocks `Sink::direct` reads the width off.
const PROBES: usize = 16;
/// The writer of one answer column (coc plan §3): its grid and the encoder state its passes fill. Dropped
/// unfinished (a size test failed), it frees what it allocated.
pub struct Sink { pub e: CEnc, g: Grid, enc: bool, no_min: Option<String>, ord: enc::Order, fail: AtomicUsize }
/// A pass's step: block `b` (elements `lo .. lo + nb`) of the sink `e`, with the worker's block buffer (`16 << lg` bytes).
pub type Step<'a> = &'a (dyn Fn(*mut CEnc, usize, usize, usize, &mut [u8]) + Sync);
/// `fail`: the most bytes a worker's buffer asked for and did not get (0: none).
struct Pass<'a> { step: Step<'a>, g: Grid, sized: bool, fail: &'a AtomicUsize }
/// coc.rs `src_run`: the blocks `[b0, b1)` through the step; a worker writes only what its block owns (its metadata
/// entries, its bytes at off[b]), so any pass may be split.
unsafe extern "C" fn sink_run(b0: usize, b1: usize, p: *const CPass) {
    use core::sync::atomic::Ordering::SeqCst;
    unsafe {
        let (s, job) = ((*p).o.cast::<CEnc>(), &*(*p).a.cast::<Pass>());
        let lg = job.g.lg;
        let Ok(mut buf) = crate::pod::try_uninit::<crate::pod::Line>("Sink", "a worker's block buffer", (16usize << lg).div_ceil(64)) else {
            job.fail.fetch_max(16 << lg, SeqCst);
            return;
        };
        let (lb, over) = (AtomicUsize::from_ptr(&raw mut (*s).lb), AtomicI32::from_ptr(&raw mut (*s).over));
        // the meta pass under a size test stops once the blocks it has sized already reach it: each block's residuals are a
        // part of the total `qrs_coc_enc_plan` would answer, so their sum is a lower bound
        let mut mine = 0usize;
        for b in b0..b1 {
            let (lo, nb) = job.g.span(b);
            (job.step)(s, b, lo, nb, crate::pod::bytes_mut(&mut buf));
            if !job.sized { continue }
            mine += (1usize << lg) * (*(*s).c.width.add(b) & crate::coc::WIDTH_MASK) as usize / 8;
            if (b - b0) % 16 == 15 {
                if lb.fetch_add(mine, SeqCst) + mine >= (*s).below { over.store(1, SeqCst) }
                mine = 0;
                if over.load(SeqCst) != 0 { break }
            }
        }
        if job.sized { lb.fetch_add(mine, SeqCst); }
    }
}
impl Drop for Sink { fn drop(&mut self) { unsafe { enc_free(&mut self.e) } } }
impl Sink {
    /// `n` elements of `width` bytes: coc.rs `coc_enc_open`.
    pub fn new(n: usize, width: usize) -> Result<Sink, String> {
        let mut s = Sink { e: unsafe { core::mem::zeroed() }, g: Grid { n, lg: DEFAULT_LG }, enc: false, no_min: None, ord: enc::Order::SIGNED, fail: AtomicUsize::new(0) };
        unsafe { qrs_coc_enc_open(&mut s.e, n, width)? }
        Ok(s)
    }
    /// `step` over every block on the pool; `sized` makes it the sizing pass of the size test. The error where a worker's
    /// buffer could not be allocated.
    pub fn each(&mut self, sized: bool, cost: u32, step: Step) -> Result<(), String> {
        let job = Pass { step, g: self.g, sized: sized && self.e.below != 0, fail: &self.fail };
        let p = CPass { a: (&raw const job).cast(), b: core::ptr::null(), c: core::ptr::null(), o: (&raw mut self.e).cast(), n: self.g.n, at: 0,
                        r#priv: 0, nul: 0, op: 0, cls: 0, shape: 0 };
        unsafe { c::pool()(sink_run, self.g.nblk(), cost, self.e.width << self.g.lg, &p) };
        match self.fail.load(core::sync::atomic::Ordering::SeqCst) { 0 => Ok(()), k => Err(format!("Sink: cannot allocate {k} bytes for a worker's block buffer")) }
    }
    /// The column `p` denotes, as the Lean answer (`(meta, pack)`), its null rows the set bits of `nul` (Lean
    /// `Coc.encodeAt`'s `nul`; empty: none); with `shrinks`, `None` where the encoded form is not smaller than the
    /// `n * width` dense bytes it replaces (`Enc.shrinks`, `CLAUDE.md`'s "nothing is encoded that the encoding does not shrink").
    pub fn write_nul<P: Producer + ?Sized>(mut self, p: &P, shrinks: bool, nul: &[u8]) -> Result<Option<lean::O>, String> {
        let (w, n) = (self.e.width, self.g.n);
        let below = if shrinks { n * w } else { usize::MAX };
        // what the residuals may come to before the size test is already failed, the metadata being fixed
        let msz = unsafe { lean::sarray_size(self.e.meta.cast()) };
        if below != usize::MAX { if below <= msz { return Ok(None) } self.e.below = below - msz }
        let no_min = self.no_min.take();
        // the size test stops the pass early, which would leave a block unchecked and answer `None`
        assert!(!shrinks || no_min.is_none(), "qlean Sink: a no_min write ({no_min:?}) with a size test");
        let o = self.ord;
        if !shrinks && nul.is_empty() && !o.u && self.direct(p, no_min.as_deref())? { return Ok(Some(self.finish())) }
        if self.staged(crate::QLEAN_COST_ARITH, below, &|s, b, lo, nb, buf, st| unsafe {
            let bad = enc::move_blk(p, &mut (*s).meta_blk(b), (*s).stage(b, nb, &mut *st), || p.block(b, lo, nb, w, buf), nb, w, nul, lo, no_min.is_some(), o);
            if let (Some(i), Some(what)) = (bad, &no_min) { st.err = Some(format!("{what}: row {i} holds the word {}, which a nullable column reads as null", o.word())) }
        })?.is_none() { return Ok(None) }
        Ok(Some(self.finish()))
    }
    /// `write_nul` where `p` knows every block's ends (`Producer::ends`): the offsets first, then each block written into
    /// its place, nothing staged; the rows' own min and max are still taken and held against them. `false`, nothing laid
    /// out, where a block's ends are unknown, a `checked` block holds the word 2^63 (the staged pass names its row), or
    /// the blocks are too narrow to be worth it (`DIRECT_BITS`). A producer of bounds (`Producer::bound`) lays every
    /// block out at its bound's width, its rows' own ends then held within the bound; a row holding 2^63 under `no_min`
    /// is the error `no_min`'s staged pass names, the least such row.
    fn direct<P: Producer + ?Sized>(&mut self, p: &P, no_min: Option<&str>) -> Result<bool, String> {
        let (nblk, checked) = (self.g.nblk(), no_min.is_some());
        // a producer of bounds writes every block at its bound's width whatever the width: the bytes, not only the speed,
        // depend on the choice, so no probe decides it
        let env = nblk > 0 && p.bound(0).is_some();
        let known = |b| if env { p.bound(b) } else { p.ends(b).filter(|k| !(checked && k.0 == i64::MIN)) };
        let step = unsafe { self.e.step() };
        let width_of = move |(mn, mx): (i64, i64)| crate::bits::width_for((mx as u64).wrapping_sub(mn as u64) / step);
        // decided before the allocation and the pass over every block, on blocks spread over the column, its first and last
        // among them: most producers know no block, and a block of constants or a few bits leaves almost nothing to copy
        if !env {
            let (m, mut bits) = (nblk.min(PROBES), 0);
            for i in 0..m {
                let Some(k) = known(i * (nblk - 1) / (m - 1).max(1)) else { return Ok(false) };
                bits += width_of(k) as usize;
            }
            let narrow = bits < DIRECT_BITS * m;
            #[cfg(test)] let narrow = narrow && !enc::NARROW.get();
            if narrow { return Ok(false) }
        }
        // every block's ends on the pool, two words a block; the first block found unknown, `usize::MAX` where none is
        let (mut ends, unknown) = (crate::pod::zeros::<i64>("Sink", "the blocks' ends", 2 * nblk)?, AtomicUsize::new(usize::MAX));
        c::run_map(c::pool(), crate::pod::bytes_mut(&mut ends), nblk, 16, crate::QLEAN_COST_ARITH, self.e.width << self.g.lg, &|b0, _, o| {
            for (b, e) in (b0..).zip(crate::pod::cast_mut::<i64>(o).expect("Sink: an end pair is two words").chunks_exact_mut(2)) {
                match known(b) { Some(k) => e.copy_from_slice(&[k.0, k.1]), None => { unknown.fetch_min(b, core::sync::atomic::Ordering::Relaxed); return } }
            }
        });
        if unknown.into_inner() != usize::MAX { return Ok(false) }
        let ends: alloc::vec::Vec<(i64, i64)> = ends.chunks_exact(2).map(|e| (e[0], e[1])).collect();
        // the offsets read the widths alone; a fall back to the staged pass writes every entry again
        for (b, &e) in ends.iter().enumerate() { unsafe { *self.e.meta_blk(b).width = width_of(e) } }
        unsafe { qrs_coc_enc_layout(&mut self.e) };
        let (w, wrong, held) = (self.e.width, AtomicUsize::new(usize::MAX), AtomicUsize::new(usize::MAX));
        self.each(false, crate::QLEAN_COST_ARITH, &|s, b, lo, nb, buf| unsafe {
            let (known, c) = (ends[b], &(*s).c);
            let (planned, at) = (width_of(known), c.pack.add(*c.off.add(b) as usize));
            // a block of any other width would run into its neighbour's room
            let pack = |whole| (*c.width.add(b) == planned).then(|| (*s).pack_at(b, nb, whole, at));
            let mut m = (*s).meta_blk(b);
            if env { m.floor = planned }
            let bad = enc::move_blk(p, &mut m, pack, || p.block(b, lo, nb, w, buf), nb, w, &[], lo, checked, enc::Order::SIGNED);
            let (mn, mx, wd) = (*c.base.add(b), *c.maxv.add(b), *c.width.add(b));
            // only a bound lets a block holding 2^63 through to here
            if let Some(i) = bad { held.fetch_min(i, core::sync::atomic::Ordering::SeqCst); }
            if bad.is_some() || wd != planned || if env { mn < known.0 || mx > known.1 } else { (mn, mx) != known } {
                wrong.fetch_min(b, core::sync::atomic::Ordering::SeqCst);
            }
        })?;
        let (b, i) = (wrong.into_inner(), held.into_inner());
        if let (true, Some(what)) = (i != usize::MAX, no_min) { return Err(format!("{what}: row {i} holds the word {}, which a nullable column reads as null", self.ord.word())) }
        if b != usize::MAX { return Err(format!("Sink: block {b}'s rows do not {} {:?} its producer gave", if env { "lie within the bound" } else { "have the ends" }, ends[b])) }
        #[cfg(test)] enc::DIRECT.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        Ok(true)
    }
    /// One `Staged` a block of the grid, its rooms cut from `arena`.
    fn staging<'a>(&self, arena: &'a Arena) -> Result<alloc::vec::Vec<Staged<'a>>, String> {
        crate::pod::collect_of("Sink", "the staging table", self.g.nblk(), (0..self.g.nblk()).map(|_| Staged { arena, res: &mut [], err: None }))
    }
    /// The one pass of an encoded form: `step` writes block `b`'s metadata and packs it into the `Staged` it is handed, then
    /// `lay`. A block's pack goes at the prefix sum of every earlier block's widths, known only after every meta step, so
    /// staging it while its elements are at hand is what spares a second pass computing them again.
    pub fn staged(&mut self, cost: u32, below: usize, step: &(dyn Fn(*mut CEnc, usize, usize, usize, &mut [u8], &mut Staged<'_>) + Sync)) -> Result<Option<()>, String> {
        // a room is at most a block of 64-bit residuals (`bits::width_for`)
        let arena = Arena::take(self.g.nblk() * self.g.blk() * 8)?;
        let mut st = self.staging(&arena)?;
        let sp = st.as_mut_ptr() as usize;
        // each block's `Staged` is that block's alone, as its metadata entries are
        self.each(true, cost, &|s, b, lo, nb, buf| step(s, b, lo, nb, buf, unsafe { &mut *(sp as *mut Staged).add(b) }))?;
        if let Some(e) = st.iter_mut().find_map(|t| t.err.take()) { return Err(e) }
        self.lay(&st, below)
    }
    /// The layout of a column whose blocks are staged in `st`, each copied to its place; `None`, and nothing laid out, where
    /// the size test fails (`over`, or a size at or past `below`).
    fn lay(&mut self, st: &[Staged<'_>], below: usize) -> Result<Option<()>, String> {
        if self.e.over != 0 || unsafe { qrs_coc_enc_plan(&mut self.e) } >= below { return Ok(None) }
        unsafe { qrs_coc_enc_layout(&mut self.e) };
        let sp = st.as_ptr() as usize;
        self.each(false, crate::QLEAN_COST_COPY, &|s, b, _, _, _| unsafe { (*s).place(b, &*(sp as *const Staged).add(b)) })?;
        Ok(Some(()))
    }
    /// `write_nul` with no size test and no null: the answer of a kernel whose form is decided.
    pub fn answer<P: Producer + ?Sized>(self, p: &P) -> Result<lean::O, String> { self.answer_nul(p, &[]) }
    /// `answer` of a column whose null rows are the set bits of `nul` (`write_nul`).
    pub fn answer_nul<P: Producer + ?Sized>(self, p: &P, nul: &[u8]) -> Result<lean::O, String> {
        Ok(self.write_nul(p, false, nul)?.expect("qlean Sink: a write with no size test has an answer"))
    }
    /// The `u1` Frame of Reference column of `n` booleans, Lean `Coc.encodeAt lgEnc 1 _ false` of their 0/1 bytes, a block
    /// at a time: `f(lo, hi, o)` sets in the zeroed `o` the bits of elements `lo .. hi` that hold. A mixed block's
    /// residuals are its bitmap at width 1; an all-0 or all-1 block is width 0 at base 0 or 1 and stores no residual.
    pub fn bools(mut self, cost: u32, f: &(dyn Fn(usize, usize, &mut [u8]) + Sync)) -> Result<lean::O, String> {
        assert!(self.e.width == 1 && unsafe { self.e.step() } == 1, "qlean Sink::bools: a sink of {}-byte elements at step {} is not a u1 Frame of Reference", self.e.width, unsafe { self.e.step() });
        let blk = self.g.blk();
        self.staged(cost, usize::MAX, &|s, b, lo, nb, _, st| {
            let Some(res) = st.room(blk / 8) else { return };
            res.fill(0);
            f(lo, lo + nb, &mut res[..nb.div_ceil(8)]);
            if nb & 7 != 0 { res[nb >> 3] &= (1u8 << (nb & 7)) - 1 }
            let pc = res.iter().map(|x| x.count_ones() as usize).sum::<usize>();
            let mixed = pc != 0 && pc != nb;
            let m = unsafe { (*s).meta_blk(b) };
            (*m.base, *m.maxv, *m.bsum, *m.width) = ((pc == nb) as i64, (pc != 0) as i64, pc as i64, mixed as u8);
            if !mixed { st.res = &mut [] }
        })?.expect("qlean Sink::bools: a write with no size test has an answer");
        Ok(self.finish())
    }
    /// The finished parts as the form's Lean answer, handed over: the writer's scratch freed, nothing left for `drop`.
    fn finish(mut self) -> lean::O {
        // the parts are taken out, so `drop` frees nothing
        let [m, b] = [&mut self.e.meta, &mut self.e.pack].map(|p| core::mem::replace(p, null_mut()));
        let o = |p: *mut c_void| unsafe { lean::O::from_raw(p.cast()) };
        lean::ctor(if self.enc { crate::blocks::tag::FOR as u8 } else { 0 }, [o(m), o(b)], &[])
    }
    /// The column's step `k`, in `1 .. 2^63` (`coc::Meta::step`): its residuals are `(key - base) / k`.
    pub fn step(self, k: u64) -> Result<Sink, String> {
        if k == 0 || k >= 1 << 63 { return Err(format!("Sink: step {k} is outside 1 .. 2^63")) }
        unsafe { self.e.c.width.add(self.e.c.mblk).cast::<u64>().write_unaligned(k.to_le()) }
        Ok(self)
    }
    /// The sink answering the `Enc` object rather than its `(meta, pack)` parts.
    pub fn enc(mut self) -> Sink { self.enc = true; self }
    /// A nullable answer: `write_nul` is `Err`, naming `what` and the first row, where a row not null holds `i64::MIN`,
    /// which the column would read as null. Not with a size test.
    pub fn no_min(mut self, what: &str) -> Sink { self.no_min = Some(what.into()); self }
    /// The column's order and forbidden word (`enc::Order`, Lean `Coc.encodeAt`'s `u` and `z`); signed by default.
    pub fn order(mut self, o: enc::Order) -> Sink { self.ord = o; self }
}



#[cfg(test)]
mod sink_tests {
    use super::Sink;
    use crate::blocks::Blocks;
    use crate::enc::Producer;
    use crate::lean::{self, Object};
    use crate::{coc, pod};
    // the Lean runtime's allocation entries, which `cargo test` does not link, over `malloc` and `free`
    unsafe extern "C" { fn malloc(n: usize) -> *mut u8; fn free(p: *mut u8); }
    fn alloc(sz: usize) -> *mut u8 {
        let p = unsafe { malloc(sz) };
        assert!(!p.is_null(), "qlean test runtime: malloc of {sz} bytes failed");
        p
    }
    #[unsafe(no_mangle)] extern "C" fn lean_alloc_object(sz: usize) -> *mut Object { alloc(sz).cast() }
    #[unsafe(no_mangle)] extern "C" fn mi_malloc_small(sz: usize) -> *mut u8 { alloc(sz) }
    // the last reference: release the children and free, for the kinds the tests allocate (none is multi-threaded)
    #[unsafe(no_mangle)] extern "C" fn lean_dec_ref_cold(o: *mut Object) {
        unsafe {
            assert!((*o).rc == 1, "qlean test runtime: dec_ref_cold at rc {}, the tests make no multi-threaded object", (*o).rc);
            match (*o).tag {
                t if t <= lean::TAG_MAX_CTOR => (0..lean::ctor_num_objs(o)).for_each(|i| lean::dec(lean::ctor_get(o, i))),
                lean::TAG_ARRAY => (0..lean::array_size(o)).for_each(|i| lean::dec(lean::array_get_core(o, i))),
                lean::TAG_SCALAR_ARRAY => {}
                t => panic!("qlean test runtime: cannot free an object of tag {t}"),
            }
            free(o.cast())
        }
    }
    #[unsafe(no_mangle)] extern "C" fn lean_inc_heartbeat() {}
    #[unsafe(no_mangle)] extern "C" fn lean_internal_panic_out_of_memory() -> ! { panic!("qlean sink_tests: out of memory") }
    fn pair(o: &lean::O) -> [alloc::vec::Vec<u8>; 2] { [0, 1].map(|i| o.borrow().field(i).bytes().to_vec()) }
    /// `x` with every 97th element far above the others, so block widths differ from the narrow ones
    fn col(n: usize) -> alloc::vec::Vec<i64> { (0..n as i64).map(|i| if i % 97 == 5 { i * 1_000_003 } else { 1000 + (i * 7919) % 8000 }).collect() }
    // every producer of a column writes the bytes the dense encoder writes for its elements: a fill narrowed to 2, 4 and
    // 8 bytes, and an encoded column read back as a `Blocks` source
    #[test] fn producers_write_what_the_dense_encoder_writes() {
        for n in [0usize, 1, 1000, 2500] {
            let x = col(n);
            let dense = |v: &[i64], w: usize| {
                let b: alloc::vec::Vec<u8> = v.iter().flat_map(|e| e.to_le_bytes()[..w].to_vec()).collect();
                pair(&Sink::new(n, w).expect("test: Sink allocation").answer(&Blocks::dense(&b, w)).expect("test: Sink allocation"))
            };
            let e = Sink::new(n, 8).expect("test: Sink allocation").answer(&Blocks::dense(pod::bytes(&x), 8)).expect("test: Sink allocation");
            let [m, p] = pair(&e);
            let c = coc::view(&m, &p, n).unwrap_or_else(|e| panic!("sink_tests: the sink's own column does not view: {e}"));
            for w in [2, 4, 8] {
                let fill = |buf: &mut [i64], i0: usize| buf.copy_from_slice(&x[i0..i0 + buf.len()]);
                assert_eq!(pair(&Sink::new(n, w).expect("test: Sink allocation").answer(&fill).expect("test: Sink allocation")), dense(&x, w), "fill at width {w}, n {n}");
            }
            assert_eq!(pair(&Sink::new(n, 8).expect("test: Sink allocation").answer(&Blocks::from(c)).expect("test: Sink allocation")), [m.clone(), p.clone()], "transcode, n {n}");
        }
    }
    // a producer that knows its blocks' ends is written into place: the staged write's bytes at every element width, over
    // every residual width class, the type's q null word as a value in a block, a constant block and a short last one
    #[test] fn known_ends_write_the_staged_bytes() {
        struct Known<'a>(&'a [i64], bool);
        impl Producer for Known<'_> {
            fn block<'s>(&'s self, _: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] {
                crate::enc::filled(|o: &mut [i64], lo: usize| o.copy_from_slice(&self.0[lo..lo + o.len()]), lo, nb, w, buf)
            }
            fn ends(&self, b: usize) -> Option<(i64, i64)> {
                if !self.1 { return None }
                let x = &self.0[b << crate::DEFAULT_LG..self.0.len().min((b + 1) << crate::DEFAULT_LG)];
                Some((*x.iter().min()?, *x.iter().max()?))
            }
        }
        let _narrow = crate::enc::Narrow::set();
        for n in [0usize, 1, 1000, 1024, 2500] {
            for (w, bits) in [(1usize, &[0u32, 1, 2, 3, 4, 5, 8][..]), (2, &[0, 1, 7, 8, 11, 16]), (4, &[0, 4, 13, 21, 32]), (8, &[0, 1, 3, 8, 16, 27, 33, 63, 64])] {
                for &k in bits {
                    // each element as the writer's `w`-byte type reads it
                    let cut = |v: i64| match w { 1 => v as u8 as i64, 2 => v as i16 as i64, 4 => v as i32 as i64, _ => v };
                    let x: alloc::vec::Vec<i64> = (0..n as u64).map(|i| {
                        let r = i.wrapping_mul(0x9E37_79B9_7F4A_7C15).checked_shr(64 - k).unwrap_or(0) as i64;
                        // the type's least word, a value `bsum` counts, in the second block
                        cut(if i == 1500 { crate::enc::coc_sumnul(w) } else { r.wrapping_sub(3) })
                    }).collect();
                    let write = |known| pair(&Sink::new(n, w).expect("test: Sink allocation").answer(&Known(&x, known)).expect("test: Sink allocation"));
                    let before = crate::enc::DIRECT.load(core::sync::atomic::Ordering::Relaxed);
                    let got = write(true);
                    assert!(crate::enc::DIRECT.load(core::sync::atomic::Ordering::Relaxed) > before);
                    assert_eq!(got, write(false), "n {n} w {w} bits {k}");
                }
            }
        }
        // a nullable column's block holding the word falls back, and the staged pass names the row
        let mut x = col(2500);
        x[2000] = i64::MIN;
        assert_eq!(checked(x.len(), &Known(&x, true), &[]), Err(refused(2000)));
        x[2000] = 0;
        assert_eq!(checked(x.len(), &Known(&x, true), &[]), checked(x.len(), &Known(&x, false), &[]));
        // ends the rows do not have are an error, never a column
        struct Off<'a>(Known<'a>, i64);
        impl Producer for Off<'_> {
            fn block<'s>(&'s self, b: usize, lo: usize, nb: usize, w: usize, buf: &'s mut [u8]) -> &'s [u8] { self.0.block(b, lo, nb, w, buf) }
            fn ends(&self, b: usize) -> Option<(i64, i64)> { self.0.ends(b).map(|(mn, mx)| (mn, mx + self.1)) }
        }
        // one off keeps the width, 1 << 40 does not
        for d in [1, -1, 1 << 40] {
            let e = checked(x.len(), &Off(Known(&x, true), d), &[]).expect_err("sink_tests: wrong ends must be refused");
            assert!(e.contains("do not have the ends"), "{e}");
        }
    }
    // an encoder whose metadata the allocator cannot give is `Err` naming the bytes, and the process lives on
    #[test] fn new_at_a_refused_size_is_err() {
        let e = Sink::new(usize::MAX / 64, 8).err().expect("sink_tests: a size no allocator has must be refused");
        assert!(e.contains("bytes for the encoder's"), "{e}");
    }
    /// A `no_min("kscan")` write of `p`'s `n` rows: its parts, or its refusal.
    fn checked(n: usize, p: &(impl Producer + ?Sized), nul: &[u8]) -> Result<[alloc::vec::Vec<u8>; 2], alloc::string::String> {
        Sink::new(n, 8).expect("test: Sink allocation").no_min("kscan").answer_nul(p, nul).map(|o| pair(&o))
    }
    fn unchecked(n: usize, p: &(impl Producer + ?Sized), nul: &[u8]) -> lean::O { Sink::new(n, 8).expect("test: Sink allocation").answer_nul(p, nul).expect("test: Sink allocation") }
    fn refused(row: usize) -> alloc::string::String { alloc::format!("kscan: row {row} holds the word 2^63, which a nullable column reads as null") }
    // a computed block, flagged or not: the first row not null holding `i64::MIN`, of the lowest bad block
    #[test] fn no_min_refuses_a_computed_block() {
        let one = |x: &[i64], nul: &[u8]| checked(x.len(), &Blocks::dense(pod::bytes(x), 8), nul);
        assert_eq!(one(&[0, i64::MIN], &[0b01]), Err(refused(1)));
        assert_eq!(one(&[i64::MIN], &[]), Err(refused(0)));
        // two bad blocks, the lower one unflagged and the higher one flagged, then the other way round
        let blk = 1usize << crate::DEFAULT_LG;
        let mut x = col(3 * blk);
        (x[blk + 7], x[2 * blk + 3]) = (i64::MIN, i64::MIN);
        for flagged in [2 * blk, blk] {
            let mut nul = alloc::vec![0u8; 3 * blk / 8];
            nul[flagged >> 3] |= 1;
            assert_eq!(one(&x, &nul), Err(refused(blk + 7)), "null at {flagged}");
        }
    }
    // `i64::MIN` under a null bit is the null's own word: the checked write answers the unchecked one's bytes
    #[test] fn no_min_writes_the_unchecked_bytes() {
        let mut x = col(2500);
        (x[3], x[2000]) = (i64::MIN, i64::MIN);
        let mut nul = [0u8; 313];
        (nul[0], nul[250]) = (1 << 3, 1);
        let p = Blocks::dense(pod::bytes(&x), 8);
        assert_eq!(checked(x.len(), &p, &nul), Ok(pair(&unchecked(x.len(), &p, &nul))));
        // a narrow type's least value is not the word
        let y = [i16::MIN; 5];
        let p = Blocks::dense(pod::bytes(&y), 2);
        let o = Sink::new(5, 2).expect("test: Sink allocation").no_min("kscan").answer(&p).expect("a narrow column holds no 2^63");
        assert_eq!(pair(&o), pair(&Sink::new(5, 2).expect("test: Sink allocation").answer(&p).expect("test: Sink allocation")));
    }
    // a block known constant from metadata, and a block moved from a column already holding the word
    #[test] fn no_min_refuses_a_constant_or_moved_block() {
        let blk = 1usize << crate::DEFAULT_LG;
        struct Konst(i64);
        impl Producer for Konst {
            fn block<'s>(&'s self, _: usize, _: usize, _: usize, _: usize, _: &'s mut [u8]) -> &'s [u8] { unreachable!("a constant block is not computed") }
            fn konst(&self, b: usize) -> Option<i64> { Some(if b == 1 { self.0 } else { 0 }) }
        }
        assert_eq!(checked(2 * blk, &Konst(i64::MIN), &[]), Err(refused(blk)));
        assert_eq!(checked(2 * blk, &Konst(5), &[]), Ok(pair(&unchecked(2 * blk, &Konst(5), &[]))));
        let mut x = col(2 * blk);
        x[blk + 9] = i64::MIN;
        let [m, p] = pair(&unchecked(x.len(), &Blocks::dense(pod::bytes(&x), 8), &[]));
        let c = coc::view(&m, &p, x.len()).unwrap_or_else(|e| panic!("sink_tests: the sink's own column does not view: {e}"));
        let take = |b: usize| Some((c, b));
        let fill = |o: &mut [i64], lo: usize| o.copy_from_slice(&x[lo..lo + o.len()]);
        assert_eq!(checked(x.len(), &crate::enc::Moving { f: fill, t: &take, k: &|_| None }, &[]), Err(refused(blk + 9)));
        let clean = |b: usize| (b == 0).then_some((c, b));
        let y = col(2 * blk);
        let fill = |o: &mut [i64], lo: usize| o.copy_from_slice(&y[lo..lo + o.len()]);
        let mv = crate::enc::Moving { f: fill, t: &clean, k: &|_| None };
        assert_eq!(checked(y.len(), &mv, &[]), Ok(pair(&unchecked(y.len(), &mv, &[]))));
    }
    // the size test answers exactly where the full encoding is not below the dense bytes
    #[test] fn shrinks() {
        let n = 3000;
        let wide: alloc::vec::Vec<i64> = (0..n as i64).map(|i| i.wrapping_mul(0x1E37_79B9_7F4A_7C15)).collect();
        assert!(Sink::new(n, 8).expect("test: Sink allocation").write_nul(&Blocks::dense(pod::bytes(&wide), 8), true, &[]).expect("test: Sink allocation").is_none());
        let x = col(n);
        let s = Sink::new(n, 8).expect("test: Sink allocation").write_nul(&Blocks::dense(pod::bytes(&x), 8), true, &[]).expect("test: Sink allocation").expect("sink_tests: a narrow column shrinks");
        assert_eq!(pair(&s), pair(&Sink::new(n, 8).expect("test: Sink allocation").answer(&Blocks::dense(pod::bytes(&x), 8)).expect("test: Sink allocation")));
    }
    // `bools` against its rule: a mixed block width 1 with the bitmap as residuals, a uniform block width 0 at base 0 or 1
    // and no residual, the elements decoding back; uniform runs crossing block edges, a short last block, no element
    #[test] fn bools_is_u1_for() {
        for n in [0usize, 5, 1024, 1025, 3000, 5000] {
            let pats: [&(dyn Fn(usize) -> bool + Sync); 4] = [&|_| false, &|_| true, &|i| i % 3 == 0, &|i| (i / 1500) % 2 == 1 || i == 2100];
            for (k, p) in pats.iter().enumerate() {
                let o = Sink::new(n, 1).expect("test: Sink allocation").bools(crate::QLEAN_COST_COPY, &|lo, hi, out| for i in lo..hi { if p(i) { out[(i - lo) >> 3] |= 1 << (i & 7) } }).expect("test: Sink allocation");
                let (mv, pv) = (o.borrow().field(0).bytes().to_vec(), o.borrow().field(1).bytes().to_vec());
                let c = crate::coc::view(&mv, &pv, n).unwrap_or_else(|e| panic!("n {n} pattern {k}: {e}"));
                let s = Blocks::from(c);
                let mut res = 0;
                for (b, lo, nb) in s.walk() {
                    let pc = (lo..lo + nb).filter(|&i| p(i)).count();
                    let mixed = pc != 0 && pc != nb;
                    assert_eq!((c.meta.w(b), c.meta.base[b], c.meta.maxv[b], c.meta.bsum[b]), (mixed as u8, (pc == nb) as i64, (pc != 0) as i64, pc as i64), "n {n} pattern {k} block {b}");
                    let mut x = alloc::vec![0u8; nb];
                    s.load(b, nb, &mut x);
                    assert!(x.iter().enumerate().all(|(j, &v)| v == p(lo + j) as u8), "n {n} pattern {k} block {b}");
                    res += mixed as usize * s.blk() / 8;
                }
                assert_eq!(pv.len(), res, "n {n} pattern {k}: the pack is the mixed blocks' bitmaps alone");
            }
        }
    }
}
