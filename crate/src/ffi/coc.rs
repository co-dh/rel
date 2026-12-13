//! coc.rs's first ten Lean exports, over `lean.rs` types: the encoder, the decoder, the reductions and the comparisons
//! of an encoded integral column (`meta`, `pack`, `n`; the layout is documented at the top of rust/src/coc.rs and rust/src/coc.rs).
//! Each unpacks the two byte arrays into a `Coc`, makes one call into a kernel and packs the answer.
#![deny(unsafe_code)]
use alloc::{format, string::String};
use crate::c::pool;
use crate::coc::{self, Coc, ViewErr};
use crate::blocks::Blocks;
use crate::ffi::Sink;
use crate::lean::{B, O, SArr, boxed, ctor, export};
use crate::{codec, os, pod};

/// What C's `fprintf(stderr, …); exit(1)` did for a call no Lean body makes.
pub fn die(args: core::fmt::Arguments) -> ! {
    os::eprint(args).expect("qlean: stderr");
    os::exit(1)
}

/// coc.rs `coc_view`: the column `meta`, `pack` hold, its count cut to what the blocks can hold. A pack of the wrong
/// length is C's `coc_attach` abort; a metadata array with misaligned or missing sections (which C read
/// past) is the same stop.
pub fn view<'a>(who: &str, meta: B<'a>, pack: B<'a>, n: usize) -> Coc<'a> {
    coc::view(meta.bytes(), pack.bytes(), n).unwrap_or_else(|e| match e {
        ViewErr::Meta => die(format_args!("{who}: {e}\n")),
        ViewErr::Pack { .. } => die(format_args!("qlean: {e}\n")),
    })
}

export! {
    /// `(meta, pack)` of the dense column `x` of elements `width` bytes wide (`elt_width`), its null rows the set bits of
    /// `nul` (empty: none), at the column step `step`, in the unsigned order where `u` with `z` the forbidden word
    /// (`enc::Order`); a step outside `1 .. 2^63` stops the run
    // `nul` is `O`: Lean drops `@&` from a parameter with a default, so it hands over its reference
    fn qlean_coc_encode(width: usize, x: B, nul: O, step: u64, u: u8, z: u64) -> O {
        // this Lean type has no error to answer, so an allocation that fails stops the run, naming the bytes
        encode(x, elt_width("qlean_coc_encode", width), false, nul.borrow().bytes(), step, crate::enc::Order { u: u != 0, z: z as i64 }).unwrap_or_else(|e| die(format_args!("qlean_coc_encode: {e}\n")))
    }
    /// The `Enc` `e` restored: `n` elements of `width` bytes, little-endian; a `pos` column's element `i` is `i`
    fn qlean_coc_decode(width: usize, e: B, n: usize) -> O {
        // the width is chosen once, outside the block loop
        let w = elt_width("qlean_coc_decode", width);
        match e.tag() {
            crate::blocks::tag::FOR => { let c = view("qlean_coc_decode", e.field(0), e.field(1), n); crate::by_width!(int w, dec(&c)) }
            crate::blocks::tag::POS => crate::by_width!(int w, pos(n)),
            t => die(format_args!("qlean_coc_decode: an `Enc` of constructor {t} has no elements\n")),
        }
    }
    /// `Kernel.knoMin n e` (Rel/Kernel/NoMin.lean) as a `Bool`: `1` where no row of `e` can be the word 2^63, read off the
    /// block metadata (`coc::no_min`); a `pos` column holds `0 .. n-1`, so below `2^63` rows. `0` is "unknown".
    fn qlean_k_nomin(_t: u8, n: usize, e: B) -> u8 {
        u8::from(match e.tag() {
            crate::blocks::tag::FOR => coc::no_min(e.field(0).bytes(), n),
            crate::blocks::tag::POS => n as u64 <= 1 << 63,
            t => die(format_args!("qlean_k_nomin: an `Enc` of constructor {t} has no elements\n")),
        })
    }
}

/// `width` where it is a Frame of Reference element width, `QAtomicType.width` of an integral type: a power of two
/// bytes up to 8 (a boolean's 0/1 bytes are width 1); a stop naming `who` otherwise.
pub fn elt_width(who: &str, width: usize) -> usize {
    if !(width.is_power_of_two() && width <= 8) { die(format_args!("{who}: element width {width} is not 1, 2, 4 or 8\n")) }
    width
}
/// The column as `n` elements of `T`, by blocks on the pool
pub fn dec<T: pod::Elt + Send>(c: &Coc) -> O {
    let mut out = SArr::new(1, c.meta.n * size_of::<T>());
    codec::decode(pool(), c, pod::cast_mut::<T>(out.bytes_mut()).expect("qlean_coc_decode: the result array is misaligned for its element"));
    out.into()
}
/// The positions `0 .. n` as `n` elements of `T`, through `Blocks::pos`'s one block load
pub fn pos<T: pod::Elt>(n: usize) -> O {
    let mut out = SArr::new(1, n * size_of::<T>());
    Blocks::pos(n).load(0, n, pod::cast_mut::<T>(out.bytes_mut()).expect("qlean_coc_decode: the result array is misaligned for its element"));
    out.into()
}






/// The dense column `x` of `w`-byte elements through a `Sink`: the answer, or with `shrinks` `some` of it, `none`
/// where the encoded form is not shorter than `x` (the `*_below` exports). `step` is `Sink::step`'s.
pub fn encode(x: B, w: usize, shrinks: bool, nul: &[u8], step: u64, o: crate::enc::Order) -> Result<O, String> {
    // a flagged block's base is its minimum less one, which at a step above 1 floors a residual onto the null's code
    if step != 1 && nul.iter().any(|&b| b != 0) { return Err(format!("a column with null rows has step 1 (step {step} asked)")) }
    // a key off its block's step lattice reads back as another, so the write stops naming the row
    if step != 1 && let Some((i, mn)) = crate::enc::incongruent(x.bytes(), w, step) {
        return Err(format!("row {i} is not its block's minimum {mn} plus a multiple of the step {step}"))
    }
    let (s, p) = (Sink::new(x.bytes().len() / w, w)?.step(step)?.order(o), Blocks::dense(x.bytes(), w));
    if !shrinks { return s.answer_nul(&p, nul) }
    Ok(s.write_nul(&p, true, nul)?.map_or_else(|| boxed(0), |a| ctor(1, [a], &[])))
}
