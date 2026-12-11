//! The one checked reinterpretation of bytes as a slice of numbers.

/// # Safety
/// No padding bytes and every bit pattern a valid value: `cast`, `cast_mut` and `bytes` reinterpret memory as `Self`.
pub unsafe trait Pod: Copy {}
unsafe impl Pod for u8 {}
unsafe impl Pod for i8 {}
unsafe impl Pod for u16 {}
unsafe impl Pod for i16 {}
unsafe impl Pod for u32 {}
unsafe impl Pod for i32 {}
unsafe impl Pod for u64 {}
unsafe impl Pod for usize {}
unsafe impl Pod for i64 {}
unsafe impl Pod for f32 {}
unsafe impl Pod for f64 {}
// packed: no padding, and a key with its element index is any twelve bytes

/// The one element trait: every number a column, a lane or a counter holds, so a kernel is generic over `T: Elt` and
/// `by_width!` picks `T` once per column. An op's own per-type code (a SIMD register) is a subtrait, never a second one.
pub trait Elt: Pod + Default + PartialOrd + Send + Sync + 'static {
    /// bytes an element
    const W: usize;
    /// the element whose bits are the low `8·W` of `v`: `base + residual` truncated, wrapping (`COC_T` of `decode_blk`)
    fn wrap(v: u64) -> Self;
    /// the bits, zero-extended: `wrap(x.bits()) == x`
    fn bits(self) -> u64;
    /// the element as q reads it, C's `(int64_t)` cast: zero-extended at an unsigned type, sign-extended at a signed one
    fn i(self) -> i64;
}
macro_rules! elt { ($($t:ty: $u:ty),*) => {$(impl Elt for $t {
    const W: usize = size_of::<$t>();
    #[inline(always)] fn wrap(v: u64) -> $t { <$t>::from_ne_bytes((v as $u).to_ne_bytes()) }
    #[inline(always)] fn bits(self) -> u64 { <$u>::from_ne_bytes(self.to_ne_bytes()) as u64 }
    #[inline(always)] fn i(self) -> i64 { self as i64 }
})*} }
elt!(u8: u8, u16: u16, i16: u16, u32: u32, i32: u32, u64: u64, i64: u64, usize: usize);
elt!(f32: u32, f64: u64);

/// None when `b` is misaligned for `T` or `b.len() % size_of::<T>() != 0`.
pub fn cast<T: Pod>(b: &[u8]) -> Option<&[T]> {
    if b.is_empty() { return Some(&[]) } // no element is read, so the dangling pointer of `&[]` is no misalignment
    if b.as_ptr() as usize % align_of::<T>() != 0 || b.len() % size_of::<T>() != 0 { return None }
    // Safety: aligned and a whole number of elements, both tested above; `Pod` is valid for any bit pattern
    Some(unsafe { core::slice::from_raw_parts(b.as_ptr().cast::<T>(), b.len() / size_of::<T>()) })
}
/// As `cast`, for writing.
pub fn cast_mut<T: Pod>(b: &mut [u8]) -> Option<&mut [T]> {
    if b.is_empty() { return Some(&mut []) }
    if b.as_ptr() as usize % align_of::<T>() != 0 || b.len() % size_of::<T>() != 0 { return None }
    // Safety: aligned and a whole number of elements, both tested above; `Pod` is valid for any bit pattern
    Some(unsafe { core::slice::from_raw_parts_mut(b.as_mut_ptr().cast::<T>(), b.len() / size_of::<T>()) })
}
/// A slice of numbers as its bytes.
pub fn bytes<T: Pod>(s: &[T]) -> &[u8] {
    // Safety: a `Pod` has no padding, so every byte is initialised
    unsafe { core::slice::from_raw_parts(s.as_ptr().cast::<u8>(), size_of_val(s)) }
}
/// `n` elements with no initialisation, as C's `xalloc`: for a buffer every slot of which is written before it is read,
/// where `vec![0; n]` would write it twice.
pub fn uninit<T: Pod>(n: usize) -> alloc::vec::Vec<T> {
    let mut v = alloc::vec::Vec::with_capacity(n);
    // Safety: capacity `n` was just reserved, and a `Pod` is valid for any bit pattern; the caller writes before it reads
    unsafe { v.set_len(n) };
    v
}
/// `n` copies of `x` for kernel `k`'s `what`, or the error naming the three and the bytes asked: the one way a kernel
/// makes a vector whose size its input decides, so an allocation that fails reaches Lean as `Except.error`, not an abort.
pub fn vec_of<T: Clone>(k: &str, what: &str, n: usize, x: T) -> Result<alloc::vec::Vec<T>, alloc::string::String> {
    let mut v = room(k, what, n)?;
    v.resize(n, x);
    Ok(v)
}
/// `vec_of` at 0, from the allocator's zeroed memory: calloc hands out fresh pages as they are, where `resize` writes
/// every byte once more before the kernel writes it (a serial memset of every large working array).
pub fn zeros<T: Pod>(k: &str, what: &str, n: usize) -> Result<alloc::vec::Vec<T>, alloc::string::String> {
    let err = || alloc::format!("{k}: cannot allocate {} bytes for {what} ({n} elements)", n.saturating_mul(size_of::<T>()));
    let l = core::alloc::Layout::array::<T>(n).map_err(|_| err())?;
    if l.size() == 0 { return Ok(alloc::vec::Vec::new()) }
    // Safety: `l` has a non-zero size
    let p = unsafe { alloc::alloc::alloc_zeroed(l) }.cast::<T>();
    if p.is_null() { return Err(err()) }
    // Safety: `p` is the global allocator's block of layout `l`, `n` `T`s whose bytes are all 0, a valid `T` (`Pod`)
    Ok(unsafe { alloc::vec::Vec::from_raw_parts(p, n, n) })
}
/// The `n` items of `it` (it must yield exactly `n`) reserved as `vec_of` reserves: `collect` with the error, not the abort.
pub fn collect_of<T>(k: &str, what: &str, n: usize, it: impl Iterator<Item = T>) -> Result<alloc::vec::Vec<T>, alloc::string::String> {
    let mut v = room(k, what, n)?;
    v.extend(it);
    Ok(v)
}
/// `uninit` reserved as `vec_of` reserves: no initialisation, the error where the allocator has not got the bytes.
pub fn try_uninit<T: Pod>(k: &str, what: &str, n: usize) -> Result<alloc::vec::Vec<T>, alloc::string::String> {
    let mut v = room(k, what, n)?;
    // Safety: capacity `n` was just reserved, and a `Pod` is valid for any bit pattern; the caller writes before it reads
    unsafe { v.set_len(n) };
    Ok(v)
}
/// An empty vector with room for exactly `n`, by the fallible reserve.
fn room<T>(k: &str, what: &str, n: usize) -> Result<alloc::vec::Vec<T>, alloc::string::String> {
    let mut v = alloc::vec::Vec::new();
    v.try_reserve_exact(n).map_err(|_| alloc::format!("{k}: cannot allocate {} bytes for {what} ({n} elements)", n.saturating_mul(size_of::<T>())))?;
    Ok(v)
}
/// A slice of numbers as its bytes, for writing.
pub fn bytes_mut<T: Pod>(s: &mut [T]) -> &mut [u8] {
    // Safety: a `Pod` has no padding, so every byte is initialised, and any byte pattern written back is a valid `T`
    unsafe { core::slice::from_raw_parts_mut(s.as_mut_ptr().cast::<u8>(), size_of_val(s)) }
}

/// `A` on a cache line. Block scratch is made of these: elsewhere its address mod 64 follows the caller's stack depth or
/// the heap's history, and every 64-byte SIMD access then crosses two lines (an 8-byte field upstream cost `kscan` 10%).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct Line<A = [u64; 8]>(A);
// Safety: 64 bytes of `u64`, no padding
unsafe impl Pod for Line {}

/// Scratch storage on a cache line, inline up to `N` (the default block) and on the heap above it. Made empty where it lives
/// and handed out unfilled, because returning it filled copied all `N` elements whatever the length and zeroed what callers
/// overwrite.
pub struct Scr<T: Pod, const N: usize = 1024> { inl: core::mem::MaybeUninit<Line<[T; N]>>, heap: alloc::vec::Vec<Line> }
impl<T: Pod, const N: usize> Scr<T, N> {
    /// Not `inline(always)`: unoptimised, a kernel expanded at every op (`by_op!`) would then hold this frame's copy of
    /// the inline array once per op, which overflowed a test thread's stack
    #[inline]
    pub fn new() -> Self {
        // built in place, its one initialised field written: the struct literal was a constant, which rustc emits zeroed, so
        // every `new` was a memset of all `N` elements (32 KiB a block in gather)
        let mut s = core::mem::MaybeUninit::<Self>::uninit();
        // Safety: `heap` is written before `assume_init`, and `inl` is a `MaybeUninit`, valid unwritten
        unsafe { (&raw mut (*s.as_mut_ptr()).heap).write(alloc::vec::Vec::new()); s.assume_init() }
    }
    /// `len` elements of arbitrary value, as the free `uninit`; a heap block is kept for the next call
    #[inline]
    pub fn uninit(&mut self, len: usize) -> &mut [T] {
        if len <= N {
            // Safety: `len <= N` elements of `inl` (`repr(C)`: at offset 0), and a `Pod` is valid for any bit pattern; the
            // caller writes before it reads
            unsafe { core::slice::from_raw_parts_mut(self.inl.as_mut_ptr().cast::<T>(), len) }
        } else {
            let lines = (len * size_of::<T>()).div_ceil(size_of::<Line>());
            if self.heap.len() < lines { self.heap = uninit(lines) }
            // Safety: the lines hold `len` elements, `T` is no more aligned than a line, and a `Pod` is valid for any bits
            unsafe { core::slice::from_raw_parts_mut(self.heap.as_mut_ptr().cast::<T>(), len) }
        }
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn vec_of_fails_as_an_error() {
        let n = usize::MAX / 16;
        assert_eq!(vec_of("gather", "the output", n, 0u64).err(),
            Some(alloc::format!("gather: cannot allocate {} bytes for the output ({n} elements)", n * 8)));
        assert!(try_uninit::<u64>("scatter", "the values", n).is_err());
        assert_eq!(vec_of("k", "x", 3, 7u8), Ok(alloc::vec![7, 7, 7]));
        assert_eq!(zeros::<u64>("gather", "the output", n).err(), vec_of("gather", "the output", n, 0u64).err());
        assert_eq!((zeros::<i32>("k", "x", 3), zeros::<u64>("k", "x", 0)), (Ok(alloc::vec![0, 0, 0]), Ok(alloc::vec![])));
    }
    #[test] fn scratch_starts_on_a_cache_line() {
        let (mut a, mut b) = (Scr::<u8, 3>::new(), Scr::<u64, 0>::new());
        for len in [3, 65, 1000] {
            let (x, y) = (a.uninit(len), b.uninit(len));
            assert_eq!((x.len(), x.as_ptr() as usize % 64, y.len(), y.as_ptr() as usize % 64), (len, 0, len, 0));
            (x[len - 1], y[len - 1]) = (1, 1);
        }
    }
    #[test] fn cast_rejects_misaligned_and_ragged() {
        let a = [0u64; 4];
        let b: &[u8] = unsafe { core::slice::from_raw_parts(a.as_ptr().cast::<u8>(), 32) };
        assert_eq!(cast::<u32>(&b[..8]).map(|s| s.len()), Some(2));
        assert!(cast::<u32>(&b[1..9]).is_none(), "misaligned");
        assert!(cast::<u32>(&b[..7]).is_none(), "ragged length");
        assert_eq!(cast::<u64>(&b[..0]).map(|s| s.len()), Some(0));
    }
    #[test] fn cast_mut_rejects_misaligned_and_ragged() {
        let mut a = [0u64; 4];
        let b: &mut [u8] = unsafe { core::slice::from_raw_parts_mut(a.as_mut_ptr().cast::<u8>(), 32) };
        assert!(cast_mut::<u32>(&mut b[1..9]).is_none(), "misaligned");
        assert!(cast_mut::<u32>(&mut b[..7]).is_none(), "ragged length");
        assert_eq!(cast_mut::<u64>(&mut b[..0]).map(|s| s.len()), Some(0));
        cast_mut::<u32>(&mut b[..8]).unwrap()[1] = 7;
        assert_eq!(a[0] >> 32, 7);
    }
}
