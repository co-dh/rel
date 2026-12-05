#![forbid(unsafe_code)]
//! `exc_layout` / `for_layout` (coc.rs, 209) as one function.

/// `for_layout` frm=0, frm=1.
pub enum Tail { None, Frames }
pub struct ExcLayout { pub raw: usize, pub off: usize, pub pos: usize, pub tail: usize, pub size: usize }

pub fn align8(x: usize) -> Option<usize> { Some(x.checked_add(7)? & !7) }

/// None = overflow.
pub fn exc_layout(nblk: usize, nexc: usize, esz: usize, tail: Tail) -> Option<ExcLayout> {
    let raw: usize = 16;
    let off = align8(raw.checked_add(nexc.checked_mul(esz)?)?)?;
    // `u64` block offsets, as wide as the count, so a column of any length is patched; `off` is aligned, so `pos` is
    let pos = off.checked_add(nblk.checked_add(1)?.checked_mul(8)?)?;
    let t = align8(pos.checked_add(nexc.checked_mul(2)?)?)?;
    let size = match tail {
        Tail::None => t,
        Tail::Frames => t.checked_add(nblk.checked_mul(8)?)?,
    };
    Some(ExcLayout { raw, off, pos, tail: t, size })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn layout_c_arithmetic() {
        let l = exc_layout(1, 0, 8, Tail::None).unwrap();
        assert_eq!((l.raw, l.off, l.pos, l.tail, l.size), (16, 16, 32, 32, 32));
        let l = exc_layout(2, 3, 8, Tail::Frames).unwrap();
        assert_eq!((l.off, l.pos, l.tail, l.size), (40, 64, 72, 88));
        assert!(exc_layout(1, usize::MAX, 8, Tail::None).is_none());
    }
}
