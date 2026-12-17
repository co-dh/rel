#![forbid(unsafe_code)]
//! qlean's own column file (own.rs's `qlean_file_replace`, `qlean_own_write`, `qlean_own_map`, `qlean_own_write_one`,
//! `qlean_own_head`), without the Lean objects:
//! the header and its checks, the write-all and the temp-file-and-rename replace, and the mapping of the parts.
//!
//! The file: bytes 0..8 `qleancol`; byte 8 the format version (`OWN_VERSION`, `OWN_OLDEST` is read too); byte 9 the q type
//! code of the elements; byte 10 the constructor kind (2 foR, 5 a side of `1`, its count and no part; 0 bytes and 3 alp
//! were removed in version 5, 4 enum after it: the kinds `OWN_NPARTS` gives a part count); byte 11 the part count
//! (`OWN_NPARTS[kind]`); bytes 12..16 zero, so the count is 8-aligned (version 7 removed the attribute byte and the
//! enumeration domain name, which nothing read); bytes 16..24 the u64 element
//! count; then 16 bytes a part (u64 offset, u64 length), and each part after zeros up to an offset
//! that is a multiple of 8 and leaves `OWN_ROOM` zero bytes before it; then `OWN_ROOM` zero bytes. The parts are the
//! foR's `metadata` and `pack`. Nothing is transformed in either
//! direction.
//!
//! A mapped part is a `ByteArray` of rc 0 (persistent: `lean_inc_ref`/`lean_dec_ref` do nothing, never exclusive, so every
//! in-place update copies first, as for an `.olean` compact region), its header written into the `OWN_ROOM` bytes before it;
//! the mapping is `MAP_PRIVATE`, so that write copies one page and never reaches the file. The mapping is never unmapped:
//! a persistent object has no finaliser, so nothing can say when the last `ByteArray` into it is gone. That is why a file is
//! replaced by a temporary and a rename: truncating a mapped path would turn every later read of its pages into SIGBUS.
use crate::why::Why;
use crate::coc::Meta;
use crate::os::{self, File, Map};
use alloc::{format, string::String, vec, vec::Vec};
use core::ffi::CStr;
use core::sync::atomic::{AtomicUsize, Ordering};


pub const OWN_MAXPARTS: usize = 3;

pub const OWN_ROOM: u64 = 32;
pub const OWN_HEAD: usize = 24;
pub const OWN_VERSION: u8 = 10;
/// The part count of each constructor kind, `None` for a number that is no kind: 1 was the bitmap, gone since a boolean
/// is a u1 foR (kind 2), 4 the symbol dictionary and ids, gone since a symbol column is its foR ids (PLAN 8.3); 2 and 5
/// keep their numbers, so a file on disk keeps its meaning. `Own.lean`'s `ownNParts`.
pub const OWN_NPARTS: [Option<usize>; 6] = [None, None, Some(2), None, None, Some(0)];
/// The part count of `kind`, None when `kind` is no kind: the one test the writer and the reader make of it.
pub fn nparts(kind: u8) -> Option<usize> { OWN_NPARTS.get(kind as usize).copied().flatten() }

/// The kinds with their part counts as both refusals name them, `2:2 or 5:0` (`Own.lean`'s `ownKinds`).
pub struct Kinds;
impl core::fmt::Display for Kinds {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        let ks = || OWN_NPARTS.iter().enumerate().filter_map(|(k, n)| n.map(|n| (k, n)));
        let last = ks().count() - 1;
        ks().enumerate().try_for_each(|(i, (k, n))| write!(f, "{}{}:{}", if i == 0 { "" } else if i == last { " or " } else { ", " }, k, n))
    }
}

/// The bytes `write`'s refusal needs: `refuse_head`'s text at kind 255, `usize::MAX` parts and a `usize::MAX`-byte name
/// (`write_refuses_and_fails` checks it is not cut).
pub const OWN_WHY: usize = 256;

/// The refusal `write_head` gives a bad kind or part count; None, so a caller returns it.
pub fn refuse_head(kind: u8, np: usize, why: &mut Why) -> Option<usize> {
    why.say(format_args!("a column of kind and part count {}, given kind {} with {} parts", Kinds, kind, np));
    None
}

/// `qlean_own_write` (own.rs) without the file: the header (`OWN_HEAD + 16 * len.len()` bytes into `head`)
/// and each part's 8-aligned offset after `OWN_ROOM` into `off`; answers the header length. None and `why` filled
/// when the kind or the part count is refused.
pub fn write_head(code: u8, kind: u8, count: u64, len: &[usize],
                  head: &mut [u8], off: &mut [usize], why: &mut Why) -> Option<usize> {
    let np = len.len();
    if nparts(kind) != Some(np) { return refuse_head(kind, np, why) }
    head[..8].copy_from_slice(b"qleancol");
    head[8..16].copy_from_slice(&[OWN_VERSION, code, kind, np as u8, 0, 0, 0, 0]);
    head[16..24].copy_from_slice(&count.to_le_bytes());
    let mut at = OWN_HEAD + 16 * np;
    for (k, &l) in len.iter().enumerate() {
        let o = (at + OWN_ROOM as usize + 7) & !7;
        let t = OWN_HEAD + 16 * k;
        head[t..t + 8].copy_from_slice(&(o as u64).to_le_bytes());
        head[t + 8..t + 16].copy_from_slice(&(l as u64).to_le_bytes());
        off[k] = o;
        at = o + l;
    }
    Some(OWN_HEAD + 16 * np)
}




/// Why a column write or read failed: an errno, which the Lean side reports as `path. OS reports: <strerror>`, or the text
/// of a refusal -- a column or a file no kernel may read.
#[derive(Debug)]
pub enum Fail { Errno(i32), User(String) }
impl From<i32> for Fail { fn from(e: i32) -> Fail { Fail::Errno(e) } }

/// A `Why` buffer's text up to its NUL; every refusal is ASCII (numbers and fixed words).
pub fn text(buf: &[u8]) -> String {
    let z = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
    String::from_utf8(buf[..z].to_vec()).expect("own: a refusal text is ASCII")
}

/// `own_write_all` over a file: every segment whole (`os::write_all` continues a short write and retries `EINTR`).
pub fn write_segs(f: &File, segs: &[&[u8]]) -> Result<(), i32> { segs.iter().try_for_each(|s| f.write_all(s)) }


/// every missing ancestor directory of `target`, outermost first, mode 0o777 under the umask; `EEXIST` is success (another
/// writer made it), any other errno is returned. A POSIX path: the separator is the byte `/`, empty components are skipped.
pub fn mkdirs(target: &CStr) -> Result<(), i32> {
    let mut buf = target.to_bytes_with_nul().to_vec();
    for i in 1..buf.len() - 1 {
        if buf[i] != b'/' || buf[i - 1] == b'/' { continue; }
        buf[i] = 0;
        let r = os::mkdir(CStr::from_bytes_until_nul(&buf).expect("own::mkdirs: NUL written above"), 0o777);
        buf[i] = b'/';
        match r { Err(e) if e != os::EEXIST => return Err(e), _ => {} }
    }
    Ok(())
}

/// own.rs `own_replace`: the segments as the whole content of `target`: a temporary in the same directory, then `rename`
/// (truncating a mapped path would turn the next read of its pages into SIGBUS; the old mapping keeps the old inode).
/// A link is written through as `open` would, and a device, fifo or socket is written in place: the name is the thing
/// itself and cannot be renamed over.
pub fn replace(target: &CStr, segs: &[&[u8]]) -> Result<(), i32> { replace_by(target, |f| write_segs(f, segs)) }

/// `replace` with the content written by `write` into the open file, for a writer that produces it in pieces; an error
/// of `write` (an errno or a refusal of its own) leaves `target` as it was.
pub fn replace_by<E: From<i32>>(target: &CStr, write: impl FnOnce(&File) -> Result<(), E>) -> Result<(), E> {
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    let st = match os::stat(target) { Ok(s) => Some(s), Err(os::ENOENT) => None, Err(e) => return Err(E::from(e)) };
    let mut real = [0u8; os::PATH_MAX];
    let target = if st.is_some() { os::realpath(target, &mut real)? } else { target };
    if st.as_ref().is_some_and(|s| s.mode & os::S_IFMT != os::S_IFREG) {
        let f = File::open(target, os::O_WRONLY | os::O_CLOEXEC, 0)?;
        let w = write(&f);
        let c = f.close();
        return w.and(c.map_err(E::from));
    }
    let mut tmp = target.to_bytes().to_vec();
    tmp.extend_from_slice(format!(".{}.{}.tmp\0", os::getpid(), SERIAL.fetch_add(1, Ordering::Relaxed)).as_bytes());
    let tmp = CStr::from_bytes_with_nul(&tmp).expect("own::replace: a NUL inside the path");
    let flags = os::O_WRONLY | os::O_CREAT | os::O_EXCL | os::O_CLOEXEC;
    // a missing target may have missing ancestors: made only after the open said ENOENT, so the common case pays nothing
    let f = match File::open(tmp, flags, 0o666) {
        Err(os::ENOENT) if st.is_none() => { mkdirs(target)?; File::open(tmp, flags, 0o666)? }
        r => r?,
    };
    let w = write(&f).and_then(|()| match &st { Some(s) => f.fchmod(s.mode & 0o7777).map_err(E::from), None => Ok(()) });
    // closed whatever `w` is; the write's error is the one reported when both fail
    let c = f.close();
    let r = w.and(c.map_err(E::from)).and_then(|()| os::rename(tmp, target).map_err(E::from));
    // the write's errno is the one reported; a temporary that also cannot be removed stays behind
    if r.is_err() { let _ = os::unlink(tmp); }
    r
}

/// own.rs `qlean_own_write`: the column file of `parts` (the constructor's `ByteArray`s), in the layout the
/// header note above describes (the format is `write_head`'s and `head`'s).
pub fn write(target: &CStr, code: u8, kind: u8, count: u64, parts: &[&[u8]]) -> Result<(), Fail> {
    static ZEROS: [u8; OWN_ROOM as usize + 8] = [0; OWN_ROOM as usize + 8];
    let len: Vec<usize> = parts.iter().map(|p| p.len()).collect();
    let (mut head, mut off, mut buf) = ([0u8; OWN_HEAD + 16 * OWN_MAXPARTS], [0usize; OWN_MAXPARTS], [0u8; OWN_WHY]);
    let mut why = Why::new(&mut buf);
    let Some(hl) = write_head(code, kind, count, &len, &mut head, &mut off, &mut why) else {
        return Err(Fail::User(text(&buf)));
    };
    let mut segs: Vec<&[u8]> = vec![&head[..hl]];
    let mut at = hl;
    for (k, p) in parts.iter().enumerate() {
        segs.push(&ZEROS[..off[k] - at]);
        segs.push(p);
        at = off[k] + p.len();
    }
    segs.push(&ZEROS[..OWN_ROOM as usize]);
    let size = at + OWN_ROOM as usize;
    match source(&head[..hl], &off, parts, size)? {
        // the parts are a mapped file's, unchanged: the file is copied (a reflink on a filesystem sharing extents);
        // a filesystem pair that cannot copy refuses before any byte and the bytes are written
        Some(src) => Ok(replace_by(target, |f| match os::copy_all(&src, f, size) {
            Err((e, 0)) if e == os::EXDEV || e == os::EOPNOTSUPP => write_segs(f, &segs),
            r => r.map_err(|(e, _)| e),
        })?),
        None => Ok(replace(target, &segs)?),
    }
}

/// A mapped column file (`map_with`): where its mapping starts, its size, its header bytes and the file's identity and
/// canonical path, so that a write of its parts unchanged can copy the file.
struct Src { at: usize, size: usize, head: Vec<u8>, dev: u64, ino: u64, path: Vec<u8> }
static MAPPED: os::Spin<Vec<Src>> = os::Spin::new(Vec::new());
#[cfg(test)]
static COPIED: AtomicUsize = AtomicUsize::new(0);

/// The file a write of `parts` would reproduce byte for byte, open: a mapped column whose parts these are at the offsets
/// `off` the header `head` gives, whose header is `head` and whose size is `size` (the room before each part, the only
/// bytes of the mapping written, by the part's `ByteArray` header, is zero in the file as in the output). `None` where no
/// mapping holds them, or the path now names another file (replaced by a rename) or none.
fn source(head: &[u8], off: &[usize], parts: &[&[u8]], size: usize) -> Result<Option<File>, i32> {
    if parts.is_empty() { return Ok(None) }
    let hit = MAPPED.with(|v| v.iter().find(|s| s.size == size && s.head == head
        && parts.iter().zip(off).all(|(p, &o)| p.as_ptr() as usize == s.at + o)).map(|s| (s.dev, s.ino, s.path.clone())));
    let Some((dev, ino, path)) = hit else { return Ok(None) };
    #[cfg(test)]
    COPIED.fetch_add(1, Ordering::Relaxed);
    let f = match File::open(CStr::from_bytes_with_nul(&path).expect("own::source: a path stored with its NUL"), os::O_RDONLY | os::O_CLOEXEC, 0) {
        Err(os::ENOENT) => return Ok(None),
        r => r?,
    };
    let st = f.stat()?;
    Ok((st.dev == dev && st.ino == ino).then_some(f))
}



pub struct OwnHead { pub n: u64, pub np: usize,
                     pub off: [usize; OWN_MAXPARTS], pub len: [usize; OWN_MAXPARTS], pub code: u8, pub kind: u8 }
pub const OWN_OLDEST: u8 = 10;
pub fn le(m: &[u8], at: usize, w: usize) -> u64 {
    let mut b = [0u8; 8];
    b[..w].copy_from_slice(&m[at..at + w]);
    u64::from_le_bytes(b)
}
/// `m` = the whole mapping, at least OWN_HEAD bytes (the caller checks).
pub fn head(m: &[u8], why: &mut Why) -> Option<OwnHead> {
    let size = m.len() as u64;
    let kind = m[10];
    let np = m[11] as usize;
    let hdr = OWN_HEAD + 16 * np;
    let n = le(m, 16, 8);
    if &m[..8] != b"qleancol" { why.say(format_args!("byte 0: the magic `qleancol`")); return None; }
    if m[8] < OWN_OLDEST || m[8] > OWN_VERSION {
        why.say(format_args!("byte 8: format version {}, found {}; a file before version {} is rewritten by `set` from the data \
it was made from: version 10 added the column step, 9 removed the patch list, 8 made null residual 0, 7 removed the attribute byte and the domain name, \
and 5 removed the dense `bytes` (kind 0) and `alp` (kind 3) forms", OWN_VERSION, m[8], OWN_VERSION));
        return None;
    }
    if nparts(kind) != Some(np) {
        why.say(format_args!("byte 10: a constructor kind and part count {}, found kind {} with {} parts", Kinds, kind, np));
        return None;
    }
    if hdr as u64 > size {
        why.say(format_args!("byte {}: a part table ending at byte {}, the file is {} bytes", OWN_HEAD, hdr, size));
        return None;
    }
    let mut h = OwnHead { n, np, off: [0; OWN_MAXPARTS], len: [0; OWN_MAXPARTS], code: m[9], kind };
    let mut end = hdr as u64;
    for k in 0..np {
        let at = OWN_HEAD + 16 * k;
        let (off, l) = (le(m, at, 8), le(m, at + 8, 8));
        if off % 8 != 0 {
            why.say(format_args!("part {} at byte {}: a data offset that is a multiple of 8, \
found {}", k, at, off));
            return None;
        }
        if off < end + OWN_ROOM {
            why.say(format_args!("part {} at byte {}: {} reserved bytes after byte {} before its \
data, found offset {}", k, at, OWN_ROOM, end, off));
            return None;
        }
        if off > size || l > size - off {
            why.say(format_args!("part {} at byte {}: {} bytes from byte {}, the file is {} \
bytes", k, at, l, off, size));
            return None;
        }
        h.off[k] = off as usize;
        h.len[k] = l as usize;
        end = off + l;
    }
    Some(h)
}
/// own.rs `own_check`: what a kernel trusts about the parts and the file could have wrong -- the Frame of Reference block
/// widths and offsets (`coc_view`: "the stored offsets are trusted"), the ALP sections, and an id past its dictionary.
/// Residuals and the cached `maxv` and `bsum` cannot make a read leave its part, so they are not checked. False with
/// `why` filled. `p` are the parts, `kind`'s first `nparts(kind)` of them.
pub fn check(kind: u8, n: u64, p: [&[u8]; OWN_MAXPARTS], why: &mut Why) -> bool {
    if kind == 2 {
        if !check_coc(n, p, why) { return false }
    }
    // the dense kind's `n * width` is checked by `Own.lean`, which alone knows the type's width
    true
}
/// `check`'s Frame of Reference kind (2): the metadata part and the pack.
pub fn check_coc(n: u64, p: [&[u8]; OWN_MAXPARTS], why: &mut Why) -> bool {
    let (m, pk) = (p[0], p[1]);
    let nblk = m.len() / 33;
    if m.len() != 33 * nblk + 32 {
        why.say(format_args!("part 0: Frame of Reference metadata of 33 bytes a block and a 32-byte trailer, found {} bytes", m.len()));
        return false;
    }
    let lg = le(m, 32 * nblk + 16, 8);
    if !(crate::MIN_LG as u64..=crate::MAX_LG as u64).contains(&lg) {
        why.say(format_args!("part 0: a block size lg in {}..={}, found {}", crate::MIN_LG, crate::MAX_LG, lg));
        return false;
    }
    let blk = 1u64 << lg;
    if n > nblk as u64 * blk {
        why.say(format_args!("part 0: blocks for {} elements, found {} blocks of {}", n, nblk, blk));
        return false;
    }
    let step = le(m, 33 * nblk + 24, 8);
    if step == 0 || step >= 1 << 63 {
        why.say(format_args!("part 0: a step in 1..2^63, found {step}"));
        return false;
    }
    let meta = match Meta::new(m, n as usize) {
        Ok(meta) => meta,
        Err(_) => { why.say(format_args!("part 0: Frame of Reference metadata at an address that is not a multiple of 8")); return false }
    };
    // one branch-free pass that vectorises; only a file it rejects is walked again for the block
    let plen = pk.len() as u64;
    let bad = (0..nblk).fold(false, |bad, b| {
        let (wd, o) = (meta.w(b) as u64, meta.off[b]);
        bad | (wd > 64) | (o % 8 != 0) | (o > plen) | (blk * wd / 8 > plen.wrapping_sub(o))
    });
    if bad {
        for b in 0..nblk {
            let (wd, o) = (meta.w(b) as u64, meta.off[b]);
            let need = blk * wd / 8;
            if wd > 64 {
                why.say(format_args!("part 0 block {}: a residual width of 0..64 bits, found {}", b, wd));
                return false;
            }
            if o % 8 != 0 || o > plen || need > plen - o {
                why.say(format_args!("part 1 block {}: {} residual bytes at a pack offset that is a multiple of 8, found offset {} \
in a pack of {} bytes", b, need, o, plen));
                return false;
            }
        }
    }
    true
}
/// Lean `QAtomicType.code` at the constructor index `t` (Rel/Kernel/Value.lean's order, `scan::qtype_width`'s): the q
/// type code byte 9 of a column file holds; None past the last constructor.
pub fn qtype_code(t: u8) -> Option<u8> { [1u8, 4, 5, 6, 7, 8, 9, 10, 3, 11, 14, 12, 0].get(t as usize).copied() }
/// The constructor index whose `qtype_code` is `c`, None for a code of no atom: the inverse, read off `qtype_code`.
pub fn qtype_of_code(c: u8) -> Option<u8> { (0..=u8::MAX).find(|&t| qtype_code(t) == Some(c)) }

/// `qlean_own_map` at the atom type `t`: what `Enc.WF t n` adds to `check`, in the order of `Own.lean`'s `ownCol`, whose
/// texts the first three share: a type with a width, its code, kind 2; then the writer's layout (`Coc::std`, which the
/// Lean body does not model), every value of a `u1` column below 2 (`Column.u1Ok`: a block's base and widest
/// residual), a null row below `n` in each flagged block (`foRNul`), and no flagged block where `nul` is false
/// (`Kernel.hasNul`: a column of no null typed from its block headers alone). The trailer's `sumn` must equal `n` and its
/// `sumnul` be the type's null (`coc_sumnul`); `bsum` and `maxv` stay writer-trusted, nothing here recomputes them.
/// False with `why` filled.
pub fn fit(t: u8, nul: bool, h: &OwnHead, p: [&[u8]; OWN_MAXPARTS], why: &mut Why) -> bool {
    let code = qtype_code(t).unwrap_or(0);
    if crate::scan::qtype_width(t).is_none() {
        why.say(format_args!("type code {}: a type of no fixed width, which the own format holds no column of", code));
        return false;
    }
    if h.code != code { why.say(format_args!("byte 9: atom type code {}, found {}", code, h.code)); return false }
    if h.kind != 2 { why.say(format_args!("byte 10: a column of kind 2, found kind {}", h.kind)); return false }
    let n = h.n as usize;
    let c = match crate::coc::view(p[0], p[1], n) { Ok(c) if c.std(n) => c, _ => {
        why.say(format_args!("a Frame of Reference column of {} elements in the writer's layout (`Coc.foRStd`), found {} \
metadata bytes and a {}-byte pack", n, p[0].len(), p[1].len()));
        return false;
    } };
    let m = c.meta;
    if t == crate::csv::QT_U1 {
        if m.step != 1 { why.say(format_args!("part 0: a u1 column of step 1, found step {}", m.step)); return false }
        for b in 0..m.mblk {
            let (base, w) = (m.base[b] as u64, m.w(b));
            // a flagged block of base -1 is the writer's `{0, 1, null}`: residuals 0 (the null), 1 and 2 on every row of the
            // block; width 0 or 1 holds no other, a wider block is one residual compare `r > 2` (`Coc::res_find`)
            let nul01 = || m.nul(b) && base == u64::MAX
                && (w <= 1 || c.res_find([b], m.mblk << m.lg, (0, 2, true), |_, x| Some(x.iter().all(|&v| v == 0))) == Some(true));
            if base as u128 + ((1u128 << w.min(64)) - 1) >= 2 && !nul01() {
                why.say(format_args!("part 0 block {}: a u1 block of values 0 and 1, found base {} and residual \
width {}", b, base, w));
                return false;
            }
        }
    }
    if let Some(b) = c.nul_find(0..m.mblk, |b, x| x.iter().all(|&v| v == 0).then_some(b)) {
        why.say(format_args!("part 0 block {}: flagged as holding a null, and none of its rows below {} is one", b, n));
        return false;
    }
    if !nul && (0..m.mblk).any(|b| m.nul(b)) {
        why.say(format_args!("part 0: a block flagged as holding a null, in a column of type code {} read as holding none", code));
        return false;
    }
    // the summary trailer is the only part of the sums a reader can compare to something cheap: `bsum` and `maxv` stay trusted
    let (tn, tnul, w) = (le(p[0], 32 * m.mblk + 8, 8), le(p[0], 32 * m.mblk, 8) as i64, crate::scan::qtype_width(t).unwrap_or(0));
    if tn != h.n { why.say(format_args!("part 0 trailer: sumn {}, the count the block sums were taken at, found {}", h.n, tn)); return false }
    if tnul != crate::enc::coc_sumnul(w) {
        why.say(format_args!("part 0 trailer: sumnul {}, the null of a {}-byte element, found {}", crate::enc::coc_sumnul(w), w, tnul));
        return false;
    }
    true
}

/// What `map_at` hands the Lean side: the header's fields and the mapping with each part's `(offset, length)` in it,
/// which `lean::sarrays_in` turns into `ByteArray`s in place.
pub struct Mapped { pub n: u64, pub map: &'static mut [u8], pub spans: Vec<(usize, usize)> }
/// own.rs `qlean_own_map`: `map_with` and `fit` at the atom type `t`, so the column is `Enc.WF t n`, flagged nowhere
/// unless `nul`.
pub fn map_at(path: &CStr, t: u8, nul: bool) -> Result<Mapped, Fail> { map_with(path, |h, p, why| fit(t, nul, h, p, why)) }
/// own.rs `qlean_own_head` (`Own.lean`'s `ownHeadOf`): the side the file holds by its header, `None` a side of `1`
/// (kind 5) and `Some` the constructor index of a column's atom, with the count. No part is handed out, so the parts
/// are not checked and the mapping is unmapped.
pub fn head_at(path: &CStr) -> Result<(Option<u8>, u64), Fail> {
    let (m, _) = open(path)?;
    let mut buf = [0u8; 320];
    let h = head(m.as_slice(), &mut Why::new(&mut buf));
    m.unmap()?;
    let h = h.ok_or_else(|| Fail::User(text(&buf)))?;
    if h.kind == 5 { return Ok((None, h.n)) }
    let t = qtype_of_code(h.code).ok_or_else(|| Fail::User(format!("byte 9: an atom type code, found {}", h.code)))?;
    Ok((Some(t), h.n))
}
/// `path` mapped (`MAP_PRIVATE`, so the header write of a part copies the page and never reaches the file), refused
/// when it is a directory or shorter than a header.
fn open(path: &CStr) -> Result<(Map, os::Stat), Fail> {
    let f = File::open(path, os::O_RDONLY | os::O_CLOEXEC, 0)?;
    let st = f.stat()?;
    if st.mode & os::S_IFMT == os::S_IFDIR { return Err(Fail::Errno(os::EISDIR)) }
    let size = st.size as u64;
    if size < OWN_HEAD as u64 {
        return Err(Fail::User(format!("a {}-byte own-format header, the file is {} bytes", OWN_HEAD, size)));
    }
    // NORESERVE: only the header pages are ever written, so the file's size is not memory to commit; the mapping holds
    // the file, so the descriptor, dropped on return, has nothing left to report that a read could lose
    Ok((Map::file(&f, size as usize, os::PROT_READ | os::PROT_WRITE, os::MAP_PRIVATE | os::MAP_NORESERVE)?, st))
}
/// Maps `path` (`open`) and checks it, `head`, `check`, then `more`. The mapping is never unmapped, the lifetime rule of a
/// compact region: a persistent object has no count to say when the last `ByteArray` into it is gone; a refused file is
/// unmapped.
pub fn map_with(path: &CStr, more: impl FnOnce(&OwnHead, [&[u8]; OWN_MAXPARTS], &mut Why) -> bool) -> Result<Mapped, Fail> {
    let (m, st) = open(path)?;
    let mut buf = [0u8; 320];
    let mut why = Why::new(&mut buf);
    let h = head(m.as_slice(), &mut why);
    let none: &[u8] = &[];
    let ok = h.as_ref().is_some_and(|h| {
        let s = m.as_slice();
        let p = core::array::from_fn(|k| if k < h.np { &s[h.off[k]..h.off[k] + h.len[k]] } else { none });
        check(h.kind, h.n, p, &mut why) && more(h, p, &mut why)
    });
    let Some(h) = h.filter(|_| ok) else { m.unmap()?; return Err(Fail::User(text(&buf))) };
    let mut real = [0u8; os::PATH_MAX];
    let s = m.as_slice();
    let src = Src { at: s.as_ptr() as usize, size: s.len(), head: s[..OWN_HEAD + 16 * h.np].to_vec(), dev: st.dev, ino: st.ino,
                    path: os::realpath(path, &mut real)?.to_bytes_with_nul().to_vec() };
    MAPPED.with(|v| v.push(src));
    Ok(Mapped { n: h.n,
                spans: (0..h.np).map(|k| (h.off[k], h.len[k])).collect(), map: m.leak() })
}
#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    // kind 2, two parts of 16 bytes: hdr = 24 + 2 * 16 = 56, so part 0 sits at 56 + 32 = 88 and
    // part 1 at 88 + 16 + 32 = 136; the file is 160 bytes.
    #[test] fn head_ok() {
        let mut m = good(); m[16] = 7;
        let mut buf = [0u8; 64];
        let h = head(&m, &mut Why::new(&mut buf)).unwrap();
        assert_eq!((h.n, h.np, h.off[0], h.len[0], h.off[1], h.kind), (7, 2, 88, 16, 136, 2));
        m[16] = 0;
    }

    fn err(m: &[u8]) -> alloc::string::String {
        let mut buf = [0u8; 320];
        assert!(head(m, &mut Why::new(&mut buf)).is_none());
        let z = buf.iter().position(|&b| b == 0).unwrap();
        alloc::string::String::from_utf8(buf[..z].to_vec()).unwrap()
    }
    fn good() -> alloc::vec::Vec<u8> {
        let mut m = vec![0u8; 160];
        m[..8].copy_from_slice(b"qleancol");
        m[8] = OWN_VERSION; m[10] = 2; m[11] = 2;
        m[24..32].copy_from_slice(&88u64.to_le_bytes());
        m[32..40].copy_from_slice(&16u64.to_le_bytes());
        m[40..48].copy_from_slice(&136u64.to_le_bytes());
        m[48..56].copy_from_slice(&16u64.to_le_bytes());
        m
    }
    #[test] fn head_errors() {
        let mut m = good(); m[0] = b'x';
        assert_eq!(err(&m), "byte 0: the magic `qleancol`");
        let mut m = good(); m[8] = 4;
        assert!(err(&m).starts_with("byte 8: format version 10, found 4; a file before version 10 is rewritten by `set`"));
        // version 9 has no step in its metadata
        let mut m = good(); m[8] = 9;
        assert!(err(&m).starts_with("byte 8: format version 10, found 9; a file before version 10 is rewritten by `set` from the data \
it was made from: version 10 added the column step"));
        let mut m = good(); m[10] = 5;
        assert_eq!(err(&m), "byte 10: a constructor kind and part count 2:2 or 5:0, found kind 5 with 2 parts");
        let mut m = good(); m[11] = 1;
        assert_eq!(err(&m), "byte 10: a constructor kind and part count 2:2 or 5:0, found kind 2 with 1 parts");
        // kinds 0 (`bytes`), 1 (the bitmap) and 3 (`alp`) are no kind, whatever their part count
        for k in [0u8, 1, 3] {
            let mut m = good(); m[10] = k; m[11] = 1;
            assert_eq!(err(&m), format!("byte 10: a constructor kind and part count 2:2 or 5:0, found kind {k} with 1 parts"));
        }
        let mut m = good(); m[10] = 255; m[11] = 255;
        assert_eq!(err(&m), "byte 10: a constructor kind and part count 2:2 or 5:0, found kind 255 with 255 parts");
        let mut m = good(); m.truncate(40);
        assert_eq!(err(&m), "byte 24: a part table ending at byte 56, the file is 40 bytes");
        let mut m = good(); m[24] = 89;
        assert_eq!(err(&m), "part 0 at byte 24: a data offset that is a multiple of 8, found 89");
        let mut m = good(); m[24] = 80;
        assert_eq!(err(&m), "part 0 at byte 24: 32 reserved bytes after byte 56 before its data, found offset 80");
        let mut m = good(); m[40] = 128;
        assert_eq!(err(&m), "part 1 at byte 40: 32 reserved bytes after byte 104 before its data, found offset 128");
        let mut m = good(); m[32] = 80;
        assert_eq!(err(&m), "part 0 at byte 24: 80 bytes from byte 88, the file is 160 bytes");
    }

    // expected values: the C of e16b3fd (/data/tmp/qrs/K26/diff.c: 40000 parts of every kind, mutated headers, 0 mismatches)
    fn say(kind: u8, n: u64, p: [&[u8]; OWN_MAXPARTS]) -> (bool, alloc::string::String) {
        let mut buf = [0u8; 320];
        let ok = check(kind, n, p, &mut Why::new(&mut buf));
        let z = buf.iter().position(|&b| b == 0).unwrap();
        (ok, alloc::string::String::from_utf8(buf[..z].to_vec()).unwrap())
    }
    #[test] fn check_frame_of_reference_metadata() {
        let e: &[u8] = &[];
        assert_eq!(say(2, 0, [&[0; 20], e, e]).1, "part 0: Frame of Reference metadata of 33 bytes a block and a 32-byte trailer, found 20 bytes");
        let mut m = [0u8; 65];
        assert_eq!(say(2, 0, [&m, e, e]).1, "part 0: a block size lg in 6..=16, found 0");
        m[48] = 10;
        assert_eq!(say(2, 10, [&m, e, e]).1, "part 0: a step in 1..2^63, found 0");
        m[57] = 3;
        assert_eq!(say(2, 10, [&m, e, e]).1, ""); // a step above 1 is a column
        m[57] = 1; // the step, after one width byte
        m[48] = 0;
        assert_eq!(say(2, 2000, [&m, e, e]).1, "part 0: a block size lg in 6..=16, found 0");
        for lg in [5u8, 17] { m[48] = lg; assert_eq!(say(2, 10, [&m, e, e]).1, format!("part 0: a block size lg in 6..=16, found {lg}")) }
        m[48] = 10;
        assert_eq!(say(2, 2000, [&m, e, e]).1, "part 0: blocks for 2000 elements, found 1 blocks of 1024");
        m[48] = 6;
        assert_eq!(say(2, 65, [&m, e, e]).1, "part 0: blocks for 65 elements, found 1 blocks of 64");
        m[48] = 10;
        m[56] = 65; // block 0's width, past 64 bits
        assert_eq!(say(2, 10, [&m, &[0; 8], e]).1, "part 0 block 0: a residual width of 0..64 bits, found 65");
        m[56] = 8; // 1024 residual bytes in an 8-byte pack
        assert_eq!(say(2, 10, [&m, &[0; 8], e]).1, "part 1 block 0: 1024 residual bytes at a pack offset that is a multiple of 8, found offset 0 in a pack of 8 bytes");
    }

    // `fit` on `Coc.encode 8` of `ws` as a kind 2 file of `n` elements of the type at constructor index `t`, the
    // header's code and kind as given; the text it refuses with, "" where it passes
    fn fit_say(t: u8, code: u8, kind: u8, n: u64, ws: &[u64], edit: impl FnOnce(&mut [alloc::vec::Vec<u8>; 2])) -> alloc::string::String {
        let mut p = crate::testutil::enc_words(ws);
        edit(&mut p);
        let h = OwnHead { n, np: 2, off: [0; OWN_MAXPARTS], len: [0; OWN_MAXPARTS], code, kind };
        let mut buf = [0u8; 320];
        let ok = fit(t, true, &h, [&p[0], &p[1], &[]], &mut Why::new(&mut buf));
        assert_eq!(ok, buf[0] == 0, "fit: the answer and the text disagree");
        text(&buf)
    }
    #[test] fn fit_refuses_what_enc_wf_does() {
        use crate::csv::{QT_I64, QT_U1};
        let none = |_: &mut [alloc::vec::Vec<u8>; 2]| {};
        assert_eq!(fit_say(QT_I64, 7, 2, 3, &[5, 9, 6], none), "");
        assert_eq!(fit_say(12, 0, 2, 3, &[5, 9, 6], none), "type code 0: a type of no fixed width, which the own format holds no column of");
        assert_eq!(fit_say(QT_U1, 7, 2, 3, &[0, 1, 1], none), "byte 9: atom type code 1, found 7");
        assert_eq!(fit_say(QT_I64, 7, 5, 3, &[5, 9, 6], none), "byte 10: a column of kind 2, found kind 5");
        // one block for no element: the grid `Coc.foRStd` asks is no block
        assert_eq!(fit_say(QT_I64, 7, 2, 0, &[5, 9, 6], none),
            "a Frame of Reference column of 0 elements in the writer's layout (`Coc.foRStd`), found 65 metadata bytes and a 384-byte pack");
        // u1: 0 and 1 at width 1 pass; a 2 widens the block to 2 bits, a lone 5 among zeros to 3
assert_eq!(fit_say(QT_U1, 1, 2, 4, &[0, 1, 1, 0], none), "");
        assert_eq!(fit_say(QT_U1, 1, 2, 2, &[0, 2], none), "part 0 block 0: a u1 block of values 0 and 1, found base 0 and residual width 2");
        let mut z = alloc::vec![0u64; 1024]; z[7] = 5;
        assert_eq!(fit_say(QT_U1, 1, 2, 1024, &z, none), "part 0 block 0: a u1 block of values 0 and 1, found base 0 and residual width 3");
        z[7] = 1;
        assert_eq!(fit_say(QT_U1, 1, 2, 1024, &z, none), "");
        // a flagged block of base -1: residuals 0 (the null), 1 and 2 pass, a residual 3 (the value 2) is refused
        // the one width byte sits before the 8 step bytes
        let nul1 = |p: &mut [alloc::vec::Vec<u8>; 2]| { let w = p[0].len() - 9; p[0][w] |= crate::coc::NUL_FLAG };
        assert_eq!(fit_say(QT_U1, 1, 2, 3, &[u64::MAX, 0, 1], nul1), "");
        assert!(fit_say(QT_U1, 1, 2, 3, &[u64::MAX, 0, 2], nul1).starts_with("part 0 block 0: a u1 block of values 0 and 1"));
        // a flagged block: row 1 of [9, 5] is residual 0, the null; below n = 1 only row 0, residual 4, which is no null
        let flag = |p: &mut [alloc::vec::Vec<u8>; 2]| { let w = p[0].len() - 9; p[0][w] |= crate::coc::NUL_FLAG };
        assert_eq!(fit_say(QT_I64, 7, 2, 2, &[9, 5], flag), "");
        assert_eq!(fit_say(QT_I64, 7, 2, 1, &[9, 5], flag), "part 0 block 0: flagged as holding a null, and none of its rows below 1 is one");
    }
    // the trailer is writer-trusted except for the two words `fit` compares: sumn to n, sumnul to the type's null
    #[test] fn fit_refuses_a_wrong_trailer() {
        use crate::csv::QT_I64;
        // one block: the trailer starts at byte 32; sumnul, then sumn
        let sumn = |p: &mut [alloc::vec::Vec<u8>; 2]| p[0][40..48].copy_from_slice(&7u64.to_le_bytes());
        assert_eq!(fit_say(QT_I64, 7, 2, 3, &[5, 9, 6], sumn), "part 0 trailer: sumn 3, the count the block sums were taken at, found 7");
        let nul = |p: &mut [alloc::vec::Vec<u8>; 2]| p[0][32..40].copy_from_slice(&0i64.to_le_bytes());
        assert_eq!(fit_say(QT_I64, 7, 2, 3, &[5, 9, 6], nul), "part 0 trailer: sumnul -9223372036854775808, the null of a 8-byte element, found 0");
    }

    fn tmp(name: &str) -> alloc::ffi::CString {
        let d = std::path::PathBuf::from(std::env::var("TMPDIR").unwrap_or("/data/tmp/relk".into())).join("own-unit");
        let f = d.join(name);
        std::fs::create_dir_all(f.parent().unwrap()).expect("own tests: cannot create the scratch directory");
        alloc::ffi::CString::new(f.to_str().unwrap()).unwrap()
    }
    // an empty kind 2 column (no block, `lg` 10 in the trailer, an empty pack) written then mapped: the parts come
    // back at their offsets, the file is the layout of the header note
    #[test] fn write_then_map() {
        let p = tmp("w.col");
        let mut md = [0u8; 32]; md[7] = 0x80; md[16] = 10; md[24] = 1; // sumnul i64::MIN, sumn 0
        write(&p, 7, 2, 0, &[&md, &[]]).unwrap();
        let m = map_at(&p, crate::csv::QT_I64, true).unwrap();
        assert_eq!((m.n, m.spans.len()), (0, 2));
        assert_eq!(&m.map[m.spans[0].0..m.spans[0].0 + 32], &md);
        assert_eq!((m.spans[0].0 % 8, m.spans[1].0 % 8), (0, 0));
        let f = std::fs::read(p.to_str().unwrap()).unwrap();
        assert_eq!(&f[..12], b"qleancol\x0a\x07\x02\x02");
        assert_eq!(f.len(), m.spans[1].0 + OWN_ROOM as usize);
        // the typed map: the same file at its own type, and refused at another
        assert_eq!(map_at(&p, crate::csv::QT_I64, false).unwrap().n, 0);
        assert!(matches!(map_at(&p, crate::csv::QT_U1, false), Err(Fail::User(w)) if w == "byte 9: atom type code 1, found 7"));
    }
    // a mapped column written unchanged is its file copied, byte for byte, also over its own path; a part from elsewhere
    // is written
    #[test] fn write_copies_a_mapped_column() {
        let p = tmp("copy-src");
        let mut md = [0u8; 32]; md[7] = 0x80; md[16] = 10; md[24] = 1; // sumnul i64::MIN, sumn 0
        write(&p, 7, 2, 0, &[&md, &[]]).unwrap();
        let m = map_at(&p, crate::csv::QT_I64, true).unwrap();
        let parts: Vec<&[u8]> = m.spans.iter().map(|&(o, l)| &m.map[o..o + l]).collect();
        let before = COPIED.load(Ordering::Relaxed);
        let q = tmp("copy-dst");
        write(&q, 7, 2, 0, &parts).unwrap();
        assert_eq!(COPIED.load(Ordering::Relaxed), before + 1);
        let bytes = |c: &CStr| std::fs::read(c.to_str().unwrap()).unwrap();
        assert_eq!(bytes(&q), bytes(&p));
        write(&p, 7, 2, 0, &parts).unwrap();
        assert_eq!(bytes(&q), bytes(&p));
        let own: Vec<u8> = parts[0].to_vec();
        write(&q, 7, 2, 0, &[&own, parts[1]]).unwrap();
        assert_eq!(COPIED.load(Ordering::Relaxed), before + 2);
        assert_eq!(bytes(&q), bytes(&p));
    }
    #[test] fn write_refuses_and_fails() {
        let p = tmp("r.col");
        assert!(matches!(write(&p, 7, 6, 3, &[b"abc"]), Err(Fail::User(w)) if w == "a column of kind and part count \
2:2 or 5:0, given kind 6 with 1 parts"));
        assert!(matches!(write(&p, 7, 2, 3, &[b"abc"]), Err(Fail::User(_))));
        // kind 1, the bitmap, is no kind: refused at its old part count
        assert!(matches!(write(&p, 7, 1, 3, &[b"abc"]), Err(Fail::User(w)) if w.ends_with("given kind 1 with 1 parts")));
        // the worst case fits `write`'s buffer whole
        let mut buf = [0u8; OWN_WHY];
        refuse_head(255, usize::MAX, &mut Why::new(&mut buf));
        assert_eq!(text(&buf), "a column of kind and part count 2:2 or 5:0, given kind 255 with 18446744073709551615 parts");
        assert!(matches!(write(c"/dev/null/x", 7, 2, 3, &[b"abc", b"d"]), Err(Fail::Errno(20))));
        assert!(matches!(head_at(c"/data/tmp/relk-absent-dir/x"), Err(Fail::Errno(os::ENOENT))));
        assert!(matches!(head_at(c"/data/tmp"), Err(Fail::Errno(os::EISDIR))));
        let short = tmp("short.col");
        std::fs::write(short.to_str().unwrap(), b"qleancol").unwrap();
        assert!(matches!(head_at(&short), Err(Fail::User(w)) if w == "a 24-byte own-format header, the file is 8 bytes"));
    }
    // the header alone: a side of `1`, a column of i64, a code of no atom
    #[test] fn head_at_reads_the_side() {
        let p = tmp("h.col");
        write(&p, 0, 5, 9, &[]).unwrap();
        assert!(matches!(head_at(&p), Ok((None, 9))));
        let mut md = [0u8; 32]; md[7] = 0x80; md[16] = 10; md[24] = 1; // sumnul i64::MIN, sumn 0
        write(&p, 7, 2, 0, &[&md, &[]]).unwrap();
        assert!(matches!(head_at(&p), Ok((Some(crate::csv::QT_I64), 0))));
        write(&p, 2, 2, 0, &[&md, &[]]).unwrap();
        assert!(matches!(head_at(&p), Err(Fail::User(w)) if w == "byte 9: an atom type code, found 2"));
        assert!((0..=u8::MAX).all(|t| qtype_code(t).is_none_or(|c| qtype_of_code(c) == Some(t))));
    }
    // a target whose ancestors do not exist gets them; an ancestor that is a regular file is ENOTDIR, not success
    #[test] fn replace_makes_ancestors() {
        let p = tmp("mk/seed.bin");
        let d = std::path::Path::new(p.to_str().unwrap()).parent().unwrap().to_owned();
        std::fs::remove_dir_all(d.join("deep")).ok();
        let q = alloc::ffi::CString::new(d.join("deep/a/b/c.bin").to_str().unwrap()).unwrap();
        replace(&q, &[b"xy"]).unwrap();
        assert_eq!(std::fs::read(q.to_str().unwrap()).unwrap(), b"xy");
        std::fs::write(d.join("file"), b"f").unwrap();
        let bad = alloc::ffi::CString::new(d.join("file/x/c.bin").to_str().unwrap()).unwrap();
        assert_eq!(replace(&bad, &[b"z"]), Err(20));
    }
    // a replace keeps the mode of the file it replaces and leaves no temporary
    #[test] fn replace_keeps_mode() {
        use std::os::unix::fs::PermissionsExt;
        let p = tmp("alone/m.bin");
        std::fs::write(p.to_str().unwrap(), b"old").unwrap();
        std::fs::set_permissions(p.to_str().unwrap(), std::fs::Permissions::from_mode(0o640)).unwrap();
        replace(&p, &[b"ne", b"w!"]).unwrap();
        assert_eq!(std::fs::read(p.to_str().unwrap()).unwrap(), b"new!");
        assert_eq!(std::fs::metadata(p.to_str().unwrap()).unwrap().permissions().mode() & 0o7777, 0o640);
        let n = std::fs::read_dir(std::path::Path::new(p.to_str().unwrap()).parent().unwrap()).unwrap()
            .filter(|e| e.as_ref().unwrap().file_name().to_str().unwrap().ends_with(".tmp")).count();
        assert_eq!(n, 0);
    }
}
