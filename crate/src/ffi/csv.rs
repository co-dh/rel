//! csv.rs's Lean exports: the CSV reader and writer. `IO` externs (no world argument in Lean 4.28); a failure is an errno
//! the Lean side reports as the runtime's `IO.Error` for the path, or the model's refusal text after `{path}: `.
#![deny(unsafe_code)]
use crate::lean::export;
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
use {alloc::{format, string::String, vec::Vec}, core::sync::atomic::AtomicUsize,
     crate::{DEFAULT_LG, csv::{self, Col}, ffi::Sink, lean::{B, O, box_usize_o, boxed, ctor}, own::{self, Fail}, scan}};

/// The schema `CsvCols` (`List (String × CsvShape × QAtomicType × List String)`) as columns: each pair a ctor of two
/// fields, the enums `CsvShape` and `QAtomicType` boxed constructor indices.
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
fn cols<'a>(mut l: B<'a>) -> Result<Vec<Col<'a>>, String> {
    let s = |o: B<'a>| core::str::from_utf8(o.str_bytes()).map_err(|e| format!("CsvCols: a column name that is not UTF-8: {e}"));
    let mut v = Vec::new();
    while !l.is_scalar() {
        let (c, sh) = (l.field(0), l.field(0).field(1));
        let rest = sh.field(1);
        let (mut ns, mut k) = (Vec::new(), rest.field(1));
        while !k.is_scalar() { ns.push(s(k.field(0))?); k = k.field(1) }
        let (name, k) = (s(c.field(0))?, sh.field(0).unbox());
        if k > csv::SH_LAST as usize { return Err(format!("CsvCols: column '{name}' has CsvShape constructor {k}; the reader knows 0 to {} (atom, null, text, opt)", csv::SH_LAST)) }
        v.push(Col { name, shape: k as u8, t: rest.field(0).unbox() as u8, names: ns });
        l = l.field(1);
    }
    Ok(v)
}

/// `Db.csvRead path cols`: the file mapped, then `csvWords`' checks in its order; each part of each column (`layout`'s)
/// goes to its own `Sink` a block at a time (`csv::fill` is the producer's step), so no column is ever held decoded.
/// `IO (USize × List (USize × Enc))`, each `Enc` a `foR` of 8-byte words, as `wordsFoR` builds, beside its count.
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
fn read(path: B, cs: B, sep: u8) -> Result<O, Fail> {
    let m = csv::map(path.cstr())?;
    let b = m.as_ref().map_or(&[][..], |m| m.as_slice());
    let at = |e: String| Fail::User(format!("{}: {e}", String::from_utf8_lossy(path.str_bytes())));
    let cs = cols(cs).map_err(at)?;
    csv::dialect(sep).map_err(at)?;
    csv::schema(&cs).map_err(at)?;
    let lx = csv::lex(b, &cs, sep, DEFAULT_LG).map_err(at)?;
    csv::header(&cs, &lx).map_err(at)?;
    let bad: Vec<AtomicUsize> = cs.iter().map(|_| AtomicUsize::new(usize::MAX)).collect();
    let mut es: Vec<O> = Vec::new();
    // a writer's refusal waits for `csv::refusal`: the body refuses every bad field before it writes (`csvEncs`)
    let mut refused: Option<String> = None;
    for (c, (col, bad)) in cs.iter().zip(&bad).enumerate() {
        // an in-band nullable's one encoding: its values under its null bitmap (`wordsOpt v (nulMap f)`)
        for (part, k) in csv::counts(&lx, c, col).into_iter().enumerate() {
            let mut s = Sink::new(k, 8).map_err(at)?.enc();
            if col.shape == csv::SH_OPT { s = s.no_min(&format!("column '{}'", col.name)) }
            match s.answer_nul(&|buf: &mut [i64], lo: usize| csv::fill(b, &lx, c, col, part, lo, buf, bad), lx.nul(c)) {
                Ok(e) => es.push(ctor(0, [box_usize_o(k), e], &[])),
                Err(e) => { refused.get_or_insert(e); }
            }
        }
    }
    csv::refusal(b, &lx, &cs, &bad).map_err(at)?;
    if let Some(e) = refused { return Err(at(e)) }
    if let Some(m) = m { m.unmap()? }
    Ok(ctor(0, [box_usize_o(lx.n), es.into_iter().rev().fold(boxed(0), |t, h| ctor(1, [h, t], &[]))], &[]))
}

/// `Db.csvWrite path cols n es`, in its body's order: the parent directories (`createDirAll`), the part count, each part
/// read as `rawAll` reads it at its count (`scan::raw_all`: any `Enc` form, a block at a time through `Col::load`, never
/// decoded whole, `CsvShape.atoms`), `csvText`'s schema refusals, then the rows
/// (`csv::write`). `IO Unit`.
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
fn write(path: B, cs: B, sep: u8, n: usize, es: B) -> Result<O, Fail> {
    own::mkdirs(path.cstr())?;
    let at = |e: String| Fail::User(format!("{}: {e}", String::from_utf8_lossy(path.str_bytes())));
    let cs = cols(cs).map_err(at)?;
    let (mut v, mut l) = (Vec::new(), es);
    while !l.is_scalar() { v.push((l.field(0).field(0).usize_field(0), l.field(0).field(1))); l = l.field(1) }
    csv::arity(&cs, v.len()).map_err(at)?;
    // each encoding's atom, `CsvShape.atoms`
    let ts = cs.iter().flat_map(|c| csv::atoms(c));
    let src = ts.zip(&v).map(|(t, &(k, e))| scan::raw_all(t, k, e)).collect::<Result<Vec<_>, _>>().map_err(at)?;
    csv::dialect(sep).map_err(at)?;
    csv::schema(&cs).map_err(at)?;
    // each part read from its encoding: its raw words, or its null flags read on the block (`Csv.raws`)
    let ps = csv::parts(&cs);
    let cnt: Vec<usize> = ps.iter().map(|p| v[p.0].0).collect();
    let mut tmp = alloc::vec![0u8; 8 << DEFAULT_LG];
    csv::write(path.cstr(), &cs, sep, n, &cnt, DEFAULT_LG, |p, lo, out| match ps[p] {
        (e, true) => src[e].nuls(lo, out),
        (e, false) => src[e].load(lo, out, &mut tmp),
    })
        .map_err(|e| match e { Fail::User(t) => at(t), e => e })?;
    Ok(boxed(0))
}

export! {

    /// `Db.csvRead` (Rel/Kernel/Db/Csv.lean).
    fn qlean_csv_read(path: B, cols: B, sep: u8) -> O { super::own::answer(read(path, cols, sep), path) }

    /// `Db.csvWrite` (Rel/Kernel/Db/Csv.lean).
    fn qlean_csv_write(path: B, cols: B, sep: u8, n: usize, es: B) -> O { super::own::answer(write(path, cols, sep, n, es), path) }

}
