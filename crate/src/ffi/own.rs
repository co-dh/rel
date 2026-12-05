//! own.rs's Lean exports: the whole-file replace, the column writer and the column mapper (`own.rs` holds the file format and
//! the logic). Each is an `IO` extern, so none takes a world argument in Lean 4.28; a failure is an errno the Lean side reports
//! as `path. OS reports: <strerror>`, or the text of a refusal.
#![deny(unsafe_code)]
use crate::lean::{B, Io, O, export};
use crate::own::Fail;
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
use {alloc::vec::Vec, crate::blocks::tag::POS, crate::lean::{arr, box_usize_o, boxed, ctor, sarrays_in}, crate::own};

pub fn answer(r: Result<O, Fail>, path: B) -> O {
    match r { Ok(v) => Io::ok(v), Err(Fail::Errno(e)) => Io::errno(e, Some(path)), Err(Fail::User(w)) => Io::user(&w) }
}

export! {

    /// `Db.ownWrite`: the column `e` of `count` elements of type code `code` as a kind 2 file of its `foR`'s metadata and
    /// pack; positions (`Enc.pos`) have no file, so nothing is written. `IO Unit`.
    fn qlean_own_write(path: B, code: u8, count: usize, e: B) -> O {
        if e.tag() == POS { return Io::ok(boxed(0)) }
        answer(own::write(path.cstr(), code, 2, count as u64, &[e.field(0).bytes(), e.field(1).bytes()]).map(|()| boxed(0)), path)
    }

    /// `Db.ownMap`: the column the file holds at the atom type of constructor index `t`, checked to be `Enc.WF t n`
    /// (`own::map_at`). `IO ((n : USize) × {e : Enc // Enc.WF t n e})`: a `Sigma.mk` of the boxed `USize` and the `foR`
    /// ctor of the two parts, each a `ByteArray` inside the mapping; the subtype is erased.
    fn qlean_own_map(path: B, t: u8) -> O {
        answer(own::map_at(path.cstr(), t).map(|m| {
            let [md, pk]: [O; 2] = sarrays_in(m.map, &m.spans).try_into().ok().expect("own::map_at: a kind 2 file has two parts");
            ctor(0, [box_usize_o(m.n as usize), ctor(0, [md, pk], &[])], &[])
        }), path)
    }

    /// `Db.ownWriteFile`: the one column writer of any kind. `parts` are the constructor's `ByteArray`s in the order the
    /// header note of `own.rs` lists them. `IO Unit`.
    fn qlean_own_write_file(path: B, code: u8, kind: u8, count: usize, parts: B) -> O {
        let ps: Vec<&[u8]> = parts.array().iter().map(|p| p.bytes()).collect();
        answer(own::write(path.cstr(), code, kind, count as u64, &ps).map(|()| boxed(0)), path)
    }

    /// `Db.ownMapFile`: the `OwnFile` the file holds, each part a `ByteArray` inside the mapping. `IO OwnFile`, whose ctor
    /// holds `parts` as its object, then the `USize` `count`, then the bytes `code`, `kind`.
    fn qlean_own_map_file(path: B) -> O {
        answer(own::map(path.cstr()).map(|m| {
            let mut sc = [0u8; 10];
            sc[..8].copy_from_slice(&(m.n as usize).to_ne_bytes());
            sc[8..].copy_from_slice(&[m.code, m.kind]);
            ctor(0, [arr(sarrays_in(m.map, &m.spans).into_iter())], &sc)
        }), path)
    }

}
