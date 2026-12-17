//! own.rs's Lean exports: the column writer and mapper, the side-of-`1` writer and the header reader (`own.rs` holds the
//! file format and the logic). Each is an `IO` extern, so none takes a world argument in Lean 4.28; a failure is an errno
//! the Lean side reports as `path. OS reports: <strerror>`, or the text of a refusal.
#![deny(unsafe_code)]
use crate::lean::{B, Io, O, export};
use crate::own::Fail;
#[cfg(all(feature = "ffi", not(any(test, feature = "std"))))]
use {crate::blocks::tag::POS, crate::lean::{box_usize_o, boxed, ctor, sarrays_in}, crate::own};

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
    /// (`own::map_at`), no block flagged unless `nul`. `IO ((n : USize) × {e : Enc // Enc.WF t n e ∧ …})`: a `Sigma.mk`
    /// of the boxed `USize` and the `foR` ctor of the two parts, each a `ByteArray` inside the mapping; the subtype is erased.
    fn qlean_own_map(path: B, t: u8, nul: u8) -> O {
        answer(own::map_at(path.cstr(), t, nul != 0).map(|m| {
            let [md, pk]: [O; 2] = sarrays_in(m.map, &m.spans).try_into().ok().expect("own::map_at: a kind 2 file has two parts");
            ctor(0, [box_usize_o(m.n as usize), ctor(0, [md, pk], &[])], &[])
        }), path)
    }

    /// `Db.ownWriteOne`: a side of `1` of `count` rows, a kind 5 file of type code 0 and no part. `IO Unit`.
    fn qlean_own_write_one(path: B, count: usize) -> O {
        answer(own::write(path.cstr(), 0, 5, count as u64, &[]).map(|()| boxed(0)), path)
    }

    /// `Db.ownHead`: the side the file holds by its header (`own::head_at`). `IO (Option QAtomicType × USize)`: a
    /// `Prod.mk` of `none` (box 0) or `some` of the boxed constructor index, and the boxed `USize`.
    fn qlean_own_head(path: B) -> O {
        answer(own::head_at(path.cstr()).map(|(t, n)| {
            ctor(0, [t.map_or(boxed(0), |t| ctor(1, [boxed(t as usize)], &[])), box_usize_o(n as usize)], &[])
        }), path)
    }

}
