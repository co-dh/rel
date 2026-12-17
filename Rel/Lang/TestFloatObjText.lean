import Rel.Programs.Prelude

/-! The text front end's atom names and literal errors (`Elab.wordAt`, `Expand.placeholdersFor`), kept as
    `rel_program` rows: an atom name is a Lean constructor in a `rel_module` and a literal a Lean term, so these
    messages have no `rel_module` form. The rows on values are in `Rel.Lang.TestFloatObj`. -/

namespace Rel.Lang.TestFloatObjText

-- a symbol is its id (PLAN 8.3), an 8-byte atom ordered as `i64`, so `sym` is declared
#guard_msgs in
rel_program symT where
    obj S : sym

/-- error: line 17, col 13: an object of general is not declared: no literal of general is stored; the atoms are [u8, i16, i32, i64, f32, f64, char, i8, sym, date, datetime, nat] -/
#guard_msgs in
rel_program generalT where
    obj G : general

/-- error: line 22, col 13: unknown atom 'float'; the atoms are [u8, i16, i32, i64, f32, f64, char, i8, sym, date, datetime, nat] -/
#guard_msgs in
rel_program unknownT where
    obj U : float

/-- error: line 28, col 17: '2.5' is not an element of N, an object of i64 -/
#guard_msgs in
rel_program floatAtLongT where
    obj N
    x : N ⟶ N ≜ {(2.5,1)}

/-- error: line 34, col 17: 'nan' is not an element of F, an object of f64 -/
#guard_msgs in
rel_program nanT where
    obj F : f64
    x : F ⟶ F ≜ {(nan,1)}

-- objects at ten atoms leave three placeholders (`general`, `u1`, `sym`), too few for four object variables: the
-- call reports it (`Expand.placeholdersFor`), not the expansion it would otherwise fall back to
/-- error: line 51, col 5: `g` has 4 object variables, and only 3 atoms no object in scope is stored at stand for them ([general, u1, sym]) -/
#guard_msgs in
rel_program fewPlaceholdersT where
    obj A : u8
    obj B : i16
    obj C : i32
    obj D : f32
    obj F : f64
    obj H : char
    obj I : i8
    obj J : date
    obj K : datetime
    obj N : nat
    g(R : E ⟶ L, S : M ⟶ O) : E ⟶ L ≜ R
    x : F ⟶ F ≜ {(2.5,1)}
    y : F ⟶ F ≜ g(x, x)

end Rel.Lang.TestFloatObjText
