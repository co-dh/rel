import Rel.Programs.Prelude

/-! An `i64` and an `f64` operand of one verb: the text front end refuses it naming both objects. In a `rel_module` the
    pair `⟨a, b⟩ : N ⟶ N × F` composed with `plus : F × F ⟶ F` is a Lean type error, so the row stays here. The
    rows on values are in `Rel.Lang.TestFloatArith`. -/

namespace Rel.Lang.TestFloatArithText

-- an `i64` and an `f64` operand: refused naming both objects; the program casts one with `$` first
/-- error: line 17, col 24: the source of the right factor of a composition: found N×N, expected N×F -/
#guard_msgs in
rel_program mixedT where
    obj N
    obj F : f64
    a : N ⟶ N ≜ {(0,1)}
    b : N ⟶ F ≜ {(0,1.5)}
    c : N ⟶ F ≜ ⟨a, b⟩ plus

end Rel.Lang.TestFloatArithText
