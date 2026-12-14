import Rel.Programs.FrameCalc

rel_module

/-! # The dataframe library, part 2: sorting and grouping (`doc/dataframe-design.zh.typ` §3.1), as Lean declarations

The rows of `Rel.Programs.frameGroup`, ported on `Rel.Programs.FrameCalc`: positions are `Obj.long`, and a row that
counts or sorts takes the position universe `U` (`count`, `asc`, `iasc`, `length`), as FrameCalc's rows do. A column
`c : ν ⟶ γ` is the frame composed with a field (`x ≫ a`); a group is numbered by the first occurrence of its key, in
position order. The old `rel_program frameGroup` stays while the `TestFrame*` files and the benches open it.

Not ported: `lastOcc`, whose `last` has no compiled form (the prelude's `last` is refused through `snoc`/`cat`, and
`#rel_compile` reads neither `Row.snoc` nor `Row.at` in a body); `idesc`, `sortBy`, `topBy`, `sortByDesc`,
`topK`, `mode`: each sorts on a pair (value, position)
(`iasc`, or `asc` of `⟨c, r⟩`), and `#rel_compile` takes the order of a pair from the prelude's `lt`, which
`Rel.Programs.Prelude.Lean` does not define (its own `iasc` is refused the same way).
The fixtures are `Rel.Lang.TestFrameGroup`: one `#rel_compile` of a library and its fixtures runs past a
declaration's heartbeats at the command. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Programs.FrameGroupCalc

variable {A B C D : Obj}

/-- `at 0` of the ascending image is the first position of each key: no self-join. -/
def firstOcc (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long :=
  Row.dom c ≫ asc U (ran (agg c° («at» 0)))
/-- q's group as a relation: group number ↦ the positions holding its key, given the first occurrences `p`. -/
def groupOn (p : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long := p ≫ c ≫ c°
def group (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long := groupOn (firstOcc U c) c
def distinct (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ B := firstOcc U x ≫ x

/-- The key column and its first occurrences are arguments, so each is computed once (a table) and read by both the
    keys and the groups. -/
def aggregateOn (p : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) (f : Obj.long.L ⟶ D) : Obj.long ⟶ C × D :=
  pair (p ≫ c) (agg (groupOn p c) f)
def aggregateCol (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) (f : Obj.long.L ⟶ D) : Obj.long ⟶ C × D :=
  aggregateOn (firstOcc U c) c f
def aggregate (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (f : Obj.long.L ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ C × D :=
  aggregateCol U (x ≫ a) f
def collect (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (c : B ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ C × D.L :=
  aggregate U a (L (x ≫ c)) x
def valueCounts (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ C × Obj.long :=
  aggregate U a (length U) x
def countDistinct (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long := count U (distinct U x)
#rel_compile prog

end Rel.Programs.FrameGroupCalc
