import Rel.Programs.FrameCalc

rel_module

/-! # The dataframe library, part 2: sorting and grouping (`doc/dataframe-design.zh.typ` §3.1), as Lean declarations

The rows of `Rel.Programs.frameGroup`, ported on `Rel.Programs.FrameCalc`: positions are `Obj.long`, and a row that
counts or sorts takes the position universe `U` (`count`, `asc`, `iasc`, `length`), as FrameCalc's rows do. A column
`c : ν ⟶ γ` is the frame composed with a field (`x ≫ a`); a group is numbered by the first occurrence of its key, in
position order. The old `rel_program frameGroup` stays while the `TestFrame*` files and the benches open it.

The rows that sort on a pair (value, position) take its order from the prelude's `lt` (`Prod.Lex`).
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
/-- q's `group c`: each group's key beside its positions ascending, a cell `aggregateCol`'s `f` reads as it is (the
    row `groups`, so the groups are never expanded to rows). -/
def groups (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ C × Obj.long.L :=
  pair (distinct U c) (agg (distinct U c ≫ c°) 𝟙)

/-- The key column and its first occurrences are arguments, so each is computed once (a table) and read by both the
    keys and the groups. -/
def aggregateOn (p : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) (f : Obj.long.L ⟶ D) : Obj.long ⟶ C × D :=
  pair (p ≫ c) (agg (groupOn p c) f)
def aggregateCol (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) (f : Obj.long.L ⟶ D) : Obj.long ⟶ C × D :=
  groups U c ≫ pair π₁ (π₂ ≫ f)
def aggregate (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (f : Obj.long.L ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ C × D :=
  aggregateCol U (x ≫ a) f
def collect (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (c : B ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ C × D.L :=
  aggregate U a (L (x ≫ c)) x
def valueCounts (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ C × Obj.long :=
  aggregate U a (length U) x
def countDistinct (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long := count U (distinct U x)
/-- The last position of each group, in group order. -/
def lastOcc (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long := agg (group U c) last

/-- q's idesc: `r` reverses the positions (`i ↦ n-1-i`), so the ascending order of `(c, r)` read backwards is
    descending in `c` with ties in position order. -/
def idesc (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long :=
  let r := Row.dom c ≫ pair ((⊤ : Obj.long ⟶ Obj.one) ≫ count U c) (succ U) ≫ minus
  r ≫ asc U (ran (pair c r)) ≫ π₂ ≫ r
def sortBy (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B := Row.dom x ≫ iasc U (x ≫ a) ≫ x
def topBy (U : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Take U n (sortBy U a x)
def sortByDesc (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Row.dom x ≫ idesc U (x ≫ a) ≫ x
def topK (U : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Take U n (sortByDesc U a x)
/-- The most frequent value of `a`, the first to occur among equals. -/
def mode (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.one ⟶ C :=
  let v := valueCounts U a x
  let s := idesc U (v ≫ π₂) ≫ v ≫ π₁
  summarize («at» 0) s ≫ s
#rel_compile prog

end Rel.Programs.FrameGroupCalc
