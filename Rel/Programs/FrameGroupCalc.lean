import Rel.Programs.FrameCalc

rel_module

/-! # The dataframe library, part 2: sorting and grouping (`doc/dataframe-design.zh.typ` §3.1), as Lean declarations

The rows of `Rel.Programs.frameGroup`, ported on `Rel.Programs.FrameCalc`: positions are an object `P` (FrameCalc), and a row that
counts or sorts takes the position universe `U` (`count`, `asc`, `iasc`, `length`), as FrameCalc's rows do. A column
`c : ν ⟶ γ` is the frame composed with a field (`x ≫ a`); a group is numbered by the first occurrence of its key, in
position order. The old `rel_program frameGroup` stays while the `TestFrame*` files and the benches open it.

The rows that sort on a pair (value, position) take its order from the prelude's `lt` (`Prod.Lex`).
The fixtures are `Rel.Lang.TestFrameGroup`: one `#rel_compile` of a library and its fixtures runs past a
declaration's heartbeats at the command. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Programs.FrameGroupCalc

variable {A B C D P : Obj} [OfNat P.El 0]

/-- `at 0` of the ascending image is the first position of each key: no self-join. -/
def firstOcc (U : P ⟶ P) (c : P ⟶ C) : P ⟶ P :=
  Row.dom c ≫ asc U (ran (agg c° («at» 0)))
/-- q's group as a relation: group number ↦ the positions holding its key, given the first occurrences `p`. -/
def groupOn (p : P ⟶ P) (c : P ⟶ C) : P ⟶ P := p ≫ c ≫ c°
def group (U : P ⟶ P) (c : P ⟶ C) : P ⟶ P := groupOn (firstOcc U c) c
def distinct (U : P ⟶ P) (x : P ⟶ B) : P ⟶ B := firstOcc U x ≫ x
/-- q's `group c`: each group's key beside its positions ascending, a cell `aggregateCol`'s `f` reads as it is (the
    row `groups`, so the groups are never expanded to rows). -/
def groups (U : P ⟶ P) (c : P ⟶ C) : P ⟶ C × P.L :=
  pair (distinct U c) (agg (distinct U c ≫ c°) 𝟙)

/-- The key column and its first occurrences are arguments, so each is computed once (a table) and read by both the
    keys and the groups. -/
def aggregateOn (p : P ⟶ P) (c : P ⟶ C) (f : P.L ⟶ D) : P ⟶ C × D :=
  pair (p ≫ c) (agg (groupOn p c) f)
def aggregateCol (U : P ⟶ P) (c : P ⟶ C) (f : P.L ⟶ D) : P ⟶ C × D :=
  groups U c ≫ pair π₁ (π₂ ≫ f)
def aggregate (U : P ⟶ P) (a : B ⟶ C) (f : P.L ⟶ D) (x : P ⟶ B) : P ⟶ C × D :=
  aggregateCol U (x ≫ a) f
def collect (U : P ⟶ P) (a : B ⟶ C) (c : B ⟶ D) (x : P ⟶ B) : P ⟶ C × D.L :=
  aggregate U a (L (x ≫ c)) x
def valueCounts (U : P ⟶ P) (a : B ⟶ C) (x : P ⟶ B) : P ⟶ C × P :=
  aggregate U a (length U) x
def countDistinct (U : P ⟶ P) (x : P ⟶ B) : Obj.one ⟶ P := count U (distinct U x)
/-- The last position of each group, in group order. -/
def lastOcc (U : P ⟶ P) (c : P ⟶ C) : P ⟶ P := agg (group U c) last

/-- q's idesc: `r` reverses the positions (`i ↦ n-1-i`), so the ascending order of `(c, r)` read backwards is
    descending in `c` with ties in position order. -/
def idesc (U : P ⟶ P) (c : P ⟶ C) : P ⟶ P :=
  let r := Row.dom c ≫ pair ((⊤ : P ⟶ Obj.one) ≫ count U c) (succ U) ≫ minus
  r ≫ asc U (ran (pair c r)) ≫ π₂ ≫ r
def sortBy (U : P ⟶ P) (a : B ⟶ C) (x : P ⟶ B) : P ⟶ B := Row.dom x ≫ iasc U (x ≫ a) ≫ x
def topBy (U : P ⟶ P) (n : Obj.one ⟶ Obj.long) (a : B ⟶ C) (x : P ⟶ B) : P ⟶ B :=
  Take U n (sortBy U a x)
def sortByDesc (U : P ⟶ P) (a : B ⟶ C) (x : P ⟶ B) : P ⟶ B :=
  Row.dom x ≫ idesc U (x ≫ a) ≫ x
def topK (U : P ⟶ P) (n : Obj.one ⟶ Obj.long) (a : B ⟶ C) (x : P ⟶ B) : P ⟶ B :=
  Take U n (sortByDesc U a x)
/-- The most frequent value of `a`, the first to occur among equals. -/
def mode (U : P ⟶ P) (a : B ⟶ C) (x : P ⟶ B) : Obj.one ⟶ C :=
  let v := valueCounts U a x
  let s := idesc U (v ≫ π₂) ≫ v ≫ π₁
  summarize («at» 0) s ≫ s
#rel_compile prog

end Rel.Programs.FrameGroupCalc
