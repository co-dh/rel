module public import Rel.Programs.FrameCalc @[expose] public section

rel_module

/-! # The dataframe library, part 2: sorting and grouping (`doc/dataframe-design.zh.typ` §3.1), as Lean declarations

The rows of the former `rel_program frameGroup`, ported on `Rel.Programs.FrameCalc`: positions are an object `P`
(FrameCalc), and a row that counts or sorts takes the position universe `U` (`count`, `asc`, `iasc`, `length`), as
FrameCalc's rows do. A column `c : ν ⟶ γ` is the frame composed with a field (`x ≫ a`); a group is numbered by the first
occurrence of its key, in position order.

The rows that sort on a pair (value, position) take its order from the prelude's `lt` (`Prod.Lex`).
The fixtures are `Rel.Lang.TestFrameGroup`: one `#rel_compile` of a library and its fixtures runs past a
declaration's heartbeats at the command. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Programs.FrameGroupCalc

variable {A B C D P : Obj} [OfNat P.El 0]

/-- `at 0` of the ascending image is the first position of each key: no self-join. -/
def firstOcc (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long :=
  Row.dom c ≫ asc (ran (agg c° («at» 0)))
/-- q's group as a relation: group number ↦ the positions holding its key, given the first occurrences `p`. -/
def groupOn (p : P ⟶ P) (c : P ⟶ C) : P ⟶ P := p ≫ c ≫ c°
def group (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long := groupOn (firstOcc c) c
def distinct (x : Obj.long ⟶ B) : Obj.long ⟶ B := firstOcc x ≫ x
/-- q's `group c`: each group's key beside its positions ascending, a cell `aggregateCol`'s `f` reads as it is (the
    row `groups`, so the groups are never expanded to rows). -/
def groups (c : Obj.long ⟶ C) : Obj.long ⟶ C × Obj.long.L :=
  pair (distinct c) (agg (distinct c ≫ c°) 𝟙)

/-- The key column and its first occurrences are arguments, so each is computed once (a table) and read by both the
    keys and the groups. -/
def aggregateOn (p : P ⟶ P) (c : P ⟶ C) (f : P.L ⟶ D) : P ⟶ C × D :=
  pair (p ≫ c) (agg (groupOn p c) f)
def aggregateCol (c : Obj.long ⟶ C) (f : Obj.long.L ⟶ D) : Obj.long ⟶ C × D :=
  groups c ≫ pair π₁ (π₂ ≫ f)
def aggregate (a : B ⟶ C) (f : Obj.long.L ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ C × D :=
  aggregateCol (x ≫ a) f
def collect (a : B ⟶ C) (c : B ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ C × D.L :=
  aggregate a (L (x ≫ c)) x
def valueCounts (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ C × Obj.long :=
  aggregate a (length U) x
def countDistinct (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long := count U (distinct x)
/-- The last position of each group, in group order. -/
def lastOcc (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long := agg (group c) last

/-- q's idesc: `r` reverses the positions (`i ↦ n-1-i`), so the ascending order of `(c, r)` read backwards is
    descending in `c` with ties in position order. -/
def idesc (U : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ C) : Obj.long ⟶ Obj.long :=
  let r := Row.dom c ≫ pair ((⊤ : Obj.long ⟶ Obj.one) ≫ count U c) (succ U) ≫ minus
  r ≫ asc (ran (pair c r)) ≫ π₂ ≫ r
def sortBy (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B := Row.dom x ≫ iasc (x ≫ a) ≫ x
def topBy (U : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Take U n (sortBy a x)
def sortByDesc (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Row.dom x ≫ idesc U (x ≫ a) ≫ x
def topK (U : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Take U n (sortByDesc U a x)
/-- The most frequent value of `a`, the first to occur among equals. -/
def mode (U : Obj.long ⟶ Obj.long) (a : B ⟶ C) (x : Obj.long ⟶ B) : Obj.one ⟶ C :=
  let v := valueCounts U a x
  let s := idesc U (v ≫ π₂) ≫ v ≫ π₁
  summarize («at» 0) s ≫ s

end Rel.Programs.FrameGroupCalc
