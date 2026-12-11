import Rel.Lang.RelCompile
import Rel.Lang.HomPrelude
import Rel.Programs.Prelude.SourceLean
import Rel.Programs.Aop.A5_7Lean

/-! Shortest paths on a cylinder (B&dM §7.4) as plain Lean declarations (`doc/rel-lean-subset.zh.typ`): the pilot
    beside `Rel.Programs.CylinderList`. A column is `N A`, the candidate moves of one a set `P (N A)`. -/

namespace Rel.Programs.cylinderListLean
open Rel Rel.Prog
-- the prelude words and laws from the generated module, the one source (`make gen-lean`)
open Rel.Programs.preludeLean (snoc setify τ union est lamIdDom lamUnionDom memLax lamListMemDom)
open Rel.Programs.aopA5_7Lean (unionSlides)
open Rel.Obj (L P F)

variable {A B : Obj}

/-- n-tuple of A -/
@[rel] abbrev O.N (A : Obj) : Obj := L A
-- the relator beside the object function of the same name: both opened, so `N` is chosen by its argument's type
open O in
/-- its relator, the list map -/
@[rel] def M.N (S : A ⟶ B) : N A ⟶ N B := L S
open O M
/-- p.180: the set {up x, x, down x} -/
@[rel] def moves : N A ⟶ P (N A) := Λ (up ⊔ 𝟙 ⊔ down) ≫ unelems

-- the squares and their sums, non-negative: `obj ℕ = 0…40`
@[rel] abbrev O.«ℕ» : Obj := Obj.long
/-- its universe, the interval `0…40`: `≤(ℕ,ℕ)` reads it -/
@[rel] def M.«ℕ» : O.«ℕ» ⟶ O.«ℕ» := range 0 40
-- `ℕ` is Mathlib's notation, so the object and its universe are local notations chosen by type, as `O.N`, `M.N` are
local notation "ℕ" => O.«ℕ»
local notation "ℕ" => M.«ℕ»

/-- p.180: component k = the set of k-th components; the first row starts the columns -/
@[rel] def trans : P (N A) ⟶ N (P A) :=
  let e : N (P A) × N A ⟶ N (P A) := (nil° × 𝟙) ≫ π₂ ≫ N τ
  elems ≫ ⦇nil, e ⊔ (𝟙 \ dom e) ≫ zip ≫ N ((elems × 𝟙) ≫ snoc ≫ setify)⦈
/-- p.181, `zip = 𝟙 + zip'` -/
@[rel] def zipF : F (N A) (N B) ⟶ N (F A B) := [N inl, zip ≫ N inr]
/-- `Λ(F(𝟙,∋))`, p.126, 181 -/
@[rel] def cp : F A (P B) ⟶ P (F A B) := Λ (F 𝟙 (elems ≫ ∋)) ≫ unelems
/-- p.181, (7.10); the power relator takes the algebra's image on candidate sets -/
@[rel] def gen : F (N A) (N (P (L⁺ A))) ⟶ N (P (L⁺ A)) := F 𝟙 (moves ≫ trans ≫ N union) ≫ zipF ≫ N (cp ≫ P al)
/-- p.182 -/
@[rel] def genFold : L⁺ (N A) ⟶ N (P (L⁺ A)) := ⦇gen⦈
/-- p.182 -/
@[rel] def paths : L⁺ (N A) ⟶ P (L⁺ A) := genFold ≫ setify ≫ union
@[rel] def cost : L⁺ ℕ ⟶ ℕ := ⦇𝟙, plus⦈
/-- p.179: a path is R-below another when it costs no more -/
@[rel] def R : L⁺ ℕ ⟶ L⁺ ℕ := cost ≫ leq ℕ ≫ cost°
/-- p.183 -/
@[rel] def Q : F (N ℕ) (N (L⁺ ℕ)) ⟶ N (L⁺ ℕ) := F 𝟙 (moves ≫ trans ≫ N (elems ≫ est R)) ≫ zipF ≫ N al
@[rel] def qFold : L⁺ (N ℕ) ⟶ N (L⁺ ℕ) := ⦇Q⦈

/- The run of the book on the columns `1 2 3 4` and `5 6 7 8` (m = 2, n = 4, p = 3). -/
-- `obj K = {a}`: one element, so the unit object, its element `()` (`Expand.objInfo` `.elems`)
@[rel] abbrev O.K : Obj := Obj.one
@[rel] abbrev K.a : K.El := ()
@[rel] def x : K ⟶ L (L ℕ) := {(K.a, [[1, 2, 3, 4], [5, 6, 7, 8]])}
@[rel] def y : K ⟶ L (L ℕ) := {(K.a, [[5, 6, 7, 8]])}
@[rel] def row : K ⟶ L ℕ := {(K.a, [5, 6, 7, 8])}
@[rel] def c : K ⟶ N (P (L⁺ ℕ)) := y ≫ toNonEmpty ≫ genFold
@[rel] def w : K ⟶ F (N ℕ) (N (P (L⁺ ℕ))) := ⟨x ≫ «at» 0, c⟩ ≫ inr

-- `up`, `down` rotate, so each array has one image: `Λ` of each is total, and so is `Λ` of their union with `𝟙`
@[rel] theorem upIdDom : dom (Λ (up (A := A) ⊔ 𝟙) ≫ unelems) = 𝟙 := calc
  dom (Λ (up ⊔ 𝟙) ≫ unelems) = 𝟙 := lamUnionDom up 𝟙 upDom lamIdDom

@[rel] theorem movesTotal : dom (moves (A := A)) = 𝟙 := calc
  dom moves = dom (Λ ((up ⊔ 𝟙) ⊔ down) ≫ unelems) := by rel_step [moves] rfl
  _         = 𝟙                          := lamUnionDom (up ⊔ 𝟙) down upIdDom downDom

-- §5 statements
-- No `input`, `output` or `dictionary`; the one finite object is `K` above, its element `K.a`. The `test` rows
-- (`Rel/Programs/CylinderList.lean` 45–57) are not `#guard`s yet: a definition here is a `Prop`-valued relation;
-- what runs is `run`, compiled at the end of the file (note §5).

-- group A: lines 72-190 of `Rel.Programs.CylinderList` (upN … setifyLax)
-- the premises of `unionSlides` below, stated at `N`
@[rel] theorem upN (R : A ⟶ B) : N R ≫ up ≤ up ≫ N R := calc
  N R ≫ up ≤ up ≫ N R := upLax R

@[rel] theorem downN (R : A ⟶ B) : N R ≫ down ≤ down ≫ N R := calc
  N R ≫ down ≤ down ≫ N R := downLax R

@[rel] theorem idN (R : A ⟶ B) : N R ≫ 𝟙 ≤ 𝟙 ≫ N R := calc
  N R ≫ 𝟙 ≤ 𝟙 ≫ N R := by rel_step [] (idComm (N R))

@[rel] theorem upIdN (R : A ⟶ B) : N R ≫ (up ⊔ 𝟙) ≤ (up ⊔ 𝟙) ≫ N R := calc
  N R ≫ (up ⊔ 𝟙) ≤ (up ⊔ 𝟙) ≫ N R := unionSlides (N R) (N R) up 𝟙 up 𝟙 (upN R) (idN R)

@[rel] theorem movesPre (R : A ⟶ B) : N R ≫ (up ⊔ 𝟙 ⊔ down) ≤ (up ⊔ 𝟙 ⊔ down) ≫ N R := calc
  N R ≫ (up ⊔ 𝟙 ⊔ down) ≤ (up ⊔ 𝟙 ⊔ down) ≫ N R :=
    unionSlides (N R) (N R) (up ⊔ 𝟙) down (up ⊔ 𝟙) down (upIdN R) (downN R)

@[rel] theorem movesPreC (R : A ⟶ B) : (N R)° ≫ (up ⊔ 𝟙 ⊔ down) ≤ (up ⊔ 𝟙 ⊔ down) ≫ (N R)° := calc
  (N R)° ≫ (up ⊔ 𝟙 ⊔ down) = N R° ≫ (up ⊔ 𝟙 ⊔ down) := by rel_step [M.N] (Lconv R)
  _                         ≤ (up ⊔ 𝟙 ⊔ down) ≫ N R° := movesPre R°
  _                         = (up ⊔ 𝟙 ⊔ down) ≫ (N R)° := by rel_step [M.N] (Lconv R)

-- `movesLax` by `lamLax` at `G = N(S)`, `φ = ψ = up ∪ 𝟙 ∪ down`
@[rel] theorem movesLax (R : A ⟶ B) : N R ≫ moves ≤ moves ≫ P (N R) := calc
  N R ≫ moves = N R ≫ (Λ (up ⊔ 𝟙 ⊔ down) ≫ unelems) := by rel_step [moves] rfl
  _           ≤ (Λ (up ⊔ 𝟙 ⊔ down) ≫ unelems) ≫ P (N R) :=
    lamLax (N R) (up ⊔ 𝟙 ⊔ down) (up ⊔ 𝟙 ⊔ down) (N R) (by rel_step [moves] (movesTotal (A := A))) (movesPre R) (movesPreC R)
  _           = moves ≫ P (N R) := by rel_step [moves] rfl

-- `zipF` is lax natural in both places: `zip` is, and `F(R,S)` is `inl`, `inr` composed after `R`, `R×S`
@[rel] theorem sumMapJunc {D E G : Obj} (R : A ⟶ B) (S : D ⟶ E) (T : B ⟶ G) (U : E ⟶ G) :
    [R ≫ inl, S ≫ inr] ≫ [T, U] = [R ≫ T, S ≫ U] := calc
  [R ≫ inl, S ≫ inr] ≫ [T, U] = [R ≫ inl ≫ [T, U], S ≫ inr ≫ [T, U]] :=
    by rel_step [] (juncComp (R ≫ inl) (S ≫ inr) [T, U])
  _ = [R ≫ T, S ≫ inr ≫ [T, U]] := by rel_step [] (inlJunc T U)
  _ = [R ≫ T, S ≫ U]            := by rel_step [] (inrJunc T U)

@[rel] theorem zipFLax2 {C D : Obj} (R : A ⟶ B) (S : C ⟶ D) : F (N R) (N S) ≫ zipF ≤ zipF ≫ N (F R S) := calc
  F (N R) (N S) ≫ zipF = [N R ≫ inl, (N R × N S) ≫ inr] ≫ [N inl, zip ≫ N inr] := by rel_step [zipF] (Fjunc (N R) (N S))
  _ = [N R ≫ N inl, (N R × N S) ≫ zip ≫ N inr] := sumMapJunc (N R) (N R × N S) (N inl) (zip ≫ N inr)
  _ ≤ [N R ≫ N inl, zip ≫ N (R × S) ≫ N inr] := by rel_step [M.N, junc] (zipLax2 R S)
  _ = [N (R ≫ inl), zip ≫ N (R × S) ≫ N inr] := by rel_step [M.N] (Fcomp R (inl (B := B × D)))
  _ = [N (R ≫ inl), zip ≫ N ((R × S) ≫ inr)] := by rel_step [M.N] (Fcomp (R × S) (inr (A := B)))
  _ = [N (inl ≫ [R ≫ inl, (R × S) ≫ inr]), zip ≫ N ((R × S) ≫ inr)] :=
    by rel_step [] (inlJunc (R ≫ inl) ((R × S) ≫ inr))
  _ = [N (inl ≫ [R ≫ inl, (R × S) ≫ inr]), zip ≫ N (inr ≫ [R ≫ inl, (R × S) ≫ inr])] :=
    by rel_step [] (inrJunc (R ≫ inl) ((R × S) ≫ inr))
  _ = [N inl ≫ N [R ≫ inl, (R × S) ≫ inr], zip ≫ N (inr ≫ [R ≫ inl, (R × S) ≫ inr])] :=
    by rel_step [M.N] (Fcomp inl [R ≫ inl, (R × S) ≫ inr])
  _ = [N inl ≫ N [R ≫ inl, (R × S) ≫ inr], zip ≫ N inr ≫ N [R ≫ inl, (R × S) ≫ inr]] :=
    by rel_step [M.N] (Fcomp inr [R ≫ inl, (R × S) ≫ inr])
  _ = [N inl, zip ≫ N inr] ≫ N [R ≫ inl, (R × S) ≫ inr] :=
    by rel_step [] (juncComp (N inl) (zip ≫ N inr) (N [R ≫ inl, (R × S) ≫ inr]))
  _ = zipF ≫ N (F R S) := by rel_step [zipF] (Fjunc R S)

-- `zipFLax2` at `R = 𝟙`: `F(R,S)` reads `R` twice (`R inl`, `(R×S) inr`), so `Lid` rewrites each `𝟙` in its own step
@[rel] theorem zipFLax {C : Obj} (S : B ⟶ C) : F 𝟙 (N S) ≫ zipF (A := A) ≤ zipF (A := A) ≫ N (F 𝟙 S) := calc
  F 𝟙 (N S) ≫ zipF = [𝟙 ≫ inl, (𝟙 × N S) ≫ inr] ≫ [N inl, zip ≫ N inr] := by rel_step [zipF] (Fjunc (𝟙 : N A ⟶ N A) (N S))
  _ = [N 𝟙 ≫ inl, (𝟙 × N S) ≫ inr] ≫ [N inl, zip ≫ N inr]   := by rel_step [M.N] (Lid (A := A))
  _ = [N 𝟙 ≫ inl, (N 𝟙 × N S) ≫ inr] ≫ [N inl, zip ≫ N inr] := by rel_step [M.N] (Lid (A := A))
  _ = F (N 𝟙) (N S) ≫ zipF                                     := by rel_step [zipF] (Fjunc (N 𝟙) (N S))
  _ ≤ zipF ≫ N (F 𝟙 S)                                         := zipFLax2 𝟙 S

@[rel] theorem setifyLax (R : A ⟶ B) : N R ≫ setify ≤ setify ≫ P R := calc
  N R ≫ setify = N R ≫ (Λ ∋ ≫ unelems) := by rel_step [setify] rfl
  _            ≤ (Λ ∋ ≫ unelems) ≫ P R := lamLax (N R) ∋ ∋ R lamListMemDom (memLax R) (memLaxConv R)
  _            = setify ≫ P R := rfl

-- group B: lines 194-256 of `Rel.Programs.CylinderList` (lpComp … pAl)

-- group C: lines 259-323 of `Rel.Programs.CylinderList` (stepLax … cylLaws)

-- the program above run as `rel_program` runs (option V), in the scope the `.rel` program read its words in
open Rel.Programs.prelude Rel.Programs.listFix Rel.Programs.aopS2_10 Rel.Programs.aopS2_30 Rel.Programs.aopA5_2
  Rel.Programs.aopA5_7 in
#rel_compile run

-- the universe and `≤` read back as the `.rel` program states them: `R` (`cost ≤(ℕ,ℕ) cost°`) is its `R` (a universe
-- `0…39` makes both fail)
example : @run.R.rel = @Rel.Programs.cylinderList.R.rel := rfl
example : @run.cost.rel = @Rel.Programs.cylinderList.cost.rel := rfl
-- `Q` reads `R` inside `est`, whose den follows the grouping of `cost ≤(ℕ,ℕ) cost°`: `≫` read left-grouped, as the row
example : @run.Q.rel = @Rel.Programs.cylinderList.Q.rel := rfl
example : @run.qFold.rel = @Rel.Programs.cylinderList.qFold.rel := rfl

-- `run` computes, without error, the tables the `.rel` program `cylinderList` does (`Tab.toList` is `@[csimp]`, so
-- `#guard` runs it); by `repr`: a set object's element has no `BEq`, and its list is canonical (ascending)
#guard run.x.isOk && reprStr (run.x.map Tab.toList) == reprStr (Rel.Programs.cylinderList.x.map Tab.toList)
#guard run.y.isOk && reprStr (run.y.map Tab.toList) == reprStr (Rel.Programs.cylinderList.y.map Tab.toList)
#guard run.row.isOk && reprStr (run.row.map Tab.toList) == reprStr (Rel.Programs.cylinderList.row.map Tab.toList)
#guard run.c.isOk && reprStr (run.c.map Tab.toList) == reprStr (Rel.Programs.cylinderList.c.map Tab.toList)
#guard run.w.isOk && reprStr (run.w.map Tab.toList) == reprStr (Rel.Programs.cylinderList.w.map Tab.toList)

end Rel.Programs.cylinderListLean
