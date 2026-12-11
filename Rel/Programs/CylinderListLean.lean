import Rel.Lang.HomPrelude

/-! Shortest paths on a cylinder (B&dM §7.4) as plain Lean declarations (`doc/rel-lean-subset.zh.typ`): the pilot
    beside `Rel.Programs.CylinderList`. A column is `N A`, the candidate moves of one a set `P (N A)`. -/

namespace Rel.Programs.cylinderListLean
open Rel Rel.Prog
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
@[rel] def moves : N A ⟶ P (N A) := Λ (up ⊔ 𝟙 ⊔ down)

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
@[rel] def cp : F A (P B) ⟶ P (F A B) := Λ (F 𝟙 (elems ≫ ∋))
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
@[rel] theorem upIdDom : dom (Λ (up (A := A) ⊔ 𝟙)) = 𝟙 := calc
  dom (Λ (up ⊔ 𝟙)) = 𝟙 := lamUnionDom up 𝟙 upDom lamIdDom

@[rel] theorem movesTotal : dom (moves (A := A)) = 𝟙 := calc
  dom moves = dom (Λ ((up ⊔ 𝟙) ⊔ down)) := by rel_step [moves] rfl
  _         = 𝟙                          := lamUnionDom (up ⊔ 𝟙) down upIdDom downDom

-- §5 statements
-- No `input`, `output` or `dictionary`; the one finite object is `K` above, its element `K.a`. The `test` rows
-- (`Rel/Programs/CylinderList.lean` 45–57) become `#guard`s once `@[rel]` reads a definition into a `Tm` it runs:
-- a definition here is a `Prop`-valued relation, which `#guard` cannot decide (note §5).

-- group A: lines 72-190 of `Rel.Programs.CylinderList` (upN … setifyLax)

-- group B: lines 194-256 of `Rel.Programs.CylinderList` (lpComp … pAl)

-- group C: lines 259-323 of `Rel.Programs.CylinderList` (stepLax … cylLaws)

end Rel.Programs.cylinderListLean
