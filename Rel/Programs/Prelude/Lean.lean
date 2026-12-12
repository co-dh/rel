import Rel.Lang.Laws.Allegory
-- the program-module linter (`progLinter`) runs only where `RelAttr` is imported; `RelAttr` is no `module`, so
-- neither is this file
import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog

/-! # The prelude as `@[rel]` Lean declarations, written by hand (owner 12-12, no generator), standing alone: it
    imports nothing of `rel_program prelude` (`Source.lean`). Ported programs import this module; the old prelude
    stays until the last `rel_program` is ported. A row that only restates a Mathlib law is not ported: the law joins
    by `attribute [rel law]` and callers cite the Mathlib name. -/


open Rel Rel.Prog

namespace Rel.Prelude

variable {A B C D I X U : Obj}

/-! Definitions. The terminal object `obj 1 = {∗}` is `Obj.one`; `dom`, `ran`, `elems`, `Λ`, `unelems`, `L`, `cons`,
    `at`, `succ`, `plus`, `minus`, `leq`, `<` and `frac` (`symDiv`) are `Rel.Prog`'s. A row reading a universe
    (`≤`, `<`, `succ`) takes it as its first arguments, as `Rel.Prog.leq U` does; a count is an `Obj.long`. -/

/-- f*(Q): the a whose f-image lies in the set Q (Q ⊑ 𝟙) -/
@[rel] def pull (f : A ⟶ B) (Q : B ⟶ B) : A ⟶ A := dom (f ≫ Q)
/-- ∃_f(P): the b with some f-preimage in the set P (P ⊑ 𝟙); q's any P by f -/
@[rel] def any (f : A ⟶ B) (P : A ⟶ A) : B ⟶ B := ran (P ≫ f)
/-- ∀_f(P): the b of ran(f) whose f-preimages all lie in P (P ⊑ 𝟙); q's all P by f -/
@[rel] def all (f : A ⟶ B) (P : A ⟶ A) : B ⟶ B := ran f \ ran ((dom f \ P) ≫ f)
/-- every source to the empty list -/
@[rel] def nil : A ⟶ B.L := Λ ⊥
/-- each value to its singleton set -/
@[rel] def τ : A ⟶ A.P := Λ 𝟙 ≫ unelems
/-- the list's elements with no Q-predecessor in it -/
@[rel] def front (Q : B ⟶ B) : B.L ⟶ B.L := Λ (∋ \ ∋ ≫ (Q \ Q°))
/-- the family R as one relation of key and source -/
@[rel] def flat (R : I ⟶ A × B) : I × A ⟶ B := ⟨π₁ ≫ R, π₂⟩ ≫ dom (π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂
/-- the fold of a family: one fold per (key, list) -/
@[rel] def foldI (e : I ⟶ B × B) (S : (I × B) × A ⟶ I × B) : I × A.L ⟶ B :=
  (π₁ ≫ π₁° ⊓ π₂ ≫ ⦇⊤ ≫ ran ⟨𝟙, e ≫ π₂⟩, S ⊓ π₁ ≫ π₁ ≫ π₁°⦈) ≫ π₂
/-- the left fold of T from the pair's own first component -/
@[rel] def loop (T : X × U ⟶ X) : X × U.L ⟶ X := foldI ⟨𝟙, 𝟙⟩ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩ ≫ T⟩

/-- the count of a list: the fold from 0 adding 1 per element -/
@[rel] def length (N : Obj.long ⟶ Obj.long) : A.L ⟶ Obj.long := ⦇{((), 0)}, π₁ ≫ succ N⦈
/-- the sum of a list: the fold from 0 adding each element -/
@[rel] def sum : Obj.long.L ⟶ Obj.long := ⦇{((), 0)}, plus⦈

-- the order of any object (O2): `Obj.lt`, the sorted pair `Λ(π₁ ∪ π₂)` starting with `x`
/-- the pairs in order: the sorted pair starts with x, x ≠ y -/
@[rel] def lt : A × A ⟶ A × A := dom (Λ (π₁ ⊔ π₂) ≫ «at» 0 ⊓ π₁) \ dom (π₁ ⊓ π₂)
/-- the pairs in order or equal -/
@[rel] def le : A × A ⟶ A × A := lt ⊔ dom (π₁ ⊓ π₂)

/-- membership `∈`, the converse of ∋ -/
@[rel] def mem : A ⟶ A.L := ∋°
/-- `≥`, the named converse of ≤ -/
@[rel] def geq (U : A ⟶ A) : A ⟶ A := (leq U)°
/-- `>`, the named converse of < -/
@[rel] def gt (U : A ⟶ A) : A ⟶ A := («<» U)°
/-- `≠`, inequality: the complement of equality, 𝟙 -/
@[rel] def ne : A ⟶ A := (𝟙 : A ⟶ A)ᶜ
/-- `R ⇒ S`, implication -/
@[rel] def imp (R S : A ⟶ B) : A ⟶ B := Rᶜ ⊔ S
/-- `R ⊕ S`, the sum of relations, A+B ⟶ C+D -/
@[rel] def oplus (R : A ⟶ B) (S : C ⟶ D) : A + C ⟶ B + D := [R ≫ inl, S ≫ inr]
/-- `R + S`, the sum of two values -/
@[rel] def add (R S : A ⟶ B) : A ⟶ B := ⟨R, S⟩ ≫ plus
/-- the pairs of S, as a coreflexive -/
@[rel] def cor (S : A ⟶ B) : A × B ⟶ A × B := dom (π₁ ≫ S ⊓ π₂)
/-- y ↦ (x,z) with x R y and y R z: mid(<) is x<y<z -/
@[rel] def mid (R : A ⟶ A) : A ⟶ A × A := ⟨R°, R⟩
/-- the Q-extreme: an element with no partner outside Q ∪ 𝟙 -/
@[rel] def est (Q : B ⟶ B) : B.L ⟶ B := ∋ \ ⟨∋, ∋⟩ ≫ (𝟙 \ cor (Q ⊔ 𝟙)) ≫ π₁
/-- q's asc: j ↦ the j-th smallest element of dom(P), counted by the elements below it -/
@[rel] def asc (U : B ⟶ B) (N : Obj.long ⟶ Obj.long) (P : B ⟶ B) : Obj.long ⟶ B :=
  (dom P ≫ Λ (gt U ≫ dom P) ≫ length N)°
/-- q's iasc: j ↦ the position of c's j-th smallest, ties by position -/
@[rel] def iasc (U : A ⟶ A) (N : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ A) : Obj.long ⟶ Obj.long :=
  asc (U × N) N (ran ⟨c, 𝟙⟩) ≫ π₂
/-- q's unenumerate: each id of I through the dictionary D (`dictionary D : S ⟶ [C]`) -/
@[rel] def unenum (I : A ⟶ B) (D : B ⟶ C) : A ⟶ C := I ≫ D
/-- an id to its text's position in text order: iasc(D)°, the order `<` on sym compares -/
@[rel] def rank (U : B ⟶ B) (N : Obj.long ⟶ Obj.long) (D : A ⟶ B) : A ⟶ Obj.long := D ≫ (asc U N (ran D))°
/-- R*, the reflexive transitive closure -/
@[rel] def star (R : A ⟶ A) : A ⟶ A := Core.Rel.mu fun X => 𝟙 ⊔ R ≫ X

-- The list functions of B&dM written as their definitions (diagram order); `ran(nil)` is the fold's seed [].

-- `cat` is a plain fold with a constant seed, by `cons` alone (`snoc` is defined from `cat`): `ys` enters as the tagged
-- first element `inr`, the reversed `xs` (`r`, the left fold of `cons`) follows as `inl`s; `s` is `cons` on (acc, x)
/-- B&dM p.129 ⧺: (xs, ys) ↦ xs ++ ys -/
@[rel] def cat : A.L × A.L ⟶ A.L :=
  let s : A.L × A ⟶ A.L := ⟨π₂, π₁⟩ ≫ cons
  let r : A.L ⟶ A.L := ⦇nil, s⦈
  ⟨π₂ ≫ inr, π₁ ≫ r ≫ L inl⟩ ≫ cons ≫ ⦇nil, (𝟙 × inr°) ≫ π₂ ⊔ (𝟙 × inl°) ≫ s⦈
/-- B&dM p.249 snoc: (xs, x) ↦ xs ++ [x] -/
@[rel] def snoc : A.L × A ⟶ A.L := (𝟙 × Λ 𝟙) ≫ cat
/-- the fold of a non-empty list: `w` on its last element, `S` on each earlier one -/
@[rel] def fold1 (w : A ⟶ B) (S : A × B ⟶ B) : A.L ⟶ B :=
  ⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°

/-- the non-empty lists, as a coreflexive -/
@[rel] def nonEmpty : A.L ⟶ A.L := dom («at» 0)
-- `⦇a, S⦈` is the left fold, `S` on (acc, x), building by snoc; `⦇a, S⦈ʳ` the right fold, `S` on (x, acc),
-- kept where the meaning reads the input from its end (doc/finished/rel-rows.md, column `reads`).

/-- B&dM p.126 prefix: x ⧺ y ↦ x -/
@[rel] def «prefix» : A.L ⟶ A.L := cat° ≫ π₁
/-- B&dM p.127 suffix, dual to prefix: x ⧺ y ↦ y -/
@[rel] def suffix : A.L ⟶ A.L := cat° ≫ π₂
/-- q's n#x: the first n, or for n < 0 the last −n; no image when |n| > length -/
@[rel] def take (N : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L :=
  cat° ≫ dom (π₁ ≫ length N ≫ n°) ≫ π₁ ⊔ cat° ≫ dom (π₂ ≫ length N ≫ (⟨{((), 0)}, n⟩ ≫ minus)°) ≫ π₂
/-- q's n_x: all but the first n, or for n < 0 all but the last −n -/
@[rel] def drop (N : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L :=
  cat° ≫ dom (π₁ ≫ length N ≫ n°) ≫ π₂ ⊔ cat° ≫ dom (π₂ ≫ length N ≫ (⟨{((), 0)}, n⟩ ≫ minus)°) ≫ π₁
/-- the prefixes of a list, shortest first -/
@[rel] def inits : A.L ⟶ A.L.L := Λ «prefix»
/-- the elements of a list as a set: sorted, no repeats -/
@[rel] def setify : A.L ⟶ A.P := Λ ∋ ≫ unelems
/-- the union of two sets (sorted, no repeats): their join as a set -/
@[rel] def cup : A.P × A.P ⟶ A.P := (elems × elems) ≫ cat ≫ setify
/-- PPX ⟶ PX -/
@[rel] def union : A.P.P ⟶ A.P := Λ (elems ≫ ∋ ≫ elems ≫ ∋) ≫ unelems
/-- each member of the target has an S-preimage in the source, and each of the source an S-image in the target -/
@[rel] def P (S : A ⟶ B) : A.P ⟶ B.P :=
  Core.Rel.rdiv (elems ≫ ∋ ≫ S) (elems ≫ ∋) ⊓ (Core.Rel.rdiv (elems ≫ ∋ ≫ S°) (elems ≫ ∋))°

/-- B&dM p.129 -/
@[rel] def concat : A.L.L ⟶ A.L := ⦇nil, cat⦈
/-- B&dM p.123, on snoc lists -/
@[rel] def subseq : A.L ⟶ A.L := ⦇nil, snoc ⊔ π₁⦈
/-- B&dM p.127 tails = ⦇wrap nil, extend⦈ -/
@[rel] def tails : A.L ⟶ A.L.L := ⦇nil ≫ Λ 𝟙, ⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons⦈ʳ
/-- B&dM p.66 ⦇[nil, p outl → cons, outr]⦈ -/
@[rel] def filter (p : A ⟶ A) : A.L ⟶ A.L := ⦇nil, dom (π₂ ≫ p) ≫ snoc ⊔ (𝟙 \ dom (π₂ ≫ p)) ≫ π₁⦈
/-- B&dM p.174 (7.39) ⦇[nil, p outl → cons, nil]⦈ -/
@[rel] def takewhile (p : A ⟶ A) : A.L ⟶ A.L := ⦇nil, dom (π₁ ≫ p) ≫ cons ⊔ (𝟙 \ dom (π₁ ≫ p)) ≫ nil⦈ʳ
/-- B&dM thinning `⦇nil, bump(Q)⦈ʳ`, `h = (x, head ys)`: `x Q b` gives `x :: tail ys`; `b Q x` gives `ys`; neither, or
    `ys = []`, gives `x :: ys` -/
@[rel] def thinL (N : Obj.long ⟶ Obj.long) (Q : A ⟶ A) : A.L ⟶ A.L :=
  let h : A × A.L ⟶ A × A := ⟨π₁, π₂ ≫ «at» 0⟩
  ⦇nil, dom (h ≫ cor Q) ≫ ⟨π₁, π₂ ≫ drop N {((), 1)}⟩ ≫ cons ⊔ dom (h ≫ ⟨π₂, π₁⟩ ≫ cor Q) ≫ π₂ ⊔
    ((𝟙 \ dom (h ≫ cor Q)) \ dom (h ≫ ⟨π₂, π₁⟩ ≫ cor Q)) ≫ cons⦈ʳ
/-- q's where of the mask dom(p): the positions of the passing elements, ascending -/
@[rel] def positions (N : Obj.long ⟶ Obj.long) (p : A ⟶ A) : A.L ⟶ Obj.long.L :=
  let s : A.L ⟶ A.L := cat° ≫ dom (π₂ ≫ «at» 0 ≫ p) ≫ π₁
  (𝟙 \ dom (s ≫ (𝟙 \ dom (length N)))) ≫ Λ (s ≫ length N)
/-- merge by a clocked loop: take the head `a` of the first when `a Q b` or the second is empty -/
@[rel] def merge (N : Obj.long ⟶ Obj.long) (Q : A ⟶ A) : A.L × A.L ⟶ A.L :=
  let a : (A.L × A.L) × A.L ⟶ A := π₁ ≫ π₁ ≫ «at» 0
  let b : (A.L × A.L) × A.L ⟶ A := π₁ ≫ π₂ ≫ «at» 0
  let l := dom (⟨a, b⟩ ≫ cor Q) ⊔ (dom a \ dom b)
  ⟨⟨𝟙, nil⟩, cat⟩ ≫ loop (π₁ ≫ (l ≫ ⟨⟨π₁ ≫ π₁ ≫ drop N {((), 1)}, π₁ ≫ π₂⟩, ⟨π₂, a⟩ ≫ snoc⟩ ⊔
    (𝟙 \ l) ≫ ⟨⟨π₁ ≫ π₁, π₁ ≫ π₂ ≫ drop N {((), 1)}⟩, ⟨π₂, b⟩ ≫ snoc⟩)) ≫ π₂

-- B&dM p.130 `perm ≜ ⦇nil, add⦈`: add puts the new element anywhere in the array so far. Its converse is
-- itself, stated by the theorem `permConv` below, because `perm° = perm` cannot be derived.
/-- B&dM p.130 -/
@[rel] def perm : A.L ⟶ A.L := ⦇nil, (cat° × 𝟙) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat⦈
/-- every element is Q-related to each later one -/
@[rel] def ordered (N : Obj.long ⟶ Obj.long) (Q : A ⟶ A) : A.L ⟶ A.L :=
  𝟙 \ dom (tails ≫ ∋ ≫ ⟨«at» 0, drop N {((), 1)}⟩ ≫ (π₁ ≫ Qᶜ ⊓ π₂ ≫ ∋))
@[rel] def sort (N : Obj.long ⟶ Obj.long) (Q : A ⟶ A) : A.L ⟶ A.L := perm ≫ ordered N Q
-- Laws of any relation; a map is `dom(f) = 𝟙` and `simple(f)`.

/-- f relates each input to at most one output -/
@[rel] def simple (f : A ⟶ B) : Prop := f° ≫ f ≤ 𝟙

/-! ## Laws of the allegory primitives -/

/-- `dom(R) = 𝟙 ∩ (R R°)`: Hom's definition of `dom` -/
@[rel] theorem domDef (R : A ⟶ B) : dom R = 𝟙 ⊓ R ≫ R° :=
  calc dom R = 𝟙 ⊓ R ≫ R° := by rel_step [dom] rfl

@[rel] theorem idComm (R : A ⟶ B) : R ≫ 𝟙 = 𝟙 ≫ R :=
  calc R ≫ 𝟙 = R := Relation.comp_eq
    _ = 𝟙 ≫ R := Relation.eq_comp.symm

@[rel] theorem domLeId (R : A ⟶ B) : dom R ≤ 𝟙 :=
  calc dom R = 𝟙 ⊓ R ≫ R° := domDef R
    _ ≤ 𝟙 := inf_le_left

@[rel] theorem domLeRecip (R : A ⟶ B) : dom R ≤ R ≫ R° :=
  calc dom R = 𝟙 ⊓ R ≫ R° := domDef R
    _ ≤ R ≫ R° := inf_le_right

/-- `𝟙 ∩ X R° ⊑ R R°`, the modular law (F&S 2.15) at `𝟙` -/
@[rel] theorem idMeetComp (X R : A ⟶ B) : 𝟙 ⊓ X ≫ R° ≤ R ≫ R° :=
  calc 𝟙 ⊓ X ≫ R° = X ≫ R° ⊓ 𝟙 := inf_comm _ _
    _ ≤ (X ⊓ 𝟙 ≫ R° °) ≫ R° := Core.Rel.modular _ _ _
    _ = (X ⊓ R° °) ≫ R° := by rel_step [] Relation.eq_comp
    _ = (X ⊓ R) ≫ R° := by rel_step [] flip_flip
    _ ≤ R ≫ R° := Core.Rel.comp_mono inf_le_right le_rfl

@[rel] theorem domComp (R : A ⟶ B) (S : B ⟶ C) : dom (R ≫ S) ≤ dom R :=
  calc dom (R ≫ S) = dom (R ≫ S) ⊓ dom (R ≫ S) := by rel_step [] (inf_idem (dom (R ≫ S)))
    _ = dom (R ≫ S) ⊓ (𝟙 ⊓ (R ≫ S ≫ S°) ≫ R°) := by rel_step [dom] Relation.flip_comp
    _ ≤ 𝟙 ⊓ R ≫ R° := inf_le_inf (domLeId _) (idMeetComp (R ≫ S ≫ S°) R)
    _ = dom R := by rel_step [dom] rfl

/-- `𝟙 ⊑ R ⟹ 𝟙 ⊑ R R°` -/
@[rel] theorem idLeRecip {R : A ⟶ A} (h : 𝟙 ≤ R) : 𝟙 ≤ R ≫ R° :=
  calc (𝟙 : A ⟶ A) = 𝟙 ≫ (𝟙 : A ⟶ A)° := by rel_step [] Relation.eq_comp
    _ ≤ R ≫ R° := Core.Rel.comp_mono h (Core.Rel.recip_mono h)

@[rel] theorem entireOfIdLe {R : A ⟶ A} (h : 𝟙 ≤ R) : dom R = 𝟙 :=
  calc dom R = 𝟙 ⊓ R ≫ R° := domDef R
    _ = 𝟙 := inf_of_le_left (idLeRecip h)

@[rel] theorem juncMono {R R' : A ⟶ C} {S S' : B ⟶ C} (hR : R ≤ R') (hS : S ≤ S') : [R, S] ≤ [R', S'] :=
  calc [R, S] = inl° ≫ R ⊔ inr° ≫ S := by rel_step [junc] rfl
    _ ≤ inl° ≫ R' ⊔ inr° ≫ S' := sup_le_sup (Core.Rel.comp_mono le_rfl hR) (Core.Rel.comp_mono le_rfl hS)
    _ = [R', S'] := by rel_step [junc] rfl

@[rel] theorem domMono {R S : A ⟶ B} (h : R ≤ S) : dom R ≤ dom S :=
  calc dom R = 𝟙 ⊓ R ≫ R° := domDef R
    _ ≤ 𝟙 ⊓ S ≫ S° := inf_le_inf_left _ (Core.Rel.comp_mono h (Core.Rel.recip_mono h))
    _ = dom S := by rel_step [dom] rfl

@[rel] theorem domCompSelfLe (S : A ⟶ B) : dom S ≫ S ≤ S :=
  calc dom S ≫ S ≤ 𝟙 ≫ S := Core.Rel.comp_mono (domLeId S) le_rfl
    _ = S := Relation.eq_comp

@[rel] theorem domCompSelfGe (S : A ⟶ B) : S ≤ dom S ≫ S :=
  calc S ≤ (𝟙 ≫ S) ⊓ S := by rel_step [] (le_inf (le_refl S) (le_refl S))
    _ ≤ (𝟙 ⊓ S ≫ S°) ≫ S := Core.Rel.modular _ _ _
    _ = dom S ≫ S := by rel_step [dom] rfl

@[rel] theorem domCompDomLe (R : A ⟶ B) (S : B ⟶ C) : dom (R ≫ S) ≤ dom (R ≫ dom S) :=
  calc dom (R ≫ S) = dom ((R ≫ dom S) ≫ S) := by rel_step [] (le_antisymm (domCompSelfLe S) (domCompSelfGe S))
    _ ≤ dom (R ≫ dom S) := domComp _ _

@[rel] theorem domCompDomGe (R : A ⟶ B) (S : B ⟶ C) : dom (R ≫ dom S) ≤ dom (R ≫ S) :=
  calc dom (R ≫ dom S) ≤ dom (R ≫ S ≫ S°) := domMono (Core.Rel.comp_mono le_rfl (domLeRecip S))
    _ = dom ((R ≫ S) ≫ S°) := by rel_step [] Relation.comp_assoc
    _ ≤ dom (R ≫ S) := domComp _ _

/-! ## star -/

/-- a linear recursion is `star(R)` on `S` -/
@[rel] theorem starLinear (R : A ⟶ A) (S : A ⟶ B) : Core.Rel.mu (fun X => S ⊔ R ≫ X) = star R ≫ S :=
  calc Core.Rel.mu (fun X => S ⊔ R ≫ X) = star R ≫ S := by rel_step [star] (Core.Rel.starLinear R S)

/-- the fixed point of star's body (`Core.Rel.mu_fix`) -/
@[rel] theorem starFix (R : A ⟶ A) : 𝟙 ⊔ R ≫ star R = star R :=
  calc 𝟙 ⊔ R ≫ star R = star R := by rel_step [star] (Core.Rel.mu_fix (linBodyMono R 𝟙))

/-- the least prefixed point (`Core.Rel.mu_le`) -/
@[rel] theorem starLePrefixed {R X : A ⟶ A} (h : 𝟙 ⊔ R ≫ X ≤ X) : star R ≤ X :=
  calc star R ≤ X := by rel_step [star] (Core.Rel.mu_le (φ := fun X => 𝟙 ⊔ R ≫ X) h)

/-! ## the power relator -/

@[rel] theorem pComp (R : A ⟶ B) (S : B ⟶ D) : P (R ≫ S) = P R ≫ P S :=
  calc P (R ≫ S) = P R ≫ P S := by rel_step [P] (egliComp R S)

@[rel] theorem pMono {R S : A ⟶ B} (h : R ≤ S) : P R ≤ P S :=
  calc P R ≤ P S := by rel_step [P] (egliMono h)

@[rel] theorem pConv (R : A ⟶ B) : P R° = (P R)° :=
  calc P R° = (P R)° := by rel_step [P] (egliConv R)

end Rel.Prelude
