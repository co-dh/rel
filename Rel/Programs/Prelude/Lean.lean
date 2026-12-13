import Rel.Lang.Laws.Allegory
-- the program-module linter (`progLinter`) runs only where `RelAttr` is imported; `RelAttr` is no `module`, so
-- neither is this file
import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Lang.RelCompile

rel_module

/-! # The prelude as Lean declarations, a `rel_module` (no attribute), written by hand (owner 12-12, no generator), standing alone: it
    imports nothing of `rel_program prelude` (`Source.lean`). Ported programs import this module; the old prelude
    stays until the last `rel_program` is ported. A row that only restates a Mathlib law is not ported: the law joins
    by `attribute [rel law]` and callers cite the Mathlib name. -/


open Rel Rel.Prog
open scoped Computability

namespace Rel.Prelude

variable {A B C D I X U : Obj}

/-! Definitions. The terminal object `obj 1 = {∗}` is `Obj.one`; `dom`, `ran`, `elems`, `Λ`, `L`, `cons`,
    `at`, `succ`, `plus`, `minus`, `leq`, `<` and `frac` (`symDiv`) are `Rel.Prog`'s. A row reading a universe
    (`≤`, `<`, `succ`) takes it as its first arguments, as `Rel.Prog.leq U` does; a count is an `Obj.long`. -/

/-- f*(Q): the a whose f-image lies in the set Q (Q ⊑ 𝟙) -/
def pull (f : A ⟶ B) (Q : B ⟶ B) : A ⟶ A := dom (f ≫ Q)
/-- ∃_f(P): the b with some f-preimage in the set P (P ⊑ 𝟙); q's any P by f -/
def any (f : A ⟶ B) (P : A ⟶ A) : B ⟶ B := ran (P ≫ f)
/-- ∀_f(P): the b of ran(f) whose f-preimages all lie in P (P ⊑ 𝟙); q's all P by f -/
def all (f : A ⟶ B) (P : A ⟶ A) : B ⟶ B := ran f - ran ((dom f - P) ≫ f)
/-- every source to the empty list -/
def nil : A ⟶ B.L := Λ ⊥ ≫ elems
/-- each value to its singleton set -/
def τ : A ⟶ A.P := Λ 𝟙
/-- the list's elements with no Q-predecessor in it -/
def front (Q : B ⟶ B) : B.L ⟶ B.L := Λ (∋ - ∋ ≫ (Q - Q°)) ≫ elems
/-- the family R as one relation of key and source -/
def flat (R : I ⟶ A × B) : I × A ⟶ B := ⟨π₁ ≫ R, π₂⟩ ≫ dom (π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂
/-- the fold of a family: one fold per (key, list) -/
def foldI (e : I ⟶ B × B) (S : (I × B) × A ⟶ I × B) : I × A.L ⟶ B :=
  (π₁ ≫ π₁° ⊓ π₂ ≫ ⦇⊤ ≫ ran ⟨𝟙, e ≫ π₂⟩, S ⊓ π₁ ≫ π₁ ≫ π₁°⦈) ≫ π₂
/-- the left fold of T from the pair's own first component -/
def loop (T : X × U ⟶ X) : X × U.L ⟶ X := foldI ⟨𝟙, 𝟙⟩ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩ ≫ T⟩

/-- the count of a list: the fold from 0 adding 1 per element -/
def length (N : Obj.long ⟶ Obj.long) : A.L ⟶ Obj.long := ⦇{((), 0)}, π₁ ≫ succ N⦈
/-- the sum of a list: the fold from 0 adding each element -/
def sum : Obj.long.L ⟶ Obj.long := ⦇{((), 0)}, plus⦈

-- the order of any object is Lean's `<` `≤` `>` `≥` on `A.El` (`Obj.instLinearOrder`, `Obj.lt`): the pairs in order are
-- `cor (· < ·)`, in order or equal `cor (· ≤ ·)`; implication `R ⇨ S` is Mathlib's `himp` on `A ⟶ B`
/-- `≠`, inequality: the complement of equality, 𝟙 -/
def ne : A ⟶ A := (𝟙 : A ⟶ A)ᶜ
/-- `R + S`, the sum of two values -/
def add (R S : A ⟶ B) : A ⟶ B := ⟨R, S⟩ ≫ plus
/-- the pairs of S, as a coreflexive -/
def cor (S : A ⟶ B) : A × B ⟶ A × B := dom (π₁ ≫ S ⊓ π₂)
/-- y ↦ (x,z) with x R y and y R z: In(<) is x<y<z -/
def In (R : A ⟶ A) : A ⟶ A × A := ⟨R°, R⟩
/-- the Q-extreme: an element with no partner outside Q ∪ 𝟙; AOP §7.1 min (Q ∪ 𝟙) = ∋ ∩ ((Q ∪ 𝟙) / ∋)° -/
def est (Q : B ⟶ B) : B.L ⟶ B := ∋ ⊓ ((Q ⊔ 𝟙) / ∋)°
/-- q's asc: j ↦ the j-th smallest element of dom(P), counted by the elements below it -/
def asc (N : Obj.long ⟶ Obj.long) (P : B ⟶ B) : Obj.long ⟶ B :=
  (dom P ≫ Λ ((· > ·) ≫ dom P) ≫ elems ≫ length N)°
/-- q's iasc: j ↦ the position of c's j-th smallest, ties by position -/
def iasc (N : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ A) : Obj.long ⟶ Obj.long :=
  asc N (ran ⟨c, 𝟙⟩) ≫ π₂
/-- q's unenumerate: each id of I through the dictionary D (`dictionary D : S ⟶ [C]`) -/
def unenum (I : A ⟶ B) (D : B ⟶ C) : A ⟶ C := I ≫ D
/-- an id to its text's position in text order: iasc(D)°, the order `<` on sym compares -/
def rank (N : Obj.long ⟶ Obj.long) (D : A ⟶ B) : A ⟶ Obj.long := D ≫ (asc N (ran D))°

-- The list functions of B&dM written as their definitions (diagram order); `ran(nil)` is the fold's seed [].

-- `cat` is `foldr cons ys xs`: the right fold of `cons` over `xs` seeded at the parameter `ys` (`snoc` is defined from `cat`)
/-- B&dM p.129 ⧺: (xs, ys) ↦ xs ++ ys -/
def cat : A.L × A.L ⟶ A.L := ⦇𝟙, cons⦈ʳₚ
/-- B&dM p.249 snoc: (xs, x) ↦ xs ++ [x] -/
def snoc : A.L × A ⟶ A.L := (𝟙 × (Λ 𝟙 ≫ elems)) ≫ cat
/-- the fold of a non-empty list: `w` on its last element, `S` on each earlier one -/
def fold1 (w : A ⟶ B) (S : A × B ⟶ B) : A.L ⟶ B :=
  snoc° ≫ ⦇w, S⦈ʳₚ

/-- the non-empty lists, as a coreflexive -/
def nonEmpty : A.L ⟶ A.L := dom («at» 0)
-- `⦇a, S⦈` is the left fold, `S` on (acc, x), building by snoc; `⦇a, S⦈ʳ` the right fold, `S` on (x, acc),
-- kept where the meaning reads the input from its end (doc/finished/rel-rows.md, column `reads`).

/-- B&dM p.126 prefix: x ⧺ y ↦ x -/
def «prefix» : A.L ⟶ A.L := cat° ≫ π₁
/-- B&dM p.127 suffix, dual to prefix: x ⧺ y ↦ y -/
def suffix : A.L ⟶ A.L := cat° ≫ π₂
/-- q's last: xs ⧺ [x] ↦ x; runs as hi-1 of the span, not a split -/
def last : A.L ⟶ A := snoc° ≫ π₂
/-- all but the first member; `[]` to `[]` -/
def tail : A.L ⟶ A.L := cons° ≫ π₂ ⊔ (𝟙 - dom cons°)
/-- Haskell's `drop n`: `tail` `n` times, a fold on `n : ℕ` with the list as parameter (§8 row 6′) -/
def drop : Obj.nat × A.L ⟶ A.L := ⦇π₂, π₁ ≫ tail⦈ₚ
/-- Haskell's `take n`: `hylo(c, [nil, cons])`, `c` ending at `n = 0` or `[]` and else reading `(m + 1, x :: xs)` as
    `(x, (m, xs))` -/
def take : Obj.nat × A.L ⟶ A.L :=
  hyloL ((dom (π₁ ≫ ({((), 0)} : Obj.one ⟶ Obj.nat)°) ⊔ dom (π₂ ≫ (nil : Obj.one ⟶ A.L)°)) ≫ ⊤ ≫ inl ⊔
    ((succ 𝟙)° × cons°) ≫ ⟨π₂ ≫ π₁, ⟨π₁, π₂ ≫ π₂⟩⟩ ≫ inr) [nil, cons]
/-- the prefixes of a list, shortest first -/
def inits : A.L ⟶ A.L.L := Λ «prefix» ≫ elems
/-- the elements of a list as a set: sorted, no repeats -/
def setify : A.L ⟶ A.P := Λ ∋
/-- the union of two sets (sorted, no repeats): their join as a set -/
def cup : A.P × A.P ⟶ A.P := (elems × elems) ≫ cat ≫ setify
/-- PPX ⟶ PX -/
def union : A.P.P ⟶ A.P := Λ (elems ≫ ∋ ≫ elems ≫ ∋)
/-- each member of the target has an S-preimage in the source, and each of the source an S-image in the target -/
def P (S : A ⟶ B) : A.P ⟶ B.P := powerRelator.map S

/-- B&dM p.129 -/
def concat : A.L.L ⟶ A.L := ⦇nil, cat⦈
/-- B&dM p.123, on snoc lists -/
def subseq : A.L ⟶ A.L := ⦇nil, snoc ⊔ π₁⦈
/-- B&dM p.127 tails = ⦇wrap nil, extend⦈ -/
def tails : A.L ⟶ A.L.L := ⦇nil ≫ Λ 𝟙 ≫ elems, ⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons⦈ʳ
/-- B&dM p.66 ⦇[nil, p outl → cons, outr]⦈ -/
def filter (p : A ⟶ A) : A.L ⟶ A.L := ⦇nil, dom (π₂ ≫ p) ≫ snoc ⊔ (𝟙 - dom (π₂ ≫ p)) ≫ π₁⦈
/-- B&dM p.174 (7.39) ⦇[nil, p outl → cons, nil]⦈ -/
def takewhile (p : A ⟶ A) : A.L ⟶ A.L := ⦇nil, dom (π₁ ≫ p) ≫ cons ⊔ (𝟙 - dom (π₁ ≫ p)) ≫ nil⦈ʳ
/-- B&dM thinning `⦇nil, bump(Q)⦈ʳ`, `h = (x, head ys)`: `x Q b` gives `x :: tail ys`; `b Q x` gives `ys`; neither, or
    `ys = []`, gives `x :: ys` -/
def thinL (Q : A ⟶ A) : A.L ⟶ A.L :=
  let h : A × A.L ⟶ A × A := ⟨π₁, π₂ ≫ «at» 0⟩
  ⦇nil, dom (h ≫ cor Q) ≫ ⟨π₁, π₂ ≫ cons° ≫ π₂⟩ ≫ cons ⊔ dom (h ≫ ⟨π₂, π₁⟩ ≫ cor Q) ≫ π₂ ⊔
    ((𝟙 - dom (h ≫ cor Q)) - dom (h ≫ ⟨π₂, π₁⟩ ≫ cor Q)) ≫ cons⦈ʳ
/-- q's where of the mask dom(p): the positions of the passing elements, ascending -/
def positions (N : Obj.long ⟶ Obj.long) (p : A ⟶ A) : A.L ⟶ Obj.long.L :=
  let s : A.L ⟶ A.L := cat° ≫ dom (π₂ ≫ «at» 0 ≫ p) ≫ π₁
  (𝟙 - dom (s ≫ (𝟙 - dom (length N)))) ≫ Λ (s ≫ length N) ≫ elems
/-- merge by a clocked loop: take the head `a` of the first when `a Q b` or the second is empty -/
def merge (Q : A ⟶ A) : A.L × A.L ⟶ A.L :=
  let a : (A.L × A.L) × A.L ⟶ A := π₁ ≫ π₁ ≫ «at» 0
  let b : (A.L × A.L) × A.L ⟶ A := π₁ ≫ π₂ ≫ «at» 0
  let l := dom (⟨a, b⟩ ≫ cor Q) ⊔ (dom a - dom b)
  ⟨⟨𝟙, nil⟩, cat⟩ ≫ loop (π₁ ≫ (l ≫ ⟨⟨π₁ ≫ π₁ ≫ cons° ≫ π₂, π₁ ≫ π₂⟩, ⟨π₂, a⟩ ≫ snoc⟩ ⊔
    (𝟙 - l) ≫ ⟨⟨π₁ ≫ π₁, π₁ ≫ π₂ ≫ cons° ≫ π₂⟩, ⟨π₂, b⟩ ≫ snoc⟩)) ≫ π₂

-- B&dM p.130 `perm ≜ ⦇nil, add⦈`: add puts the new element anywhere in the array so far. Its converse is
-- itself, stated by the theorem `permConv` below, because `perm° = perm` cannot be derived.
/-- B&dM p.130 -/
def perm : A.L ⟶ A.L := ⦇nil, (cat° × 𝟙) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat⦈
/-- every element is Q-related to each later one -/
def ordered (Q : A ⟶ A) : A.L ⟶ A.L :=
  𝟙 - dom (tails ≫ ∋ ≫ cons° ≫ (π₁ ≫ Qᶜ ⊓ π₂ ≫ ∋))
def sort (Q : A ⟶ A) : A.L ⟶ A.L := perm ≫ ordered Q
-- Laws of any relation; a map is `dom(f) = 𝟙` and `simple(f)`.

/-- f relates each input to at most one output -/
def simple (f : A ⟶ B) : Prop := f° ≫ f ≤ 𝟙

-- the declarations the pipeline cannot run yet, each with why, and those naming them: the program is the rest, and
-- this list may only shrink (/data/tmp/e1/gaps.md)
/--
error: #rel_compile: `Rel.Prelude.length`: @succ at Obj.long reads N, which is neither the universe of Obj.long nor `𝟙` at a number object
---
error: #rel_compile: `Rel.Prelude.est`: #rel_compile: `Rel.Core.Rel.rdiv`: the binder α is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.asc` names `length`, which is left out
---
error: #rel_compile: `Rel.Prelude.iasc` names `asc`, which is left out
---
error: #rel_compile: `Rel.Prelude.rank` names `asc`, which is left out
---
error: #rel_compile: `Rel.Prelude.cat`: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a); with the number checks left to each use: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a)
---
error: #rel_compile: `Rel.Prelude.snoc` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.fold1` names `snoc`, which is left out
---
error: #rel_compile: `Rel.Prelude.prefix` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.suffix` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.last` names `snoc`, which is left out
---
error: #rel_compile: `Rel.Prelude.drop`: #rel_compile: `Rel.Prog.foldN`: no Rel term reads Rel.Core.Rel.junc e
  S: `Rel.Core.Rel.junc` is neither a law nor a `rel_module` declaration
---
error: #rel_compile: `Rel.Prelude.take`: `hyloL` at this call, where C is nat×[A], A is A, B is [A]: succ on nat: nat is an object of nat, and succ runs on objects of i64 only; with the number checks left to each use: `hyloL` at this call, where C is nat×[A], A is A, B is [A]: succ on nat: nat is an object of nat, and succ runs on objects of i64 only
---
error: #rel_compile: `Rel.Prelude.inits` names `prefix`, which is left out
---
error: #rel_compile: `Rel.Prelude.cup` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.P`: #rel_compile: `Rel.Core.MonoRelator.map`: its type Type u is no relation `A ⟶ B`
---
error: #rel_compile: `Rel.Prelude.concat` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.subseq` names `snoc`, which is left out
---
error: #rel_compile: `Rel.Prelude.filter` names `snoc`, which is left out
---
error: #rel_compile: `Rel.Prelude.positions` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.merge` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.perm` names `cat`, which is left out
---
error: #rel_compile: `Rel.Prelude.sort` names `perm`, which is left out
---
error: #rel_compile: `Rel.Prelude.simple`: its type Prop is no relation `A ⟶ B`
---
warning: #rel_compile: no `Rel.Prelude.τ.den`: simp leaves the run term's side with [Prod.fst, Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.setify, List.cons, List.nil, Rel.Lang.σ₁, Prod.snd, Rel.Lang.memDen]
---
warning: #rel_compile: no `Rel.Prelude.flat.den`: simp leaves the run term's side with [Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.dom, List.cons, List.nil, Rel.Lang.σ₂]
---
warning: #rel_compile: no `Rel.Prelude.foldI.den`: its run term reads 4 slots of ρ #[ρ 0 X0 X0, ρ 1 X1 X1, ρ 3 X0 (X1 × X1), ρ 4 ((X0 × X1) × X2) (X0 × X1)], where it takes 2 parameters
---
warning: #rel_compile: no `Rel.Prelude.loop.den`: its run term reads 2 slots of ρ #[ρ 0 X0 X0, ρ 2 (X0 × X1) X0], where it takes 1 parameters
---
warning: #rel_compile: no `Rel.Prelude.ne.den`: its run term reads 1 slots of ρ #[ρ 0 X0 X0], where it takes 0 parameters
---
warning: #rel_compile: no `Rel.Prelude.add.den`: its run term reads 3 slots of ρ #[ρ 1 (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64), ρ 2 X0 (Obj.atom QAtomicType.i64), ρ 3 X0 (Obj.atom QAtomicType.i64)], where it takes 2 parameters
---
warning: #rel_compile: no `Rel.Prelude.cor.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.dom, List.cons, List.nil, Rel.Lang.σ₂]
---
warning: #rel_compile: no `Rel.Prelude.nonEmpty.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Prod.fst, Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.dom, List.cons, Rel.Obj.prod, Rel.Obj.arr, List.nil, Prod.snd, Rel.Lang.σ₂, Rel.Core.Rel.graph, Rel.Dep.Carrier, Rel.QAtomicType.i64, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, Rel.Lang.σ₁]
---
warning: #rel_compile: no `Rel.Prelude.tail.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.uncons, List.nil, Rel.Lang.σ₁, Rel.Core.Rel.rpair, Rel.Lang.RowCode.dom, Rel.Obj.prod, Rel.Lang.σ₂, Rel.Lang.Val.bind, Rel.Lang.Val.empty, OfNat.ofNat, Nat, instOfNatNat]
---
warning: #rel_compile: no `Rel.Prelude.setify.den`: simp leaves the run term's side with [Prod.fst, Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.setify, List.cons, List.nil, Rel.Lang.σ₁, Prod.snd]
---
warning: #rel_compile: no `Rel.Prelude.union.den`: simp leaves the run term's side with [Rel.Lang.σ₁, List.cons, Rel.Obj, List.nil, Prod.fst, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.setify, Prod.snd]
---
warning: #rel_compile: no `Rel.Prelude.tails.den`: simp leaves the run term's side with [Fin, USize.toNat, USize.ofNat, Rel.ValsB.row, Bool.false, Rel.Vals, Bool, Rel.Lang.Gen.oneV, Rel.Dep.Carrier, Rel.QAtomicType.i64, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, Rel.Lang.σ₁, Rel.Obj, List.nil, Rel.Lang.σ₂, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.cons]
---
warning: #rel_compile: no `Rel.Prelude.takewhile.den`: simp leaves the run term's side with [Fin, USize.toNat, USize.ofNat, Rel.ValsB.row, Bool.false, Rel.Vals, Bool, Rel.Lang.Gen.oneV, Rel.Core.Rel.rpair, Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.dom, List.nil, Rel.Lang.σ₂, Rel.Lang.RowCode.cons, Rel.Lang.σ₁]
---
warning: #rel_compile: no `Rel.Prelude.thinL.den`: simp leaves the run term's side with [Fin, USize.toNat, USize.ofNat, Rel.ValsB.row, Bool.false, Rel.Vals, Bool, Rel.Lang.Gen.oneV, Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.dom, List.nil, Rel.Lang.σ₂, Rel.Dep.Carrier, Rel.QAtomicType.i64, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, Rel.Lang.σ₁, Rel.Lang.RowCode.uncons, Rel.Lang.RowCode.cons]
---
warning: #rel_compile: no `Rel.Prelude.ordered.den`: simp leaves the run term's side with [Rel.Obj, Rel.Lang.RowCode.ty, Rel.Lang.RowCode.dom, List.nil, Rel.Lang.σ₂, Fin, USize.toNat, USize.ofNat, Rel.ValsB.row, Bool.false, Rel.Vals, Bool, Rel.Lang.Gen.oneV, Rel.Dep.Carrier, Rel.QAtomicType.i64, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, Rel.Lang.σ₁, Rel.Lang.RowCode.cons, Rel.Lang.RowCode.uncons]
-/
#guard_msgs (whitespace := lax) in
#rel_compile prelude

end Rel.Prelude
