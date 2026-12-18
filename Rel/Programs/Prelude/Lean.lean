-- the program-module linter (`progLinter`) runs only where `RelAttr` is imported; `RelAttr` is no `module`, so
-- neither is this file
import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Lang.Laws.Iasc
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
/-- the fold of a family: one fold per (key, list) -/
def foldI (e : I ⟶ B × B) (S : (I × B) × A ⟶ I × B) : I × A.L ⟶ B :=
  (π₁ ≫ π₁° ⊓ π₂ ≫ ⦇⊤ ≫ ran ⟨𝟙, e ≫ π₂⟩, S ⊓ π₁ ≫ π₁ ≫ π₁°⦈) ≫ π₂
/-- the left fold of T from the pair's own first component -/
def loop (T : X × U ⟶ X) : X × U.L ⟶ X := foldI ⟨𝟙, 𝟙⟩ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩ ≫ T⟩

-- a count or a sum is at any number object `B` (one holding 0), its universe `N` read by `succ`
/-- the count of a list: the fold from 0 adding 1 per element -/
def length [OfNat B.El 0] (N : B ⟶ B) : A.L ⟶ B := ⦇{((), 0)}, π₁ ≫ succ N⦈
/-- the sum of a list: the fold from 0 adding each element -/
def sum [OfNat B.El 0] : B.L ⟶ B := ⦇{((), 0)}, plus⦈

-- the order of any object is Lean's `<` `≤` `>` `≥` on `A.El` (`Obj.instLinearOrder`, `Obj.lt`): the pairs in order are
-- `cor (· < ·)`, in order or equal `cor (· ≤ ·)`; implication `R ⇨ S` is Mathlib's `himp` on `A ⟶ B`
/-- inequality: x ≠ y ⟺ x < y or x > y; no complement (Boolean allegory only); `<` reads the universe `U` -/
def ne (U : A ⟶ A) : A ⟶ A := «<» U ⊔ («<» U)°
/-- `R + S`, the sum of two values -/
def add (R S : A ⟶ B) : A ⟶ B := ⟨R, S⟩ ≫ plus
/-- the pairs of S, as a coreflexive -/
def cor (S : A ⟶ B) : A × B ⟶ A × B := dom (π₁ ≫ S ⊓ π₂)
/-- the family R as one relation of key and source -/
def flat (R : I ⟶ A × B) : I × A ⟶ B := ⟨π₁ ≫ R, π₂⟩ ≫ cor π₁ ≫ π₁ ≫ π₂
/-- y ↦ (x,z) with x R y and y R z: In(<) is x<y<z -/
def In (R : A ⟶ A) : A ⟶ A × A := ⟨R°, R⟩
/-- R∗, the reflexive transitive closure: the row `star`, which a family lifts as a row (`Prim.keyLift`) -/
def star (R : A ⟶ A) : A ⟶ A := Core.Rel.mu fun X => 𝟙 ⊔ R ≫ X
/-- the Q-extreme of a set: a member with no partner outside Q ∪ 𝟙; AOP §7.1 p.166 (companion `07-optimisation.typ`)
    min (Q ∪ 𝟙) = ∈ ∩ ((Q ∪ 𝟙) / ∋)°, `∈` of a set being `elems ≫ ∋`; it runs as `estSet`, a list one as `estList` -/
def est (Q : B ⟶ B) : B.P ⟶ B := (elems ≫ ∋) ⊓ ((Q ⊔ 𝟙) / (elems ≫ ∋))°
/-- the order `<` reads at a pair (`Elab.cmpTest`): the lexicographic one, Mathlib's `Prod.Lex` (`Prod.lex_def`),
    `(a, b) < (c, d)` when `a < c`, or `a = c` and `b < d`; above `asc`, whose order at a pair it is -/
def lt : (B × C) × (B × C) ⟶ (B × C) × (B × C) :=
  dom (π₁ ≫ π₁ ≫ (· < ·) ⊓ π₂ ≫ π₁) ⊔ dom (π₁ ≫ π₁ ⊓ π₂ ≫ π₁) ≫ dom (π₁ ≫ π₂ ≫ (· < ·) ⊓ π₂ ≫ π₂)
/-- q's iasc: j ↦ the position of c's j-th smallest, ties by position; rank(i) counts indices with a smaller `(c j, j)` -/
def iasc {V : Obj} [OfNat V.El 0] (N : V ⟶ V) (c : I ⟶ A) : V ⟶ I :=
  let key := ⟨c, 𝟙⟩
  let gt : I ⟶ I := ⟨(⊤ : I ⟶ Obj.one) ≫ (ran key ≫ (⊤ : A × I ⟶ Obj.one))°, key⟩ ≫
    dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂
  let r := dom c ≫ Λ gt ≫ elems ≫ length N
  ran r ≫ r°
/-- q's asc: j ↦ the j-th smallest element of c, ties by position (`iasc` followed by `c`) -/
def asc {V : Obj} [OfNat V.El 0] (N : V ⟶ V) (c : I ⟶ A) : V ⟶ A := iasc N c ≫ c
/-- q's `<p` on a permutation `p` of `0..k` is its inverse `p°` -/
theorem iasc_perm (N p : Obj.long ⟶ Obj.long) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙)
    (hs : p° ≫ p ≤ 𝟙) (hi : p ≫ p° ≤ 𝟙)
    (hd : dom p = range 0 k) (hr : ran p = range 0 k) :
    iasc N p = p° :=
  calc iasc N p
    _ = ran (dom p ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨p, 𝟙⟩ ≫ (⊤ : Obj.long × Obj.long ⟶ Obj.one))°, ⟨p, 𝟙⟩⟩ ≫
          dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) ≫
        (dom p ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨p, 𝟙⟩ ≫ (⊤ : Obj.long × Obj.long ⟶ Obj.one))°, ⟨p, 𝟙⟩⟩ ≫
          dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)° := by
      rel_step [iasc, length] rfl
    _ = (dom p ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨p, 𝟙⟩ ≫ (⊤ : Obj.long × Obj.long ⟶ Obj.one))°, ⟨p, 𝟙⟩⟩ ≫
          dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)° :=
      ranCompRecip _
    _ = p° := gradePerm N p k hNk hN hs hi hd hr
/-- q's `<<p = p` on a permutation `p` of `0..k` -/
theorem iasc_iasc_perm (N p : Obj.long ⟶ Obj.long) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙)
    (hs : p° ≫ p ≤ 𝟙) (hi : p ≫ p° ≤ 𝟙)
    (hd : dom p = range 0 k) (hr : ran p = range 0 k) :
    iasc N (iasc N p) = p :=
  calc iasc N (iasc N p)
    _ = iasc N p° := by rel_step [] (iasc_perm N p k hNk hN hs hi hd hr)
    _ = (p°)° := iasc_perm N p° k hNk hN (recipSimpleOfInj hi) (recipInjOfSimple hs) (domRecipEq hr) (ranRecipEq hd)
    _ = p := recipRecip p
/-- `iasc N c` on any simple relation `c` over `0..k` is a permutation of `0..k` -/
theorem iasc_isPerm (N : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ A) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙)
    (hc : c° ≫ c ≤ 𝟙) (hd : dom c = range 0 k) :
    ([iasc N c ≫ (iasc N c)°, (iasc N c)° ≫ iasc N c] : Obj.long + Obj.long ⟶ Obj.long) =
    ([range 0 k, range 0 k] : Obj.long + Obj.long ⟶ Obj.long) :=
  calc ([iasc N c ≫ (iasc N c)°, (iasc N c)° ≫ iasc N c] : Obj.long + Obj.long ⟶ Obj.long)
    _ = ([(ran (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) ≫
          (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)°) ≫
         (ran (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) ≫
          (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)°)°,
         (ran (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) ≫
          (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)°)° ≫
         (ran (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) ≫
          (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)°)] : Obj.long + Obj.long ⟶ Obj.long) := by
      rel_step [iasc, length] rfl
    _ = ([(dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)° ≫
          (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈),
          (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) ≫
          (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
            dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)°] : Obj.long + Obj.long ⟶ Obj.long) :=
      juncRanCompRecip _
    _ = ([range 0 k, range 0 k] : Obj.long + Obj.long ⟶ Obj.long) :=
      gradeIsPerm N c k hNk hN hc hd
/-- q's `<<x` is the rank `(iasc N c)°` for any simple relation `c` over `0..k` -/
theorem iasc_iasc (N : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ A) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙)
    (hc : c° ≫ c ≤ 𝟙) (hd : dom c = range 0 k) :
    iasc N (iasc N c) = (iasc N c)° :=
  calc iasc N (iasc N c)
    _ = (iasc N c)° :=
      iasc_perm N (iasc N c) k hNk hN
        (permSimple (rangeLeId _ _) (iasc_isPerm N c k hNk hN hc hd))
        (permInj (rangeLeId _ _) (iasc_isPerm N c k hNk hN hc hd))
        (permDom (rangeLeId _ _) (iasc_isPerm N c k hNk hN hc hd))
        (permRan (rangeLeId _ _) (iasc_isPerm N c k hNk hN hc hd))
    _ = (iasc N c)° := rfl
/-- q's unenumerate: each id of I through the dictionary D (`dictionary D : S ⟶ [C]`) -/
def unenum (I : A ⟶ B) (D : B ⟶ C) : A ⟶ C := I ≫ D
/-- an id to its text's position in text order: iasc(D)°, the order `<` on sym compares -/
def rank {V : Obj} [OfNat V.El 0] (N : V ⟶ V) (D : A ⟶ B) : A ⟶ V := D ≫ (asc N (ran D))°

-- The list functions of B&dM written as their definitions (diagram order); `ran(nil)` is the fold's seed [].

-- `cat` is `foldr cons ys xs`: the right fold of `cons` over `xs` seeded at the parameter `ys` (`snoc` is defined from `cat`)
/-- B&dM p.129 ⧺: (xs, ys) ↦ xs ++ ys -/
def cat : A.L × A.L ⟶ A.L := ⦇𝟙, cons⦈ʳₚ
/-- B&dM p.249 snoc: (xs, x) ↦ xs ++ [x] -/
def snoc : A.L × A ⟶ A.L := (𝟙 × (Λ 𝟙 ≫ elems)) ≫ cat
/-- B&dM's cpl, q's =/: broadcast: (xs, b) ↦ [(x, b) | x ← xs]. A loop, not a fold: the run tabulates a fold's step
    over its accumulator, and a list accumulator has no universe (`⊤`'s target). -/
def cpl : A.L × B ⟶ (A × B).L :=
  ⟨⟨nil, π₂⟩, π₁⟩ ≫ loop ⟨⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ π₁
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
/-- the lists of length `n`, a coreflexive -/
def sized (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L := dom (Row.length ≫ n°)
/-- the cut at `n`: `x ⧺ y ↦ (x, y)` with `length x = n`, `cat° ≫ (sized n × 𝟙)` (`split_eq`); the row `splitAt` on
    `(xs, n)`, `lo + n` of the span -/
def split (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L × A.L := ⟨𝟙, ⊤ ≫ n⟩ ≫ Row.splitAt
/-- the cut at `n` from the end: `length y = n`, `cat° ≫ (𝟙 × sized n)` (`rsplit_eq`); the row `rsplitAt`, `hi − n` of
    the span -/
def rsplit (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L × A.L := ⟨𝟙, ⊤ ≫ n⟩ ≫ Row.rsplitAt
/-- q's `n#x` for `n ≥ 0`; no image when `n` exceeds the length -/
def take (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L := split n ≫ π₁
/-- q's `n_x` for `n ≥ 0` -/
def drop (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L := split n ≫ π₂
/-- q's `(−n)#x`: the last `n` -/
def rtake (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L := rsplit n ≫ π₂
/-- q's `(−n)_x`: all but the last `n` -/
def rdrop (n : Obj.one ⟶ Obj.long) : A.L ⟶ A.L := rsplit n ≫ π₁
/-- the prefixes of a list, shortest first -/
def inits : A.L ⟶ A.L.L := Λ «prefix» ≫ elems
/-- the elements of a list as a set: sorted, no repeats -/
def setify : A.L ⟶ A.P := Λ ∋
/-- B&dM p.256 snag: (u, a) ↦ the bag `u` with `a` put in, through any list of `u` -/
def snag : A.Bag × A ⟶ A.Bag := (bagify° × 𝟙) ≫ snoc ≫ bagify

/-- `est` on a set is the list row `est` on its array: a set is stored as its ascending array, so `elems` is free;
    `Expand.useDef` runs the word so -/
theorem estSet (Q : B ⟶ B) : est Q = elems ≫ Row.est (dom (π₁ ≫ Q ⊓ π₂)) :=
  calc est Q = (elems ≫ ∋) ⊓ ((Q ⊔ 𝟙) / (elems ≫ ∋))° := by rel_step [est] rfl
    _ = (elems ≫ ∋) ⊓ (((Q ⊔ 𝟙) / ∋) / elems)° := by rel_step [] (Core.DivisionAllegory.rdiv_comp (C := Core.RelObj) (Q ⊔ 𝟙) elems ∋)
    _ = elems ≫ ∋ ⊓ elems ≫ ((Q ⊔ 𝟙) / ∋)° :=
      by rel_step [] (divMap (X := (Q ⊔ 𝟙) / ∋) (elemsEntire (A := B)) elemsSimple)
    _ = elems ≫ (∋ ⊓ ((Q ⊔ 𝟙) / ∋)°) := by rel_step [] (simpleCompInf elemsSimple ∋ ((Q ⊔ 𝟙) / ∋)°)
    _ = elems ≫ Row.est (dom (π₁ ≫ Q ⊓ π₂)) := by rel_step [] (Row.est_cor Q)

/-- `est` of a list's set runs the list row `est` on the list itself, never a sorting `setify`: `Λ ∋ ≫ elems ≫ ∋ = ∋` -/
@[rel_fuse] theorem estList (Q : B ⟶ B) : setify ≫ est Q = Row.est (dom (π₁ ≫ Q ⊓ π₂)) :=
  calc setify ≫ est Q = Λ ∋ ≫ ((elems ≫ ∋) ⊓ ((Q ⊔ 𝟙) / (elems ≫ ∋))°) := by rel_step [setify, est] rfl
    _ = Λ ∋ ≫ elems ≫ ∋ ⊓ Λ ∋ ≫ ((Q ⊔ 𝟙) / (elems ≫ ∋))° :=
      by rel_step [] (simpleCompInf (lamSimple ∋) (elems ≫ ∋) ((Q ⊔ 𝟙) / (elems ≫ ∋))°)
    _ = ∋ ⊓ Λ ∋ ≫ ((Q ⊔ 𝟙) / (elems ≫ ∋))° := by rel_step [] (lamEps (B := B) ∋ lamListMemDom)
    _ = ∋ ⊓ (((Q ⊔ 𝟙) / (elems ≫ ∋)) / Λ ∋)° :=
      by rel_step [] (divMap (X := (Q ⊔ 𝟙) / (elems ≫ ∋)) lamListMemDom (lamSimple ∋))
    _ = ∋ ⊓ ((Q ⊔ 𝟙) / (Λ ∋ ≫ elems ≫ ∋))° := by rel_step [] (Core.DivisionAllegory.rdiv_comp (C := Core.RelObj) (Q ⊔ 𝟙) (Λ ∋) (elems ≫ ∋))
    _ = ∋ ⊓ ((Q ⊔ 𝟙) / ∋)° := by rel_step [] (lamEps (B := B) ∋ lamListMemDom)
    _ = Row.est (dom (π₁ ≫ Q ⊓ π₂)) := by rel_step [] (Row.est_cor Q)

/-- the union of two sets (sorted, no repeats): their join as a set -/
def cup : A.P × A.P ⟶ A.P := (elems × elems) ≫ cat ≫ setify
/-- PPX ⟶ PX -/
def union : A.P.P ⟶ A.P := Λ (elems ≫ ∋ ≫ elems ≫ ∋)
/-- each member of the target has an S-preimage in the source, and each of the source an S-image in the target -/
def P (S : A ⟶ B) : A.P ⟶ B.P := powerRelator.map S
/-- each member of a non-empty list related by `S` to the one at its index (AOP §5.1) -/
def lplus (S : A ⟶ B) : A.L⁺ ⟶ B.L⁺ := lplusRelator.map S

/-- B&dM's `N` (owner D): each member of an `n`-tuple related by `S` to the one at its index, `L(S)` on the `n`-tuples -/
def N {n : ℕ} (S : A ⟶ B) : A.N n ⟶ B.N n := (vecRelator n).map S
/-- B&dM p.181 `zip′`: two `n`-tuples to the `n`-tuple of their pairs, the `zip` row on `n`-tuples -/
def zipN {n : ℕ} : A.N n × B.N n ⟶ (A × B).N n := (toListN × toListN) ≫ zip ≫ toListN°
/-- B&dM p.181 (A.3.5b) `zip = N(inl) + zip′ N(inr)`: `zip′` lifted to `F(A, X) = A + A×X` -/
def zipF {n : ℕ} : (A.N n).sum (A.N n × B.N n) ⟶ (A.sum (A × B)).N n := [N inl, zipN ≫ N inr]
/-- a member put into a set -/
def setInsert : A × A.P ⟶ A.P := Λ (π₁ ⊔ π₂ ≫ elems ≫ ∋)
/-- B&dM p.181 `trans`: a set of `n`-tuples to the `n`-tuple of the sets at each index, a `fold1` over its members
    (owner R: no row of its own) -/
def trans {n : ℕ} : (A.N n).P ⟶ (A.P).N n := elems ≫ fold1 (N τ) (zipN ≫ N setInsert)
/-- B&dM p.181 `cp = Λ(F(𝟙, ∋))`: a value with a set to the set of the value with each member -/
def cp : A.sum (A × B.P) ⟶ (A.sum (A × B)).P := Λ [inl, (𝟙 × (elems ≫ ∋)) ≫ inr]
/-- B&dM p.181 `setify = Λ(∋)` on `n`-tuples: the members of an `n`-tuple as a set -/
def setifyN {n : ℕ} : A.N n ⟶ A.P := toListN ≫ setify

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
  let x := dom (π₁ ≫ Q ⊓ π₂ ≫ «at» 0)
  let y := dom (π₂ ≫ «at» 0 ≫ Q ⊓ π₁)
  ⦇nil, x ≫ (𝟙 × (cons° ≫ π₂)) ≫ cons ⊔ y ≫ π₂ ⊔ (𝟙 - x - y) ≫ cons⦈ʳ
/-- q's where of the mask dom(p): the positions of the passing elements, ascending, in the universe `N` (as `iasc`) -/
def positions {V : Obj} [OfNat V.El 0] (N : V ⟶ V) (p : A ⟶ A) : A.L ⟶ V.L :=
  let s : A.L ⟶ A.L := cat° ≫ dom (π₂ ≫ «at» 0 ≫ p) ≫ π₁
  (𝟙 - dom (s ≫ (𝟙 - dom (length N)))) ≫ Λ (s ≫ length N) ≫ elems
/-- merge by a clocked loop: take the head `a` of the first when `a Q b` or the second is empty -/
def merge (Q : A ⟶ A) : A.L × A.L ⟶ A.L :=
  let a : (A.L × A.L) × A.L ⟶ A := π₁ ≫ π₁ ≫ «at» 0
  let b : (A.L × A.L) × A.L ⟶ A := π₁ ≫ π₂ ≫ «at» 0
  let l := dom (a ≫ Q ⊓ b) ⊔ (dom a - dom b)
  ⟨⟨𝟙, nil⟩, cat⟩ ≫ loop (π₁ ≫ (l ≫ ⟨π₁ ≫ ((cons° ≫ π₂) × 𝟙), ⟨π₂, a⟩ ≫ snoc⟩ ⊔
    (𝟙 - l) ≫ ⟨π₁ ≫ (𝟙 × (cons° ≫ π₂)), ⟨π₂, b⟩ ≫ snoc⟩)) ≫ π₂

-- B&dM p.130 `perm ≜ ⦇nil, add⦈`: add puts the new element anywhere in the array so far. Its converse is
-- itself, stated by the theorem `permConv` below, because `perm° = perm` cannot be derived.
/-- B&dM p.130 -/
def perm : A.L ⟶ A.L := ⦇nil, (cat° × 𝟙) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat⦈
/-- B&dM p.152 `ok` on snoc arrays: `(x, a)` with every element of `x` Q-related to `a` -/
def ok (Q : A ⟶ A) : A.L × A ⟶ A.L × A := cor ((Q° / ∋)°)
/-- B&dM 6.6a, p.152 (companion sort-ordered) `ordered = ⦇nil, ok snoc⦈`: every element is Q-related to each later
    one; the book's fold is the definition, so no complement and no `tails` -/
def ordered (Q : A ⟶ A) : A.L ⟶ A.L := ⦇nil, ok Q ≫ snoc⦈
def sort (Q : A ⟶ A) : A.L ⟶ A.L := perm ≫ ordered Q
-- Laws of any relation; a map is `dom(f) = 𝟙` and `simple(f)`.

/-- f relates each input to at most one output -/
def simple (f : A ⟶ B) : Prop := f° ≫ f ≤ 𝟙

-- the declarations the pipeline cannot run yet, each with why, and those naming them: the program is the rest, and
-- this list may only shrink (/data/tmp/e1/gaps.md)
/-- error: #rel_compile: `Rel.Prelude.cat`: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a); with the number checks left to each use: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a)
---
error: #rel_compile: `Rel.Prelude.fold1`: ran( ) reads its argument whole: 1 has no universe; compose a set of its elements before it (§a); with the number checks left to each use: ran( ) reads its argument whole: 1 has no universe; compose a set of its elements before it (§a)
---
error: #rel_compile: `Rel.Prelude.snag`: Bag(B) has no object in a rel_program; write the program as a rel_module; with the number checks left to each use: Bag(B) has no object in a rel_program; write the program as a rel_module
---
error: #rel_compile: `Rel.Prelude.P`: #rel_compile: `Rel.Core.MonoRelator.map`: its type Type u is no relation `A ⟶ B`
---
error: #rel_compile: `Rel.Prelude.lplus`: #rel_compile: `Rel.Core.MonoRelator.map`: its type Type u is no relation `A ⟶ B`
---
error: #rel_compile: `Rel.Prelude.N`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.zipN`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.zipF`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.trans`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.setifyN`: the binder n is neither an object nor an explicit relation
---
warning: #rel_compile: no `Rel.Prelude.foldI.den`: simp leaves the run term's side with [Rel.Obj.arr]
---
warning: #rel_compile: no `Rel.Prelude.loop.den`: simp leaves the run term's side with [Rel.Lang.foldIDen]
---
warning: #rel_compile: no `Rel.Prelude.est.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, Rel.Obj.set, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Prelude.lt.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Prelude.iasc.den`: simp leaves the run term's side with [Int64.ofNat, List.length, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, Rel.Obj.arr, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.asc.den`: simp leaves the run term's side with [Int64.ofNat, List.length, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, Rel.Obj.arr, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.rank.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Prelude.snoc.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.cpl.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Prod.mk, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.nonEmpty.den`: simp leaves the run term's side with [Rel.Obj.arr, Prod, Rel.Dep.Carrier, Rel.QAtomicType.i64, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.prefix.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.suffix.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.last.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.inits.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.true]
---
warning: #rel_compile: no `Rel.Prelude.cup.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.cp.den`: simp leaves the run term's side with [CompleteLattice.toLattice, Prop.instCompleteLattice, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Prelude.concat.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.subseq.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.tails.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Dep.Carrier, Rel.QAtomicType.i64, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.filter.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.takewhile.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Prelude.thinL.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Dep.Carrier, Rel.QAtomicType.i64, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.positions.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.atOn, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Prelude.merge.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Prod.mk, Rel.Dep.Carrier, Rel.QAtomicType.i64, Rel.Obj.atom, Singleton.singleton, Rel.Prog.instSingletonProd_rel, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.perm.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.ok.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.Rel.rpair, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Prelude.ordered.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.sort.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff] -/
#guard_msgs (whitespace := lax) in
#rel_compile prelude

end Rel.Prelude

/-! Every prelude word resolves bare, as the language's built-in vocabulary (owner 2026-12-15). A word that a root
    name or an `export` also answers under `open Rel.Prelude` (Mathlib's `trans`, core's `Trans.trans`, `Star.star`) gets
    an alias `Rel.w`: Lean resolves under the current namespace and its prefixes first, so in every `Rel.*` namespace `w`
    is the prelude's (the prelude keeps the name). Only those words: an alias of every word would also shadow a program's
    own opened name (`wumpus.N`), which a reader means where it is opened. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.map₂.toList do
    let .str p w := n | continue
    unless p == `Rel.Prelude && !n.isInternal do continue
    let rs ← withScope (fun s => { s with currNamespace := .anonymous, openDecls := [.simple `Rel.Prelude []] }) do
      liftCoreM <| resolveGlobalName (.mkSimple w)
    if (rs.filter (·.2.isEmpty)).length ≤ 1 then continue
    let a := Name.str `Rel w
    if env.contains a then
      throwError "prelude word `{n}`: `{a}` is declared, so `{w}` cannot resolve to the prelude's word; rename `{a}`"
    modifyEnv (addAlias · a n)

