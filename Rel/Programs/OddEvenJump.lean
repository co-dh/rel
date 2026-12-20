module public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Programs.MonoStack public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.MonoStack @[expose] public section

/-! # Odd-even jump (LeetCode 975)

From `i` an odd-numbered jump goes to the `j > i` with `a j ≥ a i` whose `(a j, j)` is least, an even-numbered one to
the `j > i` with `a j ≤ a i` whose `(-a j, j)` is least; `i` is good when, starting with an odd jump, it reaches the
last index. The answer is the number of good `i`. The owner's q (`/data/tmp/qpart/oej.q`): `nxt` is the next greater
element on `iasc a` by a monotone stack, the good indices a right-to-left pass. -/

rel_module

namespace Rel.Programs.OddEvenJump
open Rel Rel.Prog Rel.Prelude Rel.Programs.MonoStack

/-- an index, a rank -/
abbrev I : Obj := Obj.long
/-- the universe the run enumerates an index over -/
def I.U : I ⟶ I := range 0 15
/-- a value -/
abbrev A : Obj := Obj.long
/-- a count, unbounded -/
abbrev Cnt : Obj := Obj.long

def zero : Obj.one ⟶ A := {((), 0)}
/-- negation: the even jump is the odd jump on `-a` -/
def neg : A ⟶ A := ⟨⊤ ≫ zero, 𝟙⟩ ≫ minus
/-- the candidates of the jump from `i` on the column `c`: the `j > i` with `c j ≥ c i` -/
def cand (c : I ⟶ A) : I ⟶ I := c ≫ (· ≤ ·) ≫ c° ⊓ (· < ·)
/-- the key `i ↦ (c i, i)` in its lexicographic order: a smaller value, or the same value and a smaller index -/
def keyLt (c : I ⟶ A) : I ⟶ I := c ≫ (· < ·) ≫ c° ⊔ (c ≫ c° ⊓ (· < ·))

/-- a later index with a value at least as large is a later index with a larger key -/
theorem candLex (c : I ⟶ A) : cand c = (· < ·) ⊓ keyLt c :=
  calc cand c = c ≫ ((· < ·) ⊔ 𝟙) ≫ c° ⊓ (· < ·) := by rel_step [cand] le_eq_lt_sup_id
    _ = c ≫ ((· < ·) ≫ c° ⊔ c°) ⊓ (· < ·) := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (· < · : A ⟶ A) 𝟙 c°)
    _ = (c ≫ (· < ·) ≫ c° ⊔ c ≫ c°) ⊓ (· < ·) := by
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) c ((· < ·) ≫ c°) c°)
    _ = (c ≫ (· < ·) ≫ c° ⊓ (· < ·)) ⊔ (c ≫ c° ⊓ (· < ·)) := by
        rel_step [] (inf_sup_right (c ≫ (· < ·) ≫ c°) (c ≫ c°) (· < ·))
    _ = ((· < ·) ⊓ c ≫ (· < ·) ≫ c°) ⊔ (c ≫ c° ⊓ (· < ·)) := by rel_step [] (inf_comm (c ≫ (· < ·) ≫ c°) (· < ·))
    _ = ((· < ·) ⊓ c ≫ (· < ·) ≫ c°) ⊔ ((· < ·) ⊓ (c ≫ c° ⊓ (· < ·))) := by
        rel_step [] (inf_of_le_right (inf_le_right (a := c ≫ c°) (b := (· < · : I ⟶ I))))
    _ = (· < ·) ⊓ keyLt c := by
        rel_step [keyLt] (inf_sup_left (α := I ⟶ I) (· < ·) (c ≫ (· < ·) ≫ c°) (c ≫ c° ⊓ (· < ·)))

/-- the keys are compared at indices where `c` has a value -/
theorem keyLtRan (c : I ⟶ A) : (· < ·) ⊓ keyLt c ≤ ⊤ ≫ c° :=
  calc (· < ·) ⊓ keyLt c ≤ keyLt c := inf_le_right
    _ ≤ c ≫ (· < ·) ≫ c° ⊔ c ≫ c° := by rel_step [keyLt] (inf_le_left (a := c ≫ c°) (b := (· < · : I ⟶ I)))
    _ ≤ ⊤ ≫ c° ⊔ c ≫ c° := by rel_step [] (Core.Rel.comp_mono (le_top (a := c ≫ (· < · : A ⟶ A))) (le_refl c°))
    _ ≤ ⊤ ≫ c° ⊔ ⊤ ≫ c° := by rel_step [] (Core.Rel.comp_mono (le_top (a := c)) (le_refl c°))
    _ = ⊤ ≫ c° := by rel_step [] (sup_idem ((⊤ : I ⟶ A) ≫ c°))

/-- `iasc` numbers the keys in order: the least later key is the least later rank -/
theorem ascTransport (c : I ⟶ A) (hc : c° ≫ c ≤ 𝟙) (hr : ran (iasc I.U c) = dom c) :
    Λ ((· < ·) ⊓ keyLt c) ≫ est (keyLt c) =
      (iasc I.U c)° ≫ Λ ((· < ·) ⊓ iasc I.U c ≫ (· < ·) ≫ (iasc I.U c)°) ≫ est (· < ·) ≫ iasc I.U c :=
  calc Λ ((· < ·) ⊓ keyLt c) ≫ est (keyLt c)
      = Λ ((· < ·) ⊓ (iasc I.U c)° ≫ (· < ·) ≫ iasc I.U c) ≫ est ((iasc I.U c)° ≫ (· < ·) ≫ iasc I.U c) := by
        rel_step [keyLt] (iasc_key I.U 15 (le_of_eq (by rel_step [I.U] rfl)) c hc hr)
    _ = (iasc I.U c)° ≫ Λ ((· < ·) ⊓ iasc I.U c ≫ (· < ·) ≫ (iasc I.U c)°) ≫ est (· < ·) ≫ iasc I.U c := by
        rel_step [] (lamEstConj (iasc I.U c)° (iasc_inj I.U 15 (le_of_eq (by rel_step [I.U] rfl)) c hc)
          (iasc_simple I.U 15 (le_of_eq (by rel_step [I.U] rfl)) c hc) (· < ·) (· < ·) (· < ·))
/-- the jump: the least index among the candidates of least value, i.e. the least `(c j, j)` -/
def jump (c : I ⟶ A) : I ⟶ I := Λ (cand c ⊓ (Λ (cand c ≫ c) ≫ est (· < ·)) ≫ c°) ≫ est (· < ·)
/-- the last index of `a` -/
def final (a : I ⟶ A) : I ⟶ I := dom (𝟙 ⊓ (⊤ : I ⟶ Obj.one) ≫ Λ (⊤ ≫ dom a) ≫ est (· ≥ ·))
/-- the indices of `a`, ascending -/
def idx (a : I ⟶ A) : Obj.one ⟶ I.L := Λ (⊤ ≫ dom a) ≫ elems
/-- `x` passes when it is final or its jump `o` lands in the set the state holds at `p` -/
def pass (f o : I ⟶ I) (p : I.P × I.P ⟶ I.P) : I × (I.P × I.P) ⟶ I :=
  dom (π₁ ≫ f ⊔ π₁ ≫ o ⊓ π₂ ≫ p ≫ elems ≫ ∋) ≫ π₁
/-- one index `x`, after every larger one: odd-good when final or its odd jump is even-good, even-good dually -/
def step (f o e : I ⟶ I) : I × (I.P × I.P) ⟶ I.P × I.P :=
  ⟨Λ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊔ pass f o π₂), Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ pass f e π₁)⟩
/-- the odd-good and even-good indices, by the right fold over the indices (the last first) -/
def good (a : I ⟶ A) (o e : I ⟶ I) : Obj.one ⟶ I.P × I.P := idx a ≫ ⦇⟨Λ ⊥, Λ ⊥⟩, step (final a) o e⦈ʳ
/-- The specification: the number of odd-good indices under the jumps as defined. -/
def spec (a : I ⟶ A) : Obj.one ⟶ Cnt := good a (jump a) (jump (a ≫ neg)) ≫ π₁ ≫ elems ≫ length 𝟙

/-- The program, the owner's q `oej`. -/
def oej (a : I ⟶ A) : Obj.one ⟶ Cnt := good a (nxt (· < ·) (iasc I.U a)) (nxt (· < ·) (iasc I.U (a ≫ neg))) ≫ π₁ ≫ elems ≫ length 𝟙

/-- the jump is `nxt` over `iasc`: B&dM's lexical minimum (`candLex`, `lamEstLex`), carried to ranks (`ascTransport`),
    where the first later rank above is the monotone stack (`MonoStack.nxtSpec`) -/
theorem jumpNxt (c : I ⟶ A) (hc : c° ≫ c ≤ 𝟙) (hr : ran (iasc I.U c) = dom c) : jump c = nxt (· < ·) (iasc I.U c) :=
  calc jump c
      = Λ (((· < ·) ⊓ keyLt c) ⊓ (Λ (((· < ·) ⊓ keyLt c) ≫ c) ≫ est (· < ·)) ≫ c°) ≫ est (· < ·) := by
        rel_step [jump] (candLex c)
    _ = Λ ((· < ·) ⊓ keyLt c) ≫ est (keyLt c) := by rel_step [keyLt] (lamEstLex c hc (· < ·) (· < ·) ((· < ·) ⊓ keyLt c) lt_inf_gt_le_bot (keyLtRan c))
    _ = (iasc I.U c)° ≫ Λ ((· < ·) ⊓ iasc I.U c ≫ (· < ·) ≫ (iasc I.U c)°) ≫ est (· < ·) ≫ iasc I.U c := by
        rel_step [] (ascTransport c hc hr)
    _ = nxt (· < ·) (iasc I.U c) := by
        rel_step [firstAbove] (nxtSpec (· < ·) (iasc I.U c) (iasc_simple I.U 15 (le_of_eq (by rel_step [I.U] rfl)) c hc)
          (lt_inf_gt_le_bot.trans bot_le) ltCotrans)

/-- the specification is the program, for a simple `a` whose indices `iasc` numbers all -/
theorem specOej (a : I ⟶ A) (ha : a° ≫ a ≤ 𝟙) (hn : (a ≫ neg)° ≫ (a ≫ neg) ≤ 𝟙)
    (hra : ran (iasc I.U a) = dom a) (hrn : ran (iasc I.U (a ≫ neg)) = dom (a ≫ neg)) : spec a = oej a :=
  calc spec a = good a (jump a) (jump (a ≫ neg)) ≫ π₁ ≫ elems ≫ length 𝟙 := by rel_step [spec] rfl
    _ = good a (nxt (· < ·) (iasc I.U a)) (jump (a ≫ neg)) ≫ π₁ ≫ elems ≫ length 𝟙 := by rel_step [] (jumpNxt a ha hra)
    _ = good a (nxt (· < ·) (iasc I.U a)) (nxt (· < ·) (iasc I.U (a ≫ neg))) ≫ π₁ ≫ elems ≫ length 𝟙 := by
        rel_step [] (jumpNxt (a ≫ neg) hn hrn)
    _ = oej a := by rel_step [oej] rfl

def a0 : I ⟶ A := {(0, 10), (1, 13), (2, 12), (3, 14), (4, 15)}
def spec0 : Obj.one ⟶ Cnt := spec a0
def prog0 : Obj.one ⟶ Cnt := oej a0
def a1 : I ⟶ A := {(0, 2), (1, 3), (2, 1), (3, 1), (4, 4)}
def spec1 : Obj.one ⟶ Cnt := spec a1
def prog1 : Obj.one ⟶ Cnt := oej a1
def a2 : I ⟶ A := {(0, 5), (1, 1), (2, 3), (3, 4), (4, 2)}
def spec2 : Obj.one ⟶ Cnt := spec a2
def prog2 : Obj.one ⟶ Cnt := oej a2
def a3 : I ⟶ A := {(0, 10), (1, 4), (2, 2), (3, 3), (4, 1), (5, 1), (6, 4)}
def spec3 : Obj.one ⟶ Cnt := spec a3
def prog3 : Obj.one ⟶ Cnt := oej a3
def a4 : I ⟶ A := {(0, 0), (1, 0), (2, 2), (3, 0), (4, 1), (5, 1)}
def spec4 : Obj.one ⟶ Cnt := spec a4
def prog4 : Obj.one ⟶ Cnt := oej a4
def a5 : I ⟶ A := {(0, 2), (1, 1)}
def spec5 : Obj.one ⟶ Cnt := spec a5
def prog5 : Obj.one ⟶ Cnt := oej a5
def a6 : I ⟶ A := {(0, 0), (1, 3), (2, 4), (3, 0), (4, 0), (5, 1)}
def spec6 : Obj.one ⟶ Cnt := spec a6
def prog6 : Obj.one ⟶ Cnt := oej a6
def a7 : I ⟶ A := {(0, 2), (1, 4), (2, 0), (3, 3)}
def spec7 : Obj.one ⟶ Cnt := spec a7
def prog7 : Obj.one ⟶ Cnt := oej a7
def a8 : I ⟶ A := {(0, 2), (1, 1), (2, 3), (3, 0), (4, 3), (5, 4), (6, 0)}
def spec8 : Obj.one ⟶ Cnt := spec a8
def prog8 : Obj.one ⟶ Cnt := oej a8
def a9 : I ⟶ A := {(0, 2), (1, 4), (2, 3), (3, 4), (4, 2)}
def spec9 : Obj.one ⟶ Cnt := spec a9
def prog9 : Obj.one ⟶ Cnt := oej a9
def a10 : I ⟶ A := {(0, 2), (1, 4), (2, 2)}
def spec10 : Obj.one ⟶ Cnt := spec a10
def prog10 : Obj.one ⟶ Cnt := oej a10
def a11 : I ⟶ A := {(0, 3), (1, 0), (2, 4), (3, 3), (4, 3), (5, 3), (6, 3)}
def spec11 : Obj.one ⟶ Cnt := spec a11
def prog11 : Obj.one ⟶ Cnt := oej a11

/--
warning: #rel_compile: no `Rel.Programs.OddEvenJump.cand.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.false, Eq, Bool.true, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.keyLt.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Eq, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.jump.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.false, Bool.true, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.final.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.idx.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.good.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.oej.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec0.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog0.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec1.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog1.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec2.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog2.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec3.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog3.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec4.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog4.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec5.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog5.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec6.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog6.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec7.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog7.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec8.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog8.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec9.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog9.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec10.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog10.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.spec11.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Bool.true, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Programs.OddEvenJump.prog11.den`: simp leaves the run term's side with [Rel.Lang.estDen, Bool.false, Rel.Lang.flatDen, Rel.iascDen, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.spec0.map Tab.toList).toOption == some [((), 2)]
#guard (prog.prog0.map Tab.toList).toOption == some [((), 2)]
#guard (prog.spec1.map Tab.toList).toOption == some [((), 3)]
#guard (prog.prog1.map Tab.toList).toOption == some [((), 3)]
#guard (prog.spec2.map Tab.toList).toOption == some [((), 3)]
#guard (prog.prog2.map Tab.toList).toOption == some [((), 3)]
#guard (prog.spec3.map Tab.toList).toOption == some [((), 4)]
#guard (prog.prog3.map Tab.toList).toOption == some [((), 4)]
#guard (prog.spec4.map Tab.toList).toOption == some [((), 4)]
#guard (prog.prog4.map Tab.toList).toOption == some [((), 4)]
#guard (prog.spec5.map Tab.toList).toOption == some [((), 1)]
#guard (prog.prog5.map Tab.toList).toOption == some [((), 1)]
#guard (prog.spec6.map Tab.toList).toOption == some [((), 4)]
#guard (prog.prog6.map Tab.toList).toOption == some [((), 4)]
#guard (prog.spec7.map Tab.toList).toOption == some [((), 3)]
#guard (prog.prog7.map Tab.toList).toOption == some [((), 3)]
#guard (prog.spec8.map Tab.toList).toOption == some [((), 6)]
#guard (prog.prog8.map Tab.toList).toOption == some [((), 6)]
#guard (prog.spec9.map Tab.toList).toOption == some [((), 4)]
#guard (prog.prog9.map Tab.toList).toOption == some [((), 4)]
#guard (prog.spec10.map Tab.toList).toOption == some [((), 2)]
#guard (prog.prog10.map Tab.toList).toOption == some [((), 2)]
#guard (prog.spec11.map Tab.toList).toOption == some [((), 6)]
#guard (prog.prog11.map Tab.toList).toOption == some [((), 6)]

end Rel.Programs.OddEvenJump
