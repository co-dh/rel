module public import Rel.Programs.Prelude.Lean.Compile
-- `perm° = perm` (`permRecip`), which `#rel_compile` reads for the converse of `perm`
public import Rel.Lang.PreludeLeanDen public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.PreludeLeanDen @[expose] public section

rel_module

/-! Terms on an object with no universe (§a): a converse pushed to the leaves, a division tested on the pairs a
    meet supplies, `R×S` as `⟨π₁R,π₂S⟩`, `loop(F)` on the pairs each round meets. `Ch = {a,b}` as the codes `0 1`.
    Each old `print` is a definition and a `#guard` on its rows worked by hand, compared as a set. The old text front end's
    `errAt` rows went with that front end. -/

namespace Rel.Lang.Test.chs
open Rel Rel.Prog Rel.Prelude

abbrev Ch : Obj := Obj.long
def Ch.U : Ch ⟶ Ch := range 0 1
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 3
def x : Obj.one ⟶ Ch.L := {((), [0, 1])}
def y : Obj.one ⟶ Ch.L := {((), [0, 0, 1])}
def ns : Obj.one ⟶ N.L := {((), [2, 3])}
def ms : Obj.one ⟶ N.L := {((), [3, 1, 2])}
def ks : Obj.one ⟶ N.L := {((), [3, 1, 1])}
def ok : N × N.L ⟶ N × N.L := cor (leq N.U / ∋)
def one : Obj.one ⟶ N := {((), 1)}
def two : Obj.one ⟶ N := {((), 2)}
def three : Obj.one ⟶ N := {((), 3)}
-- the converse: `(RS)° = S°R°`, `⊓`, a pair with one side's converse, `R°° = R`, a coreflexive, `cons° = uncons`
def cv1 : Obj.one ⟶ Ch.L := x ≫ cons° ≫ (perm ≫ cons°)°
def cv2 : Obj.one ⟶ Ch × Ch.L := x ≫ (perm ⊓ perm)° ≫ cons°
def v3 : Obj.one ⟶ Ch.L := x ≫ (⟨cons° ≫ π₁, perm⟩°)° ≫ π₂
def v4 : Obj.one ⟶ Ch × Ch.L := x ≫ (dom (π₁ ≫ ({(0, 0)} : Ch ⟶ Ch)) ≫ cons)°
def v5 : Obj.one ⟶ Ch × Ch.L := x ≫ (dom (π₁ ≫ ({(1, 1)} : Ch ⟶ Ch)) ≫ cons)°
-- `⟨R,S⟩°` with each side read through one projection: `(P×Q)° = P°×Q°`, so the book's `join°` runs as
-- `cat°(snoc°×𝟙)`; `⟨π₁,π₂⟩° = 𝟙`; a product of converses `(cons×perm)° = uncons×perm`
def join : (Ch.L × Ch) × Ch.L ⟶ Ch.L := (snoc × 𝟙) ≫ cat
def j1 : Obj.one ⟶ (Ch.L × Ch) × Ch.L := y ≫ join°
def j2 : Obj.one ⟶ (Ch.L × Ch) × Ch.L := y ≫ cat° ≫ (snoc° × 𝟙)
def j3 : Obj.one ⟶ Ch.L := x ≫ (cons° ≫ ⟨π₁, π₂⟩ ≫ cons)°
def cj4 : Obj.one ⟶ (Ch × Ch.L) × Ch.L := ⟨y, x⟩ ≫ (cons × perm)°
-- a division tested on the pairs: `R/S`, `R\S`, the symmetric division, and a pair outside `leq / ∋` as `>` into a
-- member (no complement, owner V), each beside a term run on demand
def d1 : Obj.one ⟶ N × N.L := ⟨one, ns⟩ ≫ ok
def d2 : Obj.one ⟶ N × N.L := ⟨three, ns⟩ ≫ ok
def d3 : Obj.one ⟶ N × N.L := ⟨two, ns⟩ ≫ ok
def d4 : Obj.one ⟶ N := ms ≫ (∋ ⊓ (cons \ (π₁ ≫ leq N.U)))
def d5 : Obj.one ⟶ N.L := ks ≫ (subseq ⊓ symDiv ∋ ∋)
def d6 : Obj.one ⟶ N.L := ⟨three, ns⟩ ≫ (π₂ ⊓ π₁ ≫ («<» N.U)° ≫ (∋ : N.L ⟶ N)°)
def d7 : Obj.one ⟶ N.L := ⟨one, ns⟩ ≫ (π₂ ⊓ π₁ ≫ («<» N.U)° ≫ (∋ : N.L ⟶ N)°)
-- `R×S` on demand as `⟨π₁R,π₂S⟩`; closed, as before
def p1 : N ⟶ N := ⟨({(1, 1)} : N ⟶ N), ⟨({(1, 2)} : N ⟶ N), Λ ({(1, 1)} : N ⟶ N)⟩⟩ ≫ (𝟙 × π₁) ≫ plus
def p2 : Obj.one ⟶ Ch × Ch.L := y ≫ cons° ≫ (𝟙 × perm)
def p3 : Obj.one ⟶ Ch.L × Ch := ⟨x, ({((), 1)} : Obj.one ⟶ Ch)⟩ ≫ (perm × 𝟙)
def p4 : N × N ⟶ N × N := ({(1, 1)} : N ⟶ N) × ({(2, 3)} : N ⟶ N)
-- `loop(F)` runs `F` on the pairs each round meets: a state that is an array (a copy, a reverse, the
-- subsequences), and a pair with an array (the copy with its length)
def l1 : Obj.one ⟶ Ch.L := x ≫ ⟨nil, 𝟙⟩ ≫ loop snoc
def l2 : Obj.one ⟶ Ch.L := y ≫ ⟨nil, 𝟙⟩ ≫ loop (⟨π₂, π₁⟩ ≫ cons)
def l3 : Obj.one ⟶ Ch.L := x ≫ ⟨nil, 𝟙⟩ ≫ loop (snoc ⊔ π₁)
def zr : Obj.one ⟶ N := {((), 0)}
def l4 : Obj.one ⟶ Ch.L × N := x ≫ ⟨⟨nil, ⊤ ≫ zr⟩, 𝟙⟩ ≫ loop ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂ ≫ succ N.U⟩

/--
error: rel_program Rel.Lang.Test.chs.prog: cv1: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
cv2: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
v3: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
j1: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
j2: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
cj4: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
d1: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
d2: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
d3: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
d4: a leaf on demand ran with its domain unknown
d5: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
p2: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
p3: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
l1: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
l2: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
l3: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
l4: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: `Rel.Lang.Test.chs.prog`: its statement uses [Rel.Lang.Program], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
#rel_compile prog

-- `cv1`, `cv2`, `cj4` (a converse over `perm`) compile to a `Decl`, not a run (`prog.cv1 : Decl`): no rows to compare
#guard (prog.v3.map (·.toList.isPerm [((), [0, 1]), ((), [1, 0])])).toOption == some true
#guard (prog.v4.map (·.toList.isPerm [((), (0, [1]))])).toOption == some true
#guard (prog.v5.map (·.toList.isPerm [])).toOption == some true
#guard (prog.j1.map (·.toList.isPerm [((), (([], 0), [0, 1])), ((), (([0], 0), [1])), ((), (([0, 0], 1), []))])).toOption == some true
#guard (prog.j2.map (·.toList.isPerm [((), (([], 0), [0, 1])), ((), (([0], 0), [1])), ((), (([0, 0], 1), []))])).toOption == some true
#guard (prog.j3.map (·.toList.isPerm [((), [0, 1])])).toOption == some true
#guard (prog.d1.map (·.toList.isPerm [((), (1, [2, 3]))])).toOption == some true
#guard (prog.d2.map (·.toList.isPerm [])).toOption == some true
#guard (prog.d3.map (·.toList.isPerm [((), (2, [2, 3]))])).toOption == some true
#guard (prog.d4.map (·.toList.isPerm [((), 3)])).toOption == some true
#guard (prog.d5.map (·.toList.isPerm [((), [3, 1]), ((), [3, 1, 1])])).toOption == some true
#guard (prog.d6.map (·.toList.isPerm [((), [2, 3])])).toOption == some true
#guard (prog.d7.map (·.toList.isPerm [])).toOption == some true
#guard (prog.p1.map (·.toList.isPerm [(1, 3)])).toOption == some true
#guard (prog.p2.map (·.toList.isPerm [((), (0, [0, 1])), ((), (0, [1, 0]))])).toOption == some true
#guard (prog.p3.map (·.toList.isPerm [((), ([0, 1], 1)), ((), ([1, 0], 1))])).toOption == some true
#guard (prog.p4.map (·.toList.isPerm [((1, 2), (1, 3))])).toOption == some true
#guard (prog.l1.map (·.toList.isPerm [((), [0, 1])])).toOption == some true
#guard (prog.l2.map (·.toList.isPerm [((), [1, 0, 0])])).toOption == some true
#guard (prog.l3.map (·.toList.isPerm [((), []), ((), [0]), ((), [0, 1]), ((), [1])])).toOption == some true
#guard (prog.l4.map (·.toList.isPerm [((), ([0, 1], 2))])).toOption == some true

end Rel.Lang.Test.chs
