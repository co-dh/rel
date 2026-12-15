import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

rel_module

/-! # String edit (B&dM §9.2)

The specification `Λ(edit°) est(R)` of a shortest edit sequence (companion `edit-defn`, p.115) and its tabulation
(companion `edit-tabulation`, pp.119-121), on every pair of strings of length ≤ 1 over `{a,b}`. -/

namespace Rel.Programs.Edit
open Rel Rel.Prog Rel.Prelude

/-- The alphabet {a,b}. -/
abbrev A : Obj := Obj.long
def A.U : A ⟶ A := range 0 1
/-- `Op ::= cpy A ∣ del A ∣ ins A`. -/
abbrev Op : Obj := A + (A + A)
/-- Lengths, and the fold rounds. -/
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 6

def cpy : A ⟶ Op := inl
def del : A ⟶ Op := inl ≫ inr
def ins : A ⟶ Op := inr ≫ inr

/- The universe: the strings of length ≤ 1, and every edit sequence of length ≤ 2, which holds all the edit sequences of
   a pair of them (each operation consumes a character of one string). -/

/-- The array 0, one fold round. -/
def r₂ : Obj.one ⟶ N.L := Λ (⊤ ≫ N.U ≫ {(0,0)}) ≫ elems
/-- The array 0…1. -/
def r₄ : Obj.one ⟶ N.L := Λ (⊤ ≫ N.U ≫ {(0,0),(1,1)}) ≫ elems
/-- The strings. -/
def Ss : A.L ⟶ A.L := ran (r₂ ≫ ⦇nil, π₁ ⊔ ⟨π₁, π₁ ≫ ⊤ ≫ A.U⟩ ≫ snoc⦈)
/-- The edit sequences. -/
def Es : Op.L ⟶ Op.L := ran (r₄ ≫ ⦇nil, π₁ ⊔ ⟨π₁, π₁ ≫ ⊤ ≫ A.U ≫ (cpy ⊔ del ⊔ ins)⟩ ≫ snoc⦈)
/-- The pairs of strings. -/
def D : A.L × A.L ⟶ A.L × A.L := Ss × Ss

/-- `([], [])`. -/
def base : Obj.one ⟶ A.L × A.L := ⟨nil, nil⟩
/-- companion `edit-defn` (p.115): a copy extends both strings, a deletion the first, an insertion the second. -/
def step : (A.L × A.L) × Op ⟶ A.L × A.L :=
  ⟨⟨π₁ ≫ π₁, π₂ ≫ cpy°⟩ ≫ snoc, ⟨π₁ ≫ π₂, π₂ ≫ cpy°⟩ ≫ snoc⟩ ⊔ ⟨⟨π₁ ≫ π₁, π₂ ≫ del°⟩ ≫ snoc, π₁ ≫ π₂⟩ ⊔
    ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂ ≫ ins°⟩ ≫ snoc⟩
/-- companion `edit-defn` (p.115): `edit ≜ ⦇base, step⦈`, on the sequences `Es`. -/
def edit : Op.L ⟶ A.L × A.L := Es ≫ ⦇base, step⦈
/-- `R ≜ length ≤ length°`. -/
def R {B C : Obj} : B.L ⟶ C.L := Row.length ≫ (leq N.U : N ⟶ N) ≫ Row.length°
/-- companion `edit-defn` (p.115): `Λ(edit°) est(R)`, a shortest sequence of each pair. -/
def spec : A.L × A.L ⟶ Op.L := D ≫ Λ edit° ≫ elems ≫ est R

/- The tabulation (companion `edit-tabulation`, pp.119-121) read left to right: the book's columns hold the edits of
   the suffixes of `x` and fold `y` from its end; here each column holds the edits of the prefixes of `x` (entry `i`
   for `x[:i]`), `y` is folded from its start and every array is built by snoc, so `mle (x,y)` is
   `last (column x y)`. Each definition names the book's, of which it is the mirror image. A `'` marks a name the
   book also uses for the specification. -/

/-- companion `edit-tabulation` (p.121): The first column, the edit sequences that delete a prefix of `x` (`fstcol = tails · list del`): the prefixes of
    `L(del) x`. -/
def fstcol (x : Obj.one ⟶ A.L) : Obj.one ⟶ Op.L.L := x ≫ L del ≫ ⦇nil ≫ τ ≫ elems, ⟨π₁, ⟨π₁ ≫ last, π₂⟩ ≫ snoc⟩ ≫ snoc⦈
/-- companion `edit-tabulation` (p.121): The one-element array holding `u` then the insertion of `b` (`base(b,u) = [[ins(b)]⧺u]`). -/
def base' (b : Obj.one ⟶ A) (u : Obj.one ⟶ Op.L) : Obj.one ⟶ Op.L.L := ⟨u, b ≫ ins⟩ ≫ snoc ≫ τ ≫ elems
/-- companion `edit-tabulation` (p.121): The pairs `(p,q)` with `p` no longer than `q`, `bmin`'s `where` item (`#rel_compile` reads no object in a
    Lean `where` item). -/
def shorter {B : Obj} : B.L × B.L ⟶ B.L × B.L :=
  dom (⟨π₁ ≫ Row.length, π₂ ≫ Row.length⟩ ≫ ((N.U × N.U) ⊓ (π₁ ≫ leq N.U ≫ π₂°) : N × N ⟶ N × N))
/-- companion `edit-tabulation` (p.121): `bmin(R)(p,q)`: `p` when `p` is no longer than `q`, else `q` (`bmin r = cond r (outl, outr)`). -/
def bmin {B : Obj} : B.L × B.L ⟶ B.L := shorter ≫ π₁ ⊔ (π₂ - shorter ≫ π₂)
/-- companion `edit-tabulation` (p.121): The test "otherwise" of `step` (`a ≠ b`); the book has no name for it. -/
def ne : A × A ⟶ A × A := (A.U × A.U) - dom (π₁ ⊓ π₂)
/-- companion `edit-tabulation` (p.121): `step'(b)` takes `(ws,(a,(u,v)))`: `u` with `a` copied when `a = b`, else the shorter of the last entry of `ws`
    then `del a`, and `v` then `ins b`. -/
def step' (b : Obj.one ⟶ A) : Op.L.L × (A × (Op.L × Op.L)) ⟶ Op.L.L :=
  dom ((π₂ ≫ π₁) ⊓ (⊤ ≫ b)) ≫ ⟨π₁, ⟨π₂ ≫ π₂ ≫ π₁, π₂ ≫ π₁ ≫ cpy⟩ ≫ snoc⟩ ≫ snoc ⊔
    dom (⟨π₂ ≫ π₁, ⊤ ≫ b⟩ ≫ ne) ≫
      ⟨π₁, ⟨⟨π₁ ≫ last, π₂ ≫ π₁ ≫ del⟩ ≫ snoc, ⟨π₂ ≫ π₂ ≫ π₂, ⊤ ≫ b ≫ ins⟩ ≫ snoc⟩ ≫ bmin⟩ ≫ snoc
/-- companion `edit-tabulation` (p.121): Each character of `x` with the entries of `us` for the prefix before it and the prefix ending at it
    (`xus = zip (x, zip (init us, tail us))`); `us` is never empty, so `init` is `snoc° ≫ π₁`. The book's `where`
    item: `#rel_compile` reads no object in a Lean `where` item ("unknown object"). -/
def xus (x : Obj.one ⟶ A.L) (us : Obj.one ⟶ Op.L.L) : Obj.one ⟶ (A × (Op.L × Op.L)).L :=
  ⟨x, ⟨us ≫ snoc° ≫ π₁, us ≫ tail⟩ ≫ zip⟩ ≫ zip
/-- companion `edit-tabulation` (p.121): The next column, a fold over `xus` from `base'(b, us at(0))` by `step'(b)`
    (`nextcol x (b, us) = ([base (b, last us), step b]) xus`). -/
def nextcol (x : Obj.one ⟶ A.L) (b : Obj.one ⟶ A) (us : Obj.one ⟶ Op.L.L) : Obj.one ⟶ Op.L.L :=
  xus x us ≫ ⦇base' b (us ≫ «at» 0), step' b⦈
/-- companion `edit-tabulation` (p.121): The fold over `y` from `fstcol(x)` by `nextcol x` (`column x = ([fstcol x, nextcol x])`): the step takes
    `(us,b)` to `nextcol(x,b,us)`, applied to the families of `(x,(b,us))`. -/
def column (x y : Obj.one ⟶ A.L) : Obj.one ⟶ Op.L.L :=
  y ≫ ⦇fstcol x, ⟨⊤ ≫ x, ⟨π₂, π₁⟩⟩ ≫ nextcol⟪⟨⊤, π₁⟩, ⟨⊤, π₂ ≫ π₁⟩, ⟨⊤, π₂ ≫ π₂⟩⟫ ≫ π₂⦈
/-- companion `edit-tabulation` (p.121): The last entry of the column, a minimal edit sequence (`mle (x,y) = outl (head (column x y))`). -/
def mle : A.L × A.L ⟶ Op.L := column⟪⟨⊤, π₁⟩, ⟨⊤, π₂⟩⟫ ≫ π₂ ≫ last
/-- `mle` on the pairs `D`, the run the tests read. -/
def Dmle : A.L × A.L ⟶ Op.L := D ≫ mle

/--
warning: #rel_compile: no `Rel.Programs.Edit.cpy.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Edit.del.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Edit.ins.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Edit.Ss.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.Es.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.D.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.base.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.Edit.step.den`: simp leaves the run term's side with [Rel.Obj.sum, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.edit.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.R.den`: its type is not the run term's
---
warning: #rel_compile: no `Rel.Programs.Edit.spec.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.Edit.fstcol.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, List.nil, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.Edit.base'.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.shorter.den`: simp leaves the run term's side with [Rel.Obj.arr, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Edit.bmin.den`: simp leaves the run term's side with [Rel.Obj.arr, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Programs.Edit.ne.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Programs.Edit.step'.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.xus.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Edit.nextcol.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.Edit.column.den`: simp leaves the run term's side with [List.nil, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.foldIDen, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, Int64, Int64.instOfNat, Rel.Lang.atOn, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.Edit.mle.den`: simp leaves the run term's side with [Rel.Lang.foldIDen, List.nil, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.flatDen, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.Edit.Dmle.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.foldIDen, Rel.Lang.flatDen, Rel.Lang.atOn]
-/
#guard_msgs in
#rel_compile prog

end Rel.Programs.Edit
