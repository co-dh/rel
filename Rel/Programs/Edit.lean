module public import Rel.Programs.Prelude.Lean @[expose] public section

rel_module

/-! # String edit (B&dM §9.2)

The specification `Λ(edit°) est(R)` of a shortest edit sequence (companion `edit-defn`, p.115) and its tabulation
(companion `edit-tabulation`, pp.119-121), on the strings and edit sequences a fold-round array `r` builds: `spec₁`
and `Dmle₁` are the run on every pair of strings of length ≤ 1 over `{a,b}` (`Bench.Edit` runs length ≤ 2). -/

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

def cpy : A ⟶ Op := A.U ≫ inl
def del : A ⟶ Op := A.U ≫ inl ≫ inr
def ins : A ⟶ Op := A.U ≫ inr ≫ inr

/- The universe is a parameter: an array `r` of fold rounds, one round per character, builds the strings of length ≤
   `|r|` and the edit sequences of length ≤ `|r|`; the sequences of a pair of strings of length ≤ n have length ≤ 2n
   (each operation consumes a character of one string). -/

/-- The strings of length ≤ `|r|`. -/
def Ss (r : Obj.one ⟶ N.L) : A.L ⟶ A.L := ran (r ≫ ⦇nil, π₁ ⊔ ⟨π₁, π₁ ≫ ⊤ ≫ A.U⟩ ≫ snoc⦈)
/-- The edit sequences of length ≤ `|r|`. -/
def Es (r : Obj.one ⟶ N.L) : Op.L ⟶ Op.L := ran (r ≫ ⦇nil, π₁ ⊔ ⟨π₁, π₁ ≫ ⊤ ≫ A.U ≫ (cpy ⊔ del ⊔ ins)⟩ ≫ snoc⦈)
/-- The pairs of strings. -/
def D (r : Obj.one ⟶ N.L) : A.L × A.L ⟶ A.L × A.L := Ss r × Ss r

/-- `([], [])`. -/
def base : Obj.one ⟶ A.L × A.L := ⟨nil, nil⟩
/-- companion `edit-defn` (p.115): a copy extends both strings, a deletion the first, an insertion the second. -/
def step : (A.L × A.L) × Op ⟶ A.L × A.L :=
  ⟨⟨π₁ ≫ π₁, π₂ ≫ cpy°⟩ ≫ snoc, ⟨π₁ ≫ π₂, π₂ ≫ cpy°⟩ ≫ snoc⟩ ⊔ ⟨⟨π₁ ≫ π₁, π₂ ≫ del°⟩ ≫ snoc, π₁ ≫ π₂⟩ ⊔
    ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂ ≫ ins°⟩ ≫ snoc⟩
/-- companion `edit-defn` (p.115): `edit ≜ ⦇base, step⦈`, on the sequences `Es`. -/
def edit (r : Obj.one ⟶ N.L) : Op.L ⟶ A.L × A.L := Es r ≫ ⦇base, step⦈
/-- `R ≜ length ≤ length°`. -/
def R {B C : Obj} : B.L ⟶ C.L := Row.length ≫ (leq N.U : N ⟶ N) ≫ Row.length°
/-- companion `edit-defn` (p.115): `Λ(edit°) est(R)`, a shortest sequence of each pair; the pairs `D(rs)`, the sequences
    `Es(re)`. -/
def spec (rs re : Obj.one ⟶ N.L) : A.L × A.L ⟶ Op.L := D rs ≫ Λ (edit re)° ≫ est R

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
def ne : A × A ⟶ A × A := (A.U × A.U) ≫ dom ((π₁ : A × A ⟶ A) ≫ ((«<» A.U : A ⟶ A) ⊔ («<» A.U)°) ≫ (π₂ : A × A ⟶ A)°)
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
/-- `mle` on the pairs `D(r)`. -/
def Dmle (r : Obj.one ⟶ N.L) : A.L × A.L ⟶ Op.L := D r ≫ mle

/-- The array 0, one fold round: strings of length ≤ 1. -/
def r₁ : Obj.one ⟶ N.L := Λ (⊤ ≫ N.U ≫ {(0,0)}) ≫ elems
/-- The array 0…1: edit sequences of length ≤ 2. -/
def r₂ : Obj.one ⟶ N.L := Λ (⊤ ≫ N.U ≫ {(0,0),(1,1)}) ≫ elems
/-- The run the tests read: every pair of strings of length ≤ 1. -/
def spec₁ : A.L × A.L ⟶ Op.L := spec r₁ r₂
def Dmle₁ : A.L × A.L ⟶ Op.L := Dmle r₁

end Rel.Programs.Edit
