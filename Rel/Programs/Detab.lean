module public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean @[expose] public section

/-! # The detab-entab problem

B&dM §10.2 "The detab-entab problem" (diag/aop/10-greedy.typ:79-266): detab, the specification
entab ⊑ Λ(detab°)est(R) (entab_laws, 10:148) and the derived program entab = triple assocl π₁ (𝟙×blanks) cat
(entab_triple, 10:259), on arrays of characters. The μ form of entab_laws is not written: no μ (§d). -/

rel_module

namespace Rel.Programs.Detab

open Rel Rel.Prog Rel.Prelude

/-- the characters: letters, the book's BL, TB, NL -/
abbrev Ch : Obj := Obj.long
def Ch.U : Ch ⟶ Ch := range 0 6
abbrev Ch.a : Ch.El := 0
abbrev Ch.b : Ch.El := 1
abbrev Ch.c : Ch.El := 2
abbrev Ch.d : Ch.El := 3
abbrev Ch.BL : Ch.El := 4
abbrev Ch.TB : Ch.El := 5
abbrev Ch.NL : Ch.El := 6
/-- the columns and counts: detab of 5 characters reaches column 20 -/
abbrev Col : Obj := Obj.long
def Col.U : Col ⟶ Col := range 0 24
/-- one round per character of a candidate: lengths ≤ 5 -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 30 34

variable {A F G : Obj}

/-- the empty string -/
def e : Obj.one ⟶ Ch.L := nil
/-- the tab width, the note's n -/
def m : Col ⟶ Col := {(4, 4)}
def bl : Ch ⟶ Ch := {(Ch.BL, Ch.BL)}
def tb : Ch ⟶ Ch := {(Ch.TB, Ch.TB)}
def nl : Ch ⟶ Ch := {(Ch.NL, Ch.NL)}
/-- the constant 0 -/
def z : A ⟶ Col := ⊤ ≫ ({((), 0)} : Obj.one ⟶ Col)

/-- S(r,A): the strings over the characters A, one round of r per character (each round keeps or appends one). -/
def S (r : Obj.one ⟶ F.L) (C : G ⟶ Ch) : Obj.one ⟶ Ch.L := r ≫ ⦇e, π₁ ⊔ ⟨π₁, π₂ ≫ ⊤ ≫ C⟩ ≫ snoc⦈

/-- blanks k = k blanks: the converse of length on the all-blank strings, which step needs up to m of. -/
def B : Ch.L ⟶ Ch.L := ran (S (Λ ({((), 0), ((), 1), ((), 2), ((), 3)} : Obj.one ⟶ Obj.long) ≫ elems) bl)
def blanks : Col ⟶ Ch.L := Col.U ≫ (B ≫ Row.length)°

/-- the width to the next tab stop, n − c mod n, on ((x,c),a) -/
def w : (Ch.L × Col) × Ch ⟶ Col := ⟨⊤ ≫ m, ⟨π₁ ≫ π₂, ⊤ ≫ m⟩ ≫ Row.mod⟩ ≫ minus
/-- detab tupled with col, run as the left fold from base = ([],0) (detab_tupled, detab_loop, 10:187-202):
    step((x,c),a) = (a=NL → (x⧺[NL],0), a=TB → (x⧺blanks(w),c+w), (x⧺[a],c+1)) -/
def step : (Ch.L × Col) × Ch ⟶ Ch.L × Col :=
  dom (π₂ ≫ nl) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, z⟩ ⊔
  dom (π₂ ≫ tb) ≫ ⟨⟨π₁ ≫ π₁, w ≫ blanks⟩ ≫ cat, ⟨π₁ ≫ π₂, w⟩ ≫ plus⟩ ⊔
  dom (π₂ ≫ (Ch.U - nl - tb)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂ ≫ succ Col.U⟩
def detab : Ch.L ⟶ Ch.L := ⦇⟨nil, z⟩, step⦈ ≫ π₁

/-- the candidate characters of C -/
def cs : Ch ⟶ Ch := {(Ch.a, Ch.a), (Ch.BL, Ch.BL), (Ch.TB, Ch.TB)}
/-- The specification Λ(detab°)est(R), R ≜ length ≤ length° (entab_laws, 10:148), on the candidates C: every string of
    length ≤ 5 over {a,BL,TB}. detab never shortens, so C holds every preimage of a string of D. H ≜ detab° is
    restricted to C: the converse of a fold does not run on demand; R runs on the pairs est compares. -/
def C : Ch.L ⟶ Ch.L := ran (S (Λ ((⊤ : Obj.one ⟶ K) ≫ K.U) ≫ elems) cs)
-- the rows `p ≫ Λ H ≫ est R` and `D ≫ entab ⊑ D ≫ Λ H ≫ est R` are not run: est's division runs R
-- with its right side unbounded (`≤ on an unbounded object`), the same with `leq Col.U` placed on either side
def H : Ch.L ⟶ Ch.L := (C ≫ detab)°
-- on the candidates (rule G): `length°` alone reads `[Ch]`, which has no universe, so the converse is `C ≫ length`'s
def R : Ch.L ⟶ Ch.L := C ≫ Row.length ≫ leq Col.U ≫ (C ≫ Row.length)°
/-- the outputs of detab that are candidates -/
def D : Ch.L ⟶ Ch.L := ran (C ≫ detab) ≫ C

/-- The derived program (triple_fold 10:247, entab_triple 10:259): triple ≜ ⦇base,op⦈ on snoc-lists from
    base = ([],(0,0)); h: the character a is a blank off a tab stop, on ((t,c),a); tc: ⟨tbc,col⟩'s step. -/
def h : (Col × Col) × Ch ⟶ (Col × Col) × Ch :=
  ((Col.U × Col.U) × Ch.U) ≫
    (dom (π₂ ≫ bl) ⊓ dom (π₁ ≫ π₂ ≫ succ Col.U ≫ ⟨Col.U, ⊤ ≫ m⟩ ≫ Row.mod ≫ (Col.U - {(0, 0)})))
def k : (Col × Col) × Ch ⟶ Col := ((Col.U × Col.U) × Ch.U) ≫ π₁ ≫ π₂ ≫ succ Col.U
def tc : (Col × Col) × Ch ⟶ Col × Col :=
  ((Col.U × Col.U) × Ch.U) ≫ (h ≫ ⟨π₁ ≫ π₁ ≫ succ Col.U, k⟩ ⊔ (dom (π₂ ≫ bl) - h) ≫ ⟨z, k⟩ ⊔
    dom (π₂ ≫ nl) ≫ ⟨z, z⟩ ⊔ dom (π₂ ≫ (Ch.U - bl - nl)) ≫ ⟨z, k⟩)

/-- count(c,a) = (a=NL → 0, c+1): the step of col ≜ ⦇[zero,count]⦈ (entab-defn, B&dM p.247) -/
def count : Col × Ch ⟶ Col :=
  (Col.U × Ch.U) ≫ (dom (π₂ ≫ nl) ≫ z ⊔ dom (π₂ ≫ (Ch.U - nl)) ≫ π₁ ≫ succ Col.U)
/-- col: the column the string ends at, 0…24 only (owner decision M: `Col` stays bounded) -/
def col : Ch.L ⟶ Col := ⦇z, count⦈
/-- tbc: the trailing blanks held back, the first of ⟨tbc,col⟩ = ⦇⟨z,z⟩,tc⦈ (B&dM p.251) -/
def tbc : Ch.L ⟶ Col := ⦇⟨z, z⟩, tc⦈ ≫ π₁

/-- op((x,(t,c)),a): hold the blank, or emit a tab on a tab stop, or cash the t held blanks in and append a. -/
def g : (Ch.L × (Col × Col)) × Ch ⟶ (Ch.L × (Col × Col)) × Ch := dom (⟨π₁ ≫ π₂, π₂⟩ ≫ h)
def op : (Ch.L × (Col × Col)) × Ch ⟶ Ch.L × (Col × Col) :=
  ⟨g ≫ π₁ ≫ π₁ ⊔ (dom (π₂ ≫ bl) - g) ≫ ⟨π₁ ≫ π₁, ⊤ ≫ tb⟩ ≫ snoc ⊔
    dom (π₂ ≫ (Ch.U - bl)) ≫ ⟨⟨π₁ ≫ π₁, π₁ ≫ π₂ ≫ π₁ ≫ blanks⟩ ≫ cat, π₂⟩ ≫ snoc, ⟨π₁ ≫ π₂, π₂⟩ ≫ tc⟩
def triple : Ch.L ⟶ Ch.L × (Col × Col) := ⦇⟨nil, ⟨z, z⟩⟩, op⦈
def assocl : Ch.L × (Col × Col) ⟶ (Ch.L × Col) × Col := ⟨⟨π₁, π₂ ≫ π₁⟩, π₂ ≫ π₂⟩
def entab : Ch.L ⟶ Ch.L := triple ≫ assocl ≫ π₁ ≫ (𝟙 × blanks) ≫ cat

/-- The note's run (10:268): ab, a tab, c d; and three candidates' outputs, a tie among them (q). -/
def x : Obj.one ⟶ Ch.L := {((), [Ch.a, Ch.b, Ch.TB, Ch.c, Ch.BL, Ch.d])}
def p : Obj.one ⟶ Ch.L := {((), [Ch.a, Ch.BL, Ch.BL, Ch.BL])}
def q : Obj.one ⟶ Ch.L := {((), [Ch.a, Ch.a, Ch.a, Ch.BL, Ch.a])}
def y : Obj.one ⟶ Ch.L := {((), [Ch.BL, Ch.BL, Ch.BL, Ch.BL, Ch.BL])}

def xDetab : Obj.one ⟶ Ch.L := x ≫ detab
def xEntab : Obj.one ⟶ Ch.L := x ≫ detab ≫ entab
def pEntab : Obj.one ⟶ Ch.L := p ≫ entab
def qEntab : Obj.one ⟶ Ch.L := q ≫ entab
def yEntab : Obj.one ⟶ Ch.L := y ≫ entab
/-- detab entab = 𝟙 on detab's outputs -/
def dRound : Ch.L ⟶ Ch.L := D ≫ entab ≫ detab
/-- `k` steps a column inside `Col`'s 0…24 only: 23 goes to 24, 24 to nothing (a literal 30 at `Col` is refused) -/
def kTop : Obj.one ⟶ Col := ({((), ((0, 23), Ch.a)), ((), ((0, 24), Ch.a))} : Obj.one ⟶ (Col × Col) × Ch) ≫ k

end Rel.Programs.Detab
