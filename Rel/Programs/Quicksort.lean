module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Lang.PreludeLeanDen
public import Rel.Lang.Laws.Tree
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.PreludeLeanDen
public meta import Rel.Lang.Laws.Tree

@[expose] public section

/-! # Quicksort

B&dM §6.6 "Quicksort" (p.154–156): the specification `perm ordered(≤)` of sorting by selection, derived through the
type `tree A ::= null | fork(tree A, A, tree A)` to `flatten ⦇nil, split°⦈°`, an unfold then a fold. The tree is
never built: the program is the least `X` with `X = c (𝟙 + X×𝟙×X) [nil, join]`, on arrays. -/

rel_module

namespace Rel.Programs.quicksort
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def x : Obj.one ⟶ N.L := {((), [3, 1, 2])}
/-- a repeated element -/
def y : Obj.one ⟶ N.L := {((), [2, 1, 2])}
def z : Obj.one ⟶ N.L := {((), [4, 3, 2, 1])}
/-- the empty array -/
def e : Obj.one ⟶ N.L := nil

/-- p.154 join(x,a,y) = x ⧺ [a] ⧺ y -/
def join {A : Obj} : (A.L × A) × A.L ⟶ A.L := (snoc × 𝟙) ≫ cat
/-- p.155 check'(R): (x,a,y) with b R a for every b in x and a R b for every b in y -/
def check' {A : Obj} (R : A ⟶ A) : (A.L × A) × A.L ⟶ (A.L × A) × A.L :=
  dom (π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ⊓ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor (R / ∋))
/-- p.155 split ⊆ check' join° perm -/
def split {A : Obj} (R : A ⟶ A) : A.L ⟶ (A.L × A) × A.L := perm ≫ join° ≫ check' R
/-- B&dM p.155 **`check'_perm`** (companion (6.6.3e), p.43): `check'(R) F = F check'(R)` with `F = (perm×𝟙)×perm`, permuting the
    parts keeps the pivot between them, as `b inlist x ⟺ b inlist perm(x)`: each `dom` conjunct commutes with `F` by the
    domain law (`permCorFst`, `permCorSnd`), so their meet does, and `F° = F` turns `⊑` into `=`. -/
theorem checkPerm {A : Obj} (R : A ⟶ A) : check' R ≫ ((perm × 𝟙) × perm) = ((perm × 𝟙) × perm) ≫ check' R :=
  calc check' R ≫ ((perm × 𝟙) × perm)
      = (dom ((π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ⊓ dom (⟨(π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ π₂, π₂⟩ ≫ cor (R / ∋))) ≫ ((perm × 𝟙) × perm) := by rel_step [check'] rfl
    _ = ((perm × 𝟙) × perm) ≫ (dom ((π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ⊓ dom (⟨(π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ π₂, π₂⟩ ≫ cor (R / ∋))) :=
      Core.Allegory.corefl_comp_eq_of_le (C := Core.RelObj) (inf_le_left.trans (domLeId _)) permTripleRecip
        (Core.Allegory.corefl_inf_comp_le (C := Core.RelObj) (domLeId _) (domLeId _) (Core.Allegory.dom_comp_le_comp_dom_of (C := Core.RelObj) (permCorFst R))
          (Core.Allegory.dom_comp_le_comp_dom_of (C := Core.RelObj) (permCorSnd R)))
    _ = ((perm × 𝟙) × perm) ≫ check' R := by rel_step [check'] rfl

/-- B&dM p.155 `base join = τ` (companion (6.6.3h), p.45): `[] ⧺ [a] ⧺ [] = [a]`, `base(a) = ([], a, [])` and `τ` the
    one-element array `Λ 𝟙 elems`; `nil` is the unit of `cat` on both sides. -/
theorem baseJoin {A : Obj} : (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ join = Λ 𝟙 ≫ elems :=
  calc (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ join = ⟨(⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ snoc, nil ≫ 𝟙⟩ ≫ cat := by
        rel_step [join] (Core.Rel.rpair_rprodMap (pair (nil (A := A) (B := A)) 𝟙) (nil (A := A) (B := A)) snoc 𝟙)
    _ = (⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ snoc := by rel_step [] (catNilR (pair (nil (A := A) (B := A)) 𝟙 ≫ snoc))
    _ = ⟨nil ≫ 𝟙, 𝟙 ≫ Λ 𝟙 ≫ elems⟩ ≫ cat := by
        rel_step [snoc] (Core.Rel.rpair_rprodMap (nil (A := A) (B := A)) 𝟙 𝟙 (Λ 𝟙 ≫ elems))
    _ = Λ 𝟙 ≫ elems := by rel_step [] (catNilL (X := A) (Λ 𝟙 ≫ elems))

/-- `base` lies in the domain of `join`: `[] ⧺ [a] ⧺ []` is defined. -/
theorem baseJoinEntire {A : Obj} : dom ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ join) = 𝟙 :=
  calc dom ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ join) = dom (Λ (𝟙 : A ⟶ A) ≫ elems) := by rel_step [] (baseJoin (A := A))
    _ = 𝟙 := tauEntire

/-- B&dM p.155 **`split_base`**, the first fusion condition (companion (6.6.3h), p.45): `base ⊑ τ perm join° check'(R)`
    with `base(a) = ([], a, [])` and `τ = Λ 𝟙 elems`: `check'` holds on the empty parts (`baseCorFst`, `baseCorSnd`
    through `Core.Rel.le_comp_dom`), `join` is entire on `base`, `[] ⧺ [a] ⧺ [] = [a]` (`baseJoin`), and `𝟙 ⊑ perm`. -/
theorem splitBase {A : Obj} (R : A ⟶ A) : (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≤ (Λ 𝟙 ≫ elems) ≫ perm ≫ join° ≫ check' R :=
  calc (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≤ (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ dom (π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ⊓ (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor (R / ∋)) :=
        le_inf (Core.Allegory.le_comp_dom (C := Core.RelObj) _ baseSimple (baseCorFst R°)) (Core.Allegory.le_comp_dom (C := Core.RelObj) _ baseSimple (baseCorSnd R))
    _ = (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ check' R := by
        rel_step [check'] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (baseSimple (A := A)) (dom (π₁ ≫ pair π₂ π₁ ≫ cor (R° / ∋)))
          (dom (pair (π₁ ≫ π₂) π₂ ≫ cor (R / ∋))))
    _ ≤ ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ dom join) ≫ check' R := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.le_comp_dom (C := Core.RelObj) join (baseSimple (A := A)) (baseJoinEntire (A := A)))
    _ ≤ ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ join ≫ join°) ≫ check' R := by
        rel_step [dom] (inf_le_right (a := 𝟙) (b := join (A := A) ≫ (join (A := A))°))
    _ = (Λ 𝟙 ≫ elems) ≫ join° ≫ check' R := by rel_step [] (baseJoin (A := A))
    _ ≤ (Λ 𝟙 ≫ elems) ≫ perm ≫ join° ≫ check' R := by rel_step [] (idLePerm (A := A))

/-- B&dM p.155, the fold's prefixed-point condition behind `split_cata` (companion (6.6.3g), p.45, step 2's reason):
    `bs ⊑ τ perm join° check'(R)` and `(𝟙 × perm join° check'(R)) st ⊑ cons perm join° check'(R)` make
    `embed° perm join° check'(R)` a prefixed point of `⦇[bs, st]⦈`, `embed° = toList`. -/
theorem splitFold {A : Obj} (R : A ⟶ A) {bs : A ⟶ ((A.L × A) × A.L)} {st : A × ((A.L × A) × A.L) ⟶ ((A.L × A) × A.L)}
    (hb : bs ≤ (Λ 𝟙 ≫ elems) ≫ perm ≫ join° ≫ check' R) (hs : (𝟙 × (perm ≫ join° ≫ check' R)) ≫ st ≤ cons ≫ perm ≫ join° ≫ check' R) :
    [inl, (𝟙 × (toList ≫ perm ≫ join° ≫ check' R)) ≫ inr] ≫ [bs, st] ≤ Row.α ≫ toList ≫ perm ≫ join° ≫ check' R :=
  calc [inl, (𝟙 × (toList ≫ perm ≫ join° ≫ check' R)) ≫ inr] ≫ [bs, st]
      = [inl ≫ [bs, st], ((𝟙 × (toList ≫ perm ≫ join° ≫ check' R)) ≫ inr) ≫ [bs, st]] := by rel_step [] (Core.Rel.junc_comp inl ((𝟙 × (toList ≫ perm ≫ join° ≫ check' R)) ≫ inr) [bs, st])
    _ = [bs, ((𝟙 × (toList ≫ perm ≫ join° ≫ check' R)) ≫ inr) ≫ [bs, st]] := by rel_step [] (Core.Rel.inl_junc bs st)
    _ = [bs, (𝟙 × (toList ≫ perm ≫ join° ≫ check' R)) ≫ st] := by rel_step [] (Core.Rel.inr_junc bs st)
    _ = [bs, (𝟙 × toList) ≫ (𝟙 × (perm ≫ join° ≫ check' R)) ≫ st] := by
        rel_step [] (prodComp (A := A) (B := A) (C := A) (E := A.L⁺) (P := A.L) 𝟙 𝟙 toList (perm ≫ join° ≫ check' R))
    _ ≤ [(Λ 𝟙 ≫ elems) ≫ perm ≫ join° ≫ check' R, (𝟙 × toList) ≫ (𝟙 × (perm ≫ join° ≫ check' R)) ≫ st] := by rel_step [] hb
    _ ≤ [(Λ 𝟙 ≫ elems) ≫ perm ≫ join° ≫ check' R, (𝟙 × toList) ≫ cons ≫ perm ≫ join° ≫ check' R] := by rel_step [] hs
    _ = [Λ 𝟙 ≫ elems, (𝟙 × toList) ≫ cons] ≫ perm ≫ join° ≫ check' R := by rel_step [] (Core.Rel.junc_comp (Λ 𝟙 ≫ elems) ((𝟙 × toList) ≫ cons) (perm ≫ join° ≫ check' R))
    _ = Row.α ≫ toList ≫ perm ≫ join° ≫ check' R := by rel_step [] (alBridge (A := A))

/-- B&dM p.155 **`split_cata`** (companion (6.6.3g), p.45), on the book's cons form of `L⁺`: `embed ⦇[bs, st]⦈ ⊑
    perm join° check'(R)` under the two fusion conditions, `embed = toNonEmpty`: the fold is below `embed° perm join°
    check'(R)` as `splitFold` makes it a prefixed point (lax fusion into `⦇α⦈ = 𝟙`), and `embed embed° ⊑ 𝟙`. -/
theorem splitCata {A : Obj} (R : A ⟶ A) {bs : A ⟶ ((A.L × A) × A.L)} {st : A × ((A.L × A) × A.L) ⟶ ((A.L × A) × A.L)}
    (hb : bs ≤ (Λ 𝟙 ≫ elems) ≫ perm ≫ join° ≫ check' R) (hs : (𝟙 × (perm ≫ join° ≫ check' R)) ≫ st ≤ cons ≫ perm ≫ join° ≫ check' R) :
    toNonEmpty ≫ ⦇[bs, st]⦈ ≤ perm ≫ join° ≫ check' R :=
  calc toNonEmpty ≫ ⦇[bs, st]⦈ ≤ toNonEmpty ≫ ⦇Row.α⦈ ≫ toList ≫ perm ≫ join° ≫ check' R := by
        rel_step [] (foldLax [bs, st] Row.α (toList ≫ perm ≫ join° ≫ check' R) (splitFold R hb hs))
    _ = toNonEmpty ≫ toList ≫ perm ≫ join° ≫ check' R := by rel_step [] (foldReflect (A := A))
    _ = dom («at» 0) ≫ perm ≫ join° ≫ check' R := by rel_step [] (toNonEmptyToList (A := A))
    _ ≤ perm ≫ join° ≫ check' R := by rel_step [] (domLeId (B := A) («at» 0))

/-- B&dM p.155 `step` (companion (6.6.3i), p.45): `aRb` puts `a` in front of `x`, `bRa` puts it in front of `y`;
    two positive guards `dom (⟨b, a⟩ cor R°)` and `dom (⟨b, a⟩ cor R)`, so no `connected` premise. -/
def step {A : Obj} (R : A ⟶ A) : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L :=
  dom ((⟨π₂ ≫ π₁ ≫ π₂, π₁⟩ : A × (A.L × A) × A.L ⟶ A × A) ≫ cor R°) ≫ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ⊔ dom ((⟨π₂ ≫ π₁ ≫ π₂, π₁⟩ : A × (A.L × A) × A.L ⟶ A × A) ≫ cor R) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L)

/-- B&dM p.155 **`split_step`** (companion (6.6.3i), p.45): `(𝟙 × perm join° check'(R)) step ⊑ cons perm join° check'(R)`,
    the second fusion condition: the guard keeps `check'` (`consCheckFst`, `consCheckSnd`), `join` turns `step` into
    `cons` up to a permutation (`consJoinRecip`, `consJoinRecipPerm`), and `perm` passes `cons` (`consPerm`, `permTrans`). -/
theorem splitStep {A : Obj} (R : A ⟶ A) : ((𝟙 : A ⟶ A) × (perm ≫ join° ≫ check' R)) ≫ step R ≤ cons ≫ perm ≫ join° ≫ check' R :=
  calc ((𝟙 : A ⟶ A) × (perm ≫ join° ≫ check' R)) ≫ step R = ((𝟙 : A ⟶ A) × perm) ≫ ((𝟙 : A ⟶ A) × (join° ≫ check' R)) ≫ step R := by
        rel_step [] (prodComp (A := A) (B := A) (C := A) 𝟙 𝟙 perm (join° ≫ check' R))
    _ = ((𝟙 : A ⟶ A) × perm) ≫ ((𝟙 : A ⟶ A) × join°) ≫ ((𝟙 : A ⟶ A) × check' R) ≫ step R := by
        rel_step [] (prodComp (A := A) (B := A) (C := A) 𝟙 𝟙 join° (check' R))
    _ = ((𝟙 : A ⟶ A) × perm) ≫ ((𝟙 : A ⟶ A) × join°) ≫ (((𝟙 : A ⟶ A) × check' R) ≫ dom ((⟨π₂ ≫ π₁ ≫ π₂, π₁⟩ : A × (A.L × A) × A.L ⟶ A × A) ≫ cor R°) ≫ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ⊔ ((𝟙 : A ⟶ A) × check' R) ≫ dom ((⟨π₂ ≫ π₁ ≫ π₂, π₁⟩ : A × (A.L × A) × A.L ⟶ A × A) ≫ cor R) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L)) := by
        rel_step [step] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (prod 𝟙 (check' R)) (dom (pair (π₂ ≫ π₁ ≫ π₂) (π₁) ≫ cor R°) ≫ pair (pair (pair (π₁) (π₂ ≫ π₁ ≫ π₁) ≫ cons) (π₂ ≫ π₁ ≫ π₂)) (π₂ ≫ π₂)) (dom (pair (π₂ ≫ π₁ ≫ π₂) (π₁) ≫ cor R) ≫ pair (pair (π₂ ≫ π₁ ≫ π₁) (π₂ ≫ π₁ ≫ π₂)) (pair (π₁) (π₂ ≫ π₂) ≫ cons)))
    _ ≤ ((𝟙 : A ⟶ A) × perm) ≫ ((𝟙 : A ⟶ A) × join°) ≫ ((⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ check' R ⊔ ((𝟙 : A ⟶ A) × check' R) ≫ dom ((⟨π₂ ≫ π₁ ≫ π₂, π₁⟩ : A × (A.L × A) × A.L ⟶ A × A) ≫ cor R) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L)) := by
        rel_step [check'] (consCheckFst R° R)
    _ ≤ ((𝟙 : A ⟶ A) × perm) ≫ ((𝟙 : A ⟶ A) × join°) ≫ ((⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ check' R ⊔ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ check' R) := by rel_step [check'] (consCheckSnd R° R)
    _ = ((𝟙 : A ⟶ A) × perm) ≫ (((𝟙 : A ⟶ A) × join°) ≫ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ check' R ⊔ ((𝟙 : A ⟶ A) × join°) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ check' R) := by
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (prod 𝟙 join°) (pair (pair (pair (π₁) (π₂ ≫ π₁ ≫ π₁) ≫ cons) (π₂ ≫ π₁ ≫ π₂)) (π₂ ≫ π₂) ≫ check' R) (pair (pair (π₂ ≫ π₁ ≫ π₁) (π₂ ≫ π₁ ≫ π₂)) (pair (π₁) (π₂ ≫ π₂) ≫ cons) ≫ check' R))
    _ ≤ ((𝟙 : A ⟶ A) × perm) ≫ (cons ≫ join° ≫ check' R ⊔ ((𝟙 : A ⟶ A) × join°) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ check' R) := by rel_step [join] (consJoinRecip (A := A))
    _ ≤ ((𝟙 : A ⟶ A) × perm) ≫ (cons ≫ join° ≫ check' R ⊔ cons ≫ perm ≫ join° ≫ check' R) := by rel_step [join] (consJoinRecipPerm (A := A))
    _ ≤ ((𝟙 : A ⟶ A) × perm) ≫ (cons ≫ perm ≫ join° ≫ check' R ⊔ cons ≫ perm ≫ join° ≫ check' R) := by rel_step [] (idLePerm (A := A))
    _ = ((𝟙 : A ⟶ A) × perm) ≫ cons ≫ perm ≫ join° ≫ check' R := by rel_step [] (sup_idem (cons ≫ perm ≫ join° ≫ check' R))
    _ ≤ cons ≫ perm ≫ perm ≫ join° ≫ check' R := by rel_step [] (consPerm (A := A))
    _ = cons ≫ perm ≫ join° ≫ check' R := by rel_step [] (permTrans (A := A))


/-- B&dM p.154 `flatten = ⦇[nil, join]⦈` lists a node tree in order. -/
def flatten {A : Obj} : A.nodeTree ⟶ A.L := foldNode [nil, join]

/-- B&dM p.155 **`qsort_rec`** (companion `qsort-rec`, 06-recursive.typ:457, p.157): `X = ⦇[nil, split°]⦈° flatten` solves
    `X = nil nil° ∪ join (X×𝟙×X) split`, for any `split`: the hylomorphism's fixed point (`foldNodeHylo`), the
    sum map passes into the `fork` branch of `[nil, join]` (`sumMap_junc`), and a converse junction against a junction is
    the union of the branches (`junc_recip_junc`). -/
theorem qsortRec {A : Obj} (sp : A.L ⟶ (A.L × A) × A.L) :
    (foldNode [nil, sp°])° ≫ flatten = (nil : Obj.one ⟶ A.L)° ≫ nil ⊔ sp ≫ (((foldNode [nil, sp°])° ≫ flatten × 𝟙) × (foldNode [nil, sp°])° ≫ flatten) ≫ join :=
  calc (foldNode [nil, sp°])° ≫ flatten
      = [nil, sp°]° ≫ [inl, (((foldNode [nil, sp°])° ≫ flatten × 𝟙) × (foldNode [nil, sp°])° ≫ flatten) ≫ inr] ≫ [nil, join] := by
        rel_step [flatten] (foldNodeHylo (junc (nil (A := Obj.one) (B := A)) sp°) (junc (nil (A := Obj.one) (B := A)) (join (A := A))))
    _ = [nil, sp°]° ≫ [nil, (((foldNode [nil, sp°])° ≫ flatten × 𝟙) × (foldNode [nil, sp°])° ≫ flatten) ≫ join] := by
        rel_step [] (Core.Rel.sumMap_junc 𝟙 (((foldNode [nil, sp°])° ≫ flatten × 𝟙) × (foldNode [nil, sp°])° ≫ flatten) (nil (A := Obj.one) (B := A)) (join (A := A)))
    _ = (nil : Obj.one ⟶ A.L)° ≫ nil ⊔ sp ≫ (((foldNode [nil, sp°])° ≫ flatten × 𝟙) × (foldNode [nil, sp°])° ≫ flatten) ≫ join := by
        rel_step [] (Core.Rel.junc_recip_junc (nil (A := Obj.one) (B := A)) sp° (nil (A := Obj.one) (B := A)) ((((foldNode [nil, sp°])° ≫ flatten × 𝟙) × (foldNode [nil, sp°])° ≫ flatten) ≫ join))

/-- The coalgebra sends [] to the leaf and a non-empty array to (smaller ones, pivot, the rest). -/
def c : N.L ⟶ Obj.one + ((N.L × N) × N.L) := ran (nil : Obj.one ⟶ N.L) ≫ ⊤ ≫ inl ⊔ split (leq (𝟙 : N ⟶ N)) ≫ inr
/-- p.155 X = (nil nil°) ∪ (join (X×id×X) split°): the hylomorphism of `c` and `[nil, join]`, each round on the
arrays `D` (`μ`'s body is read whole, so it needs the set it runs on) -/
def sort' (D : N.L ⟶ N.L) : N.L ⟶ N.L :=
  Core.Rel.mu fun X => D ≫ c ≫ (inl° ≫ inl ⊔ inr° ≫ ⟨π₁ ≫ ⟨π₁ ≫ X, π₂⟩, π₂ ≫ X⟩ ≫ inr) ≫ (inl° ≫ nil ⊔ inr° ≫ join)

/-- The arrays sorted in the check: every rearrangement of an input. -/
def C : N.L ⟶ N.L := ran ((x ⊔ y ⊔ z ⊔ e) ≫ perm)
/-- The arrays `sort'` meets: every rearrangement of a part of an input. -/
def D : N.L ⟶ N.L := ran ((x ⊔ y ⊔ z ⊔ e) ≫ subseq ≫ perm)

def xs : Obj.one ⟶ N.L := x ≫ sort' D
def ys : Obj.one ⟶ N.L := y ≫ sort' D
def zs : Obj.one ⟶ N.L := z ≫ sort' D
def es : Obj.one ⟶ N.L := e ≫ sort' D
/-- p.154 `C sort' = C perm ordered(≤)`, read on `C`'s arrays: each with its image -/
def graphSort : Obj.one ⟶ N.L × N.L := (x ⊔ y ⊔ z ⊔ e) ≫ perm ≫ ⟨𝟙, sort' D⟩
def graphSpec : Obj.one ⟶ N.L × N.L := (x ⊔ y ⊔ z ⊔ e) ≫ perm ≫ ⟨𝟙, perm ≫ ordered (leq 𝟙)⟩

-- the den simp set closes neither the list append nor the left division these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.quicksort.e.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.quicksort.join.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.quicksort.check'.den`: simp leaves the run term's side with [Rel.Obj.arr, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.quicksort.split.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.flatten.den`: its type is not the run term's
---
warning: #rel_compile: no `Rel.Programs.quicksort.c.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.sort'.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.C.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.quicksort.D.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.quicksort.xs.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.ys.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.zs.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.es.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.graphSort.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.quicksort.graphSpec.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff] -/
#guard_msgs in
#rel_compile prog

#guard prog.xs.map Tab.toList == .ok [((), [1, 2, 3])]
#guard prog.ys.map Tab.toList == .ok [((), [1, 2, 2])]
#guard prog.zs.map Tab.toList == .ok [((), [1, 2, 3, 4])]
#guard prog.es.map Tab.toList == .ok [((), [])]
#guard prog.graphSort.map Tab.toList == prog.graphSpec.map Tab.toList

end Rel.Programs.quicksort

