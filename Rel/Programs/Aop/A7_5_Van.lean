module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.Laws.AopA7_7_TakeWhile
public import Rel.Programs.Aop.A5_6_Perm

@[expose] public section

rel_module

/-! # Laws of freyd §7.5 (`AOP/A7_5_Van.lean`, the van-loading greedy algorithm), as Lean declarations

A segment is a list `[α]` and a schedule a list of segments `[[α]]`; `new` is B&dM p.185's `(wrap × 𝟙) cons`.

Not ported:
- RH_le_R (07-optimisation.typ:1942) and inter_le_RH (1952): with `R;H ≜ R ⊓ (R° ⇨ H)` (Mathlib's `himp`) each is one
  citation, `inf_le_left` and `inf_le_inf_left R le_himp`.
- RH_eq (1745), new_eq (1806), glue_eq (1811): syntactic identities of the definitions.
- RH_eq_strict (1749), R_eq (1687): need `length°` at `[[α]]`, which has no universe.
- partition_cata (1721): `partition` is a host function on `ConsList`.
- old_eq (1816), prog_le_greedy (2043), secure_bmax (1767), secure_prefix (1761), van_7_19..21
  (1961-1963; for 7.21 `old` over a `secure` parameter and its `R` half `oldR` are written), van_mono (1956), van_mono_new (1915), van_strict_old (2015), van_fusion_cond (1826), van_laws (2034),
  van_spec (1732): not yet written; `secure` reads the amounts as `Obj.long` under a `Num.U` premise (owner R), and
  van_7_21's calc needs point-free laws for `old` on a `cons°`-split schedule (it keeps `ℓ` and the head prefix).

Ported in the book's form with a premise:
- van_7_14 (1876) is `van714`, over `R = ℓ O ℓ°` and an `old` parameter, with `ℓ`, `u` entire: the closed form at
  `Obj.long` is false, since `length` has no image at `2^63`: `(a, xs) (𝟙 × R) (a, ys)` with `|ys| = 2^63 - 1` has the
  `new` image `[a] :: ys`, which no `R` reaches.
- van_7_18 (1920) is `van718`, `H` the book's with `head = at(0)`.
- run_glue (2057), run_new (2061), run_offers (2053), run_van (2050): `#eval` checks, no relation statement. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- B&dM p.185 `new = (wrap × 𝟙) cons`: open the segment `[a]` in front of the schedule. -/
def new : A × A.L.L ⟶ A.L.L := (Λ 𝟙 ≫ elems × 𝟙) ≫ cons

/-- companion §7.5.3 (7.14) (p.76), its first step: `new ≜ (τ × 𝟙)cons` and `(τ × 𝟙)(𝟙 × R) = τ × R`. -/
theorem newEqCons (R : A.L.L ⟶ A.L.L) : (𝟙 × R) ≫ new = (Λ 𝟙 ≫ elems × R) ≫ cons :=
  calc (𝟙 × R) ≫ new
    -- new ≜ (τ × 𝟙)cons; relator: (𝟙 × R)(τ × 𝟙) = τ × R
    _ = (Λ 𝟙 ≫ elems × R) ≫ cons := by
      rel_step [new] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 (Λ 𝟙 ≫ elems) R 𝟙)

/-- companion §7.5.3 (7.14) (p.76), its second step's reason `(𝟙 × R)cons ⊑ cons R`, stronger form: `R = ℓ O ℓ°` for
a map `ℓ` and an entire `O`-monotone `u` with `cons ℓ = π₂ ℓ u`; the book's case is `ℓ = length`, `u = succ`, `O = ≤`. -/
theorem consMonoR {C : Obj} (ℓ : A.L.L ⟶ C) (O u : C ⟶ C) (h1 : π₂ ≫ ℓ ≫ u ≤ cons ≫ ℓ)
    (h2 : cons ≫ ℓ ≤ π₂ ≫ ℓ ≫ u) (h3 : u° ≫ O ≫ u ≤ O) (h4 : dom u = 𝟙) (h5 : dom ℓ = 𝟙) (h6 : ℓ° ≫ ℓ ≤ 𝟙) :
    (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons ≤ cons ≫ ℓ ≫ O ≫ ℓ° :=
  calc (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons
    -- ℓ entire
    _ ≤ (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons ≫ ℓ ≫ ℓ° := by rel_step [] (idLeOfEntire h5)
    -- cons ℓ ⊑ π₂ ℓ u
    _ ≤ ((𝟙 × ℓ ≫ O ≫ ℓ°) ≫ π₂) ≫ ℓ ≫ u ≫ ℓ° := by rel_step [] h2
    -- (𝟙 × X)π₂ ⊑ π₂X
    _ ≤ (π₂ ≫ ℓ ≫ O ≫ ℓ°) ≫ ℓ ≫ u ≫ ℓ° := Core.Rel.comp_mono (prodCompSnd 𝟙 (ℓ ≫ O ≫ ℓ°)) le_rfl
    -- ℓ simple
    _ ≤ π₂ ≫ ℓ ≫ O ≫ u ≫ ℓ° := by rel_step [] h6
    -- u entire
    _ ≤ π₂ ≫ ℓ ≫ u ≫ u° ≫ O ≫ u ≫ ℓ° := by rel_step [] (Core.Rel.comp_mono (le_refl ℓ) (idLeOfEntire h4))
    -- u monotone on O
    _ ≤ π₂ ≫ ℓ ≫ u ≫ O ≫ ℓ° := by rel_step [] h3
    -- π₂ ℓ u ⊑ cons ℓ
    _ ≤ cons ≫ ℓ ≫ O ≫ ℓ° := by rel_step [] h1

/-- companion §7.5.3 (7.14) (p.76), B&dM p.186: `(𝟙 × R) new ⊑ (new ∪ old) R` — opening a segment of its own for the
    next item is no worse after a better schedule. `R = ℓ O ℓ°` as in `consMonoR` (the book's `ℓ = length`, `O = ≤`)
    and `old` a parameter, since the step only adds it by `⊔`. One step per reason: the definition of `new`
    (`newEqCons`), `×` a bifunctor, `cons` monotonic on `R` (`consMonoR`), the definition of `new`, `⊔` an upper
    bound. -/
theorem van714 {C : Obj} (old : A × A.L.L ⟶ A.L.L) (ℓ : A.L.L ⟶ C) (O u : C ⟶ C) (h1 : π₂ ≫ ℓ ≫ u ≤ cons ≫ ℓ)
    (h2 : cons ≫ ℓ ≤ π₂ ≫ ℓ ≫ u) (h3 : u° ≫ O ≫ u ≤ O) (h4 : dom u = 𝟙) (h5 : dom ℓ = 𝟙) (h6 : ℓ° ≫ ℓ ≤ 𝟙) :
    (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ new ≤ (new ⊔ old) ≫ ℓ ≫ O ≫ ℓ° :=
  calc (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ new = (Λ 𝟙 ≫ elems × ℓ ≫ O ≫ ℓ°) ≫ cons := by rel_step [] (newEqCons (ℓ ≫ O ≫ ℓ°))
    _ = (Λ 𝟙 ≫ elems × 𝟙) ≫ (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons := by
        rel_step [] (prodComp (A := A) (E := A.L.L) (Λ 𝟙 ≫ elems) 𝟙 𝟙 (ℓ ≫ O ≫ ℓ°))
    _ ≤ (Λ 𝟙 ≫ elems × 𝟙) ≫ cons ≫ ℓ ≫ O ≫ ℓ° := by rel_step [] (consMonoR ℓ O u h1 h2 h3 h4 h5 h6)
    _ = new ≫ ℓ ≫ O ≫ ℓ° := by rel_step [new] rfl
    _ ≤ (new ⊔ old) ≫ ℓ ≫ O ≫ ℓ° := by rel_step [] (le_sup_left (a := new) (b := old))

/-- B&dM p.186 `H ≜ head prefix° head° ∪ nil° nil`, `head` being `at(0)`: the first segment of the left schedule is
    a prefix of the right's, or both schedules are empty. -/
def H : A.L.L ⟶ A.L.L := «at» 0 ≫ «prefix»° ≫ («at» 0)° ⊔ (nil : Obj.one ⟶ A.L.L)° ≫ nil

/-- companion §7.5.3 (7.18) (p.77), B&dM p.187: `(𝟙 × ⊤) new ⊑ new H` — whatever the two schedules, both results open
    the segment `[a]`, so their first segments are equal and `H` holds. One step per reason: the definition of `new`
    (`newEqCons`), the head of a `cons` (`consLeAt`), `π₁` lax natural, `𝟙` entire, `cons at(0) = π₁`, `prefix`
    reflexive, `⊔` an upper bound. -/
theorem van718 : (𝟙 × (⊤ : A.L.L ⟶ A.L.L)) ≫ new ≤ new ≫ H :=
  calc (𝟙 × ⊤) ≫ new = (Λ 𝟙 ≫ elems × ⊤) ≫ cons := by rel_step [] (newEqCons (A := A) ⊤)
    _ ≤ (Λ 𝟙 ≫ elems × ⊤) ≫ π₁ ≫ («at» 0)° := by rel_step [] (consLeAt (A := A.L))
    _ ≤ π₁ ≫ (Λ 𝟙 ≫ elems) ≫ («at» 0)° := by rel_step [] (prodCompFst (A := A) (B := A.L) (C := A.L.L) (D := A.L.L) (Λ 𝟙 ≫ elems) ⊤)
    _ = (Λ 𝟙 ≫ elems × 𝟙) ≫ π₁ ≫ («at» 0)° := by rel_step [] (prodCompFstEntire (A := A) (B := A.L) (C := A.L.L) (D := A.L.L) (Λ 𝟙 ≫ elems) domId)
    _ = (Λ 𝟙 ≫ elems × 𝟙) ≫ cons ≫ «at» 0 ≫ («at» 0)° := by rel_step [] (consAt (A := A.L))
    _ ≤ (Λ 𝟙 ≫ elems × 𝟙) ≫ cons ≫ «at» 0 ≫ «prefix»° ≫ («at» 0)° := by rel_step [] (idLePrefix (A := A))
    _ ≤ new ≫ H := by rel_step [new, H]
        (le_sup_left (α := A.L.L ⟶ A.L.L) (a := «at» 0 ≫ «prefix»° ≫ («at» 0)°) (b := (nil (A := Obj.one))° ≫ nil))

/-- B&dM p.185 `old ≜ (𝟙 × cons°) assocl ((cons secure) × 𝟙) cons`, the coreflexive `secure` a parameter: glue the
    item onto the first segment where the longer segment stays secure. -/
def old (s : A.L ⟶ A.L) : A × A.L.L ⟶ A.L.L := (𝟙 × cons°) ≫ Perm.assocl ≫ ((cons ≫ s) × 𝟙) ≫ cons

/-- companion §7.5.3 (7.21), the head `old` leaves: `old ⊑ (𝟙 × at(0)) cons secure at(0)°` — the first segment of the
    result is the item before the old first segment, and it passed `secure`. -/
theorem oldHead (s : A.L ⟶ A.L) : old s ≤ (𝟙 × «at» 0) ≫ cons ≫ s ≫ («at» 0)° :=
  calc old s ≤ (𝟙 × cons°) ≫ Perm.assocl ≫ ((cons ≫ s) × 𝟙) ≫ π₁ ≫ («at» 0)° := by
        rel_step [old] (consLeAt (A := A.L))
    _ ≤ (𝟙 × cons°) ≫ Perm.assocl ≫ π₁ ≫ cons ≫ s ≫ («at» 0)° := by
        rel_step [] (prodCompFst (A := A × A.L) (B := A.L) (C := A.L.L) (D := A.L.L) (cons ≫ s) 𝟙)
    _ ≤ (𝟙 × cons°) ≫ (𝟙 × π₁) ≫ cons ≫ s ≫ («at» 0)° := by
        rel_step [Perm.assocl] (pairFstLe (A := A × A.L) (B := A.L.L) (C := A × (A.L × A.L.L))
          (pair π₁ (π₂ ≫ π₁)) (π₂ ≫ π₂))
    _ = (𝟙 × cons° ≫ π₁) ≫ cons ≫ s ≫ («at» 0)° := by
        rel_step [] (prodComp (A := A) (B := A) (E := A.L.L) (P := A.L × A.L.L) (C := A) (Q := A.L) 𝟙 𝟙 cons° π₁)
    _ = (𝟙 × cons° ≫ cons ≫ «at» 0) ≫ cons ≫ s ≫ («at» 0)° := by rel_step [] (consAt (A := A.L))
    _ ≤ (𝟙 × «at» 0) ≫ cons ≫ s ≫ («at» 0)° := by rel_step [] (consSimple (A := A.L))

/-- companion §7.5.3 (7.21), `old` keeps the length: `old ⊑ π₂ ℓ ℓ°` for an entire `ℓ` with `cons ℓ = π₂ ℓ u` (the
    book's `ℓ = length`, `u = succ`). -/
theorem oldLen {C : Obj} (s : A.L ⟶ A.L) (ℓ : A.L.L ⟶ C) (u : C ⟶ C) (h1 : π₂ ≫ ℓ ≫ u ≤ cons ≫ ℓ)
    (h2 : cons ≫ ℓ ≤ π₂ ≫ ℓ ≫ u) (h5 : dom ℓ = 𝟙) : old s ≤ π₂ ≫ ℓ ≫ ℓ° :=
  calc old s ≤ old s ≫ ℓ ≫ ℓ° := by rel_step [] (idLeOfEntire h5)
    _ ≤ (𝟙 × cons°) ≫ Perm.assocl ≫ ((cons ≫ s) × 𝟙) ≫ π₂ ≫ ℓ ≫ u ≫ ℓ° := by rel_step [old] h2
    _ ≤ (𝟙 × cons°) ≫ Perm.assocl ≫ π₂ ≫ ℓ ≫ u ≫ ℓ° := by
        rel_step [] (prodCompSnd (A := A × A.L) (B := A.L) (C := A.L.L) (D := A.L.L) (cons ≫ s) 𝟙)
    _ ≤ (𝟙 × cons°) ≫ π₂ ≫ π₂ ≫ ℓ ≫ u ≫ ℓ° := by
        rel_step [Perm.assocl] (pairSndLe (A := A × A.L) (B := A.L.L) (C := A × (A.L × A.L.L))
          (pair π₁ (π₂ ≫ π₁)) (π₂ ≫ π₂))
    _ ≤ π₂ ≫ cons° ≫ π₂ ≫ ℓ ≫ u ≫ ℓ° := by
        rel_step [] (prodCompSnd (A := A) (B := A) (C := A.L.L) (D := A.L × A.L.L) 𝟙 cons°)
    _ ≤ π₂ ≫ cons° ≫ cons ≫ ℓ ≫ ℓ° := by rel_step [] h1
    _ ≤ π₂ ≫ ℓ ≫ ℓ° := by rel_step [] (consSimple (A := A.L))

/-- companion §7.5.3 (7.21), its `R` half: `old° (𝟙 × R) old ⊑ R` for `R = ℓ O ℓ°` — `old` keeps `ℓ` (`oldLen`), so two
    results stand where the two schedules stood. -/
theorem oldR {C : Obj} (s : A.L ⟶ A.L) (ℓ : A.L.L ⟶ C) (O u : C ⟶ C) (h1 : π₂ ≫ ℓ ≫ u ≤ cons ≫ ℓ)
    (h2 : cons ≫ ℓ ≤ π₂ ≫ ℓ ≫ u) (h5 : dom ℓ = 𝟙) (h6 : ℓ° ≫ ℓ ≤ 𝟙) :
    (old s)° ≫ (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ old s ≤ ℓ ≫ O ≫ ℓ° :=
  calc (old s)° ≫ (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ old s ≤ (π₂ ≫ ℓ ≫ ℓ°)° ≫ (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ π₂ ≫ ℓ ≫ ℓ° := by
        rel_step [] (oldLen s ℓ u h1 h2 h5)
    _ ≤ ℓ ≫ ℓ° ≫ π₂° ≫ π₂ ≫ ℓ ≫ O ≫ ℓ° ≫ ℓ ≫ ℓ° := by
        rel_step [] (prodCompSnd (A := A) (B := A) (C := A.L.L) (D := A.L.L) 𝟙 (ℓ ≫ O ≫ ℓ°))
    _ ≤ ℓ ≫ ℓ° ≫ ℓ ≫ O ≫ ℓ° ≫ ℓ ≫ ℓ° := by rel_step [] (outrSimple (A := A) (B := A.L.L))
    _ ≤ ℓ ≫ O ≫ ℓ° ≫ ℓ ≫ ℓ° := by rel_step [] h6
    _ ≤ ℓ ≫ O ≫ ℓ° := by rel_step [] h6

end Rel.Programs.Aop