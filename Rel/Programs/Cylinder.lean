module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Programs.ListFixCalc

@[expose] public section

rel_module

/-! # The cylinder of B&dM p.182 (`rel_program cylinder`), as Lean declarations

A path down a cylinder of rows: `moves` the three next squares of a row (rotated up, kept, rotated down), `trans` the
rows' moves laid side by side, `gen` every path one row longer, `genFold` every path, `Q R` the greedy step that
keeps only an `R`-cheapest continuation per square, `qFold R` the greedy fold. `cylLaws` is B&dM p.182: the cheapest
of the greedy paths is a cheapest of all paths.

Generalised over any `R : A.L ⟶ A.L` (the old program fixed `R = sum ≤ sum°` on `N = 0…40`), which is the stronger
theorem; the old value tests (`row`, `x`, `y`, `c`, `w`) are dropped because `#rel_compile` cannot compile `est`,
`fold1`, `concat` or `cat`, so no `#guard` can run them. The row laws are Prog laws: `estConcat`, `cons713`,
`tauEstPt`, `fold1Fmap`, `fold1Lax`, `zipLax` (the old `zipLax` is its `S := 𝟙` case); `prodComp` is
`Core.BiRelator.prod.map_comp`; `transW'` `transS'` are the two premises of `fold1Lax` inside `transNat`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.ListFix

namespace Rel.Programs.Cylinder

variable {A B : Obj}

/-- the three next squares of a row: rotated up, kept, rotated down -/
def moves : A.L ⟶ A.L.L := ⟨up, ⟨𝟙, down ≫ Λ 𝟙 ≫ elems⟩ ≫ cons⟩ ≫ cons

/-- `(a, bs) ↦ [(a, b) | b ∈ bs]` -/
def cp : A × B.L ⟶ (A × B).L := Λ (𝟙 × ∋) ≫ elems

/-- the rows' lists laid side by side: the `i`-th list of the result holds the `i`-th member of each row -/
def trans : A.L.L ⟶ A.L.L := fold1 (L (Λ 𝟙 ≫ elems)) (zip ≫ L cons)

/-- every path one row longer: each square of the new row in front of each path ending next to it -/
def gen : A.L × A.L.L.L ⟶ A.L.L.L := (𝟙 × (moves ≫ trans ≫ L concat)) ≫ zip ≫ L (cp ≫ L cons)

/-- every path down the rows, grouped by its first square -/
def genFold : A.L.L ⟶ A.L.L.L := fold1 (L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙 ≫ elems)) gen

/-- every path down the rows -/
def paths : A.L.L ⟶ A.L.L := genFold ≫ concat

/-- the greedy step: each square of the new row in front of an `R`-cheapest path ending next to it -/
def Q (R : A.L ⟶ A.L) : A.L × A.L.L ⟶ A.L.L := (𝟙 × (moves ≫ trans ≫ L (setify ≫ est R))) ≫ zip ≫ L cons

/-- the greedy fold: one path per square -/
def qFold (R : A.L ⟶ A.L) : A.L.L ⟶ A.L.L := fold1 (L (Λ 𝟙 ≫ elems)) (Q R)

/-- `moves` is lax natural: `L(S) moves ⊑ moves L(L(S))`. -/
theorem movesLax (S : A ⟶ B) : L S ≫ moves ≤ moves ≫ L (L S) :=
  calc L S ≫ moves = (L S ≫ ⟨up, ⟨𝟙, down ≫ Λ 𝟙 ≫ elems⟩ ≫ cons⟩) ≫ cons := by rel_step [moves] rfl
    _ ≤ ⟨L S ≫ up, L S ≫ ⟨𝟙, down ≫ Λ 𝟙 ≫ elems⟩ ≫ cons⟩ ≫ cons := Core.Rel.comp_mono (compPairLe _ _ _) le_rfl
    _ = ⟨L S ≫ up, (L S ≫ ⟨𝟙, down ≫ Λ 𝟙 ≫ elems⟩) ≫ cons⟩ ≫ cons := by rel_step [] rfl
    _ ≤ ⟨L S ≫ up, ⟨L S ≫ 𝟙, L S ≫ down ≫ Λ 𝟙 ≫ elems⟩ ≫ cons⟩ ≫ cons :=
      Core.Rel.comp_mono (Core.Rel.rpair_mono le_rfl (Core.Rel.comp_mono (compPairLe _ _ _) le_rfl)) le_rfl
    _ = ⟨L S ≫ up, ⟨𝟙 ≫ L S, (L S ≫ down) ≫ Λ 𝟙 ≫ elems⟩ ≫ cons⟩ ≫ cons := by rel_step [] rfl
    _ ≤ ⟨up ≫ L S, ⟨𝟙 ≫ L S, (down ≫ L S) ≫ Λ 𝟙 ≫ elems⟩ ≫ cons⟩ ≫ cons :=
      Core.Rel.comp_mono (Core.Rel.rpair_mono (upLax S)
        (Core.Rel.comp_mono (Core.Rel.rpair_mono le_rfl (Core.Rel.comp_mono (downLax S) le_rfl)) le_rfl)) le_rfl
    _ = ⟨up ≫ L S, ⟨𝟙 ≫ L S, down ≫ (Λ 𝟙 ≫ elems) ≫ L (L S)⟩ ≫ cons⟩ ≫ cons := by rel_step [] (tauNat (L S))
    _ = ⟨up ≫ L S, ⟨𝟙, down ≫ Λ 𝟙 ≫ elems⟩ ≫ (L S × L (L S)) ≫ cons⟩ ≫ cons := by
      rel_step [] (Core.Rel.rpair_rprodMap 𝟙 (down ≫ Λ 𝟙 ≫ elems) (L S) (L (L S)))
    _ = ⟨up ≫ L S, (⟨𝟙, down ≫ Λ 𝟙 ≫ elems⟩ ≫ cons) ≫ L (L S)⟩ ≫ cons := by rel_step [] (consNat (L S))
    _ = ⟨up, ⟨𝟙, down ≫ Λ 𝟙 ≫ elems⟩ ≫ cons⟩ ≫ (L S × L (L S)) ≫ cons := by
      rel_step [] (Core.Rel.rpair_rprodMap up (pair 𝟙 (down ≫ Λ 𝟙 ≫ elems) ≫ cons) (L S) (L (L S)))
    _ = moves ≫ L (L S) := by rel_step [moves] (consNat (L S))

/-- the seed premise of `transNat`: `L(S) L(τ elems) = L(τ elems) L(L(S))` (the old `transW'`) -/
theorem transW (S : A ⟶ B) : L S ≫ L (Λ 𝟙 ≫ elems) = L (Λ 𝟙 ≫ elems) ≫ L (L S) :=
  calc L S ≫ L (Λ 𝟙 ≫ elems) = L (S ≫ Λ 𝟙 ≫ elems) := by rel_step [L] (Core.listRelator.map_comp S (Λ 𝟙 ≫ elems))
    _ = L ((Λ 𝟙 ≫ elems) ≫ L S) := by rel_step [] (tauNat S)
    _ = L (Λ 𝟙 ≫ elems) ≫ L (L S) := by rel_step [L] (Core.listRelator.map_comp (Λ 𝟙 ≫ elems) (L S))

/-- the step premise of `transNat`: `(𝟙×L(L(S))) (L(S)×𝟙) zip L(cons) ⊑ zip L(cons) L(L(S))` (the old `transS'`) -/
theorem transS (S : A ⟶ B) : (𝟙 × L (L S)) ≫ (L S × 𝟙) ≫ zip ≫ L cons ≤ (zip ≫ L cons) ≫ L (L S) :=
  calc (𝟙 × L (L S)) ≫ (L S × 𝟙) ≫ zip ≫ L cons = (L S × L (L S)) ≫ zip ≫ L cons := by rel_step [] (Core.BiRelator.prod.map_comp (α := A.L.El) 𝟙 (L S) (L (L S)) 𝟙)
    _ = ((L S × L (L S)) ≫ zip) ≫ L cons := by rel_step [] rfl
    _ ≤ (zip ≫ L (S × L S)) ≫ L cons := Core.Rel.comp_mono (zipLax S (L S)) le_rfl
    _ = zip ≫ L ((S × L S) ≫ cons) := by rel_step [L] (Core.listRelator.map_comp (S × L S) cons)
    _ = zip ≫ L (cons ≫ L S) := by rel_step [] (consNat S)
    _ = (zip ≫ L cons) ≫ L (L S) := by rel_step [L] (Core.listRelator.map_comp cons (L S))

/-- `trans` is lax natural: `L(L(S)) trans ⊑ trans L(L(S))`, by `fold1Lax` after `fold1Fmap`. -/
theorem transNat (S : A ⟶ B) : L (L S) ≫ trans ≤ trans ≫ L (L S) :=
  calc L (L S) ≫ trans = L (L S) ≫ ⦇inl, ((𝟙 × inl°) ≫ π₁ ≫ L (Λ 𝟙 ≫ elems) ⊔ (𝟙 × inr°) ≫ zip ≫ L cons) ≫ inr⦈ʳ ≫ inr° := by rel_step [trans, fold1] rfl
    _ = ⦇inl, ((𝟙 × inl°) ≫ π₁ ≫ L S ≫ L (Λ 𝟙 ≫ elems) ⊔ (𝟙 × inr°) ≫ (L S × 𝟙) ≫ zip ≫ L cons) ≫ inr⦈ʳ ≫ inr° := by
      rel_step [] (fold1Fmap (L S) (L (Λ 𝟙 ≫ elems)) (zip ≫ L cons))
    _ ≤ (⦇inl, ((𝟙 × inl°) ≫ π₁ ≫ L (Λ 𝟙 ≫ elems) ⊔ (𝟙 × inr°) ≫ zip ≫ L cons) ≫ inr⦈ʳ ≫ inr°) ≫ L (L S) :=
      fold1Lax (le_of_eq (transW S)) (transS S)
    _ = trans ≫ L (L S) := by rel_step [trans, fold1] rfl

/-- the seed premise of `qfoldLe`: `tauEstPt` under `L` (the old `tauEst`) -/
theorem tauEst (R : A.L ⟶ A.L) : L (Λ 𝟙 ≫ elems) ≤ L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙 ≫ elems) ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) :=
  calc L (Λ 𝟙 ≫ elems) ≤ L ((Λ 𝟙 ≫ elems) ≫ (Λ 𝟙 ≫ elems) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) := Core.listRelator.map_mono (tauEstPt R)
    _ = L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙 ≫ elems) ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by
      rel_step [L] (Core.listRelator.map_comp ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙 ≫ elems) (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))

/-- B&dM p.183 (7.13) fused: the greedy step after the cheapest of each candidate list is beaten by the cheapest of
    every path one row longer, for `R` transitive with `(𝟙×R) ⊑ cons R cons°`. -/
theorem fusion (R : A.L ⟶ A.L) (h1 : prod (𝟙 : A ⟶ A) R ≤ cons ≫ R ≫ cons°) (h2 : R ≫ R ≤ R) :
    (𝟙 × L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ Q R ≤ gen ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) :=
  calc (𝟙 × L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ Q R = (𝟙 × L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ (𝟙 × (moves ≫ trans ≫ L (setify ≫ est R))) ≫ zip ≫ L cons := by
        rel_step [Q] rfl
    _ = (𝟙 × L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ (𝟙 × (moves ≫ trans ≫ L (Row.est (dom (π₁ ≫ R ⊓ π₂))))) ≫ zip ≫ L cons := by
        rel_step [] (estList R)
    _ = (𝟙 × L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ (𝟙 × (moves ≫ trans ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ zip ≫ L cons := by rel_step [] (Row.est_cor R)
    _ = (𝟙 × ((L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) ≫ moves) ≫ trans ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ zip ≫ L cons := by
      rel_step [] (Core.BiRelator.prod.map_comp (α := A.L.El) 𝟙 𝟙 (L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) (moves ≫ trans ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))
    _ ≤ (𝟙 × ((moves ≫ L (L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ trans ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ zip ≫ L cons :=
      Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl (Core.Rel.comp_mono (movesLax (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) le_rfl)) le_rfl
    _ = (𝟙 × (moves ≫ (L (L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ trans) ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ zip ≫ L cons := by rel_step [] rfl
    _ ≤ (𝟙 × (moves ≫ (trans ≫ L (L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ zip ≫ L cons :=
      Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl
        (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (transNat (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) le_rfl))) le_rfl
    _ = (𝟙 × (moves ≫ trans ≫ L (L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ zip ≫ L cons := by
      rel_step [L] (Core.listRelator.map_comp (L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))
    _ ≤ (𝟙 × (moves ≫ trans ≫ L (concat ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))) ≫ zip ≫ L cons :=
      Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl
        (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.listRelator.map_mono (estConcat h2))))) le_rfl
    _ = (𝟙 × (moves ≫ trans ≫ L concat ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ zip ≫ L cons := by
      rel_step [L] (Core.listRelator.map_comp concat (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))
    _ = (𝟙 × (moves ≫ trans ≫ L concat)) ≫ (𝟙 × L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ zip ≫ L cons := by
      rel_step [] (Core.BiRelator.prod.map_comp (α := A.L.El) 𝟙 𝟙 (moves ≫ trans ≫ L concat) (L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)))
    _ = (𝟙 × (moves ≫ trans ≫ L concat)) ≫ ((L 𝟙 × L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ zip) ≫ L cons := by
      rel_step [L] (Core.listRelator.map_id A.El)
    _ ≤ (𝟙 × (moves ≫ trans ≫ L concat)) ≫ (zip ≫ L (𝟙 × (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))) ≫ L cons :=
      Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (zipLax 𝟙 (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) le_rfl)
    _ = (𝟙 × (moves ≫ trans ≫ L concat)) ≫ zip ≫ L ((𝟙 × (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ cons) := by
      rel_step [L] (Core.listRelator.map_comp (𝟙 × (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) cons)
    _ ≤ (𝟙 × (moves ≫ trans ≫ L concat)) ≫ zip ≫ L (Λ (𝟙 × ∋) ≫ elems ≫ L cons ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) :=
      Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.listRelator.map_mono (cons713 h1)))
    _ = (𝟙 × (moves ≫ trans ≫ L concat)) ≫ zip ≫ L (cp ≫ L cons) ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by
      rel_step [L, cp] (Core.listRelator.map_comp (cp ≫ L cons) (∋ ⊓ ((R ⊔ 𝟙) / ∋)°))
    _ = gen ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [gen] rfl

/-- B&dM p.182 `Qfold_le_genFold`: the greedy paths are among the generated, each the cheapest of its square. -/
theorem qfoldLe (R : A.L ⟶ A.L) (h1 : prod (𝟙 : A ⟶ A) R ≤ cons ≫ R ≫ cons°) (h2 : R ≫ R ≤ R) :
    qFold R ≤ genFold ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) :=
  calc qFold R = ⦇inl, ((𝟙 × inl°) ≫ π₁ ≫ L (Λ 𝟙 ≫ elems) ⊔ (𝟙 × inr°) ≫ Q R) ≫ inr⦈ʳ ≫ inr° := by rel_step [qFold, fold1] rfl
    _ ≤ (⦇inl, ((𝟙 × inl°) ≫ π₁ ≫ L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙 ≫ elems) ⊔ (𝟙 × inr°) ≫ gen) ≫ inr⦈ʳ ≫ inr°) ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) :=
      fold1Lax (tauEst R) (fusion R h1 h2)
    _ = genFold ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [genFold, fold1] rfl

/-- B&dM p.182 `cyl_laws`: the cheapest of the greedy paths is a cheapest of all paths. -/
theorem cylLaws (R : A.L ⟶ A.L) (h1 : prod (𝟙 : A ⟶ A) R ≤ cons ≫ R ≫ cons°) (h2 : R ≫ R ≤ R) :
    qFold R ≫ setify ≫ est R ≤ paths ≫ setify ≫ est R :=
  calc qFold R ≫ setify ≫ est R = qFold R ≫ Row.est (dom (π₁ ≫ R ⊓ π₂)) := by rel_step [] (estList R)
    _ = qFold R ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [] (Row.est_cor R)
    _ ≤ (genFold ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°)) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := Core.Rel.comp_mono (qfoldLe R h1 h2) le_rfl
    _ = genFold ≫ L (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [] rfl
    _ ≤ genFold ≫ concat ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := Core.Rel.comp_mono le_rfl (estConcat h2)
    _ = paths ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)°) := by rel_step [paths] rfl
    _ = paths ≫ Row.est (dom (π₁ ≫ R ⊓ π₂)) := by rel_step [] (Row.est_cor R)
    _ = paths ≫ setify ≫ est R := by rel_step [] (estList R)

end Rel.Programs.Cylinder
