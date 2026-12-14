import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Programs.ListFixCalc
import Rel.Programs.Cylinder

rel_module

/-! # The cylinder of B&dM p.182 with sets of candidate paths (`rel_program cylinderList`), as Lean declarations

`Rel.Programs.Cylinder` keeps the candidate paths of a square in a list; here they are a set (`P`), as B&dM write it:
`gen` unions the sets of the next squares (`setify ≫ union`) and puts each square in front of every path of a set
(`cp ≫ P cons`), `paths` is the union of all of them. The greedy side, `Cylinder.Q` and `Cylinder.qFold`, keeps one
path per square and is the same program. `cylLaws` is B&dM p.182: the cheapest greedy path is a cheapest path of the set.

Generalised over any `R : A.L ⟶ A.L` (the old program fixed `R = sum ≤ sum°` on `N = 0…40`); the old value tests are
dropped because `#rel_compile` cannot compile `est`, `fold1`, `P` or `union`, so no `#guard` can run them.

The old rows and where they went:
- `moves` `trans` are `Cylinder.moves` `Cylinder.trans` (a list of next squares, not `Λ(up ∪ 𝟙 ∪ down)`), so
  `transLax`, `movesLax'`, `upN'` `downN'` `idN'` `upIdN'` `movesPre'` `movesPreC'` are `Cylinder.movesLax` and
  `Cylinder.transNat`; the den proof of the set form (`Rel.Lang.Tm.transLax_den`) stays in `Laws.EstPoly`.
- `collectEst` and `setifyLax'` `unionLax'` are `Prog.mapEstSetify` then `Prog.pEst`; `alpha713` and `cpLax'` are
  `cpEst` (`Prog.cons713`, `Prog.mapEstSetify`, `Prog.elemsSetify`); their den proofs stay in `Laws.EstPoly`.
- `zipLax'` `zipLax2'` `zipFLax'` `zipFLax2'` are `Prog.zipLax`; `sumMapJunc` only served `R = sum ≤ sum°`.
- `downDom` `cpTotal` `upDom'` `upIdDom'` `movesTotal'` `unionTotal'` (totality) and `lpComp'` `nonEmptyComp'` `pMem'`
  `pAl'` `unionPre'` `unionPreC'` `cpPre'` `cpPreC'` `stepLax'` `genLaxStep'` `genLax'` were steps of the `L⁺`/`al` fold; the
  `fold1` form (`Prog.fold1Lax`) needs none of them. `fusion'` `qfoldLe'` `cylLaws'` are `fusion` `qfoldLe` `cylLaws`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.ListFix

namespace Rel.Programs.CylinderList

variable {A B : Obj}

/-- `(a, bs) ↦ {(a, b) | b ∈ bs}` -/
def cp : A × B.P ⟶ (A × B).P := (𝟙 × elems) ≫ Λ (𝟙 × ∋)

/-- every path one row longer: each square of the new row in front of each path of the sets next to it -/
def gen : A.L × A.L.P.L ⟶ A.L.P.L := (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union))) ≫ zip ≫ L (cp ≫ P cons)

/-- the set of every path down the rows, one per first square -/
def genFold : A.L.L ⟶ A.L.P.L := fold1 (L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙)) gen

/-- every path down the rows -/
def paths : A.L.L ⟶ A.L.P := genFold ≫ setify ≫ union

/-- the candidate premise of `fusion`: `cons713` read on a set of candidates -/
theorem cpEst (R : A.L ⟶ A.L) (h1 : prod (𝟙 : A ⟶ A) R ≤ cons ≫ R ≫ cons°) :
    (𝟙 × (elems ≫ est R)) ≫ cons ≤ cp ≫ P cons ≫ elems ≫ est R :=
  calc (𝟙 × (elems ≫ est R)) ≫ cons = (𝟙 × elems) ≫ (𝟙 × est R) ≫ cons := by
        rel_step [prod] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 𝟙 elems (est R))
    _ ≤ (𝟙 × elems) ≫ Λ (𝟙 × ∋) ≫ elems ≫ L cons ≫ est R := Core.Rel.comp_mono le_rfl (cons713 h1)
    _ ≤ (𝟙 × elems) ≫ Λ (𝟙 × ∋) ≫ elems ≫ Λ ∋ ≫ P cons ≫ elems ≫ est R :=
      Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl mapEstSetify))
    _ = (𝟙 × elems) ≫ Λ (𝟙 × ∋) ≫ (elems ≫ Λ ∋) ≫ P cons ≫ elems ≫ est R := by rel_step [] rfl
    _ = (𝟙 × elems) ≫ Λ (𝟙 × ∋) ≫ P cons ≫ elems ≫ est R := by rel_step [] (elemsSetify (A := A × A.L))
    _ = cp ≫ P cons ≫ elems ≫ est R := by rel_step [cp] rfl

/-- the union premise of `fusion` and `cylLaws`: `estConcat` read on sets, for `R` transitive -/
theorem unionEst (R : A.L ⟶ A.L) (h2 : R ≫ R ≤ R) :
    L (elems ≫ est R) ≫ est R ≤ (setify ≫ union) ≫ elems ≫ est R :=
  calc L (elems ≫ est R) ≫ est R ≤ Λ ∋ ≫ P (elems ≫ est R) ≫ elems ≫ est R := mapEstSetify
    _ ≤ Λ ∋ ≫ Λ (elems ≫ ∋ ≫ elems ≫ ∋) ≫ elems ≫ est R := Core.Rel.comp_mono le_rfl (pEst h2)
    _ = (setify ≫ union) ≫ elems ≫ est R := by rel_step [setify, union] rfl

/-- B&dM p.183 (7.13) fused: the greedy step after the cheapest of each candidate set is beaten by the cheapest of
    every path one row longer, for `R` transitive with `(𝟙×R) ⊑ cons R cons°`. -/
theorem fusion (R : A.L ⟶ A.L) (h1 : prod (𝟙 : A ⟶ A) R ≤ cons ≫ R ≫ cons°) (h2 : R ≫ R ≤ R) :
    (𝟙 × L (elems ≫ est R)) ≫ Cylinder.Q R ≤ gen ≫ L (elems ≫ est R) :=
  calc (𝟙 × L (elems ≫ est R)) ≫ Cylinder.Q R
        = (𝟙 × L (elems ≫ est R)) ≫ (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (est R))) ≫ zip ≫ L cons := by
          rel_step [Cylinder.Q] rfl
    _ = (𝟙 × ((L (elems ≫ est R) ≫ Cylinder.moves) ≫ Cylinder.trans ≫ L (est R))) ≫ zip ≫ L cons := by
      rel_step [prod] (Core.BiRelator.prod.map_comp (α := A.L.El) 𝟙 𝟙 (L (elems ≫ est R))
        (Cylinder.moves ≫ Cylinder.trans ≫ L (est R)))
    _ ≤ (𝟙 × ((Cylinder.moves ≫ L (L (elems ≫ est R))) ≫ Cylinder.trans ≫ L (est R))) ≫ zip ≫ L cons :=
      Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl
        (Core.Rel.comp_mono (Cylinder.movesLax (elems ≫ est R)) le_rfl)) le_rfl
    _ = (𝟙 × (Cylinder.moves ≫ (L (L (elems ≫ est R)) ≫ Cylinder.trans) ≫ L (est R))) ≫ zip ≫ L cons := by
      rel_step [] rfl
    _ ≤ (𝟙 × (Cylinder.moves ≫ (Cylinder.trans ≫ L (L (elems ≫ est R))) ≫ L (est R))) ≫ zip ≫ L cons :=
      Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl
        (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (Cylinder.transNat (elems ≫ est R)) le_rfl))) le_rfl
    _ = (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (L (elems ≫ est R) ≫ est R))) ≫ zip ≫ L cons := by
      rel_step [L] (Lang.listRelator.map_comp (L (elems ≫ est R)) (est R))
    _ ≤ (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L ((setify ≫ union) ≫ elems ≫ est R))) ≫ zip ≫ L cons :=
      Core.Rel.comp_mono (Core.BiRelator.map_mono Core.BiRelator.prod le_rfl
        (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Lang.listRelator.map_mono (unionEst R h2))))) le_rfl
    _ = (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union) ≫ L (elems ≫ est R))) ≫ zip ≫ L cons := by
      rel_step [L] (Lang.listRelator.map_comp (setify ≫ union) (elems ≫ est R))
    _ = (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union))) ≫ (𝟙 × L (elems ≫ est R)) ≫ zip ≫ L cons := by
      rel_step [prod] (Core.BiRelator.prod.map_comp (α := A.L.El) 𝟙 𝟙
        (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union)) (L (elems ≫ est R)))
    _ = (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union))) ≫ ((L 𝟙 × L (elems ≫ est R)) ≫ zip) ≫ L cons := by
      rel_step [L] (Lang.listRelator.map_id A.El)
    _ ≤ (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union))) ≫ (zip ≫ L (𝟙 × (elems ≫ est R))) ≫ L cons :=
      Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (zipLax 𝟙 (elems ≫ est R)) le_rfl)
    _ = (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union))) ≫ zip ≫ L ((𝟙 × (elems ≫ est R)) ≫ cons) := by
      rel_step [L] (Lang.listRelator.map_comp (𝟙 × (elems ≫ est R)) cons)
    _ ≤ (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union))) ≫ zip ≫ L (cp ≫ P cons ≫ elems ≫ est R) :=
      Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Lang.listRelator.map_mono (cpEst R h1)))
    _ = (𝟙 × (Cylinder.moves ≫ Cylinder.trans ≫ L (setify ≫ union))) ≫ zip ≫ L (cp ≫ P cons) ≫ L (elems ≫ est R) := by
      rel_step [L] (Lang.listRelator.map_comp (cp ≫ P cons) (elems ≫ est R))
    _ = gen ≫ L (elems ≫ est R) := by rel_step [gen] rfl

/-- the seed premise of `qfoldLe`: `tauEstPt` under `L`, the singleton path as a set -/
theorem tauEst (R : A.L ⟶ A.L) : L (Λ 𝟙 ≫ elems) ≤ L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙) ≫ L (elems ≫ est R) :=
  calc L (Λ 𝟙 ≫ elems) ≤ L ((Λ 𝟙 ≫ elems) ≫ (Λ 𝟙 ≫ elems) ≫ est R) := Lang.listRelator.map_mono (tauEstPt R)
    _ = L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙) ≫ L (elems ≫ est R) := by
      rel_step [L] (Lang.listRelator.map_comp ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙) (elems ≫ est R))

/-- B&dM p.182 `Qfold_le_genFold`: each greedy path is the cheapest of the set of paths from its square. -/
theorem qfoldLe (R : A.L ⟶ A.L) (h1 : prod (𝟙 : A ⟶ A) R ≤ cons ≫ R ≫ cons°) (h2 : R ≫ R ≤ R) :
    Cylinder.qFold R ≤ genFold ≫ L (elems ≫ est R) :=
  calc Cylinder.qFold R = ((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ)° ≫ ⦇L (Λ 𝟙 ≫ elems), Cylinder.Q R⦈ʳₚ := by
        rel_step [Cylinder.qFold, fold1, snoc, cat] rfl
    _ ≤ (((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ)° ≫ ⦇L ((Λ 𝟙 ≫ elems) ≫ Λ 𝟙), gen⦈ʳₚ) ≫ L (elems ≫ est R) :=
      fold1Lax (tauEst R) (fusion R h1 h2)
    _ = genFold ≫ L (elems ≫ est R) := by rel_step [genFold, fold1, snoc, cat] rfl

/-- B&dM p.182 `cyl_laws`: the cheapest of the greedy paths is a cheapest of all paths. -/
theorem cylLaws (R : A.L ⟶ A.L) (h1 : prod (𝟙 : A ⟶ A) R ≤ cons ≫ R ≫ cons°) (h2 : R ≫ R ≤ R) :
    Cylinder.qFold R ≫ est R ≤ paths ≫ elems ≫ est R :=
  calc Cylinder.qFold R ≫ est R ≤ (genFold ≫ L (elems ≫ est R)) ≫ est R :=
        Core.Rel.comp_mono (qfoldLe R h1 h2) le_rfl
    _ = genFold ≫ L (elems ≫ est R) ≫ est R := by rel_step [] rfl
    _ ≤ genFold ≫ (setify ≫ union) ≫ elems ≫ est R := Core.Rel.comp_mono le_rfl (unionEst R h2)
    _ = paths ≫ elems ≫ est R := by rel_step [paths] rfl

end Rel.Programs.CylinderList
