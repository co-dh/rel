module

public import Rel.RepCataDen
public import Rel.Lang.CataOfDen

@[expose] public section

namespace Rel
open Rel.Lang

/-- `Obj.treeOf F s` is the tree `⟨s, hok⟩` where the slice `s` is a tree (`dif_pos`), so the fold sees one tree. -/
theorem treeOf_eq {F : PF Obj true} {s : List F.Sh.1} (hok : TreeOK F.Sh.2 s) : Obj.treeOf F s = ⟨s, hok⟩ :=
  dif_pos hok

/-- **The slice fold is the program's catamorphism of the tree the cell encodes** (FIXF-10f): from a `Tm.cataOf?` hit,
the `mu` of the body (`GenSound`'s `den ρ (hylo k b)`) at `Obj.treeOf F s` relates to `y` exactly when `foldRel (h.den ρ)`
of the `TreeOK` slice `⟨s, hok⟩` does (`s = rowSlice rows (SN i) (EN i - SN i)`, the form `Tab.cataRel_cells` states). -/
theorem cata_den_slice {k : Nat} {F : PF Obj true} {B : Obj} {b : Tm (.fix F) B} {h : Tm (F.app fun _ => B) B}
    {hs : h.size < b.size ∧ h.fv.contains k = false ∧ Tm.CataPeel k F h b}
    (c : Tm.cataOf? k (.fix F) B b = some ⟨F, rfl, h, hs⟩) (ρ : Val) (hl : b.AllCalls (Callee.Has ρ.δ)) {s : List F.Sh.1}
    (hok : TreeOK F.Sh.2 s) (y : B.El) :
    (Core.Rel.mu fun X => b.den (ρ.bind k X)) (Obj.treeOf F s) y ↔ foldRel (fun z => h.den ρ z) ⟨s, hok⟩ y := by
  rw [treeOf_eq hok]; erw [foldRel_iff]
  exact Iff.of_eq (congrFun (congrFun (congrArg Core.Rel.mu (funext fun X => Tm.cataOf?_den c ρ X hl)) _) _)
