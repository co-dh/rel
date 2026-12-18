module

public import Rel.Lang.PreludeDfn
public import Rel.RepSums

@[expose] public section

/-! The orders `lt`, `le` of the prelude (O2): their texts mean `Obj.lt` and `Obj.lt ∪ 𝟙` at every object
    (`Tm.lt_den`), and the rows `cmpRow` where these are fused, the atoms of its `num` outside its `native`, which are
    the integer-stored ones (`Tm.lt_row_den`, `Tm.le_row_den`). -/

namespace Rel.Lang

/-- The literal `{0}` of a body's `at(0)` (`Gen.atom_zero`) means the universe `{0}` of `Tm.at0`. -/
theorem Tm.zeroLit_den (ρ : Val) : (Tm.val (Gen.relV (.atom .i64) (.atom .i64) (USize.ofNat 1) (zeroCol .i64, true)
    (zeroCol .i64, true)).fst).den ρ = (Tm.uni (A := .atom .i64) (zeroCol .i64)).den ρ := by
  have hz : ∀ i, ValsB.row (o := false) (A := .atom .i64) (zeroCol .i64) i = (0 : Int64) := fun i => by
    rw [zeroCol_row]; rfl
  funext a b; apply propext
  rw [Tm.relV_den]
  simp only [Tm.den, flip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨i, ha, hb⟩; exact ⟨i, ha.symm, hb ▸ (hz i).trans (hz i).symm⟩
  · rintro ⟨i, ha, hb⟩; exact ⟨i, ha.symm, hb ▸ (hz i).trans (hz i).symm⟩

/-- `(Tm.lt U)°` is `>` on `dom U` at an atom the row `lt` fuses (`num` outside `native`, the integer-stored ones):
    the row is `Tm.cmpDef` of the test `lt` (`Tm.cmpDef_lt_den`), which is `Tm.ltDef` there (`Tm.lt_row_den`). A float
    atom has no such instance of `Tm.ascDef_of_len`'s `hG`: its `ltAt` is IEEE's `<`, not `Obj.lt`. -/
theorem Tm.gt_of_ltRow (ρ : Val) {t : QAtomicType} (ho : t.ordNum.isSome) (hf : t ∉ (cmpRow "lt").native)
    (U : Tm (.atom t) (.atom t)) (x y : (Obj.atom t).El) (hx : ∃ v, U.den ρ x v) (hy : ∃ v, U.den ρ y v) :
    (Tm.conv (Tm.lt U)).den ρ x y ↔ (Obj.atom t).lt y x := by
  have hi : t.intOrd = true := by revert ho hf; cases t <;> decide
  have hc : (Tm.prim (cmpRow "lt") : Tm (.prod (.atom t) (.atom t)) (.prod (.atom t) (.atom t))).den ρ =
      (Tm.ltDef (.atom t)).den ρ := by
    show Prim.den (cmpRow "lt") _ _ [] = _
    rw [Prim.den_cmpRow_lt, Tm.lt_row_den ρ hi]
  show (Tm.lt U).den ρ y x ↔ _
  rw [← Tm.cmpDef_lt_den]
  exact Tm.gt_of_lt ρ _ U hc x y hx hy

end Rel.Lang
