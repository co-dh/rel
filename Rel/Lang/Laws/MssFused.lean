module

public import Rel.Lang.Laws.Power
public import Rel.Lang.Laws.MssSafeTm
public import Rel.Lang.Laws.Map
public import Rel.RepAtomBound
public meta import Rel.Lang.Laws.Power
public meta import Rel.Lang.Laws.MssSafeTm
public meta import Rel.Lang.Laws.Map
public meta import Rel.RepAtomBound

@[expose] public section

/-! # `safe shape = safe fused` on the program `mss`

`prefix sum` fused into the fold `⦇[zero, ⊤zero ∪ plus]⦈ʳ` (`Tm.prefixFuse_good_den`) at every suffix of a `safe` list:
there each segment has a sum, so `plus` commutes with the seed and associates (`foldAdd_hc`, `foldAdd_ha`), the sums
being exact on a universe whose words stay below `2 ^ 62` (`Bnd`). -/

namespace Rel.Lang
open Rel.Kernel
open Rel.Core.Rel hiding inl inr junc

/-- `safe ≜ 𝟙 − dom(suffix prefix (𝟙 − dom(sum)))`. -/
abbrev Tm.safeTm {B : Obj} (Sum : Tm B.arr B) : Tm B.arr B.arr :=
  Tm.id.diff ((Tm.prim domRow : Tm B.arr B.arr).arg
    (Tm.comp (Tm.comp (Tm.prim (rowOf "suffix") : Tm B.arr B.arr) (Tm.prim (rowOf "prefix")))
      (Tm.id.diff ((Tm.prim domRow : Tm B.arr B.arr).arg Sum))))

/-- `(𝟙÷∋)E(suffix)E(J) elems est(Q)` as the program elaborates it: `Λ(suffix)` is a set (`lam ≫ setify`), `E(J)` on it
    is `Λ(elems ∋ J)`, and `setify elems` before `est` is dropped; `est(Q)` written `EST`. -/
abbrev Tm.outerSetJ {B : Obj} (J EST : Tm B.arr B) : Tm B.arr B :=
  Tm.comp (Tm.comp (Tm.comp (Tm.lam (Tm.prim (rowOf "suffix") : Tm B.arr B.arr)) (Tm.prim setifyRow : Tm B.arr.arr B.arr.set))
    (Tm.lam (Tm.comp (Tm.comp (Tm.prim elemsRow : Tm B.arr.set B.arr.arr) Tm.mem) J))) EST

/-- `outerSetJ` with the suffixes read as a list, where the proofs below work. -/
abbrev Tm.outerListJ {B : Obj} (J EST : Tm B.arr B) : Tm B.arr B :=
  Tm.comp (Tm.comp (Tm.lam (Tm.prim (rowOf "suffix") : Tm B.arr B.arr)) (Tm.lam (Tm.comp Tm.mem J))) EST

/-- `(𝟙÷∋)E(suffix)E(Λ(IN) elems est(Q)) elems est(Q)` after `safe`, its `est(Q)` written `EST`. -/
abbrev Tm.outerTm {B : Obj} (IN EST : Tm B.arr B) : Tm B.arr B := Tm.outerSetJ (Tm.comp (Tm.lam IN) EST) EST

/-- `elems Λ(R) = Λ(elems R)`: `{1,2} {elems} [1 2] {Λ(R)} r` iff `{1,2} {Λ(elems R)} r`, `elems` being a map. -/
theorem elemsDen_lamDen {B C : Obj} (R : _root_.Rel (Obj.El (.arr B)) (Obj.El C)) :
    (elemsDen : _root_.Rel (Obj.El (.set B)) _) ≫ lamDen R = lamDen (elemsDen ≫ R) := by
  funext s r
  simp only [Relation.Comp, Core.Rel.graph, elemsDen, lamDen_iff, exists_eq_left]

/-- The set of suffixes read by `E(J)` is the list of suffixes read by `L`'s `E(J)`: `Λ(suffix)`'s list ascends, so
    `setify elems` after it is the identity (`lamDen_setify`, `lamDen_elems`), and `elems Λ(∋ J) = Λ(elems ∋ J)` (`elemsDen_lamDen`). -/
theorem Tm.outerSetJ_den (ρ : Val) {B : Obj} (J EST : Tm B.arr B) :
    (Tm.outerSetJ J EST).den ρ = (Tm.outerListJ J EST).den ρ := by
  have h : ∀ {A C : Obj} (T : _root_.Rel (Obj.El A) (Obj.El C)), (lamDen T ≫ elemsDen°) ≫ elemsDen = lamDen T :=
    fun T => Relation.comp_assoc.trans (lamDen_elems T)
  simp only [Tm.den, Prim.den_elemsRow, Prim.den_setify]
  rw [lamDen_setify]
  simp only [Relation.comp_assoc]
  rw [← elemsDen_lamDen]
  simp only [← Relation.comp_assoc, h]

theorem Tm.safeComp_den (ρ : Val) {B : Obj} (Sum : Tm B.arr B) (O : Tm B.arr B) (xs : B.arr.El) (w : B.El) :
    (Tm.comp (Tm.safeTm Sum) O).den ρ xs w ↔ SumGood (Sum.den ρ) xs ∧ O.den ρ xs w := by
  simp only [Tm.den]
  constructor
  · rintro ⟨xs', hG, ho⟩
    obtain ⟨rfl, hg⟩ := (Tm.safeG_den ρ Sum xs xs').1 hG
    exact ⟨hg, ho⟩
  · rintro ⟨hg, ho⟩
    exact ⟨xs, (Tm.safeG_den ρ Sum xs xs).2 ⟨rfl, hg⟩, ho⟩

/-- A fact about sizes written `USize.ofNat k`: the platform's word size is a case split, each `k` below `2 ^ 32` in
both. `simp only`, not `rw`, so every size rewrites; the kernel cannot reduce the opaque `numBits` itself. -/
macro "bnd_size" : tactic =>
  `(tactic| first | (simp only [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with h | h <;>
    rw [h] <;> (decide +kernel)) | decide +kernel)

/-- **Every row of a generated `i64` literal stays below `2 ^ 62`**, from its text `ws`: its fit and each of its words,
    `decide +kernel` on the text, never through the encoder. -/
theorem Gen.atom_bnd {n : USize} {ws : List Nat} {hw : QAtomicType.i64.width.isSome = true}
    (h1 : Gen.fits (64 * n.toNat) ws = true := by bnd_size)
    (h2 : ∀ i < n.toNat, -2 ^ 62 + 1 ≤ (Gen.word ws i).toInt64.toInt ∧
      (Gen.word ws i).toInt64.toInt ≤ 2 ^ 62 - 1 := by bnd_size)
    (i : Fin n.toNat) : Bnd ((Lang.Gen.atom .i64 n ws hw).1.get i) := by
  obtain ⟨g1, g2⟩ := Lang.Gen.atom_get_bound h1 (-2 ^ 62 + 1) (2 ^ 62 - 1) h2 i
  exact ⟨by omega, by omega⟩

end Rel.Lang
