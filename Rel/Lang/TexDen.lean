import Rel.Programs.Tex
import Rel.Programs.Aop.A10_4_Tex
import Rel.Lang.PreludeLeanDen

/-! # Den bridge of TeX (AOP §10.4): Theorem 10.1 at the interval state

`Rel.Programs.Aop.texLaws` at the words of `Rel.Programs.tex` (owner R 12-18, option D): the state `((p, q), k)`,
`T = [arb, step]°` with (10.9) and the digit budget, `H` the least `X = T F(X) [nil, cons]`, `P` the states the
recursion reaches, `U` the inputs `[0, 2¹⁶)`. `H` is here and not in `Tex.lean`: `hyloL` runs on no demand. -/

namespace Rel.Programs.tex
open Rel Rel.Prog Rel.Prelude

/-- tex-defn: `H ≜ ⦇[arb, step]⦈°`, the least `X = T F(X) [nil, cons]` -/
noncomputable def H : Ix ⟶ Num.L := hyloL T [nil, cons]
/-- the inputs `[0, 2¹⁶)` -/
def U : Num ⟶ Num := range 0 65535
/-- tex-defn: `R ≜ length ≤ length°` -/
def R : Num.L ⟶ Num.L := Row.length ≫ leq Len.U ≫ Row.length°

/-- `H` is a fixed point of its body: `T F(H) [nil, cons] = H` (`mu_fix`) -/
theorem texH : T ≫ [inl, (𝟙 × H) ≫ inr] ≫ [nil, cons] = H :=
  Core.Rel.mu_fix (φ := fun (X : Ix ⟶ Num.L) => T ≫ [inl, (𝟙 × X) ≫ inr] ≫ [nil, cons]) fun X Y h =>
    Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (Core.Rel.junc_mono le_rfl
      (Core.Rel.comp_mono (Core.Rel.rprodMap_mono le_rfl h) le_rfl)) le_rfl)

/-- `P` is coreflexive, a composite of domains -/
theorem texP1 : P ≤ 𝟙 :=
  le_trans (Core.Rel.comp_mono (domLeId _) (Core.Rel.comp_mono (domLeId _) (Core.Rel.comp_mono (domLeId _)
    (domLeId _)))) (by rw [Relation.eq_comp, Relation.eq_comp, Relation.eq_comp])

/-- `[nil, cons]` is injective -/
theorem texα : ([nil, cons] : Obj.one + (Num × Num.L) ⟶ Num.L)° ≫ [nil, cons] ≤ 𝟙 := by
  rintro (u | ⟨d, x⟩) (v | ⟨e, y⟩) ⟨l, h1, h2⟩ <;>
    simp_all [junc, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, cons, Core.Rel.graph, nilIff, flip, Relation.Comp]

/-- `R` pointwise: the first no longer than the second, both of at most 20 digits (`Len.U`) -/
theorem RIff (x y : Num.L.El) : R x y ↔ x.length ≤ y.length ∧ y.length ≤ 20 := by
  have hw : ∀ (l : Num.L.El) (v : Int64), (Row.length : Num.L ⟶ Obj.long) l v ↔ v.toInt = l.length :=
    fun l v => (lengthWord_iff (A := Num) l v).symm.trans eq_comm
  simp only [R, Len.U, Relation.Comp, flip, hw, leqRangeIff]
  constructor
  · rintro ⟨a, ha, b, ⟨-, ⟨-, h4⟩, h5⟩, hb⟩; omega
  · rintro ⟨h1, h2⟩
    refine ⟨Int64.ofInt x.length, Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.ofInt y.length,
      ?_, Int64.toInt_ofInt_of_le (by omega) (by omega)⟩
    rw [Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.toInt_ofInt_of_le (by omega) (by omega)]
    omega

/-- `R ⊔ 𝟙` is transitive -/
theorem texR : (R ⊔ 𝟙) ≫ (R ⊔ 𝟙) ≤ R ⊔ 𝟙 := by
  rintro x z ⟨y, h1 | rfl, h2 | rfl⟩
  · exact Or.inl ((RIff _ _).2 (by have := (RIff _ _).1 h1; have := (RIff _ _).1 h2; omega))
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr rfl

/-- a row of the arithmetic table is simple: `stepDen_iff` names its one value -/
theorem stepSimple (k : UInt8) : (Lang.stepDen k)° ≫ Lang.stepDen k ≤ 𝟙 := by
  rintro a b ⟨p, h1, h2⟩
  exact ((Lang.stepDen_iff k p a).1 h1).1.trans ((Lang.stepDen_iff k p b).1 h2).1.symm

/-- `interval` is simple: each component is a composite of simple rows -/
theorem texs : interval° ≫ interval ≤ 𝟙 := by
  have hx : ∀ (c : Obj.one ⟶ Num), c° ≫ c ≤ 𝟙 → ∀ (S : Num × Num ⟶ Num), S° ≫ S ≤ 𝟙 →
      (⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ c⟩ ≫ S : Num ⟶ Num)° ≫ (⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ c⟩ ≫ S) ≤ 𝟙 :=
    fun c hc S hS => Core.Allegory.simple_comp (C := Core.RelObj) (pairTopSimple (Core.Allegory.simple_comp
      (C := Core.RelObj) (Core.Rel.rpair_simple (topCompSimple (litOneSimple _)) (Core.Allegory.id_simple
        (C := Core.RelObj))) (stepSimple _)) hc) hS
  exact pairTopSimple (Core.Rel.rpair_simple (hx _ (litOneSimple _) _ (stepSimple _))
    (hx _ (litOneSimple _) _ (stepSimple _))) (litOneSimple _)

/-- companion (10.4d) `tex-laws` at the interval state: `texLaws` with the premises proved here discharged; the rest
    (`hU hP hHe hp hr hT hi`) are its open obligations. -/
theorem texLawsState (hU : U ≫ interval ≤ interval ≫ P) (hP : P ≫ T ≤ P ≫ T ≫ [inl, (𝟙 × P) ≫ inr])
    (hHe : P ≤ dom (Λ H))
    (hp : ([inl, (𝟙 × ((R ⊔ 𝟙)° ⊓ H° ≫ H)) ≫ inr] ⊓ [inl, (𝟙 × H°) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (𝟙 × H) ≫ inr]) ≫
      ([nil, cons] : Obj.one + (Num × Num.L) ⟶ Num.L) ≤ [nil, cons] ≫ (R ⊔ 𝟙)°)
    (hr : (((inl : Obj.one ⟶ Obj.one + (Num × Ix))° ≫ (⊤ : Num × Ix ⟶ Obj.one)° ≫ (inr : Num × Ix ⟶ Obj.one + (Num × Ix))) ⊓ T° ≫ T) ≫
      ([inl, (𝟙 × H) ≫ inr] : Obj.one + (Num × Ix) ⟶ Obj.one + (Num × Num.L)) ≫ [nil, cons] ≤
        ([inl, (𝟙 × H) ≫ inr] : Obj.one + (Num × Ix) ⟶ Obj.one + (Num × Num.L)) ≫ [nil, cons] ≫ (R ⊔ 𝟙))
    (hT : P ≫ Λ H ≫ est R ≤ P ≫ Λ (inrange ≫ (Dec ≫ val)°) ≫ est R)
    (hi : intern° = interval ≫ inrange ≫ (Dec ≫ val)°) :
    U ≫ interval ≫ Core.Rel.mu (fun X => Λ T ≫ est Q ≫ [inl, (𝟙 × X) ≫ inr] ≫ [nil, cons]) ≤ Λ (intern°) ≫ est R :=
  Aop.texLaws T Q [nil, cons] H R interval inrange (Dec ≫ val) intern U P hU texP1 hP hHe texH texR hp texα rfl hr hT hi texs

end Rel.Programs.tex
