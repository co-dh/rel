import Rel.Lang.Laws.AopS2_40

/-! # Laws of `AOP/A8_3.lean` (B&dM §8.3), on the concrete core

`Rel/Programs/Aop/A8_3.lean` states each as `theorem <name> … by Rel.Lang.Tm.<name>_den`. `Λ(∋) : [A] ⟶ P(A)` is the
prelude's `setify`; `sort(≼) = setify° ordered(≼)`, and `min` on a set is `elems est(Q)`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- (8.7) `sort(≼) minL(R) ⊑ est(R)`, with `ordered(≼)` any coreflexive `C`: `Λ(∋)` is single-valued, so
`Λ(∋)° C Λ(∋)` is below `elems`. The elaborator fuses `Λ(∋) elems` to the list `Λ(∋)`, so `E` reads a list. -/
theorem Tm.sortCompMinLLe_den {A : Obj} {C : Tm A.arr A.arr} {E : Tm A.arr A} (ρ : Val)
    (hC : C.den ρ ⊑ (Tm.id (A := A.arr)).den ρ) :
    (Tm.comp (Tm.comp (Tm.comp (Tm.comp Tm.id (Tm.mem (B := A)).setLam).conv C) Tm.mem.lam) E).den ρ ⊑
      E.fromSet.den ρ := by
  refine le_iff.mpr fun xs b h => ?_
  simp only [Tm.den, Core.Rel.comp] at h
  obtain ⟨w, ⟨z, ⟨y, ⟨u, hu, hL⟩, hC'⟩, hL'⟩, hE⟩ := h
  obtain rfl : y = u := hu
  obtain rfl : y = z := le_iff.mp hC y z hC'
  have e := lamDen_unique _ ((Tm.toSet_iff ρ _ _ xs).1 hL) hL'
  exact (Tm.fromSet_iff ρ E xs b).2 (e ▸ hE)

/-- (8.6) `sort(≼) thinL(Q) ⊑ thin(Q) sort(≼)` with `thinL(Q) = (Λ(∋) T Λ(∋)°) ∩ S` for any `T` (`thin(Q)`), any `S`
(`subseq`) and `ordered(≼)` any coreflexive `C` with `C S ⊑ S C`, after any `X`: `Λ(∋)` is single-valued, so
`Λ(∋)° (Λ(∋) T Λ(∋)°)` is below `T Λ(∋)°`, and `C` moves across `S` by its hypothesis. -/
theorem Tm.sortCompThinLLe_den {B A : Obj} {X : Tm B (.set A)} {C S : Tm A.arr A.arr} {T : Tm (.set A) (.set A)} (ρ : Val)
    (hC : C.den ρ ⊑ (Tm.id (A := A.arr)).den ρ) (hCS : (Tm.comp C S).den ρ ⊑ (Tm.comp S C).den ρ) :
    (Tm.comp (Tm.comp (Tm.comp X (Tm.comp Tm.id (Tm.mem (B := A)).setLam).conv) C)
        (Tm.meet (Tm.comp (Tm.comp (Tm.mem (B := A)).setLam T) (Tm.comp Tm.id (Tm.mem (B := A)).setLam).conv) S)).den ρ ⊑
      (Tm.comp (Tm.comp (Tm.comp X T) (Tm.comp Tm.id (Tm.mem (B := A)).setLam).conv) C).den ρ := by
  refine le_iff.mpr fun x z h => ?_
  simp only [Tm.den, Core.Rel.comp] at h ⊢
  obtain ⟨w, ⟨v, ⟨y, hxy, u, hu, hL⟩, hCv⟩, ⟨t', ⟨t, hLw, hT⟩, u', hu', hLz⟩, hS⟩ := h
  obtain rfl : v = u := hu
  obtain rfl : z = u' := hu'
  obtain rfl : v = w := le_iff.mp hC v w hCv
  obtain rfl : y = t := Core.Rel.le_iff.1 (Tm.lam_simple_den (R := Tm.mem) ρ) y t ⟨_, ⟨_, rfl, hL⟩, hLw⟩
  obtain ⟨z', hSz, hCz⟩ := le_iff.mp hCS v z ⟨v, hCv, hS⟩
  obtain rfl : z' = z := le_iff.mp hC z' z hCz
  exact ⟨_, ⟨_, ⟨_, hxy, hT⟩, _, rfl, hLz⟩, hCz⟩
end Rel.Lang
