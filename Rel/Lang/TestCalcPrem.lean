import Rel.Programs.Prelude
import Rel.Lang.Laws.EstPoly

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

theorem Tm.setLamTotalComp_den {A B C : Obj} {R : Tm A B} {S : Tm B C} (ρ : Val)
    (hR : (Tm.dom R.lam.toSet).den ρ = (Tm.id (A := A)).den ρ)
    (hS : (Tm.dom S.lam.toSet).den ρ = (Tm.id (A := B)).den ρ) :
    (Tm.dom (R.comp S).lam.toSet).den ρ = (Tm.id (A := A)).den ρ := by
  have set : ∀ {X Y : Obj} {T : Tm X Y}, (Tm.dom T.lam.toSet).den ρ = (Tm.id (A := X)).den ρ →
      ∀ x, ∃ s : (Obj.set Y).El, ∀ y, T.den ρ x y → y ∈ s.1 := fun h x =>
    let ⟨s, hs⟩ := Tm.entire_of_dom h x
    ⟨s, fun y hy => ((Tm.setLam_iff ρ _ x s).1 hs y).2 hy⟩
  rw [Tm.dom_lam_toSet]
  choose f hf using set hS
  choose g hg using set hR
  exact Tm.lamDom_of_bound ρ _ (fun a => (g a).1.flatMap fun b => (f b).1) fun a c h => by
    obtain ⟨b, hb, hc⟩ := h
    exact List.mem_flatMap.2 ⟨b, hg a b hb, hf b c hc⟩

theorem Tm.setLamMemDom_den {B : Obj} (ρ : Val) :
    (Tm.dom (Tm.setMem B).lam.toSet).den ρ = (Tm.id (A := .set B)).den ρ := by
  rw [Tm.dom_lam_toSet]
  exact Tm.lamDom_of_bound ρ _ (fun s => s.1) fun s b h => (Tm.setMem_iff ρ s b).1 h

theorem Tm.lamMemDomList_den {B : Obj} (ρ : Val) :
    (Tm.dom (Tm.mem (B := B)).lam.toSet).den ρ = (Tm.id (A := .arr B)).den ρ := by
  rw [Tm.dom_lam_toSet]
  exact Tm.lamDom_of_bound ρ _ (fun xs => xs) fun _ _ h => h

end Rel.Lang

namespace Rel.Programs
open Rel.Programs.prelude in
rel_program premTest where
    theorem lamCompDomT(R : A ⟶ B, S : B ⟶ C) if dom(Λ(R)) = 𝟙, dom(Λ(S)) = 𝟙 then dom(Λ(R S)) = 𝟙 by Rel.Lang.Tm.setLamTotalComp_den
    theorem lamMemDomL : dom(Λ(∋)) = 𝟙 by Rel.Lang.Tm.lamMemDomList_den
    theorem lamMemDomE : dom(Λ(elems ∋)) = 𝟙 by Rel.Lang.Tm.setLamMemDom_den
    theorem unionTotalL : dom(union) = 𝟙 := calc
      dom(union)
        := ≜ union
      dom(Λ(∋ ∋))
        = := lamCompDomT(∋, ∋)
      𝟙
    theorem unionTotalE : dom(union) = 𝟙 := calc
      dom(union)
        := ≜ union
      dom(Λ(∋ ∋))
        = := lamCompDomT(elems ∋, elems ∋)
      𝟙
end Rel.Programs
