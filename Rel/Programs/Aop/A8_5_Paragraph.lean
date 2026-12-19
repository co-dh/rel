module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.ParagraphDen

@[expose] public section

rel_module

/-! # Laws of AOP §8.5 the paragraph problem (`AOP/A8_5_Paragraph.lean`) as Lean declarations

The program is `Rel.Programs.Paragraph` (`start`, `new`, `glue`, `spec`, `step`); `ParagraphDen` reads it on
elements (`specGraph`, `paraBody`, `paraDom`) and proves para-mono at the paragraph's `Q ≜ R ∩ head head°`
at its integer readings `okZ`, `QZ ≜ RZ ∩ head head°`, `RZ` (`monoNew`, `monoGlue`, premise `hlen`: no word has
negative length); `ParagraphDen.paraThinningZ` is `paraLaws` there with every premise proved. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.Paragraph

namespace Rel.Programs.Aop

variable {W : Obj}

/-- Companion para-laws (§8.5, p.100; B&dM p.210), freyd `para_laws`: the thinned fold refines the specification,
    `⦇cpL ⟨list [start, new], list [start, glue] filter ok⟩ merge(⊤) thinL(Q)⦈ minL(R) ⊑ Λ⦇[start, new ∪ glue ok]⦈
    est(R)`, Theorem 8.2 (`thinningFold` at `listPlus`) at `paraThin`, with the body split (para-body-split,
    `paraBody`). The book's premises: `ok` a test, `Q` a preorder below the preorder `R`, para-mono (`hn`, `hg`). -/
theorem paraLaws (ok Q R : Para W ⟶ Para W) (hok : ok ≤ 𝟙) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQR : Q ≤ R)
    (hR : R ≫ R ≤ R) (hn : [inl, (𝟙 × Q) ≫ inr] ≫ [start, new] ≤ ([start, new] : Obj.F W (Para W) ⟶ Para W) ≫ Q)
    (hg : [inl, (𝟙 × Q) ≫ inr] ≫ [start, glue] ≫ ok ≤ ([start, glue] ≫ ok : Obj.F W (Para W) ⟶ Para W) ≫ Q) :
    (⦇step ok Q⦈ ≫ setify ≫ est R : W.L⁺ ⟶ Para W) ≤ Λ ⦇spec ok⦈ ≫ est R :=
  calc (⦇step ok Q⦈ ≫ setify ≫ est R : W.L⁺ ⟶ Para W)
      = 𝟙 ≫ ⦇step ok Q⦈ ≫ setify ≫ est R := by rel_step [] Relation.eq_comp.symm
    _ ≤ Λ ⦇spec ok⦈ ≫ est R :=
      thinningFold (Rel.Lang.listPlus W) (Rel.Lang.listPlusCp W) (paraThin ok Q R hok hQ1 hQ hQR hR hn hg) 𝟙 _ _ _ _
        (foldInitial _) (foldInitial _) (specGraph ok hok) paraE (paraBody ok Q hok hQ1 hQ _) (paraDom ok hok)

end Rel.Programs.Aop
