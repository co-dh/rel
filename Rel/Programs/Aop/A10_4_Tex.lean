import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of AOP §10.4 TeX (`AOP/A10_4_Tex.lean`) as Lean declarations

`texFusion` (`⦇e, S⦈ʳ ⊑ ⦇e', S'⦈ʳ R`) is the law `foldRFusion` (Prog.lean, folds). The words `val`, `shift`,
`interval`, `inrange`, `round`, `intern` on the rational pair `(p, q)` of `Obj.long`, the integer program `extern` and
the runs (tex-defn, tex-run) are `Rel/Programs/Tex.lean`, its `#guard`s program = spec on four inputs. `tex_laws` is
`texLaws` over parameters, relative to a coreflexive `U` of inputs that `interval` sends into a coreflexive `P` of
intervals closed under unfolding (freyd's `Ix` and (10.9) `Legal`), with `R` read at `R ⊔ 𝟙`. Its instance at the Tex
words is not made: Tex.lean has no interval `arb`, `step`, `T`, `H` or `Legal` (its `step` is the loop's), and the
greedy condition `hr` (`cons d (H i)` `R`-above `nil`) is taken unrestricted for `texGreedy` although
`greedyConsContext` needs it only on decompositions of one input (`Q ⊓ T° T`); whether it holds at
`R = length ≤ length°` over `Len.U = 0…20` is not checked; `hT`
(`tex_restrict`) needs `tex_short`. Not ported: `round_recip`, `digit_unique`, `f_agree`, `tex_extern`, `f_eq`,
`tex_f` (`Real` facts). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {B C D : Obj}

/-- companion §10.4 (10.4b) (p.150), the fusion condition of `⦇[arb,step]⦈ ⊑ val inrange°` at
    `F(X) = 𝟙 + D × X`, `R = inrange°`: `F(R) [e, S] ⊑ [e', S'] R`. -/
theorem texFusionCondition (e : Obj.one ⟶ B) (S : D × B ⟶ B) (e' : Obj.one ⟶ C) (S' : D × C ⟶ C) (R : C ⟶ B)
    (h1 : e' ≫ R = e) (h2 : (𝟙 × R) ≫ S ≤ S' ≫ R) : [inl, (𝟙 × R) ≫ inr] ≫ [e, S] ≤ [e', S'] ≫ R :=
  calc [inl, (𝟙 × R) ≫ inr] ≫ [e, S] = [e, (𝟙 × R) ≫ S] := by rel_step [] (Core.Rel.sumMap_junc 𝟙 (𝟙 × R) e S)
    _ ≤ [e, S' ≫ R] := by rel_step [] (Core.Rel.junc_mono (le_refl e) h2)
    _ = [e' ≫ R, S' ≫ R] := by rel_step [] h1.symm
    _ = [e', S'] ≫ R := by rel_step [] (Core.Rel.junc_comp e' S' R)

/-- companion §10.4 (10.4c) (p.151), the greedy condition: with `l = inl`, `r = inr`, `! = ⊤` into the unit and
    `F(X) = [l, (𝟙 × X) r]`, choosing by `Q = (l° !° r) ∪ 𝟙` before `F(X) α` gives only `R`-related results. -/
theorem texGreedy (Q : Obj.one + (D × C) ⟶ Obj.one + (D × C)) (X : C ⟶ B) (α : Obj.one + (D × B) ⟶ B) (R : B ⟶ B)
    (hQ : Q = ((inl : Obj.one ⟶ Obj.one + (D × C))° ≫ (⊤ : D × C ⟶ Obj.one)° ≫ (inr : D × C ⟶ Obj.one + (D × C))) ⊔ 𝟙) (hR : 𝟙 ≤ R)
    (hr : (inr : D × C ⟶ Obj.one + (D × C)) ≫ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≤ (⊤ : D × C ⟶ Obj.one) ≫ (inl : Obj.one ⟶ Obj.one + (D × B)) ≫ α ≫ R) :
    Q ≫ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≤ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R :=
  calc Q ≫ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α
      = (((inl : Obj.one ⟶ Obj.one + (D × C))° ≫ (⊤ : D × C ⟶ Obj.one)° ≫ (inr : D × C ⟶ Obj.one + (D × C))) ⊔ 𝟙) ≫ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α := by rel_step [] hQ
    _ = ((inl : Obj.one ⟶ Obj.one + (D × C))° ≫ (⊤ : D × C ⟶ Obj.one)° ≫ (inr : D × C ⟶ Obj.one + (D × C)) ≫ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α) ⊔ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (inl° ≫ ⊤° ≫ inr) 𝟙 (junc inl ((𝟙 × X) ≫ inr) ≫ α))
    _ ≤ ((inl : Obj.one ⟶ Obj.one + (D × C))° ≫ (⊤ : D × C ⟶ Obj.one)° ≫ (inr : D × C ⟶ Obj.one + (D × C)) ≫ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α) ⊔ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R := by
        rel_step [] hR
    _ ≤ ((inl : Obj.one ⟶ Obj.one + (D × C))° ≫ (⊤ : D × C ⟶ Obj.one)° ≫ (⊤ : D × C ⟶ Obj.one) ≫ (inl : Obj.one ⟶ Obj.one + (D × B)) ≫ α ≫ R) ⊔ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R := by
        rel_step [] hr
    _ ≤ ((inl : Obj.one ⟶ Obj.one + (D × C))° ≫ (inl : Obj.one ⟶ Obj.one + (D × B)) ≫ α ≫ R) ⊔ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R := by
        rel_step [] (topOneSimple (A := D × C))
    _ = ((inl : Obj.one ⟶ Obj.one + (D × C))° ≫ (inl : Obj.one ⟶ Obj.one + (D × C)) ≫ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R) ⊔ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R := by
        rel_step [] (Core.Rel.inl_junc (γ := Obj.El (Obj.one + (D × B))) inl ((𝟙 × X) ≫ inr))
    _ ≤ (([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R) ⊔ ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R := by
        rel_step [] (inlSimple (A := Obj.one) (B := D × C))
    _ = ([inl, (𝟙 × X) ≫ inr] : Obj.one + (D × C) ⟶ Obj.one + (D × B)) ≫ α ≫ R := by rel_step [] (sup_idem (junc inl ((𝟙 × X) ≫ inr) ≫ α ≫ R))

/-- companion §10.4 (10.4d) `tex-laws` (p.152, B&dM p.262): on the inputs of a coreflexive `U` that `interval` sends into
    the coreflexive `P` of intervals closed under unfolding (`hU`, `hP`), `interval (μX : Λ([arb,step]°) est(Q) F(X) α)`
    refines `Λ(intern°) est(R)`. One step per book hint: Theorem 10.1 in context (`greedyConsContext`) with the greedy
    condition (10.4c) (`texGreedy` at `X = H`), the type restriction (10.9) on `P` (`hT`), `interval` out of the
    transpose (`lamFusion`) and `round° = interval inrange` (`hi`). `R` is read at `R ⊔ 𝟙` (`est` adds `𝟙`), so it need not
    be reflexive, and monotonicity (`hp`) holds only between outputs of decompositions of one `P`-input. `U = P = 𝟙`
    (`sectId`) is the unrestricted statement. -/
theorem texLaws {N I E V : Obj} (T : I ⟶ Obj.one + (D × I)) (Q : Obj.one + (D × I) ⟶ Obj.one + (D × I))
    (α : Obj.one + (D × E) ⟶ E) (H : I ⟶ E) (R : E ⟶ E) (interval : N ⟶ I) (inrange : I ⟶ V) (val : E ⟶ V)
    (intern : E ⟶ N) (U : N ⟶ N) (P : I ⟶ I) (hU : U ≫ interval ≤ interval ≫ P) (hP1 : P ≤ 𝟙)
    (hP : P ≫ T ≤ P ≫ T ≫ [inl, (𝟙 × P) ≫ inr]) (hTe : dom (Λ T) = 𝟙) (hHe : dom (Λ H) = 𝟙)
    (hH : T ≫ [inl, (𝟙 × H) ≫ inr] ≫ α = H) (hR : (R ⊔ 𝟙) ≫ (R ⊔ 𝟙) ≤ R ⊔ 𝟙)
    (hp : ([inl, (𝟙 × ((R ⊔ 𝟙)° ⊓ H° ≫ H)) ≫ inr] ⊓ [inl, (𝟙 × H°) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (𝟙 × H) ≫ inr]) ≫ α ≤
      α ≫ (R ⊔ 𝟙)°) (hα : α° ≫ α ≤ 𝟙)
    (hQ : Q = ((inl : Obj.one ⟶ Obj.one + (D × I))° ≫ (⊤ : D × I ⟶ Obj.one)° ≫ (inr : D × I ⟶ Obj.one + (D × I))) ⊔ 𝟙)
    (hr : (inr : D × I ⟶ Obj.one + (D × I)) ≫ ([inl, (𝟙 × H) ≫ inr] : Obj.one + (D × I) ⟶ Obj.one + (D × E)) ≫ α ≤
      (⊤ : D × I ⟶ Obj.one) ≫ (inl : Obj.one ⟶ Obj.one + (D × E)) ≫ α ≫ (R ⊔ 𝟙))
    (hT : P ≫ Λ H ≫ est R ≤ P ≫ Λ (inrange ≫ val°) ≫ est R) (hi : intern° = interval ≫ inrange ≫ val°)
    (hd : dom interval = 𝟙) (hs : interval° ≫ interval ≤ 𝟙) :
    U ≫ interval ≫ Core.Rel.mu (fun X => Λ T ≫ est Q ≫ [inl, (𝟙 × X) ≫ inr] ≫ α) ≤ Λ (intern°) ≫ est R :=
  calc U ≫ interval ≫ Core.Rel.mu (fun X => Λ T ≫ est Q ≫ [inl, (𝟙 × X) ≫ inr] ≫ α)
    _ ≤ interval ≫ P ≫ Core.Rel.mu (fun X => Λ T ≫ est Q ≫ [inl, (𝟙 × X) ≫ inr] ≫ α) := by rel_step [] hU
    _ = interval ≫ P ≫ P ≫ Core.Rel.mu (fun X => Λ T ≫ est Q ≫ [inl, (𝟙 × X) ≫ inr] ≫ α) := by
        rel_step [] (Core.Allegory.corefl_comp_self (C := Core.RelObj) hP1)
    _ ≤ interval ≫ P ≫ Λ H ≫ ((elems ≫ «∋») ⊓ (((R ⊔ 𝟙) ⊔ 𝟙) / (elems ≫ «∋»))°) := by
        rel_step [] (greedyConsContext T Q α H (R ⊔ 𝟙) P hP1 hP hTe hHe hH le_sup_right hR hp hα
          (le_trans (Core.Rel.comp_mono inf_le_left le_rfl) (texGreedy Q H α (R ⊔ 𝟙) hQ le_sup_right hr)))
    _ = interval ≫ P ≫ Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ (𝟙 ⊔ 𝟙)) / (elems ≫ «∋»))°) := by rel_step [] (sup_assoc R 𝟙 𝟙)
    _ = interval ≫ P ≫ Λ H ≫ est R := by rel_step [] (sup_idem (α := E ⟶ E) 𝟙)
    _ ≤ interval ≫ P ≫ Λ (inrange ≫ val°) ≫ est R := by rel_step [] hT
    _ ≤ interval ≫ Λ (inrange ≫ val°) ≫ est R := by rel_step [] hP1
    _ = Λ (interval ≫ inrange ≫ val°) ≫ est R := by rel_step [] (lamFusion (inrange ≫ val°) hd hs)
    _ = Λ (intern°) ≫ est R := by rel_step [] hi

end Rel.Programs.Aop

