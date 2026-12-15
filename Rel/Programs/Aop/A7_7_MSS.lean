import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Programs.Aop.A7_1

rel_module

/-! # Laws of freyd §7.7 (`AOP/A7_7_MSS.lean`, Ex 7.40 the maximum segment sum), as Lean declarations

Not ported:
- mss_step_plus (07-optimisation.typ:737): `estMap` of A7_1.
- cons_comp_sum (732): the `cons` half of `foldrUP` at `h = ⦇e, P⦈ʳ`, the fold's defining equation.
- mss_shape (699): `Rel.Programs.Mss.mssShape`, its union step `estUnion` of A7_1.
- mss_greedy (833), mss_eq_scan (682): not restated on Prog. They need `(𝟙 × ≥) ≫ plus ≤ plus ≫ ≥` (mss_mono's
  premise), false for Prog's `plus`: it has no row where Int64 overflows, so on `[max, 1]` `mss` gives `max` while
  `greedy` and `scan` fail with `plus: i64 overflow`.
- mss_prefix_sum (756): its third step needs `sum` entire, false for the same partial `plus`; it feeds only mss_greedy.
- scan_pair_comm (840): `k`'s recursion, used only by mss_eq_scan.
- mss_mono_fork (794): its step (composition distributes over `⊔`) is inside `mssMono`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {B D : Obj}

/-- companion 7.2.5d (p.61): mss's algebra is monotonic, `F(R)[e, ⊸e ∪ P] ⊑ [e, ⊸e ∪ P]R`, at any seed `e`, step
`P` and order `R` (`mss`: `zero`, `plus`, `≥`) when `R` is reflexive on `e`'s values and `P` is `R`-monotone. -/
theorem mssMono (e : Obj.one ⟶ B) (P : D × B ⟶ B) (R : B ⟶ B) (h1 : e ≤ e ≫ R) (h2 : (𝟙 × R) ≫ P ≤ P ≫ R) :
    [e, (𝟙 × R) ≫ (⊤ ≫ e ⊔ P)] ≤ [e, ⊤ ≫ e ⊔ P] ≫ R :=
  calc [e, (𝟙 × R) ≫ (⊤ ≫ e ⊔ P)]
      -- composition over ∪
      _ = [e, ((𝟙 × R) ≫ ⊤) ≫ e ⊔ (𝟙 × R) ≫ P] := by rel_step [] (Core.Rel.comp_union (𝟙 × R) (⊤ ≫ e) P)
      -- dom(RS) ⊑ dom R: (𝟙 × R)⊤ ⊑ ⊤
      _ ≤ [e, ⊤ ≫ e ⊔ (𝟙 × R) ≫ P] := by rel_step [] (le_top (α := D × B ⟶ Obj.one) (a := (𝟙 × R) ≫ ⊤))
      -- P monotonic
      _ ≤ [e, ⊤ ≫ e ⊔ P ≫ R] := by rel_step [] h2
      -- R reflexive on e
      _ ≤ [e ≫ R, ⊤ ≫ e ≫ R ⊔ P ≫ R] := by rel_step [] h1
      -- composition over ∪
      _ = [e ≫ R, (⊤ ≫ e ⊔ P) ≫ R] := by rel_step [] (Core.Rel.union_comp (⊤ ≫ e) P R)
      -- [R, S]Z = [RZ, SZ]
      _ = [e, ⊤ ≫ e ⊔ P] ≫ R := by rel_step [junc] (Core.Rel.junc_comp e (⊤ ≫ e ⊔ P) R)

/-- companion 7.2.5e (p.61): `Λ([e, S]) est(Q) = [e, Λ(S) est(Q)]` for a simple seed `e`; `S = ⊸zero ∪ plus` gives
`⊕ = Λ(S) est(≥)`. -/
theorem mssStep (e : Obj.one ⟶ B) (S : D × B ⟶ B) (Q : B ⟶ B) (hs : e° ≫ e ≤ 𝟙) :
    Λ [e, S] ≫ elems ≫ est Q = [e, Λ S ≫ elems ≫ est Q] :=
  calc Λ [e, S] ≫ elems ≫ est Q
      -- the fraction of a coproduct of maps is the coproduct of their fractions
      _ = [Λ e, Λ S] ≫ elems ≫ est Q := by rel_step [] (lamJunc e S)
      -- [R, S]Z = [RZ, SZ]
      _ = [Λ e ≫ elems ≫ est Q, Λ S ≫ elems ≫ est Q] := by
        rel_step [junc] (Core.Rel.junc_comp (Λ e) (Λ S) (elems ≫ est Q))
      -- Λe is the singleton {e}, and est of a singleton is its element (Q reflexive)
      _ = [e, Λ S ≫ elems ≫ est Q] := by rel_step [] (estMap e Q hs)

/-- companion 7.2.5c (p.60): an entire `X` with `nil X = e` and `cons X = (𝟙 × X) P` turns the prefix algebra
`[nil, ⊸nil ∪ cons]` into `F(X)[e, ⊸e ∪ P]` (`X = sum`, `e = zero`, `P = plus`). -/
theorem prefAlgCompSum (X : D.L ⟶ B) (e : Obj.one ⟶ B) (P : D × B ⟶ B) (h1 : nil (A := Obj.one) ≫ X = e)
    (h2 : cons ≫ X = ((𝟙 : D ⟶ D) × X) ≫ P) (h3 : dom X = 𝟙) :
    [nil (A := Obj.one), ⊤ ≫ nil (A := Obj.one) ⊔ cons] ≫ X = [e, ((𝟙 : D ⟶ D) × X) ≫ (⊤ ≫ e ⊔ P)] :=
  calc [nil (A := Obj.one), ⊤ ≫ nil (A := Obj.one) ⊔ cons] ≫ X
      -- coproduct of maps: [R, S]Z = [RZ, SZ]
      _ = [nil (A := Obj.one) ≫ X, (⊤ ≫ nil (A := Obj.one) ⊔ cons) ≫ X] := by
        rel_step [junc] (Core.Rel.junc_comp (nil (A := Obj.one)) (⊤ ≫ nil (A := Obj.one) ⊔ cons) X)
      -- composition over ∪
      _ = [nil (A := Obj.one) ≫ X, ⊤ ≫ nil (A := Obj.one) ≫ X ⊔ cons ≫ X] := by
        rel_step [] (Core.Rel.union_comp (⊤ ≫ nil (A := Obj.one)) cons X)
      -- sum's defining equation, nil branch
      _ = [e, ⊤ ≫ e ⊔ cons ≫ X] := by rel_step [] h1
      -- sum's defining equation, cons branch
      _ = [e, ⊤ ≫ e ⊔ (𝟙 × X) ≫ P] := by rel_step [] h2
      -- (𝟙 × X)⊸ = ⊸, X entire
      _ = [e, (𝟙 × X) ≫ ⊤ ≫ e ⊔ (𝟙 × X) ≫ P] := by
        rel_step [] (compTopEntire (prodEntire (domId (A := D)) h3) e)
      -- relator: composition over ∪
      _ = [e, (𝟙 × X) ≫ (⊤ ≫ e ⊔ P)] := by rel_step [] (Core.Rel.comp_union (𝟙 × X) (⊤ ≫ e) P)

end Rel.Programs.Aop
