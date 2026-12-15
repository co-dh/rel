import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.Vec
import Rel.Programs.Aop.A5_6_ListCombinators

rel_module

/-! # Shortest paths on a cylinder (B&dM §7.4 p.180–183; companion §A.3, p.155–159), on `N` and `L⁺`

A row of the cylinder is an `n`-tuple of squares (`A.N n`, B&dM's `N A`); the input is a non-empty list of rows
(`L⁺`), and a path is a non-empty list of squares. One declaration per companion item: `generate` and `paths` (A.3.4),
`Q` (A.3.5a), `qJunc` (A.3.5b), `fusion` (A.3.5c), `fusionCond` (A.3.5d). `min R` is `elems ≫ est R` while the
prelude's `est` reads a list; it is the one subterm that becomes `est R` once `est` reads a set.

`F(𝟙, X)` is written `[inl, (𝟙 × X) ≫ inr]`, the map of the section relator `sectRelator`; `moves` `trans` `zip`
`setify` are lax natural by `Rel.Lang.Laws.Vec`. The list program on `L` stays in `Rel.Programs.Cylinder`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.ListFix

namespace Rel.Programs.CylinderList

variable {A B : Obj} {n : ℕ}

/-- companion A.3.4 (p.156; B&dM p.182) `gen`: every path one row longer, a set of them per square of the new row.
    Its fold cancels as A.3.4a `α⦇gen⦈ = F(𝟙,⦇gen⦈) gen`, which is `foldCancel generate`. -/
def generate : Obj.F (A.N n) (A.L⁺.P.N n) ⟶ A.L⁺.P.N n :=
  [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α)

/-- companion A.3.4 (p.156): `paths = ⦇gen⦈ setify union`, every path down the rows -/
def paths : (A.N n).L⁺ ⟶ A.L⁺.P := ⦇generate⦈ ≫ setifyN ≫ union

/-- companion A.3.5a (p.156): the greedy step `Q = F(𝟙, moves trans N(min R)) zip N(α)`, the cheapest path per
    square -/
def Q (R : A.L⁺ ⟶ A.L⁺) : Obj.F (A.N n) (A.L⁺.N n) ⟶ A.L⁺.N n :=
  [inl, (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α

/-- companion A.3.5b (p.157): `Q = [N(wrap), pm zip' N(cons)]`, `Q`'s algebra as a junction, from
    `zip = [N(inl), zip' N(inr)]`, `F(𝟙, X) = [l, pm r]`, `inl α = wrap` and `inr α = cons`. Rel has no `wrap`/`cons`
    on `L⁺`, so they are written `inl ≫ Row.α` and `inr ≫ Row.α`. -/
theorem qJunc (R : A.L⁺ ⟶ A.L⁺) :
    Q (n := n) R = [N (inl ≫ Row.α), (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ zipN ≫ N (inr ≫ Row.α)] :=
  calc Q (n := n) R
    -- zip = [N(inl), zip' N(inr)]
    _ = [inl, (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ inr] ≫ [N inl, zipN ≫ N inr] ≫ N Row.α := by rel_step [Q, zipF] rfl
    -- F(𝟙, X) = [l, pm r]
    _ = [N inl, (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ zipN ≫ N inr] ≫ N Row.α := by
      rel_step [] (Core.Rel.sumMap_junc 𝟙 (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) (N (n := n) (inl (A := A) (B := A × A.L⁺))) (zipN ≫ N inr))
    -- coproduct fusion
    _ = [N inl ≫ N Row.α, (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ zipN ≫ N inr ≫ N Row.α] := by
      rel_step [junc] (Core.Rel.junc_comp (N (n := n) (inl (A := A) (B := A × A.L⁺)))
        ((𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ zipN ≫ N inr) (N Row.α))
    -- inl α = wrap
    _ = [N (inl ≫ Row.α), (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ zipN ≫ N inr ≫ N Row.α] := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) (inl (A := A) (B := A × A.L⁺)) Row.α)
    -- inr α = cons
    _ = [N (inl ≫ Row.α), (𝟙 × (moves ≫ trans ≫ N (elems ≫ est R))) ≫ zipN ≫ N (inr ≫ Row.α)] := by
      rel_step [N] (Core.Relator.map_comp (vecRelator n) (inr (A := A) (B := A × A.L⁺)) Row.α)

/-- the fusion condition (companion A.3.5d, p.157; B&dM p.182–183), read from `Q` up to `generate`: the lax
    naturality of `moves`, of `trans` and of `zip`, then (7.13), with `R` transitive for the distribution over
    union (7.11) that est on lists needs. -/
theorem fusionCond (R : A.L⁺ ⟶ A.L⁺) (h713 : [inl, (𝟙 × (elems ≫ est R)) ≫ inr] ≫ Row.α ≤ (cp ≫ P Row.α) ≫ elems ≫ est R)
    (h2 : R ≫ R ≤ R) :
    ([inl, (𝟙 × N (elems ≫ est R)) ≫ inr] : Obj.F (A.N n) (A.L⁺.P.N n) ⟶ Obj.F (A.N n) (A.L⁺.N n)) ≫
      Q R ≤ generate ≫ N (elems ≫ est R) :=
  calc [inl, (𝟙 × N (elems ≫ est R)) ≫ inr] ≫ Q R
        = [inl, (𝟙 × (N (elems ≫ est R) ≫ moves ≫ trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
          rel_step [Q, sectRelator]
            (Core.Relator.map_comp (sectRelator (A.N n)) (N (n := n) (elems ≫ est R))
              (moves ≫ trans ≫ N (elems ≫ est R)))
    -- moves lax natural
    _ ≤ [inl, (𝟙 × (moves ≫ P (N (elems ≫ est R)) ≫ trans ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] (movesLax (n := n) (elems ≫ est R))
    -- trans lax natural
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N (P (elems ≫ est R)) ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] (transLax (n := n) (elems ≫ est R))
    -- distribution over union (7.11)
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N union ≫ N (elems ≫ est R))) ≫ inr] ≫ zipF ≫ N Row.α := by
      rel_step [] (nLe (n := n) (pEst h2))
    -- zip lax natural
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫ N [inl, (𝟙 × (elems ≫ est R)) ≫ inr] ≫ N Row.α := by
      rel_step [] (zipFLaxSect (A := A) (n := n) (moves ≫ trans ≫ N union) (elems ≫ est R))
    -- (7.13)
    _ ≤ [inl, (𝟙 × (moves ≫ trans ≫ N union)) ≫ inr] ≫ zipF ≫ N (cp ≫ P Row.α) ≫ N (elems ≫ est R) := by
      rel_step [] (nLe (n := n) h713)
    _ = generate ≫ N (elems ≫ est R) := by rel_step [generate] rfl

/-- companion A.3.5c (p.158): the greedy fold keeps a cheapest path, `⦇Q⦈ setify est(R) ⊑ paths est(R)`, from the
    fusion condition (A.3.5d's conclusion), `setify` lax natural and `R² ⊑ R`. -/
theorem fusion (R : A.L⁺ ⟶ A.L⁺)
    (hF : ([inl, (𝟙 × N (elems ≫ est R)) ≫ inr] : Obj.F (A.N n) (A.L⁺.P.N n) ⟶ Obj.F (A.N n) (A.L⁺.N n)) ≫
      Q R ≤ generate ≫ N (elems ≫ est R))
    (h2 : R ≫ R ≤ R) :
    ⦇Q (n := n) R⦈ ≫ setifyN ≫ elems ≫ est R ≤ paths ≫ elems ≫ est R :=
  calc ⦇Q (n := n) R⦈ ≫ setifyN ≫ elems ≫ est R
    -- fusion
    _ ≤ ⦇generate⦈ ≫ N (elems ≫ est R) ≫ setifyN ≫ elems ≫ est R := by
      rel_step [] (foldLax (Q R) generate (N (elems ≫ est R)) hF)
    -- setify lax natural
    _ ≤ ⦇generate⦈ ≫ setifyN ≫ P (elems ≫ est R) ≫ elems ≫ est R := by rel_step [] (setifyNLax (n := n) (elems ≫ est R))
    -- a minimum in each set, then a minimum of those; R transitive
    _ ≤ ⦇generate⦈ ≫ setifyN ≫ union ≫ elems ≫ est R := by
      rel_step [] (pEst h2)
    _ = paths ≫ elems ≫ est R := by rel_step [paths] rfl

end Rel.Programs.CylinderList