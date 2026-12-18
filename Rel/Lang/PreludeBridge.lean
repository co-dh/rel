module

public import Rel.Lang.Laws.Absorb
public import Rel.Lang.Laws.Elems
public import Rel.Lang.Laws.Relator
public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeLoop
public import Rel.Run.Lang.Embed
public import Rel.Run.Lang.Expand
public import Rel.Lang.GenSound
public import Rel.Lang.ConvSpec
public import Rel.Lang.RowDen
public import Rel.Lang.Laws.Power
public import Rel.Lang.Den
public import Rel.Core.Allegory
public import Rel.Lang.Laws.Ecomp
public import Rel.Lang.Laws.EstMap
public import Rel.Lang.Laws.FoldUP
public import Rel.Lang.Laws.PermConv
public import Rel.Core.Fix
public import Rel.Core.Step
public import Rel.Lang.HomAttr
public import Rel.Lang.PreludeOrd

@[expose] public section

/-! Bridges from the Hom words a generated `<program>Lean.lean` row is written in to the den words its hand theorem
    `X'` is stated over: `dom` as `⟨𝟙,R⟩π₁` against `𝟙 ⊓ R R°`, `R × S` against `⟨π₁R, π₂S⟩`, `R + S` against `[R inl, S inr]`, `Λ(𝟙)` the singleton. -/

namespace Rel.Lang

open scoped Rel.Core.Rel

/-- `⟨𝟙,R⟩π₁ = 𝟙 ⊓ R R°`: the pair form of `dom` is the meet form `rel_norm` writes; `⟨𝟙,R⟩ = π₁° ⊓ R π₂°`
    (`Core.Rel.rpair_eq_meet_proj`), then `Core.Allegory.meet_recip_comp_eq_dom` at the two projections. -/
@[rel_hom] theorem dom_pair {A B : Obj} (R : _root_.Rel A.El B.El) :
    Core.Rel.rpair Eq R ≫ Core.Rel.graph Prod.fst = Eq ⊓ R ≫ flip R := by
  rw [← Core.Rel.rpair_eq_meet_proj, Relation.eq_comp]
  exact Core.Allegory.meet_recip_comp_eq_dom (C := Core.RelObj) (W := .of (A.El × B.El)) (X := .of A.El)
    (Y := .of B.El) (p := Core.Rel.graph Prod.fst) (q := Core.Rel.graph Prod.snd) (Core.Rel.graph_map _).2
    (Core.Rel.graph_map _).2 fun a b _ => ⟨(a, b), rfl, rfl⟩

/-- `R × S = ⟨π₁R, π₂S⟩`. -/
@[rel_hom] theorem prod_pair {A B C D : Type} (R : _root_.Rel A C) (S : _root_.Rel B D) :
    Core.Rel.rprodMap R S = Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ S) := by
  funext p q; apply propext
  simp only [Core.Rel.rprodMap, Core.Rel.rpair, Core.Rel.graph, Relation.Comp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩
  · rintro ⟨⟨_, e1, h1⟩, ⟨_, e2, h2⟩⟩; subst e1; subst e2; exact ⟨h1, h2⟩

/-- `R + S = [R inl, S inr]`: the sum fold `foldSet` writes into a `.rel` statement, read back as the `junc` its row prints. -/
@[rel_hom] theorem sum_junc {A B C D : Type} (R : _root_.Rel A C) (S : _root_.Rel B D) :
    Sum.LiftRel R S = Core.Rel.junc (R ≫ Core.Rel.inl) (S ≫ Core.Rel.inr) :=
  (Core.Rel.junc_inl_inr_eq_liftRel R S).symm

/-- `Λ(𝟙)` is the singleton `a ↦ [a]`. -/
@[rel_hom] theorem lamDen_id_graph {A : Obj} : lamDen (A := A) (B := A) Eq = Core.Rel.graph fun a => [a] := by
  funext a xs; simp only [Core.Rel.graph]
  exact propext (lamDen_id_iff a xs)

/-- A fold reads its seed only through its image. -/
@[rel_hom] theorem foldDen_seed {E V : Obj} {T T' : _root_.Rel V.El V.El} (S : _root_.Rel (Obj.prod V E).El V.El)
    (h : ∀ v, (∃ a, T a v) ↔ ∃ a, T' a v) : foldDen T S = foldDen T' S := by
  funext xs w; apply propext; rw [foldDen_start, foldDen_start (Te := T')]
  exact exists_congr fun v => and_congr_left' (h v)

-- a coreflexive is its own converse: a printed `Q°` of a `range` meets the certificate's `Q`
attribute [rel_hom] Core.Rel.corefl_recip

end Rel.Lang
