module

public import Rel.Lang.Laws.Absorb
public import Rel.Lang.Laws.Elems
public import Rel.Lang.Laws.Relator
public import Rel.Lang.PreludeCat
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
/-- The prelude's `cat` fold is `++`: `Tm.catDef_den` read at the `.rel` the prelude elaborates to. -/
@[rel_hom] theorem cat_rel {X0 : Obj} : @Rel.Programs.prelude.cat.rel X0 = Core.Rel.graph fun p => p.1 ++ p.2 := by
  exact (Rel.Programs.prelude.cat.den Val.empty).symm.trans ((Tm.catDef_den (B := X0)).symm.trans (Prim.den_cat ..))

-- a coreflexive is its own converse: a printed `Q°` of a `range` meets the certificate's `Q`
attribute [rel_hom] Core.Rel.corefl_recip

/-- **The fused row `≤`/`<` given `U` is the prelude's text** `⟨dom U, ⊤ dom U⟩ ≫ le ≫ π₂` (`lt`) at an integer-stored
    atom: the rewrite `HomLit.ordRelPrelude` applies where a certificate chose the row and the printed text the prelude. -/
theorem ordRelDen_prelude {t : QAtomicType} (s : Bool) (hi : t.intOrd = true) (U : _root_.Rel (Obj.atom t).El (Obj.atom t).El) :
    ordRelDen s (.atom t) U = Relation.Comp (Core.Rel.rpair (Eq ⊓ Relation.Comp U (flip U)) (Relation.Comp ⊤ (Eq ⊓ Relation.Comp U (flip U))))
      (Relation.Comp (if s then @Rel.Programs.prelude.lt.rel (.atom t) else @Rel.Programs.prelude.le.rel (.atom t)) (Core.Rel.graph Prod.snd)) := by
  have h : (if s then @Rel.Programs.prelude.lt.rel (.atom t) else @Rel.Programs.prelude.le.rel (.atom t)) = ordDen s (.atom t) := by
    -- the prelude's `lt`/`le` unfolded to the row's order test (`Tm.ltUnfold`, `Tm.leDef_den`)
    cases s
    · exact (Rel.Programs.prelude.le.den Val.empty).symm.trans
        (((Tm.leDef_den [.general] [.atom t] Val.empty rfl).2 t rfl hi).trans (Prim.den_cmpRow_le ..))
    · exact (Rel.Programs.prelude.lt.den Val.empty).symm.trans ((Tm.ltUnfold hi).symm.trans (Prim.den_cmpRow_lt ..))
  rw [h, ordRelDen_eq]
  funext a b; apply propext
  simp only [ordDen_iff, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, flip, Pi.inf_apply, inf_Prop_eq, Pi.top_apply, Prop.top_eq_true, true_and]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩, ho⟩; exact ⟨(a, b), ⟨⟨rfl, v, hv, hv⟩, b, rfl, w, hw, hw⟩, (a, b), ⟨rfl, ho⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨rfl, v, hv, -⟩, _, rfl, w, -, hw⟩, _, ⟨rfl, ho⟩, rfl⟩; exact ⟨⟨v, hv⟩, ⟨w, hw⟩, ho⟩

/-- `π₁° (R×𝟙) = R π₁°`: the first projection's converse is natural in the left factor. A printed `take`
    (`split(n) π₁`, inlined at a variable `n`) drops the pair by `⟨π₁R, π₂⟩π₁ = π₁R` before its converse; the
    certificate's den takes the converse first and is left with `π₁° (sized°×𝟙)`, which this law brings to the same term. -/
@[rel_hom] theorem fst_recip_prod {A B C : Type} (R : _root_.Rel A C) :
    Relation.Comp (flip (Core.Rel.graph (Prod.fst : A × B → A)))
      (Core.Rel.rpair (Relation.Comp (Core.Rel.graph Prod.fst) R) (Core.Rel.graph Prod.snd)) =
      Relation.Comp R (flip (Core.Rel.graph (Prod.fst : C × B → C))) := by
  funext a q; apply propext; simp only [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, flip]; constructor <;> aesop

/-- `π₂° (𝟙×S) = S π₂°`, as `fst_recip_prod`: a printed `rtake` (`rsplit(n) π₂`). -/
@[rel_hom] theorem snd_recip_prod {A B D : Type} (S : _root_.Rel B D) :
    Relation.Comp (flip (Core.Rel.graph (Prod.snd : A × B → B)))
      (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Relation.Comp (Core.Rel.graph Prod.snd) S)) =
      Relation.Comp S (flip (Core.Rel.graph (Prod.snd : A × D → D))) := by
  funext b q; apply propext; simp only [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, flip]; constructor <;> aesop

-- the reassociated forms: `comp_assoc` leaves the pair under a further `≫ T` in a chain
@[rel_hom] theorem fst_recip_prod_comp {A B C E : Type} (R : _root_.Rel A C) (T : _root_.Rel (C × B) E) :
    Relation.Comp (flip (Core.Rel.graph (Prod.fst : A × B → A)))
      (Relation.Comp (Core.Rel.rpair (Relation.Comp (Core.Rel.graph Prod.fst) R) (Core.Rel.graph Prod.snd)) T) =
      Relation.Comp R (Relation.Comp (flip (Core.Rel.graph (Prod.fst : C × B → C))) T) := by
  rw [← Relation.comp_assoc, fst_recip_prod, Relation.comp_assoc]

@[rel_hom] theorem snd_recip_prod_comp {A B D E : Type} (S : _root_.Rel B D) (T : _root_.Rel (A × D) E) :
    Relation.Comp (flip (Core.Rel.graph (Prod.snd : A × B → B)))
      (Relation.Comp (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Relation.Comp (Core.Rel.graph Prod.snd) S)) T) =
      Relation.Comp S (Relation.Comp (flip (Core.Rel.graph (Prod.snd : A × D → D))) T) := by
  rw [← Relation.comp_assoc, snd_recip_prod, Relation.comp_assoc]

end Rel.Lang
