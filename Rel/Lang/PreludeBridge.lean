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

/-- `⟨𝟙,R⟩π₁ = 𝟙 ⊓ R R°`: the pair form of `dom` is the meet form `rel_norm` writes. -/
@[rel_hom] theorem dom_pair {A B : Obj} (R : _root_.Rel A.El B.El) :
    Core.Rel.rpair Eq R ∘r Core.Rel.graph Prod.fst = Eq ⊓ R ∘r flip R := by
  funext a b; apply propext
  constructor
  · rintro ⟨⟨a', c⟩, ⟨h1, h2⟩, h3⟩
    simp only [Core.Rel.graph] at h3; subst h1; subst h3
    exact ⟨rfl, c, h2, h2⟩
  · rintro ⟨rfl, c, h2, -⟩
    exact ⟨(a, c), ⟨rfl, h2⟩, rfl⟩

/-- `R × S = ⟨π₁R, π₂S⟩`. -/
@[rel_hom] theorem prod_pair {A B C D : Type} (R : _root_.Rel A C) (S : _root_.Rel B D) :
    Core.Rel.rprodMap R S = Core.Rel.rpair (Core.Rel.graph Prod.fst ∘r R) (Core.Rel.graph Prod.snd ∘r S) := by
  funext p q; apply propext
  simp only [Core.Rel.rprodMap, Core.Rel.rpair, Core.Rel.graph, Relation.Comp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩
  · rintro ⟨⟨_, e1, h1⟩, ⟨_, e2, h2⟩⟩; subst e1; subst e2; exact ⟨h1, h2⟩

/-- `R + S = [R inl, S inr]`: the sum fold `foldSet` writes into a `.rel` statement, read back as the `junc` its row prints. -/
@[rel_hom] theorem sum_junc {A B C D : Type} (R : _root_.Rel A C) (S : _root_.Rel B D) :
    Sum.LiftRel R S = Core.Rel.junc (R ∘r Core.Rel.inl) (S ∘r Core.Rel.inr) :=
  (Core.Rel.junc_inl_inr_eq_liftRel R S).symm

/-- `Λ(𝟙)` is the singleton `a ↦ [a]`. -/
@[rel_hom] theorem lamDen_id_graph {A : Obj} : lamDen (A := A) (B := A) Eq = Core.Rel.graph fun a => [a] := by
  funext a xs; simp only [Core.Rel.graph]
  exact propext (lamDen_id_iff a xs)

/-- `Λ(⊥)` is `nil`: the empty set's list is `[]`. -/
@[rel_hom] theorem lamDen_bot {A B : Obj} : lamDen (⊥ : _root_.Rel A.El B.El) = nilDen := by
  funext a ys; apply propext; rw [lamDen_iff]
  simp only [nilDen, Core.Rel.graph]
  constructor
  · rintro ⟨-, h⟩; exact List.eq_nil_iff_forall_not_mem.2 fun b hb => (h b).1 hb
  · rintro rfl; simp

/-- A fold reads its seed only through its image. -/
@[rel_hom] theorem foldDen_seed {E V : Obj} {T T' : _root_.Rel V.El V.El} (S : _root_.Rel (Obj.prod V E).El V.El)
    (h : ∀ v, (∃ a, T a v) ↔ ∃ a, T' a v) : foldDen T S = foldDen T' S := by
  funext xs w; apply propext; rw [foldDen_start, foldDen_start (Te := T')]
  exact exists_congr fun v => and_congr_left' (h v)
/-- The prelude's `cat` fold is `++`: `Tm.catDef_row` read at the `.rel` the prelude elaborates to. -/
@[rel_hom] theorem cat_rel {X0 : Obj} : @Rel.Programs.prelude.cat.rel X0 = Core.Rel.graph fun p => p.1 ++ p.2 := by
  have hseed : ∀ {B E : Obj} S, foldDen (E := E) (V := B.arr) (Eq ⊓ Relation.Comp (flip (nilDen (A := Obj.one) (B := B))) (nilDen (A := Obj.one))) S = foldDen (nilDen (A := B.arr)) S := by
    intro B E S; funext xs w; apply propext; rw [foldDen_start, foldDen_start (Te := nilDen)]
    refine exists_congr fun v => and_congr_left' ?_
    simp [nilDen, Core.Rel.graph, Function.flip_def]
  funext p zs; apply propext
  have h := Tm.catDef_row Val.empty (B := X0) p zs
  rw [Prim.den_cat] at h
  unfold Rel.Programs.prelude.cat.rel
  simp only [Tm.catDef, Tm.den, Tm.argDen, Val.args, Val.bind, Val.empty, Nat.reduceEqDiff,
      reduceIte, and_self, ↓reduceDIte, Tm.nil, Prim.den_nilRow] at h
  simp only [Prim.den_cons, Prim.den_mapRow, Relation.comp_eq] at h
  rw [hseed, hseed]
  have hg : ∀ {α β : Type} (f : α → β), Core.Rel.graph f = fun a b => b = f a := by
    intro α β f; funext a b; simp [Core.Rel.graph]
  simp only [hg, Relation.comp_assoc] at h ⊢
  simp only [mapDen_eq_listRelator] at h; exact h

/-- A coreflexive is its own converse: a printed `Q°` of a `range` meets the certificate's `Q`. -/
@[rel_hom] theorem corefl_conv {α : Type} (P : α → Prop) : flip (Core.Rel.corefl P) = Core.Rel.corefl P := by
  funext a b; apply propext
  exact ⟨fun ⟨h, p⟩ => ⟨h.symm, h ▸ p⟩, fun ⟨h, p⟩ => ⟨h.symm, h ▸ p⟩⟩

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

end Rel.Lang
