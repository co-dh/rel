import Rel.Lang.Laws.AopA5_5
import Rel.Lang.Laws.AopA10_4_Tex
import Rel.Lang.Laws.MssShape
import Rel.Lang.Laws.Cylinder
import Rel.Lang.PreludeRows

/-! # List as the initial algebra of `1 + E × X`: the right fold's laws (`doc/list-as-fix.zh.typ` §4, LF-2)

`α ⦇h⦈ʳ = G(𝟙,⦇h⦈ʳ) h` at `α = [nil, cons]`, read through its two components, then fusion, the type functor and the
product law the `consNat` calc cites. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- `nil ⦇[e,S]⦈ʳ = e`. -/
theorem Tm.foldrNil_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} (ρ : Val) :
    (Tm.comp (Tm.nil : Tm .one (.arr E)) (Tm.foldr (Tm.ran e) S)).den ρ = e.den ρ := by
  funext u w
  apply propext
  simp only [Tm.nil, Tm.den, Prim.den_nilRow, Core.Rel.comp, Core.Rel.graph, nilDen]
  constructor
  · rintro ⟨xs, rfl, h⟩
    obtain ⟨a, ha⟩ := (foldrDen_empty _ _ w).1 h
    obtain ⟨rfl, m, hm⟩ := (Tm.ran_den' ρ e a w).1 ha
    exact hm
  · intro h
    exact ⟨[], rfl, (foldrDen_empty _ _ w).2 ⟨w, (Tm.ran_den' ρ e w w).2 ⟨rfl, u, h⟩⟩⟩

/-- `cons ⦇[e,S]⦈ʳ = (𝟙×⦇[e,S]⦈ʳ) S`. -/
theorem Tm.foldrCons_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} (ρ : Val) :
    (Tm.comp (Tm.prim (rowOf "cons") : Tm (.prod E (.arr E)) (.arr E)) (Tm.foldr (Tm.ran e) S)).den ρ =
      (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr (Tm.foldr (Tm.ran e) S))) S).den ρ := by
  funext p w
  apply propext
  obtain ⟨x, xs⟩ := p
  simp only [Tm.den, Prim.den_cons, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id]
  constructor
  · rintro ⟨_, rfl, h⟩
    obtain ⟨u, hu, hS⟩ := (foldrDen_cons _ _ _ _ w).1 h
    exact ⟨(x, u), ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, hu⟩⟩, hS⟩
  · rintro ⟨_, ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, hu⟩⟩, hS⟩
    exact ⟨_, rfl, (foldrDen_cons _ _ _ _ w).2 ⟨_, hu, hS⟩⟩

/-- The right fold satisfies its own defining equation (the converse of `Tm.foldrUP_den`). -/
theorem Tm.foldr_cancel_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} (ρ : Val) :
    (Tm.foldr (Tm.ran e) S).den ρ = (Tm.join (.comp (Tm.closedNil E).conv e)
      (.comp (.comp (.prim (rowOf "uncons")) (.pair (.comp .outl .id) (.comp .outr (Tm.foldr (Tm.ran e) S)))) S)).den ρ := by
  have h := ((foldrUP (E := E) (V := V) ((Tm.ran e).den ρ) (S.den ρ) _).2 rfl)
  simpa only [foldrStep, ↓foldSeed_den, ↓pairComp_den, Tm.den, Prim.den_uncons, Core.Rel.comp_assoc] using h

/-- Fusion for the right fold: `⦇[e,S]⦈ʳ T = ⦇[e',S']⦈ʳ` when `e T = e'` and `S T = (𝟙×T) S'`. -/
theorem Tm.foldr_fusion_den {E V W : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} {e' : Tm .one W}
    {S' : Tm (.prod E W) W} {T : Tm V W} (ρ : Val) (he : (Tm.comp e T).den ρ = e'.den ρ)
    (hS : (Tm.comp S T).den ρ = (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr T)) S').den ρ) :
    (Tm.comp (Tm.foldr (Tm.ran e) S) T).den ρ = (Tm.foldr (Tm.ran e') S').den ρ := by
  refine Tm.foldrUP_den (X := Tm.comp (Tm.foldr (Tm.ran e) S) T) ρ ?_
  refine (congrArg (· ≫ T.den ρ) (Tm.foldr_cancel_den (e := e) (S := S) ρ)).trans ?_
  have hS' : S.den ρ ≫ T.den ρ = rprodMap (𝟙 _) (T.den ρ) ≫ S'.den ρ := by
    have h : S.den ρ ≫ T.den ρ = (Tm.pair (.comp .outl .id) (.comp .outr T)).den ρ ≫ S'.den ρ := hS
    rw [pairComp_den] at h; exact h
  simp only [↓pairComp_den, Tm.den, Core.Rel.union_comp, Core.Rel.comp_assoc] at he ⊢
  rw [he, hS', ← Core.Rel.comp_assoc ((𝟙 _).rprodMap _), Core.Rel.rprodMap_comp, Core.Rel.id_comp]

/-- `F(S) = ⦇[nil, (S×𝟙)cons]⦈ʳ`: the row `mapRow` is the type functor of the list. -/
theorem Tm.typeFunctor_den {A B : Obj} (ρ : Val) (S : Tm A B) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S) =
      Tm.den ρ (Tm.foldr (Tm.ran (Tm.nil : Tm .one (.arr B)))
        (Tm.comp (Tm.pair (.comp .outl S) (.comp .outr .id)) (Tm.prim (rowOf "cons")))) := by
  have hstep : (Tm.comp (Tm.pair (.comp .outl S) (.comp .outr .id)) (Tm.prim (rowOf "cons") : Tm (.prod B (.arr B)) (.arr B))).den ρ =
      Core.Rel.rprodMap (S.den ρ) (𝟙 _) ≫ graph fun p : Obj.El (.prod B (.arr B)) => p.1 :: p.2 := by
    have hc : (Tm.prim (rowOf "cons") : Tm (.prod B (.arr B)) (.arr B)).den ρ = graph fun p : Obj.El (.prod B (.arr B)) => p.1 :: p.2 := by
      show Prim.den (rowOf "cons") _ _ [] = _
      rw [Prim.den_cons]; funext p q; refine propext ?_
      simp only [Core.Rel.graph]
    rw [Tm.den, pairComp_den, hc]; rfl
  have hL : Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S) = mapDen (S.den ρ) := by
    simp only [Tm.den, Tm.argDen, Prim.den_mapRow]
  rw [hL]
  change mapDen (S.den ρ) = foldrDen _ _
  rw [hstep]
  refine funext fun xs => funext fun w => propext ?_
  unfold mapDen
  refine (foldrDen_congr_inv (I := fun _ => True) (J := fun _ => True) _ _ _ _ ?_ (fun _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => Iff.rfl) xs (fun _ _ => trivial) w)
  intro u
  rw [Tm.ran_seed_iff]
  show (∃ a, graph (fun _ => ([] : List B.El)) a u) ↔ ∃ t, (Tm.nil : Tm .one (.arr B)).den ρ t u
  simp only [Tm.nil, Tm.den, Prim.den_nilRow, nilDen]
  exact ⟨fun ⟨_, h⟩ => ⟨(), h⟩, fun ⟨_, h⟩ => ⟨u, h⟩⟩

/-- `(𝟙×B)(A×𝟙) = A×B`. -/
theorem Tm.prodCross_den {P P' Q Q' : Obj} (ρ : Val) (A : Tm P P') (B : Tm Q Q') :
    Tm.den ρ (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr B)) (Tm.pair (.comp .outl A) (.comp .outr .id))) =
      Tm.den ρ (Tm.pair (.comp .outl A) (.comp .outr B)) := by
  change (Tm.pair (.comp .outl .id) (.comp .outr B)).den ρ ≫ (Tm.pair (.comp .outl A) (.comp .outr .id)).den ρ = _
  rw [pairComp_den, pairComp_den, pairComp_den, Core.Rel.rprodMap_comp]
  simp only [Tm.den, Core.Rel.id_comp, Core.Rel.comp_id]

/-- `All2 R` of an append splits along it. -/
theorem All2.split_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {w : List β}, All2 R (l₁ ++ l₂) w → ∃ w₁ w₂, w = w₁ ++ w₂ ∧ All2 R l₁ w₁ ∧ All2 R l₂ w₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ w h; exact ⟨[], w, rfl, .nil, by simpa using h⟩
  | cons x l ih =>
    intro l₂ w h
    cases h with
    | cons h1 h2 =>
      obtain ⟨w₁, w₂, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: w₁, w₂, rfl, .cons h1 h3, h4⟩

/-- `(F(S)×F(S)) cat = cat F(S)`: `cat` is natural. -/
theorem Tm.catNat_den {A B : Obj} (ρ : Val) (S : Tm A B) :
    Tm.den ρ (Tm.comp (Tm.pair (.comp .outl ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))
        (.comp .outr ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))) (Tm.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))) =
      Tm.den ρ (Tm.comp (Tm.prim (rowOf "cat") : Tm (.prod (.arr A) (.arr A)) (.arr A)) ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S)) := by
  funext p w
  apply propext
  obtain ⟨xs, ys⟩ := p
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_cat, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩, rfl⟩
    exact ⟨_, rfl, (mapDen_all2 _ _ _).2 (All2.append ((mapDen_all2 _ _ _).1 h1) ((mapDen_all2 _ _ _).1 h2))⟩
  · rintro ⟨_, rfl, h⟩
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := All2.split_append ((mapDen_all2 _ _ _).1 h)
    exact ⟨(w₁, w₂), ⟨⟨_, rfl, (mapDen_all2 _ _ _).2 h1⟩, ⟨_, rfl, (mapDen_all2 _ _ _).2 h2⟩⟩, rfl⟩

/-- `concat = ⦇[nil, cat]⦈`: the row `concat` is the left fold of the row `cat` from the seed `ran(nil)` the prelude
    elaborates (a coreflexive on `[]`); `foldDen` asks only that the seed have a source, so it agrees with `nil`. -/
theorem Tm.concatFold_den {B : Obj} (ρ : Val) :
    Tm.den ρ (Tm.fold (Tm.ran (Tm.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.nil : Tm .one (.arr B))))
      (Tm.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))) =
      Tm.den ρ (Tm.prim (rowOf "concat") : Tm (.arr (.arr B)) (.arr B)) := by
  funext xss ys
  apply propext
  refine Iff.trans ?_ (Tm.concatDef_row ρ xss ys)
  simp only [Tm.concatDef, Tm.den]
  rw [foldDen_iff, foldDen_iff]
  refine exists_congr fun l => exists_congr fun hl => and_congr_left' ?_
  simp only [Tm.ran_den', Tm.nil, Tm.den, Prim.den_nilRow, nilDen, Core.Rel.graph]
  simp [Core.Rel.comp, Core.Rel.recip, Core.Rel.graph]
  exact fun _ => ⟨⟨0, by simp⟩, trivial⟩

end Rel.Lang
