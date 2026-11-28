import Rel.Core.Relator
import Rel.Lang.Laws.Cylinder

/-! # Relator instances for `PF` and list (architecture §8.4 step 2, P5 = L)

`Core.Relator` (`Rel/Core/Relator.lean`) is a type constructor with the four laws of B&dM 5.1. The instance of a
polynomial functor `F` is built by recursion on `F` from the constant, identity, `×` and `+` relators, so its four laws
are theirs; `PF.map_den` ties it to the term `PF.map` the elaborator emits. List is the `All2` relator, tied to `mapDen`
by `mapDen_all2`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- `F` as a relator on types: `1` and `const C` are constant relators, `X` the identity, `+` and `×` the relator
    combinators. `F(R)` uses only `rprodMap`, `junc`, `inl`, `inr` and `𝟙`. -/
def PF.relator : {b : Bool} → PF Obj b → Core.Relator
  | _, .one => .const Unit
  | _, .const C => .const C.El
  | _, .X => .idR
  | _, .sum F G _ => .sum F.relator G.relator
  | _, .prod F G _ => .prod F.relator G.relator

/-- `F(X)` at a type `X`. -/
abbrev PF.El {b : Bool} (F : PF Obj b) (X : Type) : Type := F.relator.F X

/-- `F(R)` on relations between types: the denotation of `PF.app` on `Core.Rel`. -/
abbrev PF.mapDen {b : Bool} (F : PF Obj b) {α β : Type} (R : Core.Rel α β) : Core.Rel (F.El α) (F.El β) := F.relator.map R

/-- The element of `F(A)` (an object) that an element of `F` of the elements of `A` stands for. -/
def PF.toEl : {b : Bool} → (F : PF Obj b) → {A : Obj} → F.El A.El → Obj.El (F.app A)
  | _, .one, _, x => x
  | _, .const _, _, x => x
  | _, .X, _, x => x
  | _, .sum F _ _, _, .inl a => .inl (F.toEl a)
  | _, .sum _ G _, _, .inr b => .inr (G.toEl b)
  | _, .prod F G _, _, (a, b) => (F.toEl a, G.toEl b)

theorem PF.toEl_surj : {b : Bool} → (F : PF Obj b) → {A : Obj} → (u : Obj.El (F.app A)) → ∃ x : F.El A.El, F.toEl x = u
  | _, .one, _, u => ⟨u, rfl⟩
  | _, .const _, _, u => ⟨u, rfl⟩
  | _, .X, _, u => ⟨u, rfl⟩
  | _, .sum F _ _, _, .inl a => let ⟨x, h⟩ := F.toEl_surj a; ⟨.inl x, by simp [PF.toEl, h]⟩
  | _, .sum F G _, _, .inr b => let ⟨x, h⟩ := G.toEl_surj b; ⟨.inr x, by simp [PF.toEl, h]⟩
  | _, .prod F G _, _, (a, b) =>
    let ⟨x, h⟩ := F.toEl_surj a; let ⟨y, h'⟩ := G.toEl_surj b; ⟨(x, y), by simp [PF.toEl, h, h']⟩

/-- `⟦F(R)⟧ = F(⟦R⟧)`: the term `PF.map PF.tmAlg F R` relates `toEl x` to `toEl y` exactly when `PF.mapDen F ⟦R⟧`
    relates `x` to `y` (every element of `F(A)` is some `toEl x`, `PF.toEl_surj`). -/
theorem PF.map_den {b : Bool} (F : PF Obj b) {A B : Obj} (R : Tm A B) (ρ : Val) (x : F.El A.El) (y : F.El B.El) :
    (PF.map PF.tmAlg F R).den ρ (F.toEl x) (F.toEl y) ↔ F.mapDen (R.den ρ) x y := by
  induction F with
  | one => exact Iff.rfl
  | const C => exact Iff.rfl
  | X => exact Iff.rfl
  | prod F G _ ihF ihG =>
    obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
    simp only [PF.map, PF.tmAlg, Tm.den, PF.toEl, Core.Rel.rpair, Core.Rel.comp, Core.Rel.graph, exists_eq_left]
    exact and_congr (ihF a c) (ihG b d)
  | sum F G _ ihF ihG =>
    rw [PF.map]
    generalize PF.map PF.tmAlg F R = FM at ihF ⊢
    generalize PF.map PF.tmAlg G R = GM at ihG ⊢
    rcases x with a | b <;> rcases y with c | d <;>
    simp only [PF.tmAlg, Tm.den, PF.toEl, Core.Rel.union, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.graph, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, exists_eq_left', exists_eq_right', false_and, and_false, or_false, false_or,
      exists_false]
    · exact (ihF a c).trans (Core.Rel.sumMap_inl_inl (R := F.mapDen (R.den ρ)) (S := G.mapDen (R.den ρ))).symm
    · exact iff_of_false id (Core.Rel.sumMap_inl_inr (R := F.mapDen (R.den ρ)) (S := G.mapDen (R.den ρ)))
    · exact iff_of_false id (Core.Rel.sumMap_inr_inl (R := F.mapDen (R.den ρ)) (S := G.mapDen (R.den ρ)))
    · exact (ihG b d).trans (Core.Rel.sumMap_inr_inr (R := F.mapDen (R.den ρ)) (S := G.mapDen (R.den ρ))).symm

/-! ### list -/

theorem All2.flip {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : All2 R xs ys) :
    All2 (fun b a => R a b) ys xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem All2.comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {xs : List α} {ys : List β} :
    All2 R xs ys → ∀ {zs : List γ}, All2 S ys zs → All2 (fun a c => ∃ b, R a b ∧ S b c) xs zs := by
  intro h1
  induction h1 with
  | nil => intro zs h2; cases h2; exact .nil
  | cons hr _ ih => intro zs h2; cases h2 with | cons hs ht => exact .cons ⟨_, hr, hs⟩ (ih ht)

/-- list is a relator: `F(R)` is `All2 R` (equal length, related elementwise; `mapDen_all2` ties it to `mapDen`). The
    laws are proved on `All2` directly, because `mapDen_id` `_comp` `_recip` `_mono` are stated at `Obj.El` and a
    relator ranges over every `Type`. -/
def listRelator : Core.Relator where
  F := List
  map R := All2 R
  map_id α := Core.Rel.ext fun xs ys => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h with
      | nil => rfl
      | cons h _ ih => exact h ▸ ih ▸ rfl
    · subst h; induction xs with
      | nil => exact .nil
      | cons x xs ih => exact .cons rfl ih
  map_comp R S := Core.Rel.ext fun xs zs => by
    refine ⟨fun ⟨ys, h1, h2⟩ => ?_, fun h => ?_⟩
    · exact All2.comp h1 h2
    · induction h with
      | nil => exact ⟨[], .nil, .nil⟩
      | cons hr _ ih =>
        obtain ⟨b, hr, hs⟩ := hr
        obtain ⟨ys, h1, h2⟩ := ih
        exact ⟨b :: ys, .cons hr h1, .cons hs h2⟩
  map_mono h := Core.Rel.le_iff.2 fun _ _ hx => All2.mono (fun a b => Core.Rel.le_iff.1 h a b) hx
  map_recip R := Core.Rel.ext fun ys xs => ⟨fun h => All2.flip h, fun h => All2.flip h⟩

theorem mapDen_eq_listRelator {A B : Obj} (T : Core.Rel (Obj.El A) (Obj.El B)) :
    mapDen T = listRelator.map T := Core.Rel.ext (mapDen_all2 T)

end Rel.Lang

