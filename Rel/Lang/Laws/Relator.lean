module

public import Rel.Core.Relator
public import Rel.Lang.Den

@[expose] public section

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
  | _, .sum F G _, _, x => match x with
    | .inl a => .inl (F.toEl a)
    | .inr b => .inr (G.toEl b)
  | _, .prod F G _, _, x => match x with
    | (a, b) => (F.toEl a, G.toEl b)

theorem PF.toEl_surj : {b : Bool} → (F : PF Obj b) → {A : Obj} → (u : Obj.El (F.app A)) → ∃ x : F.El A.El, F.toEl x = u
  | _, .one, _, u => ⟨u, rfl⟩
  | _, .const _, _, u => ⟨u, rfl⟩
  | _, .X, _, u => ⟨u, rfl⟩
  | _, .sum F G _, _, u => match u with
    | .inl a => let ⟨x, h⟩ := F.toEl_surj a; ⟨Sum.inl x, by simp [PF.toEl, h]⟩
    | .inr b => let ⟨x, h⟩ := G.toEl_surj b; ⟨Sum.inr x, by simp [PF.toEl, h]⟩
  | _, .prod F G _, _, u => match u with
    | (a, b) => let ⟨x, h⟩ := F.toEl_surj a; let ⟨y, h'⟩ := G.toEl_surj b; ⟨(x, y), by simp [PF.toEl, h, h']⟩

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
  map_mono h := Core.Rel.le_iff.2 fun _ _ hx => by
    induction hx with
    | nil => exact .nil
    | cons hr _ ih => exact .cons (Core.Rel.le_iff.1 h _ _ hr) ih
  map_recip R := Core.Rel.ext fun ys xs => ⟨fun h => All2.flip h, fun h => All2.flip h⟩

theorem mapDen_eq_listRelator {A B : Obj} (T : Core.Rel (Obj.El A) (Obj.El B)) :
    mapDen T = listRelator.map T := Core.Rel.ext (mapDen_all2 T)

/-! ### membership `∋ᶠ` (architecture §8.4 step 3) -/

theorem junc_inl {α β γ : Type} {R : Core.Rel α γ} {S : Core.Rel β γ} {a : α} {c : γ} :
    Core.Rel.junc R S (.inl a) c ↔ R a c :=
  ⟨fun h => h.elim (fun ⟨_, h, hR⟩ => by cases h; exact hR) (fun ⟨_, h, _⟩ => by cases h), fun h => Or.inl ⟨a, rfl, h⟩⟩

theorem junc_inr {α β γ : Type} {R : Core.Rel α γ} {S : Core.Rel β γ} {b : β} {c : γ} :
    Core.Rel.junc R S (.inr b) c ↔ S b c :=
  ⟨fun h => h.elim (fun ⟨_, h, _⟩ => by cases h) (fun ⟨_, h, hS⟩ => by cases h; exact hS), fun h => Or.inr ⟨b, rfl, h⟩⟩

/-- `∋` at lists: a list to its members. -/
def listMem (X : Type) : Core.Rel (List X) X := fun xs x => x ∈ xs

/-- `∋ᶠ : F(X) ⟶ X`, `F(X)` to the elements of `X` it holds: `X` ↦ `𝟙`; `1` and `const` ↦ `𝟘`; `F₁×F₂` ↦
    `π₁ ∋ᶠ¹ ∪ π₂ ∋ᶠ²`; `F₁+F₂` ↦ `[∋ᶠ¹, ∋ᶠ²]`. -/
def PF.mem : {b : Bool} → (F : PF Obj b) → (T : Type) → Core.Rel (F.El T) T
  | _, .one, _ => Core.Rel.zero
  | _, .const _, _ => Core.Rel.zero
  | _, .X, T => Core.Rel.id T
  | _, .sum F G _, T => Core.Rel.junc (F.mem T) (G.mem T)
  | _, .prod F G _, T =>
    Core.Rel.union (Core.Rel.comp (Core.Rel.graph Prod.fst) (F.mem T)) (Core.Rel.comp (Core.Rel.graph Prod.snd) (G.mem T))

/-- `∋ᶠ` of the composite `F(T(X))`, `F` over lists: `∋ᶠ ∋`. -/
def PF.memT {b : Bool} (F : PF Obj b) (X : Type) : Core.Rel (F.El (List X)) X := Core.Rel.comp (F.mem (List X)) (listMem X)

/-- `T(R) ∋ ⊑ ∋ R`: lax naturality of list membership. -/
theorem listMem_lax {X Y : Type} (R : Core.Rel X Y) :
    Core.Rel.comp (listRelator.map R) (listMem Y) ⊑ Core.Rel.comp (listMem X) R := by
  refine Core.Rel.le_iff.2 fun xs y hxy => ?_
  obtain ⟨ys, h, hy⟩ := hxy
  induction h with
  | nil => exact absurd hy (List.not_mem_nil)
  | cons hr _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨w, hw, hR⟩ := ih hy
      exact ⟨w, List.mem_cons_of_mem _ hw, hR⟩

/-- **`F(R) ∋ᶠ ⊑ ∋ᶠ R`**: `∋ᶠ` is lax natural, `F ⇝ id`. -/
theorem PF.mem_lax {b : Bool} (F : PF Obj b) {X Y : Type} (R : Core.Rel X Y) :
    Core.Rel.comp (F.mapDen R) (F.mem Y) ⊑ Core.Rel.comp (F.mem X) R := by
  induction F with
  | one => exact Core.Rel.le_iff.2 fun _ _ ⟨_, _, h⟩ => False.elim h
  | const C => exact Core.Rel.le_iff.2 fun _ _ ⟨_, _, h⟩ => False.elim h
  | X => exact Core.Rel.le_iff.2 fun x y ⟨b, hb, hy⟩ => by obtain rfl := hy; exact ⟨x, rfl, hb⟩
  | prod F G _ ihF ihG =>
    refine Core.Rel.le_iff.2 fun x y ⟨b, hb, hy⟩ => ?_
    rcases hy with ⟨c, hc, hm⟩ | ⟨c, hc, hm⟩
    · obtain rfl := hc
      obtain ⟨z, hz, hR⟩ := Core.Rel.le_iff.1 ihF x.1 y ⟨_, hb.1, hm⟩
      exact ⟨z, Or.inl ⟨x.1, rfl, hz⟩, hR⟩
    · obtain rfl := hc
      obtain ⟨z, hz, hR⟩ := Core.Rel.le_iff.1 ihG x.2 y ⟨_, hb.2, hm⟩
      exact ⟨z, Or.inr ⟨x.2, rfl, hz⟩, hR⟩
  | sum F G _ ihF ihG =>
    refine Core.Rel.le_iff.2 fun x y ⟨b, hb, hy⟩ => ?_
    rcases x with a | a <;> rcases b with c | c
    · obtain ⟨z, hz, hR⟩ := Core.Rel.le_iff.1 ihF a y ⟨c, Core.Rel.sumMap_inl_inl.1 hb, junc_inl.1 hy⟩
      exact ⟨z, junc_inl.2 hz, hR⟩
    · exact (Core.Rel.sumMap_inl_inr hb).elim
    · exact (Core.Rel.sumMap_inr_inl hb).elim
    · obtain ⟨z, hz, hR⟩ := Core.Rel.le_iff.1 ihG a y ⟨c, Core.Rel.sumMap_inr_inr.1 hb, junc_inr.1 hy⟩
      exact ⟨z, junc_inr.2 hz, hR⟩

/-- `F(T(R)) ∋ᶠ ∋ ⊑ ∋ᶠ ∋ R`: lax naturality of the composite's membership, from `PF.mem_lax` at `T(R)` and `listMem_lax`. -/
theorem PF.memT_lax {b : Bool} (F : PF Obj b) {X Y : Type} (R : Core.Rel X Y) :
    Core.Rel.comp (F.mapDen (listRelator.map R)) (F.memT Y) ⊑ Core.Rel.comp (F.memT X) R := by
  refine Core.Rel.le_iff.2 fun x y ⟨b, hb, c, hc, hy⟩ => ?_
  obtain ⟨z, hz, hall⟩ := Core.Rel.le_iff.1 (F.mem_lax (listRelator.map R)) x c ⟨b, hb, hc⟩
  obtain ⟨w, hw, hR⟩ := Core.Rel.le_iff.1 (listMem_lax R) z y ⟨c, hall, hy⟩
  exact ⟨w, ⟨z, hz, hw⟩, hR⟩

/-! ### locality: `F(R)` at `a` reads `R` only at the points `a ∋ᶠ` -/

/-- **Locality of `F(R)`**: if `R` and `S` agree at the points `a ∋ᶠ`, then `F(R)` and `F(S)` agree at `a`. -/
theorem PF.mapDen_local {b : Bool} (F : PF Obj b) {X Y : Type} (R S : Core.Rel X Y) (a : F.El X)
    (h : ∀ x, F.mem X a x → ∀ y, R x y ↔ S x y) (b : F.El Y) : F.mapDen R a b ↔ F.mapDen S a b := by
  induction F with
  | one => exact Iff.rfl
  | const C => exact Iff.rfl
  | X => exact h a rfl b
  | prod F G _ ihF ihG =>
    exact and_congr (ihF a.1 (fun x hx => h x (Or.inl ⟨a.1, rfl, hx⟩)) b.1)
      (ihG a.2 (fun x hx => h x (Or.inr ⟨a.2, rfl, hx⟩)) b.2)
  | sum F G _ ihF ihG =>
    rcases a with a | a <;> rcases b with c | c
    · exact (Core.Rel.sumMap_inl_inl.trans (ihF a (fun x hx => h x (junc_inl.2 hx)) c)).trans
        Core.Rel.sumMap_inl_inl.symm
    · exact iff_of_false Core.Rel.sumMap_inl_inr Core.Rel.sumMap_inl_inr
    · exact iff_of_false Core.Rel.sumMap_inr_inl Core.Rel.sumMap_inr_inl
    · exact (Core.Rel.sumMap_inr_inr.trans (ihG a (fun x hx => h x (junc_inr.2 hx)) c)).trans
        Core.Rel.sumMap_inr_inr.symm

/-- Locality of the composite `F(T(R))`: it reads `R` only at the points `a ∋ᶠ ∋`. -/
theorem PF.memT_local {b : Bool} (F : PF Obj b) {X Y : Type} (R S : Core.Rel X Y) (a : F.El (List X))
    (h : ∀ x, F.memT X a x → ∀ y, R x y ↔ S x y) (b : F.El (List Y)) :
    F.mapDen (listRelator.map R) a b ↔ F.mapDen (listRelator.map S) a b :=
  F.mapDen_local _ _ a (fun l hl _ => All2.local_iff fun x hx y => h x ⟨l, hl, hx⟩ y) b

end Rel.Lang

