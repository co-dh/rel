module

public import Rel.Core.Relator
public import Rel.Core.RelatorCat
public import Rel.Core.Initial
public import Rel.Lang.Den

@[expose] public section

/-! # Relator instances for `PF` and list (architecture §8.4 step 2, P5 = L)

`Core.Relator` (`Rel/Core/Relator.lean`) is a type constructor with the four laws of B&dM 5.1. The instance of a
polynomial functor `F` is built by recursion on `F` from the constant, identity, `×` and `+` relators, so its four laws
are theirs; `PF.map_den` ties it to the term `PF.map` the elaborator emits. List is the `List.Forall₂` relator, tied to `mapDen`
by `mapDen_all2`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `F(R)` on relations between types: the denotation of `PF.app` on `Core.Rel`. -/
abbrev PF.mapDen {b : Bool} (F : PF Obj b) {α β : Type} (R : _root_.Rel α β) : _root_.Rel (F.El α) (F.El β) := F.relator.map R

theorem PF.toEl_surj : {b : Bool} → (F : PF Obj b) → {A : Obj} → (u : Obj.El (F.app fun _ => A)) → ∃ x : F.El A.El, F.toEl x = u
  | _, .one, _, u => ⟨u, rfl⟩
  | _, .const _, _, u => ⟨u, rfl⟩
  | _, .X _, _, u => ⟨u, rfl⟩
  | _, .sum F G _, _, u => match u with
    | .inl a => let ⟨x, h⟩ := F.toEl_surj a; ⟨Sum.inl x, by subst h; rfl⟩
    | .inr b => let ⟨x, h⟩ := G.toEl_surj b; ⟨Sum.inr x, by subst h; rfl⟩
  | _, .prod F G _, _, u => match u with
    | (a, b) => let ⟨x, h⟩ := F.toEl_surj a; let ⟨y, h'⟩ := G.toEl_surj b; ⟨(x, y), by subst h h'; rfl⟩

/-- `⟦F(R)⟧ = F(⟦R⟧)`: the term `PF.map PF.tmAlg F (fun _ => R)` relates `toEl x` to `toEl y` exactly when `PF.mapDen F ⟦R⟧`
    relates `x` to `y` (every element of `F(A)` is some `toEl x`, `PF.toEl_surj`). -/
theorem PF.map_den {b : Bool} (F : PF Obj b) {A B : Obj} (R : Tm A B) (ρ : Val) (x : F.El A.El) (y : F.El B.El) :
    (PF.map PF.tmAlg F fun _ => R).den ρ (F.toEl x) (F.toEl y) ↔ F.mapDen (R.den ρ) x y := by
  induction F with
  | one => exact Iff.rfl
  | const C => exact Iff.rfl
  | X => exact Iff.rfl
  | prod F G _ ihF ihG =>
    obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
    simp only [PF.map, PF.tmAlg, Tm.den, PF.toEl, Core.Rel.rpair, Relation.Comp, Core.Rel.graph, exists_eq_left]
    exact and_congr (ihF a c) (ihG b d)
  | sum F G _ ihF ihG =>
    rw [PF.map]
    generalize PF.map PF.tmAlg F (fun _ => R) = FM at ihF ⊢
    generalize PF.map PF.tmAlg G (fun _ => R) = GM at ihG ⊢
    rcases x with a | b <;> rcases y with c | d <;>
    simp only [PF.tmAlg, Tm.den, PF.toEl, Pi.sup_apply, sup_Prop_eq, Relation.Comp, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.graph, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, exists_eq_left', exists_eq_right', false_and, and_false, or_false, false_or,
      exists_false]
    · exact (ihF a c).trans (Sum.liftRel_inl_inl (r := F.mapDen (R.den ρ)) (s := G.mapDen (R.den ρ))).symm
    · exact iff_of_false id (Sum.not_liftRel_inl_inr (r := F.mapDen (R.den ρ)) (s := G.mapDen (R.den ρ)))
    · exact iff_of_false id (Sum.not_liftRel_inr_inl (r := F.mapDen (R.den ρ)) (s := G.mapDen (R.den ρ)))
    · exact (ihG b d).trans (Sum.liftRel_inr_inr (r := F.mapDen (R.den ρ)) (s := G.mapDen (R.den ρ))).symm

/-! ### list -/

theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {xs : List α} {ys : List β} :
    List.Forall₂ R xs ys → ∀ {zs : List γ}, List.Forall₂ S ys zs → List.Forall₂ (fun a c => ∃ b, R a b ∧ S b c) xs zs := by
  intro h1
  induction h1 with
  | nil => intro zs h2; cases h2; exact .nil
  | cons hr _ ih => intro zs h2; cases h2 with | cons hs ht => exact .cons ⟨_, hr, hs⟩ (ih ht)

/-- list is a relator: `F(R)` is `List.Forall₂ R` (equal length, related elementwise; `mapDen_all2` ties it to `mapDen`). The
    laws are proved on `List.Forall₂` directly, because `mapDen` is stated at `Obj.El` and a relator ranges over every
    `Type`; a `mapDen` law cites a field through `mapDen_eq_listRelator`. Not reducible: simp would unfold
    `listRelator.map` to `List.Forall₂`, and a generated `d.rel` (`Embed.genRel`) would then no longer read as the
    relator's map. -/
def listRelator : Core.Relator where
  F := List
  map R := List.Forall₂ R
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
    · exact forall₂_comp h1 h2
    · induction h with
      | nil => exact ⟨[], .nil, .nil⟩
      | cons hr _ ih =>
        obtain ⟨b, hr, hs⟩ := hr
        obtain ⟨ys, h1, h2⟩ := ih
        exact ⟨b :: ys, .cons hr h1, .cons hs h2⟩
  map_mono h := fun _ _ hx => by
    induction hx with
    | nil => exact .nil
    | cons hr _ ih => exact .cons (h _ _ hr) ih
  map_recip R := Core.Rel.ext fun ys xs => ⟨fun h => List.Forall₂.flip h, fun h => List.Forall₂.flip h⟩

/-- The list relator takes a map to a map: `list(graph f) = graph (map f)`. -/
theorem forall₂_graph {α β : Type} (f : α → β) : List.Forall₂ (Core.Rel.graph f) = Core.Rel.graph (List.map f) :=
  Core.Rel.ext fun xs ys => by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [Core.Rel.graph]
    | cons x xs ih => cases ys <;> simp [Core.Rel.graph, ih]

-- `gcongr` unifies at reducible transparency, where `listRelator.F α` (not reducible, above) would not meet a `d.rel`'s
-- `(Obj.arr A).El = List A.El`; the hint lets the relator's `map_mono` key the goal without unfolding `listRelator`
unif_hint (α : Type) where
  ⊢ listRelator.F α =?= List α

@[rel_den] theorem mapDen_eq_listRelator {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    mapDen T = listRelator.map T := Core.Rel.ext (mapDen_all2 T)

/-! ### `α = [nil, snoc]` is natural -/

/-- Companion (2.7b) p.13, `F(A, TA)` of the snoc list: `X ↦ 1 + (L X × X)`, the source of `α = [nil, snoc]`
    read as a functor of the element type: `+` of the constant relator `1` and `×` of `L` and the identity, so its
    four laws are theirs. -/
def snocRelator : Core.Relator :=
  Core.BiRelator.sum.comp (Core.Relator.const Unit) (Core.BiRelator.prod.comp listRelator Core.Relator.idR)

/-- Companion (2.7b) p.13, `nil` leg: `nil L(S) = nil`: `L(S)` relates `[]` to `[]` only, the `nil` clause of
    `List.Forall₂`. -/
@[rel_den] theorem nilNat_den {γ α β : Type} (S : _root_.Rel α β) :
    Core.Rel.graph (fun _ : γ => ([] : List α)) ≫ listRelator.map S = Core.Rel.graph fun _ => [] :=
  Core.Rel.ext fun _ ys => by
    simp only [Relation.Comp, Core.Rel.graph, exists_eq_left]
    exact List.forall₂_nil_left_iff

/-- Companion (2.7b) p.13, `cons` leg read on the cons list: `cons L(S) = (S × L(S)) cons`, the `cons` clause
    of `List.Forall₂`. -/
@[rel_den] theorem consNat_den {α β : Type} (S : _root_.Rel α β) :
    Core.Rel.graph (fun p : α × List α => p.1 :: p.2) ≫ listRelator.map S =
      Core.Rel.rprodMap S (listRelator.map S) ≫ Core.Rel.graph fun p : β × List β => p.1 :: p.2 :=
  Core.Rel.ext fun ⟨x, xs⟩ zs => by
    simp only [Relation.Comp, Core.Rel.graph, Core.Rel.rprodMap, exists_eq_left, Prod.exists]
    constructor
    · intro h
      obtain ⟨y, ws, hy, hw, rfl⟩ := List.forall₂_cons_left_iff.1 h
      exact ⟨y, ws, ⟨hy, hw⟩, rfl⟩
    · rintro ⟨y, ws, ⟨hy, hw⟩, rfl⟩
      exact List.Forall₂.cons hy hw

/-- Companion (2.7b) p.13, `snoc` leg: `snoc L(S) = (L(S) × S) snoc`: `L(S)` splits a list at its last
    element, the one pointwise step of `α`'s naturality, since `List.Forall₂` is defined by `cons`. -/
@[rel_den] theorem snocNat_den {α β : Type} (S : _root_.Rel α β) :
    Core.Rel.graph (fun p : List α × α => p.1 ++ [p.2]) ≫ listRelator.map S =
      Core.Rel.rprodMap (listRelator.map S) S ≫ Core.Rel.graph fun p : List β × β => p.1 ++ [p.2] := by
  have hs : ∀ (x : α) (xs : List α) zs, List.Forall₂ S (xs ++ [x]) zs →
      ∃ ws y, List.Forall₂ S xs ws ∧ S x y ∧ zs = ws ++ [y] := by
    intro x xs
    induction xs with
    | nil =>
      intro zs h
      obtain ⟨y, ws, hy, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
      obtain rfl := List.forall₂_nil_left_iff.1 h'
      exact ⟨[], y, List.Forall₂.nil, hy, rfl⟩
    | cons a xs ih =>
      intro zs h
      obtain ⟨b, zs', hb, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
      obtain ⟨ws, y, hw, hy, rfl⟩ := ih zs' h'
      exact ⟨b :: ws, y, List.Forall₂.cons hb hw, hy, rfl⟩
  refine Core.Rel.ext fun ⟨xs, x⟩ zs => ?_
  simp only [Relation.Comp, Core.Rel.graph, Core.Rel.rprodMap, exists_eq_left, Prod.exists]
  exact ⟨fun h => let ⟨ws, y, hw, hy, e⟩ := hs x xs zs h; ⟨ws, y, ⟨hw, hy⟩, e⟩,
    fun ⟨ws, y, ⟨hw, hy⟩, e⟩ => e ▸ List.rel_append hw (List.Forall₂.cons hy List.Forall₂.nil)⟩

/-- `α = [nil, snoc] : 1 + (L X × X) ⟶ L X` is natural (AOP 2.7, companion (2.7b) p.13):
    `(𝟙 + (L(S) × S)) α = α L(S)`, `+` distributing over the junction and each leg natural. -/
def alphaNat : Core.Relator.NatTrans snocRelator listRelator where
  app X := Core.Rel.graph (Sum.elim (fun _ => []) fun p : List X × X => p.1 ++ [p.2])
  naturality {X Y} S := calc
    Sum.LiftRel (𝟙 Unit) (Core.Rel.rprodMap (listRelator.map S) S) ≫
        Core.Rel.graph (Sum.elim (fun _ => []) fun p : List Y × Y => p.1 ++ [p.2])
      = Core.Rel.junc (𝟙 Unit ≫ Core.Rel.inl) (Core.Rel.rprodMap (listRelator.map S) S ≫ Core.Rel.inr) ≫
          Core.Rel.junc (Core.Rel.graph fun _ : Unit => ([] : List Y))
            (Core.Rel.graph fun p : List Y × Y => p.1 ++ [p.2]) := by
        rw [Core.Rel.junc_inl_inr_eq_liftRel, Core.Rel.junc_graph]
    _ = Core.Rel.junc (𝟙 Unit ≫ Core.Rel.graph fun _ : Unit => ([] : List Y))
          (Core.Rel.rprodMap (listRelator.map S) S ≫ Core.Rel.graph fun p : List Y × Y => p.1 ++ [p.2]) :=
        Core.Rel.sumMap_junc ..
    _ = Core.Rel.junc ((Core.Rel.graph fun _ : Unit => ([] : List X)) ≫ listRelator.map S)
          ((Core.Rel.graph fun p : List X × X => p.1 ++ [p.2]) ≫ listRelator.map S) := by
        rw [Relation.eq_comp, nilNat_den, snocNat_den]
    _ = Core.Rel.graph (Sum.elim (fun _ => []) fun p : List X × X => p.1 ++ [p.2]) ≫ listRelator.map S := by
        rw [← Core.Rel.junc_comp, Core.Rel.junc_graph]

/-! ### membership `∋ᶠ` (architecture §8.4 step 3) -/

theorem junc_inl {α β γ : Type} {R : _root_.Rel α γ} {S : _root_.Rel β γ} {a : α} {c : γ} :
    Core.Rel.junc R S (.inl a) c ↔ R a c :=
  ⟨fun h => h.elim (fun ⟨_, h, hR⟩ => by cases h; exact hR) (fun ⟨_, h, _⟩ => by cases h), fun h => Or.inl ⟨a, rfl, h⟩⟩

theorem junc_inr {α β γ : Type} {R : _root_.Rel α γ} {S : _root_.Rel β γ} {b : β} {c : γ} :
    Core.Rel.junc R S (.inr b) c ↔ S b c :=
  ⟨fun h => h.elim (fun ⟨_, h, _⟩ => by cases h) (fun ⟨_, h, hS⟩ => by cases h; exact hS), fun h => Or.inr ⟨b, rfl, h⟩⟩

/-- `∋ᶠ : F(X) ⟶ X`, `F(X)` to the elements of `X` it holds: `X` ↦ `𝟙`; `1` and `const` ↦ `𝟘`; `F₁×F₂` ↦
    `π₁ ∋ᶠ¹ ∪ π₂ ∋ᶠ²`; `F₁+F₂` ↦ `[∋ᶠ¹, ∋ᶠ²]`. -/
def PF.mem : {b : Bool} → (F : PF Obj b) → (T : Type) → _root_.Rel (F.El T) T
  | _, .one, _ => Bot.bot
  | _, .const _, _ => Bot.bot
  | _, .X _, T => @Eq T
  | _, .sum F G _, T => Core.Rel.junc (F.mem T) (G.mem T)
  | _, .prod F G _, T =>
    max (Relation.Comp (Core.Rel.graph Prod.fst) (F.mem T)) (Relation.Comp (Core.Rel.graph Prod.snd) (G.mem T))

/-- `∋ᶠ` of the composite `F(T(X))`, `F` over lists: `∋ᶠ ∋`. -/
def PF.memT {b : Bool} (F : PF Obj b) (X : Type) : _root_.Rel (F.El (List X)) X := Relation.Comp (F.mem (List X)) (listMem X)

/-- `T(R) ∋ ≤ ∋ R`: lax naturality of list membership. -/
theorem listMem_lax {X Y : Type} (R : _root_.Rel X Y) :
    Relation.Comp (listRelator.map R) (listMem Y) ≤ Relation.Comp (listMem X) R := by
  refine fun xs y hxy => ?_
  obtain ⟨ys, h, hy⟩ := hxy
  induction h with
  | nil => exact absurd hy (List.not_mem_nil)
  | cons hr _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨w, hw, hR⟩ := ih hy
      exact ⟨w, List.mem_cons_of_mem _ hw, hR⟩

/-- **`F(R) ∋ᶠ ≤ ∋ᶠ R`**: `∋ᶠ` is lax natural, `F ⇝ id`. -/
theorem PF.mem_lax {b : Bool} (F : PF Obj b) {X Y : Type} (R : _root_.Rel X Y) :
    Relation.Comp (F.mapDen R) (F.mem Y) ≤ Relation.Comp (F.mem X) R := by
  induction F with
  | one => exact fun _ _ ⟨_, _, h⟩ => False.elim h
  | const C => exact fun _ _ ⟨_, _, h⟩ => False.elim h
  | X => exact fun x y ⟨b, hb, hy⟩ => by obtain rfl := hy; exact ⟨x, rfl, hb⟩
  | prod F G _ ihF ihG =>
    refine fun x y ⟨b, hb, hy⟩ => ?_
    rcases hy with ⟨c, hc, hm⟩ | ⟨c, hc, hm⟩
    · obtain rfl := hc
      obtain ⟨z, hz, hR⟩ := ihF x.1 y ⟨_, hb.1, hm⟩
      exact ⟨z, Or.inl ⟨x.1, rfl, hz⟩, hR⟩
    · obtain rfl := hc
      obtain ⟨z, hz, hR⟩ := ihG x.2 y ⟨_, hb.2, hm⟩
      exact ⟨z, Or.inr ⟨x.2, rfl, hz⟩, hR⟩
  | sum F G _ ihF ihG =>
    refine fun x y ⟨b, hb, hy⟩ => ?_
    rcases x with a | a <;> rcases b with c | c
    · obtain ⟨z, hz, hR⟩ := ihF a y ⟨c, Sum.liftRel_inl_inl.1 hb, junc_inl.1 hy⟩
      exact ⟨z, junc_inl.2 hz, hR⟩
    · exact (Sum.not_liftRel_inl_inr hb).elim
    · exact (Sum.not_liftRel_inr_inl hb).elim
    · obtain ⟨z, hz, hR⟩ := ihG a y ⟨c, Sum.liftRel_inr_inr.1 hb, junc_inr.1 hy⟩
      exact ⟨z, junc_inr.2 hz, hR⟩

/-- The membership of the list relator (B&dM p.148): `∋` is lax natural, and `T(Q)` keeps a list whose members all
    pass the coreflexive `Q`. -/
def listMembership : Core.Membership listRelator where
  mem := listMem
  lax := listMem_lax
  all {_ Q} hQ s t h := by
    obtain ⟨rfl, hd⟩ := h
    refine List.forall₂_same.2 fun x hx => ?_
    obtain ⟨z, _, hq⟩ := hd x hx
    obtain rfl := hQ z x hq
    exact hq

/-- `flatten ∋ = ∋ ∋` (`List.mem_flatten`): the list monad's join meets `listMembership`, a member of the flattening is
    a member of a member. -/
theorem listMem_flatten (X : Type) :
    Core.Rel.graph List.flatten ≫ Rel.Lang.listMem X = Rel.Lang.listMem (List X) ≫ Rel.Lang.listMem X :=
  Core.Rel.ext fun xss x => by simp only [Relation.Comp, Core.Rel.graph, exists_eq_left]; exact List.mem_flatten

open CategoryTheory in
/-- `∋ : T ⇝ id` as an `OplaxTrans` of the strict pseudofunctors of `listRelator` and `idR`. -/
def listMemTrans : Oplax.OplaxTrans listRelator.toStrict.toOplax Core.Relator.idR.toStrict.toOplax :=
  listMembership.toOplax

open CategoryTheory in
/-- `F(T(R)) ∋ᶠ ∋ ≤ ∋ᶠ ∋ R`: `∋ᶠ` at `T(R)` then `∋`, the `vcomp` of `F ∘ T ⇝ T` and `T ⇝ id`. -/
theorem PF.memT_lax {b : Bool} (F : PF Obj b) {X Y : Type} (R : _root_.Rel X Y) :
    Relation.Comp (F.mapDen (listRelator.map R)) (F.memT Y) ≤ Relation.Comp (F.memT X) R :=
  leOfHom (((Core.laxNat (F.relator.comp listRelator) listRelator (fun X => F.mem (List X)) (fun R => F.mem_lax (listRelator.map R))).vcomp
    listMemTrans).naturality (a := X) (b := Y) (Bicategory.InducedBicategory.mkHom R)).hom

/-! ### locality: `F(R)` at `a` reads `R` only at the points `a ∋ᶠ` -/

/-- **Locality of `F(R)`**: if `R` and `S` agree at the points `a ∋ᶠ`, then `F(R)` and `F(S)` agree at `a`. -/
theorem PF.mapDen_local {b : Bool} (F : PF Obj b) {X Y : Type} (R S : _root_.Rel X Y) (a : F.El X)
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
    · exact (Sum.liftRel_inl_inl.trans (ihF a (fun x hx => h x (junc_inl.2 hx)) c)).trans
        Sum.liftRel_inl_inl.symm
    · exact iff_of_false Sum.not_liftRel_inl_inr Sum.not_liftRel_inl_inr
    · exact iff_of_false Sum.not_liftRel_inr_inl Sum.not_liftRel_inr_inl
    · exact (Sum.liftRel_inr_inr.trans (ihG a (fun x hx => h x (junc_inr.2 hx)) c)).trans
        Sum.liftRel_inr_inr.symm

/-- Locality of the composite `F(T(R))`: it reads `R` only at the points `a ∋ᶠ ∋`. -/
theorem PF.memT_local {b : Bool} (F : PF Obj b) {X Y : Type} (R S : _root_.Rel X Y) (a : F.El (List X))
    (h : ∀ x, F.memT X a x → ∀ y, R x y ↔ S x y) (b : F.El (List Y)) :
    F.mapDen (listRelator.map R) a b ↔ F.mapDen (listRelator.map S) a b :=
  F.mapDen_local _ _ a (fun l hl _ => List.Forall₂.local_iff fun x hx y => h x ⟨l, hl, hx⟩ y) b

/-- The membership `∋ᶠ` of a polynomial relator (B&dM p.148: the rows for `1`, `const`, `X`, `+`, `×`): lax natural
    (`PF.mem_lax`), and `F(Q)` keeps an `s` whose members all pass `Q`, since `F(Q)` and `F(𝟙)` agree there
    (`PF.mapDen_local`). -/
def PF.membership {b : Bool} (F : PF Obj b) : Core.Membership F.relator where
  mem := F.mem
  lax := F.mem_lax
  all {B Q} hQ s t h := by
    obtain ⟨rfl, hd⟩ := h
    have hid : F.relator.map (@Eq B) s s := by rw [F.relator.map_id]
    refine (F.mapDen_local Q Eq s (fun x hx y => ⟨hQ x y, fun hxy => ?_⟩) s).2 hid
    obtain ⟨z, _, hq⟩ := hd x hx
    obtain rfl := hQ z x hq
    exact hxy ▸ hq

end Rel.Lang

