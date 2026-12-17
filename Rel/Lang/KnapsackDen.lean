import Rel.Programs.Knapsack
import Rel.Lang.PreludeLeanDen
import Mathlib.Data.List.Sublists

/-! # Den bridge of the knapsack (AOP §8.4): Theorem 8.2 at its data

The pointwise facts `thinningFold` needs at `Rel.Programs.knapsack` (as `DetabDen` for detab): the readings of
`nil`, `snoc`, `cpr`, the `BinThin` data `knapThin` and the body split `knapBody`, giving `knapThinning`. -/

namespace Rel.Programs.knapsack
open Rel Rel.Prog Rel.Prelude

/-- `nil` relates anything to the empty array. -/
theorem nilIff {B C : Obj} (q : B.El) (l : C.L.El) : (nil : B ⟶ C.L) q l ↔ l = [] := by
  simp only [nil, rel_den, rel_hom]; exact Iff.rfl
/-- `snoc` appends the item. -/
theorem snocIff {B : Obj} (p : (B.L × B).El) (l : B.L.El) : (snoc : B.L × B ⟶ B.L) p l ↔ l = p.1 ++ [p.2] := by
  unfold snoc cat; rw [Prog.snocRow]; simp [Row.snoc, Core.Rel.graph]


/-- `cpr(ps, a) = [(p, a) ∣ p ← ps]`, the loop read as a map. -/
theorem cprRow (xss : Item.L.L.El) (a : Item.El) (l : (Item.L × Item).L.El) :
    (cpr : Item.L.L × Item ⟶ (Item.L × Item).L) (xss, a) l ↔ l = xss.map (·, a) := by
  have hT : ∀ (s : ((Item.L × Item).L × Item).El) (ps : Item.L.El) w,
      (⟨⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩⟩ ≫ snoc, π₁ ≫ π₂⟩ : ((Item.L × Item).L × Item) × Item.L ⟶ (Item.L × Item).L × Item) (s, ps) w ↔
        w = (s.1 ++ [(ps, s.2)], s.2) := fun s ps w => by
    simp [pair, π₁, π₂, Core.Rel.rpair, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, Relation.Comp, snocIff, Prod.ext_iff]
  have hf : ∀ (acc : (Item.L × Item).L.El) (zs : Item.L.L.El),
      zs.foldl (fun s ps => (s.1 ++ [(ps, s.2)], s.2)) (acc, a) = (acc ++ zs.map (·, a), a) := by
    intro acc zs
    induction zs generalizing acc with
    | nil => simp
    | cons z zs ih => simp [List.foldl, ih]
  unfold cpr
  rw [loopRow]
  constructor
  · rintro ⟨⟨⟨acc0, a0⟩, ys⟩, hseed, w, hloop, hw⟩
    simp [pair, π₁, π₂, Core.Rel.rpair, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, nilIff] at hseed hw
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hseed
    have hl := (Lang.loopDen_foldl hT _ _ _).1 hloop
    rw [hf] at hl
    subst hl
    simpa using hw
  · rintro rfl
    refine ⟨(([], a), xss), ?_, _, (Lang.loopDen_foldl hT _ _ _).2 rfl, ?_⟩
    · simp [pair, π₁, π₂, Core.Rel.rpair, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, nilIff]
    · rw [hf]; simp [π₁, Core.Rel.π₁, Core.Rel.graph]

/-- the specification step's body as a Lean function: `[nil, snoc]` -/
abbrev f₁ : Unit ⊕ (Item.L.El × Item.El) → Item.L.El := Sum.elim (fun _ => []) fun p => p.1 ++ [p.2]
abbrev f₂ : Unit ⊕ (Item.L.El × Item.El) → Item.L.El := Sum.elim (fun _ => []) Prod.fst

/-- companion (8.4.2a), knap-body-split (p.95-96; B&dM p.206): the fold's step `cpr ⟨h₁,h₂⟩ merge(R) thinL(Q)` refines
    Theorem 8.2's body `cpL (L f₁ filter p₁, L f₂ filter p₂) merge(R) thinL(Q)` at `knapThin`'s `f₁ p₁`, `f₂ p₂`; the empty
    case is `[[]]`, which `hnil` lets the filter keep. -/
theorem knapBody (hnil : (nil : Obj.one ⟶ Item.L) ≫ within = nil) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hR1 : 𝟙 ≤ R)
    (hR : R ≫ R ≤ R) (hc : ⊤ ≤ R ⊔ R°) :
    (Lang.foldH (E := Item) (V := Item.L.L) (ran (nil ≫ τ ≫ elems : Obj.one ⟶ Item.L.L)) step : _root_.Rel _ _) ≤
      (Lang.listSnocCp Item).cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph f₁) ≫ Core.Sorting.spec.filter within)
        (Core.listRelator.map (Core.Rel.graph f₂) ≫ Core.Sorting.spec.filter 𝟙) ≫
      Core.Sorting.spec.merge R ≫ Core.Sorting.spec.thinL Q := by
  have hτ : ∀ (q : Obj.one.El) m, (nil ≫ τ ≫ elems : Obj.one ⟶ Item.L.L) q m ↔ m = [[]] := fun q m => by
    unfold τ; rw [tauRow]; simp [Relation.Comp, Core.Rel.graph, nilIff]
  rintro (u | ⟨xss, a⟩) m h
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, ran] at h
    obtain ⟨q, l, hl, s, hs, he⟩ := h
    obtain rfl : m = [[]] := (hτ q m).1 ⟨l, hl, s, hs, he⟩
    have hw : within ([] : Item.L.El) [] := by
      have h0 : ((nil : Obj.one ⟶ Item.L) ≫ within) () [] := by rw [hnil]; exact (nilIff (B := Obj.one) (C := Item) () []).2 rfl
      obtain ⟨y, hy, hw⟩ := h0
      obtain rfl := (nilIff _ y).1 hy
      exact hw
    refine ⟨[Sum.inl u], rfl, ([[]], [[]]), ⟨⟨[[]], List.Forall₂.cons rfl .nil, List.Sublist.refl _, fun x => ?_⟩,
      ⟨[[]], List.Forall₂.cons rfl .nil, List.Sublist.refl _, fun x => ?_⟩⟩, [[], []],
      ⟨List.Perm.refl _, fun _ _ => List.pairwise_pair.2 (hR1 _ _ rfl)⟩, List.sublist_cons_self _ _, fun x hx => ?_⟩
    · simp only [List.mem_singleton]
      exact ⟨fun h => ⟨h, h ▸ hw⟩, And.left⟩
    · exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
    · obtain rfl : x = [] := by simpa using hx
      exact ⟨[], List.mem_singleton_self _, hQ1 _ _ rfl⟩
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp] at h
    obtain ⟨_, he, hst⟩ := h
    obtain rfl := Sum.inr_injective he.symm
    obtain ⟨l, hl, ⟨u, v⟩, ⟨⟨w, hw, hwu⟩, hv⟩, k, hk, hm⟩ := (hst : (cpr ≫ ⟨h₁, h₂⟩ ≫ merge R ≫ thinL Q) _ _)
    obtain rfl := (cprRow xss a l).1 hl
    have hp : (within : Item.L ⟶ Item.L) ≤ 𝟙 := inf_le_left
    refine ⟨xss.map fun ps => Sum.inr (ps, a), rfl, (u, v), ⟨⟨w, ?_, filterSpec hp _ _ hwu⟩, ⟨v, ?_, List.Sublist.refl _, fun x => ⟨fun h => ⟨h, rfl⟩, And.left⟩⟩⟩, k,
      mergeSpec hR hc _ _ hk, thinLSpec hQ1 hQ _ _ hm⟩
    · refine List.forall₂_map_left_iff.2 ((List.forall₂_map_left_iff.1 (hw : List.Forall₂ _ _ _)).imp fun x y h => ?_)
      rw [snocIff] at h
      subst h
      rfl
    · refine List.forall₂_map_left_iff.2 ((List.forall₂_map_left_iff.1 (hv : List.Forall₂ _ _ _)).imp fun x y h => ?_)
      exact h

/-- The specification's algebra `[nil, snoc within ∪ π₁]` is `knapThin`'s `f₁p₁ ∪ f₂p₂` (Theorem 8.2's premise). -/
theorem knapAlg : (Lang.foldH (E := Item) (V := Item.L) (ran (nil : Obj.one ⟶ Item.L)) S : _root_.Rel _ _) =
    Core.Rel.graph f₁ ≫ within ⊔ Core.Rel.graph f₂ ≫ 𝟙 := by
  funext s m
  apply propext
  rcases s with u | ⟨xs, a⟩
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, ran, nilIff]
    constructor
    · rintro rfl
      exact Or.inr rfl
    · rintro (⟨y, hy, hw⟩ | h)
      · exact (domLeId _ _ _ hw).symm.trans hy
      · exact h
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, S]
    constructor
    · rintro ⟨_, he, h⟩
      obtain rfl := Sum.inr_injective he
      rcases h with ⟨z, hz, hw⟩ | h
      · exact Or.inl ⟨z, (snocIff _ _).1 hz, hw⟩
      · exact Or.inr h
    · rintro (⟨z, hz, hw⟩ | h)
      · exact ⟨_, rfl, Or.inl ⟨z, (snocIff _ _).2 hz, hw⟩⟩
      · exact ⟨_, rfl, Or.inr h⟩

/-- `f₁p₁` is monotonic on `Q`, from `hm` (a lighter, more valuable packing still fits after `snoc`). -/
theorem knapMono (hQ1 : 𝟙 ≤ Q) (hm : (Q × 𝟙) ≫ snoc ≫ within ≤ snoc ≫ within ≫ Q) :
    (Lang.foldF Item).relator.map Q ≫ (Core.Rel.graph f₁ ≫ within) ≤ (Core.Rel.graph f₁ ≫ within) ≫ Q := by
  rintro s m ⟨t, hst, y, hy, hw⟩
  rcases s with u | ⟨xs, a⟩ <;> rcases t with v | ⟨ys, b⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : y = [] := hy
    obtain rfl := domLeId _ _ _ hw
    exact ⟨[], ⟨[], rfl, hw⟩, hQ1 _ _ rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨z, hz, w, hzw, hwm⟩ := hm _ _ ⟨(ys, b), Sum.liftRel_inr_inr.1 hst, y, (snocIff _ _).2 hy, hw⟩
    exact ⟨w, ⟨z, (snocIff _ _).1 hz, hzw⟩, hwm⟩

/-- The data of Theorem 8.2 at the knapsack (companion (8.4.1a), B&dM p.206): `f₁p₁ = [nil, snoc] within`, `f₂p₂ = [nil, π₁]`,
    sorted by `R`, thinned by `Q`; the book's premises are the arguments. -/
def knapThin (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hR1 : 𝟙 ≤ R) (hR : R ≫ R ≤ R) (hc : ⊤ ≤ R ⊔ R°)
    (hm : (Q × 𝟙) ≫ snoc ≫ within ≤ snoc ≫ within ≫ Q) (ho : (R × 𝟙) ≤ snoc ≫ R ≫ snoc°) :
    Core.BinThin (Lang.foldF Item).relator Item.L.El where
  f₁ := f₁
  f₂ := f₂
  p₁ := within
  p₂ := 𝟙
  le := R
  Q := Q
  R := R
  hp₁ := domLeId _
  hp₂ := le_rfl
  Q_refl := hQ1
  Q_trans := hQ
  Q_le_R := inf_le_left
  R_trans := hR
  mono₁ := knapMono hQ1 hm
  mono₂ := by
    rintro s m ⟨t, hst, y, hy, rfl⟩
    rcases s with u | ⟨xs, a⟩ <;> rcases t with v | ⟨ys, b⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
    · subst hy
      exact ⟨[], ⟨[], rfl, rfl⟩, hQ1 _ _ rfl⟩
    · exact (Sum.not_liftRel_inl_inr hst).elim
    · exact (Sum.not_liftRel_inr_inl hst).elim
    · obtain ⟨hq, -⟩ := Sum.liftRel_inr_inr.1 hst
      subst hy
      exact ⟨xs, ⟨xs, rfl, rfl⟩, hq⟩
  le_refl := hR1
  le_trans := hR
  le_conn := hc
  ord₁ := by
    rintro s t hst
    rcases s with u | ⟨xs, a⟩ <;> rcases t with v | ⟨ys, b⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
    · exact ⟨[], rfl, [], hR1 _ _ rfl, rfl⟩
    · exact (Sum.not_liftRel_inl_inr hst).elim
    · exact (Sum.not_liftRel_inr_inl hst).elim
    · obtain ⟨z, hz, w, hzw, hwt⟩ := ho _ _ (Sum.liftRel_inr_inr.1 hst)
      exact ⟨z, (snocIff _ _).1 hz, w, hzw, (snocIff _ _).1 hwt⟩
  ord₂ := by
    rintro s t hst
    rcases s with u | ⟨xs, a⟩ <;> rcases t with v | ⟨ys, b⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
    · exact ⟨[], rfl, [], hR1 _ _ rfl, rfl⟩
    · exact (Sum.not_liftRel_inl_inr hst).elim
    · exact (Sum.not_liftRel_inr_inl hst).elim
    · obtain ⟨hr, -⟩ := Sum.liftRel_inr_inr.1 hst
      exact ⟨xs, rfl, ys, hr, rfl⟩

/-- The packings `⦇nil, S⦈` of a list are among its sublists, so finitely many: `Λ⦇nil, S⦈` is entire, the premise
    `dom (Λ ⦇e, S⦈) = 𝟙` of `thinningFold` in the set model. -/
theorem knapDom : dom (Λ (⦇nil, S⦈ : Item.L ⟶ Item.L)) = 𝟙 := by
  have sub : (⦇nil, S⦈ : Item.L ⟶ Item.L) ≤ fun l m => m.Sublist l := by
    show Lang.foldDen _ _ ≤ _
    rw [Lang.foldDen_eq_fold]
    refine Core.Rel.mu_le ?_
    rintro l m ⟨s, hs, t, ht, hm⟩
    rcases s with ⟨⟩ | ⟨(xs : List Item.El), (a : Item.El)⟩ <;> rcases t with ⟨⟩ | ⟨(ys : List Item.El), (b : Item.El)⟩ <;>
      simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at ht
    · rw [knapAlg] at hm
      rcases hm with ⟨y, rfl, hw⟩ | ⟨y, rfl, rfl⟩
      · obtain rfl := domLeId _ _ _ hw
        exact List.nil_sublist _
      · exact List.nil_sublist _
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · obtain ⟨hsub, hab⟩ := Sum.liftRel_inr_inr.1 ht
      obtain rfl : b = a := hab.symm
      obtain rfl : l = xs ++ [b] := hs
      rw [knapAlg] at hm
      rcases hm with ⟨y, rfl, hw⟩ | ⟨y, rfl, rfl⟩
      · obtain rfl := domLeId _ _ _ hw
        exact hsub.append (List.Sublist.refl _)
      · exact hsub.trans (List.sublist_append_left _ _)
  exact lamBoundEntire fun l => ⟨l.sublists, fun m h => List.mem_sublists.2 (sub l m h)⟩

/-- companion (8.4.1a) step 2 with the body split (knap-laws, knap-body-split, p.95-96; B&dM p.206): the thinned fold
    refines the specification fold, Theorem 8.2 on snoc arrays (`thinningFold` at `listSnoc`) at `knapThin`, its algebra
    `knapAlg` and its body `knapBody`; `knapDom` discharges the set model's premise. -/
theorem knapThinning (hnil : (nil : Obj.one ⟶ Item.L) ≫ within = nil) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hR1 : 𝟙 ≤ R)
    (hR : R ≫ R ≤ R) (hc : ⊤ ≤ R ⊔ R°) (hm : (Q × 𝟙) ≫ snoc ≫ within ≤ snoc ≫ within ≫ Q)
    (ho : (R × 𝟙) ≤ snoc ≫ R ≫ snoc°) :
    (⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R : Item.L ⟶ Item.L) ≤ Λ ⦇nil, S⦈ ≫ est R :=
  calc (⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R : Item.L ⟶ Item.L)
      = 𝟙 ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R := Relation.eq_comp.symm
    _ ≤ Λ ⦇nil, S⦈ ≫ est R :=
      thinningFold (X := Item.L) (A := Item.L) (Lang.listSnoc Item) (Lang.listSnocCp Item) (knapThin hQ1 hQ hR1 hR hc hm ho)
        𝟙 _ _ _ _ (Lang.foldDen_eq_fold _ _) (Lang.foldDen_eq_fold _ _) knapAlg
        (le_of_eq (by rw [Core.Relator.map_id, Relation.comp_eq]))
        (by rw [Relation.eq_comp]; exact Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (knapBody hnil hQ1 hQ hR1 hR hc)))
        knapDom

end Rel.Programs.knapsack
