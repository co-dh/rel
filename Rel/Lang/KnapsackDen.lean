import Rel.Programs.Knapsack
import Rel.Lang.PreludeLeanDen
import Mathlib.Data.List.Sublists
import Rel.Lang.Laws.Ysum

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

/-- The knapsack's invariant: every item non-negative, the integer totals of the values and of the weights inside
    `Num.U` (`0…60`), so `value`, `weight` are those totals and no partial sum wraps. -/
def Inv (l : Item.L.El) : Prop :=
  (∀ i ∈ l, 0 ≤ i.1.toInt ∧ 0 ≤ i.2.toInt) ∧ Lang.ysum (l.map Prod.fst) ≤ 60 ∧ Lang.ysum (l.map Prod.snd) ≤ 60

theorem ysum_sub {m l : List Int64} (h : m.Sublist l) (hl : ∀ y ∈ l, 0 ≤ y.toInt) : Lang.ysum m ≤ Lang.ysum l := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [Lang.ysum_cons]; have := hl a (by simp); have := ih fun y hy => hl y (by simp [hy]); omega
  | cons_cons a _ ih =>
    rw [Lang.ysum_cons, Lang.ysum_cons]; have := ih fun y hy => hl y (by simp [hy]); omega

/-- `Inv` is closed under sublists: a packing of an invariant list is invariant. -/
theorem inv_sublist {m l : Item.L.El} (h : m.Sublist l) (hl : Inv l) : Inv m :=
  ⟨fun i hi => hl.1 i (h.subset hi),
   (ysum_sub (h.map _) fun y hy => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact (hl.1 i hi).1).trans hl.2.1,
   (ysum_sub (h.map _) fun y hy => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact (hl.1 i hi).2).trans hl.2.2⟩

theorem valueIff (l : Item.L.El) (v : Num.El) : (value : Item.L ⟶ Num) l v ↔ Lang.sumDen .i64 (l.map Prod.fst) v := by
  unfold value
  simp only [rel_den, rel_hom]
  rw [← sumAt_long]
  constructor
  · rintro ⟨m, hm, hs⟩
    have e : m = l.map Prod.fst := by
      clear hs
      induction hm with
      | nil => rfl
      | cons h _ ih => exact congrArg₂ List.cons h ih
    subst e
    exact hs
  · intro hs
    refine ⟨l.map Prod.fst, ?_, hs⟩
    clear hs
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons rfl ih

theorem weightIff (l : Item.L.El) (v : Num.El) : (weight : Item.L ⟶ Num) l v ↔ Lang.sumDen .i64 (l.map Prod.snd) v := by
  unfold weight
  simp only [rel_den, rel_hom]
  rw [← sumAt_long]
  constructor
  · rintro ⟨m, hm, hs⟩
    have e : m = l.map Prod.snd := by
      clear hs
      induction hm with
      | nil => rfl
      | cons h _ ih => first | exact congrArg₂ List.cons h ih
    subst e
    exact hs
  · intro hs
    refine ⟨l.map Prod.snd, ?_, hs⟩
    clear hs
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons rfl ih

theorem leqIff (a b : Num.El) :
    (leq Num.U : Num ⟶ Num) a b ↔ (0 ≤ a.toInt ∧ a.toInt ≤ 60) ∧ (0 ≤ b.toInt ∧ b.toInt ≤ 60) ∧ a ≤ b := by
  unfold leq Num.U
  simp only [rel_den, rel_hom, Lang.ordRelDen, Bool.false_eq_true, ↓reduceIte]
  rw [Lang.leqDen_iff]
  simp [Core.Rel.corefl, Lang.leAt]

/-- On an invariant list `value` is the integer total of the values. -/
theorem valueInv {l : Item.L.El} (hl : Inv l) (v : Num.El) :
    (value : Item.L ⟶ Num) l v ↔ v.toInt = Lang.ysum (l.map Prod.fst) := by
  have h0 : ∀ y ∈ l.map Prod.fst, 0 ≤ y.toInt := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact (hl.1 i hi).1
  rw [valueIff, Lang.sumDen_nn h0]
  have := hl.2.1
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem weightInv {l : Item.L.El} (hl : Inv l) (v : Num.El) :
    (weight : Item.L ⟶ Num) l v ↔ v.toInt = Lang.ysum (l.map Prod.snd) := by
  have h0 : ∀ y ∈ l.map Prod.snd, 0 ≤ y.toInt := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact (hl.1 i hi).2
  rw [weightIff, Lang.sumDen_nn h0]
  have := hl.2.2
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem withinIff (l l' : Item.L.El) : (within : Item.L ⟶ Item.L) l l' ↔
    l' = l ∧ ∃ x, (weight : Item.L ⟶ Num) l x ∧ (0 ≤ x.toInt ∧ x.toInt ≤ 60) ∧ x ≤ 10 := by
  unfold within w
  simp [dom, Relation.Comp, leqIff, Singleton.singleton, lit]
  constructor
  · rintro ⟨rfl, h, -⟩; exact And.intro rfl h
  · rintro ⟨rfl, h⟩; exact And.intro rfl (And.intro h h)

/-- On an invariant list `within` keeps it when its integer weight is at most the capacity. -/
theorem withinInv {l : Item.L.El} (hl : Inv l) (l' : Item.L.El) :
    (within : Item.L ⟶ Item.L) l l' ↔ l' = l ∧ Lang.ysum (l.map Prod.snd) ≤ 10 := by
  have h10 : (10 : Int64).toInt = 10 := by decide
  have h0 : 0 ≤ Lang.ysum (l.map Prod.snd) := Lang.ysum_nonneg fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact (hl.1 i hi).2
  have h60 := hl.2.2
  rw [withinIff]
  constructor
  · rintro ⟨rfl, x, hx, -, hle⟩
    have e := (weightInv hl x).1 hx
    have := Int64.le_iff_toInt_le.1 hle
    exact And.intro rfl (by omega)
  · rintro ⟨e', h⟩
    subst e'
    have e := Int64.toInt_ofInt_of_le (n := Lang.ysum (l'.map Prod.snd)) (by omega) (by omega)
    exact And.intro rfl ⟨_, (weightInv hl _).2 e, And.intro (by omega) (by omega), Int64.le_iff_toInt_le.2 (by omega)⟩

/-- The packings `⦇nil, f⦈` of a list, `f` keeping or dropping the item, are among its sublists. -/
theorem foldSub {f : Item.L × Item ⟶ Item.L} (hf : ∀ p m, f p m → m = p.1 ++ [p.2] ∨ m = p.1) :
    (⦇nil, f⦈ : Item.L ⟶ Item.L) ≤ fun l m => m.Sublist l := by
  show Lang.foldDen _ _ ≤ _
  rw [Lang.foldDen_eq_fold]
  refine Core.Rel.mu_le ?_
  rintro l m ⟨s, hs, t, ht, hm⟩
  rcases s with ⟨⟩ | ⟨(xs : List Item.El), (a : Item.El)⟩ <;> rcases t with ⟨⟩ | ⟨(ys : List Item.El), (b : Item.El)⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at ht
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, ran, nilIff] at hm
    subst hm
    exact List.nil_sublist _
  · exact (Sum.not_liftRel_inl_inr ht).elim
  · exact (Sum.not_liftRel_inr_inl ht).elim
  · obtain ⟨hsub, hab⟩ := Sum.liftRel_inr_inr.1 ht
    obtain rfl : b = a := hab.symm
    obtain rfl : l = xs ++ [b] := hs
    simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp] at hm
    obtain ⟨q, hq, hfq⟩ := hm
    obtain rfl := Sum.inr_injective hq
    rcases hf _ _ hfq with rfl | rfl
    · exact hsub.append (List.Sublist.refl _)
    · exact hsub.trans (List.sublist_append_left _ _)

/-- the invariant as a coreflexive -/
def D : Item.L ⟶ Item.L := Core.Rel.corefl Inv

/-- `D` is `α°`-closed on snoc arrays: the prefix of an invariant list is invariant. -/
theorem knapInvClosed : D ≫ (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≤
    D ≫ (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map D := by
  rintro l s ⟨l', hD, hs⟩
  simp only [D, Core.Rel.corefl, Core.Rel.graph, flip] at hD hs
  obtain ⟨rfl, hl⟩ := hD
  subst hs
  refine ⟨_, And.intro rfl hl, s, rfl, ?_⟩
  rcases s with u | ⟨p, a⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR]
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr (And.intro (And.intro rfl (inv_sublist (List.sublist_append_left _ _) hl)) rfl)

/-- `D ⊓ within`: an invariant packing within the capacity. -/
theorem TIff (y m : Item.L.El) : ((D ⊓ within : Item.L ⟶ Item.L)) y m ↔ m = y ∧ Inv y ∧ Lang.ysum (y.map Prod.snd) ≤ 10 := by
  show D y m ∧ within y m ↔ _
  simp only [D, Core.Rel.corefl]
  constructor
  · rintro ⟨⟨rfl, hy⟩, hw⟩
    exact And.intro rfl (And.intro hy ((withinInv hy _).1 hw).2)
  · rintro ⟨rfl, hy, h⟩
    exact And.intro (And.intro rfl hy) ((withinInv hy _).2 (And.intro rfl h))

/-- A step `f` below `g` on what an invariant input reaches (the item `a` after a packing `ys` that `Fd` relates to
    the prefix `xs`) gives the premise of `fold_corefl_le` at `D`. -/
theorem knapStepLe {f g : Item.L × Item ⟶ Item.L} {Fd : _root_.Rel Item.L.El Item.L.El}
    (hfg : ∀ xs ys a m, Inv (xs ++ [a]) → Fd xs ys → f (ys, a) m → g (ys, a) m) :
    D ≫ (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map Fd ≫
        Lang.foldH (E := Item) (V := Item.L) (ran (nil : Obj.one ⟶ Item.L)) f ≤
      (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map Fd ≫
        Lang.foldH (E := Item) (V := Item.L) (ran (nil : Obj.one ⟶ Item.L)) g := by
  rintro l m ⟨l', hD, s, hs, t, ht, hm⟩
  simp only [D, Core.Rel.corefl, Core.Rel.graph, flip] at hD hs
  obtain ⟨rfl, hl⟩ := hD
  subst hs
  refine ⟨s, rfl, t, ht, ?_⟩
  rcases s with u | ⟨xs, a⟩ <;> rcases t with v | ⟨ys, b⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at ht
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp] at hm ⊢
    exact hm
  · exact (Sum.not_liftRel_inl_inr ht).elim
  · exact (Sum.not_liftRel_inr_inl ht).elim
  · obtain ⟨hxy, hab⟩ := Sum.liftRel_inr_inr.1 ht
    obtain rfl : a = b := hab
    simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp] at hm ⊢
    obtain ⟨q, hq, hfq⟩ := hm
    obtain rfl := Sum.inr_injective hq
    exact ⟨_, rfl, hfg xs ys a m hl hxy hfq⟩

/-- On invariant inputs a fold `⦇nil, f⦈` may use any `g` that `f` is below on the sublists: `fold_corefl_le` at
    `D`, the packings of `⦇nil, g⦈` being sublists (`foldSub`). -/
theorem knapFoldLe {f g : Item.L × Item ⟶ Item.L} (hg : ∀ p m, g p m → m = p.1 ++ [p.2] ∨ m = p.1)
    (hfg : ∀ xs ys a m, Inv (xs ++ [a]) → ys.Sublist xs → f (ys, a) m → g (ys, a) m) :
    (D ≫ ⦇nil, f⦈ : Item.L ⟶ Item.L) ≤ D ≫ ⦇nil, g⦈ := by
  have hsub := foldSub hg
  change Lang.foldDen (ran nil) g ≤ _ at hsub
  show D ≫ Lang.foldDen _ _ ≤ D ≫ Lang.foldDen _ _
  rw [Lang.foldDen_eq_fold] at hsub
  rw [Lang.foldDen_eq_fold, Lang.foldDen_eq_fold]
  rintro l m ⟨l', hD, hm⟩
  have hD' := hD
  simp only [D, Core.Rel.corefl] at hD'
  obtain ⟨rfl, -⟩ := hD'
  exact ⟨l, hD, Core.InitialAlgebra.fold_corefl_le (Lang.listSnoc Item) D _ _ knapInvClosed
    (knapStepLe fun xs ys a m hl hxy hf => hfg xs ys a m hl (hsub xs ys hxy) hf) l m ⟨l, hD, hm⟩⟩

theorem SIff (p : (Item.L × Item).El) (m : Item.L.El) :
    (S : Item.L × Item ⟶ Item.L) p m ↔ (∃ y, (snoc : Item.L × Item ⟶ Item.L) p y ∧ within y m) ∨ m = p.1 := by
  show (∃ y, _ ∧ _) ∨ _ ↔ _
  simp only [π₁, Core.Rel.π₁, Core.Rel.graph]

theorem SSub (p : (Item.L × Item).El) (m : Item.L.El) (h : (S : Item.L × Item ⟶ Item.L) p m) :
    m = p.1 ++ [p.2] ∨ m = p.1 := by
  rcases (SIff p m).1 h with ⟨y, hy, hw⟩ | h
  · obtain rfl := domLeId _ _ _ hw
    exact Or.inl ((snocIff _ _).1 hy)
  · exact Or.inr h

/-- the knapsack's step on invariant packings, `snoc (D ⊓ within) ∪ π₁` -/
theorem STIff (p : (Item.L × Item).El) (m : Item.L.El) :
    (snoc ≫ (D ⊓ within) ⊔ π₁ : Item.L × Item ⟶ Item.L) p m ↔
      (∃ y, (snoc : Item.L × Item ⟶ Item.L) p y ∧ (D ⊓ within : Item.L ⟶ Item.L) y m) ∨ m = p.1 := by
  show (∃ y, _ ∧ _) ∨ _ ↔ _
  simp only [π₁, Core.Rel.π₁, Core.Rel.graph]

/-- On invariant inputs the specification fold may keep its packings invariant:
    `D ⦇nil, snoc (D ⊓ within) ∪ π₁⦈ = D ⦇nil, S⦈`, `knapFoldLe` both ways. -/
@[rel law] theorem knapFoldInv : (D ≫ ⦇nil, snoc ≫ (D ⊓ within) ⊔ π₁⦈ : Item.L ⟶ Item.L) = D ≫ ⦇nil, S⦈ := by
  apply le_antisymm
  · refine knapFoldLe SSub fun xs ys a m _ _ h => ?_
    rcases (STIff _ _).1 h with ⟨y, hy, hT⟩ | h
    · exact (SIff _ _).2 (Or.inl ⟨y, hy, hT.2⟩)
    · exact (SIff _ _).2 (Or.inr h)
  · refine knapFoldLe (fun p m h => ?_) fun xs ys a m hl hys h => ?_
    · rcases (STIff p m).1 h with ⟨y, hy, hT⟩ | h
      · obtain ⟨rfl, -⟩ := (TIff _ _).1 hT
        exact Or.inl ((snocIff _ _).1 hy)
      · exact Or.inr h
    · rcases (SIff _ _).1 h with ⟨y, hy, hw⟩ | h
      · have e := (snocIff _ _).1 hy
        have hy' : Inv y := inv_sublist (e ▸ hys.append (List.Sublist.refl [a])) hl
        exact (STIff _ _).2 (Or.inl ⟨y, hy, (TIff _ _).2 ((withinInv hy' _).1 hw |>.imp id fun h => And.intro hy' h)⟩)
      · exact (STIff _ _).2 (Or.inr h)

theorem inv_nil : Inv [] := by simp [Inv, Lang.ysum]

/-- the empty packing is invariant and within the capacity: `nil (D ⊓ within) = nil` -/
@[rel law] theorem knapNilT : (nil ≫ (D ⊓ within) : Obj.one ⟶ Item.L) = nil := by
  funext u m
  apply propext
  constructor
  · rintro ⟨y, hy, hT⟩
    obtain rfl := (nilIff _ _).1 hy
    obtain ⟨rfl, -⟩ := (TIff _ _).1 hT
    exact (nilIff _ _).2 rfl
  · intro hm
    obtain rfl := (nilIff _ _).1 hm
    exact ⟨[], (nilIff _ _).2 rfl, (TIff _ _).2 (And.intro rfl (And.intro inv_nil (by simp [Lang.ysum])))⟩

/-- a packing that is invariant and fits extends one that is (the items being non-negative):
    `snoc (D ⊓ within) = ((D ⊓ within) × 𝟙) snoc (D ⊓ within)` -/
@[rel law] theorem knapSnocT : (snoc ≫ (D ⊓ within) : Item.L × Item ⟶ Item.L) = ((D ⊓ within) × 𝟙) ≫ snoc ≫ (D ⊓ within) := by
  funext p m
  apply propext
  rcases p with ⟨xs, a⟩
  simp only [Relation.Comp, prod, Core.Rel.rprodMap, snocIff]
  constructor
  · rintro ⟨_, rfl, hT⟩
    obtain ⟨e, hl, hw⟩ := (TIff _ _).1 hT
    have hx : Inv xs := inv_sublist (List.sublist_append_left _ _) hl
    have ha := (hl.1 a (by simp)).2
    simp only [List.map_append, List.map_cons, List.map_nil, Lang.ysum_snoc] at hw
    exact ⟨(xs, a), And.intro ((TIff _ _).2 (And.intro rfl (And.intro hx (by omega)))) rfl, _, rfl, hT⟩
  · rintro ⟨⟨ys, b⟩, ⟨hT, rfl⟩, _, rfl, hT'⟩
    obtain ⟨rfl, -⟩ := (TIff _ _).1 hT
    exact ⟨_, rfl, hT'⟩

theorem subseqSub (p : (Item.L × Item).El) (m : Item.L.El) (h : (snoc ⊔ π₁ : Item.L × Item ⟶ Item.L) p m) :
    m = p.1 ++ [p.2] ∨ m = p.1 := by
  rcases h with h | h
  · exact Or.inl ((snocIff _ _).1 h)
  · simp only [π₁, Core.Rel.π₁, Core.Rel.graph] at h
    exact Or.inr h

/-- the packings of an invariant list are invariant: `D subseq within = D subseq (D ⊓ within)` -/
@[rel law] theorem subInv : (D ≫ subseq ≫ within : Item.L ⟶ Item.L) = D ≫ subseq ≫ (D ⊓ within) := by
  funext l m
  apply propext
  have hs := foldSub subseqSub
  constructor
  · rintro ⟨l', hD, y, hy, hw⟩
    have hD' := hD
    simp only [D, Core.Rel.corefl] at hD'
    obtain ⟨rfl, hl⟩ := hD'
    have hy' := inv_sublist (hs l y hy) hl
    exact ⟨l, hD, y, hy, (TIff _ _).2 (((withinInv hy' _).1 hw).imp id fun h => And.intro hy' h)⟩
  · rintro ⟨l', hD, y, hy, hT⟩
    exact ⟨l', hD, y, hy, hT.2⟩

/-- every item of the instances `X`, each once (`(5,4)` is in two) -/
def allItems : List Item.El := [(6, 5), (5, 4), (4, 6), (3, 3), (7, 4), (2, 2), (9, 8), (1, 9), (5, 5), (5, 6), (5, 4)]

/-- the test data meets the invariant: non-negative items, value total 52, weight total 56 -/
theorem allInv : Inv allItems := by unfold Inv; decide

theorem ysum_perm {a b : List Int64} (h : a.Perm b) : Lang.ysum a = Lang.ysum b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [Lang.ysum_cons, Lang.ysum_cons, ih]
  | swap x y l => rw [Lang.ysum_cons, Lang.ysum_cons, Lang.ysum_cons, Lang.ysum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem inv_perm {m l : Item.L.El} (h : m.Perm l) (hl : Inv l) : Inv m :=
  ⟨fun i hi => hl.1 i (h.subset hi),
   by rw [ysum_perm (h.map _)]; exact hl.2.1, by rw [ysum_perm (h.map _)]; exact hl.2.2⟩

theorem xInvP (k : K.El) (l : Item.L.El) (hx : (X : K ⟶ Item.L) k l) : Inv l := by
  unfold X at hx
  simp only [rel_den, rel_hom] at hx
  obtain ⟨hp, hm⟩ := (Lang.lamDen_iff _ _ _).1 hx
  have hsub : l ⊆ allItems := fun b hb => by
    have h := (hm b).1 hb
    simp [Insert.insert, Singleton.singleton, lit] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [allItems]
  have hn : l.Nodup := hp.imp fun {a b} h e => by subst e; exact Obj.lt_irrefl _ _ h
  obtain ⟨m, hperm, hs⟩ := hn.subperm hsub
  exact inv_perm hperm.symm (inv_sublist hs allInv)

/-- the test data is invariant: `X D = X` -/
@[rel law] theorem xInv : (X ≫ D : K ⟶ Item.L) = X := by
  funext k l
  apply propext
  constructor
  · rintro ⟨l', hx, hD⟩
    simp only [D, Core.Rel.corefl] at hD
    obtain ⟨rfl, -⟩ := hD
    exact hx
  · intro hx
    exact ⟨l, hx, And.intro rfl (xInvP k l hx)⟩

/-- The packings `⦇nil, S⦈` of a list are among its sublists, so finitely many: `Λ⦇nil, S⦈` is entire, the premise
    `dom (Λ ⦇e, S⦈) = 𝟙` of `thinningFold` in the set model. -/
theorem knapDom : dom (Λ (⦇nil, S⦈ : Item.L ⟶ Item.L)) = 𝟙 := by
  exact lamBoundEntire fun l => ⟨l.sublists, fun m h => List.mem_sublists.2 (foldSub SSub l m h)⟩

/-- companion (8.4.1a) step 2 with the body split (knap-laws, knap-body-split, p.95-96; B&dM p.206): the thinned fold
    refines the specification fold, Theorem 8.2 on snoc arrays (`thinningFold` at `listSnoc`) at `knapThin`, its algebra
    `knapAlg` and its body `knapBody`; `knapDom` discharges the set model's premise. -/
@[rel law] theorem knapThinning (hnil : (nil : Obj.one ⟶ Item.L) ≫ within = nil) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hR1 : 𝟙 ≤ R)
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
