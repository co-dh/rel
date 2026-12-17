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
theorem knapAlg (W : Item.L ⟶ Item.L) (hW : W ≤ 𝟙) :
    (Lang.foldH (E := Item) (V := Item.L) (ran (nil : Obj.one ⟶ Item.L)) (snoc ≫ W ⊔ π₁) : _root_.Rel _ _) =
    Core.Rel.graph f₁ ≫ W ⊔ Core.Rel.graph f₂ ≫ 𝟙 := by
  funext s m
  apply propext
  rcases s with u | ⟨xs, a⟩
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, ran, nilIff]
    constructor
    · rintro rfl
      exact Or.inr rfl
    · rintro (⟨y, hy, hw⟩ | h)
      · exact (hW _ _ hw).symm.trans hy
      · exact h
  · simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp]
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
theorem knapMono (Q W : Item.L ⟶ Item.L) (hW : W ≤ 𝟙) (hQ1 : 𝟙 ≤ Q) (hm : (Q × 𝟙) ≫ snoc ≫ W ≤ snoc ≫ W ≫ Q) :
    (Lang.foldF Item).relator.map Q ≫ (Core.Rel.graph f₁ ≫ W) ≤ (Core.Rel.graph f₁ ≫ W) ≫ Q := by
  rintro s m ⟨t, hst, y, hy, hw⟩
  rcases s with u | ⟨xs, a⟩ <;> rcases t with v | ⟨ys, b⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : y = [] := hy
    obtain rfl := hW _ _ hw
    exact ⟨[], ⟨[], rfl, hw⟩, hQ1 _ _ rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨z, hz, w, hzw, hwm⟩ := hm _ _ ⟨(ys, b), Sum.liftRel_inr_inr.1 hst, y, (snocIff _ _).2 hy, hw⟩
    exact ⟨w, ⟨z, (snocIff _ _).1 hz, hzw⟩, hwm⟩

/-- The data of Theorem 8.2 at the knapsack (companion (8.4.1a), B&dM p.206): `f₁p₁ = [nil, snoc] within`, `f₂p₂ = [nil, π₁]`,
    sorted by `R`, thinned by `Q`; the book's premises are the arguments. -/
def knapThin (R Q W : Item.L ⟶ Item.L) (hW : W ≤ 𝟙) (hQR : Q ≤ R) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hR1 : 𝟙 ≤ R)
    (hR : R ≫ R ≤ R) (hc : ⊤ ≤ R ⊔ R°) (hm : (Q × 𝟙) ≫ snoc ≫ W ≤ snoc ≫ W ≫ Q) (ho : (R × 𝟙) ≤ snoc ≫ R ≫ snoc°) :
    Core.BinThin (Lang.foldF Item).relator Item.L.El where
  f₁ := f₁
  f₂ := f₂
  p₁ := W
  p₂ := 𝟙
  le := R
  Q := Q
  R := R
  hp₁ := hW
  hp₂ := le_rfl
  Q_refl := hQ1
  Q_trans := hQ
  Q_le_R := hQR
  R_trans := hR
  mono₁ := knapMono Q W hW hQ1 hm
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

/-- A step `h` below `h'` on what an invariant input reaches gives the premise of `fold_corefl_le` at `D`. -/
theorem knapStepLeG {V : Obj} {h h' : _root_.Rel ((Lang.foldF Item).El V.El) V.El} {Fd : _root_.Rel Item.L.El V.El}
    (h0 : ∀ u m, h (.inl u) m → h' (.inl u) m)
    (hfg : ∀ (xs : Item.L.El) (ys : V.El) (a : Item.El) (m : V.El), Inv (xs ++ [a]) → Fd xs ys → h (.inr (ys, a)) m →
      h' (.inr (ys, a)) m) :
    D ≫ (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map Fd ≫ h ≤
      (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map Fd ≫ h' := by
  rintro l m ⟨l', hD, s, hs, t, ht, hm⟩
  simp only [D, Core.Rel.corefl, Core.Rel.graph, flip] at hD hs
  obtain ⟨rfl, hl⟩ := hD
  subst hs
  refine ⟨s, rfl, t, ht, ?_⟩
  rcases s with u | ⟨xs, a⟩ <;> rcases t with v | ⟨ys, b⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at ht
  · exact h0 v m hm
  · exact (Sum.not_liftRel_inl_inr ht).elim
  · exact (Sum.not_liftRel_inr_inl ht).elim
  · obtain ⟨hxy, hab⟩ := Sum.liftRel_inr_inr.1 ht
    obtain rfl : a = b := hab
    exact hfg xs ys a m hl hxy hm

/-- A step `f` below `g` on what an invariant input reaches (the item `a` after a packing `ys` that `Fd` relates to
    the prefix `xs`) gives the premise of `fold_corefl_le` at `D`. -/
theorem knapStepLe {f g : Item.L × Item ⟶ Item.L} {Fd : _root_.Rel Item.L.El Item.L.El}
    (hfg : ∀ xs ys a m, Inv (xs ++ [a]) → Fd xs ys → f (ys, a) m → g (ys, a) m) :
    D ≫ (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map Fd ≫
        Lang.foldH (E := Item) (V := Item.L) (ran (nil : Obj.one ⟶ Item.L)) f ≤
      (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map Fd ≫
        Lang.foldH (E := Item) (V := Item.L) (ran (nil : Obj.one ⟶ Item.L)) g :=
  knapStepLeG (fun _ _ hm => by
      simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp] at hm ⊢
      exact hm)
    fun xs ys a m hl hxy hm => by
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
      thinningFold (X := Item.L) (A := Item.L) (Lang.listSnoc Item) (Lang.listSnocCp Item)
        (knapThin R Q within (domLeId _) inf_le_left hQ1 hQ hR1 hR hc hm ho)
        𝟙 _ _ _ _ (Lang.foldDen_eq_fold _ _) (Lang.foldDen_eq_fold _ _) (knapAlg within (domLeId _))
        (le_of_eq (by rw [Core.Relator.map_id, Relation.comp_eq]))
        (by rw [Relation.eq_comp]; exact Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (knapBody hnil hQ1 hQ hR1 hR hc)))
        knapDom

/-! ### Theorem 8.2 at the integer totals (companion (8.4.1a), p.95)

`leq Num.U` relates values in `0…60` only, so the program's `R`, `Q`, `within` meet no premise of Theorem 8.2
over all of `Item.L` (`[(61,0)]` is no `R`-value). Their readings on the integer totals `Rz`, `Qz`, `Wz` meet every
premise over all packings, and on invariant packings, all the program reaches from `X`, they are `R`, `Q`, `within`. -/

/-- `R` on the integer totals: `l` is worth at least `m` -/
def Rz : Item.L ⟶ Item.L := fun (l m : Item.L.El) => Lang.ysum (m.map Prod.fst) ≤ Lang.ysum (l.map Prod.fst)
/-- `Q` on the integer totals: worth at least and weighing at most -/
def Qz : Item.L ⟶ Item.L := Rz ⊓ fun (l m : Item.L.El) => Lang.ysum (l.map Prod.snd) ≤ Lang.ysum (m.map Prod.snd)
/-- `within` on the integer total: weighing at most the capacity -/
def Wz : Item.L ⟶ Item.L := Core.Rel.corefl fun (l : Item.L.El) => Lang.ysum (l.map Prod.snd) ≤ 10

theorem WzIff (l m : Item.L.El) : (Wz : Item.L ⟶ Item.L) l m ↔ m = l ∧ Lang.ysum (l.map Prod.snd) ≤ 10 := by
  show Core.Rel.corefl _ l m ↔ _
  simp only [Core.Rel.corefl]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-- `Wz` is coreflexive -/
theorem Wz_le : Wz ≤ 𝟙 := fun l m h => ((WzIff l m).1 h).1.symm
/-- `Rz` is reflexive -/
theorem Rz_refl : 𝟙 ≤ Rz := by rintro l _ rfl; exact le_refl (Lang.ysum (l.map Prod.fst))
/-- `Rz` is transitive -/
theorem Rz_trans : Rz ≫ Rz ≤ Rz := by
  rintro l n ⟨m, h1, h2⟩
  exact le_trans (h2 : Lang.ysum (n.map Prod.fst) ≤ _) h1
/-- `Rz` is connected -/
theorem Rz_conn : ⊤ ≤ Rz ⊔ Rz° := fun l m _ =>
  (le_total (Lang.ysum (m.map Prod.fst)) (Lang.ysum (l.map Prod.fst))).imp id id
/-- `Qz` is reflexive -/
theorem Qz_refl : 𝟙 ≤ Qz := by rintro l _ rfl; exact ⟨Rz_refl l l rfl, le_refl (Lang.ysum (l.map Prod.snd))⟩
/-- `Qz` is transitive -/
theorem Qz_trans : Qz ≫ Qz ≤ Qz := by
  rintro l n ⟨m, ⟨h1, h1'⟩, h2, h2'⟩
  exact ⟨Rz_trans l n ⟨m, h1, h2⟩, le_trans (h1' : Lang.ysum (l.map Prod.snd) ≤ _) h2'⟩

/-- `snoc` keeps `Qz` within the capacity: a lighter, more valuable packing still fits after the item -/
theorem Qz_snoc : (Qz × 𝟙) ≫ snoc ≫ Wz ≤ snoc ≫ Wz ≫ Qz := by
  rintro ⟨xs, a⟩ m ⟨⟨ys, b⟩, ⟨⟨hv, hw⟩, hab⟩, y, hy, hm⟩
  obtain rfl : a = b := hab
  obtain rfl := (snocIff _ _).1 hy
  obtain ⟨rfl, hc⟩ := (WzIff _ _).1 hm
  have hv : Lang.ysum (ys.map Prod.fst) ≤ Lang.ysum (xs.map Prod.fst) := hv
  have hw : Lang.ysum (xs.map Prod.snd) ≤ Lang.ysum (ys.map Prod.snd) := hw
  simp only [List.map_append, List.map_cons, List.map_nil, Lang.ysum_snoc] at hc
  refine ⟨xs ++ [a], (snocIff _ _).2 rfl, xs ++ [a], (WzIff _ _).2 ⟨rfl, ?_⟩, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, Lang.ysum_snoc]; omega
  · show Lang.ysum ((ys ++ [a]).map Prod.fst) ≤ Lang.ysum ((xs ++ [a]).map Prod.fst)
    simp only [List.map_append, List.map_cons, List.map_nil, Lang.ysum_snoc]; omega
  · show Lang.ysum ((xs ++ [a]).map Prod.snd) ≤ Lang.ysum ((ys ++ [a]).map Prod.snd)
    simp only [List.map_append, List.map_cons, List.map_nil, Lang.ysum_snoc]; omega

/-- `snoc` is monotonic on `Rz`: the item adds the same value to both -/
theorem Rz_snoc : (Rz × 𝟙) ≤ snoc ≫ Rz ≫ snoc° := by
  rintro ⟨xs, a⟩ ⟨ys, b⟩ ⟨hv, hab⟩
  obtain rfl : a = b := hab
  have hv : Lang.ysum (ys.map Prod.fst) ≤ Lang.ysum (xs.map Prod.fst) := hv
  refine ⟨xs ++ [a], (snocIff _ _).2 rfl, ys ++ [a], ?_, (snocIff _ _).2 rfl⟩
  show Lang.ysum ((ys ++ [a]).map Prod.fst) ≤ Lang.ysum ((xs ++ [a]).map Prod.fst)
  simp only [List.map_append, List.map_cons, List.map_nil, Lang.ysum_snoc]; omega

theorem inv_ysum {l : Item.L.El} (hl : Inv l) : 0 ≤ Lang.ysum (l.map Prod.fst) ∧ 0 ≤ Lang.ysum (l.map Prod.snd) :=
  ⟨Lang.ysum_nonneg fun y hy => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact (hl.1 i hi).1,
   Lang.ysum_nonneg fun y hy => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact (hl.1 i hi).2⟩

/-- `leq Num.U` between two integer totals in `0…60` is their integer order -/
theorem leqTot {x y : Int} (hx : 0 ≤ x ∧ x ≤ 60) (hy : 0 ≤ y ∧ y ≤ 60) :
    (leq Num.U : Num ⟶ Num) (Int64.ofInt x) (Int64.ofInt y) ↔ x ≤ y := by
  have ex := Int64.toInt_ofInt_of_le (n := x) (by omega) (by omega)
  have ey := Int64.toInt_ofInt_of_le (n := y) (by omega) (by omega)
  rw [leqIff, Int64.le_iff_toInt_le, ex, ey]
  omega

/-- On invariant packings `R` is `Rz` -/
theorem RInv {l m : Item.L.El} (hl : Inv l) (hm : Inv m) : (R : Item.L ⟶ Item.L) l m ↔ Rz l m := by
  have h0 := inv_ysum hl; have h1 := inv_ysum hm; have := hl.2.1; have := hm.2.1
  constructor
  · rintro ⟨v, hv, u, hvu, hu⟩
    have e1 := (valueInv hl v).1 hv
    have e2 := (valueInv hm u).1 hu
    have := Int64.le_iff_toInt_le.1 ((leqIff u v).1 hvu).2.2
    show Lang.ysum _ ≤ _; omega
  · intro h
    exact ⟨_, (valueInv hl _).2 (Int64.toInt_ofInt_of_le (by omega) (by omega)), _,
      (leqTot (by omega) (by omega)).2 h, (valueInv hm _).2 (Int64.toInt_ofInt_of_le (by omega) (by omega))⟩

/-- On invariant packings `Q` is `Qz` -/
theorem QInv {l m : Item.L.El} (hl : Inv l) (hm : Inv m) : (Q : Item.L ⟶ Item.L) l m ↔ Qz l m := by
  have h0 := inv_ysum hl; have h1 := inv_ysum hm; have := hl.2.2; have := hm.2.2
  refine and_congr (RInv hl hm) ⟨?_, fun h => ?_⟩
  · rintro ⟨v, hv, u, hvu, hu⟩
    have e1 := (weightInv hl v).1 hv
    have e2 := (weightInv hm u).1 hu
    have := Int64.le_iff_toInt_le.1 ((leqIff v u).1 hvu).2.2
    show Lang.ysum _ ≤ _; omega
  · exact ⟨_, (weightInv hl _).2 (Int64.toInt_ofInt_of_le (by omega) (by omega)), _,
      (leqTot (by omega) (by omega)).2 h, (weightInv hm _).2 (Int64.toInt_ofInt_of_le (by omega) (by omega))⟩

/-- On invariant packings `within` is `Wz` -/
theorem WInv {l : Item.L.El} (hl : Inv l) (m : Item.L.El) : (within : Item.L ⟶ Item.L) l m ↔ Wz l m :=
  (withinInv hl m).trans (WzIff l m).symm

/-- The data of Theorem 8.2 at the integer orders, all premises proved -/
def knapThinZ : Core.BinThin (Lang.foldF Item).relator Item.L.El :=
  knapThin Rz Qz Wz Wz_le inf_le_left Qz_refl Qz_trans Rz_refl Rz_trans Rz_conn Qz_snoc Rz_snoc

/-- Theorem 8.2's specification step at the integer orders:
    `cpL ⟨list f₁ filter Wz, list f₂⟩ merge(Rz) thinL(Qz)` -/
abbrev bodyZ :=
  (Lang.listSnocCp Item).cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph f₁) ≫ Core.Sorting.spec.filter Wz)
    (Core.listRelator.map (Core.Rel.graph f₂) ≫ Core.Sorting.spec.filter 𝟙) ≫
    Core.Sorting.spec.merge Rz ≫ Core.Sorting.spec.thinL Qz

theorem forall₂Fun {α β : Type} {R : α → β → Prop} {f : α → β} (hR : ∀ a b, R a b → b = f a) {c : List α}
    {w : List β} (h : List.Forall₂ R c w) : w = c.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (hR _ _ h) ih

/-- each candidate of `bodyZ` is `f₁` or `f₂` of a shape `cpL` draws -/
theorem bodyZMem (c : (Lang.foldF Item).El Item.L.L.El) (m : Item.L.L.El) (h : bodyZ c m) (y : Item.L.El) (hy : y ∈ m) :
    ∃ x ∈ (Sum.elim (fun u => [Sum.inl u]) fun p => p.1.map fun a => Sum.inr (a, p.2) :
      (Lang.foldF Item).El Item.L.L.El → List ((Lang.foldF Item).El Item.L.El)) c, y = f₁ x ∨ y = f₂ x := by
  obtain ⟨c', hc, ⟨u, v⟩, ⟨⟨w, hw, hwu⟩, ⟨w', hw', hwv⟩⟩, k, hk, hm⟩ := h
  obtain rfl := hc
  obtain rfl := forall₂Fun (fun _ _ h => h) hw
  obtain rfl := forall₂Fun (fun _ _ h => h) hw'
  rcases List.mem_append.1 (hk.1.mem_iff.1 (hm.1.subset hy)) with hy | hy
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hwu.1.subset hy)
    exact ⟨x, hx, Or.inl rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hwv.1.subset hy)
    exact ⟨x, hx, Or.inr rfl⟩

/-- the candidates of the specification fold at the integer orders are sublists of its input -/
theorem bodyZSub : ((Lang.listSnoc Item).fold bodyZ : _root_.Rel Item.L.El Item.L.L.El) ≤ fun l m => ∀ y ∈ m, y.Sublist l := by
  refine Core.Rel.mu_le ?_
  rintro l m ⟨s, hs, t, ht, hm⟩
  rcases s with ⟨⟩ | ⟨(xs : List Item.El), (a : Item.El)⟩ <;> rcases t with ⟨⟩ | ⟨(xss : List Item.L.El), (b : Item.El)⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at ht
  · intro y hy
    obtain ⟨x, hx, e⟩ := bodyZMem _ m hm y hy
    obtain rfl := List.mem_singleton.1 hx
    rcases e with rfl | rfl <;> exact List.nil_sublist _
  · exact (Sum.not_liftRel_inl_inr ht).elim
  · exact (Sum.not_liftRel_inr_inl ht).elim
  · obtain ⟨hsub, hab⟩ := Sum.liftRel_inr_inr.1 ht
    obtain rfl : b = a := hab.symm
    obtain rfl : l = xs ++ [b] := hs
    intro y hy
    obtain ⟨x, hx, e⟩ := bodyZMem _ m hm y hy
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.1 hx
    rcases e with e | e <;> rw [e]
    · exact (hsub ys hys).append (List.Sublist.refl _)
    · exact (hsub ys hys).trans (List.sublist_append_left _ _)

/-- The fold's seed is `[[]]`, which `bodyZ` gives too -/
theorem knapBodyZ0 (u) (m : Item.L.L.El)
    (h : (Lang.foldH (E := Item) (V := Item.L.L) (ran (nil ≫ τ ≫ elems : Obj.one ⟶ Item.L.L)) step : _root_.Rel _ _) (.inl u) m) :
    bodyZ (.inl u) m := by
  have hτ : ∀ (q : Obj.one.El) m, (nil ≫ τ ≫ elems : Obj.one ⟶ Item.L.L) q m ↔ m = [[]] := fun q m => by
    unfold τ; rw [tauRow]; simp [Relation.Comp, Core.Rel.graph, nilIff]
  simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, ran] at h
  obtain ⟨q, l, hl, s, hs, he⟩ := h
  obtain rfl : m = [[]] := (hτ q m).1 ⟨l, hl, s, hs, he⟩
  have hw : Wz ([] : Item.L.El) [] := (WzIff _ _).2 ⟨rfl, by simp [Lang.ysum]⟩
  refine ⟨[Sum.inl u], rfl, ([[]], [[]]), ⟨⟨[[]], List.Forall₂.cons rfl .nil, List.Sublist.refl _, fun x => ?_⟩,
    ⟨[[]], List.Forall₂.cons rfl .nil, List.Sublist.refl _, fun x => ?_⟩⟩, [[], []],
    ⟨List.Perm.refl _, fun _ _ => List.pairwise_pair.2 (Rz_refl _ _ rfl)⟩, List.sublist_cons_self _ _, fun x hx => ?_⟩
  · simp only [List.mem_singleton]
    exact ⟨fun h => ⟨h, h ▸ hw⟩, And.left⟩
  · exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
  · obtain rfl : x = [] := by simpa using hx
    exact ⟨[], List.mem_singleton_self _, Qz_refl _ _ rfl⟩

/-- companion (8.4.2a), knap-body-split (p.95-96) on invariant inputs: the program's step
    `cpr ⟨h₁,h₂⟩ merge(R) thinL(Q)` refines `bodyZ` where its candidates are sublists of the invariant prefix, all
    of them invariant, so `R`, `Q`, `within` read as `Rz`, `Qz`, `Wz`. -/
theorem stepZ {xs : Item.L.El} {a : Item.El} {xss m : Item.L.L.El} (hl : Inv (xs ++ [a]))
    (hs : ∀ y ∈ xss, y.Sublist xs) (h : (step : Item.L.L × Item ⟶ Item.L.L) (xss, a) m) : bodyZ (.inr (xss, a)) m := by
  obtain ⟨l, hl', ⟨u, v⟩, ⟨⟨w, hw, hwu⟩, hv⟩, k, hk, hm⟩ := (h : (cpr ≫ ⟨h₁, h₂⟩ ≫ merge R ≫ thinL Q) _ _)
  obtain rfl := (cprRow xss a l).1 hl'
  dsimp only at hwu hv hk
  have hw' : w = xss.map (· ++ [a]) :=
    forall₂Fun (fun _ _ h => (snocIff _ _).1 h) (List.forall₂_map_left_iff.1 (hw : List.Forall₂ _ _ _))
  have hv' : v = xss :=
    (forall₂Fun (f := id) (fun _ _ h => h) (List.forall₂_map_left_iff.1 (hv : List.Forall₂ _ _ _))).trans (List.map_id _)
  subst w
  subst v
  have iw : ∀ x ∈ xss.map (· ++ [a]), Inv x := fun x hx => by
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.1 hx
    exact inv_sublist ((hs ys hys).append (List.Sublist.refl _)) hl
  have iv : ∀ x ∈ xss, Inv x := fun x hx => inv_sublist ((hs x hx).trans (List.sublist_append_left _ _)) hl
  have hf := filterSpec (domLeId _) _ _ hwu
  have iu : ∀ x ∈ u, Inv x := fun x hx => iw x (hf.1.subset hx)
  have hk' := mergeSpecOn Inv Rz_trans Rz_conn (fun _ _ ha hb => RInv ha hb) u xss k iu iv hk
  have ik : ∀ x ∈ k, Inv x := fun x hx => (List.mem_append.1 (hk'.1.mem_iff.1 hx)).elim (iu x) (iv x)
  refine ⟨xss.map fun ps => Sum.inr (ps, a), rfl, (u, xss),
    ⟨⟨xss.map (· ++ [a]), ?_, hf.1, fun x => ?_⟩, ⟨xss, ?_, List.Sublist.refl _, fun x => ⟨fun h => ⟨h, rfl⟩, And.left⟩⟩⟩,
    k, hk', thinLSpecOn Inv Qz_refl Qz_trans (fun _ _ ha hb h => (QInv ha hb).1 h) k m hm ik⟩
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl))
  · exact (hf.2 x).trans ⟨fun h => ⟨h.1, (WInv (iw x h.1) x).1 h.2⟩, fun h => ⟨h.1, (WInv (iw x h.1) x).2 h.2⟩⟩
  · exact List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ => rfl)

/-- Theorem 8.2's premise `hh` at `E = D`: on invariant inputs the program's step is below `bodyZ`. -/
theorem knapHh : D ≫ (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map ((Lang.listSnoc Item).fold bodyZ) ≫
      (Lang.foldH (E := Item) (V := Item.L.L) (ran (nil ≫ τ ≫ elems : Obj.one ⟶ Item.L.L)) step : _root_.Rel _ _) ≤
    (Core.Rel.graph (Lang.listSnoc Item).alpha)° ≫ (Lang.foldF Item).relator.map ((Lang.listSnoc Item).fold bodyZ) ≫ bodyZ :=
  knapStepLeG knapBodyZ0 fun xs xss a m hl hf h => by
    simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp] at h
    obtain ⟨_, he, hst⟩ := h
    obtain rfl := Sum.inr_injective he.symm
    exact stepZ hl (bodyZSub xs xss hf) hst

theorem SzSub (p : (Item.L × Item).El) (m : Item.L.El) (h : (snoc ≫ Wz ⊔ π₁ : Item.L × Item ⟶ Item.L) p m) :
    m = p.1 ++ [p.2] ∨ m = p.1 := by
  rcases h with ⟨y, hy, hw⟩ | h
  · obtain ⟨rfl, -⟩ := (WzIff _ _).1 hw
    exact Or.inl ((snocIff _ _).1 hy)
  · simp only [π₁, Core.Rel.π₁, Core.Rel.graph] at h
    exact Or.inr h

/-- `Λ⦇nil, snoc Wz ∪ π₁⦈` is entire: its packings are sublists -/
theorem knapDomZ : dom (Λ (⦇nil, snoc ≫ Wz ⊔ π₁⦈ : Item.L ⟶ Item.L)) = 𝟙 :=
  lamBoundEntire fun l => ⟨l.sublists, fun m h => List.mem_sublists.2 (foldSub SzSub l m h)⟩

/-- companion (8.4.1a) step 2 at the integer orders (Theorem 8.2, B&dM p.205): on invariant inputs the thinned fold
    refines the specification fold, `thinningFold` at `E = D` with every premise proved. -/
@[rel law] theorem knapThinningZ :
    (D ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est Rz : Item.L ⟶ Item.L) ≤ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ est Rz :=
  thinningFold (X := Item.L) (A := Item.L) (Lang.listSnoc Item) (Lang.listSnocCp Item) knapThinZ D _ _ _ _
    (Lang.foldDen_eq_fold _ _) (Lang.foldDen_eq_fold _ _) (knapAlg Wz Wz_le) knapInvClosed knapHh knapDomZ

/-- the program fold's candidates on an invariant input are its sublists (`fold_corefl_le` at `knapHh`) -/
theorem knapPSub : (D ≫ ⦇nil ≫ τ ≫ elems, step⦈ : Item.L ⟶ Item.L.L) ≤ fun l m => Inv l ∧ ∀ y ∈ m, y.Sublist l := by
  show D ≫ Lang.foldDen _ _ ≤ _
  rw [Lang.foldDen_eq_fold]
  rintro l m ⟨l', hD, hm⟩
  have hD' := hD
  simp only [D, Core.Rel.corefl] at hD'
  obtain ⟨rfl, hl⟩ := hD'
  exact ⟨hl, bodyZSub l m (Core.InitialAlgebra.fold_corefl_le (Lang.listSnoc Item) D _ _ knapInvClosed knapHh l m ⟨l, hD, hm⟩)⟩

/-- the sets of invariant packings -/
def U : Item.L.P ⟶ Item.L.P := Core.Rel.corefl fun s => ∀ y, (elems ≫ «∋» : Item.L.P ⟶ Item.L) s y → Inv y

theorem UIff (s t : Item.L.P.El) :
    (U : Item.L.P ⟶ Item.L.P) s t ↔ t = s ∧ ∀ y, (elems ≫ «∋» : Item.L.P ⟶ Item.L) s y → Inv y := by
  show Core.Rel.corefl _ s t ↔ _
  simp only [Core.Rel.corefl]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-- On sets of invariant packings `est` reads an order only where `Rz` decides it -/
theorem estUle {A B : Item.L ⟶ Item.L} (h : ∀ x y, Inv x → Inv y → A x y → B x y) :
    (U ≫ est A : Item.L.P ⟶ Item.L) ≤ U ≫ est B := by
  rintro s b ⟨s', hU, hb, hall⟩
  obtain ⟨rfl, hs⟩ := (UIff _ _).1 hU
  refine ⟨_, hU, hb, fun c hc => ?_⟩
  rcases hall c hc with h1 | h1
  · exact Or.inl (h _ _ (hs b hb) (hs c hc) h1)
  · exact Or.inr h1

/-- the program's `est R` is `est Rz` on sets of invariant packings -/
@[rel law] theorem estU : (U ≫ est R : Item.L.P ⟶ Item.L) = U ≫ est Rz :=
  le_antisymm (estUle fun _ _ hx hy h => (RInv hx hy).1 h) (estUle fun _ _ hx hy h => (RInv hx hy).2 h)

/-- the program fold's set on an invariant input holds invariant packings -/
@[rel law] theorem knapPU : (D ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify : Item.L ⟶ Item.L.P) =
    D ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ U := by
  apply le_antisymm
  · rintro l s ⟨l', hD, m, hm, hs⟩
    obtain ⟨hl, hsub⟩ := knapPSub l m ⟨l', hD, hm⟩
    refine ⟨l', hD, m, hm, s, hs, (UIff s s).2 ⟨rfl, fun y hy => inv_sublist (hsub y ?_) hl⟩⟩
    exact Eq.mp (congrFun (congrFun (lamEps (R := («∋» : Item.L.L ⟶ Item.L)) lamListMemDom) m) y) ⟨s, hs, hy⟩
  · rintro l s ⟨l', hD, m, hm, s', hs, hU⟩
    obtain ⟨rfl, -⟩ := (UIff _ _).1 hU
    exact ⟨l', hD, m, hm, hs⟩

/-- the specification fold's set on an invariant input holds invariant packings -/
@[rel law] theorem knapLamU : (D ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ : Item.L ⟶ Item.L.P) = D ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ ≫ U := by
  apply le_antisymm
  · rintro l s ⟨l', hD, hs⟩
    have hD' := hD
    simp only [D, Core.Rel.corefl] at hD'
    obtain ⟨rfl, hl⟩ := hD'
    refine ⟨l, hD, s, hs, (UIff s s).2 ⟨rfl, fun y hy => inv_sublist (foldSub SzSub l y ?_) hl⟩⟩
    exact Eq.mp (congrFun (congrFun (lamEps _ knapDomZ) l) y) ⟨s, hs, hy⟩
  · rintro l s ⟨l', hD, s', hs, hU⟩
    obtain ⟨rfl, -⟩ := (UIff _ _).1 hU
    exact ⟨l', hD, hs⟩

/-- On invariant inputs the specification fold at `Wz` is the one at `within`: `D ⦇nil, snoc Wz ∪ π₁⦈ = D ⦇nil, S⦈`,
    `knapFoldLe` both ways. -/
@[rel law] theorem knapFoldInvZ : (D ≫ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ : Item.L ⟶ Item.L) = D ≫ ⦇nil, S⦈ := by
  apply le_antisymm
  · refine knapFoldLe SSub fun xs ys a m hl hys h => ?_
    rcases h with ⟨y, hy, hw⟩ | h
    · have hy' : Inv y := inv_sublist ((snocIff _ _).1 hy ▸ hys.append (List.Sublist.refl [a])) hl
      exact (SIff _ _).2 (Or.inl ⟨y, hy, (WInv hy' m).2 hw⟩)
    · exact (SIff _ _).2 (Or.inr (by simpa only [π₁, Core.Rel.π₁, Core.Rel.graph] using h))
  · refine knapFoldLe SzSub fun xs ys a m hl hys h => ?_
    rcases (SIff _ _).1 h with ⟨y, hy, hw⟩ | h
    · have hy' : Inv y := inv_sublist ((snocIff _ _).1 hy ▸ hys.append (List.Sublist.refl [a])) hl
      exact Or.inl ⟨y, hy, (WInv hy' m).1 hw⟩
    · exact Or.inr (by simpa only [π₁, Core.Rel.π₁, Core.Rel.graph] using h)

/-- `X` is `Λ` of a relation whose images are among `allItems` -/
theorem xLam : ∃ T : K ⟶ Item, X = Λ T ≫ elems ∧ ∀ k b, T k b → b ∈ allItems :=
  ⟨_, rfl, fun k b h => by
    simp [Insert.insert, Singleton.singleton, lit] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [allItems]⟩

/-- `X` is a map (each instance has one finite set of items, held as one array), so `Λ` of the specification fold
    after it fuses: `Λ(X ⦇nil, snoc Wz ∪ π₁⦈) = X Λ⦇nil, snoc Wz ∪ π₁⦈` (`lamFusion`). -/
@[rel law] theorem knapLamX : (Λ (X ≫ ⦇nil, snoc ≫ Wz ⊔ π₁⦈) : K ⟶ Item.L.P) = X ≫ Λ ⦇nil, snoc ≫ Wz ⊔ π₁⦈ := by
  obtain ⟨T, hX, hT⟩ := xLam
  have he : dom (X : K ⟶ Item.L) = 𝟙 := by
    rw [hX]
    have h1 := lamBoundEntire (R := T) fun k => ⟨allItems, hT k⟩
    refine Core.Rel.ext fun k k' => Iff.intro (fun h => h.1) fun e => ⟨e, ?_⟩
    subst e
    have h2 : dom (Λ T) k k := by rw [h1]
    obtain ⟨s, hs, -⟩ := h2.2
    exact ⟨Obj.elems s, ⟨s, hs, rfl⟩, s, hs, rfl⟩
  have hs : (X : K ⟶ Item.L)° ≫ X ≤ 𝟙 := by
    rw [hX]
    rintro l l' ⟨k, ⟨s, hs, e⟩, ⟨s', hs', e'⟩⟩
    obtain rfl : s = s' := lamSimple T s s' ⟨k, hs, hs'⟩
    exact elemsSimple _ _ ⟨s, e, e'⟩
  exact lamFusion _ he hs

end Rel.Programs.knapsack
