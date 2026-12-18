import Rel.Lang.Laws.Prog

/-! # Point-free laws for `iasc` (grade and permutation properties)

Laws used by `Rel.Prelude` to prove `iasc_perm`, `iasc_iasc_perm`, `iasc_isPerm`, and `iasc_iasc` without unfolding
definitions in `Rel.Programs.Prelude.Lean`. -/

namespace Rel.Prog

variable {A B : Obj}

/-- `ran R ≫ R° = R°`: restricting the domain of `R°` to `ran R` is a no-op. -/
@[rel law] theorem ranCompRecip (R : A ⟶ B) : ran R ≫ R° = R° :=
  Core.Rel.ext fun b a => ⟨fun ⟨_, h, hr⟩ => h.1 ▸ hr, fun h => ⟨b, ⟨rfl, a, h, h⟩, h⟩⟩

/-- Eliminating `ran R ≫` in `[p ≫ p°, p° ≫ p]` for `p = ran R ≫ R°`. -/
@[rel law] theorem juncRanCompRecip (R : A ⟶ A) :
    ([(ran R ≫ R°) ≫ (ran R ≫ R°)°, (ran R ≫ R°)° ≫ (ran R ≫ R°)] : A + A ⟶ A) =
    ([R° ≫ R, R ≫ R°] : A + A ⟶ A) := by
  rw [ranCompRecip R]; rfl

/-- `(R°)° = R`: involution of converse, named for `rel_step` calc chains. -/
@[rel law] theorem recipRecip (R : A ⟶ B) : (R°)° = R := rfl

/-- If `R` is injective (`R ≫ R° ≤ 𝟙`), then `R°` is simple. -/
@[rel law] theorem recipSimpleOfInj {R : A ⟶ B} (h : R ≫ R° ≤ 𝟙) : (R°)° ≫ R° ≤ 𝟙 := h

/-- If `R` is simple (`R° ≫ R ≤ 𝟙`), then `R°` is injective. -/
@[rel law] theorem recipInjOfSimple {R : A ⟶ B} (h : R° ≫ R ≤ 𝟙) : R° ≫ (R°)° ≤ 𝟙 := h

/-- `dom R° = P` when `ran R = P`. -/
@[rel law] theorem domRecipEq {R : A ⟶ B} {P : B ⟶ B} (h : ran R = P) : dom R° = P := h

/-- `ran R° = P` when `dom R = P`. -/
@[rel law] theorem ranRecipEq {R : A ⟶ B} {P : A ⟶ A} (h : dom R = P) : ran R° = P := h

/-- `range lo hi ≤ 𝟙`: every range is a coreflexive. -/
@[rel law] theorem rangeLeId (lo hi : Int) : range lo hi ≤ 𝟙 := fun _ _ h => h.1

private theorem juncEqLeft {X Y Z : Obj} {R₁ R₂ : X ⟶ Z} {S₁ S₂ : Y ⟶ Z}
    (h : junc R₁ S₁ = junc R₂ S₂) : R₁ = R₂ := by
  have h' : inl ≫ junc R₁ S₁ = inl ≫ junc R₂ S₂ := congrArg (inl ≫ ·) h
  simpa only [junc, inl, Core.Rel.inl_junc] using h'

private theorem juncEqRight {X Y Z : Obj} {R₁ R₂ : X ⟶ Z} {S₁ S₂ : Y ⟶ Z}
    (h : junc R₁ S₁ = junc R₂ S₂) : S₁ = S₂ := by
  have h' : inr ≫ junc R₁ S₁ = inr ≫ junc R₂ S₂ := congrArg (inr ≫ ·) h
  simpa only [junc, inr, Core.Rel.inr_junc] using h'

/-- Extract simplicity `p° ≫ p ≤ 𝟙` from `[p ≫ p°, p° ≫ p] = [P, P]` when `P ≤ 𝟙`. -/
@[rel law] theorem permSimple {P p : A ⟶ A} (hP : P ≤ 𝟙)
    (h : ([p ≫ p°, p° ≫ p] : A + A ⟶ A) = ([P, P] : A + A ⟶ A)) : p° ≫ p ≤ 𝟙 :=
  (juncEqRight h).trans_le hP

/-- Extract injectivity `p ≫ p° ≤ 𝟙` from `[p ≫ p°, p° ≫ p] = [P, P]` when `P ≤ 𝟙`. -/
@[rel law] theorem permInj {P p : A ⟶ A} (hP : P ≤ 𝟙)
    (h : ([p ≫ p°, p° ≫ p] : A + A ⟶ A) = ([P, P] : A + A ⟶ A)) : p ≫ p° ≤ 𝟙 :=
  (juncEqLeft h).trans_le hP

/-- Extract `dom p = P` from `[p ≫ p°, p° ≫ p] = [P, P]` when `P ≤ 𝟙`. -/
@[rel law] theorem permDom {P p : A ⟶ A} (hP : P ≤ 𝟙)
    (h : ([p ≫ p°, p° ≫ p] : A + A ⟶ A) = ([P, P] : A + A ⟶ A)) : dom p = P := by
  have hl : p ≫ p° = P := juncEqLeft h
  calc dom p = 𝟙 ⊓ p ≫ p° := rfl
    _ = 𝟙 ⊓ P := by rw [hl]
    _ = P := inf_of_le_right hP

/-- Extract `ran p = P` from `[p ≫ p°, p° ≫ p] = [P, P]` when `P ≤ 𝟙`. -/
@[rel law] theorem permRan {P p : A ⟶ A} (hP : P ≤ 𝟙)
    (h : ([p ≫ p°, p° ≫ p] : A + A ⟶ A) = ([P, P] : A + A ⟶ A)) : ran p = P := by
  have hr : p° ≫ p = P := juncEqRight h
  calc ran p = 𝟙 ⊓ p° ≫ p := rfl
    _ = 𝟙 ⊓ P := by rw [hr]
    _ = P := inf_of_le_right hP

private theorem range_self_iff (lo hi : Int) (x : Int64) :
    range lo hi x x ↔ lo ≤ x.toInt ∧ x.toInt ≤ hi := by
  simp [range, Core.Rel.corefl]

private theorem dom_self_iff {X Y : Obj} (R : X ⟶ Y) (x : X.El) :
    dom R x x ↔ ∃ y, R x y := by
  simp [dom, Relation.Comp, flip]

private theorem ran_self_iff {X Y : Obj} (R : X ⟶ Y) (y : Y.El) :
    ran R y y ↔ ∃ x, R x y := by
  simp [ran, Relation.Comp, flip]

private theorem lam_elems_comp {X Y Z : Obj} (R : X ⟶ Y) (f : Y.L ⟶ Z) (x : X.El) (z : Z.El) :
    (Λ R ≫ elems ≫ f) x z ↔ ∃ xs, Rel.Lang.lamDen R x xs ∧ f xs z := by
  have hl : (Λ R ≫ elems : X ⟶ Y.L) = Rel.Lang.lamDen R := Λ_elems R
  have ha : (Λ R ≫ elems ≫ f : X ⟶ Z) = (Λ R ≫ elems) ≫ f := (Relation.comp_assoc ..).symm
  rw [ha, hl]; rfl

private theorem pairLtTest_iff {X : Obj} (x y : X.El) :
    (dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) : X × X ⟶ X × X) (x, y) (x, y) ↔ X.lt x y := by
  have hdom : (dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) : X × X ⟶ X × X) (x, y) (x, y) ↔
      (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1) (x, y) y := by
    simp only [dom, Pi.inf_apply, inf_Prop_eq, true_and, π₂, Core.Rel.π₂, Core.Rel.graph]
    constructor
    · rintro ⟨w, ⟨h, hw⟩, -⟩
      have hwy : w = y := hw
      exact hwy ▸ h
    · intro h
      exact ⟨y, ⟨h, rfl⟩, ⟨h, rfl⟩⟩
  rw [hdom, lam_elems_comp]
  constructor
  · rintro ⟨l, hlam, hl1⟩
    simp only [«at»] at hl1
    obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hlam
    have hmem : ∀ z, z ∈ l ↔ z = x ∨ z = y := fun z => by
      rw [hm z]
      simp [π₁, π₂, Core.Rel.graph]
    rcases Obj.lt_trichotomy X x y with hlt | hkey | hlt
    · exact hlt
    · have heq : x = y := Obj.key_inj X x y hkey
      subst heq
      have hlist : l = [x] := Rel.lt_sorted_unique hp (by simp) fun z => by
        rw [hmem z]; simp
      subst hlist
      simp at hl1
    · have hlist : l = [y, x] := Rel.lt_sorted_unique hp
        (List.pairwise_cons.2 ⟨fun z hz => by
          rcases List.mem_cons.1 hz with rfl | hz
          · exact hlt
          · simp at hz, by simp⟩)
        fun z => by rw [hmem z]; simp [or_comm]
      subst hlist
      simp at hl1
      exact absurd hl1 (fun h => by subst h; exact Obj.lt_irrefl X _ hlt)
  · intro hlt
    have hp : ([x, y] : List X.El).Pairwise X.lt :=
      List.pairwise_cons.2 ⟨fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hlt
        · simp at hz, by simp⟩
    have hlam : Rel.Lang.lamDen (π₁ ⊔ π₂) (x, y) [x, y] :=
      (Rel.Lang.lamDen_iff _ _ _).2 ⟨hp, fun z => by simp [π₁, π₂, Core.Rel.graph]⟩
    exact ⟨[x, y], hlam, rfl⟩

private abbrev gtRel {I A : Obj} (c : I ⟶ A) : I ⟶ I :=
  ⟨(⊤ : I ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × I ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
    dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂

private theorem gtRel_iff {I A : Obj} (c : I ⟶ A) (i j : I.El) :
    gtRel c i j ↔ ∃ a b, c i a ∧ c j b ∧ (A × I).lt (b, j) (a, i) := by
  dsimp [gtRel]
  constructor
  · rintro ⟨⟨⟨b, j'⟩, ⟨a, i'⟩⟩, hpair, ⟨⟨p, q⟩, htest, ⟨q1, hp1, hp2⟩⟩⟩
    obtain ⟨h1, h2⟩ := hpair
    obtain ⟨hci, rfl⟩ := h2
    have hdiag : ((p, q) : (A × I).El × (A × I).El) = ((b, j'), (a, i)) := htest.1.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdiag
    cases hp1
    cases hp2
    have hlt := (pairLtTest_iff (X := A × I) (b, j') (a, i)).1 htest
    obtain ⟨_, _, r, hran, _⟩ := h1
    have hr_eq : r = (b, j') := hran.1.symm
    subst hr_eq
    obtain ⟨-, j'', hcj, -⟩ := hran
    have hj'' : j'' = j' := hcj.2
    exact ⟨a, b, hci, hj'' ▸ hcj.1, hlt⟩
  · rintro ⟨a, b, hci, hcj, hlt⟩
    refine ⟨((b, j), (a, i)), ⟨⟨(), trivial, (b, j), ⟨rfl, j, ⟨hcj, rfl⟩, hcj, rfl⟩, trivial⟩, hci, rfl⟩, ?_⟩
    exact ⟨((b, j), (a, i)), (pairLtTest_iff (X := A × I) (b, j) (a, i)).2 hlt, (b, j), rfl, rfl⟩

private theorem succ_toInt_of_le_id {N : Obj.long ⟶ Obj.long} (hN : N ≤ 𝟙) {u w : Int64}
    (hu0 : 0 ≤ u.toInt) (hu1 : u.toInt + 1 < 2 ^ 63) (h : succ N u w) :
    w.toInt = u.toInt + 1 := by
  obtain ⟨u', hu', v, hs, hw⟩ := h
  have hu_eq : u = u' := hN _ _ hu'
  have hv_eq : v = w := hN _ _ hw
  subst hu_eq hv_eq
  simp only [Lang.succOn, Core.Rel.graph] at hs
  subst hs
  have hn : ¬ (u = Alg.nul ∨ (1 : Int64) = Alg.nul) := by
    rintro (h | h)
    · have : (Alg.nul : Int64).toInt = -2 ^ 63 := rfl
      rw [h, this] at hu0; omega
    · exact absurd h (by decide)
  simp [Kernel.Ew.intStep, Kernel.Ew.add, hn]
  have hu_lt := Int64.toInt_lt u
  rw [Int.bmod]
  split_ifs <;> omega

private theorem lengthFold_toInt {X : Obj} {N : Obj.long ⟶ Obj.long} (hN : N ≤ 𝟙)
    {xs : List X.El} (h63 : xs.length < 2 ^ 63) {w : Int64}
    (h : (⦇{((), 0)}, π₁ ≫ succ N⦈ : X.L ⟶ Obj.long) xs w) :
    w.toInt = xs.length := by
  simp only [foldL] at h
  rw [Rel.Lang.foldDen_iff] at h
  obtain ⟨ys, hy, ⟨a, h0⟩, hs, rfl⟩ := h
  have h0' : (ys[0]'(by omega)).toInt = 0 := by
    simp only [ran, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq, Singleton.singleton, lit] at h0
    obtain ⟨-, b, -, hb⟩ := h0
    have : ys[0] = (0 : Int64) := (Prod.mk.inj hb).2
    rw [this]; rfl
  have key : ∀ t (ht : t ≤ xs.length), (ys[t]'(by omega)).toInt = t := by
    intro t
    induction t with
    | zero => intro _; exact h0'
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hsucc⟩ := hs t (by omega)
      simp only [π₁, Core.Rel.graph] at hp
      subst hp
      have ih' := ih (by omega)
      rw [succ_toInt_of_le_id hN (by omega) (by omega) hsucc, ih']
      push_cast; rfl
  exact key _ le_rfl

private theorem lengthFold_of_le {X : Obj} {N : Obj.long ⟶ Obj.long} {k : Int} (hNk : range 0 k ≤ N)
    {xs : List X.El} (hk : (xs.length : Int) ≤ k) (h63 : xs.length < 2 ^ 63) :
    (⦇{((), 0)}, π₁ ≫ succ N⦈ : X.L ⟶ Obj.long) xs (Int64.ofNat xs.length) := by
  simp only [foldL]
  rw [Rel.Lang.foldDen_iff]
  refine ⟨(List.range (xs.length + 1)).map Int64.ofNat, by simp, ⟨0, ?_⟩, ?_, by simp⟩
  · simp [List.getElem_map, List.getElem_range, ran, Relation.Comp, flip,
      Singleton.singleton, lit]
  · intro t ht
    simp only [List.getElem_map, List.getElem_range]
    have ht0 : (Int64.ofNat t).toInt = t := Int64.toInt_ofNat_of_lt (by omega)
    have ht1 : (Int64.ofNat (t + 1)).toInt = t + 1 := Int64.toInt_ofNat_of_lt (by omega)
    have hk0 : (0 : Int) ≤ t ∧ (t : Int) ≤ k := by omega
    have hk1 : (0 : Int) ≤ t + 1 ∧ (t + 1 : Int) ≤ k := by omega
    refine ⟨Int64.ofNat t, rfl, Int64.ofNat t,
      hNk _ _ (And.intro rfl (And.intro (ht0 ▸ hk0.1) (ht0 ▸ hk0.2))),
      Int64.ofNat (t + 1), ?_,
      hNk _ _ (And.intro rfl (And.intro (ht1 ▸ hk1.1) (ht1 ▸ hk1.2)))⟩
    simp only [Lang.succOn, Core.Rel.graph]
    have h1 : Int64.ofNat t ≠ Alg.nul := fun h => by
      have := congrArg Int64.toInt h
      have hnul : (Alg.nul : Int64).toInt = -2 ^ 63 := rfl
      omega
    have h2 : (1 : Int64) ≠ Alg.nul := by decide
    simp [Kernel.Ew.intStep, Kernel.Ew.add, h1, h2]

/-- Grading a permutation `p` of `range 0 k` gives `p°`. -/
@[rel law] theorem gradePerm (N p : Obj.long ⟶ Obj.long) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙)
    (hs : p° ≫ p ≤ 𝟙) (hi : p ≫ p° ≤ 𝟙)
    (hd : dom p = range 0 k) (hr : ran p = range 0 k) :
    (dom p ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨p, 𝟙⟩ ≫ (⊤ : Obj.long × Obj.long ⟶ Obj.one))°, ⟨p, 𝟙⟩⟩ ≫
        dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫
      elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)° = p° := by
  classical
  have hlt_atom : ∀ (a b : Int64), Obj.long.lt a b ↔ a < b := fun a b => by
    simp only [Obj.long, Obj.lt_atom]
  have hpair_lt : ∀ (a b c d : Int64), (Obj.long × Obj.long).lt (a, b) (c, d) ↔ a < c ∨ a = c ∧ b < d :=
    fun a b c d => by
      rw [Rel.Obj.lt_prod_lex, Prod.lex_def]
      simp only [hlt_atom]
  have hp_fun : ∀ i v₁ v₂, p i v₁ → p i v₂ → v₁ = v₂ := fun i v₁ v₂ h₁ h₂ => hs _ _ ⟨i, h₁, h₂⟩
  have hp_inj : ∀ i₁ i₂ v, p i₁ v → p i₂ v → i₁ = i₂ := fun i₁ i₂ v h₁ h₂ => hi _ _ ⟨v, h₁, h₂⟩
  have hdom_range : ∀ i, (∃ v, p i v) ↔ range 0 k i i := fun i => by
    rw [← hd, dom_self_iff]
  have hran_range : ∀ v, (∃ i, p i v) ↔ range 0 k v v := fun v => by
    rw [← hr, ran_self_iff]
  have hfold_eq : ∀ i r,
      (dom p ≫ Λ (gtRel p) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) i r ↔ p i r := by
    intro i r
    have hstep : ∀ i' w, (Λ (gtRel p) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) i' w ↔
        ∃ xs, Rel.Lang.lamDen (gtRel p) i' xs ∧ ⦇{((), 0)}, π₁ ≫ succ N⦈ xs w :=
      fun i' w => lam_elems_comp (gtRel p) ⦇{((), 0)}, π₁ ≫ succ N⦈ i' w
    change (∃ i', dom p i i' ∧ (Λ (gtRel p) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) i' r) ↔ p i r
    simp only [hstep]
    constructor
    · rintro ⟨i', hdom, xs, hlam, hfold⟩
      have hii' : i = i' := hdom.1
      subst hii'
      obtain ⟨v, hv⟩ := (dom_self_iff p i).1 hdom
      obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hlam
      have hxs : ∀ j, j ∈ xs ↔ ∃ w, p j w ∧ w < v := fun j => by
        rw [hm j, gtRel_iff]
        constructor
        · rintro ⟨a, b, ha, hb, hlt⟩
          have hav : a = v := hp_fun _ _ _ ha hv
          subst a
          rcases (hpair_lt b j v i).1 hlt with hbv | ⟨rfl, hji⟩
          · exact ⟨b, hb, hbv⟩
          · exact absurd (hp_inj _ _ _ hb hv) (ne_of_lt hji)
        · rintro ⟨b, hb, hbv⟩
          exact ⟨v, b, hv, hb, (hpair_lt b j v i).2 (.inl hbv)⟩
      have hrv : range 0 k v v := (hran_range v).1 ⟨i, hv⟩
      obtain ⟨h0v, hvk⟩ := (range_self_iff 0 k v).1 hrv
      have hv63 := Int64.toInt_lt v
      let S : Finset Int64 := (Finset.range v.toInt.toNat).image Int64.ofNat
      have hS_mem : ∀ w, w ∈ S ↔ range 0 k w w ∧ w < v := fun w => by
        simp only [S, Finset.mem_image, Finset.mem_range, range_self_iff]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht63 : t < 2 ^ 63 := by omega
          have hwt : (Int64.ofNat t).toInt = t := Int64.toInt_ofNat_of_lt ht63
          exact ⟨⟨by omega, by omega⟩, Int64.lt_iff_toInt_lt.2 (by omega)⟩
        · rintro ⟨⟨hw0, _⟩, hwv⟩
          rw [Int64.lt_iff_toInt_lt] at hwv
          refine ⟨w.toInt.toNat, by omega, ?_⟩
          apply Int64.toInt_inj.1
          rw [Int64.toInt_ofNat_of_lt (by omega)]; omega
      have hnodup : xs.Nodup := hp.imp fun {x y} h => by
        rw [hlt_atom] at h; exact ne_of_lt h
      have hbij : ∀ j ∈ xs.toFinset, ∃ w ∈ S, p j w := fun j hj => by
        obtain ⟨w, hw, hwv⟩ := (hxs j).1 (List.mem_toFinset.1 hj)
        exact ⟨w, (hS_mem w).2 ⟨(hran_range w).1 ⟨j, hw⟩, hwv⟩, hw⟩
      have hcard_eq : xs.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnodup]
        refine Finset.card_bij (fun j hj => Classical.choose (hbij j hj))
          (fun j hj => (Classical.choose_spec (hbij j hj)).1)
          (fun j₁ hj₁ j₂ hj₂ heq => ?_)
          (fun w hw => ?_)
        · have h1 := (Classical.choose_spec (hbij j₁ hj₁)).2
          have h2 := (Classical.choose_spec (hbij j₂ hj₂)).2
          rw [heq] at h1
          exact hp_inj _ _ _ h1 h2
        · obtain ⟨hrw, hwv⟩ := (hS_mem w).1 hw
          obtain ⟨j, hj⟩ := (hran_range w).2 hrw
          have hj_xs : j ∈ xs.toFinset := List.mem_toFinset.2 ((hxs j).2 ⟨w, hj, hwv⟩)
          refine ⟨j, hj_xs, ?_⟩
          have hch := (Classical.choose_spec (hbij j hj_xs)).2
          exact hp_fun _ _ _ hch hj
      have hS_card : S.card = v.toInt.toNat := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have := congrArg Int64.toInt hab
        rw [Int64.toInt_ofNat_of_lt (by omega), Int64.toInt_ofNat_of_lt (by omega)] at this
        omega
      have hlen63 : xs.length < 2 ^ 63 := by omega
      have hrt := lengthFold_toInt hN hlen63 hfold
      have hrv_eq : r = v := Int64.toInt_inj.1 (by omega)
      exact hrv_eq ▸ hv
    · intro hir
      have hrv : range 0 k r r := (hran_range r).1 ⟨i, hir⟩
      obtain ⟨h0r, hrk⟩ := (range_self_iff 0 k r).1 hrv
      have hr63 := Int64.toInt_lt r
      let S : Finset Int64 := (Finset.range r.toInt.toNat).image Int64.ofNat
      have hS_mem : ∀ w, w ∈ S ↔ range 0 k w w ∧ w < r := fun w => by
        simp only [S, Finset.mem_image, Finset.mem_range, range_self_iff]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hwt : (Int64.ofNat t).toInt = t := Int64.toInt_ofNat_of_lt (by omega)
          exact ⟨⟨by omega, by omega⟩, Int64.lt_iff_toInt_lt.2 (by omega)⟩
        · rintro ⟨⟨hw0, _⟩, hwr⟩
          rw [Int64.lt_iff_toInt_lt] at hwr
          refine ⟨w.toInt.toNat, by omega, ?_⟩
          apply Int64.toInt_inj.1
          rw [Int64.toInt_ofNat_of_lt (by omega)]; omega
      have hS_card : S.card = r.toInt.toNat := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have := congrArg Int64.toInt hab
        rw [Int64.toInt_ofNat_of_lt (by omega), Int64.toInt_ofNat_of_lt (by omega)] at this
        omega
      let M := if k < 0 then 0 else min (k.toNat + 1) (2 ^ 63)
      let D : Finset Int64 := (Finset.range M).image Int64.ofNat
      have hD_mem : ∀ j, j ∈ D ↔ range 0 k j j := fun j => by
        simp only [D, Finset.mem_image, Finset.mem_range, range_self_iff]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht63 : t < 2 ^ 63 := by dsimp [M] at ht; split_ifs at ht <;> omega
          have hjt : (Int64.ofNat t).toInt = t := Int64.toInt_ofNat_of_lt ht63
          have hk0 : ¬ k < 0 := by intro hk0; dsimp [M] at ht; split_ifs at ht; omega
          have htk : (t : Int) ≤ k := by dsimp [M] at ht; split_ifs at ht; omega
          exact And.intro (by omega) (by rw [hjt]; exact htk)
        · rintro ⟨hj0, hjk⟩
          have hj63 := Int64.toInt_lt j
          have hk0 : ¬ k < 0 := by omega
          refine ⟨j.toInt.toNat, ?_, ?_⟩
          · dsimp [M]; split_ifs; omega
          · apply Int64.toInt_inj.1; rw [Int64.toInt_ofNat_of_lt (by omega)]; omega
      have hbnd : ∀ j, gtRel p i j → j ∈ D := fun j hj => by
        rw [gtRel_iff] at hj
        obtain ⟨_, _, _, hc2, _⟩ := hj
        exact (hD_mem j).2 ((hdom_range j).1 ⟨_, hc2⟩)
      obtain ⟨xs, hlam⟩ := Rel.Lang.lamDen_total (gtRel p) i D.toList
        (fun j hj => Finset.mem_toList.2 (hbnd j hj))
        (fun a b _ _ => Obj.key_inj Obj.long a b)
      obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hlam
      have hxs : ∀ j, j ∈ xs ↔ ∃ w, p j w ∧ w < r := fun j => by
        rw [hm j, gtRel_iff]
        constructor
        · rintro ⟨a, b, ha, hb, hlt⟩
          have har : a = r := hp_fun _ _ _ ha hir
          subst a
          rcases (hpair_lt b j r i).1 hlt with hbr | ⟨rfl, hji⟩
          · exact ⟨b, hb, hbr⟩
          · exact absurd (hp_inj _ _ _ hb hir) (ne_of_lt hji)
        · rintro ⟨b, hb, hbr⟩
          exact ⟨r, b, hir, hb, (hpair_lt b j r i).2 (.inl hbr)⟩
      have hnodup : xs.Nodup := hp.imp fun {x y} h => by rw [hlt_atom] at h; exact ne_of_lt h
      have hbij : ∀ j ∈ xs.toFinset, ∃ w ∈ S, p j w := fun j hj => by
        obtain ⟨w, hw, hwr⟩ := (hxs j).1 (List.mem_toFinset.1 hj)
        exact ⟨w, (hS_mem w).2 ⟨(hran_range w).1 ⟨j, hw⟩, hwr⟩, hw⟩
      have hcard_eq : xs.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnodup]
        refine Finset.card_bij (fun j hj => Classical.choose (hbij j hj))
          (fun j hj => (Classical.choose_spec (hbij j hj)).1)
          (fun j₁ hj₁ j₂ hj₂ heq => ?_)
          (fun w hw => ?_)
        · have h1 := (Classical.choose_spec (hbij j₁ hj₁)).2
          have h2 := (Classical.choose_spec (hbij j₂ hj₂)).2
          rw [heq] at h1
          exact hp_inj _ _ _ h1 h2
        · obtain ⟨hrw, hwr⟩ := (hS_mem w).1 hw
          obtain ⟨j, hj⟩ := (hran_range w).2 hrw
          have hj_xs : j ∈ xs.toFinset := List.mem_toFinset.2 ((hxs j).2 ⟨w, hj, hwr⟩)
          refine ⟨j, hj_xs, ?_⟩
          have hch := (Classical.choose_spec (hbij j hj_xs)).2
          exact hp_fun _ _ _ hch hj
      have hfold := lengthFold_of_le (X := Obj.long) hNk (xs := xs) (by omega) (by omega)
      have hr_ofNat : Int64.ofNat xs.length = r := by
        apply Int64.toInt_inj.1
        rw [Int64.toInt_ofNat_of_lt (by omega)]; omega
      exact ⟨i, (dom_self_iff p i).2 ⟨r, hir⟩, xs, hlam, hr_ofNat ▸ hfold⟩
  exact Core.Rel.ext fun r i => hfold_eq i r

/-- `iasc` on any simple relation over `range 0 k` yields a permutation of `range 0 k`. -/
@[rel law] theorem gradeIsPerm (N : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ A) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙)
    (hc : c° ≫ c ≤ 𝟙) (hd : dom c = range 0 k) :
    ([(dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
        dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫
      elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)° ≫
      (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
        dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫
      elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈),
     (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
        dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫
      elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) ≫
      (dom c ≫ Λ (⟨(⊤ : Obj.long ⟶ Obj.one) ≫ (ran ⟨c, 𝟙⟩ ≫ (⊤ : A × Obj.long ⟶ Obj.one))°, ⟨c, 𝟙⟩⟩ ≫
        dom (Λ (π₁ ⊔ π₂) ≫ elems ≫ «at» 1 ⊓ π₂) ≫ π₁ ≫ π₂) ≫
      elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈)°] : Obj.long + Obj.long ⟶ Obj.long) =
    ([range 0 k, range 0 k] : Obj.long + Obj.long ⟶ Obj.long) := by
  classical
  let R : Obj.long ⟶ Obj.long :=
    dom c ≫ Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈
  have hc_fun : ∀ i v₁ v₂, c i v₁ → c i v₂ → v₁ = v₂ := fun i v₁ v₂ h₁ h₂ => hc _ _ ⟨i, h₁, h₂⟩
  have hdom_range : ∀ i, (∃ v, c i v) ↔ range 0 k i i := fun i => by
    rw [← hd, dom_self_iff]
  let M := if k < 0 then 0 else min (k.toNat + 1) (2 ^ 63)
  let D : Finset Int64 := (Finset.range M).image Int64.ofNat
  have hM63 : M ≤ 2 ^ 63 := by dsimp [M]; split_ifs <;> omega
  have hD_mem : ∀ j, j ∈ D ↔ range 0 k j j := fun j => by
    simp only [D, Finset.mem_image, Finset.mem_range, range_self_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht63 : t < 2 ^ 63 := by omega
      have hjt : (Int64.ofNat t).toInt = t := Int64.toInt_ofNat_of_lt ht63
      have hk0 : ¬ k < 0 := by intro hk0; dsimp [M] at ht; split_ifs at ht; omega
      have htk : (t : Int) ≤ k := by dsimp [M] at ht; split_ifs at ht; omega
      exact And.intro (by omega) (by rw [hjt]; exact htk)
    · rintro ⟨hj0, hjk⟩
      have hj63 := Int64.toInt_lt j
      have hk0 : ¬ k < 0 := by omega
      refine ⟨j.toInt.toNat, ?_, ?_⟩
      · dsimp [M]; split_ifs; omega
      · apply Int64.toInt_inj.1; rw [Int64.toInt_ofNat_of_lt (by omega)]; omega
  have hD_card : D.card = M := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have := congrArg Int64.toInt hab
    rw [Int64.toInt_ofNat_of_lt (by omega), Int64.toInt_ofNat_of_lt (by omega)] at this
    omega
  let cnt : Int64 → Nat := fun i => (D.filter fun j => gtRel c i j).card
  let f : Int64 → Int64 := fun i => Int64.ofNat (cnt i)
  have hsub : ∀ i ∈ D, (D.filter fun j => gtRel c i j) ⊂ D := fun i hi => by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨i, hi, fun hmem => ?_⟩
    obtain ⟨a, b, ha, hb, hlt⟩ := (gtRel_iff c i i).1 (Finset.mem_filter.1 hmem).2
    obtain rfl := hc_fun _ _ _ hb ha
    exact Obj.lt_irrefl (A × Obj.long) _ hlt
  have hcnt_lt : ∀ i ∈ D, cnt i < M := fun i hi => by
    dsimp [cnt]; rw [← hD_card]; exact Finset.card_lt_card (hsub i hi)
  have hR_iff : ∀ i w, R i w ↔ i ∈ D ∧ w = f i := by
    intro i w
    have hstep : ∀ i' w, (Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) i' w ↔
        ∃ xs, Rel.Lang.lamDen (gtRel c) i' xs ∧ ⦇{((), 0)}, π₁ ≫ succ N⦈ xs w :=
      fun i' w => lam_elems_comp (gtRel c) ⦇{((), 0)}, π₁ ≫ succ N⦈ i' w
    change (∃ i', dom c i i' ∧ (Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ succ N⦈) i' w) ↔ i ∈ D ∧ w = f i
    simp only [hstep]
    have hlt_atom : ∀ (a b : Int64), Obj.long.lt a b ↔ a < b := fun a b => by
      simp only [Obj.long, Obj.lt_atom]
    constructor
    · rintro ⟨i', hdom, xs, hlam, hfold⟩
      have hii' : i = i' := hdom.1
      subst hii'
      obtain ⟨v, hv⟩ := (dom_self_iff c i).1 hdom
      have hiD : i ∈ D := (hD_mem i).2 ((hdom_range i).1 ⟨v, hv⟩)
      obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hlam
      have hnodup : xs.Nodup := hp.imp fun {x y} h => by rw [hlt_atom] at h; exact ne_of_lt h
      have hlen_eq : xs.length = cnt i := by
        have hset : xs.toFinset = D.filter (fun j => gtRel c i j) := by
          ext j
          rw [List.mem_toFinset, hm, Finset.mem_filter]
          refine Iff.intro (fun hj => And.intro ?_ hj) (fun h => h.2)
          obtain ⟨_, _, _, hcj, _⟩ := (gtRel_iff c i j).1 hj
          exact (hD_mem j).2 ((hdom_range j).1 ⟨_, hcj⟩)
        calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ = (D.filter (fun j => gtRel c i j)).card := congrArg Finset.card hset
      have hcard_lt : cnt i < M := hcnt_lt i hiD
      have h63 : xs.length < 2 ^ 63 := by omega
      have hrt := lengthFold_toInt hN h63 hfold
      have hw : w = f i := Int64.toInt_inj.1 (by
        dsimp [f]; rw [Int64.toInt_ofNat_of_lt (by omega)]; omega)
      exact ⟨hiD, hw⟩
    · rintro ⟨hiD, rfl⟩
      obtain ⟨v, hv⟩ := (hdom_range i).2 ((hD_mem i).1 hiD)
      have hbnd : ∀ j, gtRel c i j → j ∈ D := fun j hj => by
        obtain ⟨_, _, _, hcj, _⟩ := (gtRel_iff c i j).1 hj
        exact (hD_mem j).2 ((hdom_range j).1 ⟨_, hcj⟩)
      obtain ⟨xs, hlam⟩ := Rel.Lang.lamDen_total (gtRel c) i D.toList
        (fun j hj => Finset.mem_toList.2 (hbnd j hj))
        (fun a b _ _ => Obj.key_inj Obj.long a b)
      obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hlam
      have hnodup : xs.Nodup := hp.imp fun {x y} h => by rw [hlt_atom] at h; exact ne_of_lt h
      have hlen_eq : xs.length = cnt i := by
        have hset : xs.toFinset = D.filter (fun j => gtRel c i j) := by
          ext j
          rw [List.mem_toFinset, hm, Finset.mem_filter]
          exact Iff.intro (fun hj => And.intro (hbnd j hj) hj) (fun h => h.2)
        calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ = (D.filter (fun j => gtRel c i j)).card := congrArg Finset.card hset
      have hcard_lt : cnt i < M := hcnt_lt i hiD
      have hk0 : ¬ k < 0 := by
        have := (range_self_iff 0 k i).1 ((hD_mem i).1 hiD); omega
      have hle_k : (xs.length : Int) ≤ k := by dsimp [M] at hcard_lt; split_ifs at hcard_lt; omega
      have h63 : xs.length < 2 ^ 63 := by omega
      refine ⟨i, (dom_self_iff c i).2 ⟨v, hv⟩, xs, hlam, ?_⟩
      change (⦇{((), 0)}, π₁ ≫ succ N⦈ : Obj.long.L ⟶ Obj.long) xs (Int64.ofNat (cnt i))
      rw [← hlen_eq]
      exact lengthFold_of_le (X := Obj.long) hNk hle_k h63
  have hf_mem : ∀ i ∈ D, f i ∈ D := fun i hi => by
    simp only [D, Finset.mem_image, Finset.mem_range]
    exact ⟨cnt i, hcnt_lt i hi, rfl⟩
  have hf_inj : Set.InjOn f D := fun i₁ hi₁ i₂ hi₂ hfeq => by
    by_contra hne
    obtain ⟨v₁, hv₁⟩ := (hdom_range i₁).2 ((hD_mem i₁).1 hi₁)
    obtain ⟨v₂, hv₂⟩ := (hdom_range i₂).2 ((hD_mem i₂).1 hi₂)
    have hkey_ne : (A × Obj.long).key (v₁, i₁) ≠ (A × Obj.long).key (v₂, i₂) := fun h => by
      have := Obj.key_inj (A × Obj.long) (v₁, i₁) (v₂, i₂) h
      exact hne (Prod.mk.inj this).2
    have hgt_mono : ∀ {a b : Int64} {va vb : A.El}, c a va → c b vb →
        (A × Obj.long).lt (vb, b) (va, a) →
        (D.filter fun j => gtRel c b j) ⊂ (D.filter fun j => gtRel c a j) := by
      intro a b va vb ha hb hlt
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, Finset.mem_filter.2 ⟨(hD_mem b).2 ((hdom_range b).1 ⟨vb, hb⟩),
            (gtRel_iff c a b).2 ⟨va, vb, ha, hb, hlt⟩⟩, fun hm => ?_⟩
        obtain ⟨x, y, hx, hy, hlt'⟩ := (gtRel_iff c b b).1 (Finset.mem_filter.1 hm).2
        obtain rfl := hc_fun _ _ _ hy hx
        exact Obj.lt_irrefl (A × Obj.long) _ hlt'
      · intro j hj
        obtain ⟨hjD, hgt⟩ := Finset.mem_filter.1 hj
        obtain ⟨vb', vj, hb', hj', hlt'⟩ := (gtRel_iff c b j).1 hgt
        obtain rfl := hc_fun _ _ _ hb' hb
        exact Finset.mem_filter.2 ⟨hjD, (gtRel_iff c a j).2
          ⟨va, vj, ha, hj', List.lt_trans hlt' hlt⟩⟩
    have hcard_lt₁ : cnt i₁ < M := hcnt_lt i₁ hi₁
    have hcard_lt₂ : cnt i₂ < M := hcnt_lt i₂ hi₂
    have hce : cnt i₁ = cnt i₂ := by
      have := congrArg Int64.toInt hfeq
      dsimp [f] at this
      rw [Int64.toInt_ofNat_of_lt (by omega), Int64.toInt_ofNat_of_lt (by omega)] at this
      exact Int.ofNat.inj this
    rcases Obj.lt_trichotomy (A × Obj.long) (v₁, i₁) (v₂, i₂) with hlt | hkey | hlt
    · have := Finset.card_lt_card (hgt_mono hv₂ hv₁ hlt)
      have hc12 : cnt i₁ < cnt i₂ := this
      omega
    · exact hkey_ne hkey
    · have := Finset.card_lt_card (hgt_mono hv₁ hv₂ hlt)
      have hc21 : cnt i₂ < cnt i₁ := this
      omega
  have hf_surj : ∀ w ∈ D, ∃ i ∈ D, f i = w :=
    Finset.surjOn_of_injOn_of_card_le f hf_mem hf_inj (le_refl _)
  have h1 : R° ≫ R = range 0 k := Core.Rel.ext fun w₁ w₂ => by
    simp only [Relation.Comp, flip, hR_iff]
    constructor
    · rintro ⟨i, ⟨hiD, hw1⟩, ⟨-, hw2⟩⟩
      subst hw1; subst hw2
      exact ⟨rfl, (range_self_iff 0 k (f i)).1 ((hD_mem (f i)).1 (hf_mem i hiD))⟩
    · intro hr
      obtain ⟨rfl, hr0⟩ := hr
      have hw1D : w₁ ∈ D := (hD_mem w₁).2 ((range_self_iff 0 k w₁).2 hr0)
      obtain ⟨i, hiD, hfi⟩ := hf_surj w₁ hw1D
      exact ⟨i, ⟨hiD, hfi.symm⟩, ⟨hiD, hfi.symm⟩⟩
  have h2 : R ≫ R° = range 0 k := Core.Rel.ext fun i₁ i₂ => by
    simp only [Relation.Comp, flip, hR_iff]
    constructor
    · rintro ⟨w, ⟨hi1, hw1⟩, ⟨hi2, hw2⟩⟩
      have heq : i₁ = i₂ := hf_inj hi1 hi2 (hw1.symm.trans hw2)
      subst heq
      exact ⟨rfl, (range_self_iff 0 k i₁).1 ((hD_mem i₁).1 hi1)⟩
    · intro hr
      obtain ⟨rfl, hr0⟩ := hr
      have hi1D : i₁ ∈ D := (hD_mem i₁).2 ((range_self_iff 0 k i₁).2 hr0)
      exact ⟨f i₁, ⟨hi1D, rfl⟩, ⟨hi1D, rfl⟩⟩
  change ([R° ≫ R, R ≫ R°] : Obj.long + Obj.long ⟶ Obj.long) =
    ([range 0 k, range 0 k] : Obj.long + Obj.long ⟶ Obj.long)
  rw [h1, h2]

end Rel.Prog
