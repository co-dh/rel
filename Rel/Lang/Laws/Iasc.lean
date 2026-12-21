module  public import Rel.Lang.Hom public import Rel.Lang.Laws.Eunion @[expose] public section

/-! # Point-free laws for `iasc` (grade and permutation properties)

Laws used by `Rel.Prelude` to prove `iasc_perm`, `iasc_iasc_perm`, `iasc_isPerm`, and `iasc_iasc` without unfolding
definitions in `Rel.Programs.Prelude.Lean`. -/

namespace Rel.Prog

variable {A B : Obj}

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

private abbrev gtRel {I A : Obj} (c : I ⟶ A) : I ⟶ I := ⟨c, 𝟙⟩ ≫ (fun x y : (A × I).El => (A × I).lt y x) ≫ ⟨c, 𝟙⟩°

private theorem gtRel_iff {I A : Obj} (c : I ⟶ A) (i j : I.El) :
    gtRel c i j ↔ ∃ a b, c i a ∧ c j b ∧ (A × I).lt (b, j) (a, i) := by
  constructor
  · rintro ⟨⟨a, i'⟩, ⟨hca, rfl⟩, ⟨b, j'⟩, hlt, hcb, hj⟩
    cases hj
    exact ⟨a, b, hca, hcb, hlt⟩
  · rintro ⟨a, b, hci, hcj, hlt⟩
    exact ⟨(a, i), ⟨hci, rfl⟩, (b, j), hlt, hcj, rfl⟩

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
    (h : (⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ : X.L ⟶ Obj.long) xs w) :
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
      rw [succ_toInt_of_le_id hN (by omega) (by omega) hsucc.1, ih']
      push_cast; rfl
  exact key _ le_rfl

private theorem lengthFold_of_le {X : Obj} {N : Obj.long ⟶ Obj.long} {k : Int} (hNk : range 0 k ≤ N)
    {xs : List X.El} (hk : (xs.length : Int) ≤ k) (h63 : xs.length < 2 ^ 63) :
    (⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ : X.L ⟶ Obj.long) xs (Int64.ofNat xs.length) := by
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
    have hu := hNk _ _ (And.intro rfl (And.intro (ht0 ▸ hk0.1) (ht0 ▸ hk0.2)))
    have hv := hNk _ _ (And.intro rfl (And.intro (ht1 ▸ hk1.1) (ht1 ▸ hk1.2)))
    refine ⟨Int64.ofNat t, rfl, ⟨Int64.ofNat t, hu, Int64.ofNat (t + 1), ?_, hv⟩, ?_⟩
    swap
    · show Lang.ltDen QAtomicType.i64 _ _ _
      rw [Lang.ltDen_iff]
      exact ⟨⟨_, hu⟩, ⟨_, hv⟩, Int64.lt_iff_toInt_lt.2 (by rw [ht0, ht1]; omega)⟩
    simp only [Lang.succOn, Core.Rel.graph]
    have h1 : Int64.ofNat t ≠ Alg.nul := fun h => by
      have := congrArg Int64.toInt h
      have hnul : (Alg.nul : Int64).toInt = -2 ^ 63 := rfl
      omega
    have h2 : (1 : Int64) ≠ Alg.nul := by decide
    simp [Kernel.Ew.intStep, Kernel.Ew.add, h1, h2]

/-- The row `<` given `𝟙` at a product, conversed, is `Obj.lt` read backwards: `ordRelDen` off an atom is the key order
    on the universe's domain, here everything. -/
@[rel law] theorem ltConvId : («<» 𝟙 : A × B ⟶ A × B)° = fun x y => (Obj.prod A B).lt y x := by
  funext x y; apply propext
  constructor
  · rintro ⟨a, ⟨e1, -⟩, b, h, e2, -⟩
    subst e1 e2
    rcases h with h | ⟨h, -⟩
    · exact h
    · cases h
  · intro h; exact ⟨y, ⟨rfl, y, rfl, rfl⟩, x, Or.inl h, rfl, x, rfl, rfl⟩

/-- Grading a permutation `p` of `range 0 k` gives `p°`. -/
@[rel law] theorem gradePerm (N p : Obj.long ⟶ Obj.long) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙)
    (hs : p° ≫ p ≤ 𝟙) (hi : p ≫ p° ≤ 𝟙)
    (hd : dom p = range 0 k) (hr : ran p = range 0 k) :
    (dom p ≫ Λ (⟨p, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨p, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)° = p° := by
  rw [ltConvId]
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
      (dom p ≫ Λ (gtRel p) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈) i r ↔ p i r := by
    intro i r
    have hstep : ∀ i' w, (Λ (gtRel p) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈) i' w ↔
        ∃ xs, Rel.Lang.lamDen (gtRel p) i' xs ∧ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ xs w :=
      fun i' w => lam_elems_comp (gtRel p) ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ i' w
    change (∃ i', dom p i i' ∧ (Λ (gtRel p) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈) i' r) ↔ p i r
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
    ([(dom c ≫ Λ (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)° ≫ (dom c ≫ Λ (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)°°,
      (dom c ≫ Λ (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)°° ≫ (dom c ≫ Λ (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)°] : Obj.long + Obj.long ⟶ Obj.long) =
    ([range 0 k, range 0 k] : Obj.long + Obj.long ⟶ Obj.long) := by
  rw [ltConvId]
  classical
  let R : Obj.long ⟶ Obj.long :=
    dom c ≫ Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈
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
    have hstep : ∀ i' w, (Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈) i' w ↔
        ∃ xs, Rel.Lang.lamDen (gtRel c) i' xs ∧ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ xs w :=
      fun i' w => lam_elems_comp (gtRel c) ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ i' w
    change (∃ i', dom c i i' ∧ (Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈) i' w) ↔ i ∈ D ∧ w = f i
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
      change (⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ : Obj.long.L ⟶ Obj.long) xs (Int64.ofNat (cnt i))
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

/-- **The grade is the pairs' `asc` read at their positions** (q's `iasc` as `asc(ran⟨c, 𝟙⟩) π₂`): at a simple `c`
    whose pairs `(c i, i)` have a list ascending in `Obj.lt` of at most `k + 1`, `N` holding `0..k`, the count of
    the pairs below `(c i, i)` is its index among them (`lt_take_iff`), the tie by position a stable sort keeps. -/
@[rel law] theorem gradeAsc (N : Obj.long ⟶ Obj.long) (c : B ⟶ A) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙) (hc : c° ≫ c ≤ 𝟙)
    (hf : ∃ ys : List (A × B).El, ys.Pairwise (A × B).lt ∧ (∀ p, p ∈ ys ↔ c p.2 p.1) ∧
      ys.length ≤ (k + 1).toNat ∧ ys.length ≤ 2 ^ 63) :
    (dom c ≫ Λ (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)° =
      Row.asc (ran ⟨c, 𝟙⟩) ≫ π₂ := by
  rw [ltConvId]
  classical
  obtain ⟨ys, hyp, hym, hyk, hy63⟩ := hf
  have hc_fun : ∀ i v₁ v₂, c i v₁ → c i v₂ → v₁ = v₂ := fun i v₁ v₂ h₁ h₂ => hc _ _ ⟨i, h₁, h₂⟩
  have hS : ∀ p : (A × B).El, Rel.Lang.inDom (ran ⟨c, 𝟙⟩) p ↔ c p.2 p.1 := by
    rintro ⟨a, i⟩
    simp [Rel.Lang.inDom, ran, Relation.Comp, flip]
    exact ⟨fun ⟨b, hca, hb⟩ => by obtain rfl := hb; exact hca, fun h => ⟨i, h, rfl⟩⟩
  have hcount : ∀ i a n, ys[n]? = some (a, i) → ∀ xs : List B.El, Rel.Lang.lamDen (gtRel c) i xs →
      xs.length = n := by
    intro i a n hk xs hlam
    have hcia : c i a := (hym (a, i)).1 (List.mem_of_getElem? hk)
    obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hlam
    have hnl : n < ys.length := (List.getElem?_eq_some_iff.1 hk).1
    have hnd : xs.Nodup := hp.imp fun {x y} h e => by subst e; exact Obj.lt_irrefl _ _ h
    have hyd : (ys.take n).Nodup := (hyp.sublist (List.take_sublist _ _)).imp fun {x y} h e => by
      subst e; exact Obj.lt_irrefl _ _ h
    have hmd : ((ys.take n).map Prod.snd).Nodup := hyd.map_on fun x hx y hy e => by
      have hx' := (hym x).1 (List.mem_of_mem_take hx)
      have hy' := (hym y).1 (List.mem_of_mem_take hy)
      obtain ⟨b, j⟩ := x; obtain ⟨b', j'⟩ := y
      simp only at e hx' hy'; subst e
      rw [hc_fun _ _ _ hx' hy']
    have hmem : ∀ j, j ∈ (ys.take n).map Prod.snd ↔ j ∈ xs := fun j => by
      rw [hm, gtRel_iff, List.mem_map]
      constructor
      · rintro ⟨⟨b, j'⟩, hb, rfl⟩
        obtain ⟨hbm, hbl⟩ := (lt_take_iff hyp hk _).1 hb
        exact ⟨a, b, hcia, (hym _).1 hbm, hbl⟩
      · rintro ⟨a', b, ha', hb, hl⟩
        obtain rfl := hc_fun _ _ _ ha' hcia
        exact ⟨(b, j), (lt_take_iff hyp hk _).2 ⟨(hym _).2 hb, hl⟩, rfl⟩
    have := ((List.perm_ext_iff_of_nodup hmd hnd).2 hmem).length_eq
    rw [← this, List.length_map, List.length_take]; omega
  have hstep : ∀ i' w, (Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈) i' w ↔
      ∃ xs, Rel.Lang.lamDen (gtRel c) i' xs ∧ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ xs w :=
    fun i' w => lam_elems_comp (gtRel c) ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ i' w
  funext j i; apply propext
  change (∃ i', dom c i i' ∧ (Λ (gtRel c) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈) i' j) ↔
    ∃ p, ascDen (A × B) (Rel.Lang.inDom (ran ⟨c, 𝟙⟩)) j p ∧ π₂ p i
  simp only [hstep]
  constructor
  · rintro ⟨i', hdom, xs, hlam, hfold⟩
    have hii' : i = i' := hdom.1
    subst hii'
    obtain ⟨a, ha⟩ := (dom_self_iff c i).1 hdom
    obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.1 ((hym (a, i)).2 ha)
    have hk : ys[n]? = some (a, i) := List.getElem?_eq_some_iff.2 ⟨hn, hget⟩
    have hlen := hcount i a n hk xs hlam
    have hrt := lengthFold_toInt hN (by omega) hfold
    refine ⟨(a, i), ⟨ys, hyp, fun p => (hym p).trans (hS p).symm, n, hk, ?_⟩, rfl⟩
    apply Int64.toInt_inj.1; rw [Int64.toInt_ofNat_of_lt (by omega)]; omega
  · rintro ⟨⟨a, i'⟩, ⟨ys', hyp', hym', n, hk, rfl⟩, hπ⟩
    obtain rfl : i' = i := (by simpa [π₂, Core.Rel.graph] using hπ : i = i').symm
    obtain rfl : ys' = ys := lt_sorted_unique hyp' hyp fun p => (hym' p).trans ((hS p).trans (hym p).symm)
    have hcia : c i' a := (hym _).1 (List.mem_of_getElem? hk)
    have hnl : n < ys'.length := (List.getElem?_eq_some_iff.1 hk).1
    have hbnd : ∀ j, gtRel c i' j → j ∈ ys'.map Prod.snd := fun j hj => by
      obtain ⟨_, b, _, hcj, _⟩ := (gtRel_iff c i' j).1 hj
      exact List.mem_map.2 ⟨(b, j), (hym _).2 hcj, rfl⟩
    obtain ⟨xs, hlam⟩ := Rel.Lang.lamDen_total (gtRel c) i' (ys'.map Prod.snd) hbnd
      (fun a b _ _ => Obj.key_inj B a b)
    have hlen := hcount i' a n hk xs hlam
    refine ⟨i', (dom_self_iff c i').2 ⟨a, hcia⟩, xs, hlam, ?_⟩
    have := lengthFold_of_le (X := B) hNk (xs := xs) (by omega) (by omega)
    rwa [hlen] at this


/-- `gradeAsc` at a column, its positions `dom c` within `0..k`: the pairs `(c i, i)` are finitely many, so one list holds them. -/
@[rel law] theorem gradeAscCol (N : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ A) (k : Int)
    (hNk : range 0 k ≤ N) (hN : N ≤ 𝟙) (hc : c° ≫ c ≤ 𝟙) (hd : dom c ≤ range 0 k) :
    (dom c ≫ Λ (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)° =
      Row.asc (ran ⟨c, 𝟙⟩) ≫ π₂ := by
  refine gradeAsc N c k hNk hN hc ?_
  classical
  have hc_fun : ∀ i v₁ v₂, c i v₁ → c i v₂ → v₁ = v₂ := fun i v₁ v₂ h₁ h₂ => hc _ _ ⟨i, h₁, h₂⟩
  let M := if k < 0 then 0 else min (k.toNat + 1) (2 ^ 63)
  let D : Finset Int64 := (Finset.range M).image Int64.ofNat
  have hD_mem : ∀ j, range 0 k j j → j ∈ D := fun j hj => by
    obtain ⟨hj0, hjk⟩ := (range_self_iff 0 k j).1 hj
    have hj63 := Int64.toInt_lt j
    have hk0 : ¬ k < 0 := by omega
    simp only [D, Finset.mem_image, Finset.mem_range]
    refine ⟨j.toInt.toNat, ?_, ?_⟩
    · dsimp [M]; split_ifs; omega
    · apply Int64.toInt_inj.1; rw [Int64.toInt_ofNat_of_lt (by omega)]; omega
  have hD_card : D.card ≤ M := Finset.card_image_le.trans (by rw [Finset.card_range])
  let L : List (A × Obj.long).El :=
    D.toList.filterMap fun i => if h : ∃ a, c i a then some (Classical.choose h, i) else none
  let R : Obj.one ⟶ A × Obj.long := fun _ p => c p.2 p.1
  have hbnd : ∀ p, R () p → p ∈ L := fun p h => by
    obtain ⟨a, i⟩ := p
    have hi : ∃ a, c i a := ⟨a, h⟩
    refine List.mem_filterMap.2 ⟨i, Finset.mem_toList.2 (hD_mem i (hd _ _ ((dom_self_iff c i).2 hi))), ?_⟩
    rw [dif_pos hi, hc_fun _ _ _ (Classical.choose_spec hi) h]
  obtain ⟨ys, hlam⟩ := Rel.Lang.lamDen_total R () L hbnd (fun a b _ _ => Obj.key_inj (A × Obj.long) a b)
  obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hlam
  have hnd : ys.Nodup := hp.imp fun {x y} h e => by subst e; exact Obj.lt_irrefl _ _ h
  have hlen : ys.length ≤ M := (hnd.length_le_of_subset fun p hp' => hbnd p ((hm p).1 hp')).trans
    ((List.length_filterMap_le _ _).trans (by rw [Finset.length_toList]; exact hD_card))
  refine ⟨ys, hp, hm, ?_, ?_⟩
  · dsimp [M] at hlen; split_ifs at hlen <;> omega
  · dsimp [M] at hlen; split_ifs at hlen <;> omega

/-- **`iasc(S) S` on a coreflexive `S` is `asc(S)`**: the grade's pairs `(S i, i)` are the `(b, b)` of `dom S`
    (`iascDen_corefl`), so reading each back through `S` numbers the set `dom S`. -/
@[rel law] theorem iascCorefl (S : B ⟶ B) (hS : S ≤ 𝟙) : Row.iasc S ≫ S = Row.asc S := by
  have hD : Rel.Lang.inDom (ran ⟨S, 𝟙⟩) = fun p : (B × B).El => S p.2 p.1 := by
    funext p; rcases p with ⟨a, i⟩; apply propext
    simp [Rel.Lang.inDom, ran, Relation.Comp, flip]
    exact ⟨fun ⟨b, hca, hb⟩ => by obtain rfl := hb; exact hca, fun h => ⟨i, h, rfl⟩⟩
  have e : Row.iasc S ≫ S = fun j b => ∃ i, iascDen S j i ∧ S i b := by
    funext j b; apply propext
    simp only [Row.iasc, Row.asc, hD, Relation.Comp, iascDen, π₂, Core.Rel.graph]
    constructor
    · rintro ⟨i, ⟨⟨v, i'⟩, ha, h⟩, hs⟩; subst h; exact ⟨_, ⟨v, ha⟩, hs⟩
    · rintro ⟨i, ⟨v, ha⟩, hs⟩; exact ⟨i, ⟨(v, i), ha, rfl⟩, hs⟩
  rw [e, iascDen_corefl fun a b h => hS a b h]; rfl

/-! The grade of a simple column at `Obj.long`, `N` within `range 0 m`: `Rel.Prelude.iasc N c` is the converse of
    `gradeOf N c`, the prelude's body, so the prelude states `iasc_simple`, `iasc_inj`, `iasc_key` by citing these. -/

/-- `iasc N c`'s body, the rank `i ↦ #{j | (c j, j) < (c i, i)}` (`Rel.Prelude.iasc`, which this module cannot name) -/
local notation:max "gradeOf " N:max c:max => (dom c ≫ Λ (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°) ≫ elems ≫ ⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈)
/-- the key `i ↦ (c i, i)` in its lexicographic order (`OddEvenJump.keyLt`), spelled out -/
local notation:max "keyLt " c:max => (c ≫ (· < ·) ≫ c° ⊔ (c ≫ c° ⊓ (· < ·)))

/-- one step of `succ N` within `range 0 m` adds one to the integer -/
theorem succ_toInt {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {u w : Int64} (h : succ N u w) :
    w.toInt = u.toInt + 1 := by
  obtain ⟨u', hu, v, hs, hw⟩ := h
  have h1 := hN _ _ hu
  have h2 := hN _ _ hw
  simp only [range, Core.Rel.corefl] at h1 h2
  obtain ⟨rfl, h1a, -⟩ := h1
  obtain ⟨rfl, h2a, -⟩ := h2
  simp only [Lang.succOn, Core.Rel.graph] at hs
  subst hs
  have hn : ¬ (u = Alg.nul ∨ (1 : Int64) = Alg.nul) := by
    rintro (h | h)
    · rw [h] at h1a; exact absurd h1a (by decide)
    · exact absurd h (by decide)
  simp only [Kernel.Ew.intStep, Kernel.Ew.add] at h2a ⊢
  simp [hn] at h2a ⊢
  have hl := Int64.toInt_lt u
  simp only [Int.bmod] at h2a ⊢
  split_ifs at h2a ⊢ <;> omega

/-- the counting fold of `length N`, `N` within `range 0 m`, is the length -/
theorem lengthFold_toInt_range {X : Obj} {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {xs : List X.El}
    {w : Int64} (h : (⦇{((), 0)}, π₁ ≫ (succ N ⊓ «<» N)⦈ : X.L ⟶ Obj.long) xs w) : w.toInt = xs.length := by
  simp only [foldL] at h
  rw [Rel.Lang.foldDen_iff] at h
  obtain ⟨ys, hy, ⟨a, h0⟩, hs, rfl⟩ := h
  have h0' : (ys[0]'(by omega)).toInt = 0 := by
    simp only [ran, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq] at h0
    obtain ⟨-, b, -, hb⟩ := h0
    simp [Singleton.singleton, lit] at hb
    rw [hb]; rfl
  have key : ∀ t (ht : t ≤ xs.length), (ys[t]'(by omega)).toInt = t := by
    intro t
    induction t with
    | zero => intro _; exact h0'
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hsucc⟩ := hs t (by omega)
      simp only [π₁, Core.Rel.graph] at hp
      rw [succ_toInt hN hsucc.1, hp, ih (by omega)]
      push_cast; rfl
  exact key _ le_rfl

/-- the order of `Obj.long × Obj.long` is lexicographic -/
theorem pairLt (v v' i i' : Int64) : (Obj.prod .long .long).lt (v, i) (v', i') ↔ v < v' ∨ v = v' ∧ i < i' := by
  rw [Obj.lt_prod]
  simp only [Obj.lt_atom]
  have hk : Obj.long.key v = Obj.long.key v' ↔ v = v' := ⟨Obj.key_inj Obj.long v v', fun h => h ▸ rfl⟩
  rw [hk]

/-- `keyLt` at a simple `c` compares the values, then the indices -/
theorem keyLt_iff {c : Obj.long ⟶ Obj.long} (hc : c° ≫ c ≤ 𝟙) {j j' v v' : Int64} (hv : c j v) (hv' : c j' v') :
    keyLt c j j' ↔ v < v' ∨ v = v' ∧ j < j' := by
  have hs : ∀ j x y, c j x → c j y → x = y := fun j x y h h' => hc x y ⟨j, h, h'⟩
  simp only [Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
  constructor
  · rintro (⟨x, hx, y, hxy, hy⟩ | ⟨⟨x, hx, hy⟩, hj⟩)
    · exact .inl (hs _ _ _ hv hx ▸ hs _ _ _ hv' hy ▸ hxy)
    · exact .inr ⟨(hs _ _ _ hv hx).trans (hs _ _ _ hv' hy).symm, hj⟩
  · rintro (h | ⟨rfl, hj⟩)
    · exact .inl ⟨v, hv, v', h, hv'⟩
    · exact .inr ⟨⟨v, hv, hv'⟩, hj⟩

/-- the indices the grade of `c` counts below `i`: those of a smaller key `(c j, j)` in `Obj.lt` -/
theorem gradeCount {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {c : Obj.long ⟶ Obj.long}
    (hc : c° ≫ c ≤ 𝟙) {r i : Int64} (h : (gradeOf N c)° r i) :
    ∃ v, c i v ∧ ∃ xs : List Int64,
      (∀ j, j ∈ xs ↔ ∃ b, c j b ∧ (Obj.prod .long .long).lt (b, j) (v, i)) ∧ xs.Nodup ∧ r.toInt = xs.length := by
  obtain ⟨i1, hd, S, hS, xs, hxs, hlen⟩ := h
  have e : i = i1 := hd.1
  subst e
  obtain ⟨v, hv⟩ : ∃ v, c i v := by simpa [dom, Relation.Comp, flip] using hd
  have hl := (congrFun (congrFun (Λ_elems (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°)) i) xs).mp ⟨S, hS, hxs⟩
  obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hl
  have hlt_atom : ∀ (a b : Int64), Obj.long.lt a b ↔ a < b := fun a b => by simp only [Obj.long, Obj.lt_atom]
  refine ⟨v, hv, xs, fun j => ?_, hp.imp fun {x y} h => by rw [hlt_atom] at h; exact ne_of_lt h, lengthFold_toInt_range hN hlen⟩
  rw [hm j, ltConvId]
  constructor
  · rintro ⟨⟨a, i'⟩, ⟨hca, rfl⟩, ⟨b, j'⟩, hlt, hcb, hj⟩
    cases hj
    obtain rfl := hc _ _ ⟨i, hca, hv⟩
    exact ⟨b, hcb, hlt⟩
  · rintro ⟨b, hb, hlt⟩
    exact ⟨(v, i), ⟨hv, rfl⟩, (b, j), hlt, hb, rfl⟩

/-- the grade of `c` numbers the indices in key order -/
theorem gradeLt {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {c : Obj.long ⟶ Obj.long} (hc : c° ≫ c ≤ 𝟙)
    {r r' i i' : Int64} (h : (gradeOf N c)° r i) (h' : (gradeOf N c)° r' i') :
    r < r' ↔ keyLt c i i' := by
  classical
  obtain ⟨v, hv, xs, hm, hn, hr⟩ := gradeCount hN hc h
  obtain ⟨v', hv', xs', hm', hn', hr'⟩ := gradeCount hN hc h'
  have hs : ∀ j x y, c j x → c j y → x = y := fun j x y h h' => hc x y ⟨j, h, h'⟩
  -- a smaller key counts a strict subset: its own index too
  have hlt : ∀ {xs xs' : List Int64} {v v' i i' : Int64}, c i v →
      (∀ j, j ∈ xs ↔ ∃ b, c j b ∧ (Obj.prod .long .long).lt (b, j) (v, i)) → xs.Nodup →
      (∀ j, j ∈ xs' ↔ ∃ b, c j b ∧ (Obj.prod .long .long).lt (b, j) (v', i')) → xs'.Nodup →
      (Obj.prod .long .long).lt (v, i) (v', i') → xs.length < xs'.length := by
    intro xs xs' v v' i i' hv hm hn hm' hn' hk
    rw [← List.toFinset_card_of_nodup hn, ← List.toFinset_card_of_nodup hn']
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, List.mem_toFinset.2 ((hm' i).2 ⟨v, hv, hk⟩), fun hi => ?_⟩
      obtain ⟨b, hb, hbk⟩ := (hm i).1 (List.mem_toFinset.1 hi)
      obtain rfl := hs _ _ _ hb hv
      exact Obj.lt_irrefl _ _ hbk
    · intro j hj
      obtain ⟨b, hb, hbk⟩ := (hm j).1 (List.mem_toFinset.1 hj)
      exact List.mem_toFinset.2 ((hm' j).2 ⟨b, hb, List.lt_trans hbk hk⟩)
  rw [keyLt_iff hc hv hv', ← pairLt v v' i i']
  rcases Obj.lt_trichotomy (Obj.prod .long .long) (v, i) (v', i') with hk | hk | hk
  · have := hlt hv hm hn hm' hn' hk
    exact ⟨fun _ => hk, fun _ => Int64.lt_iff_toInt_lt.2 (by omega)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Obj.key_inj _ _ _ hk)
    have e : xs.length = xs'.length := by
      rw [← List.toFinset_card_of_nodup hn, ← List.toFinset_card_of_nodup hn']
      congr 1; ext j; simp only [List.mem_toFinset, hm, hm']
    exact ⟨fun h => absurd (Int64.lt_iff_toInt_lt.1 h) (by omega), fun h => absurd h (Obj.lt_irrefl _ _)⟩
  · have := hlt hv' hm' hn' hm hn hk
    exact ⟨fun h => absurd (Int64.lt_iff_toInt_lt.1 h) (by omega),
      fun h => absurd (List.lt_trans h hk) (Obj.lt_irrefl _ _)⟩


/-- the grade of a simple `c` is injective (`iasc` simple) -/
@[rel law] theorem gradeSimple (N : Obj.long ⟶ Obj.long) (m : Int) (hN : N ≤ range 0 m) (c : Obj.long ⟶ Obj.long)
    (hc : c° ≫ c ≤ 𝟙) : (gradeOf N c) ≫ (gradeOf N c)° ≤ 𝟙 := by
  rintro i i' ⟨r, h, h'⟩
  obtain ⟨v, hv, -⟩ := gradeCount hN hc h
  obtain ⟨v', hv', -⟩ := gradeCount hN hc h'
  have e1 := (gradeLt hN hc h h').not.1 (lt_irrefl r)
  have e2 := (gradeLt hN hc h' h).not.1 (lt_irrefl r)
  rw [keyLt_iff hc hv hv'] at e1
  rw [keyLt_iff hc hv' hv] at e2
  show i = i'
  rcases lt_trichotomy v v' with h1 | rfl | h1
  · exact absurd (.inl h1) e1
  · rcases lt_trichotomy i i' with h2 | h2 | h2
    · exact absurd (.inr ⟨rfl, h2⟩) e1
    · exact h2
    · exact absurd (.inr ⟨rfl, h2⟩) e2
  · exact absurd (.inl h1) e2

/-- the grade of a simple `c` is simple (`iasc` injective) -/
@[rel law] theorem gradeInj (N : Obj.long ⟶ Obj.long) (m : Int) (hN : N ≤ range 0 m) (c : Obj.long ⟶ Obj.long)
    (hc : c° ≫ c ≤ 𝟙) :
    (gradeOf N c)° ≫ (gradeOf N c) ≤ 𝟙 := by
  rintro r r' ⟨i, h, h'⟩
  obtain ⟨v, hv, -⟩ := gradeCount hN hc h
  have hirr : ¬ keyLt c i i := by
    rw [keyLt_iff hc hv hv]
    rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h
  have e1 := (gradeLt hN hc h h').not.2 hirr
  have e2 := (gradeLt hN hc h' h).not.2 hirr
  show r = r'
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · exact absurd h1 e1
  · exact h1
  · exact absurd h1 e2

/-- the grade numbers the keys in order: conjugated by it, the order of ranks is the order of keys -/
@[rel law] theorem gradeKey (N : Obj.long ⟶ Obj.long) (m : Int) (hN : N ≤ range 0 m) (c : Obj.long ⟶ Obj.long)
    (hc : c° ≫ c ≤ 𝟙) (hr : ran (gradeOf N c)° = dom c) :
    (gradeOf N c) ≫ (· < ·) ≫ (gradeOf N c)° = keyLt c := by
  have hkd : ∀ {i j}, keyLt c i j → (∃ v, c i v) ∧ ∃ v, c j v := by
    rintro i j (⟨x, hx, y, -, hy⟩ | ⟨⟨x, hx, hy⟩, -⟩)
    · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · exact ⟨⟨x, hx⟩, ⟨x, hy⟩⟩
  have hrank : ∀ {i v}, c i v → ∃ r, (gradeOf N c)° r i := by
    intro i v hv
    have h1 : dom c i i := ⟨rfl, v, hv, hv⟩
    rw [← hr] at h1
    obtain ⟨-, r, h2, -⟩ := h1
    exact ⟨r, h2⟩
  ext i j
  show (∃ r, (gradeOf N c)° r i ∧ ∃ r', r < r' ∧ (gradeOf N c)° r' j) ↔ keyLt c i j
  constructor
  · rintro ⟨r, hri, r', hrr, hrj⟩
    exact (gradeLt hN hc hri hrj).1 hrr
  · intro hk
    obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hkd hk
    obtain ⟨r, hri⟩ := hrank hv
    obtain ⟨r', hrj⟩ := hrank hv'
    exact ⟨r, hri, r', (gradeLt hN hc hri hrj).2 hk, hrj⟩

end Rel.Prog
