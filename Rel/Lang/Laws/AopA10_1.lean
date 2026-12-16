import Rel.Lang.Laws.AopA7_2

/-! # Laws of AOP `A10_1.lean` (companion `10-greedy.typ`), on the concrete core

`F` is the list relator `F(R) = mapDen R`, so freyd's `Alg F A` is `T : [A] ⟶ A` and the base functor's `F.map` is `F(R)`.
The hylomorphism `H = ⦇h⦈ ⦇T⦈°` is a parameter `H : A ⟶ B` that is a fixed point of `H = T° F(H) h` (`hylo_fixed`), one
inequation for each theorem: a stronger form, with `⦇h⦈ ⦇T⦈°` as an instance. The prelude's `est(Q)` is freyd's
`est(Q ∪ 𝟙)`, so freyd's `≤` and `Q` are `R ∪ 𝟙` and `Q ∪ 𝟙`, with no reflexivity premise. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel Classical
open Rel.Core.Rel hiding inl inr junc

/-- The prelude's `est(Q)` reads: `c` of `xs`, and every `a` of `xs` is `c` or `Q`-after `c`. -/
theorem estP_iff {B : Obj} (Q : Tm B B) (ρ : Val) (xs : List B.El) (c : B.El) :
    (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl Q)))).den ρ xs c ↔ c ∈ xs ∧ ∀ a ∈ xs, c = a ∨ Q.den ρ c a := by
  rw [Tm.est_den, estDen_iff]
  refine and_congr_right fun _ => ?_
  simp only [← qtDen_iff, qtDen_estQ]
  refine ⟨fun h a ha => ?_, fun h ⟨a, ha, hne, hq⟩ => ?_⟩
  · by_cases hq : Q.den ρ c a
    · exact .inr hq
    · by_cases he : a = c
      · exact .inl he.symm
      · exact absurd ⟨a, ha, he, hq⟩ h
  · rcases h a ha with h | h
    · exact hne h.symm
    · exact hq h

/-! ### `Λ` and `est` on arrays meet Theorem 10.1's laws: they sit below the transpose and the extremum

`Core.InitialAlgebra.greedy_lower`/`greedy_upper` read `Λ(T°)`, `est(Q)`, `∋` only through these laws, so the arrays'
partial `lamDen`/`estDen` with `memDen` instantiate them as `Λ`, `est`, `∋` of `PowerAllegory` do in `greedy`. -/

/-- `lamDen X ≤ Λ X (Λ ∋)°`: the sorted array of `Λ X a` holds the set `Λ X a`, the one bridge from arrays to Core's `Λ`. -/
theorem lamDen_le_lam {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) :
    lamDen X ≤ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of _) X ≫
      (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of _) memDen)° :=
  fun a _ h => ⟨{b | X a b}, rfl, Set.ext fun b => (((lamDen_iff _ _ _).1 h).2 b).symm⟩

/-- `Λ(X) ≤ X / ∋ ⊓ (∋ / X)°`: Core's bound `lam_comp_recip_lam_le` at `m = memDen`, through `lamDen_le_lam`. -/
theorem lamDen_le {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) :
    lamDen X ≤ rdiv X memDen ⊓ (rdiv memDen X)° :=
  (lamDen_le_lam X).trans (Core.PowerAllegory.lam_comp_recip_lam_le (C := Core.RelObj) (X := .of _) (Y := .of _) X memDen)

/-- `Λ(X) ∋ ≤ X` on arrays. -/
theorem lamDen_comp_mem_le {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) : lamDen X ≫ memDen ≤ X :=
  (galois_rdiv memDen _ _).2 ((lamDen_le X).trans inf_le_left)

/-- `X° Λ(X) ≤ ∋°` on arrays. -/
theorem recip_comp_lamDen_le {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) : X° ≫ lamDen X ≤ memDen° :=
  recip_comp_le_recip ((lamDen_le X).trans inf_le_right)

/-- `∋° est(Q) ≤ (Q ⊔ 𝟙)°` on arrays, `Q` the pair test read back (`qtDen`). -/
theorem recip_mem_comp_estDen_le {B : Obj} (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) :
    memDen° ≫ estDen TQ ≤ (qtDen TQ ⊔ @Eq (Obj.El B))° :=
  calc memDen° ≫ estDen TQ ≤ memDen° ≫ ldiv memDen° (@Eq _ ⊔ (qtDen TQ)°) := comp_mono le_rfl inf_le_right
    _ ≤ @Eq _ ⊔ (qtDen TQ)° := (galois_ldiv _).l_u_le _
    _ = (qtDen TQ ⊔ @Eq (Obj.El B))° :=  by
      rw [recip_union, show (@Eq (Obj.El B))° = @Eq _ from Core.Allegory.recip_id (C := Core.RelObj) (X := .of (Obj.El B)), sup_comm]

/-- **Theorem 10.1 (i)** (freyd `greedy_dp_lower`) at the list relator: `Core.InitialAlgebra.greedy_lower` with `Λ`, `est` on arrays. -/
theorem Tm.greedyDpLower_den {A B : Obj} {T : Tm (.arr A) A} {h : Tm (.arr B) B} {H : Tm A B} {Q : Tm (.arr A) (.arr A)}
    {R : Tm B B} (ρ : Val)
    (hH : (Tm.comp (Tm.comp T.conv (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) H)) h).den ρ ≤ H.den ρ) :
    (Tm.comp (Tm.comp (Tm.comp (Tm.lam T.conv) (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl Q)))))
      (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B))
        (Tm.comp (Tm.lam H) (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl R))))))) h).den ρ ≤ H.den ρ := by
  simp only [Tm.den_comp_eq, Tm.den_lam_eq, Tm.fmap_den, Tm.est_den, mapDen_eq_listRelator, Relation.comp_assoc] at hH ⊢
  exact Core.InitialAlgebra.greedy_lower (R := listRelator) (T := T.den ρ) inf_le_left (lamDen_comp_mem_le _)
    ((comp_mono le_rfl inf_le_left).trans (lamDen_comp_mem_le _)) hH

/-- **Theorem 10.1 (ii)** (freyd `greedy_dp_upper`) at the list relator, `Q ∪ 𝟙` and `R ∪ 𝟙` freyd's `Q` and `≤`:
    `Core.InitialAlgebra.greedy_upper` with `Λ`, `est` on arrays. -/
theorem Tm.greedyDpUpper_den {A B : Obj} {T : Tm (.arr A) A} {h : Tm (.arr B) B} {H : Tm A B} {Q : Tm (.arr A) (.arr A)}
    {R : Tm B B} (ρ : Val)
    (hfix : H.den ρ ≤ (Tm.comp (Tm.comp T.conv (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) H)) h).den ρ)
    (hs : (Tm.comp h.conv h).den ρ ≤ (Tm.id (A := B)).den ρ)
    (hp : (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr B) (.arr B)) (Tm.join R Tm.id)) h).den ρ ≤
      (Tm.comp h (Tm.join R Tm.id)).den ρ)
    (htr : (Tm.comp (Tm.join R Tm.id) (Tm.join R Tm.id)).den ρ ≤ (Tm.join R Tm.id).den ρ)
    (hQ : (Tm.comp (Tm.comp (Tm.join Q Tm.id) (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) H)) h).den ρ ≤
      (Tm.comp (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B)) H) h) (Tm.join R Tm.id)).den ρ) :
    (Tm.comp (Tm.comp (Tm.comp (Tm.comp H.conv (Tm.lam T.conv))
      (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl Q)))))
      (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr B))
        (Tm.comp (Tm.lam H) (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl R))))))) h).den ρ ≤
      (Tm.join R.conv Tm.id).den ρ := by
  simp only [Tm.den_comp_eq, Tm.den_lam_eq, Tm.fmap_den, Tm.est_den, mapDen_eq_listRelator,
    Relation.comp_assoc] at hfix hs hp htr hQ ⊢
  refine le_trans (Core.InitialAlgebra.greedy_upper (R := listRelator) (T := T.den ρ) (Q' := (Q.join Tm.id).den ρ)
    (Q := (R.join Tm.id).den ρ) hfix
    (recip_comp_lamDen_le _) (by
      have := recip_mem_comp_estDen_le ((Tm.dom (.meet .outr (.comp .outl Q))).den ρ); rwa [qtDen_estQ] at this) ?_ hQ hp hs htr) (le_of_eq ?_)
  · rw [← Relation.comp_assoc]
    exact (comp_mono (recip_comp_lamDen_le _) le_rfl).trans (by
      have := recip_mem_comp_estDen_le ((Tm.dom (.meet .outr (.comp .outl R))).den ρ); rwa [qtDen_estQ] at this)
  · exact (show (R.den ρ ⊔ @Eq (Obj.El B))° = (R.den ρ)° ⊔ @Eq _ by
      rw [recip_union, show (@Eq (Obj.El B))° = @Eq _ from Core.Allegory.recip_id (C := Core.RelObj) (X := .of (Obj.El B))])

/-! ### Proposition 10.1: disjoint ranges -/

theorem map_inl_sorted {A B : Obj} (S1 : List A.El) :
    (S1.map (Sum.inl : A.El → Obj.El (.sum A B))).Pairwise (Obj.sum A B).lt ↔ S1.Pairwise A.lt := by
  rw [List.pairwise_map]; simp only [Obj.lt_inl]

theorem map_inr_sorted {A B : Obj} (S1 : List B.El) :
    (S1.map (Sum.inr : B.El → Obj.El (.sum A B))).Pairwise (Obj.sum A B).lt ↔ S1.Pairwise B.lt := by
  rw [List.pairwise_map]; simp only [Obj.lt_inr]

theorem exists_map_inl {X Y : Type} (S : List (X ⊕ Y)) (h : ∀ s ∈ S, ∃ x, s = Sum.inl x) :
    ∃ S1 : List X, S = S1.map Sum.inl := by
  induction S with
  | nil => exact ⟨[], rfl⟩
  | cons s S ih =>
    obtain ⟨x, rfl⟩ := h s (by simp)
    obtain ⟨S1, rfl⟩ := ih fun s hs => h s (by simp [hs])
    exact ⟨x :: S1, rfl⟩

theorem exists_map_inr {X Y : Type} (S : List (X ⊕ Y)) (h : ∀ s ∈ S, ∃ y, s = Sum.inr y) :
    ∃ S1 : List Y, S = S1.map Sum.inr := by
  induction S with
  | nil => exact ⟨[], rfl⟩
  | cons s S ih =>
    obtain ⟨y, rfl⟩ := h s (by simp)
    obtain ⟨S1, rfl⟩ := ih fun s hs => h s (by simp [hs])
    exact ⟨y :: S1, rfl⟩

/-- **Proposition 10.1** (B&dM p.245; companion `greedy-disjoint`, 10-greedy.typ:77, PDF p.138) over a relator `F`:
    `L` stands for `Λ([V₁,V₂]°)`, `Lᵢ` for `Λ(Vᵢ°)`, `E`, `Eᵢ` for `est(Q₁+Q₂)`, `est(Qᵢ)` and `rᵢ` for `ran(Vᵢ)`, read
    through the four laws the companion cites: the body splits by range (`hs`), on `ran(Vᵢ)` the decomposition is
    `Λ(Vᵢ°)` under `F(inᵢ)` (`hᵢ`, disjoint ranges), and `F(inᵢ) est(Q₁+Q₂) = est(Qᵢ) inᵢ` (`eᵢ`). -/
theorem greedy_disjoint (F : Core.Relator) {α β γ δ : Type} {L : _root_.Rel γ (F.F (α ⊕ β))}
    {L₁ : _root_.Rel γ (F.F α)} {L₂ : _root_.Rel γ (F.F β)} {E : _root_.Rel (F.F (α ⊕ β)) (α ⊕ β)}
    {E₁ : _root_.Rel (F.F α) α} {E₂ : _root_.Rel (F.F β) β} {U₁ : _root_.Rel α δ} {U₂ : _root_.Rel β δ}
    {r₁ r₂ : _root_.Rel γ γ}
    (hs : L ≫ E ≫ Core.Rel.junc U₁ U₂ = (r₁ ≫ L ≫ E ≫ Core.Rel.junc U₁ U₂) ⊔ (r₂ ≫ L ≫ E ≫ Core.Rel.junc U₁ U₂))
    (h₁ : r₁ ≫ L = r₁ ≫ L₁ ≫ F.map Core.Rel.inl) (h₂ : r₂ ≫ L = r₂ ≫ L₂ ≫ F.map Core.Rel.inr)
    (e₁ : F.map Core.Rel.inl ≫ E = E₁ ≫ Core.Rel.inl) (e₂ : F.map Core.Rel.inr ≫ E = E₂ ≫ Core.Rel.inr) :
    L ≫ E ≫ Core.Rel.junc U₁ U₂ = (r₁ ≫ L₁ ≫ E₁ ≫ U₁) ⊔ (r₂ ≫ L₂ ≫ E₂ ≫ U₂) :=
  calc L ≫ E ≫ Core.Rel.junc U₁ U₂
      = (r₁ ≫ L ≫ E ≫ Core.Rel.junc U₁ U₂) ⊔ (r₂ ≫ L ≫ E ≫ Core.Rel.junc U₁ U₂) := hs
    _ = (r₁ ≫ L₁ ≫ F.map Core.Rel.inl ≫ E ≫ Core.Rel.junc U₁ U₂) ⊔ (r₂ ≫ L ≫ E ≫ Core.Rel.junc U₁ U₂) := by
        congr 1; rw [← Relation.comp_assoc, h₁]; simp only [Relation.comp_assoc]
    _ = (r₁ ≫ L₁ ≫ F.map Core.Rel.inl ≫ E ≫ Core.Rel.junc U₁ U₂)
          ⊔ (r₂ ≫ L₂ ≫ F.map Core.Rel.inr ≫ E ≫ Core.Rel.junc U₁ U₂) := by
        congr 1; rw [← Relation.comp_assoc, h₂]; simp only [Relation.comp_assoc]
    _ = (r₁ ≫ L₁ ≫ E₁ ≫ Core.Rel.inl ≫ Core.Rel.junc U₁ U₂)
          ⊔ (r₂ ≫ L₂ ≫ F.map Core.Rel.inr ≫ E ≫ Core.Rel.junc U₁ U₂) := by
        congr 1; exact congrArg (r₁ ≫ L₁ ≫ ·) (by rw [← Relation.comp_assoc, e₁, Relation.comp_assoc])
    _ = (r₁ ≫ L₁ ≫ E₁ ≫ Core.Rel.inl ≫ Core.Rel.junc U₁ U₂)
          ⊔ (r₂ ≫ L₂ ≫ E₂ ≫ Core.Rel.inr ≫ Core.Rel.junc U₁ U₂) := by
        congr 1; exact congrArg (r₂ ≫ L₂ ≫ ·) (by rw [← Relation.comp_assoc, e₂, Relation.comp_assoc])
    _ = (r₁ ≫ L₁ ≫ E₁ ≫ U₁) ⊔ (r₂ ≫ L₂ ≫ E₂ ≫ Core.Rel.inr ≫ Core.Rel.junc U₁ U₂) := by
        rw [Core.Rel.inl_junc]
    _ = (r₁ ≫ L₁ ≫ E₁ ≫ U₁) ⊔ (r₂ ≫ L₂ ≫ E₂ ≫ U₂) := by rw [Core.Rel.inr_junc]

/-- **Proposition 10.1** (B&dM p.245) on arrays: `greedy_disjoint` at the list relator. With `V₁`, `V₂` of disjoint
    ranges the sorted array of `Λ([V₁,V₂]°)` at `a ∈ ran(Vᵢ)` is that of `Λ(Vᵢ°)` under `inᵢ` (`h₁`, `h₂`), and the
    `Q₁ + Q₂`-extreme of `inᵢ`-images is the `inᵢ` of the `Qᵢ`-extreme (`e₁`, `e₂`). -/
theorem greedyDisjoint_core {A B C D : Obj}
    (V1 : _root_.Rel (Obj.El A) (Obj.El C)) (V2 : _root_.Rel (Obj.El B) (Obj.El C))
    (U1 : _root_.Rel (Obj.El A) (Obj.El D)) (U2 : _root_.Rel (Obj.El B) (Obj.El D))
    (Q1 : _root_.Rel (Obj.El A) (Obj.El A)) (Q2 : _root_.Rel (Obj.El B) (Obj.El B))
    (JV : _root_.Rel (Obj.El C) (Obj.El (.sum A B))) (JU : _root_.Rel (Obj.El (.sum A B)) (Obj.El D))
    (Qs : _root_.Rel (Obj.El (.sum A B)) (Obj.El (.sum A B)))
    (E : _root_.Rel (Obj.El (.arr (.sum A B))) (Obj.El (.sum A B)))
    (E1 : _root_.Rel (Obj.El (.arr A)) (Obj.El A)) (E2 : _root_.Rel (Obj.El (.arr B)) (Obj.El B))
    (R1 : _root_.Rel (Obj.El C) (Obj.El C)) (R2 : _root_.Rel (Obj.El C) (Obj.El C))
    (hJV : ∀ a t, JV a t ↔ (∃ x, V1 x a ∧ t = Sum.inl x) ∨ (∃ y, V2 y a ∧ t = Sum.inr y))
    (hJU : ∀ t z, JU t z ↔ (∃ x, t = Sum.inl x ∧ U1 x z) ∨ (∃ y, t = Sum.inr y ∧ U2 y z))
    (hQs : ∀ s t, Qs s t ↔ (∃ x y, s = Sum.inl x ∧ t = Sum.inl y ∧ Q1 x y) ∨ (∃ x y, s = Sum.inr x ∧ t = Sum.inr y ∧ Q2 x y))
    (hE : ∀ S t, E S t ↔ t ∈ S ∧ ∀ s ∈ S, t = s ∨ Qs t s)
    (hE1 : ∀ S t, E1 S t ↔ t ∈ S ∧ ∀ s ∈ S, t = s ∨ Q1 t s)
    (hE2 : ∀ S t, E2 S t ↔ t ∈ S ∧ ∀ s ∈ S, t = s ∨ Q2 t s)
    (hR1 : ∀ a w, R1 a w ↔ a = w ∧ ∃ m, V1 m a) (hR2 : ∀ a w, R2 a w ↔ a = w ∧ ∃ m, V2 m a)
    (hd : ∀ a x y, V1 x a → V2 y a → False) :
    ((lamDen JV ≫ E) ≫ JU) =
      ((((R1 ≫ lamDen V1°) ≫ E1) ≫ U1) ⊔ (((R2 ≫ lamDen V2°) ≫ E2) ≫ U2)) := by
  have hF : ∀ {X Y : Type} (f : X → Y) (xs : List X) (ys : List Y),
      List.Forall₂ (Core.Rel.graph f) xs ys ↔ ys = xs.map f := by
    intro X Y f xs
    induction xs with
    | nil => intro ys; cases ys <;> simp
    | cons x xs ih => intro ys; cases ys <;> simp [ih, Core.Rel.graph]
  have hJ : JU = Core.Rel.junc U1 U2 := Core.Rel.ext fun t z => by
    rw [hJU]
    constructor
    · rintro (⟨x, rfl, h⟩ | ⟨y, rfl, h⟩)
      · exact .inl ⟨x, rfl, h⟩
      · exact .inr ⟨y, rfl, h⟩
    · rintro (⟨x, e, h⟩ | ⟨y, e, h⟩)
      · exact .inl ⟨x, e, h⟩
      · exact .inr ⟨y, e, h⟩
  -- `hs` is the range split `eq_dom_comp_junc_of_le`; `hJV`, `hRᵢ` read as `JV = [V1, V2]°`, `Rᵢ = dom Vᵢ°`
  have hjv : JV = (Core.Rel.junc V1 V2)° := Core.Rel.ext fun a t => by
    rw [hJV]; cases t <;> simp [junc_inl, junc_inr, flip]
  have hr : ∀ {X : Obj} (V : _root_.Rel (Obj.El X) (Obj.El C)) (R : _root_.Rel (Obj.El C) (Obj.El C)),
      (∀ a w, R a w ↔ a = w ∧ ∃ m, V m a) → R = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V° :=
    fun V R hR => Core.Rel.ext fun a w => (hR a w).trans
      ⟨fun ⟨e, m, hm⟩ => ⟨e, m, hm, e ▸ hm⟩, fun ⟨e, m, hm, _⟩ => ⟨e, m, hm⟩⟩
  have hs : lamDen JV ≫ E ≫ Core.Rel.junc U1 U2 =
      (R1 ≫ lamDen JV ≫ E ≫ Core.Rel.junc U1 U2) ⊔ (R2 ≫ lamDen JV ≫ E ≫ Core.Rel.junc U1 U2) := by
    rw [hr V1 R1 hR1, hr V2 R2 hR2]
    exact Core.DistributiveAllegory.eq_dom_comp_junc_of_le (C := Core.RelObj) (S := .of _) (Z := .of (Obj.El C))
      (W := .of (Obj.El D)) (K := Core.Rel.junc U1 U2) Core.Rel.isCoproduct <|
        calc lamDen JV ≫ E ≫ Core.Rel.junc U1 U2 = (lamDen JV ≫ E) ≫ Core.Rel.junc U1 U2 := by
              rw [Relation.comp_assoc]
          _ ≤ JV ≫ Core.Rel.junc U1 U2 := Core.Allegory.comp_mono (C := Core.RelObj)
              ((Core.Allegory.comp_mono (C := Core.RelObj) le_rfl fun S t h => ((hE S t).1 h).1).trans
                (lamDen_comp_mem_le JV)) le_rfl
          _ = (Core.Rel.junc V1 V2)° ≫ Core.Rel.junc U1 U2 := by rw [hjv]
  have h₁ : R1 ≫ lamDen JV = R1 ≫ lamDen V1° ≫ listRelator.map Core.Rel.inl := Core.Rel.ext fun a S => by
    show (∃ a', R1 a a' ∧ lamDen JV a' S) ↔
      ∃ a', R1 a a' ∧ ∃ S1, lamDen V1° a' S1 ∧ List.Forall₂ (Core.Rel.graph Sum.inl) S1 S
    constructor
    · rintro ⟨a', hR, hS⟩
      obtain ⟨rfl, x, hx⟩ := (hR1 _ _).1 hR
      obtain ⟨hsort, hmem⟩ := (lamDen_iff _ _ _).1 hS
      obtain ⟨S1, rfl⟩ := exists_map_inl S fun s hs => by
        rcases (hJV _ _).1 ((hmem s).1 hs) with ⟨x', _, e⟩ | ⟨y, hy, e⟩
        · exact ⟨x', e⟩
        · exact (hd _ x y hx hy).elim
      have hin : ∀ b, (Sum.inl b : Obj.El (.sum A B)) ∈ S1.map Sum.inl ↔ b ∈ S1 := fun b => by simp
      refine ⟨_, hR, S1, (lamDen_iff _ _ _).2 ⟨(map_inl_sorted S1).1 hsort, fun b => ?_⟩, (hF _ _ _).2 rfl⟩
      refine ⟨fun hb => ?_, fun hb => (hin b).1 ((hmem _).2 ((hJV _ _).2 (.inl ⟨b, hb, rfl⟩)))⟩
      rcases (hJV _ _).1 ((hmem _).1 ((hin b).2 hb)) with ⟨x', h', e⟩ | ⟨y, _, e⟩
      · cases e; exact h'
      · cases e
    · rintro ⟨a', hR, S1, hS1, hF1⟩
      rw [hF] at hF1; subst hF1
      obtain ⟨rfl, m, hm⟩ := (hR1 _ _).1 hR
      obtain ⟨hs1, hmem1⟩ := (lamDen_iff _ _ _).1 hS1
      refine ⟨_, hR, (lamDen_iff _ _ _).2 ⟨(map_inl_sorted S1).2 hs1, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩⟩
      · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hs
        exact (hJV _ _).2 (.inl ⟨x', (hmem1 x').1 hx', rfl⟩)
      · rcases (hJV _ _).1 hs with ⟨x', h', rfl⟩ | ⟨y, hy, rfl⟩
        · exact List.mem_map.2 ⟨x', (hmem1 x').2 h', rfl⟩
        · exact (hd _ m y hm hy).elim
  have h₂ : R2 ≫ lamDen JV = R2 ≫ lamDen V2° ≫ listRelator.map Core.Rel.inr := Core.Rel.ext fun a S => by
    show (∃ a', R2 a a' ∧ lamDen JV a' S) ↔
      ∃ a', R2 a a' ∧ ∃ S1, lamDen V2° a' S1 ∧ List.Forall₂ (Core.Rel.graph Sum.inr) S1 S
    constructor
    · rintro ⟨a', hR, hS⟩
      obtain ⟨rfl, y, hy⟩ := (hR2 _ _).1 hR
      obtain ⟨hsort, hmem⟩ := (lamDen_iff _ _ _).1 hS
      obtain ⟨S1, rfl⟩ := exists_map_inr S fun s hs => by
        rcases (hJV _ _).1 ((hmem s).1 hs) with ⟨x', hx', e⟩ | ⟨y', _, e⟩
        · exact (hd _ x' y hx' hy).elim
        · exact ⟨y', e⟩
      have hin : ∀ b, (Sum.inr b : Obj.El (.sum A B)) ∈ S1.map Sum.inr ↔ b ∈ S1 := fun b => by simp
      refine ⟨_, hR, S1, (lamDen_iff _ _ _).2 ⟨(map_inr_sorted S1).1 hsort, fun b => ?_⟩, (hF _ _ _).2 rfl⟩
      refine ⟨fun hb => ?_, fun hb => (hin b).1 ((hmem _).2 ((hJV _ _).2 (.inr ⟨b, hb, rfl⟩)))⟩
      rcases (hJV _ _).1 ((hmem _).1 ((hin b).2 hb)) with ⟨x', _, e⟩ | ⟨y', h', e⟩
      · cases e
      · cases e; exact h'
    · rintro ⟨a', hR, S1, hS1, hF1⟩
      rw [hF] at hF1; subst hF1
      obtain ⟨rfl, m, hm⟩ := (hR2 _ _).1 hR
      obtain ⟨hs1, hmem1⟩ := (lamDen_iff _ _ _).1 hS1
      refine ⟨_, hR, (lamDen_iff _ _ _).2 ⟨(map_inr_sorted S1).2 hs1, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩⟩
      · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hs
        exact (hJV _ _).2 (.inr ⟨y', (hmem1 y').1 hy', rfl⟩)
      · rcases (hJV _ _).1 hs with ⟨x', hx', rfl⟩ | ⟨y', h', rfl⟩
        · exact (hd _ x' m hx' hm).elim
        · exact List.mem_map.2 ⟨y', (hmem1 y').2 h', rfl⟩
  have e₁ : listRelator.map Core.Rel.inl ≫ E = E1 ≫ Core.Rel.inl := Core.Rel.ext fun S t => by
    show (∃ S', List.Forall₂ (Core.Rel.graph Sum.inl) S S' ∧ E S' t) ↔ ∃ x, E1 S x ∧ t = Sum.inl x
    constructor
    · rintro ⟨S', hS, hEt⟩
      rw [hF] at hS; subst hS
      obtain ⟨ht, hmin⟩ := (hE _ _).1 hEt
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      refine ⟨x, (hE1 _ _).2 ⟨hx, fun s hs => ?_⟩, rfl⟩
      rcases hmin _ (List.mem_map.2 ⟨s, hs, rfl⟩) with e | h
      · exact .inl (Sum.inl.inj e)
      · rcases (hQs _ _).1 h with ⟨x1, y1, e1, e2, hq⟩ | ⟨x1, y1, e1, _⟩
        · cases e1; cases e2; exact .inr hq
        · cases e1
    · rintro ⟨x, hEx, rfl⟩
      obtain ⟨hx, hmin⟩ := (hE1 _ _).1 hEx
      refine ⟨S.map Sum.inl, (hF _ _ _).2 rfl, (hE _ _).2 ⟨List.mem_map.2 ⟨x, hx, rfl⟩, fun s hs => ?_⟩⟩
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
      rcases hmin s' hs' with e | h
      · exact .inl (by rw [e])
      · exact .inr ((hQs _ _).2 (.inl ⟨x, s', rfl, rfl, h⟩))
  have e₂ : listRelator.map Core.Rel.inr ≫ E = E2 ≫ Core.Rel.inr := Core.Rel.ext fun S t => by
    show (∃ S', List.Forall₂ (Core.Rel.graph Sum.inr) S S' ∧ E S' t) ↔ ∃ y, E2 S y ∧ t = Sum.inr y
    constructor
    · rintro ⟨S', hS, hEt⟩
      rw [hF] at hS; subst hS
      obtain ⟨ht, hmin⟩ := (hE _ _).1 hEt
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      refine ⟨y, (hE2 _ _).2 ⟨hy, fun s hs => ?_⟩, rfl⟩
      rcases hmin _ (List.mem_map.2 ⟨s, hs, rfl⟩) with e | h
      · exact .inl (Sum.inr.inj e)
      · rcases (hQs _ _).1 h with ⟨x1, y1, e1, _⟩ | ⟨x1, y1, e1, e2, hq⟩
        · cases e1
        · cases e1; cases e2; exact .inr hq
    · rintro ⟨y, hEy, rfl⟩
      obtain ⟨hy, hmin⟩ := (hE2 _ _).1 hEy
      refine ⟨S.map Sum.inr, (hF _ _ _).2 rfl, (hE _ _).2 ⟨List.mem_map.2 ⟨y, hy, rfl⟩, fun s hs => ?_⟩⟩
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
      rcases hmin s' hs' with e | h
      · exact .inl (by rw [e])
      · exact .inr ((hQs _ _).2 (.inr ⟨y, s', rfl, rfl, h⟩))
  rw [hJ]
  simpa only [Relation.comp_assoc] using greedy_disjoint listRelator hs h₁ h₂ e₁ e₂

/-- **Proposition 10.1** (freyd `greedy_disjoint_ranges`), `Q₁ + Q₂ = [Q₁ inl, Q₂ inr]`, `V₂ V₁° = 𝟘` read as `V₁`, `V₂`
    having no common image. -/
theorem Tm.greedyDisjointRanges_den {A B C D : Obj} {V₁ : Tm A C} {V₂ : Tm B C} {U₁ : Tm A D} {U₂ : Tm B D}
    {Q₁ : Tm A A} {Q₂ : Tm B B} (ρ : Val) (hd : (Tm.comp V₂ V₁.conv).den ρ = Tm.zero.den ρ) :
    (Tm.comp (Tm.comp (Tm.lam (Tm.join (Tm.comp V₁.conv Tm.inl) (Tm.comp V₂.conv Tm.inr)))
      (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl
        (Tm.join (Tm.comp Tm.inl.conv (Tm.comp Q₁ Tm.inl)) (Tm.comp Tm.inr.conv (Tm.comp Q₂ Tm.inr))))))))
      (Tm.join (Tm.comp Tm.inl.conv U₁) (Tm.comp Tm.inr.conv U₂))).den ρ =
    (Tm.join (Tm.comp (Tm.comp (Tm.comp (Tm.ran V₁) (Tm.lam V₁.conv))
        (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl Q₁))))) U₁)
      (Tm.comp (Tm.comp (Tm.comp (Tm.ran V₂) (Tm.lam V₂.conv))
        (Tm.est (Tm.dom (Tm.meet Tm.outr (Tm.comp Tm.outl Q₂))))) U₂)).den ρ := by
  have hd' : ∀ a x y, V₁.den ρ x a → V₂.den ρ y a → False := fun a x y h1 h2 => by
    have h3 : (Tm.comp V₂ V₁.conv).den ρ y x := ⟨a, h2, h1⟩
    rw [hd] at h3
    exact h3
  simp only [Tm.den_comp_eq, Tm.den_lam_eq]
  refine greedyDisjoint_core (V₁.den ρ) (V₂.den ρ) (U₁.den ρ) (U₂.den ρ) (Q₁.den ρ) (Q₂.den ρ) _ _
    ((Tm.join (Tm.comp Tm.inl.conv (Tm.comp Q₁ Tm.inl)) (Tm.comp Tm.inr.conv (Tm.comp Q₂ Tm.inr))).den ρ) _ _ _ _ _
    ?_ ?_ ?_ (fun S t => estP_iff _ ρ S t) (fun S t => estP_iff Q₁ ρ S t) (fun S t => estP_iff Q₂ ρ S t)
    (fun a w => Tm.ran_den' ρ V₁ a w) (fun a w => Tm.ran_den' ρ V₂ a w) hd'
  · intro a t
    simp only [Tm.den, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph]
  · intro t z
    simp only [Tm.den, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph]
  · intro s t
    simp only [Tm.den, Relation.Comp, Pi.sup_apply, sup_Prop_eq, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph]
    constructor
    · rintro (⟨x, hs, y, hq, ht⟩ | ⟨x, hs, y, hq, ht⟩)
      · exact .inl ⟨x, y, hs, ht, hq⟩
      · exact .inr ⟨x, y, hs, ht, hq⟩
    · rintro (⟨x, y, hs, ht, hq⟩ | ⟨x, y, hs, ht, hq⟩)
      · exact .inl ⟨x, hs, y, hq, ht⟩
      · exact .inr ⟨x, hs, y, hq, ht⟩

end Rel.Lang
