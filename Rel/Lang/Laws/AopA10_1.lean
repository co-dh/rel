module

public import Rel.Lang.Laws.AopA7_2

@[expose] public section

/-! # Laws of AOP `A10_1.lean` (companion `10-greedy.typ`), on the concrete core

`F` is the list relator `F(R) = mapDen R`, so freyd's `Alg F A` is `T : [A] ⟶ A` and the base functor's `F.map` is `F(R)`.
The hylomorphism `H = ⦇h⦈ ⦇T⦈°` is a parameter `H : A ⟶ B` that is a fixed point of `H = T° F(H) h` (`hylo_fixed`), one
inequation for each theorem: a stronger form, with `⦇h⦈ ⦇T⦈°` as an instance. The prelude's `est(Q)` is freyd's
`est(Q ∪ 𝟙)`, so freyd's `≤` and `Q` are `R ∪ 𝟙` and `Q ∪ 𝟙`, with no reflexivity premise. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel Classical
open Rel.Core.Rel hiding inl inr junc

/-! ### `Λ` and `est` on arrays meet Theorem 10.1's laws: they sit below the transpose and the extremum

`Core.InitialAlgebra.greedy_lower`/`greedy_upper` read `Λ(T°)`, `est(Q)`, `∋` only through these laws, so the arrays'
partial `lamDen`/`estDen` with `memDen` instantiate them as `Λ`, `est`, `∋` of `PowerAllegory` do in `greedy`. -/

/-- `Λ(X) ≤ X / ∋ ⊓ (∋ / X)°`: Core's bound `lam_comp_recip_lam_le` at `m = memDen`, through `lamDen_eq_lam`. -/
theorem lamDen_le {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) :
    lamDen X ≤ X / memDen ⊓ (memDen / X)° :=
  calc lamDen X = _ := lamDen_eq_lam X
    _ ≤ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of _) X ≫
          (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of _) memDen)° ≫ @Eq _ :=
        comp_mono le_rfl (comp_mono le_rfl fun _ _ h => h.1)
    _ ≤ X / memDen ⊓ (memDen / X)° := by
        rw [Relation.comp_eq]
        exact Core.PowerAllegory.lam_comp_recip_lam_le (C := Core.RelObj) (X := .of _) (Y := .of _) X memDen

/-- `Λ(X) ∋ ≤ X` on arrays. -/
theorem lamDen_comp_mem_le {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) : lamDen X ≫ memDen ≤ X :=
  (galois_rdiv memDen _ _).2 ((lamDen_le X).trans inf_le_left)

/-- `X° Λ(X) ≤ ∋°` on arrays. -/
theorem recip_comp_lamDen_le {A B : Obj} (X : _root_.Rel (Obj.El A) (Obj.El B)) : X° ≫ lamDen X ≤ memDen° :=
  Core.DivisionAllegory.recip_comp_le_recip (C := Core.RelObj) ((lamDen_le X).trans inf_le_right)

/-- `∋° est(Q) ≤ (Q ⊔ 𝟙)°` on arrays, `Q` the pair test read back (`qtDen`). -/
theorem recip_mem_comp_estDen_le {B : Obj} (TQ : _root_.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B))) :
    memDen° ≫ estDen TQ ≤ (qtDen TQ ⊔ @Eq (Obj.El B))° :=
  calc memDen° ≫ estDen TQ ≤ memDen° ≫ (memDen° \ (@Eq _ ⊔ (qtDen TQ)°)) := comp_mono le_rfl inf_le_right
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
  exact Core.InitialAlgebra.greedy_lower (R := Core.listRelator) (T := T.den ρ) inf_le_left (lamDen_comp_mem_le _)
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
  refine le_trans (Core.InitialAlgebra.greedy_upper (R := Core.listRelator) (T := T.den ρ) (Q' := (Q.join Tm.id).den ρ)
    (Q := (R.join Tm.id).den ρ) hfix
    (recip_comp_lamDen_le _) (by
      have := recip_mem_comp_estDen_le ((Tm.dom (.meet .outr (.comp .outl Q))).den ρ); rwa [qtDen_estQ] at this) ?_ hQ hp hs htr) (le_of_eq ?_)
  · rw [← Relation.comp_assoc]
    exact (comp_mono (recip_comp_lamDen_le _) le_rfl).trans (by
      have := recip_mem_comp_estDen_le ((Tm.dom (.meet .outr (.comp .outl R))).den ρ); rwa [qtDen_estQ] at this)
  · exact (show (R.den ρ ⊔ @Eq (Obj.El B))° = (R.den ρ)° ⊔ @Eq _ by
      rw [recip_union, show (@Eq (Obj.El B))° = @Eq _ from Core.Allegory.recip_id (C := Core.RelObj) (X := .of (Obj.El B))])

/-! ### Proposition 10.1: disjoint ranges -/

/-- `Λ(R f) = Λ(R) F(f)` on arrays (`lam_comp_map` at the list relator) for an order embedding `f`: the sorted array of
    the `f`-images is the `f`-image of the sorted array. The one place the array order meets `inl`, `inr`. -/
theorem lamDen_comp_graph {A B C : Obj} (R : _root_.Rel A.El B.El) {f : B.El → C.El} (hf : Function.Injective f)
    (hlt : ∀ x y, C.lt (f x) (f y) ↔ B.lt x y) :
    lamDen (R ≫ graph f) = lamDen R ≫ Core.listRelator.map (graph f) := Core.Rel.ext fun a ys => by
  have hF : ∀ zs : List B.El, ∀ ys : List C.El, List.Forall₂ (graph f) zs ys ↔ ys = zs.map f := fun zs => by
    induction zs with
    | nil => intro ys; cases ys <;> simp
    | cons z zs ih => intro ys; cases ys <;> simp [ih, graph]
  have lift : ∀ ys : List C.El, (∀ y ∈ ys, ∃ b, y = f b) → ∃ zs : List B.El, ys = zs.map f := fun ys => by
    induction ys with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons y ys ih =>
      intro h
      obtain ⟨b, rfl⟩ := h y (by simp)
      obtain ⟨zs, rfl⟩ := ih fun y hy => h y (by simp [hy])
      exact ⟨b :: zs, rfl⟩
  show lamDen (R ≫ graph f) a ys ↔ ∃ zs, lamDen R a zs ∧ List.Forall₂ (graph f) zs ys
  simp only [lamDen_iff, hF]
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨zs, rfl⟩ := lift ys fun y hy => let ⟨b, _, e⟩ := (h y).1 hy; ⟨b, e⟩
    exact ⟨zs, ⟨List.pairwise_map.1 hs |>.imp (hlt _ _).1, fun b =>
      (List.mem_map_of_injective hf).symm.trans ((h (f b)).trans ⟨fun ⟨_, hb, e⟩ => hf e ▸ hb, fun hb => ⟨b, hb, rfl⟩⟩)⟩, rfl⟩
  · rintro ⟨zs, ⟨hs, h⟩, rfl⟩
    exact ⟨List.pairwise_map.2 (hs.imp (hlt _ _).2), fun y => ⟨fun hy => let ⟨b, hb, e⟩ := List.mem_map.1 hy; ⟨b, (h b).1 hb, e.symm⟩,
      fun ⟨b, hb, e⟩ => e ▸ List.mem_map_of_mem ((h b).2 hb)⟩⟩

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

/-- **Proposition 10.1** (B&dM p.245) on arrays: `greedy_disjoint` at the list relator, every hypothesis a law. The
    split by range is `eq_dom_comp_junc_of_le`; on `ran(V₁)`, `Λ([V₁,V₂]°) = Λ(V₁°) P(inl)` (`ran_lam_junc_recip_inl`,
    disjoint ranges) and `Λ(V₁°) P(inl)` is `lamDen(V₁°) F(inl)` (`lam_comp_map`, `lamDen_comp_graph`); `F(inl) Λ(∋) =
    Λ(∋) P(inl)` (`map_comp_lam`) and `P(inl) est(Q₁+Q₂) = est(Q₁) inl` (`powerRel_inl_est`). -/
theorem greedyDisjoint_core {A B C D : Obj}
    (V1 : _root_.Rel (Obj.El A) (Obj.El C)) (V2 : _root_.Rel (Obj.El B) (Obj.El C))
    (U1 : _root_.Rel (Obj.El A) (Obj.El D)) (U2 : _root_.Rel (Obj.El B) (Obj.El D))
    (Q1 : _root_.Rel (Obj.El A) (Obj.El A)) (Q2 : _root_.Rel (Obj.El B) (Obj.El B)) (hd : V2 ≫ V1° = ⊥) :
    lamDen (A := C) (B := .sum A B) (Core.Rel.junc V1 V2)° ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr))) ≫ Core.Rel.junc U1 U2 =
      (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ lamDen V1° ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr A))) (Y := .of (Obj.El A)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El A)) Q1) ≫ U1) ⊔
        (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ lamDen V2° ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of (Obj.El B)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El B)) Q2) ≫ U2) :=
  have hc := Core.Rel.isCoproduct (α := A.El) (β := B.El)
  have hlE : @Eq A.El ≤ Core.Rel.inl ≫ (Core.Rel.inl : _root_.Rel A.El (A.El ⊕ B.El))° := hc.inl_recip.ge
  have hlS : (Core.Rel.inl : _root_.Rel A.El (A.El ⊕ B.El))° ≫ Core.Rel.inl ≤ @Eq _ := le_sup_left.trans hc.cover.le
  have hrE : @Eq B.El ≤ Core.Rel.inr ≫ (Core.Rel.inr : _root_.Rel B.El (A.El ⊕ B.El))° := hc.inr_recip.ge
  have hrS : (Core.Rel.inr : _root_.Rel B.El (A.El ⊕ B.El))° ≫ Core.Rel.inr ≤ @Eq _ := le_sup_right.trans hc.cover.le
  have hd' : V1 ≫ V2° = ⊥ :=
    (Core.Allegory.recip_comp (C := Core.RelObj) (X := .of _) (Y := .of _) (Z := .of _) V2 V1°).symm.trans (congrArg flip hd)
  have hs := Core.DistributiveAllegory.eq_dom_comp_junc_of_le (C := Core.RelObj) (S := .of _) (Z := .of (Obj.El C))
      (W := .of (Obj.El D)) (K := Core.Rel.junc U1 U2) hc <|
    calc lamDen (A := C) (B := .sum A B) (Core.Rel.junc V1 V2)° ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr))) ≫ Core.Rel.junc U1 U2
        = (lamDen (A := C) (B := .sum A B) (Core.Rel.junc V1 V2)° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr))) ≫ Core.Rel.junc U1 U2 := (Relation.comp_assoc ..).symm
      _ ≤ (Core.Rel.junc V1 V2)° ≫ Core.Rel.junc U1 U2 := comp_mono
          ((comp_mono le_rfl (Core.PowerAllegory.Λ_comp_est_le (C := Core.RelObj) _ _)).trans (lamDen_comp_mem_le _)) le_rfl
  have h₁ : Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ lamDen (A := C) (B := .sum A B) (Core.Rel.junc V1 V2)° = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ lamDen V1° ≫ Core.listRelator.map Core.Rel.inl :=
    calc Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ lamDen (A := C) (B := .sum A B) (Core.Rel.junc V1 V2)°
        = (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc V1 V2)°) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) := by rw [lamDen_eq_lam]; simp only [Relation.comp_assoc]
      _ = (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫
            Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of A.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inl) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) :=
          congrArg (· ≫ _) (Core.PowerAllegory.ran_lam_junc_recip_inl hc hd)
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫
            Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of A.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inl) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) := by simp only [Relation.comp_assoc]
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of (Obj.El (.sum A B))) (V1° ≫ Core.Rel.inl) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) :=
          congrArg (fun x => Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ x ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt)) (Core.PowerAllegory.lam_comp_map (C := Core.RelObj) (X := .of A.El) (Y := .of (Obj.El (.sum A B))) hlE hlS V1°).symm
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ lamDen (V1° ≫ Core.Rel.inl) := by rw [lamDen_eq_lam]
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ lamDen V1° ≫ Core.listRelator.map Core.Rel.inl := 
          congrArg (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V1° ≫ ·) (lamDen_comp_graph (C := .sum A B) _ Sum.inl_injective fun _ _ => Obj.lt_inl _ _ _ _)
  have h₂ : Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ lamDen (A := C) (B := .sum A B) (Core.Rel.junc V1 V2)° = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ lamDen V2° ≫ Core.listRelator.map Core.Rel.inr :=
    calc Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ lamDen (A := C) (B := .sum A B) (Core.Rel.junc V1 V2)°
        = (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc V1 V2)°) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) := by rw [lamDen_eq_lam]; simp only [Relation.comp_assoc]
      _ = (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫
            Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of B.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inr) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) :=
          congrArg (· ≫ _) (Core.PowerAllegory.ran_lam_junc_recip_inr hc hd')
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫
            Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of B.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inr) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) := by simp only [Relation.comp_assoc]
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of _) (Y := .of (Obj.El (.sum A B))) (V2° ≫ Core.Rel.inr) ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt) :=
          congrArg (fun x => Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ x ≫ (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen)° ≫ corefl (List.Pairwise (Obj.sum A B).lt)) (Core.PowerAllegory.lam_comp_map (C := Core.RelObj) (X := .of B.El) (Y := .of (Obj.El (.sum A B))) hrE hrS V2°).symm
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ lamDen (V2° ≫ Core.Rel.inr) := by rw [lamDen_eq_lam]
      _ = Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ lamDen V2° ≫ Core.listRelator.map Core.Rel.inr := 
          congrArg (Core.Allegory.dom (C := Core.RelObj) (X := .of _) (Y := .of _) V2° ≫ ·) (lamDen_comp_graph (C := .sum A B) _ Sum.inr_injective fun _ _ => Obj.lt_inr _ _ _ _)
  have e₁ : Core.listRelator.map Core.Rel.inl ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) =
      (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr A))) (Y := .of (Obj.El A)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El A)) Q1) ≫ Core.Rel.inl :=
    calc Core.listRelator.map Core.Rel.inl ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr))
        = (Core.listRelator.map Core.Rel.inl ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen) ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) := (Relation.comp_assoc ..).symm
      _ = (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr A))) (Y := .of (Obj.El A)) memDen ≫ Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of A.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inl) ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) :=
          congrArg (· ≫ _) (listMembership.map_comp_lam hlE hlS)
      _ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr A))) (Y := .of (Obj.El A)) memDen ≫ Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of A.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inl ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) := Relation.comp_assoc ..
      _ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr A))) (Y := .of (Obj.El A)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El A)) Q1 ≫ Core.Rel.inl := congrArg (_ ≫ ·) (Core.PowerAllegory.powerRel_inl_est hc _ _)
      _ = (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr A))) (Y := .of (Obj.El A)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El A)) Q1) ≫ Core.Rel.inl := (Relation.comp_assoc ..).symm
  have e₂ : Core.listRelator.map Core.Rel.inr ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) =
      (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of (Obj.El B)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El B)) Q2) ≫ Core.Rel.inr :=
    calc Core.listRelator.map Core.Rel.inr ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr))
        = (Core.listRelator.map Core.Rel.inr ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr (.sum A B)))) (Y := .of (Obj.El (.sum A B))) memDen) ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) := (Relation.comp_assoc ..).symm
      _ = (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of (Obj.El B)) memDen ≫ Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of B.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inr) ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) :=
          congrArg (· ≫ _) (listMembership.map_comp_lam hrE hrS)
      _ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of (Obj.El B)) memDen ≫ Core.DivisionAllegory.powerRel (Core.PowerAllegory.mem (C := Core.RelObj) (.of B.El))
              (Core.PowerAllegory.mem (.of (Obj.El (.sum A B)))) Core.Rel.inr ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El (.sum A B))) (Core.Rel.junc (Q1 ≫ Core.Rel.inl) (Q2 ≫ Core.Rel.inr)) := Relation.comp_assoc ..
      _ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of (Obj.El B)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El B)) Q2 ≫ Core.Rel.inr := congrArg (_ ≫ ·) (Core.PowerAllegory.powerRel_inr_est hc _ _)
      _ = (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (Obj.El (.arr B))) (Y := .of (Obj.El B)) memDen ≫ Core.PowerAllegory.est (C := Core.RelObj) (Y := .of (Obj.El B)) Q2) ≫ Core.Rel.inr := (Relation.comp_assoc ..).symm
  greedy_disjoint Core.listRelator hs h₁ h₂ e₁ e₂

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
  have h := greedyDisjoint_core (V₁.den ρ) (V₂.den ρ) (U₁.den ρ) (U₂.den ρ) (Q₁.den ρ) (Q₂.den ρ) hd
  rw [Core.Rel.junc_recip] at h
  simp only [Tm.den_comp_eq, Tm.den_lam_eq, Tm.est_den]
  rw [estDen_eq_est, qtDen_estQ]
  simp only [Tm.den, Tm.est_den]
  rw [estDen_eq_est, estDen_eq_est, qtDen_estQ, qtDen_estQ]
  simp only [Relation.comp_assoc, Tm.ran_den] at h ⊢
  exact h

end Rel.Lang
