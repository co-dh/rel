import Rel.Lang.Hom
import Rel.Lang.RelAttr
import Rel.Lang.Laws.Power
import Rel.Lang.Laws.FoldUP
/-! Laws the `Rel.Prelude` calc rows cite, stated on `A ⟶ B = Rel A.El B.El` in the words of `Rel.Lang.Hom`.
A Mathlib or `Rel.Core` lemma joins by `attribute [rel law]`; a missing one is its own point-free lemma here, outside
`Rel.Programs`, because a program module may not declare a law. -/
open Rel Rel.Prog

attribute [rel law] inf_comm inf_le_left inf_le_right le_sup_left le_sup_right inf_of_le_left inf_of_le_right le_antisymm ge_of_eq
  Relation.comp_eq Relation.eq_comp Relation.comp_assoc Relation.flip_comp flip_flip inf_le_inf inf_le_inf_left
  sup_le_sup inf_idem le_rfl le_refl le_inf GaloisConnection.monotone_u GaloisConnection.le_u GaloisConnection.l_u_le
  GaloisConnection.le_u_l   GaloisConnection.u_unique
-- the order of an object (`Rel.Lang.Obj.instLinearOrder`) and implication `⇨` are Mathlib's: `cor (· < ·)`, `R ⇨ S`
attribute [rel law] LT.lt LE.le GT.gt GE.ge HImp.himp
-- the Heyting algebra of relations: `R ⇨ ·` is right adjoint to `R ⊓ ·`, so it keeps meets and curries
attribute [rel law] himp_inf_distrib himp_himp
attribute [rel law] Core.Rel.modular Core.Rel.comp_mono Core.Rel.recip_mono Core.Rel.galois_rdiv Core.Rel.union_comp
  Core.Rel.mu_fix Core.Rel.mu_le Core.Rel.starLinear
-- division by a composite, and the adjunctions of a map `f` (Freyd §2.31, table 0.1a): `· f ⊣ · f°`, `f° · ⊣ f ·`
attribute [rel law] Core.Rel.rdiv_comp Core.Rel.galois_comp_map Core.Rel.galois_map_comp
-- dom's laws (Freyd §2.13); `dom ⊣ (· ≫ ⊤)` on the coreflexives gives its order laws `monotone_l`, `l_bot`, `l_sup`
attribute [rel law] Core.Rel.galois_dom_top Core.Rel.dom_comp_le Core.Rel.dom_comp_self Core.Rel.dom_comp_dom
  Core.Rel.dom_eq_id_of_id_le
-- laws the Aop rows of freyd §2.2, §2.3, §4.5, §6.1, §9.4 restate: the lattice, converse, coproduct and division
attribute [rel law] sup_comm inf_bot_eq sdiff_bot sup_sdiff_self_right sdiff_sdiff_left sup_sdiff
  Core.Rel.recip_union Core.Rel.inl_inr_union Core.Rel.inl_junc Core.Rel.rdiv_inter Core.Rel.rdiv_union
  Core.Rel.ldiv_comp Core.Rel.ldiv_inter Core.Rel.galois_ldiv Core.Rel.rpair_fst_eq_rprodMap
  Core.Rel.rpair_comp_eq_rprodMap Core.Rel.rpair_rprodMap Rel.Prog.rpair_graph_snd Core.BiRelator.prod Core.BiRelator.F

namespace Rel.Prog
variable {A B : Obj}

/-- The body `X ↦ S ∪ R X` of a linear recursion is monotone, so `Core.Rel.mu_fix` applies to it. -/
@[rel law] theorem linBodyMono (R : A ⟶ A) (S : A ⟶ B) : Monotone fun X : A ⟶ B => S ⊔ R ≫ X :=
  fun _ _ h => sup_le_sup le_rfl (Core.Rel.comp_mono le_rfl h)

/-- The unit of a map (Freyd §2.13): an entire `f` (`dom(f) = 𝟙`) has `𝟙 ⊑ f f°`, the premise of both its adjunctions. -/
@[rel law] theorem idLeOfEntire {f : A ⟶ B} (hf : dom f = 𝟙) : 𝟙 ≤ f ≫ f° := hf.symm.trans_le inf_le_right

/-- Division by a map is composition with its converse (Freyd §2.31): `/ f` and `· f°` are both right adjoint to `· f`. -/
@[rel law] theorem divMap {C : Obj} {f : A ⟶ B} {X : C ⟶ B} (hf : dom f = 𝟙) (hs : f° ≫ f ≤ 𝟙) : X / f = X ≫ f° :=
  (Core.Rel.galois_rdiv f).u_unique (Core.Rel.galois_comp_map (idLeOfEntire hf) hs) fun _ => rfl

/-- Freyd.Alg.leftDiv_div (00-laws.typ:107): `S \ (X / W) = (S \ X) / W`, the two divisions commute. -/
@[rel law] theorem ldivRdiv {C D : Obj} (S : A ⟶ B) (X : A ⟶ C) (W : D ⟶ C) :
    Core.Rel.ldiv S (Core.Rel.rdiv X W) = Core.Rel.rdiv (Core.Rel.ldiv S X) W :=
  Core.Rel.ext fun _ _ => by
    simp only [Core.Rel.ldiv_apply, Core.Rel.rdiv_apply]
    exact ⟨fun h c hc a ha => h a ha c hc, fun h a ha c hc => h c hc a ha⟩

/-! ### The power allegory (Freyd §2.4): `Λ(R)` the set of the images of `R`, `elems ∋` membership -/

/-- Freyd.Alg.Λ_is_map' (00-laws.typ:375), its simple half: one set per point. The entire half `dom(Λ(R)) = 𝟙`
    holds only for a finite flat target, so a law that needs it takes it as a premise. -/
@[rel law] theorem lamSimple (R : A ⟶ B) : (Λ R)° ≫ Λ R ≤ 𝟙 :=
  fun s t ⟨a, h1, h2⟩ => Rel.Lang.set_ext.2 fun b =>
    ((Rel.Lang.lamSet_iff R a s).1 h1 b).trans ((Rel.Lang.lamSet_iff R a t).1 h2 b).symm

/-- Freyd.Alg.singletonMap_monic (00-laws.typ:385): `Λ(𝟙) Λ(𝟙)° ⊑ 𝟙`. -/
@[rel law] theorem lamIdMonic : Λ (𝟙 : A ⟶ A) ≫ (Λ 𝟙)° ≤ 𝟙 :=
  fun a a' ⟨s, h1, h2⟩ => (((Rel.Lang.lamSet_iff _ a' s).1 h2 a).1 (((Rel.Lang.lamSet_iff _ a s).1 h1 a).2 rfl)).symm

/-- Freyd.Alg.Λ_of_map (00-laws.typ:400): `Λ(f) = f Λ(𝟙)` for a map `f`. -/
@[rel law] theorem lamOfMap (f : A ⟶ B) (hd : dom f = 𝟙) (hs : f° ≫ f ≤ 𝟙) : Λ f = f ≫ Λ 𝟙 :=
  Core.Rel.ext fun a s => by
    obtain ⟨b, hb, -⟩ : (f ≫ f°) a a := (show dom f a a by rw [hd]).2
    have one (c) (hc : f a c) : c = b := hs _ _ ⟨a, hc, hb⟩
    simp only [Λ]
    rw [Rel.Lang.lamSet_iff]
    constructor
    · intro h
      exact ⟨b, hb, (Rel.Lang.lamSet_iff _ b s).2 fun c => ⟨fun hc => (one c ((h c).1 hc)).symm, fun e => (h c).2 (e ▸ hb)⟩⟩
    · rintro ⟨b', hb', ht⟩ c
      obtain rfl := one b' hb'
      have ht' := (Rel.Lang.lamSet_iff _ _ s).1 ht c
      exact ⟨fun hc => ht'.1 hc ▸ hb', fun hc => ht'.2 (one c hc).symm⟩

-- the fields of `Core.Relator`, so a calc step may cite `powerRelator.map_comp` and a body read `powerRelator.map`
attribute [rel law] Core.MonoRelator.map Core.MonoRelator.map_mono Core.Relator.toMonoRelator Core.Relator.map_id
  Core.Relator.map_comp Core.Relator.map_recip

/-- The power relator on `Obj` (Egli–Milner): `P(S)` relates two sets when each member of the target has an
    `S`-preimage in the source, and each of the source an `S`-image in the target. Its laws are `Rel.Lang.pDen`'s (the
    same body, associated the other way). -/
@[rel law] def powerRelator : Core.Relator Obj.El where
  F A := A.P
  map S := (elems ≫ «∋» ≫ S) / (elems ≫ «∋») ⊓ ((elems ≫ «∋» ≫ S°) / (elems ≫ «∋»))°
  map_mono h := by
    have h' := Rel.Lang.pDen_mono h
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h'
    exact h'
  map_id A := by
    have h := Rel.Lang.pDen_id (A := A)
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h
  map_comp R S := by
    have h := Rel.Lang.pDen_comp R S
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h.symm
  map_recip R := by
    have h := Rel.Lang.pDen_recip R
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h

/-- `foldP C` pointwise: `(m, p)` to `b` exactly where `C` takes `m` to `(p, b)`. -/
theorem foldP_iff {M P : Obj} (C : M ⟶ P × B) (m : M.El) (p : P.El) (b : B.El) : foldP C (m, p) b ↔ C m (p, b) := by
  simp only [foldP, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, π₁, π₂, Core.Rel.graph, Prod.exists, exists_eq_left]
  constructor
  · rintro ⟨_, _, ⟨rfl, h⟩, rfl⟩
    exact h
  · intro h
    exact ⟨p, b, ⟨rfl, h⟩, rfl⟩

/-- `⦇e, f⦈ʳₚ` pointwise: the fold of `xs` from the seed `e(p)`. -/
theorem foldRP_iff {P : Obj} (e : P ⟶ B) (f : A × B ⟶ B) (xs : List A.El) (p : P.El) (b : B.El) :
    ⦇e, f⦈ʳₚ (xs, p) b ↔ xs.foldr (fun x (Q : B.El → Prop) b => ∃ c, Q c ∧ f (x, c) b) (e p) b := by
  have key : ∀ (xs : List A.El) (w : (P × B).El), foldR (⊤ ≫ ran ⟨𝟙, e⟩) ⟨π₂ ≫ π₁, (𝟙 × π₂) ≫ f⟩ xs w ↔
      xs.foldr (fun x (Q : B.El → Prop) b => ∃ c, Q c ∧ f (x, c) b) (e w.1) w.2 := by
    intro xs
    induction xs with
    | nil =>
      intro w
      refine (Rel.Lang.foldrDen_empty _ _ w).trans ?_
      simp only [ran, pair, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Core.Rel.rpair, List.foldr_nil]
      constructor
      · rintro ⟨_, rfl, _, -, _, -, rfl, _, ⟨rfl, h⟩, -⟩
        exact h
      · intro h
        exact ⟨w, rfl, (), ⟨w, trivial, rfl, w.1, ⟨rfl, h⟩, rfl, h⟩, w, trivial, rfl, w.1, ⟨rfl, h⟩, rfl, h⟩
    | cons x xs ih =>
      intro w
      refine (Rel.Lang.foldrDen_cons _ _ x xs w).trans ?_
      simp only [foldR] at ih
      simp only [ih]
      simp only [pair, prod, π₁, π₂, Relation.Comp, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph, List.foldr_cons,
        Prod.exists, exists_eq_left]
      constructor
      · rintro ⟨_, c, hc, rfl, _, _, ⟨rfl, rfl⟩, hf⟩
        exact ⟨_, hc, hf⟩
      · rintro ⟨c, hc, hf⟩
        exact ⟨w.1, c, hc, rfl, x, c, ⟨rfl, rfl⟩, hf⟩
  rw [foldRP, foldP_iff]
  exact key xs (p, b)

/-- The universal property of `⦇e, f⦈ʳₚ` (AOP §3.5 Thm 3.1): it is the one `h` with `h([], p) = e(p)` and
    `h(x :: xs, p) = f(x, h(xs, p))`, the parameter distributed to the tail by `⟨π₁π₁, ⟨π₁π₂, π₂⟩⟩`. -/
@[rel law] theorem foldRP_up {P : Obj} (e : P ⟶ B) (f : A × B ⟶ B) (h : A.L × P ⟶ B) :
    h = ⦇e, f⦈ʳₚ ↔ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems) × 𝟙) ≫ h = π₂ ≫ e ∧
      (cons × 𝟙) ≫ h = ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × h) ≫ f := by
  have hnil : ∀ (X : A.L × P ⟶ B) u p b, (((Λ (⊥ : Obj.one ⟶ A) ≫ elems) × 𝟙) ≫ X) (u, p) b ↔ X ([], p) b := by
    intro X u p b
    have hn : ∀ a, Rel.Lang.lamDen (⊥ : Obj.one ⟶ A) u a ↔ a = [] := fun a => by
      rw [Rel.Lang.lamDen_iff]
      constructor
      · rintro ⟨-, h⟩
        exact List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)
      · rintro rfl
        exact ⟨List.Pairwise.nil, fun b => by simp⟩
    simp only [Λ_elems]
    simp only [prod, Relation.Comp, Core.Rel.rprodMap, Prod.exists, hn]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      exact h
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  have hcons : ∀ (X : A.L × P ⟶ B) x xs p b, ((cons × 𝟙) ≫ X) ((x, xs), p) b ↔ X (x :: xs, p) b := by
    intro X x xs p b
    simp only [prod, cons, Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      exact h
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  have hd : ∀ (X : A.L × P ⟶ B) x xs p b,
      (⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × X) ≫ f) ((x, xs), p) b ↔ ∃ c, X (xs, p) c ∧ f (x, c) b := by
    intro X x xs p b
    simp only [prod, pair, π₁, π₂, Relation.Comp, Core.Rel.rprodMap, Core.Rel.rpair, Core.Rel.graph, Prod.exists]
    constructor
    · rintro ⟨_, _, _, ⟨⟨_, _, h1, rfl⟩, ⟨_, _, h2, rfl⟩, rfl⟩, _, c, ⟨rfl, hX⟩, hf⟩
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨-, rfl⟩ := h2
      exact ⟨c, hX, hf⟩
    · rintro ⟨c, hX, hf⟩
      exact ⟨x, xs, p, ⟨⟨x, xs, rfl, rfl⟩, ⟨x, xs, rfl, rfl⟩, rfl⟩, x, c, ⟨rfl, hX⟩, hf⟩
  constructor
  · rintro rfl
    refine ⟨funext fun w => funext fun b => propext ?_, funext fun w => funext fun b => propext ?_⟩
    · obtain ⟨u, p⟩ := w
      rw [hnil, foldRP_iff]
      simp only [π₂, Relation.Comp, Core.Rel.graph, exists_eq_left, List.foldr_nil]
    · obtain ⟨⟨x, xs⟩, p⟩ := w
      rw [hcons, hd, foldRP_iff]
      exact exists_congr fun c => and_congr_left' (foldRP_iff e f xs p c).symm
  · rintro ⟨h1, h2⟩
    funext w b
    obtain ⟨xs, p⟩ := w
    apply propext
    rw [foldRP_iff]
    induction xs generalizing b with
    | nil =>
      rw [← hnil h () p b, Iff.of_eq (congrFun (congrFun h1 ((), p)) b)]
      simp only [π₂, Relation.Comp, Core.Rel.graph, exists_eq_left, List.foldr_nil]
    | cons x xs ih =>
      rw [← hcons h x xs p b, Iff.of_eq (congrFun (congrFun h2 ((x, xs), p)) b), hd]
      simp only [ih, List.foldr_cons]

/-- **The universal property of the parameterised fold** (AOP §3.5 Thm 3.1), on any carrier `M`: `foldP` and
    `X ↦ π₁° ≫ ⟨π₂, X⟩` are inverse, so `X = foldP C` is `π₁° ≫ ⟨π₂, X⟩ = C`, and `C`'s own law finishes it. -/
@[rel law] theorem foldP_up {M P : Obj} (C : M ⟶ P × B) (X : M × P ⟶ B) : X = foldP C ↔ π₁° ≫ ⟨π₂, X⟩ = C := by
  have hΦ : ∀ m p b, (π₁° ≫ ⟨π₂, X⟩) m (p, b) ↔ X (m, p) b := fun m p b => by
    simp only [pair, π₁, π₂, Relation.Comp, flip, Core.Rel.rpair, Core.Rel.graph, Prod.exists]
    constructor
    · rintro ⟨_, _, rfl, rfl, h⟩
      exact h
    · intro h
      exact ⟨m, p, rfl, rfl, h⟩
  constructor
  · rintro rfl
    funext m w
    exact propext ((hΦ m w.1 w.2).trans (foldP_iff C m w.1 w.2))
  · intro hC
    funext w b
    have hw := hΦ w.1 w.2 b
    rw [hC] at hw
    exact propext (hw.symm.trans (foldP_iff C w.1 w.2 b).symm)

/-- `⦇e, S⦈ₚ` pointwise: `(0, p) ↦ e((), p)`, `(m + 1, p) ↦ S(⦇e, S⦈ₚ(m, p), p)`. -/
theorem foldNP_iff {P : Obj} (e : Obj.one × P ⟶ B) (S : B × P ⟶ B) (n : Nat) (p : P.El) (b : B.El) :
    ⦇e, S⦈ₚ (n, p) b ↔ (n = 0 ∧ e ((), p) b) ∨ ∃ m, n = m + 1 ∧ ∃ c, ⦇e, S⦈ₚ (m, p) c ∧ S (c, p) b := by
  have hD : ∀ k q c, ⦇e, S⦈ₚ (k, q) c ↔
      Rel.Lang.natDen (Core.Rel.junc (⊤ ≫ ran ⟨𝟙, ⟨⊤, 𝟙⟩ ≫ e⟩) ⟨π₁, ⟨π₂, π₁⟩ ≫ S⟩) k (q, c) :=
    fun k q c => foldP_iff _ k q c
  refine (hD n p b).trans ((Rel.Lang.natDen_iff _ n (p, b)).trans
    (or_congr (and_congr_right fun _ => ?_) (exists_congr fun m => and_congr_right fun _ => ?_)))
  · simp [Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, ran, pair, Relation.Comp, Core.Rel.rpair, π₁, π₂, Core.Rel.graph, flip]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨(), rfl⟩, (), h⟩⟩
  · simp only [hD]
    simp [Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, pair, Relation.Comp, Core.Rel.rpair, π₁, π₂, Core.Rel.graph, flip]
    constructor
    · rintro ⟨a, c, hc, _, h, hp, hs⟩
      cases h; subst hp
      exact ⟨c, hc, hs⟩
    · rintro ⟨c, hc, hs⟩
      exact ⟨p, c, hc, (p, c), rfl, rfl, hs⟩

/-- The universal property of `⦇e, S⦈ₚ` (AOP §3.5 Thm 3.1): it is the one `h` with `h(0, p) = e((), p)` and
    `h(m + 1, p) = S(h(m, p), p)`. -/
@[rel law] theorem foldNP_up {P : Obj} (e : Obj.one × P ⟶ B) (S : B × P ⟶ B) (h : Obj.nat × P ⟶ B) :
    h = ⦇e, S⦈ₚ ↔ (({((), 0)} : Obj.one ⟶ Obj.nat) × 𝟙) ≫ h = e ∧ (succ 𝟙 × 𝟙) ≫ h = ⟨h, π₂⟩ ≫ S := by
  have h0 : ∀ (X : Obj.nat × P ⟶ B) u p b, ((({((), 0)} : Obj.one ⟶ Obj.nat) × 𝟙) ≫ X) (u, p) b ↔ X (0, p) b := by
    intro X u p b
    simp [prod, Relation.Comp, Core.Rel.rprodMap, Singleton.singleton, lit]
  have hs : ∀ (X : Obj.nat × P ⟶ B) (m : Nat) p b, ((succ 𝟙 × 𝟙) ≫ X) (m, p) b ↔ X (m + 1, p) b := by
    intro X m p b
    simp [prod, succ, Rel.Lang.succOn, Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph]
  have hd : ∀ (X : Obj.nat × P ⟶ B) (m : Nat) p b, (⟨X, π₂⟩ ≫ S) (m, p) b ↔ ∃ c, X (m, p) c ∧ S (c, p) b := by
    intro X m p b
    simp [pair, π₂, Relation.Comp, Core.Rel.rpair, Core.Rel.graph]
  constructor
  · rintro rfl
    refine ⟨funext fun w => funext fun b => propext ?_, funext fun w => funext fun b => propext ?_⟩
    · obtain ⟨u, p⟩ := w
      rw [h0, foldNP_iff]; simp
    · obtain ⟨m, p⟩ := w
      rw [hs, hd, foldNP_iff]; simp
  · rintro ⟨h1, h2⟩
    funext w b
    obtain ⟨n, p⟩ := w
    apply propext
    induction n using Nat.rec generalizing b with
    | zero => rw [← h0 h () p b, Iff.of_eq (congrFun (congrFun h1 ((), p)) b), foldNP_iff]; simp
    | succ m ih => rw [← hs h m p b, Iff.of_eq (congrFun (congrFun h2 (m, p)) b), hd, foldNP_iff]; simp [ih]

/-- **`hyloL`'s universal property**: where `c ∋ᶠ` is well-founded, `hyloL c h` is the one `X = c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h`;
    the step is `hyloStep` at `F(X) = 1 + A × X` (`foldrF`), so it is `hyloUP`. -/
theorem hyloL_up {C : Obj} (c : C ⟶ Obj.one + (A × C)) (h : Obj.one + (A × B) ⟶ B)
    (wf : ∀ a, Acc (fun x a => ∃ s, c a s ∧ (Rel.Lang.foldrF A).mem C.El s x) a) (X : C ⟶ B) :
    X = c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h ↔ X = hyloL c h := by
  have e : (fun X : C ⟶ B => c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h) =
      Rel.Lang.hyloStep (Rel.Lang.foldrF A).relator.toMonoRelator c h := by
    funext X a b
    refine propext (exists_congr fun s => and_congr_right fun _ => exists_congr fun t => and_congr_left fun _ => ?_)
    show _ ↔ Sum.LiftRel (@Eq Unit) (Core.Rel.rprodMap (@Eq A.El) X) s t
    rcases s with u | ⟨x, y⟩ <;> rcases t with v | ⟨x', b'⟩ <;>
      simp [junc, inl, inr, prod, Relation.Comp, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.rprodMap,
        Core.Rel.graph]
  show X = (fun X : C ⟶ B => c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h) X ↔ X = Core.Rel.mu (fun X : C ⟶ B => c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h)
  rw [e]
  exact Rel.Lang.hyloUP _ _ _ (Rel.Lang.foldrF A).mem (fun R S s h t => (Rel.Lang.foldrF A).mapDen_local R S s h t) wf X

/-- Fusion for `⦇e, f⦈ʳₚ`: `k` after the fold folds into the seed when it commutes with the step. -/
@[rel law] theorem foldRP_fusion {P C : Obj} (e : P ⟶ B) (f : A × B ⟶ B) (k : B ⟶ C) (g : A × C ⟶ C)
    (hk : f ≫ k = (𝟙 × k) ≫ g) : ⦇e, f⦈ʳₚ ≫ k = ⦇e ≫ k, g⦈ʳₚ := by
  obtain ⟨h1, h2⟩ := (foldRP_up e f _).1 rfl
  refine (foldRP_up _ _ _).2 ⟨?_, ?_⟩
  · rw [← Relation.comp_assoc, h1, Relation.comp_assoc]
  · have hp : ∀ X : A.L × P ⟶ B, (𝟙 × X) ≫ (𝟙 × k) ≫ g = (𝟙 × (X ≫ k)) ≫ g := fun X => by
      rw [← Relation.comp_assoc]
      simp only [prod, Core.BiRelator.prod.map_comp, Relation.comp_eq]
    rw [← Relation.comp_assoc, h2, Relation.comp_assoc, Relation.comp_assoc, hk, hp]

-- the fields of `Core.BiRelator`, so a calc step may cite `sumRelator.map_comp` and a body read `sumRelator.map`
attribute [rel law] Core.BiRelator.map Core.BiRelator.map_mono Core.BiRelator.map_id Core.BiRelator.map_comp
  Core.BiRelator.map_recip

/-- The sum relator on `Obj`: `R ⊕ S = [R inl, S inr]`, `Sum.LiftRel R S` on the carriers
    (`Core.Rel.junc_inl_inr_eq_liftRel`), so its laws are `Core.BiRelator.sum`'s. -/
@[rel law] def sumRelator : Core.BiRelator Obj.El where
  F := Obj.sum
  map R S := junc (R ≫ inl) (S ≫ inr)
  map_mono h h' := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_mono h h'
  map_id A C := by simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_id A.El C.El
  map_comp R S R' S' := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_comp R S R' S'
  map_recip R S := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_recip R S

@[inherit_doc sumRelator] scoped[Rel.Prelude] infixr:30 " ⊕ " => Rel.Prog.sumRelator.map

/-! ### The coproduct `A + B` (Freyd §2.214): `inl`, `inr` are maps with disjoint images -/

/-- Freyd.Alg.Coproduct.u₁_self_comp_recip (05-datatypes.typ:180): `inl` is monic, `inl inl° = 𝟙`. -/
@[rel law] theorem inlInlRecip : (inl : A ⟶ A + B) ≫ inl° = 𝟙 :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inl_injective (h1.symm.trans h2), fun e => ⟨_, rfl, e ▸ rfl⟩⟩

/-- Freyd.Alg.Coproduct.u₂_self_comp_recip (05-datatypes.typ:180): `inr` is monic, `inr inr° = 𝟙`. -/
@[rel law] theorem inrInrRecip : (inr : B ⟶ A + B) ≫ inr° = 𝟙 :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inr_injective (h1.symm.trans h2), fun e => ⟨_, rfl, e ▸ rfl⟩⟩

/-- Freyd.Alg.Coproduct.u₁_u₂_recip (05-datatypes.typ:187): the images are disjoint, `inl inr° = 𝟘`. -/
@[rel law] theorem inlInrRecip : (inl : A ⟶ A + B) ≫ inr° = ⊥ :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inl_ne_inr (h1.symm.trans h2), False.elim⟩

/-- Freyd.Alg.Coproduct.u₂_u₁_recip (05-datatypes.typ:187): `inr inl° = 𝟘`. -/
@[rel law] theorem inrInlRecip : (inr : B ⟶ A + B) ≫ inl° = ⊥ :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inr_ne_inl (h1.symm.trans h2), False.elim⟩

/-! ### Division (the allegory's, Freyd §2.31): AOP §7.1 `min R = ∈ ∩ (R / ∋)` and its forms -/

/-- The row `est` at the pair test `cor(R)` is AOP's `min (R ∪ 𝟙) = ∋ ∩ ((R ∪ 𝟙) / ∋)°` (`Prim.den_estRow`). -/
@[rel law] theorem Row.est_cor (R : B ⟶ B) : Row.est (dom (π₁ ≫ R ⊓ π₂)) = ∋ ⊓ ((R ⊔ 𝟙) / ∋)° := by
  funext xs b
  apply propext
  rw [Row.est, Rel.Lang.estDen_iff]
  simp only [dom, π₁, π₂, flip, Relation.Comp, Core.Rel.graph, Core.Rel.rdiv_apply, «∋», Pi.inf_apply, inf_Prop_eq,
    Pi.sup_apply, sup_Prop_eq, Lang.memDen, Lang.listMem, true_and, exists_eq_left, not_exists, not_and]
  refine and_congr_right fun _ => forall₂_congr fun c _ => Iff.intro ?_ ?_
  · intro h
    by_cases e : c = b
    · exact Or.inr e.symm
    · refine Or.inl (Classical.byContradiction fun hr => h e ?_)
      rintro _ ⟨hR, rfl⟩ - -
      exact hr hR
  · intro h hne hall
    rcases h with hR | rfl
    · exact hall c (And.intro hR rfl) hR rfl
    · exact hne rfl
end Rel.Prog
