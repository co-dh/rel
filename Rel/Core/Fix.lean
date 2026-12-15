/-
  `(μX : φX)` and `(νX : φX)` on a hom-set of relations (B&dM Theorem 6.1), defined for every `φ`: a fixed point
  when `φ` is monotonic. The one copy of the fixed points Rel proper uses; `Gen.mu`, `Gen.nu` compute them.
-/
module

public import Rel.Core.Rel
public import Rel.Core.Div
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Order.FixedPoints

-- exposed: `mu`/`nu` are unfolded by `Gen.mu`, `Gen.nu` and the denotation proofs that import them
@[expose] public section

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Core.Rel

open Rel.Core

variable {α β : Type} {φ ψ : Rel α β → Rel α β} {Y : Rel α β}

/-- `(μX : φX)`: the pairs in every prefixed point. -/
def mu (φ : Rel α β → Rel α β) : Rel α β := fun a b => ∀ Y : Rel α β, φ Y ≤ Y → Y a b

/-- `(νX : φX)`: the pairs in some postfixed point. -/
def nu (φ : Rel α β → Rel α β) : Rel α β := fun a b => ∃ Y : Rel α β, Y ≤ φ Y ∧ Y a b

/-- The one pointwise bridge: `μ` is the meet of the prefixed points and `ν` the join of the postfixed points, so
    Knaster–Tarski (Mathlib's `OrderHom.lfp`, `gfp`) gives their laws. -/
theorem mu_eq_sInf : mu φ = sInf {Y | φ Y ≤ Y} := by
  funext a b; simp [mu]

theorem nu_eq_sSup : nu φ = sSup {Y | Y ≤ φ Y} := by
  funext a b; simp [nu]

theorem mu_le (h : φ Y ≤ Y) : mu φ ≤ Y := mu_eq_sInf.trans_le (sInf_le h)

theorem le_nu (h : Y ≤ φ Y) : Y ≤ nu φ := (le_sSup h).trans_eq nu_eq_sSup.symm

theorem mu_fix (hφ : Monotone φ) : φ (mu φ) = mu φ := mu_eq_sInf ▸ OrderHom.map_lfp ⟨φ, hφ⟩

theorem mu_prefixed (hφ : Monotone φ) : φ (mu φ) ≤ mu φ := (mu_fix hφ).le

theorem nu_fix (hφ : Monotone φ) : φ (nu φ) = nu φ := nu_eq_sSup ▸ OrderHom.map_gfp ⟨φ, hφ⟩

/-- `mu` is monotone in its body: no monotonicity of either body is needed. -/
@[gcongr] theorem mu_mono (h : ∀ X, φ X ≤ ψ X) : mu φ ≤ mu ψ :=
  mu_eq_sInf.trans_le ((sInf_le_sInf fun Y hY => (h Y).trans hY).trans_eq mu_eq_sInf.symm)

@[gcongr] theorem nu_mono (h : ∀ X, φ X ≤ ψ X) : nu φ ≤ nu ψ :=
  nu_eq_sSup.trans_le ((sSup_le_sSup fun Y hY => le_trans (α := Rel α β) hY (h Y)).trans_eq nu_eq_sSup.symm)

/-! ### The Kleene algebra of endo-relations: `+ = ∪`, `* = ≫` (diagram order), `0 = 𝟘`, `1 = 𝟙`,
`R∗ = μX : 𝟙 ∪ R X`, so Mathlib's Kleene-algebra laws hold of the relations' star. -/

open scoped Computability

instance : Semiring (Rel α α) where
  add := (· ⊔ ·)
  add_assoc := sup_assoc
  zero := ⊥
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm
  nsmul := @nsmulRec _ ⟨⊥⟩ ⟨(· ⊔ ·)⟩
  mul := (· ≫ ·)
  mul_assoc _ _ _ := Relation.comp_assoc
  one := 𝟙 α
  one_mul _ := Relation.eq_comp
  mul_one _ := Relation.comp_eq
  zero_mul _ := ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h.elim, False.elim⟩
  mul_zero _ := ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h.elim, False.elim⟩
  left_distrib _ _ _ := ext fun _ _ => ⟨fun ⟨b, r, h⟩ => h.imp (⟨b, r, ·⟩) (⟨b, r, ·⟩),
    fun h => h.elim (fun ⟨b, r, s⟩ => ⟨b, r, Or.inl s⟩) fun ⟨b, r, t⟩ => ⟨b, r, Or.inr t⟩⟩
  right_distrib _ _ _ := ext fun _ _ => ⟨fun ⟨b, h, t⟩ => h.imp (⟨b, ·, t⟩) (⟨b, ·, t⟩),
    fun h => h.elim (fun ⟨b, r, t⟩ => ⟨b, Or.inl r, t⟩) fun ⟨b, s, t⟩ => ⟨b, Or.inr s, t⟩⟩

instance instKleeneAlgebra : KleeneAlgebra (Rel α α) where
  __ : SemilatticeSup (Rel α α) := inferInstance
  __ : OrderBot (Rel α α) := inferInstance
  add_eq_sup _ _ := rfl
  kstar R := mu fun X => 𝟙 α ⊔ R ≫ X
  one_le_kstar _ a _ h _ hY := hY a _ (Or.inl h)
  mul_kstar_le_kstar _ a _ := fun ⟨b, r, s⟩ Y hY => hY a _ (Or.inr ⟨b, r, s Y hY⟩)
  -- `R∗ ≤ {(a,b) | ∀c, R b c → R∗ a c}`, a prefixed point of `𝟙 ∪ R X`
  kstar_mul_le_kstar R _ c := fun ⟨_, s, r⟩ => s (fun a b => ∀ c, R b c → mu (fun X => 𝟙 α ⊔ R ≫ X) a c)
    (fun a _ h c r Y hY => h.elim (fun e => hY a c (Or.inr ⟨c, e ▸ r, hY c c (Or.inl rfl)⟩))
      fun ⟨d, rd, hd⟩ => hY a c (Or.inr ⟨d, rd, hd c r Y hY⟩)) c r
  -- `R∗ ≤ {(a,b) | ∀w, S w a → S w b}`, a prefixed point of `𝟙 ∪ R X` where `S R ≤ S`
  mul_kstar_le_self _ S h w _ := fun ⟨_, s, r⟩ => r (fun a b => ∀ w, S w a → S w b)
    (fun a _ hab w sw => hab.elim (· ▸ sw) fun ⟨d, rd, hd⟩ => hd w (h w d ⟨a, sw, rd⟩)) w s
  -- `R∗ ≤ {(a,b) | ∀c, S b c → S a c}`, a prefixed point of `𝟙 ∪ R X` where `R S ≤ S`
  kstar_mul_le_self _ S h _ c := fun ⟨_, r, s⟩ => r (fun a b => ∀ c, S b c → S a c)
    (fun a _ hab c sc => hab.elim (· ▸ sc) fun ⟨d, rd, hd⟩ => h a c ⟨d, rd, hd c sc⟩) c s

/-- The defining equation of `R∗`, so that a `simp` set reads `R∗` as the least fixed point it is. -/
theorem kstar_def (R : Rel α α) : R∗ = mu fun X => 𝟙 α ⊔ R ≫ X := rfl

/-- `starLinear`: `μX : S ∪ R X = R∗ S`, so a linear recursion runs as the row `star` (`Tab.star`, semi-naive) on
    `S`. -/
theorem starLinear (R : Rel α α) (S : Rel α β) : mu (fun X => S ⊔ R ≫ X) = R∗ ≫ S := by
  show _ = mu (fun X => 𝟙 α ⊔ R ≫ X) ≫ S
  apply _root_.le_antisymm
  · -- `R∗ S` is a prefixed point of `S ∪ R X`
    refine mu_le (fun a c h => ?_)
    rcases h with h | ⟨b, hR, d, hs, hS⟩
    · exact ⟨a, fun Y hY => hY a a (Or.inl rfl), h⟩
    · exact ⟨d, fun Y hY => hY a d (Or.inr ⟨b, hR, hs Y hY⟩), hS⟩
  · -- `R∗` is below the pairs `(a,b)` with `S b c ⟹ M a c`, `M` the left side: a prefixed point of `𝟙 ∪ R X`
    refine fun a c h => ?_
    obtain ⟨b, hs, hS⟩ := h
    refine hs (fun a b => ∀ c, S b c → mu (fun X => S ⊔ R ≫ X) a c) (fun a b h c hc Z hZ => ?_) c hS
    rcases h with rfl | ⟨d, hR, hd⟩
    · exact hZ a c (Or.inl hc)
    · exact hZ a c (Or.inr ⟨d, hR, hd c hc Z hZ⟩)

/-- companion 6.7f `closure-rolling` (Ex 6.35, p.159), Freyd.Alg.mu_rolling: `(μX : φ(ψ X)) = φ(μY : ψ(φ Y))`,
    Knaster–Tarski's rolling rule (Mathlib's `OrderHom.map_lfp_comp`) read through `mu = lfp`. -/
theorem mu_rolling {γ δ : Type} {φ : Rel γ δ → Rel α β} {ψ : Rel α β → Rel γ δ} (hφ : Monotone φ)
    (hψ : Monotone ψ) : mu (fun X => φ (ψ X)) = φ (mu fun Y => ψ (φ Y)) :=
  calc mu (fun X => φ (ψ X))
    -- μ is lfp
    _ = OrderHom.lfp ((⟨φ, hφ⟩ : Rel γ δ →o Rel α β).comp ⟨ψ, hψ⟩) := mu_eq_sInf
    -- rolling: f(lfp(g f)) = lfp(f g)
    _ = φ (OrderHom.lfp ((⟨ψ, hψ⟩ : Rel α β →o Rel γ δ).comp ⟨φ, hφ⟩)) := (OrderHom.map_lfp_comp _ _).symm
    -- μ is lfp
    _ = φ (mu fun Y => ψ (φ Y)) := congrArg φ mu_eq_sInf.symm

/-- `S R ≤ S` gives `S R∗ ≤ S` at any `S : Rel β α`: `S\S` is an endo-relation above `𝟙` closed under `R`, so
    Mathlib's `kstar_le_of_mul_le_left` puts `R∗` below it; the companion's `closure-trans` division step. -/
theorem compKstarLe {R : Rel α α} {S : Rel β α} (h : S ≫ R ≤ S) : S ≫ R∗ ≤ S :=
  have h1 : (1 : Rel α α) ≤ ldiv S S := (galois_ldiv S).le_u Relation.comp_eq.le
  have hR : ldiv S S * R ≤ ldiv S S := (galois_ldiv S).le_u <|
    calc S ≫ ldiv S S ≫ R
      _ = (S ≫ ldiv S S) ≫ R := Relation.comp_assoc.symm
      -- S (S\S) ⊑ S
      _ ≤ S ≫ R := comp_mono ((galois_ldiv S).l_u_le S) le_rfl
      _ ≤ S := h
  calc S ≫ R∗
    -- 𝟙 ⊑ S\S, (S\S) R ⊑ S\S ⟹ R∗ ⊑ S\S
    _ ≤ S ≫ ldiv S S := comp_mono le_rfl (kstar_le_of_mul_le_left h1 hR)
    -- S (S\S) ⊑ S
    _ ≤ S := (galois_ldiv S).l_u_le S

/-- companion (6.7.1c) `comp-star-calc` / `closure-comp` (p.160), Freyd.Alg.comp_star_eq_mu: `S R∗ = (μX : S ∪ X R)`
    at any `S : Rel β α`: `≤` by `compKstarLe` at the fixed point, `≥` as `S R∗` is a prefixed point. -/
theorem compKstarEqMu (R : Rel α α) (S : Rel β α) : S ≫ R∗ = mu fun X => S ⊔ X ≫ R :=
  have hp : S ⊔ (mu fun X => S ⊔ X ≫ R) ≫ R ≤ mu fun X => S ⊔ X ≫ R :=
    mu_prefixed fun _ _ h => sup_le_sup le_rfl (comp_mono h le_rfl)
  le_antisymm
    (calc S ≫ R∗
      -- S ⊑ μ
      _ ≤ (mu fun X => S ⊔ X ≫ R) ≫ R∗ := comp_mono (le_sup_left.trans hp) le_rfl
      -- μ R ⊑ μ ⟹ μ R∗ ⊑ μ
      _ ≤ mu fun X => S ⊔ X ≫ R := compKstarLe (le_sup_right.trans hp))
    (mu_le <| sup_le
      -- S = S 𝟙 ⊑ S R∗
      (calc S = S ≫ 𝟙 α := Relation.comp_eq.symm
        _ ≤ S ≫ R∗ := comp_mono le_rfl one_le_kstar)
      -- S R∗ R ⊑ S R∗
      (calc (S ≫ R∗) ≫ R = S ≫ R∗ ≫ R := Relation.comp_assoc
        _ ≤ S ≫ R∗ := comp_mono le_rfl kstar_mul_le_kstar))

/-! ### Keying (§e): a family `F : ι → Rel α β` run once as one relation on (key, source) -/

/-- The family `F` keyed, `⟨π₁,Fᴵ⟩ : ι×α ⟶ ι×β` with `Fᴵ (i,a) b = F i a b`: each key kept, its fibre run on the
    source. A row given families runs once on them keyed exactly where its meaning commutes with `keyOf`. -/
def keyOf {ι : Type} (F : ι → Rel α β) : Rel (ι × α) (ι × β) := rpair (graph Prod.fst) fun x b => F x.1 x.2 b

theorem keyOf_mono {ι : Type} {F G : ι → Rel α β} (h : ∀ i, F i ≤ G i) : keyOf F ≤ keyOf G :=
  fun x _ ⟨e, f⟩ => ⟨e, (h x.1) _ _ f⟩

theorem keyOf_zero {ι : Type} : keyOf (fun _ : ι => (⊥ : Rel α β)) = ⊥ :=
  _root_.le_antisymm (fun _ _ h => h.2.elim) bot_le

theorem id_keyOf {ι : Type} : 𝟙 (ι × α) = keyOf fun _ => 𝟙 α :=
  ext fun _ _ => ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => Prod.ext h1.symm h2⟩

theorem union_keyOf {ι : Type} (F G : ι → Rel α β) : keyOf F ⊔ keyOf G = keyOf fun i => F i ⊔ G i :=
  ext fun _ _ => ⟨fun h => h.elim (fun ⟨e, f⟩ => ⟨e, Or.inl f⟩) fun ⟨e, g⟩ => ⟨e, Or.inr g⟩,
    fun ⟨e, h⟩ => h.elim (fun f => Or.inl ⟨e, f⟩) fun g => Or.inr ⟨e, g⟩⟩

theorem comp_keyOf {γ ι : Type} (F : ι → Rel α β) (G : ι → Rel β γ) :
    keyOf F ≫ keyOf G = keyOf fun i => F i ≫ G i :=
  ext fun x _ => ⟨fun ⟨y, ⟨e1, f⟩, e2, g⟩ => ⟨e2.trans e1, y.2, f, e1 ▸ g⟩,
    fun ⟨e, b, f, g⟩ => ⟨(x.1, b), ⟨rfl, f⟩, e, g⟩⟩

/-- `μ` commutes with keying: where `Φ` at keyed families is `Ψ i` at each key, `μΦ` is `μ(Ψ i)` keyed. The fibres
    `Y(i,−)(i,−)` of a prefixed point `Y` of `Φ` are prefixed points of `Ψ i`, as `keyOf` of them is below `Y`. -/
theorem mu_keyOf {ι : Type} {Φ : Rel (ι × α) (ι × β) → Rel (ι × α) (ι × β)} {Ψ : ι → Rel α β → Rel α β}
    (hΦ : Monotone Φ) (hΨ : ∀ i, Monotone (Ψ i)) (h : ∀ G, Φ (keyOf G) = keyOf fun i => Ψ i (G i)) :
    mu Φ = keyOf fun i => mu (Ψ i) := by
  apply _root_.le_antisymm
  · refine mu_le ?_
    rw [h]
    exact keyOf_mono fun i => mu_prefixed (hΨ i)
  · refine fun x y ⟨hy, hx⟩ Y hY => ?_
    have hk : keyOf (fun i a b => Y (i, a) (i, b)) ≤ Y := fun x y ⟨e, f⟩ => by
      obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y; cases e; exact f
    have hfib : ∀ i, Ψ i (fun a b => Y (i, a) (i, b)) ≤ fun a b => Y (i, a) (i, b) := fun i =>
      fun a b hab => (_root_.le_trans (hΦ hk) hY) (i, a) (i, b)
        (by rw [congrFun (congrFun (h fun i a b => Y (i, a) (i, b)) (i, a)) (i, b)]; exact ⟨rfl, hab⟩)
    obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y; cases hy
    exact hx _ (hfib i)

/-- `∗` commutes with keying: `⟨π₁,Fᴵ⟩∗ = ⟨π₁,(fun i => (F i)∗)ᴵ⟩`, since `𝟙`, `∪` and `≫` do
    (`id_keyOf`, `union_keyOf`, `comp_keyOf`) and so `μ` of their composition does (`mu_keyOf`). -/
theorem star_keyOf {ι : Type} (F : ι → Rel α α) : (keyOf F)∗ = keyOf fun i => (F i)∗ := by
  have hm : ∀ {γ : Type} (R : Rel γ γ), Monotone fun X => 𝟙 γ ⊔ R ≫ X := fun R X Y hXY =>
    fun a b hab => by
      rcases hab with h | ⟨c, hR, hX⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, hR, hXY _ _ hX⟩
  exact mu_keyOf (hm _) (fun i => hm _) fun G => by rw [comp_keyOf, id_keyOf, union_keyOf]

end Rel.Core.Rel

end
