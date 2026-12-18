module

public import Rel.Core.Relator
public import Rel.Core.Fix
public import Rel.Core.Allegory
public import Rel.Core.RelatorCat

@[expose] public section

/-! # Hylomorphisms `μX. c F(X) h` and the initial algebra of a relator (B&dM 6.1–6.2, architecture §8.4 step 4)

Theorem 6.3 (B&dM §6.5: `X = S F(X) R` has one solution when `S ∋` is inductive) is a calc over the allegory laws and a
relator's `Membership`; `inductive_of_acc` bridges from `Acc`, and `hyloInd` is induction on `μ`. An `InitialAlgebra` states
the fold's universal property (B&dM 6.1) as its field; `InitialAlgebra.ofWf` proves it from `thm63_unique` for the set model,
and the laws of the fold (cancellation, reflection, fusion) are calcs over that field. -/

namespace Rel.Core
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

section Hylo
variable {A B : Type} (M : MonoRelator) (c : _root_.Rel A (M.F A)) (h : _root_.Rel (M.F B) B)

/-- One unfolding `c F(X) h` of the hylomorphism `μX. c F(X) h`. -/
def hyloStep (X : _root_.Rel A B) : _root_.Rel A B := c ≫ M.map X ≫ h

/-- `X ↦ c F(X) h` is monotone (B&dM Theorem 6.2, p.142: `F` a relator, `≫` monotone): `F(X) ≤ F(Y)` under
    `c` and `h`. Its binders are `Monotone`'s, so `mu_fix (hyloStep_mono M c h)` is the fixed point. -/
theorem hyloStep_mono ⦃X Y : _root_.Rel A B⦄ (hXY : X ≤ Y) : hyloStep M c h X ≤ hyloStep M c h Y :=
  calc hyloStep M c h X
    _ ≤ hyloStep M c h Y := by rel_step [hyloStep] (M.map_mono hXY)

end Hylo


/-- **dp-context-mono**, **Proposition 9.3** (companion 09-dynamic, B&dM p.223; instance table
    **dp-context-types**), monotonicity in context: a map `cost` bundled with a simple context `Hc` (`H°`) by `⟨cost, Hc⟩`, `h cost = F⟨cost, Hc⟩ k`, and `k` monotonic on
    `S × 𝟙` make `h` monotonic on `cost S cost° ⊓ Hc Hc°` (freyd `pres_in_context`): `cost` entire, the meet as a
    pair cancellation (5.8), the homomorphism, the pair simple, absorption (5.3), `k` monotonic, the homomorphism back. -/
theorem Relator.pres_in_context (F : Relator) {α β γ : Type} {h : Rel (F.F α) α} {cost : Rel α γ}
    {Hc : Rel α β} {k : Rel (F.F (γ × β)) γ} {S : Rel γ γ} (hE : @Eq α ≤ cost ≫ cost°) (hS : cost° ≫ cost ≤ @Eq γ)
    (hH : Hc° ≫ Hc ≤ @Eq β) (hch : h ≫ cost = F.map (rpair cost Hc) ≫ k)
    (hk : F.map (rprodMap S (@Eq β)) ≫ k ≤ k ≫ S) :
    F.map ((cost ≫ S ≫ cost°) ⊓ (Hc ≫ Hc°)) ≫ h ≤ h ≫ cost ≫ S ≫ cost° :=
  calc F.map ((cost ≫ S ≫ cost°) ⊓ (Hc ≫ Hc°)) ≫ h = F.map ((cost ≫ S ≫ cost°) ⊓ (Hc ≫ Hc°)) ≫ h ≫ @Eq α := by rel_step [] rfl
    _ ≤ F.map ((cost ≫ S ≫ cost°) ⊓ (Hc ≫ Hc°)) ≫ h ≫ cost ≫ cost° := by rel_step [] hE
    _ = F.map (rpair (cost ≫ S) Hc ≫ (rpair cost Hc)°) ≫ h ≫ cost ≫ cost° := by
        rel_step [rpair_eq_pair] (Allegory.pair_recip_pair (C := RelObj) isProduct isProduct isProduct (cost ≫ S) Hc cost Hc)
    _ = F.map (rpair (cost ≫ S) Hc ≫ (rpair cost Hc)°) ≫ F.map (rpair cost Hc) ≫ k ≫ cost° := by rel_step [] hch
    _ = F.map (rpair (cost ≫ S) Hc) ≫ F.map (rpair cost Hc)° ≫ F.map (rpair cost Hc) ≫ k ≫ cost° := by
        rel_step [] (Relator.map_comp F (rpair (cost ≫ S) Hc) (rpair cost Hc)°)
    _ = F.map (rpair (cost ≫ S) Hc) ≫ (F.map (rpair cost Hc))° ≫ F.map (rpair cost Hc) ≫ k ≫ cost° := by
        rel_step [] (Relator.map_recip F (rpair cost Hc))
    _ ≤ F.map (rpair (cost ≫ S) Hc) ≫ @Eq (F.F (γ × β)) ≫ k ≫ cost° := by
        rel_step [] (Relator.map_simple F (rpair_simple hS hH))
    _ = F.map (rpair cost Hc ≫ rprodMap S (@Eq β)) ≫ k ≫ cost° := by rel_step [] (rpair_rprodMap cost Hc S (𝟙 β))
    _ = F.map (rpair cost Hc) ≫ F.map (rprodMap S (@Eq β)) ≫ k ≫ cost° := by
        rel_step [] (Relator.map_comp F (rpair cost Hc) (rprodMap S (𝟙 β)))
    _ ≤ F.map (rpair cost Hc) ≫ k ≫ S ≫ cost° := by rel_step [] hk
    _ = h ≫ cost ≫ S ≫ cost° := by rel_step [] hch

/-! ### Membership and Theorem 6.3 (B&dM §6.5, pp.148–149)

`Inductive` (`Rel/Core/Allegory.lean`) is stated on the division allegory; `Membership` and Theorem 6.3 are stated on the
set model, because `Relator` maps `_root_.Rel` and is no functor of an abstract allegory. -/

/-- **Membership** of a relator (B&dM pp.148–149, Ex 6.18; companion (6.5c)): `∋ : F ⇝ id`, lax natural
    (`F(R) ∋ ≤ ∋ R`), and `all`: `F(Q)` keeps every `s` whose members all pass a coreflexive `Q`. Without `all`, `∋ = ⊥` is
    lax and Theorem 6.3 would make `X = X` have one solution. -/
structure Membership {O : Type _} {El : O → Type} (F : Relator El) where
  mem (A : O) : _root_.Rel (El (F.F A)) (El A)
  lax {A B : O} (R : _root_.Rel (El A) (El B)) : F.map R ≫ mem B ≤ mem A ≫ R
  all {B : O} {Q : _root_.Rel (El B) (El B)} (hQ : Q ≤ 𝟙 (El B)) : 𝟙 (El (F.F B)) ⊓ mem B ≫ Q / mem B ≤ F.map Q

/-- The lax naturality of `∋` is an `OplaxTrans` `F ⇝ id` (`laxNat`). -/
def Membership.toOplax {O : Type _} {El : O → Type} {F : Relator El} (M : Membership F) :
    CategoryTheory.Oplax.OplaxTrans F.toStrict.toOplax (Relator.idR (El := El)).toStrict.toOplax :=
  laxNat F Relator.idR M.mem M.lax

section Theorem63
variable {A B C : Type} {F : Relator} (M : Membership F)

/-- `(𝟙 ⊓ U° U) ∋ ≤ ∋ Q` when `U ∋ ≤ ⊤ Q` (B&dM Theorem 6.3, p.149; freyd A6_5 `membership_step`, its `hG`): `⊓`
    under `≫`, `U ∋ ≤ ⊤ Q`, the modular law, `Q° = Q` and `Q Q = Q` (`Q` coreflexive). -/
theorem membership_dom_le (U : _root_.Rel B (F.F B)) {Q : _root_.Rel B B} (hQ : Q ≤ 𝟙 B)
    (hU : U ≫ M.mem B ≤ (⊤ : _root_.Rel B B) ≫ Q) : (𝟙 (F.F B) ⊓ U° ≫ U) ≫ M.mem B ≤ M.mem B ≫ Q :=
  calc (𝟙 (F.F B) ⊓ U° ≫ U) ≫ M.mem B ≤ (𝟙 (F.F B) ≫ M.mem B) ⊓ ((U° ≫ U) ≫ M.mem B) :=
        le_inf (comp_mono inf_le_left le_rfl) (comp_mono inf_le_right le_rfl)
    _ = M.mem B ⊓ U° ≫ U ≫ M.mem B := by rel_step [] rfl
    _ ≤ M.mem B ⊓ U° ≫ (⊤ : _root_.Rel B B) ≫ Q := inf_le_inf_left _ (comp_mono le_rfl hU)
    _ = ((U° ≫ (⊤ : _root_.Rel B B)) ≫ Q) ⊓ M.mem B := by rel_step [] (inf_comm (M.mem B) (U° ≫ ⊤ ≫ Q))
    _ ≤ ((U° ≫ (⊤ : _root_.Rel B B)) ⊓ M.mem B ≫ Q°) ≫ Q := modular _ _ _
    _ ≤ (M.mem B ≫ Q°) ≫ Q := comp_mono inf_le_right le_rfl
    _ = (M.mem B ≫ Q) ≫ Q := by rel_step [] (Allegory.corefl_recip (C := RelObj) hQ)
    _ = M.mem B ≫ Q := by rel_step [] (Allegory.corefl_comp_self (C := RelObj) hQ)

/-- The points `W` reaches, then `S ∋`, land in `⊤ Q` (B&dM Theorem 6.3, p.149; freyd A6_5 `membership_step`, its
    `hUm`): drop `𝟙`, then `W S ∋ ≤ ⊤ Q`, then `⊤ ⊤ ≤ ⊤`. -/
theorem membership_reach (S : _root_.Rel B (F.F B)) {Q : _root_.Rel B B} (W : _root_.Rel C B)
    (hW : W ≫ S ≫ M.mem B ≤ (⊤ : _root_.Rel C B) ≫ Q) :
    ((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S) ≫ M.mem B ≤ (⊤ : _root_.Rel B B) ≫ Q :=
  calc ((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S) ≫ M.mem B ≤ (((⊤ : _root_.Rel B C) ≫ W) ≫ S) ≫ M.mem B :=
        comp_mono (comp_mono inf_le_right le_rfl) le_rfl
    _ = (⊤ : _root_.Rel B C) ≫ W ≫ S ≫ M.mem B := by rel_step [] rfl
    _ ≤ (⊤ : _root_.Rel B C) ≫ (⊤ : _root_.Rel C B) ≫ Q := comp_mono le_rfl hW
    _ = ((⊤ : _root_.Rel B C) ≫ (⊤ : _root_.Rel C B)) ≫ Q := by rel_step [] rfl
    _ ≤ (⊤ : _root_.Rel B B) ≫ Q := comp_mono le_top le_rfl

/-- The induction step of Theorem 6.3 (B&dM Theorem 6.3, p.149; freyd A6_5 `membership_step`): where `W S ∋ ≤ ⊤ Q`,
    the points `𝟙 ⊓ ⊤ W` that `W` reaches go through `S` into `F(Q)`: for `U = (𝟙 ⊓ ⊤ W) S`, `U ≤ U (𝟙 ⊓ U° U)`
    (modular law), `U ≤ S`, and `𝟙 ⊓ U° U` keeps only the `s` whose members pass `Q` (`membership_dom_le`), which
    `all` sends into `F(Q)`. -/
theorem membership_step (S : _root_.Rel B (F.F B)) {Q : _root_.Rel B B} (hQ : Q ≤ 𝟙 B) (W : _root_.Rel C B)
    (hW : W ≫ S ≫ M.mem B ≤ (⊤ : _root_.Rel C B) ≫ Q) : (𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S ≤ S ≫ F.map Q :=
  calc (𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S
      = (((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S) ≫ 𝟙 (F.F B)) ⊓ ((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S) :=
        by rel_step [] (inf_idem ((𝟙 B ⊓ ⊤ ≫ W) ≫ S))
    _ ≤ ((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S) ≫
          (𝟙 (F.F B) ⊓ ((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S)° ≫ ((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S)) :=
        Allegory.modular' (C := RelObj) _ _ _
    _ ≤ (𝟙 B ≫ S) ≫ (𝟙 (F.F B) ⊓ M.mem B ≫ Q / M.mem B) :=
        comp_mono (comp_mono inf_le_left le_rfl) (le_inf inf_le_left (GaloisConnection.le_u (galois_rdiv (M.mem B))
          (membership_dom_le M _ hQ (membership_reach M S W hW))))
    _ = S ≫ (𝟙 (F.F B) ⊓ M.mem B ≫ Q / M.mem B) := by rel_step [] rfl
    _ ≤ S ≫ F.map Q := comp_mono le_rfl (M.all hQ)

/-- The test of Theorem 6.3's induction (B&dM Theorem 6.3, p.149; freyd A6_5 `thm63_induction`): `Z = ⊤ Q` passes
    `Z / (S ∋) ≤ Z`, as `Z / (S ∋)` factors through the points it reaches (`le_top_ran`), which `membership_step` at
    `Z / (S ∋)` and `hclosed` put in `Q`. -/
theorem thm63_closed (S : _root_.Rel B (F.F B)) {Q : _root_.Rel B B} (hQ : Q ≤ 𝟙 B)
    (hclosed : ∀ P : _root_.Rel B B, P ≤ 𝟙 B → P ≫ S ≤ S ≫ F.map Q → P ≤ Q) :
    (⊤ : _root_.Rel B B) ≫ Q / S ≫ M.mem B ≤ (⊤ : _root_.Rel B B) ≫ Q :=
  calc (⊤ : _root_.Rel B B) ≫ Q / S ≫ M.mem B
      ≤ (⊤ : _root_.Rel B B) ≫ (𝟙 B ⊓ (⊤ : _root_.Rel B B) ≫ ((⊤ : _root_.Rel B B) ≫ Q / S ≫ M.mem B)) := Allegory.le_top_ran (C := RelObj) _
    _ ≤ (⊤ : _root_.Rel B B) ≫ Q := comp_mono le_rfl (hclosed _ inf_le_left
          (membership_step M S hQ _ (GaloisConnection.l_u_le (galois_rdiv (S ≫ M.mem B)) _)))

/-- **Theorem 6.3**, its induction principle (B&dM Theorem 6.3, p.149; freyd A6_5 `thm63_induction`): when `S ∋` is
    inductive, a coreflexive `Q` that holds wherever `S` sends every member into `Q` holds everywhere: `⊤ Q` passes
    the test (`thm63_closed`), so `⊤ ≤ ⊤ Q`, and a coreflexive below which `⊤` factors is `𝟙`. -/
theorem thm63_induction (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {Q : _root_.Rel B B} (hQ : Q ≤ 𝟙 B)
    (hclosed : ∀ P : _root_.Rel B B, P ≤ 𝟙 B → P ≫ S ≤ S ≫ F.map Q → P ≤ Q) : 𝟙 B ≤ Q :=
  calc 𝟙 B
    _ ≤ Q := Allegory.id_le_of_top_le (C := RelObj) hQ (hind (W := RelObj.of B) _ (thm63_closed M S hQ hclosed))

/-- The step of Theorem 6.3's uniqueness (B&dM Theorem 6.3, p.149; freyd A6_5 `thm63_le`): a `P` sending `S` into
    `F(𝟙 ⊓ Y / X)` has `P X ≤ Y`: `X = S F(X) R`, `hPS`, `F` keeps composition, `(𝟙 ⊓ Y / X) X ≤ Y`, `hY`. -/
theorem thm63_le_step (S : _root_.Rel B (F.F B)) {R : _root_.Rel (F.F A) A} {X Y : _root_.Rel B A}
    (hX : X = hyloStep F.toMonoRelator S R X) (hY : hyloStep F.toMonoRelator S R Y ≤ Y) (P : _root_.Rel B B)
    (hPS : P ≫ S ≤ S ≫ F.map (𝟙 B ⊓ Y / X)) : P ≫ X ≤ Y :=
  calc P ≫ X = (P ≫ S) ≫ F.map X ≫ R := by rel_step [hyloStep] hX
    _ ≤ (S ≫ F.map (𝟙 B ⊓ Y / X)) ≫ F.map X ≫ R := comp_mono hPS le_rfl
    _ = S ≫ F.map ((𝟙 B ⊓ Y / X) ≫ X) ≫ R := by rel_step [] (F.map_comp (𝟙 B ⊓ Y / X) X)
    _ ≤ S ≫ F.map ((Y / X) ≫ X) ≫ R := comp_mono le_rfl (comp_mono (F.map_mono (comp_mono inf_le_right le_rfl)) le_rfl)
    _ ≤ S ≫ F.map Y ≫ R := comp_mono le_rfl (comp_mono (F.map_mono (GaloisConnection.l_u_le (galois_rdiv X) Y)) le_rfl)
    _ ≤ Y := hY

/-- The closure premise of Theorem 6.3's uniqueness at `Q = 𝟙 ⊓ Y / X` (B&dM Theorem 6.3, p.149; freyd A6_5
    `thm63_le`): `P ≤ (P X) / X` (the unit of `· X ⊣ · / X`), then `P X ≤ Y` (`thm63_le_step`). -/
theorem thm63_le_closed (S : _root_.Rel B (F.F B)) {R : _root_.Rel (F.F A) A} {X Y : _root_.Rel B A}
    (hX : X = hyloStep F.toMonoRelator S R X) (hY : hyloStep F.toMonoRelator S R Y ≤ Y) (P : _root_.Rel B B)
    (hP : P ≤ 𝟙 B) (hPS : P ≫ S ≤ S ≫ F.map (𝟙 B ⊓ Y / X)) : P ≤ 𝟙 B ⊓ Y / X :=
  calc P ≤ 𝟙 B ⊓ (P ≫ X) / X := le_inf hP (GaloisConnection.le_u_l (galois_rdiv X) P)
    _ ≤ 𝟙 B ⊓ Y / X := inf_le_inf_left _ (GaloisConnection.monotone_u (galois_rdiv X) (thm63_le_step S hX hY P hPS))

/-- **Theorem 6.3**, uniqueness as an inequality (B&dM Theorem 6.3, p.149; freyd A6_5 `thm63_le`): when `S ∋` is
    inductive, a solution of `X = S F(X) R` lies below every `Y` with `S F(Y) R ≤ Y`; induction on
    `Q = 𝟙 ⊓ Y / X` gives `𝟙 ≤ Y / X`. -/
theorem thm63_le (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {R : _root_.Rel (F.F A) A}
    {X Y : _root_.Rel B A} (hX : X = hyloStep F.toMonoRelator S R X) (hY : hyloStep F.toMonoRelator S R Y ≤ Y) :
    X ≤ Y :=
  calc X = 𝟙 B ≫ X := by rel_step [] rfl
    _ ≤ (𝟙 B ⊓ Y / X) ≫ X := comp_mono (thm63_induction M S hind inf_le_left (thm63_le_closed S hX hY)) le_rfl
    _ ≤ (Y / X) ≫ X := comp_mono inf_le_right le_rfl
    _ ≤ Y := GaloisConnection.l_u_le (galois_rdiv X) Y

/-- **Theorem 6.3 (a)** (B&dM p.149, companion (6.5.2a); freyd A6_5 `thm63_unique`): if `S ∋` is inductive, `X = S F(X) R` has at
    most one solution: `X ≤ Y` and `Y ≤ X` by `thm63_le`; at `Y = μX. S F(X) R` (`mu_fix`) it is the fold's uniqueness. -/
theorem thm63_unique (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {R : _root_.Rel (F.F A) A}
    {X Y : _root_.Rel B A} (hX : X = hyloStep F.toMonoRelator S R X) (hY : Y = hyloStep F.toMonoRelator S R Y) :
    X = Y :=
  calc X = X ⊓ Y := by rel_step [] (inf_of_le_left (thm63_le M S hind hX (ge_of_eq hY)))
    _ = Y := inf_of_le_right (thm63_le M S hind hY (ge_of_eq hX))

/-- An entire `R` reaches everything: `⊤ ≤ R ⊤` (freyd A6_5 `thm63_entire`, its `hRtop`): `𝟙 ≤ R R°`, then
    `R° ⊤ ≤ ⊤`. -/
theorem top_le_comp_top_of_entire {D E G : Type} {R : _root_.Rel D E} (hR : 𝟙 D ≤ R ≫ R°) :
    (⊤ : _root_.Rel D G) ≤ R ≫ (⊤ : _root_.Rel E G) :=
  calc (⊤ : _root_.Rel D G) = 𝟙 D ≫ (⊤ : _root_.Rel D G) := by rel_step [] rfl
    _ ≤ (R ≫ R°) ≫ (⊤ : _root_.Rel D G) := comp_mono hR le_rfl
    _ = R ≫ R° ≫ (⊤ : _root_.Rel D G) := by rel_step [] rfl
    _ ≤ R ≫ (⊤ : _root_.Rel E G) := comp_mono le_rfl le_top

/-- The step of Theorem 6.3's entire half (B&dM Theorem 6.3, p.149; freyd A6_5 `thm63_entire`): a `P` sending `S`
    into `F(𝟙 ⊓ X ⊤)` reaches through `X`: `S` entire, `hPS`, `F(X ⊤) = F(X) F(⊤)`, `F(⊤) S° ≤ ⊤ ≤ R ⊤`, `hX`. -/
theorem thm63_entire_step (S : _root_.Rel B (F.F B)) {R : _root_.Rel (F.F A) A} (hS : 𝟙 B ≤ S ≫ S°)
    (hR : 𝟙 (F.F A) ≤ R ≫ R°) {X : _root_.Rel B A} (hX : hyloStep F.toMonoRelator S R X ≤ X) (P : _root_.Rel B B)
    (hPS : P ≫ S ≤ S ≫ F.map (𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B))) : P ≤ X ≫ (⊤ : _root_.Rel A B) :=
  calc P = P ≫ 𝟙 B := by rel_step [] rfl
    _ ≤ P ≫ S ≫ S° := comp_mono le_rfl hS
    _ = (P ≫ S) ≫ S° := by rel_step [] rfl
    _ ≤ (S ≫ F.map (𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B))) ≫ S° := comp_mono hPS le_rfl
    _ ≤ (S ≫ F.map (X ≫ (⊤ : _root_.Rel A B))) ≫ S° := comp_mono (comp_mono le_rfl (F.map_mono inf_le_right)) le_rfl
    _ = (S ≫ F.map X ≫ F.map (⊤ : _root_.Rel A B)) ≫ S° := by rel_step [Relator.map_comp] rfl
    _ = (S ≫ F.map X) ≫ F.map (⊤ : _root_.Rel A B) ≫ S° := by rel_step [] rfl
    _ ≤ (S ≫ F.map X) ≫ (⊤ : _root_.Rel (F.F A) B) := comp_mono le_rfl le_top
    _ ≤ (S ≫ F.map X) ≫ R ≫ (⊤ : _root_.Rel A B) := comp_mono le_rfl (top_le_comp_top_of_entire hR)
    _ = hyloStep F.toMonoRelator S R X ≫ (⊤ : _root_.Rel A B) := by rel_step [hyloStep] rfl
    _ ≤ X ≫ (⊤ : _root_.Rel A B) := comp_mono hX le_rfl

/-- The closure premise of Theorem 6.3's entire half at `Q = 𝟙 ⊓ X ⊤` (freyd A6_5 `thm63_entire`): `P` coreflexive and
    `P ≤ X ⊤` (`thm63_entire_step`). -/
theorem thm63_entire_closed (S : _root_.Rel B (F.F B)) {R : _root_.Rel (F.F A) A} (hS : 𝟙 B ≤ S ≫ S°)
    (hR : 𝟙 (F.F A) ≤ R ≫ R°) {X : _root_.Rel B A} (hX : hyloStep F.toMonoRelator S R X ≤ X) (P : _root_.Rel B B)
    (hP : P ≤ 𝟙 B) (hPS : P ≫ S ≤ S ≫ F.map (𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B))) : P ≤ 𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B) :=
  calc P
    _ ≤ 𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B) := le_inf hP (thm63_entire_step S hS hR hX P hPS)

/-- **Theorem 6.3 (b)** and **Corollary 6.2 (a)** (B&dM p.149, companion (6.5.2b); freyd A6_5 `thm63_entire`): if `S ∋` is inductive and `S`,
    `R` are entire, every `X` with `S F(X) R ≤ X` is entire; induction on `Q = 𝟙 ⊓ X ⊤`, then the modular law turns
    `𝟙 ≤ X ⊤` into `𝟙 ≤ X X°`. -/
theorem thm63_entire (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {R : _root_.Rel (F.F A) A}
    (hS : 𝟙 B ≤ S ≫ S°) (hR : 𝟙 (F.F A) ≤ R ≫ R°) {X : _root_.Rel B A} (hX : hyloStep F.toMonoRelator S R X ≤ X) :
    𝟙 B ≤ X ≫ X° :=
  calc 𝟙 B ≤ 𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B) := thm63_induction M S hind inf_le_left (thm63_entire_closed S hS hR hX)
    _ = (X ≫ (⊤ : _root_.Rel A B)) ⊓ 𝟙 B := inf_comm _ _
    _ ≤ X ≫ ((⊤ : _root_.Rel A B) ⊓ X° ≫ 𝟙 B) := Allegory.modular' (C := RelObj) _ _ _
    _ ≤ X ≫ X° ≫ 𝟙 B := comp_mono le_rfl inf_le_right
    _ = X ≫ X° := by rel_step [] rfl

/-- Corollary 6.2, simple half (B&dM Corollary 6.2, p.149; freyd A6_5 `cor62_simple`): when `X = g F(X) f`, `g` and
    `f` are simple and `Y° X ≤ 𝟙`, then `(g F(Y) f)° X ≤ 𝟙`; one law per step. -/
theorem cor62_simple {g : _root_.Rel B (F.F B)} {f : _root_.Rel (F.F A) A} {X Y : _root_.Rel B A}
    (hX : X = hyloStep F.toMonoRelator g f X) (hg : g° ≫ g ≤ 𝟙 (F.F B)) (hf : f° ≫ f ≤ 𝟙 A) (hY : Y° ≫ X ≤ 𝟙 A) :
    (hyloStep F.toMonoRelator g f Y)° ≫ X ≤ 𝟙 A :=
  calc (hyloStep F.toMonoRelator g f Y)° ≫ X = (g ≫ F.map Y ≫ f)° ≫ g ≫ F.map X ≫ f := by rel_step [hyloStep] hX
    _ = f° ≫ (F.map Y)° ≫ (g° ≫ g) ≫ F.map X ≫ f := by rel_step [] rfl
    _ ≤ f° ≫ (F.map Y)° ≫ 𝟙 (F.F B) ≫ F.map X ≫ f := comp_mono le_rfl (comp_mono le_rfl (comp_mono hg le_rfl))
    _ = f° ≫ F.map Y° ≫ F.map X ≫ f := by rel_step [] (F.map_recip Y)
    _ = f° ≫ F.map (Y° ≫ X) ≫ f := by rel_step [] (F.map_comp Y° X)
    _ ≤ f° ≫ F.map (𝟙 A) ≫ f := comp_mono le_rfl (comp_mono (F.map_mono hY) le_rfl)
    _ = f° ≫ f := by rel_step [] (F.map_id A)
    _ ≤ 𝟙 A := hf

/-- `X ⊓ (𝟙 / X)°` is a `Y` with `Y° X ≤ 𝟙` (B&dM Ex 6.10; freyd A6_5 `cor62`, its `hYX`): drop `X`, then the
    counit of `· X ⊣ · / X`. -/
theorem inf_rdiv_recip_comp_le (X : _root_.Rel B A) : (X ⊓ (𝟙 A / X)°)° ≫ X ≤ 𝟙 A :=
  calc (X ⊓ (𝟙 A / X)°)° ≫ X ≤ (𝟙 A / X)°° ≫ X := comp_mono (recip_mono inf_le_right) le_rfl
    _ = (𝟙 A / X) ≫ X := by rel_step [] rfl
    _ ≤ 𝟙 A := GaloisConnection.l_u_le (galois_rdiv X) (𝟙 A)

/-- The `X` half of `cor62_prefixed` (Ex 6.10): `g F(X ⊓ Z) f ≤ g F(X) f = X`, `F` monotone. -/
theorem cor62_prefixed_le {g : _root_.Rel B (F.F B)} {f : _root_.Rel (F.F A) A} {X : _root_.Rel B A}
    (hX : X = hyloStep F.toMonoRelator g f X) (Z : _root_.Rel B A) : hyloStep F.toMonoRelator g f (X ⊓ Z) ≤ X :=
  calc hyloStep F.toMonoRelator g f (X ⊓ Z) ≤ hyloStep F.toMonoRelator g f X := hyloStep_mono F.toMonoRelator g f inf_le_left
    _ ≤ X := ge_of_eq hX

/-- `X ⊓ (𝟙 / X)°` is a prefixed point of `Y ↦ g F(Y) f` (freyd A6_5 `cor62`, its `hY`): below `X` as `F` is
    monotone and `X = g F(X) f`, below `(𝟙 / X)°` by `cor62_simple` and `· X ⊣ · / X`. -/
theorem cor62_prefixed {g : _root_.Rel B (F.F B)} {f : _root_.Rel (F.F A) A} (hgS : g° ≫ g ≤ 𝟙 (F.F B))
    (hfS : f° ≫ f ≤ 𝟙 A) {X : _root_.Rel B A} (hX : X = hyloStep F.toMonoRelator g f X) :
    hyloStep F.toMonoRelator g f (X ⊓ (𝟙 A / X)°) ≤ X ⊓ (𝟙 A / X)° :=
  calc hyloStep F.toMonoRelator g f (X ⊓ (𝟙 A / X)°)
    _ ≤ X ⊓ (𝟙 A / X)° := le_inf (cor62_prefixed_le hX _)
          (recip_mono (GaloisConnection.le_u (galois_rdiv X) (cor62_simple hX hgS hfS (inf_rdiv_recip_comp_le X))))

/-- **Corollary 6.2 (b)** (B&dM p.149; freyd A6_5 `cor62`): if `g ∋` is inductive and `g`, `f` are simple, a
    solution of `X = g F(X) f` is simple: `thm63_le` against `Y = X ⊓ (𝟙 / X)°` (Ex 6.10, `cor62_prefixed`) gives
    `X ≤ (𝟙 / X)°`, so `X° X ≤ (𝟙 / X) X ≤ 𝟙`. -/
theorem cor62_simple_sol {g : _root_.Rel B (F.F B)} {f : _root_.Rel (F.F A) A}
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (g ≫ M.mem B))
    (hgS : g° ≫ g ≤ 𝟙 (F.F B)) (hfS : f° ≫ f ≤ 𝟙 A)
    {X : _root_.Rel B A} (hX : X = hyloStep F.toMonoRelator g f X) : X° ≫ X ≤ 𝟙 A :=
  calc X° ≫ X ≤ (X ⊓ (𝟙 A / X)°)° ≫ X := comp_mono (recip_mono (thm63_le M g hind hX (cor62_prefixed hgS hfS hX))) le_rfl
    _ ≤ (𝟙 A / X)°° ≫ X := comp_mono (recip_mono inf_le_right) le_rfl
    _ = (𝟙 A / X) ≫ X := by rel_step [] rfl
    _ ≤ 𝟙 A := GaloisConnection.l_u_le (galois_rdiv X) (𝟙 A)

/-- The set model's bridge from Lean's well-foundedness to `Inductive`: with `Acc` at every point, `Z / R ≤ Z` gives
    `Z` at `a` from `Z` at every `x` with `R a x`, so `Z = ⊤` by induction on `Acc`. -/
theorem inductive_of_acc {R : _root_.Rel B B} (wf : ∀ a, Acc (fun x a => R a x) a) :
    DivisionAllegory.Inductive (C := RelObj) (X := .of B) R := fun Z hZ w a _ =>
  Acc.rec (motive := fun a _ => Z w a) (fun a _ ih => hZ w a fun x hx => ih x hx) (wf a)

end Theorem63

/-- The converse half of `map_est_comp_est_le` (B&dM (7.13)) in its Galois form: `est° F(est)° c ∋ = est° F(est°) ∋ ∋ ≤
    est° ∋ est° ∋ ≤ (S ⊔ 𝟙)(S ⊔ 𝟙) ≤ S ⊔ 𝟙`, by `lax` at `est°` and the counit `est° ∋ ≤ S ⊔ 𝟙`. -/
theorem Membership.recip_comp_map_recip_comp_mem_le {O : Type _} {El : O → Type} {F : Relator El} (M : Membership F)
    {B : O} {S : _root_.Rel (El B) (El B)} (h : S ≫ S ≤ S) {c : _root_.Rel (El (F.F (F.F B))) (El (F.F B))}
    (hc : c ≫ M.mem B = M.mem (F.F B) ≫ M.mem B) :
    ((M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ (F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°))° ≫ c) ≫ M.mem B ≤ S ⊔ 𝟙 (El B) :=
  calc ((M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ (F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°))° ≫ c) ≫ M.mem B = (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ (F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°))° ≫ M.mem (F.F B) ≫ M.mem B := by rel_step [] hc
    _ = (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ M.mem (F.F B) ≫ M.mem B := by rel_step [] (F.map_recip (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°))
    _ ≤ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ M.mem B ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ M.mem B := by rel_step [] (M.lax (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)°)
    _ ≤ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)° ≫ M.mem B ≫ (S ⊔ 𝟙 (El B)) := by
        rel_step [] (DivisionAllegory.recip_comp_le_recip (C := RelObj) (inf_le_right (a := M.mem B) (b := ((S ⊔ 𝟙 (El B)) / M.mem B)°)))
    _ ≤ (S ⊔ 𝟙 (El B)) ≫ (S ⊔ 𝟙 (El B)) := by
        rel_step [] (DivisionAllegory.recip_comp_le_recip (C := RelObj) (inf_le_right (a := M.mem B) (b := ((S ⊔ 𝟙 (El B)) / M.mem B)°)))
    _ ≤ S ⊔ 𝟙 (El B) := by rel_step [] (DistributiveAllegory.sup_id_comp_sup_id_le (C := RelObj) h)

/-- **Minimum of minima** (B&dM (7.13) at a membership): with `S` transitive, the `est(S) = ∋ ⊓ ((S ⊔ 𝟙) / ∋)°` of the
    members' `est(S)`s is an `est(S)` of their union `c` (a map with `c ∋ = ∋ ∋`). `c` is entire, so `X ≤ c c° X`; `c° X ≤ ∋`
    by `lax` at `est` and `c` simple; `X° c ∋ = est° F(est)° ∋ ∋ ≤ est° ∋ est° ∋ ≤ (S ⊔ 𝟙)(S ⊔ 𝟙) ≤ S ⊔ 𝟙`, `lax` at `est°`. -/
theorem Membership.map_est_comp_est_le {O : Type _} {El : O → Type} {F : Relator El} (M : Membership F) {B : O}
    {S : _root_.Rel (El B) (El B)} (h : S ≫ S ≤ S) {c : _root_.Rel (El (F.F (F.F B))) (El (F.F B))} (hE : 𝟙 _ ≤ c ≫ c°) (hS : c° ≫ c ≤ 𝟙 _)
    (hc : c ≫ M.mem B = M.mem (F.F B) ≫ M.mem B) :
    F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≤
      c ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) :=
  calc F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) = 𝟙 _ ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by rel_step [] rfl
    _ ≤ (c ≫ c°) ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by rel_step [] hE
    _ = c ≫ (c° ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ⊓ c° ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)) := by
        rel_step [] (inf_idem (c° ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°)))
    _ ≤ c ≫ (c° ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by
        rel_step [] (GaloisConnection.le_u (galois_rdiv (M.mem B)) (Membership.recip_comp_map_recip_comp_mem_le M h hc))
    _ ≤ c ≫ (c° ≫ F.map (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ≫ M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by
        rel_step [] (inf_le_left (a := M.mem B) (b := ((S ⊔ 𝟙 (El B)) / M.mem B)°))
    _ ≤ c ≫ (c° ≫ M.mem (F.F B) ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by rel_step [] (M.lax (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°))
    _ ≤ c ≫ (c° ≫ M.mem (F.F B) ≫ M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by
        rel_step [] (inf_le_left (a := M.mem B) (b := ((S ⊔ 𝟙 (El B)) / M.mem B)°))
    _ = c ≫ (c° ≫ c ≫ M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by rel_step [] hc
    _ ≤ c ≫ (M.mem B ⊓ ((S ⊔ 𝟙 (El B)) / M.mem B)°) := by rel_step [] hS

section Hylo
variable {A B : Type} (M : MonoRelator) (c : _root_.Rel A (M.F A)) (h : _root_.Rel (M.F B) B)

/-- `c F(μ ⊓ P) h ≤ c F(μ) h = μ` (`hyloInd`'s prefixed point, its `μ` half). -/
theorem hyloInd_le_mu (P : _root_.Rel A B) : hyloStep M c h (mu (hyloStep M c h) ⊓ P) ≤ mu (hyloStep M c h) :=
  calc hyloStep M c h (mu (hyloStep M c h) ⊓ P) ≤ hyloStep M c h (mu (hyloStep M c h)) := hyloStep_mono M c h inf_le_left
    _ = mu (hyloStep M c h) := mu_fix (hyloStep_mono M c h)

/-- **`hyloInd`**: induction on `μX. c F(X) h` itself (Knaster–Tarski on B&dM Theorem 6.2, p.142), not
    Theorem 6.3's induction: it needs no well-foundedness and reaches only the points of `μ`. A relation `P` holds on `μ`
    once `c F(μ ⊓ P) h ≤ P`: `μ ⊓ P` is a prefixed point (`μ` is a fixed point, `X ↦ c F(X) h` monotone), so
    `μ ≤ μ ⊓ P ≤ P`. -/
theorem hyloInd (P : _root_.Rel A B) (hP : hyloStep M c h (mu (hyloStep M c h) ⊓ P) ≤ P) : mu (hyloStep M c h) ≤ P :=
  calc mu (hyloStep M c h) ≤ mu (hyloStep M c h) ⊓ P :=
        mu_le (le_inf (hyloInd_le_mu M c h P) hP)
    _ ≤ P := inf_le_right

end Hylo

section HyloFusion
variable {A B B' : Type} (M : Relator) (c : _root_.Rel A (M.F A))

/-- The prefixed point of lax fusion (μ-fusion, B&dM p.143): `F(T) h ≤ h' T` makes `μ' T` a prefixed point of `X ↦ c F(X) h`:
    `c F(μ' T) h = c F(μ') F(T) h ≤ c F(μ') h' T = μ' T`. -/
theorem hyloLax_prefixed (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B' B)
    (hT : M.map T ≫ h ≤ h' ≫ T) : hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h') ≫ T) ≤ mu (hyloStep M.toMonoRelator c h') ≫ T :=
  calc hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h') ≫ T) = c ≫ M.map (mu (hyloStep M.toMonoRelator c h')) ≫ M.map T ≫ h :=
        by rel_step [hyloStep] (M.map_comp (mu (hyloStep M.toMonoRelator c h')) T)
    _ ≤ c ≫ M.map (mu (hyloStep M.toMonoRelator c h')) ≫ h' ≫ T := comp_mono le_rfl (comp_mono le_rfl hT)
    _ = hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h')) ≫ T := by rel_step [hyloStep] rfl
    _ = mu (hyloStep M.toMonoRelator c h') ≫ T := by rel_step [] (mu_fix (hyloStep_mono M.toMonoRelator c h'))

/-- **`hyloLax`** (lax μ-fusion, B&dM p.143): `F(T) h ≤ h' T ⟹ μX. c F(X) h ≤ (μX. c F(X) h') T`, for `T : B' → B`: the
    right side is a prefixed point (`hyloLax_prefixed`). -/
theorem hyloLax (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B' B) (hT : M.map T ≫ h ≤ h' ≫ T) :
    mu (hyloStep M.toMonoRelator c h) ≤ mu (hyloStep M.toMonoRelator c h') ≫ T :=
  calc mu (hyloStep M.toMonoRelator c h)
    _ ≤ mu (hyloStep M.toMonoRelator c h') ≫ T := mu_le (hyloLax_prefixed M c h h' T hT)

/-- The fixed point of fusion (μ-fusion, B&dM p.143): `h T = F(T) h'` makes `μ T` a fixed point of `X ↦ c F(X) h'`:
    `μ T = c F(μ) h T = c F(μ) F(T) h' = c F(μ T) h'`. -/
theorem hyloFusion_fix (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T = M.map T ≫ h') : mu (hyloStep M.toMonoRelator c h) ≫ T = hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h) ≫ T) :=
  calc mu (hyloStep M.toMonoRelator c h) ≫ T = hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h)) ≫ T :=
        by rel_step [] (mu_fix (hyloStep_mono M.toMonoRelator c h))
    _ = c ≫ M.map (mu (hyloStep M.toMonoRelator c h)) ≫ h ≫ T := by rel_step [hyloStep] rfl
    _ = c ≫ M.map (mu (hyloStep M.toMonoRelator c h)) ≫ M.map T ≫ h' := by rel_step [] hT
    _ = hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h) ≫ T) := by rel_step [hyloStep] (M.map_comp (mu (hyloStep M.toMonoRelator c h)) T)

/-- **`hyloFusion`**: `h T = F(T) h' ⟹ (μX. c F(X) h) T = μX. c F(X) h'`, for `T : B → B'`, when `c ∋` is inductive
    (μ-fusion, B&dM p.143; Theorem 6.3): `μ T` is a fixed point of `X ↦ c F(X) h'` (`hyloFusion_fix`), so `μ T ≤ μ'` by
    `thm63_le` (uniqueness) and `μ' ≤ μ T` by `mu_le`. -/
theorem hyloFusion (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B B') (hT : h ≫ T = M.map T ≫ h')
    (N : Membership M) (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of A) (c ≫ N.mem A)) :
    mu (hyloStep M.toMonoRelator c h) ≫ T = mu (hyloStep M.toMonoRelator c h') :=
  calc mu (hyloStep M.toMonoRelator c h) ≫ T = (mu (hyloStep M.toMonoRelator c h) ≫ T) ⊓ mu (hyloStep M.toMonoRelator c h') :=
        by rel_step [] (inf_of_le_left (thm63_le N c hind (hyloFusion_fix M c h h' T hT)
          (le_of_eq (mu_fix (hyloStep_mono M.toMonoRelator c h')))))
    _ = mu (hyloStep M.toMonoRelator c h') := inf_of_le_right (mu_le (ge_of_eq (hyloFusion_fix M c h h' T hT)))

end HyloFusion

/-! ### The initial algebra of a relator -/

-- declares into `Rel.Core.Rel`, beside `graph_recip_graph`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false in
/-- A graph is a map: entire `𝟙 ≤ f f°` and simple `f° f ≤ 𝟙`. -/
theorem Rel.graph_map {α β : Type} (f : α → β) : 𝟙 α ≤ graph f ≫ (graph f)° ∧ (graph f)° ≫ graph f ≤ 𝟙 β :=
  ⟨fun a _ h => h ▸ (graph_recip_graph f f a a).2 rfl, fun _ _ ⟨_, h1, h2⟩ => (h1 : _ = _).trans (h2 : _ = _).symm⟩

set_option linter.dupNamespace false in
/-- A graph is simple, `f° f ≤ 𝟙`: the set model's reading of `f` a function. -/
theorem Rel.graph_simple {α β : Type} (f : α → β) : (graph f)° ≫ graph f ≤ 𝟙 β :=
  fun _ _ ⟨_, h1, h2⟩ => (h1 : _ = _).trans (h2 : _ = _).symm

set_option linter.dupNamespace false in
/-- A graph is entire, `𝟙 ≤ f f°`: the set model's reading of `f` total. -/
theorem Rel.graph_entire {α β : Type} (f : α → β) : 𝟙 α ≤ graph f ≫ (graph f)° :=
  fun a _ h => h ▸ (graph_recip_graph f f a a).2 rfl

set_option linter.dupNamespace false in
/-- `f f° = 𝟙` for an injective `f` (the set model's reading of `f` monic). -/
theorem Rel.graph_comp_recip_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    graph f ≫ (graph f)° = 𝟙 α :=
  funext fun a => funext fun a' => propext ⟨fun h => hf ((graph_recip_graph f f a a').1 h), fun h => h ▸ (graph_recip_graph f f a a).2 rfl⟩

set_option linter.dupNamespace false in
/-- `[f, g]` of two graphs is the graph of the case split. -/
theorem Rel.junc_graph {α β γ : Type} (f : α → γ) (g : β → γ) : junc (graph f) (graph g) = graph (Sum.elim f g) :=
  funext fun s => funext fun c => propext <| by cases s <;> simp [junc, inl, inr, graph, union_apply, comp_apply]

set_option linter.dupNamespace false in
/-- `graph` is a functor from functions to relations: `graph f ≫ graph g = graph (g ∘ f)`. -/
theorem Rel.graph_comp {α β γ : Type} (f : α → β) (g : β → γ) : graph f ≫ graph g = graph (g ∘ f) :=
  funext fun _ => funext fun _ => propext ⟨fun ⟨_, h1, h2⟩ => h2.trans (congrArg g h1), fun h => ⟨_, rfl, h⟩⟩

set_option linter.dupNamespace false in
/-- `graph` preserves the pair: `⟨graph f, graph g⟩ = graph (a ↦ (f a, g a))`, the pair of two maps is a map. -/
theorem Rel.rpair_graph {α β γ : Type} (f : α → β) (g : α → γ) :
    rpair (graph f) (graph g) = graph fun a => (f a, g a) :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

set_option linter.dupNamespace false in
/-- `f° f = 𝟙` for a surjective `f` (the set model's reading of `f` split epi). -/
theorem Rel.recip_comp_graph_of_surjective {α β : Type} {f : α → β} (hf : Function.Surjective f) :
    (graph f)° ≫ graph f = 𝟙 β :=
  funext fun b => funext fun b' => propext ⟨fun ⟨_, h1, h2⟩ => (h1 : b = _).trans (h2 : b' = _).symm,
    fun h => let ⟨a, ha⟩ := hf b; ⟨a, (ha.symm : b = f a), ((ha.trans h).symm : b' = f a)⟩⟩

/-- An initial `F`-algebra (B&dM 6.1): `α : F(A) → A` such that `α X = F(X) h` has the one solution `⦇h⦈`, the
    hylomorphism `μX. α° F(X) h` (B&dM 6.2). Fields over `MonoRelator`, as `hyloUP`, so the lax power relator fits. -/
structure InitialAlgebra (M : MonoRelator) (A : Type) where
  alpha : M.F A → A
  /-- Cancellation (B&dM 6.1 at `X = ⦇h⦈`): `α ⦇h⦈ = F(⦇h⦈) h`. -/
  fold_cancel {B : Type} (h : _root_.Rel (M.F B) B) :
    graph alpha ≫ mu (hyloStep M (graph alpha)° h) = M.map (mu (hyloStep M (graph alpha)° h)) ≫ h
  /-- Uniqueness (B&dM 6.1): every `X` with `α X = F(X) h` is `⦇h⦈`. -/
  fold_unique {B : Type} (h : _root_.Rel (M.F B) B) {X : _root_.Rel A B} (hX : graph alpha ≫ X = M.map X ≫ h) :
    X = mu (hyloStep M (graph alpha)° h)

namespace InitialAlgebra

/-- The fold `⦇h⦈ = μX. α° F(X) h`. -/
abbrev fold {M : MonoRelator} {A B : Type} (I : InitialAlgebra M A) (h : _root_.Rel (M.F B) B) : _root_.Rel A B :=
  mu (hyloStep M (graph I.alpha)° h)

/-- The set model's initial algebra: `α` a bijection (`α α° = 𝟙`, `α° α = 𝟙`) with `α° ∋` well-founded. `α X = F(X) h`
    is `X = α° F(X) h` because `α` is an isomorphism, and that is `hyloUP`. -/
def ofWf {M : Relator} {A : Type} (alpha : M.F A → A) (inj : graph alpha ≫ (graph alpha)° = 𝟙 _)
    (surj : (graph alpha)° ≫ graph alpha = 𝟙 _) (N : Membership M)
    (wf : ∀ a, Acc (fun x a => ∃ s, (graph alpha)° a s ∧ N.mem A s x) a) : InitialAlgebra M.toMonoRelator A where
  alpha := alpha
  fold_cancel h :=
    calc graph alpha ≫ mu (hyloStep M.toMonoRelator (graph alpha)° h)
        = graph alpha ≫ hyloStep M.toMonoRelator (graph alpha)° h (mu (hyloStep M.toMonoRelator (graph alpha)° h)) := by
          rw [mu_fix (hyloStep_mono M.toMonoRelator (graph alpha)° h)]
      _ = (graph alpha ≫ (graph alpha)°) ≫ M.map (mu (hyloStep M.toMonoRelator (graph alpha)° h)) ≫ h :=
          (Relation.comp_assoc ..).symm
      _ = M.map (mu (hyloStep M.toMonoRelator (graph alpha)° h)) ≫ h := by rw [inj, Relation.eq_comp]
  fold_unique h X e := thm63_unique N (graph alpha)° (inductive_of_acc wf)
    (calc X = ((graph alpha)° ≫ graph alpha) ≫ X := by rw [surj, Relation.eq_comp]
      _ = (graph alpha)° ≫ M.map X ≫ h := by rw [Relation.comp_assoc, e])
    (mu_fix (hyloStep_mono M.toMonoRelator (graph alpha)° h)).symm

variable {M : MonoRelator} {A B : Type} (I : InitialAlgebra M A)


variable {R : Relator} (I : InitialAlgebra R.toMonoRelator A)

/-- Reflection (B&dM 6.1 at `h = α`): `⦇α⦈ = 𝟙`, since `α 𝟙 = F(𝟙) α`. -/
theorem fold_alpha : I.fold (graph I.alpha) = 𝟙 A :=
  calc I.fold (graph I.alpha) = 𝟙 A := by rel_step [Relator.map_id] (I.fold_unique (graph I.alpha) (X := 𝟙 A))

/-- The side condition of fusion (B&dM (2.12), p.46; freyd `relCata_fusion`): `h T = F(T) h'` makes `⦇h⦈ T` solve `α X = F(X) h'`: cancellation,
    the premise, `F` keeping composition. -/
theorem fold_fusion_cond {B' : Type} (h : _root_.Rel (R.F B) B) (h' : _root_.Rel (R.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T = R.map T ≫ h') : graph I.alpha ≫ I.fold h ≫ T = R.map (I.fold h ≫ T) ≫ h' :=
  calc graph I.alpha ≫ I.fold h ≫ T = R.map (I.fold h) ≫ h ≫ T := by rel_step [] (I.fold_cancel h)
    _ = R.map (I.fold h) ≫ R.map T ≫ h' := by rel_step [] hT
    _ = R.map (I.fold h ≫ T) ≫ h' := by rel_step [] (R.map_comp (I.fold h) T)

/-- Fusion (B&dM 6.1, the fusion law): `h T = F(T) h' ⟹ ⦇h⦈ T = ⦇h'⦈`, by the universal property at `⦇h⦈ T`. -/
theorem fold_fusion {B' : Type} (h : _root_.Rel (R.F B) B) (h' : _root_.Rel (R.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T = R.map T ≫ h') : I.fold h ≫ T = I.fold h' :=
  calc I.fold h ≫ T = I.fold h' := I.fold_unique h' (I.fold_fusion_cond h h' T hT)

/-- The side condition of mutual recursion (aop p.29, Fokkinga's mutual recursion theorem): `⟨f,g⟩` solves `α X = F(X) ⟨h,k⟩`; `α` is simple,
    so it enters the pair; the two equations; `F⟨f,g⟩` is simple, so it leaves. -/
theorem fold_mutual_cond {C : Type} (h : _root_.Rel (R.F (B × C)) B) (k : _root_.Rel (R.F (B × C)) C)
    {f : _root_.Rel A B} {g : _root_.Rel A C} (hfs : f° ≫ f ≤ 𝟙 B) (hgs : g° ≫ g ≤ 𝟙 C)
    (hf : graph I.alpha ≫ f = R.map (rpair f g) ≫ h) (hg : graph I.alpha ≫ g = R.map (rpair f g) ≫ k) :
    graph I.alpha ≫ rpair f g = R.map (rpair f g) ≫ rpair h k :=
  calc graph I.alpha ≫ rpair f g = rpair (graph I.alpha ≫ f) (graph I.alpha ≫ g) :=
        simple_comp_rpair (Rel.graph_simple I.alpha) f g
    _ = rpair (R.map (rpair f g) ≫ h) (graph I.alpha ≫ g) := by rel_step [] hf
    _ = rpair (R.map (rpair f g) ≫ h) (R.map (rpair f g) ≫ k) := by rel_step [] hg
    _ = R.map (rpair f g) ≫ rpair h k := by rel_step [] (simple_comp_rpair (R.map_simple (rpair_simple hfs hgs)) h k)

/-- **Mutual recursion** (B&amp;dM Exercise 3.8, p.58; used at p.247, `detab` tupled with `col`, pp.251–252 `⟨tbc,col⟩`): simple `f`, `g` whose
    steps read the pair, `α f = F⟨f,g⟩ h` and `α g = F⟨f,g⟩ k`, pair to one fold `⟨f,g⟩ = ⦇⟨h,k⟩⦈`. The universal
    property at `⟨f,g⟩`: `α` is simple, so it enters the pair; the two equations; `F⟨f,g⟩` is simple, so it leaves. -/
theorem fold_mutual {C : Type} (h : _root_.Rel (R.F (B × C)) B) (k : _root_.Rel (R.F (B × C)) C)
    {f : _root_.Rel A B} {g : _root_.Rel A C} (hfs : f° ≫ f ≤ 𝟙 B) (hgs : g° ≫ g ≤ 𝟙 C)
    (hf : graph I.alpha ≫ f = R.map (rpair f g) ≫ h) (hg : graph I.alpha ≫ g = R.map (rpair f g) ≫ k) :
    rpair f g = I.fold (rpair h k) :=
  calc rpair f g = I.fold (rpair h k) := I.fold_unique (rpair h k) (I.fold_mutual_cond h k hfs hgs hf hg)

/-- The first side condition of banana split (aop p.28, the banana-split law): cancellation, `⟨⦇h⦈,⦇k⦈⟩ π₁ = ⦇h⦈` (`⦇k⦈`
    entire), `F` keeping composition. -/
theorem fold_split_fst {C : Type} (h : _root_.Rel (R.F B) B) (k : _root_.Rel (R.F C) C) (ke : 𝟙 A ≤ I.fold k ≫ (I.fold k)°) :
    graph I.alpha ≫ I.fold h = R.map (rpair (I.fold h) (I.fold k)) ≫ R.map Rel.π₁ ≫ h :=
  calc graph I.alpha ≫ I.fold h = R.map (I.fold h) ≫ h := I.fold_cancel h
    _ = R.map (rpair (I.fold h) (I.fold k) ≫ Rel.π₁) ≫ h := by rel_step [] (rpair_fst (R := I.fold h) ke)
    _ = R.map (rpair (I.fold h) (I.fold k)) ≫ R.map Rel.π₁ ≫ h := by
        rel_step [] (R.map_comp (rpair (I.fold h) (I.fold k)) Rel.π₁)

/-- The second side condition of banana split: cancellation, `⟨⦇h⦈,⦇k⦈⟩ π₂ = ⦇k⦈` (`⦇h⦈` entire), `F` keeping
    composition. -/
theorem fold_split_snd {C : Type} (h : _root_.Rel (R.F B) B) (k : _root_.Rel (R.F C) C) (he : 𝟙 A ≤ I.fold h ≫ (I.fold h)°) :
    graph I.alpha ≫ I.fold k = R.map (rpair (I.fold h) (I.fold k)) ≫ R.map Rel.π₂ ≫ k :=
  calc graph I.alpha ≫ I.fold k = R.map (I.fold k) ≫ k := I.fold_cancel k
    _ = R.map (rpair (I.fold h) (I.fold k) ≫ Rel.π₂) ≫ k := by rel_step [] (rpair_snd (S := I.fold k) he)
    _ = R.map (rpair (I.fold h) (I.fold k)) ≫ R.map Rel.π₂ ≫ k := by
        rel_step [] (R.map_comp (rpair (I.fold h) (I.fold k)) Rel.π₂)

/-- **Banana split** (tupling, B&amp;dM Exercise 3.6, p.57; the `⦇⟨nil,z⟩,step⦈` form of `detab`): two folds that are maps pair
    to one, `⟨⦇h⦈,⦇k⦈⟩ = ⦇⟨F(π₁) h, F(π₂) k⟩⦈`; `fold_mutual` with cancellation and `⟨f,g⟩ π₁ = f` (`g` entire). -/
theorem fold_split {C : Type} (h : _root_.Rel (R.F B) B) (k : _root_.Rel (R.F C) C)
    (hs : (I.fold h)° ≫ I.fold h ≤ 𝟙 B) (ks : (I.fold k)° ≫ I.fold k ≤ 𝟙 C)
    (he : 𝟙 A ≤ I.fold h ≫ (I.fold h)°) (ke : 𝟙 A ≤ I.fold k ≫ (I.fold k)°) :
    rpair (I.fold h) (I.fold k) = I.fold (rpair (R.map Rel.π₁ ≫ h) (R.map Rel.π₂ ≫ k)) :=
  calc rpair (I.fold h) (I.fold k) = I.fold (rpair (R.map Rel.π₁ ≫ h) (R.map Rel.π₂ ≫ k)) :=
        I.fold_mutual (R.map Rel.π₁ ≫ h) (R.map Rel.π₂ ≫ k) hs ks (I.fold_split_fst h k ke) (I.fold_split_snd h k he)

/-- The side condition of type functor fusion (2.14) (aop p.27): `n α' ⦇h⦈ = F(⦇h⦈) n h`; cancellation at `J`, then the
    naturality of `n`. -/
theorem fold_comp_fold_nat_cond {G : Relator} {A' : Type} (J : InitialAlgebra G.toMonoRelator A')
    (n : R.NatTrans G) (h : _root_.Rel (G.F B) B) :
    (n.app A' ≫ graph J.alpha) ≫ J.fold h = R.map (J.fold h) ≫ n.app B ≫ h :=
  calc (n.app A' ≫ graph J.alpha) ≫ J.fold h = n.app A' ≫ G.map (J.fold h) ≫ h := by rel_step [] (J.fold_cancel h)
    _ = R.map (J.fold h) ≫ n.app B ≫ h := by rel_step [] (n.naturality (J.fold h))

/-- **Type functor fusion (2.14)** (B&dM p.51, companion (2.7c) p.13): `T(f) ⦇h⦈ = ⦇F(f,𝟙) h⦈` with `T(f) = ⦇F(f,𝟙) α'⦈`;
    `n X = F(f,𝟙)` at the recursive position `X` is natural there (`F(S,𝟙) n = n G(S,𝟙)`, the bifunctor's interchange),
    so fusion's side condition is cancellation at `J`, then that naturality. -/
theorem fold_comp_fold_nat {G : Relator} {A' : Type} (J : InitialAlgebra G.toMonoRelator A')
    (n : R.NatTrans G) (h : _root_.Rel (G.F B) B) : I.fold (n.app A' ≫ graph J.alpha) ≫ J.fold h = I.fold (n.app B ≫ h) :=
  calc I.fold (n.app A' ≫ graph J.alpha) ≫ J.fold h = I.fold (n.app B ≫ h) :=
        I.fold_fusion (n.app A' ≫ graph J.alpha) (n.app B ≫ h) (J.fold h) (fold_comp_fold_nat_cond J n h)

section
open PowerAllegory
/-- The cancellation of (5.12) (B&dM p.121, cata-map-calc): `α Λ⦇h⦈ = F(Λ⦇h⦈) Λ(F(∋) h)`: absorption of the map `α`,
    cancellation `α ⦇h⦈ = F(⦇h⦈) h`, `⦇h⦈ = Λ⦇h⦈ ∋`, `F` keeping composition, absorption of the map `F(Λ⦇h⦈)`. -/
theorem lam_fold_cancel (h : _root_.Rel (R.F B) B) :
    graph I.alpha ≫ lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h) = R.map (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h)) ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ h) :=
  calc graph I.alpha ≫ lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h)
      = lam (C := RelObj) (X := RelObj.of (R.F A)) (Y := RelObj.of B) (graph I.alpha ≫ I.fold h) := by
        rel_step [] (comp_Λ_of_map (C := RelObj) (W := RelObj.of (R.F A)) (X := RelObj.of A) (Y := RelObj.of B)
          (Rel.graph_entire I.alpha) (Rel.graph_simple I.alpha) (I.fold h))
    _ = lam (C := RelObj) (X := RelObj.of (R.F A)) (Y := RelObj.of B) (R.map (I.fold h) ≫ h) := by
        rel_step [] (I.fold_cancel h)
    _ = lam (C := RelObj) (X := RelObj.of (R.F A)) (Y := RelObj.of B) (R.map (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h) ≫ mem (C := RelObj) (RelObj.of B)) ≫ h) := by
        rel_step [] (Λ_eps_eq (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h))
    _ = lam (C := RelObj) (X := RelObj.of (R.F A)) (Y := RelObj.of B) (R.map (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h)) ≫ R.map (mem (C := RelObj) (RelObj.of B)) ≫ h) := by
        rel_step [] (R.map_comp (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h)) (mem (C := RelObj) (RelObj.of B)))
    _ = R.map (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h)) ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ h) := by
        rel_step [] (comp_Λ_of_map (C := RelObj) (W := RelObj.of (R.F A)) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B)
          (R.map_entire (lam_entire (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h)))
          (R.map_simple (lam_simple (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h))) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ h))

/-- **(5.12)** (B&dM p.121, cata-map-calc): `Λ⦇h⦈ = ⦇Λ(F(∋) h)⦈`, by the universal property of the fold at
    `lam_fold_cancel`. -/
theorem lam_fold (h : _root_.Rel (R.F B) B) :
    (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h) : RelObj.of A ⟶ P (C := RelObj) (RelObj.of B)) = I.fold (B := RelObj.carrier (P (C := RelObj) (RelObj.of B))) (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ h)) :=
  calc (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold h) : RelObj.of A ⟶ P (C := RelObj) (RelObj.of B))
    _ = I.fold (B := RelObj.carrier (P (C := RelObj) (RelObj.of B))) (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ h)) := by rel_step [] (I.fold_unique (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ h)) (I.lam_fold_cancel h))

end

/-- The step of lax fusion (B&dM (6.5), p.150): `⦇h'⦈ / T` is a prefixed point of `⦇h⦈`'s step, read through `· T ⊣ · / T`:
    the premise, `F` keeping composition, the counit, `⦇h'⦈` a fixed point. -/
theorem fold_comp_le_step {B' : Type} (h : _root_.Rel (R.F B) B) (h' : _root_.Rel (R.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T ≤ R.map T ≫ h') :
    hyloStep R.toMonoRelator (graph I.alpha)° h (I.fold h' / T) ≫ T ≤ I.fold h' :=
  calc hyloStep R.toMonoRelator (graph I.alpha)° h (I.fold h' / T) ≫ T
        = (graph I.alpha)° ≫ R.map (I.fold h' / T) ≫ h ≫ T := by rel_step [hyloStep] rfl
    _ ≤ (graph I.alpha)° ≫ R.map (I.fold h' / T) ≫ R.map T ≫ h' := by rel_step [] hT
    _ = (graph I.alpha)° ≫ R.map ((I.fold h' / T) ≫ T) ≫ h' := by rel_step [] (R.map_comp (I.fold h' / T) T)
    _ ≤ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h' := by
        rel_step [] (R.map_mono (GaloisConnection.l_u_le (galois_rdiv T) (I.fold h')))
    _ = I.fold h' := by rel_step [hyloStep] (mu_fix (hyloStep_mono R.toMonoRelator (graph I.alpha)° h'))

/-- Lax fusion below the fold (B&dM (6.5), p.150): `h T ≤ F(T) h' ⟹ ⦇h⦈ T ≤ ⦇h'⦈`; `⦇h'⦈ / T` is a prefixed point. -/
theorem fold_comp_le {B' : Type} (h : _root_.Rel (R.F B) B) (h' : _root_.Rel (R.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T ≤ R.map T ≫ h') : I.fold h ≫ T ≤ I.fold h' :=
  calc I.fold h ≫ T ≤ (I.fold h' / T) ≫ T := by
        rel_step [fold] (mu_le (GaloisConnection.le_u (galois_rdiv T) (I.fold_comp_le_step h h' T hT)))
    _ ≤ I.fold h' := GaloisConnection.l_u_le (galois_rdiv T) (I.fold h')

/-- A prefixed point of `α` (companion (6.2) p.146) is one of the fold's step: `F(X) h ≤ α X ⟹ α° F(X) h ≤ X`,
    `α` being simple. -/
theorem fold_le_step (h : _root_.Rel (R.F B) B) (X : _root_.Rel A B) (hX : R.map X ≫ h ≤ graph I.alpha ≫ X) :
    hyloStep R.toMonoRelator (graph I.alpha)° h X ≤ X :=
  calc hyloStep R.toMonoRelator (graph I.alpha)° h X = (graph I.alpha)° ≫ R.map X ≫ h := by rel_step [hyloStep] rfl
    _ ≤ (graph I.alpha)° ≫ graph I.alpha ≫ X := by rel_step [] hX
    _ ≤ X := by rel_step [] (Rel.graph_simple I.alpha)

/-- The fold is the least prefixed point (B&dM (6.2) read through `α`, companion (6.2) p.146): `F(X) h ⊑ α X ⟹
    ⦇h⦈ ⊑ X`, since `α° α ⊑ 𝟙` (`α` a graph). -/
theorem fold_le (h : _root_.Rel (R.F B) B) (X : _root_.Rel A B) (hX : R.map X ≫ h ≤ graph I.alpha ≫ X) :
    I.fold h ≤ X :=
  calc I.fold h ≤ X := by rel_step [fold] (mu_le (I.fold_le_step h X hX))

/-- The step of the restricted fold: `D \ ⦇h'⦈` is a prefixed point of `⦇h⦈`'s step, read through `D · ⊣ D \ ·`: the
    parts of a `D`-value are `D`-values (`hD`), `F` keeping composition, the counit, `h` below `h'` on what
    `D α° F⦇h'⦈` reaches (`hh`), `⦇h'⦈` a fixed point. -/
theorem fold_corefl_le_step (D : _root_.Rel A A) (h h' : _root_.Rel (R.F B) B)
    (hD : D ≫ (graph I.alpha)° ≤ D ≫ (graph I.alpha)° ≫ R.map D)
    (hh : D ≫ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h ≤ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h') :
    D ≫ hyloStep R.toMonoRelator (graph I.alpha)° h (D \ I.fold h') ≤ I.fold h' :=
  calc D ≫ hyloStep R.toMonoRelator (graph I.alpha)° h (D \ I.fold h')
        = D ≫ (graph I.alpha)° ≫ R.map (D \ I.fold h') ≫ h := by rel_step [hyloStep] rfl
    _ ≤ D ≫ (graph I.alpha)° ≫ R.map D ≫ R.map (D \ I.fold h') ≫ h := by rel_step [] hD
    _ = D ≫ (graph I.alpha)° ≫ R.map (D ≫ (D \ I.fold h')) ≫ h := by rel_step [] (R.map_comp D (D \ I.fold h'))
    _ ≤ D ≫ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h := by
        rel_step [] (R.map_mono (GaloisConnection.l_u_le (galois_ldiv D) (I.fold h')))
    _ ≤ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h' := hh
    _ = I.fold h' := by rel_step [hyloStep] (mu_fix (hyloStep_mono R.toMonoRelator (graph I.alpha)° h'))

/-- **A fold restricted to an invariant** (B&dM (6.2), the fold the least prefixed point): on the inputs of an
    `α°`-closed `D` (`D α° ≤ D α° F(D)`, the parts of a `D`-value are `D`-values) the fold may use a step `h'` that
    `h` is below only where `D α° F⦇h'⦈` reaches: `D ⦇h⦈ ≤ ⦇h'⦈`. At `D = 𝟙` it is the fold's monotonicity. -/
theorem fold_corefl_le (D : _root_.Rel A A) (h h' : _root_.Rel (R.F B) B)
    (hD : D ≫ (graph I.alpha)° ≤ D ≫ (graph I.alpha)° ≫ R.map D)
    (hh : D ≫ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h ≤ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h') :
    D ≫ I.fold h ≤ I.fold h' :=
  calc D ≫ I.fold h ≤ D ≫ (D \ I.fold h') := by
        rel_step [fold] (mu_le (GaloisConnection.le_u (galois_ldiv D) (I.fold_corefl_le_step D h h' hD hh)))
    _ ≤ I.fold h' := GaloisConnection.l_u_le (galois_ldiv D) (I.fold h')

/-- The step of the hylomorphism bound (B&dM Theorem 6.2 step B, p.142; freyd `hylo_le_of_prefixed_chain`): `⦇S⦈° \ X` is a prefixed point of `⦇T⦈`'s step, read through
    `⦇S⦈° · ⊣ ⦇S⦈° \ ·`: cancellation `α ⦇S⦈ = F(⦇S⦈) S`, `F` keeping converse and composition, the counit, the premise. -/
theorem recip_fold_comp_fold_step {B' : Type} (S : _root_.Rel (R.F B) B) (T : _root_.Rel (R.F B') B') (X : _root_.Rel B B')
    (hX : S° ≫ R.map X ≫ T ≤ X) :
    (I.fold S)° ≫ hyloStep R.toMonoRelator (graph I.alpha)° T ((I.fold S)° \ X) ≤ X :=
  calc (I.fold S)° ≫ hyloStep R.toMonoRelator (graph I.alpha)° T ((I.fold S)° \ X)
        = (graph I.alpha ≫ I.fold S)° ≫ R.map ((I.fold S)° \ X) ≫ T := by rel_step [hyloStep] rfl
    _ = (R.map (I.fold S) ≫ S)° ≫ R.map ((I.fold S)° \ X) ≫ T := by rel_step [] (I.fold_cancel S)
    _ = S° ≫ R.map (I.fold S)° ≫ R.map ((I.fold S)° \ X) ≫ T := by rel_step [] (R.map_recip (I.fold S))
    _ = S° ≫ R.map ((I.fold S)° ≫ ((I.fold S)° \ X)) ≫ T := by rel_step [] (R.map_comp (I.fold S)° ((I.fold S)° \ X))
    _ ≤ S° ≫ R.map X ≫ T := by rel_step [] (R.map_mono (GaloisConnection.l_u_le (galois_ldiv (I.fold S)°) X))
    _ ≤ X := hX

/-- The hylomorphism bound (B&dM §6.3, `⦇S⦈° ⦇T⦈ = μX. S° F(X) T`, its `≤` half): a prefixed point `S° F(X) T ≤ X` bounds
    `⦇S⦈° ⦇T⦈`; `⦇S⦈° \ X` is a prefixed point of `⦇T⦈`'s step, as `⦇S⦈° α° = S° F(⦇S⦈°)`. -/
theorem recip_fold_comp_fold_le {B' : Type} (S : _root_.Rel (R.F B) B) (T : _root_.Rel (R.F B') B') (X : _root_.Rel B B')
    (hX : S° ≫ R.map X ≫ T ≤ X) : (I.fold S)° ≫ I.fold T ≤ X :=
  calc (I.fold S)° ≫ I.fold T ≤ (I.fold S)° ≫ ((I.fold S)° \ X) := by
        rel_step [fold] (mu_le (GaloisConnection.le_u (galois_ldiv (I.fold S)°) (I.recip_fold_comp_fold_step S T X hX)))
    _ ≤ X := GaloisConnection.l_u_le (galois_ldiv (I.fold S)°) X

/-- Lambek's lemma (B&dM p.151), the right inverse: `α ⦇F(α)⦈ = F(⦇F(α)⦈ α) = F(⦇α⦈) = 𝟙`; cancellation, `F` keeping
    composition, fusion with `T = α`, reflection. -/
theorem alpha_comp_fold_map : graph I.alpha ≫ I.fold (R.map (graph I.alpha)) = 𝟙 (R.F A) :=
  calc graph I.alpha ≫ I.fold (R.map (graph I.alpha))
        = R.map (I.fold (R.map (graph I.alpha))) ≫ R.map (graph I.alpha) := I.fold_cancel (R.map (graph I.alpha))
    _ = R.map (I.fold (R.map (graph I.alpha)) ≫ graph I.alpha) := by
        rel_step [] (R.map_comp (I.fold (R.map (graph I.alpha))) (graph I.alpha))
    _ = R.map (I.fold (graph I.alpha)) := by
        rel_step [] (I.fold_fusion (R.map (graph I.alpha)) (graph I.alpha) (graph I.alpha) rfl)
    _ = R.map (𝟙 A) := by rel_step [] I.fold_alpha
    _ = 𝟙 (R.F A) := R.map_id A

/-- Lambek's lemma, its injective half: `α α° ≤ 𝟙`, since `α ⦇F(α)⦈ = F(⦇F(α)⦈ α) = F(⦇α⦈) = 𝟙` and `α° ≤ ⦇F(α)⦈`. -/
theorem alpha_comp_recip_le : graph I.alpha ≫ (graph I.alpha)° ≤ 𝟙 (R.F A) :=
  calc graph I.alpha ≫ (graph I.alpha)° ≤ graph I.alpha ≫ (graph I.alpha)° ≫ graph I.alpha ≫ I.fold (R.map (graph I.alpha)) := by
        rel_step [] (ge_of_eq I.alpha_comp_fold_map)
    _ ≤ graph I.alpha ≫ I.fold (R.map (graph I.alpha)) := by
        rel_step [] (comp_mono (Rel.graph_simple I.alpha) (le_refl (I.fold (R.map (graph I.alpha)))))
    _ = 𝟙 (R.F A) := I.alpha_comp_fold_map

/-- The hylomorphism's fixed point (B&dM §6.3, Theorem 6.2, p.142; freyd `hylo_fixed`): `⦇S⦈° ⦇T⦈ = S° F(⦇S⦈° ⦇T⦈) T`,
    the `=` partner of `recip_fold_comp_fold_le`: unfold both folds, `F` keeps converse, `α α° = 𝟙` (Lambek's
    `alpha_comp_recip_le`, `α` entire), `F` keeps composition. -/
theorem recip_fold_comp_fold {B' : Type} (S : _root_.Rel (R.F B) B) (T : _root_.Rel (R.F B') B') :
    (I.fold S)° ≫ I.fold T = S° ≫ R.map ((I.fold S)° ≫ I.fold T) ≫ T :=
  calc (I.fold S)° ≫ I.fold T
      = (hyloStep R.toMonoRelator (graph I.alpha)° S (I.fold S))° ≫ I.fold T := by
        rel_step [] (mu_fix (hyloStep_mono R.toMonoRelator (graph I.alpha)° S))
    _ = (hyloStep R.toMonoRelator (graph I.alpha)° S (I.fold S))° ≫ hyloStep R.toMonoRelator (graph I.alpha)° T (I.fold T) := by
        rel_step [] (mu_fix (hyloStep_mono R.toMonoRelator (graph I.alpha)° T))
    _ = S° ≫ R.map (I.fold S)° ≫ (graph I.alpha ≫ (graph I.alpha)°) ≫ R.map (I.fold T) ≫ T := by
        rel_step [hyloStep] (R.map_recip (I.fold S))
    _ = S° ≫ R.map (I.fold S)° ≫ R.map (I.fold T) ≫ T := by
        rel_step [] (le_antisymm I.alpha_comp_recip_le (Rel.graph_entire I.alpha))
    _ = S° ≫ R.map ((I.fold S)° ≫ I.fold T) ≫ T := by rel_step [] (R.map_comp (I.fold S)° (I.fold T))

/-- **B&dM p.148**, "the central result", its computation: with `V = ⊤ \ Z`, `(⊤ α° F(V) α) α° ∋ ≤ Z`: `α α° ≤ 𝟙`
    (`alpha_comp_recip_le`), `∋` lax natural, `⊤ α° ∋ ≤ ⊤`, then the counit of `(⊤ ·) ⊣ (⊤ \ ·)`. -/
theorem alpha_member_test (N : Membership R) {W : RelObj} (Z : W ⟶ RelObj.of A) :
    ((⊤ : W ⟶ RelObj.of A) ≫ hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z)) ≫ (graph I.alpha)° ≫ N.mem A ≤ Z :=
  calc ((⊤ : W ⟶ RelObj.of A) ≫ hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z)) ≫ (graph I.alpha)° ≫ N.mem A
      = (⊤ : W ⟶ RelObj.of A) ≫ (graph I.alpha)° ≫ R.map ((⊤ : W ⟶ RelObj.of A) \ Z) ≫ (graph I.alpha ≫ (graph I.alpha)°) ≫ N.mem A := by rel_step [hyloStep] rfl
    _ ≤ (⊤ : W ⟶ RelObj.of A) ≫ (graph I.alpha)° ≫ R.map ((⊤ : W ⟶ RelObj.of A) \ Z) ≫ 𝟙 (R.F A) ≫ N.mem A := by rel_step [] I.alpha_comp_recip_le
    _ = (⊤ : W ⟶ RelObj.of A) ≫ (graph I.alpha)° ≫ R.map ((⊤ : W ⟶ RelObj.of A) \ Z) ≫ N.mem A := by rel_step [] rfl
    _ ≤ (⊤ : W ⟶ RelObj.of A) ≫ (graph I.alpha)° ≫ N.mem A ≫ ((⊤ : W ⟶ RelObj.of A) \ Z) := by
        rel_step [] (N.lax (A := A) (B := A))
    _ = ((⊤ : W ⟶ RelObj.of A) ≫ (graph I.alpha)° ≫ N.mem A) ≫ ((⊤ : W ⟶ RelObj.of A) \ Z) := by rel_step [] rfl
    _ ≤ (⊤ : W ⟶ RelObj.of A) ≫ ((⊤ : W ⟶ RelObj.of A) \ Z) := by
        rel_step [] (le_top (α := W ⟶ RelObj.of A) (a := ⊤ ≫ (graph I.alpha)° ≫ N.mem A))
    _ ≤ Z := GaloisConnection.l_u_le (galois_ldiv _) Z

/-- **B&dM p.148**, "the central result", the test of `α° ∋` read at `V = ⊤ \ Z`: `Z / (α° ∋) ≤ Z` gives
    `⊤ α° F(V) α ≤ Z`: the unit of `(· α° ∋) ⊣ (· / α° ∋)`, `alpha_member_test`, then `hZ`. -/
theorem alpha_member_le (N : Membership R) {W : RelObj} {Z : W ⟶ RelObj.of A} (hZ : Z / ((graph I.alpha)° ≫ N.mem A) ≤ Z) :
    (⊤ : W ⟶ RelObj.of A) ≫ hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z) ≤ Z :=
  calc (⊤ : W ⟶ RelObj.of A) ≫ hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z) ≤ (((⊤ : W ⟶ RelObj.of A) ≫ hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z)) ≫ (graph I.alpha)° ≫ N.mem A) / ((graph I.alpha)° ≫ N.mem A) :=
        GaloisConnection.le_u_l (galois_rdiv _) _
    _ ≤ Z / ((graph I.alpha)° ≫ N.mem A) := by
        rel_step [] (DivisionAllegory.rdiv_mono (C := RelObj) ((graph I.alpha)° ≫ N.mem A) (I.alpha_member_test N Z))
    _ ≤ Z := hZ

/-- **B&dM p.148**, "the central result", its prefixed point: `Z / (α° ∋) ≤ Z` makes `V = ⊤ \ Z` a prefixed point of
    `X ↦ α° F(X) α`: the unit of `(⊤ ·) ⊣ (⊤ \ ·)`, then `alpha_member_le` under `⊤ \ ·`. -/
theorem alpha_member_prefixed (N : Membership R) {W : RelObj} {Z : W ⟶ RelObj.of A} (hZ : Z / ((graph I.alpha)° ≫ N.mem A) ≤ Z) :
    hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z) ≤ ((⊤ : W ⟶ RelObj.of A) \ Z) :=
  calc hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z) ≤ (⊤ : W ⟶ RelObj.of A) \ ((⊤ : W ⟶ RelObj.of A) ≫ hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) ((⊤ : W ⟶ RelObj.of A) \ Z)) := GaloisConnection.le_u_l (galois_ldiv _) _
    _ ≤ ((⊤ : W ⟶ RelObj.of A) \ Z) := by
        rel_step [] (DivisionAllegory.ldiv_mono (C := RelObj) (Y := RelObj.of A) ⊤ (I.alpha_member_le N hZ))

/-- **B&dM p.148**, "the central result": `α° ∋` is inductive, `Inductive (α° ∋)` unfolded. Given `Z / (α° ∋) ≤ Z`,
    `V = ⊤ \ Z` is a prefixed point of `X ↦ α° F(X) α` (`alpha_member_prefixed`), so `𝟙 = ⦇α⦈ ≤ V` and `⊤ ≤ ⊤ V ≤ Z`. -/
theorem alpha_member_inductive (N : Membership R) {W : RelObj} (Z : W ⟶ RelObj.of A) (hZ : Z / ((graph I.alpha)° ≫ N.mem A) ≤ Z) :
    ⊤ ≤ Z :=
  calc (⊤ : W ⟶ RelObj.of A) = (⊤ : W ⟶ RelObj.of A) ≫ 𝟙 A := by rel_step [] rfl
    _ = (⊤ : W ⟶ RelObj.of A) ≫ I.fold (graph I.alpha) := by rel_step [] I.fold_alpha
    _ ≤ (⊤ : W ⟶ RelObj.of A) ≫ ((⊤ : W ⟶ RelObj.of A) \ Z) := by rel_step [] (mu_le (I.alpha_member_prefixed N hZ))
    _ ≤ Z := GaloisConnection.l_u_le (galois_ldiv _) Z

/-- **The fold of a simple algebra is simple** (B&dM Corollary 6.2's simple half at `g = α°`, p.149):
    `S° S ≤ 𝟙 ⟹ ⦇S⦈° ⦇S⦈ ≤ 𝟙`; `α° ∋` is inductive (`alpha_member_inductive`) and `α°` simple (`alpha_comp_recip_le`). -/
theorem fold_simple (N : Membership R) {S : _root_.Rel (R.F B) B} (hS : S° ≫ S ≤ 𝟙 B) :
    (I.fold S)° ≫ I.fold S ≤ 𝟙 B :=
  calc (I.fold S)° ≫ I.fold S
    _ ≤ 𝟙 B := by
        rel_step [] (cor62_simple_sol N (I.alpha_member_inductive N) I.alpha_comp_recip_le hS (X := I.fold S)
          (by rel_step [] (mu_fix (hyloStep_mono R.toMonoRelator (graph I.alpha)° S))))

variable {B : Type} {h : _root_.Rel (R.F B) B} {f : _root_.Rel B A}

/-- The step of Corollary 6.3 (B&dM p.149): `⦇h⦈°` is a prefixed point of `X ↦ h° F(X) α`, the converse of `⦇h⦈`'s
    fixed point: `F` keeping converse, then `α° F(⦇h⦈) h = ⦇h⦈`. -/
theorem cor63_step (h : _root_.Rel (R.F B) B) :
    hyloStep R.toMonoRelator h° (graph I.alpha) (I.fold h)° ≤ (I.fold h)° :=
  calc hyloStep R.toMonoRelator h° (graph I.alpha) (I.fold h)° = h° ≫ R.map (I.fold h)° ≫ graph I.alpha := by
        rel_step [hyloStep] rfl
    _ = ((graph I.alpha)° ≫ R.map (I.fold h) ≫ h)° := by rel_step [] (R.map_recip (I.fold h))
    _ ≤ (I.fold h)° := by rel_step [hyloStep] (le_of_eq (mu_fix (hyloStep_mono R.toMonoRelator (graph I.alpha)° h)))

/-- Corollary 6.3 (B&dM p.149): if `h° ∋` is inductive and `h` is surjective, so is `⦇h⦈`: `⦇h⦈°` solves
    `X = h° F(X) α`, which is entire by `thm63_entire`. -/
theorem cor63 (N : Membership R) (hind : DivisionAllegory.Inductive (C := RelObj) (X := RelObj.of B) (h° ≫ N.mem B))
    (hR : 𝟙 B ≤ h° ≫ h) : 𝟙 B ≤ (I.fold h)° ≫ I.fold h :=
  calc 𝟙 B ≤ (I.fold h)° ≫ (I.fold h)°° :=
        thm63_entire N h° hind (R := graph I.alpha) hR (Rel.graph_entire I.alpha) (I.cor63_step h)
    _ = (I.fold h)° ≫ I.fold h := by rel_step [] (flip_flip (I.fold h))

/-- `⦇h⦈ f ≤ 𝟙` when `h f ≤ F(f) α`: `fold_comp_le` against `⦇α⦈ = 𝟙`. -/
theorem fold_comp_le_id (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) : I.fold h ≫ f ≤ 𝟙 A :=
  calc I.fold h ≫ f ≤ I.fold (graph I.alpha) := I.fold_comp_le h (graph I.alpha) f hcomm
    _ = 𝟙 A := I.fold_alpha

/-- Theorem 6.4, its forward half (B&dM p.150): `h f ≤ F(f) α` and `f` entire give `⦇h⦈ ≤ f°`. -/
theorem thm64_forward (hE : 𝟙 B ≤ f ≫ f°) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) : I.fold h ≤ f° :=
  calc I.fold h ≤ I.fold h ≫ f ≫ f° := by rel_step [] hE
    _ ≤ f° := by rel_step [] (I.fold_comp_le_id hcomm)

/-- Theorem 6.4, its backward half (B&dM p.150): `⦇h⦈` surjective and `⦇h⦈ f ≤ 𝟙` give `f° ≤ ⦇h⦈`. -/
theorem thm64_backward (hsur : 𝟙 B ≤ (I.fold h)° ≫ I.fold h) (hcancel : I.fold h ≫ f ≤ 𝟙 A) : f° ≤ I.fold h :=
  calc f° ≤ f° ≫ (I.fold h)° ≫ I.fold h := by rel_step [] hsur
    _ ≤ I.fold h := by rel_step [] hcancel

/-- Theorem 6.4, the shunting step (B&dM p.150): `h f ≤ F(f) α` with `f` entire gives `h° ≤ f α° F(f°)`. -/
theorem thm64_recip_le (hE : 𝟙 B ≤ f ≫ f°) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) :
    h° ≤ f ≫ (graph I.alpha)° ≫ R.map f° :=
  calc h° ≤ f ≫ f° ≫ h° := by rel_step [] hE
    _ ≤ f ≫ (graph I.alpha)° ≫ (R.map f)° := by rel_step [] hcomm
    _ = f ≫ (graph I.alpha)° ≫ R.map f° := by rel_step [] (R.map_recip f)

/-- The claim of Theorem 6.4 (B&dM p.150): `h° ∋ ≤ f (α° ∋) f°`, by `thm64_recip_le` and `∋` lax natural. -/
theorem thm64_claim (N : Membership R) (hE : 𝟙 B ≤ f ≫ f°) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) :
    h° ≫ N.mem B ≤ f ≫ ((graph I.alpha)° ≫ N.mem A) ≫ f° :=
  calc h° ≫ N.mem B ≤ (f ≫ (graph I.alpha)° ≫ R.map f°) ≫ N.mem B := by rel_step [] (I.thm64_recip_le hE hcomm)
    _ ≤ f ≫ ((graph I.alpha)° ≫ N.mem A) ≫ f° := by rel_step [] (N.lax f°)

/-- **Theorem 6.4** (B&dM p.150): if `h` is surjective, `f` a map and `h f ≤ F(f) α`, then `f° = ⦇h⦈`. `h° ∋` is
    inductive below the conjugate of `α° ∋` (Ex 6.16, p.147), so `⦇h⦈` is surjective (Cor 6.3). -/
theorem thm64 (N : Membership R) (hE : 𝟙 B ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 A) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha)
    (hR : 𝟙 B ≤ h° ≫ h) : f° = I.fold h :=
  calc f° = f° ⊓ I.fold h := by
        rel_step [] (inf_of_le_left (I.thm64_backward (I.cor63 N (DivisionAllegory.inductive_of_le
          (DivisionAllegory.inductive_conjugate (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) hE hS
            (I.alpha_member_inductive N)) (I.thm64_claim N hE hcomm)) hR) (I.fold_comp_le_id hcomm)))
    _ = I.fold h := by rel_step [] (inf_of_le_right (I.thm64_forward hE hcomm))

end InitialAlgebra

/-! ### Thinning over a relator (B&dM §8.1, companion 08-thinning): `Λ`, `∋`, `est`, `thin` are the set model's
`PowerAllegory RelObj`, the relator `F` any `Relator` with an initial algebra. -/

namespace InitialAlgebra
section Thinning
open PowerAllegory DivisionAllegory
variable {R : Relator} {A B : Type} (I : InitialAlgebra R.toMonoRelator A)

/-- **thin-thm81-steps** (8.1.3a) (§8.1.3, p.84): the fusion premise of Theorem 8.1's first half, `thin(Q) ∋ ≤ ∋`, then
    `Λ(F(∋) S) ∋ = F(∋) S` (freyd `thinning_fusion`). -/
theorem thinning_fusion (S : _root_.Rel (R.F B) B) (Q : _root_.Rel B B) :
    (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) ≫ mem (C := RelObj) (RelObj.of B) ≤ R.map (mem (C := RelObj) (RelObj.of B)) ≫ S :=
  calc (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) ≫ mem (C := RelObj) (RelObj.of B) ≤ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ mem (C := RelObj) (RelObj.of B) := by rel_step [] (thin_comp_le (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q)
    _ = R.map (mem (C := RelObj) (RelObj.of B)) ≫ S := by
        rel_step [] (Λ_eps_eq (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S))

/-- **thin-thm81-steps** (8.1.3b) (§8.1.3, p.84): `Q° ∋°` is a prefixed point of the hylomorphism bound: `F` keeping
    composition and converse, `S` monotonic on `Q` conversed, `(F(∋) S)° Λ(F(∋) S) ≤ ∋°`, `∋° thin(Q) ≤ Q° ∋°`, `Q`
    transitive (freyd `thinning_prefixed`). -/
theorem thinning_prefixed (S : _root_.Rel (R.F B) B) (Q : _root_.Rel B B) (hQ : Q ≫ Q ≤ Q) (hS : R.map Q ≫ S ≤ S ≫ Q) :
    S° ≫ R.map (Q° ≫ (mem (C := RelObj) (RelObj.of B))°) ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q ≤ Q° ≫ (mem (C := RelObj) (RelObj.of B))° :=
  calc S° ≫ R.map (Q° ≫ (mem (C := RelObj) (RelObj.of B))°) ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q
      = S° ≫ R.map Q° ≫ R.map (mem (C := RelObj) (RelObj.of B))° ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q := by rel_step [] (R.map_comp Q° (mem (C := RelObj) (RelObj.of B))°)
    _ = S° ≫ (R.map Q)° ≫ R.map (mem (C := RelObj) (RelObj.of B))° ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q := by rel_step [] (R.map_recip Q)
    _ = (R.map Q ≫ S)° ≫ (R.map (mem (C := RelObj) (RelObj.of B)))° ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q := by rel_step [] (R.map_recip (mem (C := RelObj) (RelObj.of B)))
    _ ≤ (S ≫ Q)° ≫ (R.map (mem (C := RelObj) (RelObj.of B)))° ≫ lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q := by rel_step [] hS
    _ ≤ Q° ≫ (mem (C := RelObj) (RelObj.of B))° ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q := by
        rel_step [] (recip_comp_le_recip (C := RelObj)
          (lam_le_recip_rdiv (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S)))
    _ ≤ Q° ≫ Q° ≫ (mem (C := RelObj) (RelObj.of B))° := by rel_step [] (recip_comp_thin_le (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q)
    _ ≤ Q° ≫ (mem (C := RelObj) (RelObj.of B))° := by rel_step [] (recip_mono hQ)

/-- **thin-thm81-steps**, **Theorem 8.1** (§8.1.3, p.84): `Q` transitive and `S` preserving it (`F(Q) S ≤ S Q`) give
    `⦇Λ(F(∋) S) thin(Q)⦈ ≤ Λ⦇S⦈ thin(Q)`, by thin-up (`le_lam_comp_thin`): `⦇..⦈ ∋ ≤ ⦇S⦈` by lax fusion at
    `thinning_fusion` (8.1.3a), `⦇S⦈° ⦇..⦈ ≤ Q° ∋°` by the hylomorphism bound at `thinning_prefixed` (8.1.3b). -/
theorem thinning (S : _root_.Rel (R.F B) B) (Q : _root_.Rel B B) (hQ : Q ≫ Q ≤ Q) (hS : R.map Q ≫ S ≤ S ≫ Q) :
    I.fold (B := RelObj.carrier (P (C := RelObj) (RelObj.of B))) (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) ≤ lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q :=
  calc I.fold (B := RelObj.carrier (P (C := RelObj) (RelObj.of B))) (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q)
    _ ≤ lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q := by
        rel_step [] (le_lam_comp_thin (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B)
          (I.fold_comp_le (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) S (mem (C := RelObj) (RelObj.of B)) (thinning_fusion S Q))
          (I.recip_fold_comp_fold_le S (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) (Q° ≫ (mem (C := RelObj) (RelObj.of B))°) (thinning_prefixed S Q hQ hS)))

/-- **thin-cor**, **Corollary 8.1** (§8.1.3, p.85): with `𝟙 ≤ Q ≤ R` and `R` transitive, the thinned fold followed by
    `est(R)` is below `Λ⦇S⦈ est(R)`: Theorem 8.1, then thin-intro `thin(Q) est(R) = est(R)`. -/
theorem thinning_est (S : _root_.Rel (R.F B) B) {Q T : _root_.Rel B B} (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQT : Q ≤ T)
    (hT : T ≫ T ≤ T) (hS : R.map Q ≫ S ≤ S ≫ Q) :
    I.fold (B := RelObj.carrier (P (C := RelObj) (RelObj.of B))) (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) ≫ est (C := RelObj) (Y := RelObj.of B) T ≤
      lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold S) ≫ est (C := RelObj) (Y := RelObj.of B) T :=
  calc I.fold (B := RelObj.carrier (P (C := RelObj) (RelObj.of B))) (lam (C := RelObj) (X := RelObj.of (R.F (RelObj.carrier (P (C := RelObj) (RelObj.of B))))) (Y := RelObj.of B) (R.map (mem (C := RelObj) (RelObj.of B)) ≫ S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) ≫ est (C := RelObj) (Y := RelObj.of B) T
      ≤ (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold S) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of B)) Q) ≫ est (C := RelObj) (Y := RelObj.of B) T := by rel_step [] (I.thinning S Q hQ hS)
    _ = lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (I.fold S) ≫ est (C := RelObj) (Y := RelObj.of B) T := by
        rel_step [] (est_eq_thin_comp_est (C := RelObj) (Y := RelObj.of B) hQ1 hQT hT)

end Thinning

section DynamicProgramming
open PowerAllegory DivisionAllegory
variable {R : Relator} {A B : Type} {T : _root_.Rel (R.F A) A} {h : _root_.Rel (R.F B) B} {H : _root_.Rel A B}
  {Q : _root_.Rel B B}
-- the book's symbols for the set model's memberships, `Λ(T°)`, `est(Q)` and `M = Λ(H) est(Q)`
local notation "∋ᶠ" => mem (C := RelObj) (RelObj.of (R.F A))
local notation "∋ᵇ" => mem (C := RelObj) (RelObj.of B)
local notation "Λᵀ" => lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of (R.F A)) T°
local notation "estᵠ" => est (C := RelObj) (Y := RelObj.of B) Q
local notation "𝕄" => (lam (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) H ≫ est (C := RelObj) (Y := RelObj.of B) Q)

/-- **dp-upper-head** (companion 09-dynamic, B&dM p.221), the head of (9.3) shared with its thinning form: for a fixed
    point `T° F(H) h = H` (**dp-h-fixed**, `mu_fix`) and reflexive `Q`, `H° Λ(T°) Y P(X) est(Q) ≤
    h° F(H°) ∋° Y (∋° \ X Q°)`: `∋° P(X) ≤ X ∋°` and `∋° est(Q) ≤ Q°`, then `H° = h° F(H°) T` and `T Λ(T°) ≤ ∋°`. -/
theorem dp_upper_head (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (X : _root_.Rel (R.F A) B)
    (Y : P (C := RelObj) (RelObj.of (R.F A)) ⟶ P (C := RelObj) (RelObj.of (R.F A))) :
    H° ≫ Λᵀ ≫ Y ≫ powerRel (∋ᶠ) (∋ᵇ) X ≫ estᵠ ≤
      h° ≫ R.map H° ≫ (∋ᶠ)° ≫ Y ≫ ((∋ᶠ)° \ X ≫ Q°) :=
  calc H° ≫ Λᵀ ≫ Y ≫ powerRel (∋ᶠ) (∋ᵇ) X ≫ estᵠ ≤ H° ≫ Λᵀ ≫ Y ≫ ((∋ᶠ)° \ X ≫ Q°) := by
        rel_step [] (GaloisConnection.le_u (DivisionAllegory.galois_ldiv (C := RelObj) (∋ᶠ)°)
          (recip_mem_comp_powerRel_comp_est_le (C := RelObj) (X := RelObj.of (R.F A)) (Y := RelObj.of B) hQ1 X))
    _ = h° ≫ (R.map H)° ≫ T ≫ Λᵀ ≫ Y ≫ ((∋ᶠ)° \ X ≫ Q°) := by rel_step [] hH
    _ = h° ≫ R.map H° ≫ T ≫ Λᵀ ≫ Y ≫ ((∋ᶠ)° \ X ≫ Q°) := by rel_step [] (R.map_recip H)
    _ ≤ h° ≫ R.map H° ≫ (∋ᶠ)° ≫ Y ≫ ((∋ᶠ)° \ X ≫ Q°) := by
        rel_step [] (recip_comp_le_recip (C := RelObj)
          (lam_le_recip_rdiv (C := RelObj) (X := RelObj.of A) (Y := RelObj.of (R.F A)) T°))

/-- **dp-upper-tail** (companion 09-dynamic, B&dM p.221), the tail of (9.3): for `M = Λ(H) est(Q)`, `h` simple and
    monotonic on the preorder `Q`, `h° F(H°) ∋° (∋° \ F(M) h Q°) ≤ Q°`: the division's counit, `H° Λ(H) est(Q) ≤ Q°`,
    then `h° F(Q°) h ≤ Q°` (`Relator.recip_conj_le_of_pres`) and transitivity. -/
theorem dp_upper_tail (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q) (hp : R.map Q ≫ h ≤ h ≫ Q) (hs : h° ≫ h ≤ @Eq B) :
    h° ≫ R.map H° ≫ (∋ᶠ)° ≫ ((∋ᶠ)° \ (R.map 𝕄 ≫ h) ≫ Q°) ≤ Q° :=
  calc h° ≫ R.map H° ≫ (∋ᶠ)° ≫ ((∋ᶠ)° \ (R.map 𝕄 ≫ h) ≫ Q°)
      ≤ h° ≫ R.map H° ≫ (R.map 𝕄 ≫ h) ≫ Q° := by
        rel_step [] (GaloisConnection.l_u_le (DivisionAllegory.galois_ldiv (C := RelObj) (∋ᶠ)°) ((R.map 𝕄 ≫ h) ≫ Q°))
    _ = h° ≫ R.map (H° ≫ 𝕄) ≫ h ≫ Q° := by rel_step [] (R.map_comp H° 𝕄)
    _ ≤ h° ≫ R.map Q° ≫ h ≫ Q° := by
        rel_step [] (R.map_mono (recip_comp_Λ_comp_est_le (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) hQ1 H))
    _ ≤ Q° ≫ Q° := by rel_step [] (R.recip_conj_le_of_pres hp hs)
    _ ≤ Q° := by rel_step [] (recip_mono hQ)

/-- **dp-laws-92**, **(9.2)** (companion 09-dynamic, B&dM p.220) with thinning: the thinned body at `M = Λ(H) est(Q)`
    stays inside `H`: `est(Q) ≤ ∋`, `P(R) ∋ ≤ ∋ R`, `thin(Q') ∋ ≤ ∋`, `Λ(T°) ∋ = T°`, `M ≤ H`, `T° F(H) h = H`. -/
theorem dp_thin_lower (hH : T° ≫ R.map H ≫ h = H) (Q' : _root_.Rel (R.F A) (R.F A)) :
    Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map 𝕄 ≫ h) ≫ estᵠ ≤ H :=
  calc Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map 𝕄 ≫ h) ≫ estᵠ ≤ Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map 𝕄 ≫ h) ≫ ∋ᵇ := by
        rel_step [] (est_le_mem (C := RelObj) (Y := RelObj.of B) Q)
    _ ≤ Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ ∋ᶠ ≫ R.map 𝕄 ≫ h := by
        rel_step [] (powerRel_comp_le_comp (C := RelObj) (m := ∋ᶠ) (n := ∋ᵇ) (R.map 𝕄 ≫ h))
    _ ≤ Λᵀ ≫ ∋ᶠ ≫ R.map 𝕄 ≫ h := by rel_step [] (thin_comp_le (C := RelObj) (∋ᶠ) Q')
    _ = T° ≫ R.map 𝕄 ≫ h := by rel_step [] (Λ_eps_eq (C := RelObj) (X := RelObj.of A) (Y := RelObj.of (R.F A)) T°)
    _ ≤ T° ≫ R.map H ≫ h := by
        rel_step [] (R.map_mono (Λ_comp_est_le (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) H Q))
    _ = H := by rel_step [] hH

/-- **dp-laws-93**, **(9.3)** (companion 09-dynamic, B&dM p.221) with thinning: `H°` then the thinned body at `M` is
    below `(Q ⊔ 𝟙)°`: **dp-upper-head** at `Y = thin(Q')`, `∋° thin(Q') ≤ Q'° ∋°`, the thinning condition (**dp-thin-cd**)
    conversed, **dp-upper-tail**, `Q` transitive. -/
theorem dp_thin_upper (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q)
    (hp : R.map Q ≫ h ≤ h ≫ Q) (hs : h° ≫ h ≤ @Eq B) {Q' : _root_.Rel (R.F A) (R.F A)}
    (hc : Q' ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q) :
    H° ≫ Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map 𝕄 ≫ h) ≫ estᵠ ≤ (Q ⊔ 𝟙 B)° :=
  calc H° ≫ Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map 𝕄 ≫ h) ≫ estᵠ ≤ h° ≫ R.map H° ≫ (∋ᶠ)° ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ ((∋ᶠ)° \ (R.map 𝕄 ≫ h) ≫ Q°) := by
        rel_step [] (dp_upper_head hH hQ1 (R.map 𝕄 ≫ h) (thin (C := RelObj) (∋ᶠ) Q'))
    _ ≤ h° ≫ R.map H° ≫ Q'° ≫ (∋ᶠ)° ≫ ((∋ᶠ)° \ (R.map 𝕄 ≫ h) ≫ Q°) := by rel_step [] (recip_comp_thin_le (C := RelObj) (∋ᶠ) Q')
    _ = (Q' ≫ R.map H ≫ h)° ≫ (∋ᶠ)° ≫ ((∋ᶠ)° \ (R.map 𝕄 ≫ h) ≫ Q°) := by rel_step [] (R.map_recip H)
    _ ≤ (R.map H ≫ h ≫ Q)° ≫ (∋ᶠ)° ≫ ((∋ᶠ)° \ (R.map 𝕄 ≫ h) ≫ Q°) := by rel_step [] hc
    _ = Q° ≫ h° ≫ R.map H° ≫ (∋ᶠ)° ≫ ((∋ᶠ)° \ (R.map 𝕄 ≫ h) ≫ Q°) := by rel_step [] (R.map_recip H)
    _ ≤ Q° ≫ Q° := by rel_step [] (dp_upper_tail (A := A) (H := H) hQ1 hQ hp hs)
    _ ≤ Q° := by rel_step [] (recip_mono hQ)
    _ ≤ (Q ⊔ 𝟙 B)° := by rel_step [] (le_sup_left (a := Q) (b := 𝟙 B))

/-- **dp-laws**' prefixed point (companion 09-dynamic, B&dM p.221): `M = Λ(H) est(Q)` is a prefixed point of the thinned
    body, by `est`'s universal property (`le_Λ_comp_est`, B&dM (7.6)) from (9.2) and (9.3). -/
theorem dp_thin_prefixed (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q)
    (hp : R.map Q ≫ h ≤ h ≫ Q) (hs : h° ≫ h ≤ @Eq B) {Q' : _root_.Rel (R.F A) (R.F A)}
    (hc : Q' ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q) :
    Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map 𝕄 ≫ h) ≫ estᵠ ≤ 𝕄 :=
  calc Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map 𝕄 ≫ h) ≫ estᵠ
    _ ≤ 𝕄 := by
        rel_step [] (le_Λ_comp_est (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) (dp_thin_lower hH Q')
          (dp_thin_upper hH hQ1 hQ hp hs hc))

/-- **dp-laws**, **Theorem 9.2** (companion 09-dynamic, B&dM p.221), thinning dynamic programming: for a fixed point
    `T° F(H) h = H`, `h` simple and monotonic on the preorder `Q`, and the thinning condition `Q' F(H) h ≤ F(H) h Q`
    (**dp-thin-cd**), `μX. Λ(T°) thin(Q') P(F(X) h) est(Q) ≤ Λ(H) est(Q)`: Knaster–Tarski at the prefixed point
    `M = Λ(H) est(Q)` (`dp_thin_prefixed`). -/
theorem dynamic_programming_thin (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q)
    (hp : R.map Q ≫ h ≤ h ≫ Q) (hs : h° ≫ h ≤ @Eq B) {Q' : _root_.Rel (R.F A) (R.F A)}
    (hc : Q' ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q) :
    mu (fun X => Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ) ≤ 𝕄 :=
  calc mu (fun X => Λᵀ ≫ thin (C := RelObj) (∋ᶠ) Q' ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ)
    _ ≤ 𝕄 := mu_le (dp_thin_prefixed hH hQ1 hQ hp hs hc)

/-- Exercise 9.1's body (companion 09-dynamic, B&dM p.220): the body of Theorem 9.1 is below the thinned one at
    `Q' = 𝟙`, as `𝟙 ≤ thin(𝟙)` (**thin-laws** row 5). -/
theorem dp_body_le_thin (X : _root_.Rel A B) :
    Λᵀ ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ ≤
      Λᵀ ≫ thin (C := RelObj) (∋ᶠ) (𝟙 (R.F A)) ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ :=
  calc Λᵀ ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ
    _ ≤ Λᵀ ≫ thin (C := RelObj) (∋ᶠ) (𝟙 (R.F A)) ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ := by
        rel_step [] (Rel.comp_mono (id_le_thin (C := RelObj) (∋ᶠ) (le_refl (𝟙 (R.F A))))
          (le_refl (powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ)))

/-- Exercise 9.1's thinning condition (companion 09-dynamic, B&dM p.220): at `Q' = 𝟙` it is `Q` reflexive. -/
theorem dp_thin_cond_id (hQ1 : 𝟙 B ≤ Q) : 𝟙 (R.F A) ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q :=
  calc 𝟙 (R.F A) ≫ R.map H ≫ h = R.map H ≫ h ≫ 𝟙 B := by rel_step [] rfl
    _ ≤ R.map H ≫ h ≫ Q := by rel_step [] hQ1

/-- **dp-thm**, **Theorem 9.1** (companion 09-dynamic, B&dM p.220), dynamic programming: for a fixed point
    `T° F(H) h = H` and `h` simple and monotonic on the preorder `Q`, `μX. Λ(T°) P(F(X) h) est(Q) ≤ Λ(H) est(Q)`.
    Exercise 9.1: Theorem 9.2 at `Q' = 𝟙`, whose body is above (`dp_body_le_thin`) and whose thinning condition is `Q`
    reflexive (`dp_thin_cond_id`). -/
theorem dynamic_programming (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q)
    (hp : R.map Q ≫ h ≤ h ≫ Q) (hs : h° ≫ h ≤ @Eq B) :
    mu (fun X => Λᵀ ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ) ≤ 𝕄 :=
  calc mu (fun X => Λᵀ ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ)
      ≤ mu (fun X => Λᵀ ≫ thin (C := RelObj) (∋ᶠ) (𝟙 (R.F A)) ≫ powerRel (∋ᶠ) (∋ᵇ) (R.map X ≫ h) ≫ estᵠ) :=
        mu_mono dp_body_le_thin
    _ ≤ 𝕄 := dynamic_programming_thin hH hQ1 hQ hp hs (dp_thin_cond_id hQ1)

/-- **greedy-lower**, **Theorem 10.1 (i)** (companion 10-greedy p.136, B&dM p.245): the greedy body at a spec `M ≤ H`
    returns only what `H` returns, for any `H` with `T° F(H) h ≤ H`. `L`, `m`, `E` stand for `Λ(T°)`, `∋`, `est(Q')`, read
    through `E ≤ m` and `L m ≤ T°` only, so the arrays' partial `Λ` meets them too. -/
theorem greedy_lower {π : Type} {M : _root_.Rel A B} {L : _root_.Rel A π} {m E : _root_.Rel π (R.F A)}
    (hE : E ≤ m) (hL : L ≫ m ≤ T°) (hM : M ≤ H) (hH : T° ≫ R.map H ≫ h ≤ H) :
    L ≫ E ≫ R.map M ≫ h ≤ H :=
  calc L ≫ E ≫ R.map M ≫ h ≤ L ≫ m ≫ R.map M ≫ h := by rel_step [] hE
    _ ≤ T° ≫ R.map M ≫ h := by rel_step [] hL
    _ ≤ T° ≫ R.map H ≫ h := by rel_step [] (R.map_mono hM)
    _ ≤ H := hH

/-- **greedy-upper**, **Theorem 10.1 (ii)** (companion 10-greedy p.137, B&dM p.245): `H°` then the greedy body at `M` is
    below `Q°`: an answer of the body is never worse than one of `H`, for `H ≤ T° F(H) h`, `h` simple and monotonic on
    the transitive `Q`, and the greedy condition `Q' F(H) h ≤ F(H) h Q`; `L`, `m`, `E` as in `greedy_lower`. -/
theorem greedy_upper {π : Type} {M : _root_.Rel A B} {L : _root_.Rel A π} {m E : _root_.Rel π (R.F A)}
    {Q' : _root_.Rel (R.F A) (R.F A)} (hfix : H ≤ T° ≫ R.map H ≫ h) (hL : T ≫ L ≤ m°) (hE : m° ≫ E ≤ Q'°)
    (hM : H° ≫ M ≤ Q°) (hc : Q' ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q) (hp : R.map Q ≫ h ≤ h ≫ Q)
    (hs : h° ≫ h ≤ @Eq B) (hQ : Q ≫ Q ≤ Q) :
    H° ≫ L ≫ E ≫ R.map M ≫ h ≤ Q° :=
  calc H° ≫ L ≫ E ≫ R.map M ≫ h ≤ h° ≫ R.map H° ≫ T ≫ L ≫ E ≫ R.map M ≫ h :=
        R.recip_of_fixed hfix (L ≫ E ≫ R.map M ≫ h)
    _ ≤ h° ≫ R.map H° ≫ m° ≫ E ≫ R.map M ≫ h := by rel_step [] hL
    _ ≤ h° ≫ R.map H° ≫ Q'° ≫ R.map M ≫ h := by rel_step [] hE
    _ ≤ Q° ≫ h° ≫ R.map H° ≫ R.map M ≫ h := R.recip_thin_condition hc (R.map M ≫ h)
    _ = Q° ≫ h° ≫ R.map (H° ≫ M) ≫ h := by rel_step [] (R.map_comp H° M)
    _ ≤ Q° ≫ h° ≫ R.map Q° ≫ h := by rel_step [] (R.map_mono hM)
    _ ≤ Q° ≫ Q° := by rel_step [] (R.recip_conj_le_of_pres hp hs)
    _ ≤ Q° := by rel_step [] (recip_mono hQ)

/-- The tail bound in context (B&dM p.255, freyd `est_unfold_context_le`): an `E`-choice after unfolding by `T` is
    `Q'`-above (`hTL`, `hmE`) and `T T°`-related to (`hE`, `hL`) every decomposition of the same value; `L`, `m`, `E` as
    in `greedy_lower`. -/
theorem unfold_choice_context_le {π : Type} {L : _root_.Rel A π} {m E : _root_.Rel π (R.F A)}
    {Q' : _root_.Rel (R.F A) (R.F A)} (hTL : T ≫ L ≤ m°) (hmE : m° ≫ E ≤ Q'°) (hE : E ≤ m) (hL : L ≫ m ≤ T°) :
    T ≫ L ≫ E ≤ (Q' ⊓ T ≫ T°)° :=
  calc T ≫ L ≫ E = (T ≫ L ≫ E) ⊓ (T ≫ L ≫ E) := by rel_step [] (inf_idem (T ≫ L ≫ E))
    _ ≤ (m° ≫ E) ⊓ (T ≫ L ≫ E) := by rel_step [] hTL
    _ ≤ Q'° ⊓ (T ≫ L ≫ E) := by rel_step [] hmE
    _ ≤ Q'° ⊓ (T ≫ L ≫ m) := by rel_step [] hE
    _ ≤ Q'° ⊓ T ≫ T° := by rel_step [] hL
    _ = Q'° ⊓ (T ≫ T°)° := by rel_step [] (Allegory.recip_comp (C := RelObj) T T°)
    _ = (Q' ⊓ T ≫ T°)° := by rel_step [] (Allegory.recip_inf (C := RelObj) Q' (T ≫ T°))

/-- The choice after unfolding a `D`-value is a decomposition of a `D`-value whose parts are `D`-values: for `D`
    coreflexive and `T°`-closed (`D T° ≤ D T° F(D)`), `D L E ≤ D L E (𝟙 ⊓ T D T°) F(D)`; the modular law at `𝟙`,
    `E ≤ ∋`, `L ∋ ≤ T°`, then `le_comp_corefl` at the coreflexive `F(D)`. -/
theorem unfold_choice_corefl_le {π : Type} {L : _root_.Rel A π} {m E : _root_.Rel π (R.F A)} (D : _root_.Rel A A)
    (hD1 : D ≤ 𝟙 A) (hD : D ≫ T° ≤ D ≫ T° ≫ R.map D) (hE : E ≤ m) (hL : L ≫ m ≤ T°) :
    D ≫ L ≫ E ≤ D ≫ L ≫ E ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D :=
  calc D ≫ L ≫ E = (D ≫ L ≫ E) ≫ 𝟙 (R.F A) ⊓ (D ≫ L ≫ E) := by rel_step [] (inf_idem (D ≫ L ≫ E))
    _ ≤ (D ≫ L ≫ E) ≫ (𝟙 (R.F A) ⊓ (D ≫ L ≫ E)° ≫ (D ≫ L ≫ E)) := Allegory.modular' (C := RelObj) _ _ _
    _ ≤ (D ≫ L ≫ E) ≫ (𝟙 (R.F A) ⊓ (D ≫ L ≫ m)° ≫ (D ≫ L ≫ m)) := by rel_step [] hE
    _ ≤ (D ≫ L ≫ E) ≫ (𝟙 (R.F A) ⊓ (D ≫ T°)° ≫ D ≫ T°) :=
        Rel.comp_mono le_rfl (inf_le_inf_left _ (Rel.comp_mono (Rel.recip_mono (Rel.comp_mono le_rfl hL)) (Rel.comp_mono le_rfl hL)))
    _ = (D ≫ L ≫ E) ≫ (𝟙 (R.F A) ⊓ T ≫ D° ≫ D ≫ T°) := by rel_step [] rfl
    _ = (D ≫ L ≫ E) ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ D ≫ T°) := by rel_step [] (Allegory.corefl_recip (C := RelObj) hD1)
    _ = (D ≫ L ≫ E) ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) := by rel_step [] (Allegory.corefl_comp_self (C := RelObj) hD1)
    _ ≤ D ≫ L ≫ E ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D := by
        rel_step [] (Allegory.le_comp_corefl (C := RelObj) (K := 𝟙 (R.F A) ⊓ T ≫ D ≫ T°) (S := T ≫ D ≫ T°)
          (le_trans (R.map_mono hD1) (le_of_eq (R.map_id A)))
          (le_trans inf_le_right (le_trans (Rel.comp_mono le_rfl hD)
            (le_trans (Rel.comp_mono le_rfl (ge_of_eq (Relation.comp_assoc (r := D) (p := T°) (q := R.map D))))
              (ge_of_eq (Relation.comp_assoc (r := T) (p := D ≫ T°) (q := R.map D)))))))

/-- **greedy-upper in context**, Theorem 10.1 (ii) in context (companion 10-greedy, B&dM p.255; freyd
    `greedy_dp_prefixed_context` component (ii)) on the inputs of a coreflexive `T°`-closed `D` (`D T° ≤ D T° F(D)`): as
    `greedy_upper`, with the greedy condition only on `Q' ⊓ T T°` (decompositions of one value,
    `unfold_choice_context_le`) and monotonicity only on `Q° ⊓ H° H` met with `F(H°) T D T° F(H)` (both outputs come from
    decompositions of one `D`-value, `unfold_choice_corefl_le`). -/
theorem greedy_upper_context {π : Type} {M : _root_.Rel A B} {L : _root_.Rel A π} {m E : _root_.Rel π (R.F A)}
    {Q' : _root_.Rel (R.F A) (R.F A)} (D : _root_.Rel A A) (hD1 : D ≤ 𝟙 A) (hD : D ≫ T° ≤ D ≫ T° ≫ R.map D)
    (hfix : H ≤ T° ≫ R.map H ≫ h) (hTL : T ≫ L ≤ m°) (hmE : m° ≫ E ≤ Q'°)
    (hE : E ≤ m) (hL : L ≫ m ≤ T°) (hM : H° ≫ D ≫ M ≤ Q°) (hMH : D ≫ M ≤ H)
    (hc : (Q' ⊓ T ≫ T°) ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q)
    (hp : h° ≫ (R.map (Q° ⊓ H° ≫ H) ⊓ R.map H° ≫ T ≫ D ≫ T° ≫ R.map H) ≫ h ≤ Q°) (hQ : Q ≫ Q ≤ Q) :
    H° ≫ D ≫ L ≫ E ≫ R.map M ≫ h ≤ Q° :=
  calc H° ≫ D ≫ L ≫ E ≫ R.map M ≫ h ≤ h° ≫ R.map H° ≫ T ≫ D ≫ L ≫ E ≫ R.map M ≫ h :=
        R.recip_of_fixed hfix (D ≫ L ≫ E ≫ R.map M ≫ h)
    _ ≤ h° ≫ R.map H° ≫ T ≫ D ≫ L ≫ E ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D ≫ R.map M ≫ h := by
        rel_step [] (unfold_choice_corefl_le D hD1 hD hE hL)
    _ ≤ h° ≫ R.map H° ≫ T ≫ L ≫ E ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D ≫ R.map M ≫ h :=
        Rel.comp_mono le_rfl (Rel.comp_mono le_rfl (Rel.comp_mono le_rfl (Allegory.corefl_comp_le (C := RelObj) hD1 _)))
    _ ≤ h° ≫ R.map H° ≫ (Q' ⊓ T ≫ T°)° ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D ≫ R.map M ≫ h := by
        rel_step [] (unfold_choice_context_le hTL hmE hE hL)
    _ ≤ Q° ≫ h° ≫ R.map H° ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D ≫ R.map M ≫ h := R.recip_thin_condition hc _
    _ = Q° ≫ h° ≫ R.map H° ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map (D ≫ M) ≫ h := by rel_step [] (R.map_comp D M)
    _ = Q° ≫ h° ≫ (R.map H° ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map (D ≫ M)) ≫ h := by rel_step [] rfl
    _ ≤ Q° ≫ h° ≫ (R.map (Q° ⊓ H° ≫ H) ⊓ R.map H° ≫ T ≫ D ≫ T° ≫ R.map H) ≫ h :=
        Rel.comp_mono le_rfl (Rel.comp_mono le_rfl (Rel.comp_mono (le_inf
          (le_trans (Rel.comp_mono le_rfl (Allegory.corefl_comp_le (C := RelObj) inf_le_left _))
            (le_trans (le_of_eq (R.map_comp H° (D ≫ M))) (R.map_mono (le_inf hM (Rel.comp_mono le_rfl hMH)))))
          (le_trans (Rel.comp_mono le_rfl (Rel.comp_mono inf_le_right (R.map_mono hMH))) (by rel_step [] rfl))) le_rfl))
    _ ≤ Q° ≫ Q° := by rel_step [] hp
    _ ≤ Q° := by rel_step [] (recip_mono hQ)

/-- **greedy-lower in context**, Theorem 10.1 (i) on the inputs of a coreflexive `T°`-closed `D` (B&dM p.255, freyd
    `greedy_dp_prefixed_context` component (i)): as `greedy_lower` for a spec `M` with only `D M ≤ H`, since
    `unfold_choice_corefl_le` puts `D` on the parts before `F(M)` reads them. -/
theorem greedy_lower_context {π : Type} {M : _root_.Rel A B} {L : _root_.Rel A π} {m E : _root_.Rel π (R.F A)}
    (D : _root_.Rel A A) (hD1 : D ≤ 𝟙 A) (hD : D ≫ T° ≤ D ≫ T° ≫ R.map D) (hE : E ≤ m) (hL : L ≫ m ≤ T°)
    (hM : D ≫ M ≤ H) (hH : T° ≫ R.map H ≫ h ≤ H) :
    D ≫ L ≫ E ≫ R.map M ≫ h ≤ H :=
  calc D ≫ L ≫ E ≫ R.map M ≫ h ≤ D ≫ L ≫ E ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D ≫ R.map M ≫ h := by
        rel_step [] (unfold_choice_corefl_le D hD1 hD hE hL)
    _ ≤ L ≫ E ≫ (𝟙 (R.F A) ⊓ T ≫ D ≫ T°) ≫ R.map D ≫ R.map M ≫ h := Allegory.corefl_comp_le (C := RelObj) hD1 _
    _ ≤ L ≫ E ≫ R.map D ≫ R.map M ≫ h :=
        Rel.comp_mono le_rfl (Rel.comp_mono le_rfl (Allegory.corefl_comp_le (C := RelObj) inf_le_left _))
    _ = L ≫ E ≫ R.map (D ≫ M) ≫ h := by rel_step [] (R.map_comp D M)
    _ ≤ H := greedy_lower hE hL hM hH

/-- **greedy-laws in context**' prefixed point (B&dM p.255, freyd `greedy_dp_prefixed_context`) on the inputs of a
    coreflexive `T°`-closed `D`, as `fold_corefl_le_step`: `D \ M`, `M = Λ(H) est(Q)`, is a prefixed point of the
    greedy body, by `est`'s universal property from `greedy_lower_context` and `greedy_upper_context` at `Λ(T°)`, `∋`, `est(Q')`. -/
theorem greedy_prefixed_context (D : _root_.Rel A A) (hD1 : D ≤ 𝟙 A) (hD : D ≫ T° ≤ D ≫ T° ≫ R.map D)
    (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q)
    (hp : h° ≫ (R.map (Q° ⊓ H° ≫ H) ⊓ R.map H° ≫ T ≫ D ≫ T° ≫ R.map H) ≫ h ≤ Q°) {Q' : _root_.Rel (R.F A) (R.F A)}
    (hc : ((Q' ⊔ 𝟙 (R.F A)) ⊓ T ≫ T°) ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q) :
    D ≫ Λᵀ ≫ est (C := RelObj) (Y := RelObj.of (R.F A)) Q' ≫ R.map (D \ 𝕄) ≫ h ≤ 𝕄 :=
  calc D ≫ Λᵀ ≫ est (C := RelObj) (Y := RelObj.of (R.F A)) Q' ≫ R.map (D \ 𝕄) ≫ h
    _ ≤ 𝕄 := le_Λ_comp_est (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B)
        (greedy_lower_context D hD1 hD (est_le_mem (C := RelObj) (Y := RelObj.of (R.F A)) Q')
          (le_of_eq (Λ_eps_eq (C := RelObj) (X := RelObj.of A) (Y := RelObj.of (R.F A)) T°))
          (le_trans (GaloisConnection.l_u_le (Rel.galois_ldiv D) 𝕄)
            (Λ_comp_est_le (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) H Q)) (le_of_eq hH))
        (le_trans (greedy_upper_context D hD1 hD (ge_of_eq hH)
            (recip_comp_le_recip (C := RelObj) (lam_le_recip_rdiv (C := RelObj) (X := RelObj.of A) (Y := RelObj.of (R.F A)) T°))
            (recip_mem_comp_est_le (C := RelObj) (Y := RelObj.of (R.F A)) Q')
            (est_le_mem (C := RelObj) (Y := RelObj.of (R.F A)) Q')
            (le_of_eq (Λ_eps_eq (C := RelObj) (X := RelObj.of A) (Y := RelObj.of (R.F A)) T°))
            (le_trans (Rel.comp_mono le_rfl (GaloisConnection.l_u_le (Rel.galois_ldiv D) 𝕄))
              (recip_comp_Λ_comp_est_le (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) hQ1 H))
            (le_trans (GaloisConnection.l_u_le (Rel.galois_ldiv D) 𝕄)
              (Λ_comp_est_le (C := RelObj) (X := RelObj.of A) (Y := RelObj.of B) H Q)) hc hp hQ)
          (recip_mono (le_sup_left (a := Q) (b := 𝟙 B))))

/-- **Theorem 10.1 in context** (B&dM p.255, companion 10-greedy; freyd `greedy_dp_context`) on the inputs of a
    coreflexive `T°`-closed `D`: `D μX. Λ(T°) est(Q') F(X) h ≤ Λ(H) est(Q)` when monotonicity holds only between
    outputs of one `D`-input, `h° (F(Q° ⊓ H° H) ⊓ F(H°) T D T° F(H)) h ≤ Q°`, and the greedy condition only on
    `(Q' ⊔ 𝟙) ⊓ T T°`: Knaster–Tarski at `D \ M` (`galois_ldiv`, as `fold_corefl_le`). §10.3 is its `D = 𝟙` case;
    §10.2 needs `D` (detab's outputs inside the bounded `Col`). -/
theorem greedy_context (D : _root_.Rel A A) (hD1 : D ≤ 𝟙 A) (hD : D ≫ T° ≤ D ≫ T° ≫ R.map D)
    (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q)
    (hp : h° ≫ (R.map (Q° ⊓ H° ≫ H) ⊓ R.map H° ≫ T ≫ D ≫ T° ≫ R.map H) ≫ h ≤ Q°) {Q' : _root_.Rel (R.F A) (R.F A)}
    (hc : ((Q' ⊔ 𝟙 (R.F A)) ⊓ T ≫ T°) ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q) :
    D ≫ mu (fun X => Λᵀ ≫ est (C := RelObj) (Y := RelObj.of (R.F A)) Q' ≫ R.map X ≫ h) ≤ 𝕄 :=
  calc D ≫ mu (fun X => Λᵀ ≫ est (C := RelObj) (Y := RelObj.of (R.F A)) Q' ≫ R.map X ≫ h) ≤ D ≫ (D \ 𝕄) :=
        Rel.comp_mono le_rfl (mu_le (GaloisConnection.le_u (Rel.galois_ldiv D) (greedy_prefixed_context D hD1 hD hH hQ1 hQ hp hc)))
    _ ≤ 𝕄 := GaloisConnection.l_u_le (Rel.galois_ldiv D) 𝕄


/-- **greedy-laws**, **Theorem 10.1** (companion 10-greedy p.136, B&dM p.245), the greedy theorem: Theorem 9.2's
    hypotheses with `est(Q')` for `thin(Q')` give `μX. Λ(T°) est(Q') F(X) h ≤ Λ(H) est(Q)`: Knaster–Tarski at the
    prefixed point `M = Λ(H) est(Q)` (`greedy_prefixed`). The prelude's `est(Q')` is freyd's `est(Q' ∪ 𝟙)`, so the
    greedy condition is on `Q' ⊔ 𝟙`; `greedy_context` at `D = 𝟙`. -/
theorem greedy (hH : T° ≫ R.map H ≫ h = H) (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q)
    (hp : R.map Q ≫ h ≤ h ≫ Q) (hs : h° ≫ h ≤ @Eq B) {Q' : _root_.Rel (R.F A) (R.F A)}
    (hc : (Q' ⊔ 𝟙 (R.F A)) ≫ R.map H ≫ h ≤ R.map H ≫ h ≫ Q) :
    mu (fun X => Λᵀ ≫ est (C := RelObj) (Y := RelObj.of (R.F A)) Q' ≫ R.map X ≫ h) ≤ 𝕄 :=
  calc mu (fun X => Λᵀ ≫ est (C := RelObj) (Y := RelObj.of (R.F A)) Q' ≫ R.map X ≫ h)
      = 𝟙 A ≫ mu (fun X => Λᵀ ≫ est (C := RelObj) (Y := RelObj.of (R.F A)) Q' ≫ R.map X ≫ h) := by rel_step [] rfl
    _ ≤ 𝕄 := greedy_context (𝟙 A) le_rfl (by rel_step [] (R.map_id A)) hH hQ1 hQ
          (le_trans (Rel.comp_mono le_rfl (Rel.comp_mono (le_trans inf_le_left (R.map_mono inf_le_left)) le_rfl))
            (R.recip_conj_le_of_pres hp hs))
          (le_trans (Rel.comp_mono inf_le_left le_rfl) hc)

end DynamicProgramming
end InitialAlgebra

/-! ### Thinning on sorted lists over a relator (B&dM §8.3, companion 08-thinning pp.88–93)

`cp(F) = Λ(F(∋))` is the set model's power transpose of `F(∋)`: it needs no strength. Its list counterpart `cpL(F)` is
defined per polynomial `F` (B&dM Ex 8.19), so a relator carries it as `ListCp`, a structure whose field is (8.11). The
list side (`sort`, `filter`, `merge`, `thinL`, `minL`) is `F`-free: `Sorting` bundles it with the laws (8.6)–(8.10). -/

open PowerAllegory DivisionAllegory

/-- **cp(F)** (B&dM §8.3, p.90; companion cpMap): `Λ(F(∋)) : F(PA) → P(FA)`, every `F`-shape whose parts are drawn from
    the given sets. -/
def Relator.cp (F : Relator) (A : Type) : _root_.Rel (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A)))) (RelObj.carrier (P (C := RelObj) (RelObj.of (F.F A)))) :=
  lam (C := RelObj) (X := .of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := .of (F.F A)) (F.map (mem (C := RelObj) (.of A)))

/-- The list side of §8.3 (B&dM pp.88–92): `sort(≼) = setify° ordered(≼) : PA → [A]`, monotone in `≼`, with `filter`,
    `merge`, `thinL`, `minL` and the laws the book proves of them: (8.6) `sort thinL ≤ thin sort`, (8.7)
    `sort minL ≤ est`, (8.8) `sort(f≼f°) list(f) ≤ E(f) sort(≼)`, (8.9) `sort filter(p) ≤ E(p) sort` for a coreflexive
    `p`, (8.10) `(sort × sort) merge ≤ cup sort` for a connected preorder. `P(f) = E(f)` for a map, so (8.8) names `E`. -/
structure Sorting where
  sort {A : Type} : _root_.Rel A A → _root_.Rel (RelObj.carrier (P (C := RelObj) (RelObj.of A))) (List A)
  filter {A : Type} : _root_.Rel A A → _root_.Rel (List A) (List A)
  merge {A : Type} : _root_.Rel A A → _root_.Rel (List A × List A) (List A)
  thinL {A : Type} : _root_.Rel A A → _root_.Rel (List A) (List A)
  minL {A : Type} : _root_.Rel A A → _root_.Rel (List A) A
  sort_mono {A : Type} {P Q : _root_.Rel A A} : P ≤ Q → sort P ≤ sort Q
  sort_thinL {A : Type} (le Q : _root_.Rel A A) :
    sort le ≫ thinL Q ≤ thin (C := RelObj) (mem (C := RelObj) (.of A)) Q ≫ sort le
  sort_minL {A : Type} (le R : _root_.Rel A A) : sort le ≫ minL R ≤ est (C := RelObj) (Y := .of A) R
  sort_list {A B : Type} (f : A → B) (le : _root_.Rel B B) :
    sort (graph f ≫ le ≫ (graph f)°) ≫ listRelator.map (graph f) ≤
      existsImage (C := RelObj) (X := .of A) (Y := .of B) (graph f) ≫ sort le
  sort_filter {A : Type} (le : _root_.Rel A A) {p : _root_.Rel A A} :
    p ≤ 𝟙 A → sort le ≫ filter p ≤ existsImage (C := RelObj) (X := .of A) (Y := .of A) p ≫ sort le
  sort_merge {A : Type} {le : _root_.Rel A A} : 𝟙 A ≤ le → le ≫ le ≤ le → ⊤ ≤ le ⊔ le° →
    rprodMap (sort le) (sort le) ≫ merge le ≤ graph (fun p : Set A × Set A => p.1 ∪ p.2) ≫ sort le

/-- **cpL(F)** (B&dM §8.3, p.90, Ex 8.19): `F[A] → [FA]`, defined per polynomial `F`, with (8.11)
    `F(sort ≼) cpL(F) ≤ cp(F) sort(F(≼))`. -/
structure ListCp (F : Relator) (S : Sorting) where
  cpL {A : Type} : _root_.Rel (F.F (List A)) (List (F.F A))
  sort_cpL {A : Type} (le : _root_.Rel A A) : F.map (S.sort le) ≫ cpL ≤ F.cp A ≫ S.sort (F.map le)

/-- The specification `Sorting` (B&dM §8.3): each word is a specification relation (`merge` any permutation, ordered
    when its inputs are; `thinL` any covering sublist; `filter` the sublist of the `p`-elements), so a program's word
    that refines it (`≤`) inherits (8.6)–(8.10) by monotonicity of the fold. -/
def Sorting.spec : Sorting where
  sort le s l := {x | x ∈ l} = s ∧ l.Pairwise le
  filter p l m := m.Sublist l ∧ ∀ x, x ∈ m ↔ x ∈ l ∧ p x x
  merge le q m := m.Perm (q.1 ++ q.2) ∧ (q.1.Pairwise le → q.2.Pairwise le → m.Pairwise le)
  thinL Q l m := m.Sublist l ∧ ∀ x ∈ l, ∃ y ∈ m, Q y x
  minL R l := est (C := RelObj) (Y := .of _) R {x | x ∈ l}
  sort_mono h _ _ := fun ⟨hs, hl⟩ => ⟨hs, hl.imp (h _ _)⟩
  sort_thinL _ _ := by
    rintro s m ⟨l, ⟨rfl, hl⟩, hm, hc⟩
    exact ⟨{x | x ∈ m}, ⟨fun x hx => hm.subset hx, fun x hx => let ⟨y, hy, h⟩ := hc x hx; ⟨y, h, hy⟩⟩, rfl, hl.sublist hm⟩
  sort_minL _ _ := by
    rintro s a ⟨l, ⟨rfl, -⟩, h⟩
    exact h
  sort_list f _ := by
    rintro s l' ⟨l, ⟨rfl, hl⟩, h⟩
    obtain rfl : l' = l.map f := by
      clear hl
      induction h with
      | nil => rfl
      | cons hab _ ih => exact congrArg₂ List.cons hab ih
    refine ⟨_, Set.ext fun b => ?_, rfl, List.pairwise_map.2 (hl.imp fun {a c} ⟨_, e, _, h, e'⟩ => e ▸ e' ▸ h)⟩
    simp only [List.mem_map, Set.mem_setOf_eq]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩
  sort_filter := by
    intro _ le p hp
    rintro s m ⟨l, ⟨rfl, hl⟩, hs, hm⟩
    refine ⟨_, Set.ext fun b => ?_, rfl, hl.sublist hs⟩
    refine ⟨fun hb => ((hm b).1 hb).elim fun h h' => ⟨b, h, h'⟩, fun ⟨a, ha, h⟩ => ?_⟩
    obtain rfl : a = b := hp _ _ h
    exact (hm a).2 ⟨ha, h⟩
  sort_merge _ _ _ := by
    rintro ⟨s₁, s₂⟩ m ⟨⟨l₁, l₂⟩, ⟨⟨rfl, h₁⟩, rfl, h₂⟩, hp, hm⟩
    exact ⟨_, rfl, Set.ext fun x => by simp [hp.mem_iff], hm h₁ h₂⟩

/-- An instance law of `spec.thinL`: of two equal copies a reflexive `Q` keeps one, `τ ≤ dup thinL(Q)`, `dup = a ↦ [a,a]`. -/
theorem Sorting.spec_thinL_dup {A : Type} {Q : _root_.Rel A A} (hQ : 𝟙 A ≤ Q) :
    graph (fun a : A => [a]) ≤ graph (fun a : A => [a, a]) ≫ Sorting.spec.thinL Q := by
  rintro a _ rfl
  exact ⟨[a, a], rfl, List.sublist_cons_self a [a], fun x hx => ⟨a, List.mem_singleton_self a,
    hQ _ _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; exact hx.symm)⟩⟩

/-- An instance law of `spec.merge`: `[a,a]` merges `([a],[a])` for a reflexive `≼`, `dup ≤ ⟨τ,τ⟩ merge(≼)`. -/
theorem Sorting.spec_merge_dup {A : Type} {le : _root_.Rel A A} (h : 𝟙 A ≤ le) :
    graph (fun a : A => [a, a]) ≤ graph (fun a : A => ([a], [a])) ≫ Sorting.spec.merge le := by
  rintro a _ rfl
  exact ⟨([a], [a]), rfl, List.Perm.refl _, fun _ _ => List.pairwise_pair.2 (h a a rfl)⟩

section SortedThinning
variable {F : Relator} {A : Type} (S : Sorting) (C : ListCp F S)

/-- **thinL-lem81**, **Lemma 8.1** (§8.3, p.91): `p` coreflexive and `f` monotonic on `≼` (`F(≼) ≤ f ≼ f°`) give
    `F(sort ≼) cpL list(f) filter(p) ≤ Λ(F(∋) f p) sort(≼)`. -/
theorem lemma81 (f : F.F A → A) {p le : _root_.Rel A A} (hp : p ≤ 𝟙 A) (hf : F.map le ≤ graph f ≫ le ≫ (graph f)°) :
    F.map (S.sort le) ≫ C.cpL ≫ listRelator.map (graph f) ≫ S.filter p ≤
      lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph f ≫ p) ≫
        S.sort le :=
  calc F.map (S.sort le) ≫ C.cpL ≫ listRelator.map (graph f) ≫ S.filter p
      ≤ F.cp A ≫ S.sort (F.map le) ≫ listRelator.map (graph f) ≫ S.filter p := by rel_step [] (C.sort_cpL le)
    _ ≤ F.cp A ≫ S.sort (graph f ≫ le ≫ (graph f)°) ≫ listRelator.map (graph f) ≫ S.filter p := by
        rel_step [] (S.sort_mono hf)
    _ ≤ F.cp A ≫ existsImage (C := RelObj) (X := RelObj.of (F.F A)) (Y := RelObj.of A) (graph f) ≫ S.sort le ≫ S.filter p := by
        rel_step [] (S.sort_list f le)
    _ ≤ F.cp A ≫ existsImage (C := RelObj) (X := RelObj.of (F.F A)) (Y := RelObj.of A) (graph f) ≫
          existsImage (C := RelObj) (X := RelObj.of A) (Y := RelObj.of A) p ≫ S.sort le := by
        rel_step [] (S.sort_filter le hp)
    _ = lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph f) ≫
          existsImage (C := RelObj) (X := RelObj.of A) (Y := RelObj.of A) p ≫ S.sort le := by
        rel_step [Relator.cp] (lam_comp_existsImage (C := RelObj) (W := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (X := RelObj.of (F.F A))
          (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A))) (graph f))
    _ = lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph f ≫ p) ≫
          S.sort le := by
        rel_step [] (lam_comp_existsImage (C := RelObj) (W := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (X := RelObj.of A)
          (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph f) p)

/-- **binthin-data** (§8.3, p.91, (8.3.2a)): the premises of Theorem 8.2, a list of assumptions with no definition of its
    own: `Q` a preorder with `Q ≤ R` and both `fᵢ pᵢ` monotonic on `Q`, `≼` a connected preorder with both `fᵢ`
    monotonic on it, `R` transitive, `pᵢ` coreflexive. `R` reflexive is not read by the proof, so it is no field. -/
structure BinThin (F : Relator) (A : Type) where
  f₁ : F.F A → A
  f₂ : F.F A → A
  p₁ : _root_.Rel A A
  p₂ : _root_.Rel A A
  le : _root_.Rel A A
  Q : _root_.Rel A A
  R : _root_.Rel A A
  hp₁ : p₁ ≤ 𝟙 A
  hp₂ : p₂ ≤ 𝟙 A
  Q_refl : 𝟙 A ≤ Q
  Q_trans : Q ≫ Q ≤ Q
  Q_le_R : Q ≤ R
  R_trans : R ≫ R ≤ R
  mono₁ : F.map Q ≫ (graph f₁ ≫ p₁) ≤ (graph f₁ ≫ p₁) ≫ Q
  mono₂ : F.map Q ≫ (graph f₂ ≫ p₂) ≤ (graph f₂ ≫ p₂) ≫ Q
  le_refl : 𝟙 A ≤ le
  le_trans : le ≫ le ≤ le
  le_conn : ⊤ ≤ le ⊔ le°
  ord₁ : F.map le ≤ graph f₁ ≫ le ≫ (graph f₁)°
  ord₂ : F.map le ≤ graph f₂ ≫ le ≫ (graph f₂)°

/-- **thinL-fusion**, the fusion condition (8.3.2c) of Theorem 8.2 (§8.3, p.93): sorting the candidate set turns the
    thinning algebra into the algebra on sorted lists,
    `F(sort) cpL ⟨list f₁ filter p₁, list f₂ filter p₂⟩ merge thinL(Q) ≤ Λ(F(∋)(f₁p₁ ∪ f₂p₂)) thin(Q) sort`. -/
theorem sortedAlg_fusion (D : BinThin F A) :
    F.map (S.sort D.le) ≫ C.cpL ≫ rpair (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫ S.merge D.le ≫ S.thinL D.Q ≤
      (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of A)) D.Q) ≫ S.sort D.le :=
  calc F.map (S.sort D.le) ≫ C.cpL ≫ rpair (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫ S.merge D.le ≫ S.thinL D.Q
      ≤ rpair (F.map (S.sort D.le) ≫ C.cpL ≫ listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (F.map (S.sort D.le) ≫ C.cpL ≫ listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫
          S.merge D.le ≫ S.thinL D.Q := by
        rel_step [] (comp_rpair_le (F.map (S.sort D.le) ≫ C.cpL) (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂))
    _ ≤ rpair (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₁ ≫ D.p₁) ≫ S.sort D.le)
          (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₂ ≫ D.p₂) ≫ S.sort D.le) ≫ S.merge D.le ≫ S.thinL D.Q := by
        rel_step [] (rpair_mono (lemma81 S C D.f₁ D.hp₁ D.ord₁) (lemma81 S C D.f₂ D.hp₂ D.ord₂))
    _ = rpair (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₁ ≫ D.p₁)) (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₂ ≫ D.p₂)) ≫
          rprodMap (S.sort D.le) (S.sort D.le) ≫ S.merge D.le ≫ S.thinL D.Q := by
        rel_step [] (rpair_rprodMap (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₁ ≫ D.p₁)) (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₂ ≫ D.p₂)) (S.sort D.le) (S.sort D.le))
    _ ≤ rpair (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₁ ≫ D.p₁)) (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
            (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₂ ≫ D.p₂)) ≫
          graph (fun p : Set A × Set A => p.1 ∪ p.2) ≫ S.sort D.le ≫ S.thinL D.Q := by
        rel_step [] (S.sort_merge D.le_refl D.le_trans D.le_conn)
    _ = lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A)
          ((F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₁ ≫ D.p₁) ⊔ (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₂ ≫ D.p₂)) ≫ S.sort D.le ≫ S.thinL D.Q := by
        rel_step [] (Rel.Core.Rel.lam_sup (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₁ ≫ D.p₁) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ graph D.f₂ ≫ D.p₂))
    _ = lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ S.sort D.le ≫ S.thinL D.Q := by
        rel_step [] (DistributiveAllegory.comp_sup (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of (F.F A))
          (Z := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A))) (graph D.f₁ ≫ D.p₁) (graph D.f₂ ≫ D.p₂))
    _ ≤ (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of A)) D.Q) ≫ S.sort D.le := by rel_step [] (S.sort_thinL D.le D.Q)

/-- **thinL-thm82**, **Theorem 8.2** (§8.3, p.92) under an invariant `E` of the input: a fold `⦇h⦈` on sorted lists,
    thinned at each step, refines the specification on the inputs of `E`,
    `E ⦇h⦈ minL(R) ≤ Λ⦇f₁p₁ ∪ f₂p₂⦈ est(R)`, when `E` is `α°`-closed and `h` is below the book's body
    `cpL ⟨list f₁ filter p₁, list f₂ filter p₂⟩ merge(≼) thinL(Q)` on what `E α° F⦇body⦈` reaches (`fold_corefl_le`);
    then fusion by (8.3.2c), (8.7), and Corollary 8.1 with `f₁p₁ ∪ f₂p₂` monotonic on `Q`. The book's statement is
    `E = 𝟙`, `h` the body; an `E` lets the premises on `D` hold of a bounded carrier (the knapsack's `Num.U`). -/
theorem InitialAlgebra.thinningList {T : Type} (I : InitialAlgebra F.toMonoRelator T) (D : BinThin F A)
    (E : _root_.Rel T T) (h : _root_.Rel (F.F (List A)) (List A))
    (hE : E ≫ (graph I.alpha)° ≤ E ≫ (graph I.alpha)° ≫ F.map E)
    (hh : E ≫ (graph I.alpha)° ≫ F.map (I.fold (C.cpL ≫ rpair (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫ S.merge D.le ≫ S.thinL D.Q)) ≫ h ≤
      (graph I.alpha)° ≫ F.map (I.fold (C.cpL ≫ rpair (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫ S.merge D.le ≫ S.thinL D.Q)) ≫ C.cpL ≫ rpair (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫ S.merge D.le ≫ S.thinL D.Q) :
    E ≫ I.fold h ≫ S.minL D.R ≤
      lam (C := RelObj) (X := RelObj.of T) (Y := RelObj.of A) (I.fold ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ est (C := RelObj) (Y := RelObj.of A) D.R :=
  calc E ≫ I.fold h ≫ S.minL D.R
      ≤ I.fold (C.cpL ≫ rpair (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫ S.merge D.le ≫ S.thinL D.Q) ≫ S.minL D.R := by rel_step [] (I.fold_corefl_le E h _ hE hh)
    _ ≤ (I.fold (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of A)) D.Q) ≫ S.sort D.le) ≫ S.minL D.R := by
        rel_step [] (hyloLax F (graph I.alpha)° (C.cpL ≫ rpair (listRelator.map (graph D.f₁) ≫ S.filter D.p₁) (listRelator.map (graph D.f₂) ≫ S.filter D.p₂) ≫ S.merge D.le ≫ S.thinL D.Q) (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of A)) D.Q) (S.sort D.le) (sortedAlg_fusion S C D))
    _ ≤ I.fold (lam (C := RelObj) (X := RelObj.of (F.F (RelObj.carrier (P (C := RelObj) (RelObj.of A))))) (Y := RelObj.of A) (F.map (mem (C := RelObj) (RelObj.of A)) ≫ ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ thin (C := RelObj) (mem (C := RelObj) (RelObj.of A)) D.Q) ≫ est (C := RelObj) (Y := RelObj.of A) D.R := by rel_step [] (S.sort_minL D.le D.R)
    _ ≤ lam (C := RelObj) (X := RelObj.of T) (Y := RelObj.of A) (I.fold ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂))) ≫ est (C := RelObj) (Y := RelObj.of A) D.R := by
        rel_step [] (I.thinning_est ((graph D.f₁ ≫ D.p₁) ⊔ (graph D.f₂ ≫ D.p₂)) D.Q_refl D.Q_trans D.Q_le_R D.R_trans
          (DistributiveAllegory.pres_sup (C := RelObj) (X := RelObj.of (F.F A)) (Y := RelObj.of A) D.mono₁ D.mono₂))

/-- **τ-le-dup-cat-thinL** (A8_3, companion (8.4.2a) step 2, p.95): a singleton is `[x,x]` thinned, `𝟙 ≤ Q` keeping one
    copy: `τ ≤ ⟨τ,τ⟩ cat thinL(Q)`. -/
theorem tau_le_dup_cat_thinL {A : Type} {Q : _root_.Rel A A} (hQ : 𝟙 A ≤ Q) :
    graph (fun a : A => [a]) ≤ rpair (graph fun a : A => [a]) (graph fun a : A => [a]) ≫ Rel.cat ≫ Sorting.spec.thinL Q :=
  calc graph (fun a : A => [a])
      ≤ graph (fun a : A => [a, a]) ≫ Sorting.spec.thinL Q := Sorting.spec_thinL_dup hQ
    _ = (rpair (graph fun a : A => [a]) (graph fun a : A => [a]) ≫ Rel.cat) ≫ Sorting.spec.thinL Q := by
        rel_step [Rel.cat, Rel.rpair_graph, Rel.graph_comp] rfl
    _ = rpair (graph fun a : A => [a]) (graph fun a : A => [a]) ≫ Rel.cat ≫ Sorting.spec.thinL Q := by rel_step [] rfl

/-- **dup-cat-le-merge** (A8_3, companion (8.4.2a) step 3, p.95): `[x] ++ [x]` is a merge of `([x],[x])` for a
    reflexive `≼`: `⟨τ,τ⟩ cat ≤ ⟨τ,τ⟩ merge(≼)`. -/
theorem dup_cat_le_merge {A : Type} {le : _root_.Rel A A} (h : 𝟙 A ≤ le) :
    rpair (graph fun a : A => [a]) (graph fun a : A => [a]) ≫ Rel.cat ≤
      rpair (graph fun a : A => [a]) (graph fun a : A => [a]) ≫ Sorting.spec.merge le :=
  calc rpair (graph fun a : A => [a]) (graph fun a : A => [a]) ≫ Rel.cat
      = graph (fun a : A => [a, a]) := by rel_step [Rel.cat, Rel.rpair_graph, Rel.graph_comp] rfl
    _ ≤ graph (fun a : A => ([a], [a])) ≫ Sorting.spec.merge le := Sorting.spec_merge_dup h
    _ = rpair (graph fun a : A => [a]) (graph fun a : A => [a]) ≫ Sorting.spec.merge le := by
        rel_step [Rel.rpair_graph] rfl

end SortedThinning

end Rel.Core

namespace Rel.Core

section
open Rel.Core.Rel

/-- The `≥` half of `map_comp_mem` (B&dM Ex 6.18): `lax` at `f°` between `F(f) F(f)°` (`f` entire) and `f° f ≤ 𝟙`
    (`f` simple). -/
theorem Membership.le_map_comp_mem {O : Type _} {El : O → Type} {F : Relator El} (M : Membership F) {A B : O}
    {f : _root_.Rel (El A) (El B)} (hE : @Eq (El A) ≤ f ≫ f°) (hS : f° ≫ f ≤ @Eq (El B)) :
    M.mem A ≫ f ≤ F.map f ≫ M.mem B :=
  calc M.mem A ≫ f = @Eq _ ≫ M.mem A ≫ f := by rel_step [] rfl
    _ ≤ (F.map f ≫ (F.map f)°) ≫ M.mem A ≫ f := Rel.comp_mono (F.map_entire hE) (le_refl (M.mem A ≫ f))
    _ = F.map f ≫ (F.map f° ≫ M.mem A) ≫ f := by rel_step [] (F.map_recip f)
    _ ≤ F.map f ≫ (M.mem B ≫ f°) ≫ f := by rel_step [] (M.lax f°)
    _ = F.map f ≫ M.mem B ≫ f° ≫ f := by rel_step [] rfl
    _ ≤ F.map f ≫ M.mem B ≫ @Eq _ := Rel.comp_mono (le_refl (F.map f)) (Rel.comp_mono (le_refl (M.mem B)) hS)
    _ = F.map f ≫ M.mem B := by rel_step [] rfl

/-- `∋` is natural on maps (B&dM §6.5, Ex 6.18): `F(f) ∋ = ∋ f` for `f` entire and simple. `≤` is `lax`; `≥` runs `lax`
    at `f°` between `F(f) F(f)°` (`f` entire) and `f° f ≤ 𝟙` (`f` simple). -/
theorem Membership.map_comp_mem {O : Type _} {El : O → Type} {F : Relator El} (M : Membership F) {A B : O}
    {f : _root_.Rel (El A) (El B)} (hE : @Eq (El A) ≤ f ≫ f°) (hS : f° ≫ f ≤ @Eq (El B)) :
    F.map f ≫ M.mem B = M.mem A ≫ f :=
  calc F.map f ≫ M.mem B = F.map f ≫ M.mem B ⊓ M.mem A ≫ f := by rel_step [] (inf_of_le_left (M.lax f))
    _ = M.mem A ≫ f := by rel_step [] (inf_of_le_right (M.le_map_comp_mem hE hS))

end

open CategoryTheory

/-- `Λ(∋) : F ⇝ P` is natural on maps (B&dM §5.4, §6.5): `F(f) Λ(∋) = Λ(∋) P(f)` for `f` entire and simple, by
    `comp_Λ_of_map` (`F(f)` is a map), `map_comp_mem` and `lam_comp_map`. -/
theorem Membership.map_comp_lam {O : Type _} {El : O → Type} {F : Relator El} (M : Membership F) {A B : O}
    {f : RelObj.of (El A) ⟶ RelObj.of (El B)} (hE : 𝟙 _ ≤ f ≫ Allegory.recip f) (hS : Allegory.recip f ≫ f ≤ 𝟙 _) :
    (F.map f : RelObj.of (El (F.F A)) ⟶ .of (El (F.F B))) ≫
        PowerAllegory.lam (M.mem B : RelObj.of (El (F.F B)) ⟶ .of (El B)) =
      PowerAllegory.lam (M.mem A : RelObj.of (El (F.F A)) ⟶ .of (El A)) ≫
        DivisionAllegory.powerRel (PowerAllegory.mem _) (PowerAllegory.mem _) f :=
  calc _ = PowerAllegory.lam ((F.map f : RelObj.of (El (F.F A)) ⟶ .of (El (F.F B))) ≫
          (M.mem B : RelObj.of (El (F.F B)) ⟶ .of (El B))) :=
        PowerAllegory.comp_Λ_of_map (F.map_entire hE) (F.map_simple hS) _
    _ = PowerAllegory.lam ((M.mem A : RelObj.of (El (F.F A)) ⟶ .of (El A)) ≫ f) :=
        by rel_step [] (M.map_comp_mem hE hS)
    _ = _ := PowerAllegory.lam_comp_map hE hS _

end Rel.Core










