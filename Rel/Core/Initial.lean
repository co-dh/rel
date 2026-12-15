module

public import Rel.Core.Relator
public import Rel.Core.Fix
public import Rel.Core.Allegory
public import Rel.Core.RelatorCat

@[expose] public section

/-! # Hylomorphisms `μX. c F(X) h` and the initial algebra of a relator (B&dM 6.1–6.2, architecture §8.4 step 4)

Theorem 6.3 (B&dM §6.5: `X = S F(X) R` has one solution when `S ∋` is inductive) is a calc over the allegory laws and a
relator's `Membership`; `hyloUP` is its case for `Acc`, and `hyloInd` is induction on `μ`. An `InitialAlgebra` states
the fold's universal property (B&dM 6.1) as its field; `InitialAlgebra.ofWf` proves it from `hyloUP` for the set model,
and the laws of the fold (cancellation, reflection, fusion) are calcs over that field. -/

namespace Rel.Core
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

section Hylo
variable {A B : Type} (M : MonoRelator) (c : _root_.Rel A (M.F A)) (h : _root_.Rel (M.F B) B)

/-- One unfolding `c F(X) h` of the hylomorphism `μX. c F(X) h`. -/
def hyloStep (X : _root_.Rel A B) : _root_.Rel A B := c ≫ M.map X ≫ h

theorem hyloStep_mono : Monotone (hyloStep M c h) := fun _ _ hXY => comp_mono le_rfl (comp_mono (M.map_mono hXY) le_rfl)

theorem hyloStep_mu : hyloStep M c h (mu (hyloStep M c h)) = mu (hyloStep M c h) := mu_fix (hyloStep_mono M c h)

end Hylo

/-! ### Membership and Theorem 6.3 (B&dM §6.5, pp.148–149)

`Inductive` (`Rel/Core/Allegory.lean`) is stated on the division allegory; `Membership` and Theorem 6.3 are stated on the
set model, because `Relator` maps `_root_.Rel` and is no functor of an abstract allegory. -/

/-- **Membership** of a relator (B&dM pp.148–149, Ex 6.18; companion (6.5c)): `∋ : F ⇝ id`, lax natural
    (`F(R) ∋ ≤ ∋ R`), and `all`: `F(Q)` keeps every `s` whose members all pass a coreflexive `Q`. Without `all`, `∋ = ⊥` is
    lax and Theorem 6.3 would make `X = X` have one solution. -/
structure Membership (F : Relator) where
  mem (A : Type) : _root_.Rel (F.F A) A
  lax {A B : Type} (R : _root_.Rel A B) : F.map R ≫ mem B ≤ mem A ≫ R
  all {B : Type} {Q : _root_.Rel B B} (hQ : Q ≤ 𝟙 B) : 𝟙 (F.F B) ⊓ rdiv (mem B ≫ Q) (mem B) ≤ F.map Q

/-- The lax naturality of `∋` is an `OplaxTrans` `F ⇝ id` (`laxNat`). -/
def Membership.toOplax {F : Relator} (M : Membership F) :
    CategoryTheory.Oplax.OplaxTrans F.toStrict.toOplax (Relator.idR (El := fun x => x)).toStrict.toOplax :=
  laxNat F Relator.idR M.mem M.lax

section Theorem63
variable {A B C : Type} {F : Relator} (M : Membership F)

/-- The induction step of Theorem 6.3 (companion (6.5d), p.149): where `W S ∋ ≤ ⊤ Q`, the points `𝟙 ⊓ ⊤ W` that `W`
    reaches go through `S` into `F(Q)`: for `U ≤ S` with `U ∋ ≤ ⊤ Q`, `U ≤ U (𝟙 ⊓ U° U)` (modular law), and `𝟙 ⊓ U° U`
    keeps only the `s` whose members pass `Q`, which `all` sends into `F(Q)`. -/
theorem membership_step (S : _root_.Rel B (F.F B)) {Q : _root_.Rel B B} (hQ : Q ≤ 𝟙 B) (W : _root_.Rel C B)
    (hW : W ≫ S ≫ M.mem B ≤ (⊤ : _root_.Rel C B) ≫ Q) : (𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S ≤ S ≫ F.map Q :=
  have hQQ : Q° ≫ Q ≤ Q :=
    calc Q° ≫ Q ≤ 𝟙 B ≫ Q := comp_mono (fun a b h => (hQ b a h).symm) le_rfl
      _ = Q := Relation.eq_comp
  have key : ∀ U : _root_.Rel B (F.F B), U ≤ S → U ≫ M.mem B ≤ (⊤ : _root_.Rel B B) ≫ Q → U ≤ S ≫ F.map Q :=
    fun U hUS hUm =>
    have hG : 𝟙 (F.F B) ⊓ U° ≫ U ≤ rdiv (M.mem B ≫ Q) (M.mem B) := (galois_rdiv _ _ _).1 <|
      calc (𝟙 (F.F B) ⊓ U° ≫ U) ≫ M.mem B ≤ (U° ≫ (⊤ : _root_.Rel B B) ≫ Q) ⊓ M.mem B :=
            le_inf ((comp_mono inf_le_right le_rfl).trans (by rw [Relation.comp_assoc]; exact comp_mono le_rfl hUm))
              ((comp_mono inf_le_left le_rfl).trans Relation.eq_comp.le)
        _ = ((U° ≫ (⊤ : _root_.Rel B B)) ≫ Q) ⊓ M.mem B := by rw [Relation.comp_assoc]
        _ ≤ ((U° ≫ (⊤ : _root_.Rel B B)) ⊓ M.mem B ≫ Q°) ≫ Q := modular _ _ _
        _ ≤ (M.mem B ≫ Q°) ≫ Q := comp_mono inf_le_right le_rfl
        _ = M.mem B ≫ Q° ≫ Q := Relation.comp_assoc ..
        _ ≤ M.mem B ≫ Q := comp_mono le_rfl hQQ
    calc U = (U ≫ 𝟙 (F.F B)) ⊓ U := by rw [Relation.comp_eq, inf_idem]
      _ ≤ U ≫ (𝟙 (F.F B) ⊓ U° ≫ U) := modular' _ _ _
      _ ≤ S ≫ (𝟙 (F.F B) ⊓ rdiv (M.mem B ≫ Q) (M.mem B)) := comp_mono hUS (le_inf inf_le_left hG)
      _ ≤ S ≫ F.map Q := comp_mono le_rfl (M.all hQ)
  key _ (calc (𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S ≤ 𝟙 B ≫ S := comp_mono inf_le_left le_rfl
      _ = S := Relation.eq_comp)
    (calc ((𝟙 B ⊓ (⊤ : _root_.Rel B C) ≫ W) ≫ S) ≫ M.mem B ≤ (((⊤ : _root_.Rel B C) ≫ W) ≫ S) ≫ M.mem B :=
          comp_mono (comp_mono inf_le_right le_rfl) le_rfl
      _ = (⊤ : _root_.Rel B C) ≫ W ≫ S ≫ M.mem B := by simp only [Relation.comp_assoc]
      _ ≤ (⊤ : _root_.Rel B C) ≫ (⊤ : _root_.Rel C B) ≫ Q := comp_mono le_rfl hW
      _ = ((⊤ : _root_.Rel B C) ≫ (⊤ : _root_.Rel C B)) ≫ Q := (Relation.comp_assoc ..).symm
      _ ≤ (⊤ : _root_.Rel B B) ≫ Q := comp_mono le_top le_rfl)

/-- **Theorem 6.3**, its induction principle (companion (6.5d), p.149): when `S ∋` is inductive, a coreflexive `Q` that
    holds wherever `S` sends every member into `Q` holds everywhere; the test relation is `⊤ Q / (S ∋)`. -/
theorem thm63_induction (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {Q : _root_.Rel B B} (hQ : Q ≤ 𝟙 B)
    (hclosed : ∀ P : _root_.Rel B B, P ≤ 𝟙 B → P ≫ S ≤ S ≫ F.map Q → P ≤ Q) : 𝟙 B ≤ Q :=
  id_le_of_top_le hQ <| hind (W := .of B) ((⊤ : _root_.Rel B B) ≫ Q) <|
    calc rdiv ((⊤ : _root_.Rel B B) ≫ Q) (S ≫ M.mem B)
        ≤ (⊤ : _root_.Rel B B) ≫ (𝟙 B ⊓ (⊤ : _root_.Rel B B) ≫ rdiv ((⊤ : _root_.Rel B B) ≫ Q) (S ≫ M.mem B)) :=
          le_top_ran _
      _ ≤ (⊤ : _root_.Rel B B) ≫ Q :=
          comp_mono le_rfl (hclosed _ inf_le_left (membership_step M S hQ _ ((galois_rdiv _).l_u_le _)))

/-- **Theorem 6.3**, uniqueness as an inequality (p.149): when `S ∋` is inductive, a solution of `X = S F(X) R` lies
    below every `Y` with `S F(Y) R ≤ Y`; induction on `Q = 𝟙 ⊓ Y / X`. -/
theorem thm63_le (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {R : _root_.Rel (F.F A) A}
    {X Y : _root_.Rel B A} (hX : X = hyloStep F.toMonoRelator S R X) (hY : hyloStep F.toMonoRelator S R Y ≤ Y) :
    X ≤ Y :=
  have hQX : (𝟙 B ⊓ rdiv Y X) ≫ X ≤ Y := (comp_mono inf_le_right le_rfl).trans ((galois_rdiv X).l_u_le Y)
  have h := thm63_induction M S hind (Q := 𝟙 B ⊓ rdiv Y X) inf_le_left fun P hP hPS => le_inf hP <|
    (galois_rdiv X _ _).1 <|
    calc P ≫ X = P ≫ S ≫ F.map X ≫ R := congrArg (P ≫ ·) hX
      _ = (P ≫ S) ≫ F.map X ≫ R := (Relation.comp_assoc ..).symm
      _ ≤ (S ≫ F.map (𝟙 B ⊓ rdiv Y X)) ≫ F.map X ≫ R := comp_mono hPS le_rfl
      _ = S ≫ F.map ((𝟙 B ⊓ rdiv Y X) ≫ X) ≫ R := by rw [← F.map_comp]; simp only [Relation.comp_assoc]
      _ ≤ S ≫ F.map Y ≫ R := comp_mono le_rfl (comp_mono (F.map_mono hQX) le_rfl)
      _ ≤ Y := hY
  calc X = 𝟙 B ≫ X := Relation.eq_comp.symm
    _ ≤ rdiv Y X ≫ X := comp_mono (h.trans inf_le_right) le_rfl
    _ ≤ Y := (galois_rdiv X).l_u_le Y

/-- **Theorem 6.3** (B&dM p.149): if `S ∋` is inductive, `X = S F(X) R` has at most one solution. -/
theorem thm63_unique (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {R : _root_.Rel (F.F A) A}
    {X Y : _root_.Rel B A} (hX : X = hyloStep F.toMonoRelator S R X) (hY : Y = hyloStep F.toMonoRelator S R Y) :
    X = Y :=
  le_antisymm (thm63_le M S hind hX hY.ge) (thm63_le M S hind hY hX.ge)

/-- **Theorem 6.3**, entire half (p.149): if `S ∋` is inductive and `S`, `R` are entire, every `X` with `S F(X) R ≤ X` is
    entire; induction on `Q = 𝟙 ⊓ X ⊤`, then the modular law turns `𝟙 ≤ X ⊤` into `𝟙 ≤ X X°`. -/
theorem thm63_entire (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) {R : _root_.Rel (F.F A) A}
    (hS : 𝟙 B ≤ S ≫ S°) (hR : 𝟙 (F.F A) ≤ R ≫ R°) {X : _root_.Rel B A} (hX : hyloStep F.toMonoRelator S R X ≤ X) :
    𝟙 B ≤ X ≫ X° :=
  have hRtop : (⊤ : _root_.Rel (F.F A) B) ≤ R ≫ (⊤ : _root_.Rel A B) :=
    calc (⊤ : _root_.Rel (F.F A) B) = 𝟙 (F.F A) ≫ ⊤ := Relation.eq_comp.symm
      _ ≤ (R ≫ R°) ≫ ⊤ := comp_mono hR le_rfl
      _ = R ≫ R° ≫ ⊤ := Relation.comp_assoc ..
      _ ≤ R ≫ (⊤ : _root_.Rel A B) := comp_mono le_rfl le_top
  have h := thm63_induction M S hind (Q := 𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B)) inf_le_left fun P hP hPS => le_inf hP <|
    calc P = P ≫ 𝟙 B := Relation.comp_eq.symm
      _ ≤ P ≫ S ≫ S° := comp_mono le_rfl hS
      _ = (P ≫ S) ≫ S° := (Relation.comp_assoc ..).symm
      _ ≤ (S ≫ F.map (𝟙 B ⊓ X ≫ (⊤ : _root_.Rel A B))) ≫ S° := comp_mono hPS le_rfl
      _ ≤ (S ≫ F.map (X ≫ (⊤ : _root_.Rel A B))) ≫ S° := comp_mono (comp_mono le_rfl (F.map_mono inf_le_right)) le_rfl
      _ = S ≫ F.map X ≫ F.map (⊤ : _root_.Rel A B) ≫ S° := by rw [← F.map_comp]; simp only [Relation.comp_assoc]
      _ ≤ S ≫ F.map X ≫ (⊤ : _root_.Rel (F.F A) B) := comp_mono le_rfl (comp_mono le_rfl le_top)
      _ ≤ S ≫ F.map X ≫ R ≫ (⊤ : _root_.Rel A B) := comp_mono le_rfl (comp_mono le_rfl hRtop)
      _ = hyloStep F.toMonoRelator S R X ≫ (⊤ : _root_.Rel A B) := by simp only [hyloStep, Relation.comp_assoc]
      _ ≤ X ≫ (⊤ : _root_.Rel A B) := comp_mono hX le_rfl
  calc 𝟙 B ≤ (X ≫ (⊤ : _root_.Rel A B)) ⊓ 𝟙 B := le_inf (h.trans inf_le_right) le_rfl
    _ ≤ X ≫ ((⊤ : _root_.Rel A B) ⊓ X° ≫ 𝟙 B) := modular' _ _ _
    _ ≤ X ≫ X° := comp_mono le_rfl (inf_le_right.trans Relation.comp_eq.le)

/-- **Theorem 6.3** (B&dM p.149): if `S ∋` is inductive, `X = S F(X) R` has the one solution `μX. S F(X) R`
    (Knaster–Tarski for existence, `thm63_unique`), entire when `S` and `R` are (`thm63_entire`). -/
theorem thm63 (S : _root_.Rel B (F.F B))
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (S ≫ M.mem B)) (R : _root_.Rel (F.F A) A) :
    (∀ Y, Y = hyloStep F.toMonoRelator S R Y ↔ Y = mu (hyloStep F.toMonoRelator S R)) ∧
      (𝟙 B ≤ S ≫ S° → 𝟙 (F.F A) ≤ R ≫ R° →
        𝟙 B ≤ mu (hyloStep F.toMonoRelator S R) ≫ (mu (hyloStep F.toMonoRelator S R))°) :=
  ⟨fun _ => ⟨fun hY => thm63_unique M S hind hY (hyloStep_mu _ S R).symm,
      fun hY => hY ▸ (hyloStep_mu _ S R).symm⟩,
    fun hS hR => thm63_entire M S hind hS hR (hyloStep_mu _ S R).le⟩

/-- Corollary 6.2, simple half (companion (6.5e), p.149): when `X = g F(X) f`, `g` and `f` are simple and `Y° X ≤ 𝟙`,
    then `(g F(Y) f)° X ≤ 𝟙`. -/
theorem cor62_simple {g : _root_.Rel B (F.F B)} {f : _root_.Rel (F.F A) A} {X Y : _root_.Rel B A}
    (hX : X = hyloStep F.toMonoRelator g f X) (hg : g° ≫ g ≤ 𝟙 (F.F B)) (hf : f° ≫ f ≤ 𝟙 A) (hY : Y° ≫ X ≤ 𝟙 A) :
    (hyloStep F.toMonoRelator g f Y)° ≫ X ≤ 𝟙 A :=
  calc (hyloStep F.toMonoRelator g f Y)° ≫ X = (g ≫ F.map Y ≫ f)° ≫ g ≫ F.map X ≫ f := congrArg (_ ≫ ·) hX
    _ = f° ≫ (F.map Y)° ≫ (g° ≫ g) ≫ F.map X ≫ f := by simp only [Relation.flip_comp, Relation.comp_assoc]
    _ ≤ f° ≫ (F.map Y)° ≫ 𝟙 (F.F B) ≫ F.map X ≫ f := comp_mono le_rfl (comp_mono le_rfl (comp_mono hg le_rfl))
    _ = f° ≫ F.map Y° ≫ F.map X ≫ f := by rw [Relation.eq_comp, F.map_recip]
    _ = f° ≫ F.map (Y° ≫ X) ≫ f := by rw [← F.map_comp, Relation.comp_assoc]
    _ ≤ f° ≫ F.map (𝟙 A) ≫ f := comp_mono le_rfl (comp_mono (F.map_mono hY) le_rfl)
    _ = f° ≫ f := by rw [F.map_id, Relation.eq_comp]
    _ ≤ 𝟙 A := hf

/-- **Corollary 6.2** (B&dM p.149): if `g ∋` is inductive and `g`, `f` are maps, a solution of `X = g F(X) f` is a map:
    entire by `thm63_entire`, simple by `thm63_le` against `Y = X ⊓ (𝟙 / X)°` (Ex 6.10). -/
theorem cor62 {g : _root_.Rel B (F.F B)} {f : _root_.Rel (F.F A) A}
    (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (g ≫ M.mem B))
    (hgE : 𝟙 B ≤ g ≫ g°) (hgS : g° ≫ g ≤ 𝟙 (F.F B)) (hfE : 𝟙 (F.F A) ≤ f ≫ f°) (hfS : f° ≫ f ≤ 𝟙 A)
    {X : _root_.Rel B A} (hX : X = hyloStep F.toMonoRelator g f X) : 𝟙 B ≤ X ≫ X° ∧ X° ≫ X ≤ 𝟙 A :=
  have hYX : (X ⊓ (rdiv (𝟙 A) X)°)° ≫ X ≤ 𝟙 A :=
    (comp_mono (recip_mono inf_le_right) le_rfl).trans ((galois_rdiv X).l_u_le _)
  have hY : hyloStep F.toMonoRelator g f (X ⊓ (rdiv (𝟙 A) X)°) ≤ X ⊓ (rdiv (𝟙 A) X)° :=
    le_inf ((comp_mono le_rfl (comp_mono (F.map_mono inf_le_left) le_rfl)).trans hX.ge)
      (recip_mono ((galois_rdiv X _ _).1 (cor62_simple hX hgS hfS hYX)))
  ⟨thm63_entire M g hind hgE hfE hX.ge,
    (galois_rdiv X _ _).2 (recip_mono ((thm63_le M g hind hX hY).trans inf_le_right))⟩

/-- The set model's bridge from Lean's well-foundedness to `Inductive`: with `Acc` at every point, `Z / R ≤ Z` gives
    `Z` at `a` from `Z` at every `x` with `R a x`, so `Z = ⊤` by induction on `Acc`. -/
theorem inductive_of_acc {R : _root_.Rel B B} (wf : ∀ a, Acc (fun x a => R a x) a) :
    DivisionAllegory.Inductive (C := RelObj) (X := .of B) R := fun Z hZ w a _ =>
  Acc.rec (motive := fun a _ => Z w a) (fun a _ ih => hZ w a fun x hx => ih x hx) (wf a)

/-- **`hyloUP`** (B&dM 2.10 for `c = α°`): Theorem 6.3 when `c ∋` has no infinite descent (`Acc` at every point),
    through `inductive_of_acc`. -/
theorem hyloUP (c : _root_.Rel A (F.F A)) (h : _root_.Rel (F.F B) B)
    (wf : ∀ a, Acc (fun x a => ∃ s, c a s ∧ M.mem A s x) a) (X : _root_.Rel A B) :
    X = hyloStep F.toMonoRelator c h X ↔ X = mu (hyloStep F.toMonoRelator c h) :=
  (thm63 M c (inductive_of_acc wf) h).1 X

end Theorem63

section Hylo
variable {A B : Type} (M : MonoRelator) (c : _root_.Rel A (M.F A)) (h : _root_.Rel (M.F B) B)

/-- **`hyloInd`**: induction on `μX. c F(X) h` itself (Knaster–Tarski), not Theorem 6.3's induction: it needs no
    well-foundedness and reaches only the points of `μ`. `P` holds at `a` once it holds, with the value in `μ`, at every point
    `F` reaches from `c a`; only monotonicity of `F(R)` is used (no well-foundedness, so cycles are allowed). -/
theorem hyloInd (P : A → B → Prop)
    (hP : ∀ a s t b, c a s → M.map (fun a b => mu (hyloStep M c h) a b ∧ P a b) s t → h t b → P a b)
    {a : A} {b : B} (hv : mu (hyloStep M c h) a b) : P a b :=
  have hY : hyloStep M c h (fun a b => mu (hyloStep M c h) a b ∧ P a b) ≤ fun a b => mu (hyloStep M c h) a b ∧ P a b :=
    fun a b ⟨s, hs, t, ht, hh⟩ =>
      ⟨(Iff.of_eq (congrFun (congrFun (hyloStep_mu M c h) a) b)).1
        ⟨s, hs, t, (M.map_mono (fun _ _ h => h.1)) _ _ ht, hh⟩, hP a s t b hs ht hh⟩
  ((mu_le hY) a b hv).2

end Hylo

section HyloFusion
variable {A B B' : Type} (M : Relator) (c : _root_.Rel A (M.F A))

/-- **`hyloLax`** (lax fusion, B&dM p.260): `F(T) h ≤ h' T ⟹ μX. c F(X) h ≤ (μX. c F(X) h') T`, for `T : B' → B`. The right
    side is a prefixed point of `X ↦ c F(X) h`: `c F(μ' T) h = c F(μ') F(T) h ≤ c F(μ') h' T = μ' T`. -/
theorem hyloLax (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B' B) (hT : M.map T ≫ h ≤ h' ≫ T) :
    mu (hyloStep M.toMonoRelator c h) ≤ mu (hyloStep M.toMonoRelator c h') ≫ T :=
  mu_le <|
    calc hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h') ≫ T)
        = c ≫ M.map (mu (hyloStep M.toMonoRelator c h')) ≫ M.map T ≫ h := by
          rw [hyloStep, ← M.map_comp, Relation.comp_assoc]
      _ ≤ c ≫ M.map (mu (hyloStep M.toMonoRelator c h')) ≫ h' ≫ T := comp_mono le_rfl (comp_mono le_rfl hT)
      _ = hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h')) ≫ T := by
          simp only [hyloStep, Relation.comp_assoc]
      _ = mu (hyloStep M.toMonoRelator c h') ≫ T := by rw [hyloStep_mu]

/-- **`hyloFusion`**: `h T = F(T) h' ⟹ (μX. c F(X) h) T = μX. c F(X) h'`, for `T : B → B'`, under the premises of
    `hyloUP` (it is the uniqueness of the solution that gives `⊒`). `(μ T)` is a fixed point of `X ↦ c F(X) h'` by
    `F(μ T) = F(μ) F(T)` and `hyloStep_mu`. -/
theorem hyloFusion (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B B') (hT : h ≫ T = M.map T ≫ h')
    (N : Membership M) (wf : ∀ a, Acc (fun x a => ∃ s, c a s ∧ N.mem A s x) a) :
    mu (hyloStep M.toMonoRelator c h) ≫ T = mu (hyloStep M.toMonoRelator c h') :=
  (hyloUP N c h' wf _).1 <| Eq.symm <|
    calc hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h) ≫ T)
        = c ≫ M.map (mu (hyloStep M.toMonoRelator c h)) ≫ M.map T ≫ h' := by
          rw [hyloStep, ← M.map_comp, Relation.comp_assoc]
      _ = c ≫ M.map (mu (hyloStep M.toMonoRelator c h)) ≫ h ≫ T := by rw [hT]
      _ = hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h)) ≫ T := by
          simp only [hyloStep, Relation.comp_assoc]
      _ = mu (hyloStep M.toMonoRelator c h) ≫ T := by rw [hyloStep_mu]

end HyloFusion

/-! ### The initial algebra of a relator -/

-- declares into `Rel.Core.Rel`, beside `graph_recip_graph`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false in
/-- A graph is a map: entire `𝟙 ≤ f f°` and simple `f° f ≤ 𝟙`. -/
theorem Rel.graph_map {α β : Type} (f : α → β) : 𝟙 α ≤ graph f ≫ (graph f)° ∧ (graph f)° ≫ graph f ≤ 𝟙 β :=
  ⟨fun a _ h => h ▸ (graph_recip_graph f f a a).2 rfl, fun _ _ ⟨_, h1, h2⟩ => (h1 : _ = _).trans (h2 : _ = _).symm⟩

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
/-- `f° f = 𝟙` for a surjective `f` (the set model's reading of `f` split epi). -/
theorem Rel.recip_comp_graph_of_surjective {α β : Type} {f : α → β} (hf : Function.Surjective f) :
    (graph f)° ≫ graph f = 𝟙 β :=
  funext fun b => funext fun b' => propext ⟨fun ⟨_, h1, h2⟩ => (h1 : b = _).trans (h2 : b' = _).symm,
    fun h => let ⟨a, ha⟩ := hf b; ⟨a, (ha.symm : b = f a), ((ha.trans h).symm : b' = f a)⟩⟩

/-- An initial `F`-algebra (B&dM 6.1): `α : F(A) → A` such that `α X = F(X) h` has the one solution `⦇h⦈`, the
    hylomorphism `μX. α° F(X) h` (B&dM 6.2). Fields over `MonoRelator`, as `hyloUP`, so the lax power relator fits. -/
structure InitialAlgebra (M : MonoRelator) (A : Type) where
  alpha : M.F A → A
  fold_up {B : Type} (h : _root_.Rel (M.F B) B) (X : _root_.Rel A B) :
    graph alpha ≫ X = M.map X ≫ h ↔ X = mu (hyloStep M (graph alpha)° h)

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
  fold_up h X := Iff.trans
    ⟨fun e => calc X = ((graph alpha)° ≫ graph alpha) ≫ X := by rw [surj, Relation.eq_comp]
        _ = (graph alpha)° ≫ M.map X ≫ h := by rw [Relation.comp_assoc, e]
        _ = hyloStep M.toMonoRelator (graph alpha)° h X := rfl,
     fun e => calc graph alpha ≫ X = graph alpha ≫ hyloStep _ (graph alpha)° h X := congrArg (graph alpha ≫ ·) e
        _ = (graph alpha ≫ (graph alpha)°) ≫ M.map X ≫ h := (Relation.comp_assoc ..).symm
        _ = M.map X ≫ h := by rw [inj, Relation.eq_comp]⟩
    (hyloUP N (graph alpha)° h wf X)

variable {M : MonoRelator} {A B : Type} (I : InitialAlgebra M A)

/-- Cancellation (B&dM 6.1 at `X = ⦇h⦈`): `α ⦇h⦈ = F(⦇h⦈) h`. -/
theorem fold_cancel (h : _root_.Rel (M.F B) B) : graph I.alpha ≫ I.fold h = M.map (I.fold h) ≫ h := (I.fold_up h _).2 rfl

variable {R : Relator} (I : InitialAlgebra R.toMonoRelator A)

/-- Reflection (B&dM 6.1 at `h = α`): `⦇α⦈ = 𝟙`, since `α 𝟙 = F(𝟙) α`. -/
theorem fold_alpha : I.fold (graph I.alpha) = 𝟙 A :=
  Eq.symm <| (I.fold_up _ _).1 <|
    calc graph I.alpha ≫ 𝟙 A = graph I.alpha := Relation.comp_eq
      _ = 𝟙 _ ≫ graph I.alpha := Relation.eq_comp.symm
      _ = R.map (𝟙 A) ≫ graph I.alpha := by rw [R.map_id]

/-- Fusion (B&dM 6.1, the fusion law): `h T = F(T) h' ⟹ ⦇h⦈ T = ⦇h'⦈`, by the universal property at `⦇h⦈ T`. -/
theorem fold_fusion {B' : Type} (h : _root_.Rel (R.F B) B) (h' : _root_.Rel (R.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T = R.map T ≫ h') : I.fold h ≫ T = I.fold h' :=
  (I.fold_up h' _).1 <|
    calc graph I.alpha ≫ I.fold h ≫ T = (graph I.alpha ≫ I.fold h) ≫ T := (Relation.comp_assoc ..).symm
      _ = (R.map (I.fold h) ≫ h) ≫ T := by rw [I.fold_cancel]
      _ = R.map (I.fold h) ≫ R.map T ≫ h' := by rw [Relation.comp_assoc, hT]
      _ = R.map (I.fold h ≫ T) ≫ h' := by rw [← Relation.comp_assoc, R.map_comp]

open PowerAllegory in
/-- **(5.12)** (B&dM p.121, cata-map-calc): `Λ⦇h⦈ = ⦇Λ(F(∋) h)⦈`, by the universal property: absorption turns the
    cancellation `α ⦇h⦈ = F(⦇h⦈) h` into `α Λ⦇h⦈ = F(Λ⦇h⦈) Λ(F(∋) h)`, `α` and `F(Λ⦇h⦈)` being maps. -/
theorem lam_fold (h : _root_.Rel (R.F B) B) :
    (lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold h) : _root_.Rel A (Set B)) =
      I.fold (lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ h)) :=
  ((I.fold_up _ _).1 <|
    calc graph I.alpha ≫ lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold h)
        = lam (C := RelObj) (X := .of (R.F A)) (Y := .of B) (graph I.alpha ≫ I.fold h) :=
          comp_Λ_of_map (C := RelObj) (W := .of (R.F A)) (X := .of A) (Y := .of B) (Rel.graph_map _).1 (Rel.graph_map _).2 _
      _ = lam (C := RelObj) (X := .of (R.F A)) (Y := .of B) (R.map (I.fold h) ≫ h) := by rw [I.fold_cancel]
      _ = lam (C := RelObj) (X := .of (R.F A)) (Y := .of B)
            (R.map (lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold h) ≫ mem (C := RelObj) (.of B)) ≫ h) := by
          rw [show (lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold h) ≫ mem (C := RelObj) (.of B) : _root_.Rel A B) =
            I.fold h from Λ_eps_eq (C := RelObj) (X := .of A) (Y := .of B) _]
      _ = lam (C := RelObj) (X := .of (R.F A)) (Y := .of B)
            (R.map (lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold h)) ≫ R.map (mem (C := RelObj) (.of B)) ≫ h) := by
          rw [← Relation.comp_assoc, R.map_comp]
      _ = R.map (lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold h)) ≫
            lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ h) :=
          (comp_Λ_of_map (C := RelObj) (W := .of (R.F A)) (X := .of (R.F (Set B))) (Y := .of B)
            (R.map_entire (PowerAllegory.lam_entire (C := RelObj) (X := .of A) (Y := .of B) _))
            (R.map_simple (PowerAllegory.lam_simple (C := RelObj) (X := .of A) (Y := .of B) _)) _).symm)

/-- Lax fusion below the fold (B&dM (6.5), p.150): `h T ≤ F(T) h' ⟹ ⦇h⦈ T ≤ ⦇h'⦈`; `⦇h'⦈ / T` is a prefixed point. -/
theorem fold_comp_le {B' : Type} (h : _root_.Rel (R.F B) B) (h' : _root_.Rel (R.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T ≤ R.map T ≫ h') : I.fold h ≫ T ≤ I.fold h' :=
  (galois_rdiv T _ _).2 <| mu_le <| (galois_rdiv T _ _).1 <|
    calc hyloStep R.toMonoRelator (graph I.alpha)° h (rdiv (I.fold h') T) ≫ T
        = (graph I.alpha)° ≫ R.map (rdiv (I.fold h') T) ≫ h ≫ T := by simp only [hyloStep, Relation.comp_assoc]
      _ ≤ (graph I.alpha)° ≫ R.map (rdiv (I.fold h') T) ≫ R.map T ≫ h' := comp_mono le_rfl (comp_mono le_rfl hT)
      _ = (graph I.alpha)° ≫ R.map (rdiv (I.fold h') T ≫ T) ≫ h' := by
          rw [← R.map_comp]; simp only [Relation.comp_assoc]
      _ ≤ (graph I.alpha)° ≫ R.map (I.fold h') ≫ h' :=
          comp_mono le_rfl (comp_mono (R.map_mono ((galois_rdiv T).l_u_le _)) le_rfl)
      _ = I.fold h' := hyloStep_mu _ _ _

/-- The hylomorphism bound (B&dM §6.3, `⦇S⦈° ⦇T⦈ = μX. S° F(X) T`, its `≤` half): a prefixed point `S° F(X) T ≤ X` bounds
    `⦇S⦈° ⦇T⦈`; `⦇S⦈° \ X` is a prefixed point of `⦇T⦈`'s step, as `⦇S⦈° α° = S° F(⦇S⦈°)`. -/
theorem recip_fold_comp_fold_le {B' : Type} (S : _root_.Rel (R.F B) B) (T : _root_.Rel (R.F B') B') (X : _root_.Rel B B')
    (hX : S° ≫ R.map X ≫ T ≤ X) : (I.fold S)° ≫ I.fold T ≤ X :=
  (galois_ldiv (I.fold S)° _ _).2 <| mu_le <| (galois_ldiv (I.fold S)° _ _).1 <|
    calc (I.fold S)° ≫ hyloStep R.toMonoRelator (graph I.alpha)° T (ldiv (I.fold S)° X)
        = (graph I.alpha ≫ I.fold S)° ≫ R.map (ldiv (I.fold S)° X) ≫ T := by
          simp only [hyloStep, Relation.flip_comp, Relation.comp_assoc]
      _ = S° ≫ R.map (I.fold S)° ≫ R.map (ldiv (I.fold S)° X) ≫ T := by
          rw [I.fold_cancel]; simp only [Relation.flip_comp, R.map_recip, Relation.comp_assoc]
      _ = S° ≫ R.map ((I.fold S)° ≫ ldiv (I.fold S)° X) ≫ T := by rw [← R.map_comp]; simp only [Relation.comp_assoc]
      _ ≤ S° ≫ R.map X ≫ T := comp_mono le_rfl (comp_mono (R.map_mono ((galois_ldiv (I.fold S)°).l_u_le X)) le_rfl)
      _ ≤ X := hX

/-- Lambek's lemma, its injective half: `α α° ≤ 𝟙`, since `α ⦇F(α)⦈ = F(⦇F(α)⦈ α) = F(⦇α⦈) = 𝟙` and `α° ≤ ⦇F(α)⦈`. -/
theorem alpha_comp_recip_le : graph I.alpha ≫ (graph I.alpha)° ≤ 𝟙 (R.F A) :=
  have hg : I.fold (R.map (graph I.alpha)) ≫ graph I.alpha = 𝟙 A := (I.fold_fusion _ _ _ rfl).trans I.fold_alpha
  have hag : graph I.alpha ≫ I.fold (R.map (graph I.alpha)) = 𝟙 (R.F A) :=
    calc graph I.alpha ≫ I.fold (R.map (graph I.alpha))
        = R.map (I.fold (R.map (graph I.alpha))) ≫ R.map (graph I.alpha) := I.fold_cancel _
      _ = R.map (I.fold (R.map (graph I.alpha)) ≫ graph I.alpha) := R.map_comp _ _
      _ = 𝟙 (R.F A) := by rw [hg, R.map_id]
  have hS : (graph I.alpha)° ≫ graph I.alpha ≤ 𝟙 A := fun _ _ ⟨_, h1, h2⟩ => (h1 : _ = _).trans (h2 : _ = _).symm
  calc graph I.alpha ≫ (graph I.alpha)° ≤ graph I.alpha ≫ I.fold (R.map (graph I.alpha)) := comp_mono le_rfl <|
        calc (graph I.alpha)° = (graph I.alpha)° ≫ 𝟙 (R.F A) := Relation.comp_eq.symm
          _ = (graph I.alpha)° ≫ graph I.alpha ≫ I.fold (R.map (graph I.alpha)) := by rw [hag]
          _ = ((graph I.alpha)° ≫ graph I.alpha) ≫ I.fold (R.map (graph I.alpha)) := (Relation.comp_assoc ..).symm
          _ ≤ 𝟙 A ≫ I.fold (R.map (graph I.alpha)) := comp_mono hS le_rfl
          _ = I.fold (R.map (graph I.alpha)) := Relation.eq_comp
    _ = 𝟙 (R.F A) := hag

/-- **B&dM p.148**, "the central result": `α° ∋` is inductive. Given `Z / (α° ∋) ≤ Z`, the largest `V` with `⊤ V ≤ Z`
    (`V = ⊤ \ Z`) has `α° F(V) α ≤ V` by lax naturality of `∋`, so `𝟙 = ⦇α⦈ ≤ V`; only `lax` is used. -/
theorem alpha_member_inductive (N : Membership R) :
    DivisionAllegory.Inductive (C := RelObj) (X := .of A) ((graph I.alpha)° ≫ N.mem A) := fun {W} Z hZ =>
  have hV : (⊤ : _root_.Rel W.carrier A) ≫ ldiv (⊤ : _root_.Rel W.carrier A) Z ≤ Z := (galois_ldiv _).l_u_le _
  have hid : 𝟙 A ≤ ldiv (⊤ : _root_.Rel W.carrier A) Z :=
    calc 𝟙 A = I.fold (graph I.alpha) := I.fold_alpha.symm
      _ ≤ ldiv (⊤ : _root_.Rel W.carrier A) Z := mu_le <| (galois_ldiv _ _ _).1 <| le_trans ((galois_rdiv ((graph I.alpha)° ≫ N.mem A) _ Z).1 <|
          calc ((⊤ : _root_.Rel W.carrier A) ≫ hyloStep R.toMonoRelator (graph I.alpha)° (graph I.alpha) (ldiv (⊤ : _root_.Rel W.carrier A) Z)) ≫ (graph I.alpha)° ≫ N.mem A
              = (⊤ : _root_.Rel W.carrier A) ≫ (graph I.alpha)° ≫ R.map (ldiv (⊤ : _root_.Rel W.carrier A) Z) ≫ (graph I.alpha ≫ (graph I.alpha)°) ≫ N.mem A := by
                simp only [hyloStep, Relation.comp_assoc]
            _ ≤ (⊤ : _root_.Rel W.carrier A) ≫ (graph I.alpha)° ≫ R.map (ldiv (⊤ : _root_.Rel W.carrier A) Z) ≫ 𝟙 (R.F A) ≫ N.mem A :=
                comp_mono le_rfl (comp_mono le_rfl (comp_mono le_rfl (comp_mono I.alpha_comp_recip_le le_rfl)))
            _ = (⊤ : _root_.Rel W.carrier A) ≫ (graph I.alpha)° ≫ R.map (ldiv (⊤ : _root_.Rel W.carrier A) Z) ≫ N.mem A := by rw [Relation.eq_comp]
            _ ≤ (⊤ : _root_.Rel W.carrier A) ≫ (graph I.alpha)° ≫ N.mem A ≫ ldiv (⊤ : _root_.Rel W.carrier A) Z := comp_mono le_rfl (comp_mono le_rfl (N.lax _))
            _ = ((⊤ : _root_.Rel W.carrier A) ≫ (graph I.alpha)° ≫ N.mem A) ≫ ldiv (⊤ : _root_.Rel W.carrier A) Z := by simp only [Relation.comp_assoc]
            _ ≤ (⊤ : _root_.Rel W.carrier A) ≫ ldiv (⊤ : _root_.Rel W.carrier A) Z := comp_mono le_top le_rfl
            _ ≤ Z := hV) hZ
  calc (⊤ : _root_.Rel W.carrier A) = ⊤ ≫ 𝟙 A := Relation.comp_eq.symm
    _ ≤ (⊤ : _root_.Rel W.carrier A) ≫ ldiv (⊤ : _root_.Rel W.carrier A) Z := comp_mono le_rfl hid
    _ ≤ Z := hV

variable {B : Type} {h : _root_.Rel (R.F B) B} {f : _root_.Rel B A}

/-- Corollary 6.3 (B&dM p.149): if `h° ∋` is inductive and `h` is surjective, so is `⦇h⦈`: `⦇h⦈°` solves
    `X = h° F(X) α`, which is entire by `thm63_entire`. -/
theorem cor63 (N : Membership R) (hind : DivisionAllegory.Inductive (C := RelObj) (X := .of B) (h° ≫ N.mem B))
    (hR : 𝟙 B ≤ h° ≫ h) : 𝟙 B ≤ (I.fold h)° ≫ I.fold h :=
  thm63_entire N h° hind (R := graph I.alpha) hR (fun s _ hst => ⟨I.alpha s, rfl, hst ▸ rfl⟩) <| le_of_eq <|
    calc h° ≫ R.map (I.fold h)° ≫ graph I.alpha = ((graph I.alpha)° ≫ R.map (I.fold h) ≫ h)° := by
          rw [R.map_recip]; simp only [Relation.flip_comp, Relation.comp_assoc]; rfl
      _ = (I.fold h)° := congrArg flip (hyloStep_mu _ _ _)

/-- `⦇h⦈ f ≤ 𝟙` when `h f ≤ F(f) α`: `fold_comp_le` against `⦇α⦈ = 𝟙`. -/
theorem fold_comp_le_id (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) : I.fold h ≫ f ≤ 𝟙 A :=
  (I.fold_comp_le h (graph I.alpha) f hcomm).trans I.fold_alpha.le

/-- Theorem 6.4, its forward half (B&dM p.150): `h f ≤ F(f) α` and `f` entire give `⦇h⦈ ≤ f°`. -/
theorem thm64_forward (hE : 𝟙 B ≤ f ≫ f°) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) : I.fold h ≤ f° :=
  calc I.fold h = I.fold h ≫ 𝟙 B := Relation.comp_eq.symm
    _ ≤ I.fold h ≫ f ≫ f° := comp_mono le_rfl hE
    _ = (I.fold h ≫ f) ≫ f° := (Relation.comp_assoc ..).symm
    _ ≤ 𝟙 A ≫ f° := comp_mono (I.fold_comp_le_id hcomm) le_rfl
    _ = f° := Relation.eq_comp

/-- Theorem 6.4, its backward half (B&dM p.150): `⦇h⦈` surjective and `⦇h⦈ f ≤ 𝟙` give `f° ≤ ⦇h⦈`. -/
theorem thm64_backward (hsur : 𝟙 B ≤ (I.fold h)° ≫ I.fold h) (hcancel : I.fold h ≫ f ≤ 𝟙 A) : f° ≤ I.fold h :=
  calc f° = f° ≫ 𝟙 B := Relation.comp_eq.symm
    _ ≤ f° ≫ (I.fold h)° ≫ I.fold h := comp_mono le_rfl hsur
    _ = (I.fold h ≫ f)° ≫ I.fold h := by rw [Relation.flip_comp, Relation.comp_assoc]
    _ ≤ 𝟙 A ≫ I.fold h := comp_mono (fun a b hab => (hcancel b a hab).symm) le_rfl
    _ = I.fold h := Relation.eq_comp

/-- Theorem 6.4, the shunting step (B&dM p.150): `h f ≤ F(f) α` with `f` entire gives `h° ≤ f α° F(f°)`. -/
theorem thm64_recip_le (hE : 𝟙 B ≤ f ≫ f°) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) :
    h° ≤ f ≫ (graph I.alpha)° ≫ R.map f° :=
  calc h° ≤ (R.map f ≫ graph I.alpha ≫ f°)° := recip_mono <|
        calc h = h ≫ 𝟙 B := Relation.comp_eq.symm
          _ ≤ h ≫ f ≫ f° := comp_mono le_rfl hE
          _ = (h ≫ f) ≫ f° := (Relation.comp_assoc ..).symm
          _ ≤ (R.map f ≫ graph I.alpha) ≫ f° := comp_mono hcomm le_rfl
          _ = R.map f ≫ graph I.alpha ≫ f° := Relation.comp_assoc ..
    _ = f ≫ (graph I.alpha)° ≫ R.map f° := by
        rw [R.map_recip]; simp only [Relation.flip_comp, Relation.comp_assoc]; rfl

/-- The claim of Theorem 6.4 (B&dM p.150): `h° ∋ ≤ f (α° ∋) f°`, by `thm64_recip_le` and `∋` lax natural. -/
theorem thm64_claim (N : Membership R) (hE : 𝟙 B ≤ f ≫ f°) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha) :
    h° ≫ N.mem B ≤ f ≫ ((graph I.alpha)° ≫ N.mem A) ≫ f° :=
  calc h° ≫ N.mem B ≤ (f ≫ (graph I.alpha)° ≫ R.map f°) ≫ N.mem B := comp_mono (I.thm64_recip_le hE hcomm) le_rfl
    _ = f ≫ (graph I.alpha)° ≫ R.map f° ≫ N.mem B := by simp only [Relation.comp_assoc]
    _ ≤ f ≫ (graph I.alpha)° ≫ N.mem A ≫ f° := comp_mono le_rfl (comp_mono le_rfl (N.lax f°))
    _ = f ≫ ((graph I.alpha)° ≫ N.mem A) ≫ f° := by simp only [Relation.comp_assoc]

/-- **Theorem 6.4** (B&dM p.150): if `h` is surjective, `f` a map and `h f ≤ F(f) α`, then `f° = ⦇h⦈`. `h° ∋` is
    inductive below the conjugate of `α° ∋` (Ex 6.16, p.147), so `⦇h⦈` is surjective (Cor 6.3). -/
theorem thm64 (N : Membership R) (hE : 𝟙 B ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 A) (hcomm : h ≫ f ≤ R.map f ≫ graph I.alpha)
    (hR : 𝟙 B ≤ h° ≫ h) : f° = I.fold h :=
  le_antisymm
    (I.thm64_backward (I.cor63 N (DivisionAllegory.inductive_of_le
      (DivisionAllegory.inductive_conjugate (C := RelObj) (X := .of A) (Y := .of B) hE hS (I.alpha_member_inductive N))
      (I.thm64_claim N hE hcomm)) hR) (I.fold_comp_le_id hcomm))
    (I.thm64_forward hE hcomm)

end InitialAlgebra

/-! ### Thinning over a relator (B&dM §8.1, companion 08-thinning): `Λ`, `∋`, `est`, `thin` are the set model's
`PowerAllegory RelObj`, the relator `F` any `Relator` with an initial algebra. -/

namespace InitialAlgebra
section Thinning
open PowerAllegory DivisionAllegory
variable {R : Relator} {A B : Type} (I : InitialAlgebra R.toMonoRelator A)

/-- **thin-thm81-steps**, **Theorem 8.1** (§8.1.3, p.84): `Q` transitive and `S` preserving it (`F(Q) S ≤ S Q`) give
    `⦇Λ(F(∋) S) thin(Q)⦈ ≤ Λ⦇S⦈ thin(Q)`. By thin-up: `⦇..⦈ ∋ ≤ ⦇S⦈` by lax fusion against `thin(Q) ∋ ≤ ∋` (8.1.3a), and
    `⦇S⦈° ⦇..⦈ ≤ Q° ∋°` by the hylomorphism bound, `Q° ∋°` being a prefixed point (8.1.3b). -/
theorem thinning (S : _root_.Rel (R.F B) B) (Q : _root_.Rel B B) (hQ : Q ≫ Q ≤ Q) (hS : R.map Q ≫ S ≤ S ≫ Q) :
    I.fold (lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S) ≫
        thin (C := RelObj) (mem (C := RelObj) (.of B)) Q) ≤
      lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold S) ≫ thin (C := RelObj) (mem (C := RelObj) (.of B)) Q :=
  (le_lam_comp_thin_iff (C := RelObj) _ _ _).2
    ⟨I.fold_comp_le _ _ _ <|
      calc (lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S) ≫
            thin (C := RelObj) (mem (C := RelObj) (.of B)) Q) ≫ mem (C := RelObj) (.of B)
          ≤ lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S) ≫
            mem (C := RelObj) (.of B) := (Relation.comp_assoc ..).le.trans (comp_mono le_rfl (thin_comp_le (C := RelObj) (mem (C := RelObj) (.of B)) Q))
        _ = R.map (mem (C := RelObj) (.of B)) ≫ S := Λ_eps_eq (C := RelObj) _,
     I.recip_fold_comp_fold_le _ _ _ <|
      calc S° ≫ R.map (Q° ≫ (mem (C := RelObj) (.of B))°) ≫
            lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S) ≫
            thin (C := RelObj) (mem (C := RelObj) (.of B)) Q
          = (R.map Q ≫ S)° ≫ (R.map (mem (C := RelObj) (.of B)))° ≫
            lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S) ≫
            thin (C := RelObj) (mem (C := RelObj) (.of B)) Q := by
            rw [← R.map_comp]; simp only [R.map_recip, Relation.flip_comp, Relation.comp_assoc]
        _ ≤ (S ≫ Q)° ≫ (R.map (mem (C := RelObj) (.of B)))° ≫
            lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S) ≫
            thin (C := RelObj) (mem (C := RelObj) (.of B)) Q := comp_mono (recip_mono hS) le_rfl
        _ = Q° ≫ ((R.map (mem (C := RelObj) (.of B)) ≫ S)° ≫
            lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S)) ≫
            thin (C := RelObj) (mem (C := RelObj) (.of B)) Q := by simp only [Relation.flip_comp, Relation.comp_assoc]
        _ ≤ Q° ≫ (mem (C := RelObj) (.of B))° ≫ thin (C := RelObj) (mem (C := RelObj) (.of B)) Q :=
            comp_mono le_rfl (comp_mono (comp_Λ_recip_le_recip_eps (C := RelObj) _) le_rfl)
        _ ≤ Q° ≫ Q° ≫ (mem (C := RelObj) (.of B))° := comp_mono le_rfl (recip_comp_thin_le (C := RelObj) _ _)
        _ = (Q ≫ Q)° ≫ (mem (C := RelObj) (.of B))° := by simp only [Relation.flip_comp, Relation.comp_assoc]
        _ ≤ Q° ≫ (mem (C := RelObj) (.of B))° := comp_mono (recip_mono hQ) le_rfl⟩

/-- **thin-cor**, **Corollary 8.1** (§8.1.3, p.85): with `𝟙 ≤ Q ≤ R` and `R` transitive, the thinned fold followed by
    `est(R)` is below `Λ⦇S⦈ est(R)`: Theorem 8.1, then thin-intro `thin(Q) est(R) = est(R)`. -/
theorem thinning_est (S : _root_.Rel (R.F B) B) {Q T : _root_.Rel B B} (hQ1 : 𝟙 B ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQT : Q ≤ T)
    (hT : T ≫ T ≤ T) (hS : R.map Q ≫ S ≤ S ≫ Q) :
    I.fold (lam (C := RelObj) (X := .of (R.F (Set B))) (Y := .of B) (R.map (mem (C := RelObj) (.of B)) ≫ S) ≫
        thin (C := RelObj) (mem (C := RelObj) (.of B)) Q) ≫ est (C := RelObj) (Y := .of B) T ≤
      lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold S) ≫ est (C := RelObj) (Y := .of B) T :=
  calc _ ≤ (lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold S) ≫ thin (C := RelObj) (mem (C := RelObj) (.of B)) Q) ≫
        est (C := RelObj) (Y := .of B) T := comp_mono (I.thinning S Q hQ hS) le_rfl
    _ = lam (C := RelObj) (X := .of A) (Y := .of B) (I.fold S) ≫ est (C := RelObj) (Y := .of B) T := by
        rw [Relation.comp_assoc]; exact congrArg _ (est_eq_thin_comp_est (C := RelObj) hQ1 hQT hT).symm

end Thinning
end InitialAlgebra

end Rel.Core
