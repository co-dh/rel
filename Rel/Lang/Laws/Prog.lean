module public import Rel.Lang.Hom

public import Rel.Core.Power



public import Rel.Lang.Laws.AopA5_3
public import Rel.Lang.Laws.Absorb
public import Rel.Lang.Laws.Map
public import Rel.Lang.Laws.EstUnion
public import Rel.Lang.Laws.Bag
public import Rel.Lang.Laws.LamTotal
public import Mathlib.Data.List.Sections public meta import Rel.Lang.Hom public meta import Rel.Core.Allegory public meta import Rel.Core.Power public meta import Rel.Lang.RelAttr public meta import Rel.Lang.Laws.Power public meta import Rel.Lang.Laws.FoldUP public meta import Rel.Lang.Laws.AopA5_3 public meta import Rel.Lang.Laws.Absorb public meta import Rel.Lang.Laws.Map public meta import Rel.Lang.Laws.EstUnion public meta import Rel.Lang.Laws.Bag public meta import Mathlib.Data.List.Sections public import Rel.Core.Along public meta import Rel.Core.Along @[expose] public section
/-! Laws the `Rel.Prelude` calc rows cite, stated on `A ⟶ B = Rel A.El B.El` in the words of `Rel.Lang.Hom`.
A Mathlib or `Rel.Core` lemma joins by `attribute [rel law]`; a missing one is its own point-free lemma here, outside
`Rel.Programs`, because a program module may not declare a law. -/
open Rel Rel.Prog

attribute [rel law] inf_comm inf_le_left inf_le_right le_sup_left le_sup_right inf_of_le_left inf_of_le_right le_antisymm ge_of_eq
  Relation.comp_eq Relation.eq_comp Relation.comp_assoc Relation.flip_comp flip_flip inf_le_inf inf_le_inf_left
  sup_le_sup inf_idem sup_idem le_rfl le_refl le_inf GaloisConnection.monotone_u GaloisConnection.le_u GaloisConnection.l_u_le
  GaloisConnection.le_u_l   GaloisConnection.u_unique
-- the order of an object (`Rel.Lang.Obj.instLinearOrder`) and implication `⇨` are Mathlib's: `cor (· < ·)`, `R ⇨ S`
attribute [rel law] LT.lt LE.le GT.gt GE.ge HImp.himp
-- the Heyting algebra of relations: `R ⇨ ·` is right adjoint to `R ⊓ ·`, so it keeps meets and curries
attribute [rel law] himp_inf_distrib himp_himp
attribute [rel law] Core.Rel.modular Core.Rel.comp_mono Core.Rel.recip_mono Core.Rel.galois_rdiv Core.DistributiveAllegory.sup_comp
  Core.Rel.mu_fix Core.Rel.mu_le Core.Rel.starLinear Core.Rel.compKstarLe Core.Rel.compKstarEqMu
-- division by a composite, and the adjunctions of a map `f` (Freyd §2.31, table 0.1a): `· f ⊣ · f°`, `f° · ⊣ f ·`
attribute [rel law] Core.DivisionAllegory.rdiv_comp Core.Allegory.galois_comp_map Core.Allegory.galois_map_comp
-- dom's laws (Freyd §2.13); `dom ⊣ (· ≫ ⊤)` on the coreflexives gives its order laws `monotone_l`, `l_bot`, `l_sup`
attribute [rel law] Core.Rel.galois_dom_top Core.Allegory.dom_comp_le Core.Allegory.dom_comp_self Core.Allegory.dom_comp_dom
  Core.Allegory.dom_eq_id_of_id_le Core.Allegory.corefl_comp_self Core.Allegory.dom_comp_entire
-- laws the Aop rows of freyd §2.2, §2.3, §4.5, §6.1, §9.4 restate: the lattice, converse, coproduct and division
attribute [rel law] sup_comm sup_assoc inf_assoc inf_bot_eq sdiff_bot sup_sdiff_self_right sdiff_sdiff_left sup_sdiff sup_of_le_left
attribute [rel law] le_of_eq le_trans GaloisConnection.le_u le_top sup_le_sup
  Core.Rel.recip_union Core.Rel.inl_inr_union Core.Rel.inl_junc Core.DivisionAllegory.rdiv_inf Core.DivisionAllegory.rdiv_sup
  Core.DivisionAllegory.ldiv_comp Core.DivisionAllegory.ldiv_inf Core.Rel.galois_ldiv Core.Rel.rpair_fst_eq_rprodMap Core.Rel.rpair_snd_eq_rprodMap
  Core.Rel.rpair_comp_eq_rprodMap Core.Rel.rpair_rprodMap Rel.Prog.rpair_graph_snd Core.BiRelator.prod
-- the list relator `L`, so a calc step may cite `listRelator.map_comp`; `law`: its body is `List.Forall₂`
attribute [rel law] Core.listRelator
-- a relator, its initial algebra and the fold (B&dM 5.1, 6.1); their laws are the fields and the calcs of `Rel.Core.Initial`
attribute [rel] Core.MonoRelator Core.MonoRelator.F Core.MonoRelator.map Core.Relator Core.Relator.toMonoRelator
  Core.InitialAlgebra Core.InitialAlgebra.alpha Core.BiRelator Core.BiRelator.F Core.hyloStep
-- `law`: `fold`'s body reads `graph α`, the graph of a Lean function, which is no Rel vocabulary
attribute [rel law] Core.InitialAlgebra.fold
attribute [rel law] Core.MonoRelator.map_mono Core.Relator.map_id Core.Relator.map_comp Core.Relator.map_recip
  Core.InitialAlgebra.fold_cancel Core.InitialAlgebra.fold_unique Core.InitialAlgebra.fold_alpha Core.InitialAlgebra.fold_fusion
  Core.InitialAlgebra.fold_mutual Core.InitialAlgebra.fold_split
  Core.hyloStep_mono Core.hyloLax Core.hyloFusion Core.InitialAlgebra.greedy Core.InitialAlgebra.fold_simple
  Core.BiRelator.map_comp Core.Rel.simple_comp_rpair Core.Rel.rpair_fst Core.Rel.inr_junc Core.Rel.junc_comp Core.Rel.sumMap_junc
-- the Kleene algebra of endo-relations (`Rel.Core.Fix`): `R∗` is Mathlib's `kstar`, its laws are Mathlib's
attribute [rel law] sup_le one_le_kstar le_kstar kstar_mul_kstar kstar_mono kstar_le_of_mul_le_left kstar_mul_le_kstar
  mul_kstar_le_self kstar_le_of_mul_le_right mul_kstar_le_kstar
-- a body `X ↦ S ∪ R X` is monotone as a join of a constant and a left adjoint (`Core.Rel.mu_prefixed` needs it)
attribute [rel law] Monotone.sup monotone_const GaloisConnection.monotone_l sdiff_le
-- `R ≫ ·` is a left adjoint (`Core.Rel.galois_ldiv`), so it keeps `⊥`: `R ≫ ⊥ = ⊥`, and `⊥` is below every relation
attribute [rel law] GaloisConnection.l_bot bot_le
attribute [rel law] Core.DistributiveAllegory.comp_bot Core.Allegory.comp_inf_le Core.Allegory.inf_comp_le Core.Allegory.modular' Core.DivisionAllegory.rdiv_comp_le GaloisConnection.u_inf
  Core.Allegory.inf_comp_simple_le Core.Allegory.simple_comp_inf
-- the distributive lattice of a distributive allegory's hom-sets, and `R ≫ ·` keeping `⊔` (a left adjoint)
attribute [rel law] sup_bot_eq bot_sup_eq inf_sup_left sup_sup_sup_comm bot_unique GaloisConnection.l_sup

namespace Rel.Prog
variable {A B : Obj}

/-- the order of `Obj.long`: `≤` is `<` or equal; stated at `Obj.long`, not a generic `A`, because a program's `≤`
    there is `Int64`'s own instance, which `rw` does not match against `Obj.instLinearOrder` -/
@[rel law] theorem le_eq_lt_sup_id : ((· ≤ ·) : Obj.long ⟶ Obj.long) = (· < ·) ⊔ 𝟙 := by
  funext a b; exact propext le_iff_lt_or_eq

/-- the order of `Obj.long` is asymmetric: `<` meets `>` nowhere -/
@[rel law] theorem lt_inf_gt_le_bot : ((· < ·) : Obj.long ⟶ Obj.long) ⊓ (· < ·)° ≤ ⊥ := fun _ _ h => lt_asymm h.1 h.2

/-- the order of `Obj.long` is total: `z < t` puts every `y` above `z` or below `t` (`z < y` or `y < t`) -/
@[rel law] theorem ltCotrans :
    (⟨(· < ·), ⊤⟩ : Obj.long ⟶ Obj.long × Obj.long) ≤ ⟨⊤, (· < ·)⟩ ⊔ ⊤ ≫ ⟨𝟙, (· < ·)°⟩ := by
  rintro z ⟨t, y⟩ ⟨h, -⟩
  rcases lt_or_ge z y with h' | h'
  · exact .inl ⟨trivial, h'⟩
  · exact .inr ⟨t, trivial, rfl, lt_of_le_of_lt h' h⟩

/-- The body `X ↦ S ∪ R X` of a linear recursion is monotone, so `Core.Rel.mu_fix` applies to it. -/
@[rel law] theorem linBodyMono (R : A ⟶ A) (S : A ⟶ B) : Monotone fun X : A ⟶ B => S ⊔ R ≫ X :=
  fun _ _ h => sup_le_sup le_rfl (Core.Rel.comp_mono le_rfl h)

/-- The unit of a map (Freyd §2.13): an entire `f` (`dom(f) = 𝟙`) has `𝟙 ⊑ f f°`, the premise of both its adjunctions. -/
@[rel law] theorem idLeOfEntire {f : A ⟶ B} (hf : dom f = 𝟙) : 𝟙 ≤ f ≫ f° := hf.symm.trans_le inf_le_right

/-- Division by a map is composition with its converse (Freyd §2.31): `/ f` and `· f°` are both right adjoint to `· f`. -/
@[rel law] theorem divMap {C : Obj} {f : A ⟶ B} {X : C ⟶ B} (hf : dom f = 𝟙) (hs : f° ≫ f ≤ 𝟙) : X / f = X ≫ f° :=
  (Core.Rel.galois_rdiv f).u_unique (Core.Allegory.galois_comp_map (C := Core.RelObj) (idLeOfEntire hf) hs) fun _ => rfl

/-- Left division by a map's converse is composition with the map (Freyd §2.31): `f° \ ·` and `f ·` are both right
    adjoint to `f° ·`. -/
@[rel law] theorem ldivMap {C : Obj} {f : A ⟶ B} {X : B ⟶ C} (hf : dom f = 𝟙) (hs : f° ≫ f ≤ 𝟙) : f° \ X = f ≫ X :=
  (Core.Rel.galois_ldiv f°).u_unique (Core.Allegory.galois_map_comp (C := Core.RelObj) (idLeOfEntire hf) hs) fun _ => rfl

/-- Freyd.Alg.leftDiv_div (00-laws.typ:107): `S \ (X / W) = (S \ X) / W`, the two divisions commute. -/
@[rel law] theorem ldivRdiv {C D : Obj} (S : A ⟶ B) (X : A ⟶ C) (W : D ⟶ C) :
    S \ (X / W) = S \ X / W :=
  Core.Rel.ext fun _ _ => by
    simp only [Core.Rel.ldiv_apply, Core.Rel.rdiv_apply]
    exact ⟨fun h c hc a ha => h a ha c hc, fun h a ha c hc => h c hc a ha⟩

/-! ### The power allegory (Freyd §2.4): `Λ(R)` the set of the images of `R`, `elems ∋` membership

    The old prelude rows that are cases of these laws are cited, not restated: `lamIdDom` is `lamSimpleEntire` at
    `𝟙`, `lamMemDom` is `lamCompDom` of `lamSimpleEntire elemsSimple` and `lamListMemDom`, `memLaxConv` is
    `memLax` at `R°` after `listRelator.map_recip`, `pComp`/`pConv` are `powerRelator.map_comp`/`map_recip`. -/

section
variable {C D : Obj}

/-- `dom(Λ(R)) = 𝟙` gives every point its array of images. -/
theorem lamDen_total {R : A ⟶ B} (h : dom (Λ R) = 𝟙) (a : A.El) : ∃ ys, Rel.Lang.lamDen R a ys := by
  have ha : dom (Λ R) a a := by rw [h]
  obtain ⟨-, s, ⟨ys, hl, -⟩, -⟩ := ha
  exact ⟨ys, hl⟩

/-- `elems` is a map: every set has its array, and only one. -/
-- `elems` is by definition the graph of `Obj.elems` (its `_den` bridge is `rfl`), so the graph laws apply
@[rel law] theorem elemsEntire : dom (elems : A.P ⟶ A.L) = 𝟙 := Core.Rel.dom_graph Obj.elems

/-- `elems` is simple: one array per set. -/
@[rel law] theorem elemsSimple : (elems : A.P ⟶ A.L)° ≫ elems ≤ 𝟙 := (Core.Rel.graph_map Obj.elems).2

/-- Freyd.Alg.Λ_is_map' (00-laws.typ:375), its simple half: one set per point. The entire half `dom(Λ(R)) = 𝟙`
    holds only for a finite flat target, so a law that needs it takes it as a premise. -/
@[rel law] theorem lamSimple (R : A ⟶ B) : (Λ R)° ≫ Λ R ≤ 𝟙 :=
  fun s t ⟨a, h1, h2⟩ => Rel.Lang.set_ext.2 fun b =>
    ((Rel.Lang.lamSet_iff R a s).1 h1 b).trans ((Rel.Lang.lamSet_iff R a t).1 h2 b).symm

/-- Freyd.Alg.singletonMap_monic (00-laws.typ:385): `Λ(𝟙) Λ(𝟙)° ⊑ 𝟙`. -/
@[rel law] theorem lamIdMonic : Λ (𝟙 : A ⟶ A) ≫ (Λ 𝟙)° ≤ 𝟙 :=
  fun a a' ⟨s, h1, h2⟩ => (((Rel.Lang.lamSet_iff _ a' s).1 h2 a).1 (((Rel.Lang.lamSet_iff _ a s).1 h1 a).2 rfl)).symm

/-- The `_den` bridge of `Λ`: `Λ R = Λᶜ R (Λᶜ m)°`, `Λᶜ` the transpose of the set model `Core.RelObj` and `m = elems ∋`
    (`lamDen_iff`): `Λ R a s` exactly when `s`'s members are `R`'s images of `a`. -/
theorem lam_eq (R : A ⟶ B) : Λ R = (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) R : _root_.Rel A.El (Set B.El)) ≫
    (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋») : _root_.Rel B.P.El (Set B.El))° := by
  funext a s; apply propext
  show _ ↔ ∃ t, t = {b | R a b} ∧ t = {b | (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) s b}
  refine (Rel.Lang.lamSet_iff R a s).trans ⟨fun h => ⟨_, rfl, Set.ext fun b =>
    ((h b).symm.trans (Rel.Lang.elemsDen_memDen s b).symm)⟩, fun ⟨t, ht, e⟩ b => ?_⟩
  subst ht
  exact (Rel.Lang.elemsDen_memDen s b).symm.trans (Set.ext_iff.1 e b).symm

open Core.DivisionAllegory in
/-- The `_den` bridge of `elems`: an array holds every set of at most one member, the premise of
    `Core.PowerAllegory.id_le_lam_comp_recip_lam` (`[]` or `[c]`). -/
theorem lam_elems_subsingleton :
    (CategoryTheory.CategoryStruct.id _ ⊓ (Core.PowerAllegory.mem (C := Core.RelObj) (.of B.El))° \ CategoryTheory.CategoryStruct.id _ / Core.PowerAllegory.mem _ : Core.PowerAllegory.P (C := Core.RelObj) (.of B.El) ⟶ _) ≤
      (Core.PowerAllegory.lam (C := Core.RelObj) (X := .of B.P.El) (elems ≫ «∋»))° ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of B.P.El) (elems ≫ «∋») := by
  rintro s s' ⟨e, h⟩
  subst e
  classical
  change Set B.El at s
  have h' : ∀ c ∈ s, ∀ b ∈ s, b = c := fun c hc b hb => h c hc b hb
  have key : ∀ t : B.P.El, (∀ b, b ∈ t ↔ b ∈ s) → ∃ t : B.P.El, {b | (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) t b} = s :=
    fun t ht => ⟨t, Set.ext fun b => (Rel.Lang.elemsDen_memDen t b).trans (ht b)⟩
  obtain ⟨t, ht⟩ : ∃ t : B.P.El, {b | (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) t b} = s := by
    by_cases hc : ∃ c, c ∈ s
    · obtain ⟨c, hc⟩ := hc
      exact key {c} fun b => Finset.mem_singleton.trans ⟨fun e => e ▸ hc, fun hb => h' c hc b hb⟩
    · exact key ∅ fun b => ⟨fun hb => absurd hb (Finset.notMem_empty b), fun hb => absurd ⟨b, hb⟩ hc⟩
  exact ⟨t, ht.symm, ht.symm⟩

/-- Freyd.Alg.singletonMap_entire, stronger form: `Λ(R)` of a simple `R` has a set at every point, `[]` or the
    one image `[b]` (`Λ(𝟙)` is the case `R = 𝟙`): `Core.PowerAllegory.id_le_lam_comp_recip_lam` at `lam_eq`. -/
@[rel law] theorem lamSimpleEntire {R : A ⟶ B} (hs : R° ≫ R ≤ 𝟙) : dom (Λ R) = 𝟙 :=
  inf_eq_left.2 (by rw [lam_eq]; exact Core.PowerAllegory.id_le_lam_comp_recip_lam hs lam_elems_subsingleton)

/-- Freyd.Alg.Λ_comp_eps: where `Λ(R)` has a set at every point, `Λ(R)∋ = R`
    (`Core.PowerAllegory.lam_comp_recip_lam_comp_eq` at `lam_eq`). -/
@[rel law] theorem lamEps (R : A ⟶ B) (h : dom (Λ R) = 𝟙) : Λ R ≫ (elems ≫ «∋») = R := by
  have h' := inf_eq_left.1 h
  rw [lam_eq] at h' ⊢
  exact Core.PowerAllegory.lam_comp_recip_lam_comp_eq (C := Core.RelObj) (X := .of A.El) (Y := .of B.El)
    (Q := .of B.P.El) (R := R) (m := elems ≫ «∋») h'

/-- Freyd.Alg.Λ_fusion on the domain of a simple `f`: `f` moves out of `Λ` where it picks one point, whose image set
    it keeps. -/
@[rel law] theorem lamFusionDom {f : D ⟶ A} (R : A ⟶ B) (hs : f° ≫ f ≤ 𝟙) : dom f ≫ Λ (f ≫ R) = f ≫ Λ R := by
  funext a s; apply propext; constructor
  · rintro ⟨a', ⟨rfl, x, hx, -⟩, h⟩
    exact ⟨x, hx, (Rel.Lang.lamSet_iff R x s).2 fun b => ((Rel.Lang.lamSet_iff (f ≫ R) a s).1 h b).trans
      ⟨fun ⟨y, hy, hr⟩ => hs y x ⟨a, hy, hx⟩ ▸ hr, fun hr => ⟨x, hx, hr⟩⟩⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨a, ⟨rfl, x, hx, hx⟩, (Rel.Lang.lamSet_iff (f ≫ R) a s).2 fun b => ((Rel.Lang.lamSet_iff R x s).1 h b).trans
      ⟨fun hr => ⟨x, hx, hr⟩, fun ⟨y, hy, hr⟩ => hs y x ⟨a, hy, hx⟩ ▸ hr⟩⟩

/-- Freyd.Alg.Λ_fusion: a map `f` moves out of `Λ` (`lamFusionDom` at `dom f = 𝟙`). -/
@[rel law] theorem lamFusion {f : D ⟶ A} (R : A ⟶ B) (hf : dom f = 𝟙) (hs : f° ≫ f ≤ 𝟙) : Λ (f ≫ R) = f ≫ Λ R := by
  rw [← lamFusionDom R hs, hf]; exact Relation.eq_comp.symm

/-- Freyd.Alg.Λ_of_map (00-laws.typ:400), also singletonMap_natural (00-laws.typ:395): `Λ(f) = f Λ(𝟙)` for a map
    `f`, `lamFusion` at `R = 𝟙`. -/
@[rel law] theorem lamOfMap (f : A ⟶ B) (hd : dom f = 𝟙) (hs : f° ≫ f ≤ 𝟙) : Λ f = f ≫ Λ 𝟙 := by
  rw [← lamFusion 𝟙 hd hs, Relation.comp_eq]

/-- Freyd.Alg.Λ_absorption: `Λ(S) E(R) = Λ(S R)` where `Λ(S)` has a set at every point; `E(R)` is `elems Λ(∋ R)`
    (`lamFusion` at the map `elems`), and `Λ(S) elems` is `S`'s image array. -/
@[rel law] theorem absorption (S : A ⟶ B) (R : B ⟶ C) (h : dom (Λ S) = 𝟙) : Λ S ≫ E R = Λ (S ≫ R) := by
  have e : E R = elems ≫ Λ («∋» ≫ R) := by
    rw [← lamFusion _ elemsEntire elemsSimple]
    exact congrArg (fun X => Rel.Lang.lamDen X ≫ Rel.Lang.elemsDen°) Relation.comp_assoc
  rw [e, ← Relation.comp_assoc, Λ_elems]
  unfold Λ
  rw [← Relation.comp_assoc]
  exact congrArg (· ≫ Rel.Lang.elemsDen°) (Rel.Lang.lamDen_absorb S R (lamDen_total h))

/-- Freyd.Alg.existsImage_eq_Λ_bigUnion: `E(R) = E(Λ(R)) E(∋)` where `Λ(R)` has a set at every point; `u` below is the
    set of the image sets of `xs`'s points. -/
@[rel law] theorem Eunion (R : A ⟶ B) (h : dom (Λ R) = 𝟙) : E R = E (Λ R) ≫ E (elems ≫ «∋») := by
  classical
  have total (a : A.El) : ∃ s, Λ R a s := by
    have ha : dom (Λ R) a a := by rw [h]
    obtain ⟨-, s, hs, -⟩ := ha
    exact ⟨s, hs⟩
  let image a := Classical.choose (total a)
  have him a := (Rel.Lang.lamSet_iff R a _).1 (Classical.choose_spec (total a))
  have eIff {X Y : Obj} (T : X ⟶ Y) s t : E T s t ↔ ∀ c, c ∈ t ↔ ∃ a ∈ s, T a c := by
    unfold E
    exact (Rel.Lang.lamSet_iff _ s t).trans
      (forall_congr' fun c => iff_congr Iff.rfl (exists_congr fun a => and_congr_left fun _ => Rel.Lang.elemsDen_memDen s a))
  refine Core.Rel.ext fun xs t => (eIff R xs t).trans ?_
  obtain ⟨u, hu⟩ := Rel.Lang.set_of_list (B := .set B) ((Obj.elems xs).map image)
  have members g : g ∈ u ↔ ∃ a ∈ xs, Λ R a g := by
    rw [hu, List.mem_map]; simp only [Obj.mem_elems]
    refine exists_congr fun a => and_congr_right fun _ => Rel.Lang.set_ext.trans (Iff.trans ?_ (Rel.Lang.lamSet_iff R a g).symm)
    exact ⟨fun eq b => (eq b).symm.trans (him a b), fun hg b => (him a b).trans (hg b).symm⟩
  refine Iff.intro (fun ht => ?_) ?_
  · refine ⟨u, (eIff _ _ _).2 members, (eIff _ _ _).2 fun c => (ht c).trans (Iff.intro ?_ ?_)⟩
    · rintro ⟨a, ha, hr⟩
      exact ⟨image a, (members _).2 ⟨a, ha, Classical.choose_spec (total a)⟩, (Rel.Lang.elemsDen_memDen _ c).2 ((him a c).2 hr)⟩
    · rintro ⟨g, hg, hc⟩
      obtain ⟨a, ha, hr⟩ := (members _).1 hg
      exact ⟨a, ha, ((Rel.Lang.lamSet_iff R a g).1 hr c).1 ((Rel.Lang.elemsDen_memDen _ c).1 hc)⟩
  · rintro ⟨v, hv, ht⟩
    refine fun c => ((eIff _ _ _).1 ht c).trans (Iff.intro ?_ ?_)
    · rintro ⟨g, hg, hc⟩
      obtain ⟨a, ha, hr⟩ := ((eIff _ _ _).1 hv g).1 hg
      exact ⟨a, ha, ((Rel.Lang.lamSet_iff R a g).1 hr c).1 ((Rel.Lang.elemsDen_memDen _ c).1 hc)⟩
    · rintro ⟨a, ha, hr⟩
      exact ⟨image a, ((eIff _ _ _).1 hv _).2 ⟨a, ha, Classical.choose_spec (total a)⟩,
        (Rel.Lang.elemsDen_memDen _ c).2 ((him a c).2 hr)⟩

/-- Freyd.Alg.Λ_junc: a point of `A + B` has the image set of its own arm. -/
@[rel law] theorem lamJunc (R : A ⟶ C) (S : B ⟶ C) : Λ [R, S] = [Λ R, Λ S] := by
  unfold Λ junc
  rw [Rel.Lang.lamDen_junc, Core.Rel.junc_comp]

/-- `dom(Λ(R)) = 𝟙` where the `R`-images of each point lie in one list: the set of them exists. -/
theorem lamBoundEntire {R : A ⟶ B} (hb : ∀ a, ∃ l : List B.El, ∀ b, R a b → b ∈ l) : dom (Λ R) = 𝟙 := by
  unfold dom
  refine Core.Rel.ext fun a a' => Iff.intro (fun h => h.1) fun e => ⟨e, ?_⟩
  subst e
  obtain ⟨l, hl⟩ := hb a
  obtain ⟨ys, hy⟩ := Rel.Lang.lamDen_total R a l hl fun b c _ _ => Obj.key_inj _ b c
  have hp : (Rel.Lang.elemsDen° ≫ Rel.Lang.elemsDen (B := B)) ys ys := by
    rw [Rel.Lang.elemsDen_conv_comp]; exact ⟨rfl, ((Rel.Lang.lamDen_iff R a ys).1 hy).1⟩
  obtain ⟨s, hs', -⟩ := hp
  exact ⟨s, ⟨ys, hy, hs'⟩, ⟨ys, hy, hs'⟩⟩

/-- `dom(Λ(R)) = 𝟙` for every `R` into `Obj.long`: all of `Int64` lies in one list. -/
@[rel law] theorem lamLongEntire (R : A ⟶ Obj.long) : dom (Λ R) = 𝟙 :=
  lamBoundEntire fun _ => ⟨(List.range (2 ^ 64)).map fun n => (UInt64.ofNat n).toInt64, fun b _ => List.mem_map.2
    ⟨b.toUInt64.toNat, List.mem_range.2 (UInt64.toNat_lt_size _), by simp⟩⟩

/-- `dom(Λ(R)) = 𝟙` for every `R` into a flat object: its elements lie in one list (`Obj.fin_of_flat`). -/
@[rel law] theorem lamFlatEntire (hB : B.flat = true) (R : A ⟶ B) : dom (Λ R) = 𝟙 :=
  lamBoundEntire fun _ => (Rel.Lang.Obj.fin_of_flat B hB).imp fun _ hl b _ => hl b

/-- `dom(Λ(R)) = 𝟙` bounds the `R`-images of each point by the array of its set. -/
theorem lamDomBound {R : A ⟶ B} (h : dom (Λ R) = 𝟙) (a : A.El) : ∃ l : List B.El, ∀ b, R a b → b ∈ l := by
  obtain ⟨ys, hy⟩ := lamDen_total h a
  exact ⟨ys, fun b hb => (((Rel.Lang.lamDen_iff R a ys).1 hy).2 b).2 hb⟩

/-- `dom(Λ(∋)) = 𝟙` at arrays: the members of `xs` are an image. -/
@[rel law] theorem lamListMemDom : dom (Λ («∋» : A.L ⟶ A)) = 𝟙 := lamBoundEntire fun xs => ⟨xs, fun _ h => h⟩

/-- `elems Λ(∋) = 𝟙`: the set of the members of a set's array is that set (`setify` undoes `elems`). -/
@[rel law] theorem elemsSetify : (elems : A.P ⟶ A.L) ≫ Λ «∋» = 𝟙 := Rel.Lang.elemsDen_setify

/-- `dom(Λ(R S)) = 𝟙` from `dom(Λ(R)) = 𝟙` and `dom(Λ(S)) = 𝟙`: an image of `R S` lies in the union of the
    `S`-images of the members of an `R`-image. -/
@[rel law] theorem lamCompDom {R : A ⟶ B} {S : B ⟶ C} (hR : dom (Λ R) = 𝟙) (hS : dom (Λ S) = 𝟙) :
    dom (Λ (R ≫ S)) = 𝟙 := by
  choose f hf using lamDomBound hS
  choose g hg using lamDomBound hR
  exact lamBoundEntire fun a => ⟨(g a).flatMap f, fun c ⟨b, hb, hc⟩ => List.mem_flatMap.2 ⟨b, hg a b hb, hf b c hc⟩⟩

/-- `Λ` of the section `F(A, T)` is entire when `Λ(T)` is: `inl a` has the image `{inl a}`, `inr (a, b)` the image of
    `b` under `T` tagged `inr (a, -)`. -/
@[rel law] theorem lamSectDom {B C : Obj} {T : B ⟶ C} (h : dom (Λ T) = 𝟙) :
    dom (Λ ([inl, (𝟙 × T) ≫ inr] : Obj.F A B ⟶ Obj.F A C)) = 𝟙 := by
  refine lamBoundEntire fun x => ?_
  rcases x with a | ⟨a, b⟩
  · refine ⟨[Sum.inl a], ?_⟩
    rintro y (⟨a', hx, hy⟩ | ⟨⟨a', b'⟩, hx, -⟩)
    · change Sum.inl a = Sum.inl a' at hx; cases hx; change y = Sum.inl a at hy; exact List.mem_singleton.2 hy
    · cases hx
  · obtain ⟨l, hl⟩ := lamDomBound h b
    refine ⟨l.map fun c => Sum.inr (a, c), ?_⟩
    rintro y (⟨a', hx, -⟩ | ⟨⟨a', b'⟩, hx, ⟨a'', c⟩, ⟨h1, h2⟩, hy⟩)
    · cases hx
    · change Sum.inr (a, b) = Sum.inr (a', b') at hx; cases hx
      change a = a'' at h1; subst h1
      change y = Sum.inr (a, c) at hy; subst hy
      exact List.mem_map.2 ⟨c, hl c h2, rfl⟩

/-- `dom(Λ(R ∪ S)) = 𝟙` from `dom(Λ(R)) = 𝟙` and `dom(Λ(S)) = 𝟙`: an image of `R ∪ S` is in one of the two sets. -/
@[rel law] theorem lamUnionDom {R S : A ⟶ B} (hR : dom (Λ R) = 𝟙) (hS : dom (Λ S) = 𝟙) : dom (Λ (R ⊔ S)) = 𝟙 := by
  choose f hf using lamDomBound hR
  choose g hg using lamDomBound hS
  exact lamBoundEntire fun a => ⟨f a ++ g a, fun b h => List.mem_append.2 (Or.imp (hf a b) (hg a b) h)⟩

end

-- the fields of `Core.Relator`, so a calc step may cite `powerRelator.map_comp` (`map` is `[rel]` above)
attribute [rel law] Core.MonoRelator.map_mono Core.Relator.map_id Core.Relator.map_comp Core.Relator.map_recip

/-- `L` preserves the meet of any two relations (both relate lists elementwise at equal lengths), which subsumes
    freyd's `Relator.map_inter_coreflexive` (05-datatypes:34) and gives `map_inter_le` (:37) as its `≤` half. -/
@[rel law] theorem mapInter (R S : A ⟶ B) : L (R ⊓ S) = L R ⊓ L S := by
  simp only [L, ← Rel.Lang.mapDen_eq_listRelator]
  refine Core.Rel.ext fun xs ys => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hl, h⟩ := (Rel.Lang.mapDen_iff _ _ _).1 h
    exact ⟨(Rel.Lang.mapDen_iff _ _ _).2 ⟨hl, fun t a b => (h t a b).1⟩,
      (Rel.Lang.mapDen_iff _ _ _).2 ⟨hl, fun t a b => (h t a b).2⟩⟩
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, h1⟩ := (Rel.Lang.mapDen_iff _ _ _).1 h1
    obtain ⟨-, h2⟩ := (Rel.Lang.mapDen_iff _ _ _).1 h2
    exact (Rel.Lang.mapDen_iff _ _ _).2 ⟨hl, fun t a b => ⟨h1 t a b, h2 t a b⟩⟩

/-- `L(R) ∋ ⊑ ∋ R`: a member of the mapped array is the `R`-image of a member of the array. -/
@[rel law] theorem memLax (R : A ⟶ B) : L R ≫ «∋» ≤ «∋» ≫ R := by
  simp only [L, ← Rel.Lang.mapDen_eq_listRelator]
  rintro xs b ⟨ys, hmap, hb⟩
  obtain ⟨hl, hm⟩ := (Rel.Lang.mapDen_iff _ _ _).1 hmap
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  exact ⟨xs[i]'(by omega), List.getElem_mem _, hm i (by omega) hi⟩

/-- The power relator on `Obj` (Egli–Milner, B&dM §5.4): `P(S)` relates two sets when each member of the target has
    an `S`-preimage in the source, and each of the source an `S`-image in the target. Core's `Relator.powerOf` at the
    membership `elems ∋`, its map `Rel.Lang.pDen`: `map_id` is `powerRel_id_of_ext` (`pDen_id`); `map_comp`'s `≤` reads
    the finite sets (`pDen_comp`), `Obj`'s `P` being no power allegory. -/
@[rel law] def powerRelator : Core.Relator Obj.El :=
  Core.Relator.powerOf (·.P) (fun A => (elems ≫ «∋» : A.P ⟶ A)) (fun _ => Rel.Lang.pDen_id)
    fun R S => (Rel.Lang.pDen_comp R S).le

/-- `elems ∋` is the membership of `powerRelator` (`Core.Membership.powerOf`). -/
def powerMembership : Core.Membership powerRelator := Core.Membership.powerOf

section
variable {C D : Obj}

/-- `P(S)` pointwise: each member of the target has an `S`-preimage in the source, each of the source an image. -/
theorem powerMap_iff (S : A ⟶ B) (xs : A.P.El) (ys : B.P.El) : powerRelator.map S xs ys ↔
    (∀ c ∈ ys.1, ∃ a ∈ xs.1, S a c) ∧ ∀ a ∈ xs.1, ∃ c ∈ ys.1, S a c :=
  Rel.Lang.pDen_iff S xs ys

/-- `Λ` is lax natural for the power relator (B&dM p.181): `G φ ⊑ ψ S` and `G° ψ ⊑ φ S°` give
    `G Λ(φ) ⊑ Λ(ψ) P(S)` where `Λ(ψ)` is total. -/
@[rel law] theorem lamLax {G : C ⟶ A} {φ : A ⟶ B} {ψ : C ⟶ D} {S : D ⟶ B} (h : dom (Λ ψ) = 𝟙)
    (h1 : G ≫ φ ≤ ψ ≫ S) (h2 : G° ≫ ψ ≤ φ ≫ S°) : G ≫ Λ φ ≤ Λ ψ ≫ powerRelator.map S := by
  refine fun c bs ⟨a, hg, hb⟩ => ?_
  have hc : dom (Λ ψ) c c := by rw [h]
  obtain ⟨-, ds, hd, -⟩ := hc
  have hdm := (Rel.Lang.lamSet_iff ψ c ds).1 hd
  have hbm := (Rel.Lang.lamSet_iff φ a bs).1 hb
  refine ⟨ds, hd, (powerMap_iff _ _ _).2 ⟨fun b hmem => ?_, fun d hmem => ?_⟩⟩
  · obtain ⟨d, hm, hs⟩ := h1 c b ⟨a, hg, (hbm b).1 hmem⟩
    exact ⟨d, (hdm d).2 hm, hs⟩
  · obtain ⟨b, hm, hs⟩ := h2 a d ⟨c, hg, (hdm d).1 hmem⟩
    exact ⟨b, (hbm b).2 hm, hs⟩

/-- The pointwise core of Freyd.Alg.powerRel_est_eq_bigUnion (07-optimisation.typ:39): the `R`-greatest of the
    `R`-greatest members of each `S`-image's `P`-set is the `R`-greatest of their union, where every set has one. -/
@[rel law] theorem estComp (S : C ⟶ B) (P : B ⟶ A) (R : A ⟶ A) (htr : R ≫ R ≤ R) (hX : dom (P ⊓ P° \ R°) = 𝟙) :
    (S ≫ (P ⊓ P° \ R°)) ⊓ (S ≫ (P ⊓ P° \ R°))° \ R° = (S ≫ P) ⊓ (S ≫ P)° \ R° := by
  have ent : ∀ b, ∃ x, (P ⊓ P° \ R°) b x := fun b => by
    have h : dom (P ⊓ P° \ R°) b b := by rw [hX]
    obtain ⟨-, x, hx, -⟩ := h
    exact ⟨x, hx⟩
  ext c a
  constructor
  · rintro ⟨⟨b, hSb, hPb, -⟩, hall⟩
    refine ⟨⟨b, hSb, hPb⟩, fun z ⟨b', hSb', hPz⟩ => ?_⟩
    obtain ⟨x, hPx, hxm⟩ := ent b'
    exact htr _ _ ⟨x, hall x ⟨b', hSb', hPx, hxm⟩, hxm z hPz⟩
  · rintro ⟨⟨b, hSb, hPb⟩, hall⟩
    exact ⟨⟨b, hSb, hPb, fun z hPz => hall z ⟨b, hSb, hPz⟩⟩, fun x ⟨b', hSb', hPx, _⟩ => hall x ⟨b', hSb', hPx⟩⟩

/-- A set with a member (`dom P = 𝟙`) and an array (`dom(Λ(P)) = 𝟙`) has an `R`-greatest member when `R` is a
    connected preorder. -/
@[rel law] theorem maxEntire (P : B ⟶ A) (R : A ⟶ A) (hΛ : dom (Λ P) = 𝟙) (hP : dom P = 𝟙) (hr : 𝟙 ≤ R) (htr : R ≫ R ≤ R)
    (ht : ⊤ ≤ R ⊔ R°) : dom (P ⊓ P° \ R°) = 𝟙 := by
  refine Core.Rel.ext fun b b' => Iff.intro (fun h => h.1) fun e => ⟨e, ?_⟩
  subst e
  obtain ⟨ys, hy⟩ := lamDen_total hΛ b
  have hm := ((Rel.Lang.lamDen_iff P b ys).1 hy).2
  have hb : dom P b b := by rw [hP]
  obtain ⟨-, a, ha, -⟩ := hb
  obtain ⟨m, hmy, hmax⟩ := Rel.Lang.exists_max (fun x y => R x y) ys (List.ne_nil_of_mem ((hm a).2 ha))
    (fun x _ => hr x x rfl) (fun x _ y _ => ht x y trivial) (fun x _ y _ z _ hxy hyz => htr x z ⟨y, hxy, hyz⟩)
  have hx : (P ⊓ P° \ R°) b m := ⟨(hm m).1 hmy, fun z hz => hmax z ((hm z).2 hz)⟩
  exact ⟨m, hx, hx⟩
end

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

/-- `⦇𝟙, cons⦈ʳₚ` (the prelude's `cat`) pointwise: `(xs, ys)` to `xs ++ ys`. -/
theorem catRP_iff {C : Obj} (xs ys zs : List C.El) : (⦇𝟙, cons⦈ʳₚ : C.L × C.L ⟶ C.L) (xs, ys) zs ↔ zs = xs ++ ys := by
  rw [foldRP_iff]
  induction xs generalizing zs with
  | nil => exact eq_comm
  | cons x xs ih =>
    simp only [List.foldr_cons, cons, Core.Rel.graph, List.cons_append]
    exact ⟨fun ⟨c, hc, h⟩ => h.trans (congrArg _ ((ih c).1 hc)), fun h => ⟨_, (ih _).2 rfl, h⟩⟩

/-- The prelude's `cat = ⦇𝟙, cons⦈ʳₚ` is the row `xs, ys ↦ xs ++ ys`, so a law on `Row.cat` serves it. -/
@[rel law] theorem catRow {C : Obj} : (⦇𝟙, cons⦈ʳₚ : C.L × C.L ⟶ C.L) = Row.cat :=
  Core.Rel.ext fun p zs => by rw [catRP_iff]; simp only [Row.cat, Core.Rel.graph]

/-- `cat = ⦇𝟙, cons⦈ʳₚ` is a map: `(xs, ys)` has the one image `xs ++ ys`, its entire half. -/
@[rel law] theorem catEntire {C : Obj} : dom (⦇𝟙, cons⦈ʳₚ : C.L × C.L ⟶ C.L) = 𝟙 :=
  calc dom (⦇𝟙, cons⦈ʳₚ : C.L × C.L ⟶ C.L)
    -- the bridge: cat is the graph of `++`
    _ = dom Row.cat := by rel_step [] (catRow (C := C))
    -- a graph is entire
    _ = 𝟙 := Core.Rel.dom_graph _

/-- `cat = ⦇𝟙, cons⦈ʳₚ` is a map, its simple half. -/
@[rel law] theorem catSimple {C : Obj} : (⦇𝟙, cons⦈ʳₚ : C.L × C.L ⟶ C.L)° ≫ ⦇𝟙, cons⦈ʳₚ ≤ 𝟙 :=
  calc (⦇𝟙, cons⦈ʳₚ : C.L × C.L ⟶ C.L)° ≫ ⦇𝟙, cons⦈ʳₚ
    -- the bridge: cat is the graph of `++`
    _ = Row.cat° ≫ Row.cat := by rel_step [] (catRow (C := C))
    -- a graph is simple
    _ ≤ 𝟙 := (Core.Rel.graph_map _).2

/-- A member of `xs ++ ys` is a member of `xs` or of `ys`: `cat ∋ = π₁ ∋ ∪ π₂ ∋` (`List.mem_append`). -/
@[rel law] theorem catMem {C : Obj} : (⦇𝟙, cons⦈ʳₚ : C.L × C.L ⟶ C.L) ≫ «∋» = π₁ ≫ «∋» ⊔ π₂ ≫ «∋» := by
  refine Core.Rel.ext fun p x => ?_
  rcases p with ⟨xs, ys⟩
  constructor
  · rintro ⟨zs, hz, hx⟩
    obtain rfl := (catRP_iff xs ys zs).1 hz
    exact (List.mem_append.1 hx).imp (fun h => ⟨xs, rfl, h⟩) (fun h => ⟨ys, rfl, h⟩)
  · rintro (⟨_, rfl, h⟩ | ⟨_, rfl, h⟩)
    · exact ⟨_, (catRP_iff _ _ _).2 rfl, List.mem_append_left _ h⟩
    · exact ⟨_, (catRP_iff _ _ _).2 rfl, List.mem_append_right _ h⟩



/-- The prelude's `snoc = (𝟙 × τ) ≫ cat`, written out, is the row `xs, x ↦ xs ++ [x]`, so a law on `Row.snoc` serves it. -/
@[rel law] theorem snocRow : ((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ : A.L × A ⟶ A.L) = Row.snoc := by
  have hl : ∀ (x : A.El) b, (∃ c, Λ 𝟙 x c ∧ elems c b) ↔ b = [x] := fun x b => by
    have h := congrFun (congrFun (Λ_elems (B := A) 𝟙) x) b
    simp only [Relation.Comp] at h
    rw [h]
    exact Rel.Lang.lamDen_id_iff x b
  funext p zs
  obtain ⟨xs, x⟩ := p
  apply propext
  simp only [prod, Relation.Comp, Core.Rel.rprodMap, Row.snoc, Core.Rel.graph, Prod.exists, hl, catRP_iff (C := A)]
  constructor
  · rintro ⟨a, b, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨xs, [x], ⟨rfl, rfl⟩, h⟩

/-- Freyd.Alg.alpha_natural (02-categories:144), snoc component: `snoc` is natural for `L`, the snoc leg of
    `Lang.alphaNat` read at `A ⟶ B`. -/
@[rel law] theorem snocNat (S : A ⟶ B) : Row.snoc ≫ L S = (L S × S) ≫ Row.snoc := Lang.snocNat_den S

section
variable {C : Obj}

/-- `fold1(w, S) = ⦇inl, ((𝟙 × inl°) π₁ w ∪ (𝟙 × inr°) S) inr⦈ʳ inr°`, the prelude's `fold1`: the right fold into `1 + B`
    seeded at `inl`, `w` on the first element it reads, so no universe of `A` is read (owner T); it is `Rel.Lang.fold1Den`. -/
theorem fold1Tag (w : A ⟶ B) (S : A × B ⟶ B) :
    (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr° : A.L ⟶ B) = Rel.Lang.fold1Den w S := by
  have hs : (((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr : A × (Obj.one + B) ⟶ Obj.one + B) =
      Rel.Lang.fold1StepDen w S := by
    funext p v
    obtain ⟨a, u⟩ := p
    apply propext
    rw [Rel.Lang.fold1StepDen_iff]
    rcases u with ⟨⟩ | c <;> rcases v with ⟨⟩ | b <;>
      simp [prod, π₁, inl, inr, Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, flip]
  rw [foldR, Rel.Lang.fold1Den, hs]
  rfl

/-- `fold1(w, S) = snoc° ⦇w, S⦈ʳₚ`, B&dM's `fold1`, is `Rel.Lang.fold1Den`: `[a] ↦ w(a)`,
    `a :: ys ↦ S(a, fold1(ys))`; the `fold1` laws below are `fold1Den`'s, read through it. -/
theorem fold1Row (w : A ⟶ B) (S : A × B ⟶ B) : Row.snoc° ≫ ⦇w, S⦈ʳₚ = Rel.Lang.fold1Den w S := by
  have hX : ∀ xs b, (Row.snoc° ≫ ⦇w, S⦈ʳₚ) xs b ↔
      ∃ ys x, ys ++ [x] = xs ∧ ys.foldr (fun a (Q : B.El → Prop) b => ∃ c, Q c ∧ S (a, c) b) (w x) b := by
    intro xs b
    simp only [Relation.Comp, Row.snoc, Core.Rel.graph, flip, Prod.exists]
    exact exists_congr fun ys => exists_congr fun x => and_congr eq_comm (foldRP_iff _ _ _ _ _)
  refine Rel.Lang.fold1Den_unique fun xs b => (hX xs b).trans ⟨?_, ?_⟩
  · rintro ⟨ys, x, rfl, h⟩
    cases ys with
    | nil => exact Or.inl ⟨x, rfl, h⟩
    | cons a ys =>
      obtain ⟨c, hc, hS⟩ := h
      exact Or.inr ⟨a, ys ++ [x], c, rfl, (hX _ _).2 ⟨ys, x, rfl, hc⟩, hS⟩
  · rintro (⟨a, rfl, hw⟩ | ⟨a, ys, c, rfl, hc, hS⟩)
    · exact ⟨[], a, rfl, hw⟩
    · obtain ⟨ys, x, rfl, h⟩ := (hX _ _).1 hc
      exact ⟨a :: ys, x, rfl, c, h, hS⟩

/-- `τ elems` is the singleton row `a ↦ [a]`. -/
theorem tauRow : (Λ 𝟙 ≫ elems : A ⟶ A.L) = Core.Rel.graph fun a => [a] := by
  rw [Λ_elems]
  funext a b
  exact propext (Rel.Lang.lamDen_id_iff a b)

/-- AOP §5.6 (fold1 on non-empty lists): `L(f) fold1(w, S) = fold1(f w, (f × 𝟙) S)`. -/
@[rel law] theorem fold1Fmap (f : C ⟶ A) (w : A ⟶ B) (S : A × B ⟶ B) :
    L f ≫ (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°) = (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ f ≫ w ⊔ (𝟙 × inr°) ≫ (f × 𝟙) ≫ S) ≫ inr⦈ʳ ≫ inr°) := by
  rw [fold1Tag, fold1Tag, L, ← Rel.Lang.mapDen_eq_listRelator]
  exact Rel.Lang.fold1Den_fmap f w S

/-- `fold1(w, S) ⊑ fold1(w', S') T` when `w ⊑ w' T` and `(𝟙 × T) S ⊑ S' T`. -/
@[rel law] theorem fold1Lax {w : A ⟶ B} {S : A × B ⟶ B} {w' : A ⟶ C} {S' : A × C ⟶ C} {T : C ⟶ B}
    (hw : w ≤ w' ≫ T) (hS : (𝟙 × T) ≫ S ≤ S' ≫ T) : (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°) ≤ ((⦇(inl : Obj.one ⟶ Obj.one + C), ((𝟙 × inl°) ≫ π₁ ≫ w' ⊔ (𝟙 × inr°) ≫ S') ≫ inr⦈ʳ ≫ inr°)) ≫ T := by
  rw [fold1Tag, fold1Tag]
  exact Rel.Lang.fold1Den_lax hw hS

/-- `τ elems fold1(w, S) = w`: the singleton has no tail to recurse on. -/
@[rel law] theorem fold1Tau (w : A ⟶ B) (S : A × B ⟶ B) : (Λ 𝟙 ≫ elems) ≫ (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°) = w := by
  rw [fold1Tag, tauRow]
  exact Rel.Lang.fold1Den_tau w S

/-- `fold1(w, S)` is the one solution of `X = (τ elems)° w ∪ cons° (𝟙 × X) S`. -/
@[rel law] theorem fold1UP {w : A ⟶ B} {S : A × B ⟶ B} {X : A.L ⟶ B}
    (h : X = (Λ 𝟙 ≫ elems)° ≫ w ⊔ cons° ≫ (𝟙 × X) ≫ S) : X = (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°) := by
  rw [fold1Tag]
  rw [tauRow] at h
  exact Rel.Lang.fold1Den_UP h
/-- The prelude's `nonEmpty = dom(at(0))` is the coreflexive on the non-empty arrays. -/
theorem nonEmptyRow : (dom («at» 0) : A.L ⟶ A.L) = fun xs ys => ys = xs ∧ 0 < xs.length := by
  funext xs ys
  apply propext
  simp only [dom, «at», Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
  constructor
  · rintro ⟨rfl, a, h, -⟩
    exact ⟨rfl, (List.getElem?_eq_some_iff.1 h).1⟩
  · rintro ⟨rfl, hl⟩
    exact ⟨rfl, ys[0], List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl⟩

/-- `cons at(0) = π₁`: the head of `x :: xs` is `x`. -/
@[rel law] theorem consAt : (cons : A × A.L ⟶ A.L) ≫ «at» 0 = π₁ := by
  funext p a
  apply propext
  simp [Relation.Comp, cons, «at», π₁, Core.Rel.graph, eq_comm]

/-- the head of `x :: xs` is `x`, as a bound on `cons`: `cons ⊑ π₁ at(0)°` (`consAt` read through the converse) -/
@[rel law] theorem consLeAt : (cons : A × A.L ⟶ A.L) ≤ π₁ ≫ («at» 0)° := by
  rintro ⟨x, xs⟩ _ rfl
  exact ⟨x, rfl, by simp [«at»]⟩

/-- a list with a head is a `cons`: `at(0) ⊑ cons° π₁` -/
@[rel law] theorem atLeCons : («at» 0 : A.L ⟶ A) ≤ cons° ≫ π₁ := by
  rintro (_ | ⟨x, xs⟩) a h
  · simp [«at»] at h
  · simp [«at»] at h; subst h; exact ⟨(x, xs), rfl, rfl⟩

/-- `τ elems at(0) = 𝟙`: the head of `[a]` is `a`. -/
@[rel law] theorem wrapAt : (Λ (𝟙 : A ⟶ A) ≫ elems) ≫ «at» 0 = 𝟙 := by
  rw [tauRow]
  funext a b
  apply propext
  simp [Relation.Comp, «at», Core.Rel.graph]

/-- `at(i)` is simple: a list has at most one member at `i`. -/
@[rel law] theorem atSimple (i : Nat) : («at» i : A.L ⟶ A)° ≫ «at» i ≤ 𝟙 := by
  rintro a b ⟨l, h1, h2⟩
  exact Option.some.inj (h1.symm.trans h2)

/-- `at(k)` is its definition `⟨𝟙, ⊤{k}⟩ at` (`indexAt`) for a count below `2^63`: the law `#rel_compile` reify reads the
    word's Lean body `fun l a => l[k]? = some a` by (a word law: the equation's right side is headless). -/
@[rel law] theorem atComp {A : Obj} (k : Nat) (hk : k < 2 ^ 63) :
    (pair (𝟙 : A.L ⟶ A.L) (⊤ ≫ ({((), Int64.ofNat k)} : Obj.one ⟶ Obj.long)) ≫ Row.at : A.L ⟶ A) =
      fun l a => l[k]? = some a := by
  refine Core.Rel.ext fun l a => ?_
  have h : (Int64.ofNat k).toInt = k := by simp [Int64.size, Int.bmod]; omega
  simp only [Row.at, pair, Core.Rel.rpair, Relation.Comp, Singleton.singleton, Prog.lit]
  simp
  refine (Lang.atOn_iff (B := A) (l, Int64.ofNat k) a).trans ?_
  rw [h]
  simp only [Int.toNat_natCast]
  refine ⟨fun hh => List.getElem?_eq_some_iff.2 (((Lang.atDen_iff _ _ _).1 hh.2).imp fun _ => Eq.symm),
    fun hs => ⟨Int.natCast_nonneg _, (Lang.atDen_iff _ _ _).2 ((List.getElem?_eq_some_iff.1 hs).imp fun _ => Eq.symm)⟩⟩

/-- the head of a list is a member: `at(0) ⊑ ∋` -/
@[rel law] theorem atZeroMem : («at» 0 : A.L ⟶ A) ≤ «∋» := by
  intro xs a h; simp [«at», «∋»] at h ⊢; exact List.mem_of_getElem? h

/-- a list has a head exactly where it has a member: `dom(at(0)) = dom(∋)` -/
@[rel law] theorem domAtMem : dom («at» 0 : A.L ⟶ A) = dom «∋» := by
  refine le_antisymm (domMono atZeroMem) ?_
  rintro xs _ ⟨rfl, a, h, -⟩
  cases xs with
  | nil => simp [«∋»] at h
  | cons x xs => exact ⟨rfl, x, by simp [«at»], by simp [«at»]⟩

/-- `cons° cons = nonEmpty`: the lists `cons` reaches are the non-empty ones. -/
@[rel law] theorem consRecipCons : (cons° ≫ cons : A.L ⟶ A.L) = dom («at» 0) := by
  rw [nonEmptyRow]
  funext xs ys
  apply propext
  rcases xs with _ | ⟨x, xs⟩ <;> simp [Relation.Comp, cons, flip, Core.Rel.graph, eq_comm]

/-- `nonEmpty fold1(w, S) = fold1(w, S)`: `fold1` has no image on `[]`. -/
@[rel law] theorem fold1NonEmpty (w : A ⟶ B) (S : A × B ⟶ B) :
    dom («at» 0) ≫ (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°) = (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°) := by
  rw [fold1Tag, nonEmptyRow]
  exact Rel.Lang.fold1Den_nonEmpty w S

/-- `(𝟙 × nonEmpty) cons fold1(w, S) = (𝟙 × fold1(w, S)) S`: the tail's `fold1` already forces it non-empty. -/
@[rel law] theorem fold1Cons (w : A ⟶ B) (S : A × B ⟶ B) :
    (𝟙 × dom («at» 0)) ≫ cons ≫ (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°) = (𝟙 × (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ w ⊔ (𝟙 × inr°) ≫ S) ≫ inr⦈ʳ ≫ inr°)) ≫ S := by
  rw [fold1Tag, nonEmptyRow]
  exact Rel.Lang.fold1Den_consNE w S
end

/-! ### Fold on non-empty lists

`L⁺`'s initial algebra `α : A + A × L⁺ A → L⁺ A` and its fold `⦇h⦈`, parallel to `foldrUP`/`foldRCancel` on `L`. -/
section
variable {C D : Obj}

/-- `toList toNonEmpty = 𝟙`: a non-empty list survives the round trip through `L`. -/
@[rel law] theorem toListToNonEmpty : (toList ≫ toNonEmpty : A.L⁺ ⟶ A.L⁺) = 𝟙 :=
  Core.Rel.ext fun xs ys => ⟨fun ⟨_, hx, hy⟩ => Subtype.ext (hx.symm.trans hy), fun h => by cases h; exact ⟨xs.val, rfl, rfl⟩⟩

/-- `toNonEmpty toList = nonEmpty`: the round trip through `L⁺` keeps exactly the non-empty lists. -/
@[rel law] theorem toNonEmptyToList : (toNonEmpty ≫ toList : A.L ⟶ A.L) = dom («at» 0) := by
  rw [nonEmptyRow]
  refine Core.Rel.ext fun xs ys => ⟨?_, ?_⟩
  · rintro ⟨⟨zs, hz⟩, rfl, rfl⟩; exact ⟨rfl, List.length_pos_iff.mpr hz⟩
  · rintro ⟨rfl, hx⟩; exact ⟨⟨_, List.length_pos_iff.mp hx⟩, rfl, rfl⟩

/-- `toList nonEmpty = toList`: a list from `L⁺` is already non-empty. -/
@[rel law] theorem toListNonEmpty : (toList ≫ dom («at» 0) : A.L⁺ ⟶ A.L) = toList := by
  rw [← toNonEmptyToList, ← Relation.comp_assoc, toListToNonEmpty, Relation.eq_comp]

/-- `L(R) nonEmpty = nonEmpty L(R)`: `L(R)` keeps the length. -/
@[rel law] theorem fmapNonEmpty (R : A ⟶ B) : L R ≫ dom («at» 0) = dom («at» 0) ≫ L R := by
  rw [nonEmptyRow, nonEmptyRow]
  refine Core.Rel.ext fun xs ys => ⟨?_, ?_⟩
  · rintro ⟨zs, hm, rfl, hz⟩
    exact ⟨xs, ⟨rfl, by rw [List.Forall₂.length_eq hm]; exact hz⟩, hm⟩
  · rintro ⟨m, ⟨rfl, hx⟩, hm⟩
    exact ⟨ys, hm, rfl, by rw [← List.Forall₂.length_eq hm]; exact hx⟩

/-- Lambek, one way: `α° α = 𝟙`, `α` onto. -/
@[rel law] theorem alConvAl : (Row.α° ≫ Row.α : A.L⁺ ⟶ A.L⁺) = 𝟙 := by
  refine Core.Rel.ext fun y y' => ⟨fun ⟨x, h1, h2⟩ => h1.trans h2.symm, ?_⟩
  rintro rfl; obtain ⟨x, hx⟩ := Rel.Lang.alphaNonEmptyEl_onto y; exact ⟨x, hx, hx⟩

/-- Lambek, the other way: `α α° = 𝟙`, `α` injective. -/
@[rel law] theorem alAlConv : (Row.α ≫ Row.α° : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺) = 𝟙 := by
  refine Core.Rel.ext fun x x' => ⟨fun ⟨y, h1, h2⟩ => Rel.Lang.alphaNonEmptyEl_inj (h1.symm.trans h2), ?_⟩
  rintro rfl; exact ⟨_, rfl, rfl⟩

/-- `α toList = [τ, (𝟙 × toList) cons]`: `α` read in `L` is a singleton or a `cons`. -/
@[rel law] theorem alBridge : (Row.α ≫ toList : Obj.F A A.L⁺ ⟶ A.L) = [Λ 𝟙 ≫ elems, (𝟙 × toList) ≫ cons] := by
  rw [tauRow]
  refine Core.Rel.ext fun x ys => ?_
  rcases x with a | ⟨a, t⟩ <;>
    simp [Row.α, toList, junc, prod, cons, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
      Core.Rel.rprodMap, Rel.Lang.alphaNonEmptyEl, eq_comm]

/-- `⦇h⦈` is by definition `fold1` of the two halves of `h`; not point-free, the proofs below start from it. -/
theorem foldDen (h : Obj.F A B ⟶ B) : (⦇h⦈ : A.L⁺ ⟶ B) =
    toList ≫ Rel.Lang.fold1Den ((inl : A ⟶ Obj.F A B) ≫ h) ((inr : A × B ⟶ Obj.F A B) ≫ h) := rfl

/-- `⦇h⦈ = toList fold1(inl h, inr h)`, the prelude's form of the fold. -/
@[rel law] theorem foldRow (h : Obj.F A B ⟶ B) :
    ⦇h⦈ = toList ≫ (⦇(inl : Obj.one ⟶ Obj.one + B), ((𝟙 × inl°) ≫ π₁ ≫ inl ≫ h ⊔ (𝟙 × inr°) ≫ inr ≫ h) ≫ inr⦈ʳ ≫ inr°) := by
  rw [fold1Tag]; rfl

/-- Cancellation (AOP §3.2): `α ⦇h⦈ = [inl, (𝟙 × ⦇h⦈) inr] h`. -/
@[rel law] theorem foldCancel (h : Obj.F A B ⟶ B) : Row.α ≫ ⦇h⦈ = [inl, (𝟙 × ⦇h⦈) ≫ inr] ≫ h := by
  rw [foldDen]
  refine Core.Rel.ext fun x b => ?_
  rcases x with a | ⟨a, ⟨t, ht⟩⟩ <;>
    simp [Row.α, toList, junc, prod, inl, inr, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
      Core.Rel.rprodMap, Rel.Lang.alphaNonEmptyEl, Rel.Lang.fold1Den_cons, Rel.Lang.fold1Den_nil]
  exact fun e => absurd e ht

/-- Universal property: `X = ⦇h⦈ ↔ α X = [inl, (𝟙 × X) inr] h`. -/
@[rel law] theorem foldUP (h : Obj.F A B ⟶ B) (X : A.L⁺ ⟶ B) :
    X = ⦇h⦈ ↔ Row.α ≫ X = [inl, (𝟙 × X) ≫ inr] ≫ h := by
  refine ⟨fun e => e ▸ foldCancel h, fun H => ?_⟩
  have hp : toNonEmpty ≫ X = Rel.Lang.fold1Den ((inl : A ⟶ Obj.F A B) ≫ h) ((inr : A × B ⟶ Obj.F A B) ≫ h) := by
    refine Rel.Lang.fold1Den_unique fun xs b => ?_
    have H' := fun x => Iff.of_eq (congrFun (congrFun H x) b)
    match xs with
    | [] => simp [toNonEmpty]; exact fun x hx e _ => hx e.symm
    | [a] =>
      have := H' (.inl a)
      simp [toNonEmpty, Row.α, junc, prod, inl, inr, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
        Core.Rel.rprodMap, Rel.Lang.alphaNonEmptyEl] at this ⊢
      exact this
    | a :: c :: t =>
      have := H' (.inr (a, ⟨c :: t, List.cons_ne_nil _ _⟩))
      simp [toNonEmpty, Row.α, junc, prod, inl, inr, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
        Core.Rel.rprodMap, Rel.Lang.alphaNonEmptyEl] at this ⊢
      exact this
  rw [foldDen, ← hp, ← Relation.comp_assoc, toListToNonEmpty, Relation.eq_comp]

/-- Reflection: `⦇α⦈ = 𝟙`. -/
@[rel law] theorem foldReflect : (⦇Row.α⦈ : A.L⁺ ⟶ A.L⁺) = 𝟙 := by
  refine ((foldUP Row.α 𝟙).2 ?_).symm
  have e : ([inl, (𝟙 × 𝟙) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A A.L⁺) = 𝟙 := by
    refine Core.Rel.ext fun x y => ?_
    rcases x with a | ⟨a, ⟨t, ht⟩⟩ <;> simp [junc, Core.Rel.junc, inl, inr, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, prod,
      Core.Rel.rprodMap, eq_comm]
    exact ⟨fun h => h.2, fun e => ⟨ht, e⟩⟩
  rw [e, Relation.comp_eq, Relation.eq_comp]

/-- Lax fusion: `[inl, (𝟙 × T) inr] h ⊑ k T` gives `⦇h⦈ ⊑ ⦇k⦈ T`. -/
@[rel law] theorem foldLax (h : Obj.F A B ⟶ B) (k : Obj.F A D ⟶ D) (T : D ⟶ B)
    (hT : [inl, (𝟙 × T) ≫ inr] ≫ h ≤ k ≫ T) : ⦇h⦈ ≤ ⦇k⦈ ≫ T := by
  rw [foldDen, foldDen, Relation.comp_assoc]
  have H := Rel.Lang.fold1Den_lax (w := (inl : A ⟶ Obj.F A B) ≫ h) (S := (inr : A × B ⟶ Obj.F A B) ≫ h)
    (w' := (inl : A ⟶ Obj.F A D) ≫ k) (S' := (inr : A × D ⟶ Obj.F A D) ≫ k) (T := T)
    (fun a b ⟨z, hz, hh⟩ => by
      subst hz
      obtain ⟨d, hk, hTd⟩ := hT _ _ ⟨_, .inl ⟨a, rfl, rfl⟩, hh⟩
      exact ⟨d, ⟨_, rfl, hk⟩, hTd⟩)
    (fun p b hp => by
      obtain ⟨q, ⟨ha, hTc⟩, z, hz, hh⟩ := hp
      subst hz
      obtain ⟨d', hk, hTd'⟩ := hT _ _ ⟨_, .inr ⟨p, rfl, q, ⟨ha, hTc⟩, rfl⟩, hh⟩
      exact ⟨d', ⟨_, rfl, hk⟩, hTd'⟩)
  exact fun x b ⟨l, h1, h2⟩ => ⟨l, h1, H _ _ h2⟩

/-- The relator `L⁺(R) = toList L(R) toNonEmpty`; its laws come from `listRelator` and the round trips above. -/
@[rel law] def lplusRelator : Core.Relator Obj.El where
  F := Obj.nonEmpty
  map R := toList ≫ L R ≫ toNonEmpty
  map_mono h := fun _ _ ⟨l, h1, m, h2, h3⟩ => ⟨l, h1, m, Core.listRelator.map_mono h _ _ h2, h3⟩
  map_id A := by
    show toList ≫ L 𝟙 ≫ toNonEmpty = 𝟙
    rw [L, Core.listRelator.map_id, Relation.eq_comp, toListToNonEmpty]
  map_comp R S := by
    show (toList ≫ L R ≫ toNonEmpty) ≫ toList ≫ L S ≫ toNonEmpty = toList ≫ L (R ≫ S) ≫ toNonEmpty
    simp only [Relation.comp_assoc]
    rw [← Relation.comp_assoc (r := toNonEmpty) (p := toList), toNonEmptyToList, ← Relation.comp_assoc (r := L R),
      fmapNonEmpty, Relation.comp_assoc, ← Relation.comp_assoc (r := toList), toListNonEmpty,
      ← Relation.comp_assoc (r := L R), L, L, L, Core.listRelator.map_comp]
  map_recip R := by
    show toList ≫ L R° ≫ toNonEmpty = (toList ≫ L R ≫ toNonEmpty)°
    simp only [L, Core.listRelator.map_recip, Relation.flip_comp, Relation.comp_assoc]
    rfl

/-- `α` is natural: `[R inl, (R × L⁺(R)) inr] α = α L⁺(R)`. -/
@[rel law] theorem alNat (R : A ⟶ B) :
    [R ≫ inl, (R × (lplusRelator.map R : A.L⁺ ⟶ B.L⁺)) ≫ inr] ≫ Row.α = Row.α ≫ lplusRelator.map R := by
  refine Core.Rel.ext fun x z => ?_
  rcases x with a | ⟨a, ⟨t, ht⟩⟩ <;>
    simp [lplusRelator, toList, toNonEmpty, L, Row.α, junc, prod, inl, inr, Rel.Lang.junc_inl, Rel.Lang.junc_inr,
      Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Core.Rel.rprodMap, Rel.Lang.alphaNonEmptyEl, Subtype.ext_iff,
      Core.listRelator, List.forall₂_cons_left_iff]
  constructor
  · rintro ⟨b, u, ⟨⟨hr, hf⟩, -⟩, -, hz⟩; exact ⟨b, hr, u, hf, hz⟩
  · rintro ⟨b, hr, u, hf, hz⟩
    have hu : u ≠ [] := by rintro rfl; exact ht (List.forall₂_nil_right_iff.mp hf)
    exact ⟨b, u, ⟨⟨hr, hf⟩, hu⟩, hu, hz⟩

/-- `L⁺` is the type functor of the non-empty fold (AOP §5.5, as `typeFunctor` for `L`): `L⁺(R) = ⦇F(R, 𝟙) α⦈`, the
    universal property `foldUP` at `α` natural (`alNat`), `×` a bifunctor and `[ , ]` absorbing a sum map (`sumMap_junc`). -/
@[rel law] theorem lplusTypeFunctor {A B : Obj} (R : A ⟶ B) :
    (lplusRelator.map R : A.L⁺ ⟶ B.L⁺) = ⦇[R ≫ inl, (R × 𝟙) ≫ inr] ≫ Row.α⦈ :=
  have hj (X : A.L⁺ ⟶ B.L⁺) : ([R ≫ inl, (R × X) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F B B.L⁺) =
      [inl, (𝟙 × X) ≫ inr] ≫ [R ≫ inl, (R × 𝟙) ≫ inr] := by
    have h := Core.Rel.sumMap_junc 𝟙 (𝟙 × X) (R ≫ inl) ((R × 𝟙) ≫ inr)
    simp only [Relation.eq_comp] at h
    rw [← Relation.comp_assoc, show ((𝟙 × X) ≫ (R × 𝟙) : A × A.L⁺ ⟶ B × B.L⁺) = prod (𝟙 ≫ R) (X ≫ 𝟙) from
      Core.BiRelator.prod.map_comp 𝟙 R X 𝟙, Relation.eq_comp, Relation.comp_eq] at h
    exact h.symm
  (foldUP _ _).2 ((alNat R).symm.trans ((congrArg (· ≫ Row.α) (hj _)).trans (Relation.comp_assoc ..)))

/-- `L⁺` keeps finite images: where `Λ(R)` is entire, so is `Λ(L⁺(R))`, the `L⁺(R)`-images of a non-empty list lying in
    the sections of its members' image arrays (`List.mem_sections`). -/
@[rel law] theorem lamLplusDom {A B : Obj} {R : A ⟶ B} (h : dom (Λ R) = 𝟙) : dom (Λ (lplusRelator.map R : A.L⁺ ⟶ B.L⁺)) = 𝟙 :=
  lamBoundEntire fun a => by
    choose f hf using lamDomBound h
    classical
    refine ⟨((a.1.map f).sections).filterMap fun m => if hm : m = [] then none else some ⟨m, hm⟩,
      fun b ⟨l, hl, m, hm, hb⟩ => ?_⟩
    have hl : l = a.1 := hl
    have hb : m = b.1 := hb
    have hm : List.Forall₂ R l m := hm
    subst hl hb
    exact List.mem_filterMap.2 ⟨b.1, List.mem_sections.2 (List.forall₂_map_right_iff.2 (hm.flip.imp fun x y hxy => hf y x hxy)),
      by split_ifs with hb; exacts [absurd hb b.2, rfl]⟩

/-- The array relator `L` on `Obj`: `listRelator` read on the arrays, so that the relators of `Obj` (`L⁺`, `N`) and their
    lax transformations live in one bicategory `Core.RelOver Obj.El`. -/
@[rel law] def arrRelator : Core.Relator Obj.El where
  F := Obj.arr
  map R := L R
  map_mono h := Core.listRelator.map_mono h
  map_id A := Core.listRelator.map_id A.El
  map_comp R S := Core.listRelator.map_comp R S
  map_recip R := Core.listRelator.map_recip R

/-- `toListN`: an `n`-tuple read as an array (the same column, B&dM's `N` stored as `arr`); `toListN°` its converse. -/
@[rel law] def toListN {n : ℕ} : A.N n ⟶ A.L := Core.Rel.graph Subtype.val

/-- The relator `N(R) = toListN L(R) toListN°` (B&dM's `N`): the array map row on the `n`-tuples. -/
@[rel law, reducible] def vecRelator (n : ℕ) : Core.Relator Obj.El where
  F := Obj.vec n
  map R := toListN ≫ L R ≫ toListN°
  map_mono h := fun _ _ ⟨l, h1, m, h2, h3⟩ => ⟨l, h1, m, Core.listRelator.map_mono h _ _ h2, h3⟩
  map_id A := by
    show toListN ≫ L 𝟙 ≫ toListN° = 𝟙
    rw [L, Core.listRelator.map_id, Relation.eq_comp]
    exact Core.Rel.ext fun v w => ⟨fun ⟨_, h1, h2⟩ => Subtype.ext (h1.symm.trans h2), fun h => ⟨v.1, rfl, h ▸ rfl⟩⟩
  map_comp R S := by
    show (toListN ≫ L R ≫ toListN°) ≫ toListN ≫ L S ≫ toListN° = toListN ≫ L (R ≫ S) ≫ toListN°
    rw [L, L, L, ← Core.listRelator.map_comp]
    refine Core.Rel.ext fun v u => ⟨?_, ?_⟩
    · rintro ⟨w, ⟨_, rfl, m, hm, rfl⟩, _, rfl, _, hk, rfl⟩
      exact ⟨_, rfl, _, ⟨_, hm, hk⟩, rfl⟩
    · rintro ⟨_, rfl, _, ⟨m, hm, hk⟩, rfl⟩
      exact ⟨⟨m, (List.Forall₂.length_eq hm).symm.trans v.2⟩, ⟨_, rfl, m, hm, rfl⟩, _, rfl, _, hk, rfl⟩
  map_recip R := by
    show toListN ≫ L R° ≫ toListN° = (toListN ≫ L R ≫ toListN°)°
    simp only [L, Core.listRelator.map_recip, Relation.flip_comp, Relation.comp_assoc]
    rfl

/-- `N(R) toListN = toListN L(R)`: `N` is `L` read on the `n`-tuples. -/
@[rel law] theorem toListNNat {n : ℕ} (R : A ⟶ B) : (vecRelator n).map R ≫ toListN = toListN ≫ L R := by
  refine Core.Rel.ext fun v l => ⟨?_, ?_⟩
  · rintro ⟨w, ⟨_, rfl, m, hm, rfl⟩, rfl⟩; exact ⟨_, rfl, hm⟩
  · rintro ⟨_, rfl, hm⟩
    exact ⟨⟨l, (List.Forall₂.length_eq (R := R) hm).symm.trans v.2⟩, ⟨_, rfl, l, hm, rfl⟩, rfl⟩

/-- `L(R) toListN° = toListN° N(R)`: an array `L(R)`-related to an `n`-tuple is one. -/
@[rel law] theorem toListNConvNat {n : ℕ} (R : A ⟶ B) : L R ≫ toListN° = toListN° ≫ (vecRelator n).map R := by
  refine Core.Rel.ext fun l v => ⟨?_, ?_⟩
  · rintro ⟨_, hm, rfl⟩
    exact ⟨⟨l, (List.Forall₂.length_eq (R := R) hm).trans v.2⟩, rfl, _, rfl, _, hm, rfl⟩
  · rintro ⟨w, rfl, _, rfl, _, hm, rfl⟩; exact ⟨_, hm, rfl⟩

/-- `bagify° bagify = 𝟙`: `bagify` is a surjective map (simple and surjective). -/
@[rel law] theorem bagifyRecipComp : (bagify : A.L ⟶ A.Bag)° ≫ bagify = 𝟙 :=
  le_antisymm Rel.Lang.bagify_simple Rel.Lang.bagify_surj

/-- `L(R) bagify bagify° = bagify bagify° L(R)`: `L(R)` commutes with `Perm = bagify bagify°`
    (`List.forall₂_comp_perm_eq_perm_comp_forall₂`). -/
@[rel law] theorem bagifyPermNat (R : A ⟶ B) : L R ≫ bagify ≫ bagify° = bagify ≫ bagify° ≫ L R := by
  have h : L R ≫ (bagify ≫ bagify°) = (bagify ≫ bagify°) ≫ L R := by
    rw [show (bagify : A.L ⟶ A.Bag) ≫ bagify° = List.Perm from Rel.Lang.bagify_perm,
      show (bagify : B.L ⟶ B.Bag) ≫ bagify° = List.Perm from Rel.Lang.bagify_perm]; exact List.forall₂_comp_perm_eq_perm_comp_forall₂
  simpa only [Relation.comp_assoc] using h

/-- B&dM's `Bag` relator (§10.3 p.256): `Bag(R) = bagify° L(R) bagify`, `L(R)` read on any order of a bag. -/
@[rel law] def bagRelator : Core.Relator Obj.El where
  F := Obj.bag
  map R := bagify° ≫ L R ≫ bagify
  map_mono h := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (arrRelator.map_mono h) le_rfl)
  map_id A := by
    show bagify° ≫ L 𝟙 ≫ bagify = 𝟙
    rw [L, Core.listRelator.map_id, Relation.eq_comp, bagifyRecipComp]
  map_comp R S := by
    show (bagify° ≫ L R ≫ bagify) ≫ bagify° ≫ L S ≫ bagify = bagify° ≫ arrRelator.map (R ≫ S) ≫ bagify
    rw [← arrRelator.map_comp]
    show _ = bagify° ≫ (L R ≫ L S) ≫ bagify
    simp only [Relation.comp_assoc]
    rw [← Relation.comp_assoc (r := bagify) (p := bagify°), ← Relation.comp_assoc (r := L R), bagifyPermNat]
    simp only [← Relation.comp_assoc]; rw [bagifyRecipComp, Relation.eq_comp]
  map_recip R := by
    show bagify° ≫ arrRelator.map R° ≫ bagify = (bagify° ≫ L R ≫ bagify)°
    rw [arrRelator.map_recip]; simp only [Relation.flip_comp, Relation.comp_assoc, flip_flip]; rfl

/-- `L(R) bagify = bagify Bag(R)`: `bagify` is natural from `L` to `Bag`. -/
@[rel law] theorem bagifyNat (R : A ⟶ B) : L R ≫ bagify = bagify ≫ bagRelator.map R := by
  show L R ≫ bagify = bagify ≫ bagify° ≫ L R ≫ bagify
  rw [← Relation.comp_assoc (r := bagify°) (p := L R), ← Relation.comp_assoc (r := bagify), ← bagifyPermNat]
  simp only [Relation.comp_assoc]; rw [bagifyRecipComp, Relation.comp_eq]

/-- `bagify : L ⇒ Bag` as a lax transformation, strict by `bagifyNat`. -/
def bagifyT : CategoryTheory.Oplax.OplaxTrans arrRelator.toStrict.toOplax bagRelator.toStrict.toOplax :=
  Core.laxNat arrRelator bagRelator (fun _ => bagify) fun R => le_of_eq (bagifyNat R)

/-- The step of B&dM (10.3c): bagging an appended list adds the last element to the bag of its front, whatever list
    represents that bag; pointwise because the bag forgets the order (`Multiset.coe_eq_coe`). -/
@[rel law] theorem snocBagify :
    (Row.snoc ≫ bagify : A.L × A ⟶ A.Bag) = (bagify × 𝟙) ≫ (bagify° × 𝟙) ≫ Row.snoc ≫ bagify := by
  refine Core.Rel.ext fun p m => ⟨?_, ?_⟩
  · simp only [Row.snoc, bagify, Rel.Lang.bagifyDen, prod, Core.Rel.rprodMap, Relation.Comp, Core.Rel.graph, flip]
    rintro ⟨_, rfl, rfl⟩
    exact ⟨(_, p.2), ⟨rfl, rfl⟩, (p.1, p.2), ⟨rfl, rfl⟩, _, rfl, rfl⟩
  · simp only [Row.snoc, bagify, Rel.Lang.bagifyDen, prod, Core.Rel.rprodMap, Relation.Comp, Core.Rel.graph, flip]
    rintro ⟨b, ⟨h1, h2⟩, c, ⟨h3, h4⟩, _, rfl, rfl⟩
    refine ⟨_, rfl, Multiset.coe_eq_coe.2 ?_⟩
    rw [← h4, ← h2]
    exact (Multiset.coe_eq_coe.1 (h3.symm.trans h1)).append_right _

/-- Bagging `a :: xs` reads only the bag of `xs`: the `cons` sibling of `snocBagify`; pointwise because the bag
    forgets the order (`Multiset.coe_eq_coe`). -/
@[rel law] theorem consBagify :
    (cons ≫ bagify : A × A.L ⟶ A.Bag) = (𝟙 × bagify) ≫ (𝟙 × bagify°) ≫ cons ≫ bagify := by
  refine Core.Rel.ext fun p m => ⟨?_, ?_⟩
  · simp only [cons, bagify, Rel.Lang.bagifyDen, prod, Core.Rel.rprodMap, Relation.Comp, Core.Rel.graph, flip]
    rintro ⟨_, rfl, rfl⟩
    exact ⟨(p.1, _), ⟨rfl, rfl⟩, (p.1, p.2), ⟨rfl, rfl⟩, _, rfl, rfl⟩
  · simp only [cons, bagify, Rel.Lang.bagifyDen, prod, Core.Rel.rprodMap, Relation.Comp, Core.Rel.graph, flip]
    rintro ⟨b, ⟨h1, h2⟩, c, ⟨h3, h4⟩, _, rfl, rfl⟩
    refine ⟨_, rfl, Multiset.coe_eq_coe.2 ?_⟩
    rw [← h3, ← h1]
    exact (Multiset.coe_eq_coe.1 (h4.symm.trans h2)).cons _

/-- `graph` preserves identities, `graph id = 𝟙` (with `Core.Rel.graph_comp` the functor laws of `graph`); a base law
    because `id` is a Lean function, no Rel vocabulary. -/
@[rel law] theorem graphId {α : Type} : Core.Rel.graph (id : α → α) = @Eq α :=
  funext fun _ => funext fun _ => propext ⟨Eq.symm, Eq.symm⟩

/-- `graph` preserves the product, `graph f × graph g = graph (f × g)`: the product of two maps is a map; a base law
    because `Prod.map` is a Lean function, no Rel vocabulary. -/
@[rel law] theorem prodGraph {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    Core.Rel.rprodMap (Core.Rel.graph f) (Core.Rel.graph g) = Core.Rel.graph (Prod.map f g) :=
  funext fun _ => funext fun _ => propext
    (Iff.intro (fun h => Prod.ext h.1 h.2) fun h => And.intro (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- B&dM p.130: the order of a bag's elements is irrelevant, `bcons (𝟙 × bcons)` reads `(a, (b, u))` as `(b, (a, u))`;
    a base law because both sides are graphs of functions equal by `Multiset.cons_swap`, which no Rel law states. -/
@[rel law] theorem bconsSwap :
    (⟨π₂ ≫ π₁, ⟨π₁, π₂ ≫ π₂⟩⟩ : A × (A × A.Bag) ⟶ A × (A × A.Bag)) ≫ (𝟙 × bcons) ≫ bcons = (𝟙 × bcons) ≫ bcons := by
  simp only [bcons, pair, prod, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, ← graphId, prodGraph,
    Core.Rel.rpair_graph, Core.Rel.graph_comp]
  exact congrArg Core.Rel.graph (funext fun _ => Multiset.cons_swap _ _ _)

/-- Bagging `x ⧺ [a]` puts `a` into the bag of `x`: `snoc bagify = (bagify × 𝟙) swap bcons`; a base law because both
    sides are graphs of functions equal by `List.perm_append_singleton`, which no Rel law states. -/
@[rel law] theorem snocBcons : (Row.snoc ≫ bagify : A.L × A ⟶ A.Bag) = (bagify × 𝟙) ≫ ⟨π₂, π₁⟩ ≫ bcons := by
  simp only [Row.snoc, bcons, bagify, Rel.Lang.bagifyDen, pair, prod, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂,
    ← graphId, prodGraph, Core.Rel.rpair_graph, Core.Rel.graph_comp]
  exact congrArg Core.Rel.graph (funext fun p => Multiset.coe_eq_coe.2 (List.perm_append_singleton p.2 p.1).symm)

/-- B&dM Exercise 10.8, its step: a list of the bag of `x` with `a` added is `a` inserted anywhere into a list of the
    bag of `x`; pointwise because `bagify bagify°` is `List.Perm` and a permutation moves `a` anywhere. -/
@[rel law] theorem bagifyRecipSnoc :
    ((bagify : A.L ⟶ A.Bag)° × 𝟙) ≫ Row.snoc ≫ bagify ≫ bagify° =
      (bagify° × 𝟙) ≫ (Row.cat° × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ Row.cat := by
  rw [show (bagify : A.L ⟶ A.Bag) ≫ bagify° = List.Perm from Rel.Lang.bagify_perm]
  refine Core.Rel.ext fun p w => ⟨?_, ?_⟩
  all_goals simp only [Row.snoc, Row.cat, bagify, Rel.Lang.bagifyDen, prod, Core.Rel.rprodMap, Relation.Comp,
    Core.Rel.graph, flip, cons, Rel.Prog.pair, π₁, π₂, Core.Rel.rpair, Prod.exists]
  all_goals simp only [Prod.mk.injEq, exists_eq_left, exists_and_left, and_assoc]
  · rintro ⟨l, h1, a, h2, hp⟩
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hp.subset (List.mem_append_right l (List.mem_singleton_self a)))
    exact ⟨u ++ v,
      h1.trans (Multiset.coe_eq_coe.2 ((List.perm_append_singleton a l).symm.trans (hp.trans List.perm_middle)).cons_inv),
      a, h2, u, v, rfl, a, rfl, rfl⟩
  · rintro ⟨_, h1, a, h2, u, v, rfl, _, rfl, rfl⟩
    exact ⟨u ++ v, h1, a, h2, (List.perm_append_singleton a _).trans List.perm_middle.symm⟩
end

/-- `⦇e, f⦈ʳ` pointwise: the right fold of `xs` from the seed `e(())`. -/
theorem foldR_iff (e : Obj.one ⟶ B) (f : A × B ⟶ B) (xs : List A.El) (b : B.El) :
    ⦇e, f⦈ʳ xs b ↔ xs.foldr (fun x (Q : B.El → Prop) b => ∃ c, Q c ∧ f (x, c) b) (e ()) b := by
  induction xs generalizing b with
  | nil =>
    refine (Rel.Lang.foldrDen_empty _ _ b).trans ?_
    simp only [ran, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, List.foldr_nil]
    constructor
    · rintro ⟨_, rfl, ⟨⟩, h, -⟩
      exact h
    · intro h
      exact ⟨b, rfl, (), h, h⟩
  | cons x xs ih =>
    refine (Rel.Lang.foldrDen_cons _ _ x xs b).trans ?_
    exact exists_congr fun c => and_congr_left' (ih c)

/-- The universal property of `⦇e, f⦈ʳ` (AOP §3.2): it is the one `h` with `h([]) = e` and `h(x :: xs) = f(x, h(xs))`. -/
@[rel law] theorem foldrUP (e : Obj.one ⟶ B) (f : A × B ⟶ B) (h : A.L ⟶ B) :
    h = ⦇e, f⦈ʳ ↔ (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ h = e ∧ cons ≫ h = (𝟙 × h) ≫ f := by
  have hnil : ∀ (X : A.L ⟶ B) u b, ((Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ X) u b ↔ X [] b := by
    intro X u b
    have hn : ∀ a, Rel.Lang.lamDen (⊥ : Obj.one ⟶ A) u a ↔ a = [] := fun a => by
      rw [Rel.Lang.lamDen_iff]
      constructor
      · rintro ⟨-, h⟩
        exact List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)
      · rintro rfl
        exact ⟨List.Pairwise.nil, fun b => by simp⟩
    simp only [Λ_elems]
    simp only [Relation.Comp, hn, exists_eq_left]
  have hcons : ∀ (X : A.L ⟶ B) x xs b, (cons ≫ X) (x, xs) b ↔ X (x :: xs) b := by
    intro X x xs b
    simp only [cons, Relation.Comp, Core.Rel.graph, exists_eq_left]
  have hd : ∀ (X : A.L ⟶ B) x xs b, ((𝟙 × X) ≫ f) (x, xs) b ↔ ∃ c, X xs c ∧ f (x, c) b := by
    intro X x xs b
    simp only [prod, Relation.Comp, Core.Rel.rprodMap, Prod.exists]
    constructor
    · rintro ⟨_, c, ⟨rfl, hX⟩, hf⟩
      exact ⟨c, hX, hf⟩
    · rintro ⟨c, hX, hf⟩
      exact ⟨x, c, ⟨rfl, hX⟩, hf⟩
  constructor
  · rintro rfl
    refine ⟨funext fun u => funext fun b => propext ?_, funext fun w => funext fun b => propext ?_⟩
    · rw [hnil, foldR_iff]
      exact Iff.rfl
    · obtain ⟨x, xs⟩ := w
      rw [hcons, hd, foldR_iff]
      exact exists_congr fun c => and_congr_left' (foldR_iff e f xs c).symm
  · rintro ⟨h1, h2⟩
    funext xs b
    apply propext
    rw [foldR_iff]
    induction xs generalizing b with
    | nil =>
      rw [← hnil h () b, Iff.of_eq (congrFun (congrFun h1 ()) b)]
      exact Iff.rfl
    | cons x xs ih =>
      rw [← hcons h x xs b, Iff.of_eq (congrFun (congrFun h2 (x, xs)) b), hd]
      simp only [ih, List.foldr_cons]

/-- Freyd.Alg.relCata_mapAlg_cancel at the list functor: `⦇e, f⦈ʳ` after the list constructors `[nil, cons]`. -/
@[rel law] theorem foldRCancel (e : Obj.one ⟶ B) (f : A × B ⟶ B) :
    [Λ (⊥ : Obj.one ⟶ A) ≫ elems, cons] ≫ ⦇e, f⦈ʳ = [e, (𝟙 × ⦇e, f⦈ʳ) ≫ f] := by
  obtain ⟨h1, h2⟩ := (foldrUP e f _).1 rfl
  unfold junc
  rw [Core.Rel.junc_comp, h1, h2]

/-- The `cons` half of `foldRCancel` (AOP §3.2 cancellation): `cons ⦇e, f⦈ʳ = (𝟙 × ⦇e, f⦈ʳ) f`. -/
@[rel law] theorem foldRCons (e : Obj.one ⟶ B) (f : A × B ⟶ B) : cons ≫ ⦇e, f⦈ʳ = (𝟙 × ⦇e, f⦈ʳ) ≫ f :=
  ((foldrUP e f _).1 rfl).2

/-- The `nil` half of `foldRCancel` (AOP §3.2 cancellation): `nil ⦇e, f⦈ʳ = e`. -/
@[rel law] theorem foldRNil (e : Obj.one ⟶ B) (f : A × B ⟶ B) : (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ ⦇e, f⦈ʳ = e :=
  ((foldrUP e f _).1 rfl).1

/-- Reflection (AOP §3.2): the fold of the list constructors is `𝟙`, by the universal property at `h = 𝟙`. -/
@[rel law] theorem foldRId : ⦇Λ (⊥ : Obj.one ⟶ A) ≫ elems, cons⦈ʳ = (𝟙 : A.L ⟶ A.L) :=
  ((foldrUP _ _ 𝟙).2 ⟨Relation.comp_eq,
    calc (cons : A × A.L ⟶ A.L) ≫ 𝟙 = cons := by rel_step [] (Relation.comp_eq (r := (cons : A × A.L ⟶ A.L)))
      _ = 𝟙 ≫ cons := by rel_step [] (Relation.eq_comp (r := (cons : A × A.L ⟶ A.L))).symm
      _ = (𝟙 × 𝟙) ≫ cons := by rel_step [] (Core.BiRelator.prod.map_id A.El A.L.El).symm⟩).symm

/-- Freyd.Alg.pair_relCata_eq_relCata_pair (banana split): two folds of one list are one fold into pairs. -/
@[rel law] theorem foldRPair {C' : Obj} (e : Obj.one ⟶ B) (f : A × B ⟶ B) (e2 : Obj.one ⟶ C') (f2 : A × C' ⟶ C') :
    ⟨⦇e, f⦈ʳ, ⦇e2, f2⦈ʳ⟩ = ⦇⟨e, e2⟩, ⟨(𝟙 × π₁) ≫ f, (𝟙 × π₂) ≫ f2⟩⦈ʳ := by
  funext xs w
  obtain ⟨b, c⟩ := w
  apply propext
  show ⦇e, f⦈ʳ xs b ∧ ⦇e2, f2⦈ʳ xs c ↔ _
  rw [foldR_iff, foldR_iff, foldR_iff]
  induction xs generalizing b c with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    constructor
    · rintro ⟨⟨b', hb, hf⟩, ⟨c', hc, hg⟩⟩
      exact ⟨(b', c'), (ih b' c').1 ⟨hb, hc⟩, ⟨(x, b'), ⟨rfl, rfl⟩, hf⟩, ⟨(x, c'), ⟨rfl, rfl⟩, hg⟩⟩
    · rintro ⟨⟨b', c'⟩, hw, ⟨p, hp, hf⟩, ⟨q, hq, hg⟩⟩
      obtain rfl : p = (x, b') := Prod.ext hp.1.symm hp.2
      obtain rfl : q = (x, c') := Prod.ext hq.1.symm hq.2
      obtain ⟨hb, hc⟩ := (ih b' c').2 hw
      exact ⟨⟨b', hb, hf⟩, ⟨c', hc, hg⟩⟩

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
    simp [Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, pair, Relation.Comp, Core.Rel.rpair, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂,
      Core.Rel.graph, flip]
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

/-- **The cancellation law of `⦇e, S⦈` on `ℕ`** (B&dM §2.6, at `α = [0, succ]`): the fold after a constructor is
    the algebra after the fold, `[0, succ] ≫ ⦇e, S⦈ = [e, ⦇e, S⦈ ≫ S]`, read off `natDen_iff` on each summand. -/
@[rel law] theorem foldNCancel (e : Obj.one ⟶ B) (S : B ⟶ B) :
    [({((), 0)} : Obj.one ⟶ Obj.nat), succ 𝟙] ≫ ⦇e, S⦈ = [e, ⦇e, S⦈ ≫ S] := by
  have hn : ∀ n b, ⦇e, S⦈ n b ↔ (n = 0 ∧ e () b) ∨ ∃ m, n = m + 1 ∧ ∃ c, ⦇e, S⦈ m c ∧ S c b := fun n b =>
    (Rel.Lang.natDen_iff _ n b).trans (or_congr (and_congr_right fun _ => Rel.Lang.junc_inl) (exists_congr fun _ =>
      and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => Rel.Lang.junc_inr))
  funext s b
  apply propext
  rcases s with u | m
  · simp [junc, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Relation.Comp, Singleton.singleton, lit, Core.Rel.graph,
      flip, hn 0]
    exact ⟨fun h => ⟨(), h⟩, fun h => h.elim fun _ h => h⟩
  · simp [junc, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Relation.Comp, succ, Rel.Lang.succOn, Core.Rel.graph,
      flip, hn (m + 1)]

/-- **`hyloL`'s universal property**: where `c ∋ᶠ` is well-founded, `hyloL c h` is the one `X = c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h`;
    the step is `hyloStep` at `F(X) = 1 + A × X` (`foldrF`), so it is `hyloUP`. -/
theorem hyloL_up {C : Obj} (c : C ⟶ Obj.one + (A × C)) (h : Obj.one + (A × B) ⟶ B)
    (wf : ∀ a, Acc (fun x a => ∃ s, c a s ∧ (Rel.Lang.foldrF A).mem C.El s x) a) (X : C ⟶ B) :
    X = c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h ↔ X = hyloL c h := by
  have e : (fun X : C ⟶ B => c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h) =
      Rel.Core.hyloStep (Rel.Lang.foldrF A).relator.toMonoRelator c h := by
    funext X a b
    refine propext (exists_congr fun s => and_congr_right fun _ => exists_congr fun t => and_congr_left fun _ => ?_)
    show _ ↔ Sum.LiftRel (@Eq Unit) (Core.Rel.rprodMap (@Eq A.El) X) s t
    rcases s with u | ⟨x, y⟩ <;> rcases t with v | ⟨x', b'⟩ <;>
      simp [junc, inl, inr, prod, Relation.Comp, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.rprodMap,
        Core.Rel.graph]
  show X = (fun X : C ⟶ B => c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h) X ↔ X = Core.Rel.mu (fun X : C ⟶ B => c ≫ [inl, (𝟙 × X) ≫ inr] ≫ h)
  rw [e]
  exact ⟨fun hX => Rel.Core.thm63_unique (Rel.Lang.foldrF A).membership _ (Rel.Core.inductive_of_acc wf) hX
    (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm, fun e => e ▸ (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm⟩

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

/-- Fusion of the right fold (B&dM p.260, `foldrDen_fusion` lifted): `⦇e, f⦈ʳ ≤ ⦇e', g⦈ʳ ≫ R` when the seed and the step
    of `⦇e, f⦈ʳ` are `R` of those of `⦇e', g⦈ʳ`; by induction on the list through `foldR_iff`. -/
@[rel law] theorem foldRFusion {C : Obj} {e : Obj.one ⟶ B} {f : A × B ⟶ B} {e' : Obj.one ⟶ C} {g : A × C ⟶ C}
    {R : C ⟶ B} (he : e ≤ e' ≫ R) (hS : ⟨π₁, π₂ ≫ R⟩ ≫ f ≤ g ≫ R) : ⦇e, f⦈ʳ ≤ ⦇e', g⦈ʳ ≫ R := by
  intro xs v h
  rw [foldR_iff] at h
  induction xs generalizing v with
  | nil =>
    obtain ⟨w, hw, hR⟩ := he () v h
    exact ⟨w, (foldR_iff _ _ _ _).2 hw, hR⟩
  | cons x xs ih =>
    obtain ⟨u, hu, hf⟩ := h
    obtain ⟨w, hw, hR⟩ := ih u hu
    obtain ⟨w', hg, hR'⟩ := hS (x, w) v ⟨(x, u), ⟨rfl, w, rfl, hR⟩, hf⟩
    exact ⟨w', (foldR_iff _ _ _ _).2 ⟨w, (foldR_iff _ _ _ _).1 hw, hg⟩, hR'⟩

/-- A fold of a simple seed and a simple step is simple: one value per list. -/
@[rel law] theorem foldRSimple (e : Obj.one ⟶ B) (f : A × B ⟶ B) (he : e° ≫ e ≤ 𝟙) (hf : f° ≫ f ≤ 𝟙) :
    (foldR e f)° ≫ foldR e f ≤ 𝟙 := by
  have h : ∀ xs : List A.El, ∀ v v', foldR e f xs v → foldR e f xs v' → v = v' := by
    intro xs
    induction xs with
    | nil =>
      intro v v' h h'
      obtain ⟨a, rfl, m, -, hm⟩ := (Rel.Lang.foldrDen_empty _ _ _).1 h
      obtain ⟨a', rfl, m', -, hm'⟩ := (Rel.Lang.foldrDen_empty _ _ _).1 h'
      cases m; cases m'
      exact he _ _ ⟨(), hm, hm'⟩
    | cons x xs ih =>
      intro v v' h h'
      obtain ⟨u, hu, hs⟩ := (Rel.Lang.foldrDen_cons _ _ _ _ _).1 h
      obtain ⟨u', hu', hs'⟩ := (Rel.Lang.foldrDen_cons _ _ _ _ _).1 h'
      obtain rfl := ih u u' hu hu'
      exact hf _ _ ⟨_, hs, hs'⟩
  rintro v v' ⟨xs, hv, hv'⟩
  exact h xs v v' hv hv'

/-- A fold of an entire seed and an entire step is entire: a value at every list. -/
@[rel law] theorem foldREntire (e : Obj.one ⟶ B) (f : A × B ⟶ B) (he : dom e = 𝟙) (hf : dom f = 𝟙) :
    dom (foldR e f) = 𝟙 := by
  have h : ∀ xs : List A.El, ∃ v, foldR e f xs v := by
    intro xs
    induction xs with
    | nil =>
      have hd : dom e () () := by rw [he]
      obtain ⟨-, v, hv, -⟩ := hd
      exact ⟨v, (Rel.Lang.foldrDen_empty _ _ _).2 ⟨v, rfl, (), hv, hv⟩⟩
    | cons x xs ih =>
      obtain ⟨u, hu⟩ := ih
      have hd : dom f (x, u) (x, u) := by rw [hf]
      obtain ⟨-, w, hw, -⟩ := hd
      exact ⟨w, (Rel.Lang.foldrDen_cons _ _ _ _ _).2 ⟨u, hu, hw⟩⟩
  funext xs ys
  apply propext
  refine ⟨fun hd => hd.1, fun e' => ?_⟩
  subst e'
  obtain ⟨v, hv⟩ := h xs
  exact ⟨rfl, v, hv, hv⟩

/-- A one-row relation `{((), v)}` is entire. -/
@[rel law] theorem litOneEntire (v : B.El) : dom ({((), v)} : Obj.one ⟶ B) = 𝟙 := by
  funext a b
  apply propext
  simp [dom, Relation.Comp, flip]
  exact ⟨v, rfl⟩

/-- A one-row relation `{((), v)}` is simple. -/
@[rel law] theorem litOneSimple (v : B.El) : ({((), v)} : Obj.one ⟶ B)° ≫ {((), v)} ≤ 𝟙 := by
  rintro b b' ⟨m, h, h'⟩
  simp at h h'
  exact congrArg Prod.snd (h.trans h'.symm)

-- `dom` and `⊓` distribute over `⊔`: the distributive allegory's lattice laws, cited by program calcs
attribute [rel law] Core.DistributiveAllegory.dom_sup inf_sup_right sup_idem

/-- `R ⊔ S` is entire where `R` is. -/
@[rel law] theorem domSupEntire {C : Obj} (R S : C ⟶ B) (h : dom R = 𝟙) : dom (R ⊔ S) = 𝟙 := by
  funext a b
  apply propext
  refine ⟨fun hd => hd.1, fun e' => ?_⟩
  subst e'
  have hd : dom R a a := by rw [h]
  obtain ⟨-, v, hv, -⟩ := hd
  exact ⟨rfl, v, Or.inl hv, Or.inl hv⟩

/-- `⊤ e` is entire where `e` is: every point reaches `()`. -/
@[rel law] theorem topCompEntire {C : Obj} (e : Obj.one ⟶ B) (h : dom e = 𝟙) : dom ((⊤ : C ⟶ Obj.one) ≫ e) = 𝟙 := by
  funext a b
  apply propext
  refine ⟨fun hd => hd.1, fun e' => ?_⟩
  subst e'
  have hd : dom e () () := by rw [h]
  obtain ⟨-, v, hv, -⟩ := hd
  exact ⟨rfl, v, ⟨(), trivial, hv⟩, ⟨(), trivial, hv⟩⟩

/-- Fusion of the right fold, the equality (AOP §3.2): `⦇e, f⦈ʳ T = ⦇e', g⦈ʳ` when `e T = e'` and `f T = (𝟙 × T) g`. -/
@[rel law] theorem foldrFusion {C : Obj} {e : Obj.one ⟶ B} {f : A × B ⟶ B} {e' : Obj.one ⟶ C} {g : A × C ⟶ C}
    {T : B ⟶ C} (he : e ≫ T = e') (hS : f ≫ T = (𝟙 × T) ≫ g) : ⦇e, f⦈ʳ ≫ T = ⦇e', g⦈ʳ := by
  obtain ⟨h1, h2⟩ := (foldrUP e f _).1 rfl
  have hp : ∀ X : A.L ⟶ B, (𝟙 × X) ≫ (𝟙 × T) ≫ g = (𝟙 × (X ≫ T)) ≫ g := fun X => by
    rw [← Relation.comp_assoc]
    simp only [prod, Core.BiRelator.prod.map_comp, Relation.comp_eq]
  refine (foldrUP e' g _).2 ⟨?_, ?_⟩
  · rw [← Relation.comp_assoc, h1, he]
  · rw [← Relation.comp_assoc, h2, Relation.comp_assoc, hS, hp]

/-- Type functor fusion (AOP (2.14)) on the left fold: `L(f) ⦇e, S⦈ = ⦇e, (𝟙 × f) S⦈`; companion (2.7c) tfun-fusion, p.13. -/
@[rel law] theorem fmapFusion {C : Obj} (f : A ⟶ B) (e : Obj.one ⟶ C) (S : C × B ⟶ C) :
    L f ≫ ⦇e, S⦈ = ⦇e, (𝟙 × f) ≫ S⦈ := by
  rw [L, foldL, foldL, ← Lang.mapDen_eq_listRelator, Lang.mapDen_foldDen, Core.Rel.rpair_comp_eq_rprodMap]; rfl

/-- `Λ 𝟘` names the empty list, the `nil` of the left fold's datatype. -/
theorem lamDen_bot_iff (u : Obj.one.El) (a : List A.El) : Rel.Lang.lamDen (⊥ : Obj.one ⟶ A) u a ↔ a = [] := by
  rw [Rel.Lang.lamDen_iff]
  constructor
  · rintro ⟨-, h⟩
    exact List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)
  · rintro rfl
    exact ⟨List.Pairwise.nil, fun b => by simp⟩

/-- `nil = Λ 𝟘 elems` is the constant `[]` out of the unit, the `nil` leg of the list algebra `listSnoc`. -/
@[rel law] theorem nilGraph : (Λ (⊥ : Obj.one ⟶ A) ≫ elems : Obj.one ⟶ A.L) = Core.Rel.graph fun _ => [] := by
  rw [Λ_elems]
  funext u a
  simp [Core.Rel.graph, lamDen_bot_iff (A := A)]

/-- Out of the unit object `⊤ ran(e) = e`: `ran(e)` keeps `e`'s values and the one source sees them all; the leg
    `foldH` (`Lang.foldStep_eq`) puts where the fold's `e` stands; companion (5.12) fold body, p.23. -/
theorem topRan (e : Obj.one ⟶ B) : (⊤ ≫ (𝟙 ⊓ (ran e)° ≫ ⊤) : Obj.one ⟶ B) = e :=
  -- ran(e) is coreflexive, so it is its own converse
  calc (⊤ ≫ (𝟙 ⊓ (ran e)° ≫ ⊤) : Obj.one ⟶ B) = ⊤ ≫ (𝟙 ⊓ ran e ≫ ⊤) :=
        congrArg (fun Q => (⊤ : Obj.one ⟶ B) ≫ (𝟙 ⊓ Q ≫ ⊤))
          (Core.Allegory.corefl_recip (C := Core.RelObj) (X := .of B.El) (show ran e ≤ 𝟙 from inf_le_left))
    -- 𝟙 ⊓ Q ⊤ = Q for a coreflexive Q
    _ = ⊤ ≫ ran e :=
      congrArg ((⊤ : Obj.one ⟶ B) ≫ ·) (Core.Allegory.id_inf_corefl_top (C := Core.RelObj) (Y := .of B.El) (Q := ran e) inf_le_left)
    -- the unit's ⊤ is below 𝟙
    _ = e := Core.Allegory.top_comp_ran (C := Core.RelObj) (U := .of Obj.one.El) (Y := .of B.El) Core.Rel.unitObj e

/-- `[nil, snoc]` is the initial algebra `α` of `Lang.listSnoc` (B&dM 6.1), so its laws (`fold_alpha`, Lambek's
    `α α° = 𝟙`) read on the Obj-level constructors. -/
@[rel law] theorem juncNilSnoc :
    Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc = Core.Rel.graph (Rel.Lang.listSnoc A).alpha :=
  -- nil is the constant [], then [graph f, graph g] = graph [f, g]
  (congrArg (Core.Rel.junc · Row.snoc) nilGraph).trans (Core.Rel.junc_graph _ _)

/-- The body of the left fold, `nil° e ∪ snoc° (X × 𝟙) f`, is `Lang.foldStep`, the body `foldUP` reads as the
    hylomorphism `[nil, snoc]° F(X) [⊤ ran(e), f]` (`Lang.foldStep_eq`), `F(X) = 𝟙 + X × 𝟙` the sum map. -/
theorem foldBody (e : Obj.one ⟶ B) (f : B × A ⟶ B) (X : A.L ⟶ B) :
    (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (X × 𝟙) ≫ f = Rel.Lang.foldStep (ran e) f X := Eq.symm <|
  calc Rel.Lang.foldStep (ran e) f X
    -- (5.12) the body is the hylomorphism step [nil, snoc]° F(X) [⊤ ran(e), f]
    _ = (Core.Rel.junc (Core.Rel.graph fun _ => []) Row.snoc)° ≫ Sum.LiftRel (@Eq Obj.one.El) (X × 𝟙) ≫
          Core.Rel.junc (⊤ ≫ (𝟙 ⊓ (ran e)° ≫ ⊤)) f := congrFun (Rel.Lang.foldStep_eq _ _) X
    -- ⊤ ran(e) = e out of the unit
    _ = (Core.Rel.junc (Core.Rel.graph fun _ => []) Row.snoc)° ≫ Sum.LiftRel (@Eq Obj.one.El) (X × 𝟙) ≫
          Core.Rel.junc e f := by rw [topRan e]
    -- nil is the constant []
    _ = (Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc)° ≫ Sum.LiftRel (@Eq Obj.one.El) (X × 𝟙) ≫
          Core.Rel.junc e f := by rw [nilGraph]
    -- F(X) = [𝟙 inl, (X × 𝟙) inr], the sum map
    _ = (Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc)° ≫
          Core.Rel.junc (𝟙 ≫ Core.Rel.inl) ((X × 𝟙) ≫ Core.Rel.inr) ≫ Core.Rel.junc e f := by
        rw [Core.Rel.junc_inl_inr_eq_liftRel]
    -- (R + S) [T, U] = [R T, S U]
    _ = (Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc)° ≫ Core.Rel.junc (𝟙 ≫ e) ((X × 𝟙) ≫ f) := by
        rw [Core.Rel.sumMap_junc]
    -- [R, S]° = R° inl ∪ S° inr
    _ = ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ Core.Rel.inl ⊔ Row.snoc° ≫ Core.Rel.inr) ≫
          Core.Rel.junc (𝟙 ≫ e) ((X × 𝟙) ≫ f) := by rw [Core.Rel.junc_recip]
    -- (R ∪ S) T = R T ∪ S T; inl [R, S] = R, inr [R, S] = S
    _ = ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ Core.Rel.inl) ≫ Core.Rel.junc (𝟙 ≫ e) ((X × 𝟙) ≫ f) ⊔
          (Row.snoc° ≫ Core.Rel.inr) ≫ Core.Rel.junc (𝟙 ≫ e) ((X × 𝟙) ≫ f) := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ Core.Rel.inl)
          (Row.snoc° ≫ Core.Rel.inr) (Core.Rel.junc (𝟙 ≫ e) ((X × 𝟙) ≫ f)))
    _ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ 𝟙 ≫ e ⊔ Row.snoc° ≫ (X × 𝟙) ≫ f := by
        rw [Relation.comp_assoc, Relation.comp_assoc, Core.Rel.inl_junc, Core.Rel.inr_junc]
    _ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (X × 𝟙) ≫ f := by rw [Relation.eq_comp]

/-- Freyd.Alg.relCata_cancel (02-categories.typ:42) at the list `[nil, snoc]`: `⦇e, f⦈` satisfies its own defining
    equation, read through the converses of the constructors; the fixed point of B&dM (5.12) (`Lang.foldUP`). -/
@[rel law] theorem foldLCancel (e : Obj.one ⟶ B) (f : B × A ⟶ B) :
    ⦇e, f⦈ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f :=
  calc ⦇e, f⦈
    -- (5.12) ⦇e, f⦈ is the fixed point of its body
    _ = Rel.Lang.foldStep (ran e) f ⦇e, f⦈ := (Rel.Lang.foldUP (ran e) f _).2 rfl
    _ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f := (foldBody e f _).symm

/-- companion (6.2) `relCata_le_of_prefixed` (p.146): `⦇e, f⦈` is below every prefixed point `X` of its body
    `nil° e ∪ snoc° (X × 𝟙) f`, as it is the body's least fixed point (Knaster–Tarski, `mu_le`). -/
@[rel law] theorem foldLe {e : Obj.one ⟶ B} {f : B × A ⟶ B} {X : A.L ⟶ B}
    (h : (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (X × 𝟙) ≫ f ≤ X) : ⦇e, f⦈ ≤ X :=
  Core.Rel.mu_le <|
  calc Rel.Lang.foldStep (ran e) f X = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (X × 𝟙) ≫ f := (foldBody e f X).symm
    _ ≤ X := h

/-- companion (6.3) `le_relCata_of_postfixed` (p.146): `⦇e, f⦈` is above every postfixed point `X` of its body: `X`
    is below the greatest fixed point `ν`, and `ν = ⦇e, f⦈` as the body has one fixed point (Theorem 6.3, `foldUP`). -/
@[rel law] theorem leFold {e : Obj.one ⟶ B} {f : B × A ⟶ B} {X : A.L ⟶ B}
    (h : X ≤ (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (X × 𝟙) ≫ f) : X ≤ ⦇e, f⦈ :=
  calc X
    -- X ⊑ φ X ⟹ X ⊑ νφ, φ the body read as `Lang.foldStep`
    _ ≤ Core.Rel.nu (Rel.Lang.foldStep (ran e) f) := Core.Rel.le_nu (h.trans (foldBody e f X).le)
    -- Theorem 6.3: νφ is a fixed point, so it is ⦇e, f⦈
    _ = ⦇e, f⦈ := (Rel.Lang.foldUP (ran e) f _).1 (Core.Rel.nu_fix (by
        rw [Rel.Lang.foldStep_eq]; exact Core.hyloStep_mono _ _ _)).symm

/-- The left fold's datatype read through its constructors, `α α° = 𝟙` with `α = [nil, snoc]` (AOP
    `recip_alpha_alpha`), whiskered by junctions: `nil nil° = 𝟙`, `snoc snoc° = 𝟙`, `nil snoc° = 𝟘`. -/
@[rel law] theorem nilSnocRecip {D E C : Obj} (P : D ⟶ Obj.one) (Q : D ⟶ B × A) (Y : B ⟶ A.L) (P' : Obj.one ⟶ C)
    (X : A.L ⟶ E) (Q' : E × A ⟶ C) :
    (P ≫ (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ⊔ Q ≫ (Y × 𝟙) ≫ Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ P' ⊔ Row.snoc° ≫ (X × 𝟙) ≫ Q') =
      P ≫ P' ⊔ Q ≫ (Y ≫ X × 𝟙) ≫ Q' :=
  calc (P ≫ (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ⊔ Q ≫ (Y × 𝟙) ≫ Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ P' ⊔ Row.snoc° ≫ (X × 𝟙) ≫ Q')
    -- inl [nil, snoc] = nil
    _ = (P ≫ Core.Rel.inl ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc ⊔ Q ≫ (Y × 𝟙) ≫ Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ P' ⊔ Row.snoc° ≫ (X × 𝟙) ≫ Q') := by
        rel_step [] (Core.Rel.inl_junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc)
    -- inr [nil, snoc] = snoc
    _ = (P ≫ Core.Rel.inl ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ P' ⊔ Row.snoc° ≫ (X × 𝟙) ≫ Q') := by
        rel_step [] (Core.Rel.inr_junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc)
    -- (R ∪ S) T = R T ∪ S T
    _ = ((P ≫ Core.Rel.inl ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ P' ⊔ Row.snoc° ≫ (X × 𝟙) ≫ Q') := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (P ≫ Core.Rel.inl) (Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) (Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc))
    -- inl [P', (X × 𝟙) Q'] = P'
    _ = ((P ≫ Core.Rel.inl ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ Core.Rel.inl ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q') ⊔ Row.snoc° ≫ (X × 𝟙) ≫ Q') := by
        rel_step [] (Core.Rel.inl_junc P' ((X × 𝟙) ≫ Q'))
    -- inr [P', (X × 𝟙) Q'] = (X × 𝟙) Q'
    _ = ((P ≫ Core.Rel.inl ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ Core.Rel.inl ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q') ⊔ Row.snoc° ≫ Core.Rel.inr ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q')) := by
        rel_step [] (Core.Rel.inr_junc P' ((X × 𝟙) ≫ Q'))
    -- (R ∪ S) T = R T ∪ S T
    _ = ((P ≫ Core.Rel.inl ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc) ≫ (((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ Core.Rel.inl ⊔ Row.snoc° ≫ Core.Rel.inr) ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q')) := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ Core.Rel.inl) (Row.snoc° ≫ Core.Rel.inr) (Core.Rel.junc P' ((X × 𝟙) ≫ Q')))
    -- [R, S]° = R° inl ∪ S° inr
    _ = ((P ≫ Core.Rel.inl ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) ≫ Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc) ≫ ((Core.Rel.junc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc)° ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q')) := by
        rel_step [] (Core.Rel.junc_recip (Λ (⊥ : Obj.one ⟶ A) ≫ elems) Row.snoc)
    -- [nil, snoc] is the list algebra α, and α α° = 𝟙 (Lambek, B&dM 6.1)
    _ = (P ≫ Core.Rel.inl ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q') := 
        Relation.comp_assoc.trans <| congrArg (_ ≫ ·) <| Relation.comp_assoc.symm.trans <|
          (congrArg (· ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q')) <| (congrArg (fun g => g ≫ g°) juncNilSnoc).trans <|
            le_antisymm (Rel.Lang.listSnoc A).alpha_comp_recip_le (Core.Rel.graph_map _).1).trans Relation.eq_comp
    -- (R ∪ S) T = R T ∪ S T
    _ = P ≫ Core.Rel.inl ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q') ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q') := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (P ≫ Core.Rel.inl) (Q ≫ (Y × 𝟙) ≫ Core.Rel.inr) (Core.Rel.junc P' ((X × 𝟙) ≫ Q')))
    -- inl [R, S] = R
    _ = P ≫ P' ⊔ Q ≫ (Y × 𝟙) ≫ Core.Rel.inr ≫ Core.Rel.junc P' ((X × 𝟙) ≫ Q') := by rel_step [] (Core.Rel.inl_junc P' ((X × 𝟙) ≫ Q'))
    -- inr [R, S] = S
    _ = P ≫ P' ⊔ Q ≫ (Y × 𝟙) ≫ (X × 𝟙) ≫ Q' := by rel_step [] (Core.Rel.inr_junc P' ((X × 𝟙) ≫ Q'))
    -- (Y × 𝟙)(X × 𝟙) = Y X × 𝟙
    _ = P ≫ P' ⊔ Q ≫ (Y ≫ X × 𝟙) ≫ Q' := by rel_step [] (Core.BiRelator.prod.map_comp Y X (𝟙 : A ⟶ A) 𝟙)

/-- Fusion of the left fold (AOP (6.4)): (6.2) at `X ≜ ⦇e, f⦈ S`, whose prefix-point condition is this chain. -/
@[rel law] theorem foldLFusion {C : Obj} {e : Obj.one ⟶ B} {f : B × A ⟶ B} {e' : Obj.one ⟶ C} {g : C × A ⟶ C}
    {S : B ⟶ C} (he : e' ≤ e ≫ S) (hS : (S × 𝟙) ≫ g ≤ f ≫ S) : ⦇e', g⦈ ≤ ⦇e, f⦈ ≫ S :=
  foldLe <|
  calc (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ ((⦇e, f⦈ ≫ S) × 𝟙) ≫ g
      = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ (S × 𝟙) ≫ g := by
        rel_step [] (Core.BiRelator.prod.map_comp ⦇e, f⦈ S (𝟙 : A ⟶ A) 𝟙)
    _ ≤ (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ≫ S ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ (S × 𝟙) ≫ g := by rel_step [] he
    _ ≤ (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ≫ S ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f ≫ S := by rel_step [] hS
    _ = ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f) ≫ S := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e) (Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f) S)
    _ = ⦇e, f⦈ ≫ S := by rel_step [] (foldLCancel e f)

/-- Fusion of the left fold, the other inclusion (AOP (6.5)): (6.3) at `X ≜ ⦇e, f⦈ T`. -/
@[rel law] theorem compLeFold {C : Obj} {e : Obj.one ⟶ B} {f : B × A ⟶ B} {e' : Obj.one ⟶ C} {g : C × A ⟶ C}
    {T : B ⟶ C} (he : e ≫ T ≤ e') (hS : f ≫ T ≤ (T × 𝟙) ≫ g) : ⦇e, f⦈ ≫ T ≤ ⦇e', g⦈ :=
  leFold <|
  calc ⦇e, f⦈ ≫ T
      = ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f) ≫ T := by rel_step [] (foldLCancel e f)
    _ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ≫ T ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f ≫ T := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e) (Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f) T)
    _ ≤ (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ f ≫ T := by rel_step [] he
    _ ≤ (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e, f⦈ × 𝟙) ≫ (T × 𝟙) ≫ g := by rel_step [] hS
    _ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ ((⦇e, f⦈ ≫ T) × 𝟙) ≫ g := by
        rel_step [] (Core.BiRelator.prod.map_comp ⦇e, f⦈ T (𝟙 : A ⟶ A) 𝟙)

/-- Fusion of the left fold, the equality (AOP (6.4), (6.5)): `⦇e, f⦈ T = ⦇e', g⦈` when `e T = e'` and
    `f T = (T × 𝟙) g`. -/
@[rel law] theorem foldFusion {C : Obj} {e : Obj.one ⟶ B} {f : B × A ⟶ B} {e' : Obj.one ⟶ C} {g : C × A ⟶ C}
    {T : B ⟶ C} (he : e ≫ T = e') (hS : f ≫ T = (T × 𝟙) ≫ g) : ⦇e, f⦈ ≫ T = ⦇e', g⦈ :=
  le_antisymm (compLeFold he.le hS.le) (foldLFusion he.ge hS.ge)

/-- Reflection (AOP (6.3)) on the left fold: `⦇nil, snoc⦈ = 𝟙`, the fold of the constructors rebuilds its list. -/
@[rel law] theorem foldLReflect : (⦇Λ (⊥ : Obj.one ⟶ A) ≫ elems, Row.snoc⦈ : A.L ⟶ A.L) = 𝟙 :=
  -- (5.12) the fold is the initial-algebra fold ⦇[⊤ ran(nil), snoc]⦈ of listSnoc
  (Rel.Lang.foldDen_eq_fold _ _).trans <|
  -- ⊤ ran(nil) = nil out of the unit, and [nil, snoc] is the list algebra α
  (congrArg (Rel.Lang.listSnoc A).fold ((congrArg (Core.Rel.junc · Row.snoc) (topRan _)).trans juncNilSnoc)).trans <|
  -- reflection ⦇α⦈ = 𝟙 (B&dM 6.1)
  (Rel.Lang.listSnoc A).fold_alpha

/-- B&dM Corollary 6.2's simple half on the left fold (`InitialAlgebra.fold_simple` at `listSnoc`): `⦇e, f⦈` is simple
    when its seed `e` and its step `f` are, since then so is its algebra `[⊤ ran(e), f]`. -/
@[rel law] theorem foldLSimple {e : Obj.one ⟶ B} {f : B × A ⟶ B} (he : e° ≫ e ≤ 𝟙) (hf : f° ≫ f ≤ 𝟙) :
    (⦇e, f⦈ : A.L ⟶ B)° ≫ ⦇e, f⦈ ≤ 𝟙 :=
  (Rel.Lang.foldDen_eq_fold (ran e) f) ▸ (Rel.Lang.listSnoc A).fold_simple (Rel.Lang.foldF A).membership <| by
    rintro b b' ⟨s, h1, h2⟩
    rcases s with u | p
    · have h1 := Rel.Lang.junc_inl.1 (show Lang.foldH _ f (Sum.inl u) b from h1)
      have h2 := Rel.Lang.junc_inl.1 h2
      obtain ⟨_, -, rfl, _, ⟨-, o, -, hb⟩, -⟩ := h1
      obtain ⟨_, -, rfl, _, ⟨-, o', -, hb'⟩, -⟩ := h2
      obtain rfl : o = o' := Subsingleton.elim o o'
      exact he _ _ ⟨o, hb, hb'⟩
    · exact hf b b' ⟨p, show f p b from Rel.Lang.junc_inr.1 (show Lang.foldH _ f (Sum.inr p) b from h1),
        Rel.Lang.junc_inr.1 h2⟩

/-- The empty list is the one list of the empty bag: `nil bagify bagify° = nil`; pointwise because `bagify bagify°` is
    `List.Perm`. -/
@[rel law] theorem nilBagifyRecip :
    ((Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ bagify ≫ bagify° : Obj.one ⟶ A.L) = Λ ⊥ ≫ elems := by
  rw [show (bagify : A.L ⟶ A.Bag) ≫ bagify° = List.Perm from Rel.Lang.bagify_perm]
  rw [Λ_elems]
  refine Core.Rel.ext fun u l => ⟨?_, ?_⟩
  · simp only [Relation.Comp, lamDen_bot_iff (A := A)]
    rintro ⟨_, rfl, h⟩
    exact List.nil_perm.1 h
  · simp only [Relation.Comp, lamDen_bot_iff (A := A)]
    rintro rfl
    exact ⟨_, rfl, List.Perm.refl _⟩

/-- freyd `hylo_fixed` (06-recursive.typ:120, companion Theorem 6.2): at the list datatype `α = [nil, snoc]`,
    `H = ⦇e,S⦈°⦇e',S'⦈` is a fixed point of the hylomorphism body `e°e' ∪ S°(X×𝟙)S'`. -/
@[rel law] theorem hyloFix {C : Obj} (e : Obj.one ⟶ B) (S : B × A ⟶ B) (e' : Obj.one ⟶ C) (S' : C × A ⟶ C) :
    e° ≫ e' ⊔ S° ≫ (⦇e, S⦈° ≫ ⦇e', S'⦈ × 𝟙) ≫ S' = ⦇e, S⦈° ≫ ⦇e', S'⦈ := Eq.symm <|
  calc ⦇e, S⦈° ≫ ⦇e', S'⦈
      = ⦇e, S⦈° ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e', S'⦈ × 𝟙) ≫ S') := by rel_step [] (foldLCancel e' S')
    _ = (e° ≫ (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ⊔ S° ≫ (⦇e, S⦈ × 𝟙)° ≫ Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e', S'⦈ × 𝟙) ≫ S') := by
        rel_step [] (foldLCancel e S)
    _ = (e° ≫ (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ⊔ S° ≫ (⦇e, S⦈° × 𝟙) ≫ Row.snoc) ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e', S'⦈ × 𝟙) ≫ S') := by
        rel_step [] (Core.BiRelator.prod_map_recip ⦇e, S⦈ (𝟙 : A ⟶ A))
    _ = e° ≫ e' ⊔ S° ≫ (⦇e, S⦈° ≫ ⦇e', S'⦈ × 𝟙) ≫ S' := nilSnocRecip _ _ _ _ _ _

/-- freyd `hylo_le_of_prefixed` (06-recursive.typ:123), the `≤` half of `hylo_eq_mu`: `⦇e,S⦈°⦇e',S'⦈` is below every
    prefixed point `X` of the body; left division, (6.2), left division. -/
@[rel law] theorem hyloLe {C : Obj} (e : Obj.one ⟶ B) (S : B × A ⟶ B) (e' : Obj.one ⟶ C) (S' : C × A ⟶ C) (X : B ⟶ C)
    (h : e° ≫ e' ⊔ S° ≫ (X × 𝟙) ≫ S' ≤ X) : ⦇e, S⦈° ≫ ⦇e', S'⦈ ≤ X :=
  (Core.Rel.galois_ldiv ⦇e, S⦈°).l_le <| foldLe <| (Core.Rel.galois_ldiv ⦇e, S⦈°).le_u <|
  calc ⦇e, S⦈° ≫ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e, S⦈° \ X × 𝟙) ≫ S')
      = (e° ≫ (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ⊔ S° ≫ (⦇e, S⦈ × 𝟙)° ≫ Row.snoc) ≫
          ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e, S⦈° \ X × 𝟙) ≫ S') := by rel_step [] (foldLCancel e S)
    _ = (e° ≫ (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ⊔ S° ≫ (⦇e, S⦈° × 𝟙) ≫ Row.snoc) ≫
          ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e' ⊔ Row.snoc° ≫ (⦇e, S⦈° \ X × 𝟙) ≫ S') := by
        rel_step [] (Core.BiRelator.prod_map_recip ⦇e, S⦈ (𝟙 : A ⟶ A))
    _ = e° ≫ e' ⊔ S° ≫ (⦇e, S⦈° ≫ (⦇e, S⦈° \ X) × 𝟙) ≫ S' := nilSnocRecip _ _ _ _ _ _
    _ ≤ e° ≫ e' ⊔ S° ≫ (X × 𝟙) ≫ S' := by rel_step [] ((Core.Rel.galois_ldiv ⦇e, S⦈°).l_u_le X)
    _ ≤ X := h

/-- `𝟙 ≤ R` gives `S ≤ R S`: `𝟙 ≤ R` whiskered by `S`. -/
@[rel law] theorem leIdComp {D : Obj} {R : A ⟶ A} (h : 𝟙 ≤ R) (S : A ⟶ D) : S ≤ R ≫ S :=
  (Relation.eq_comp (r := S)).symm.le.trans (Core.Rel.comp_mono h le_rfl)

-- the fields of `Core.BiRelator`, so a calc step may cite `sumRelator.map_comp` and a body read `sumRelator.map`
/-! ### The list rows under `L`: `cat`, `τ` and `at(i)` move positions only, so they commute with `L S` -/

/-- `τ` is natural: `Λ(𝟙) elems L(S) = S Λ(𝟙) elems`, the singleton of an `S`-image is the `L(S)`-image of the
    singleton. -/
@[rel law] theorem tauNat (S : A ⟶ B) : (Λ 𝟙 ≫ elems) ≫ L S = S ≫ Λ 𝟙 ≫ elems := by
  simp only [Λ_elems]
  refine Core.Rel.ext fun a ys => ?_
  simp only [Relation.Comp, Lang.lamDen_id_iff, exists_eq_left, L, ← Lang.mapDen_eq_listRelator, Lang.mapDen_all2]
  constructor
  · intro h
    obtain ⟨b, ys', hb, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
    exact ⟨b, hb, by rw [List.forall₂_nil_left_iff.1 h']⟩
  · rintro ⟨b, hb, rfl⟩
    exact List.Forall₂.cons hb List.Forall₂.nil

/-- A singleton list of a singleton is its own extreme: `τ elems ⊑ τ elems τ elems est(Q)`, `est(Q) = ∋ ⊓ ((Q ⊔ 𝟙) / ∋)°`. -/
@[rel law] theorem tauEstPt (Q : A.L ⟶ A.L) :
    Λ 𝟙 ≫ elems ≤ (Λ 𝟙 ≫ elems) ≫ (Λ 𝟙 ≫ elems) ≫ (∋ ⊓ ((Q ⊔ 𝟙) / ∋)°) := by
  simp only [Λ_elems]
  intro x ys h
  simp only [Relation.Comp, Lang.lamDen_id_iff, exists_eq_left] at h ⊢
  subst h
  simp only [Core.Rel.rdiv_apply, «∋», flip, Lang.memDen, Lang.listMem, Pi.inf_apply, inf_Prop_eq, Pi.sup_apply,
    sup_Prop_eq]
  exact ⟨[[x]], (Lang.lamDen_id_iff (A := A.L) [x] [[x]]).2 rfl, by simp, by simp⟩

/-- `at(i)` is lax natural: `L(S) at(i) ⊑ at(i) S`, an equality only where `S` is entire on the other members. -/
@[rel law] theorem atLax (i : Nat) (S : A ⟶ B) : L S ≫ «at» i ≤ «at» i ≫ S := by
  rintro xs b ⟨ys, h, hb⟩
  simp only [L, ← Lang.mapDen_eq_listRelator, Lang.mapDen_all2] at h
  revert hb
  induction h generalizing i with
  | nil => intro hb; simp [«at»] at hb
  | cons hab _ ih =>
    intro hb
    cases i with
    | zero => simp only [«at», List.getElem?_cons_zero, Option.some.injEq] at hb; exact ⟨_, rfl, hb ▸ hab⟩
    | succ i =>
      obtain ⟨a, ha, hs⟩ := ih i hb
      exact ⟨a, by simpa [«at»] using ha, hs⟩

/-- The prelude's `tail` pointwise: `xs` to `xs.tail`, `[]` to `[]`. -/
theorem tailRP_iff {C : Obj} (xs ys : List C.El) :
    (cons° ≫ π₂ ⊔ (𝟙 - dom cons°) : C.L ⟶ C.L) xs ys ↔ ys = xs.tail := by
  cases xs <;> simp [cons, π₂, dom, Core.Rel.graph, Relation.Comp, flip, eq_comm]

/-- `tail` is lax natural: `L(S) tail ⊑ tail L(S)`. -/
@[rel law] theorem tailLax (S : A ⟶ B) :
    L S ≫ (cons° ≫ π₂ ⊔ (𝟙 - dom cons°)) ≤ (cons° ≫ π₂ ⊔ (𝟙 - dom cons°)) ≫ L S := by
  rintro xs zs ⟨ys, h, ht⟩
  rw [tailRP_iff] at ht
  subst ht
  refine ⟨xs.tail, (tailRP_iff _ _).2 rfl, ?_⟩
  simp only [L, ← Lang.mapDen_eq_listRelator, Lang.mapDen_all2] at h ⊢
  cases h with
  | nil => exact .nil
  | cons _ h => exact h

/-- `Λ(⊥) elems` is the empty list. -/
theorem lamBotElems_iff {X C : Obj} (u : X.El) (ys : List C.El) : (Λ (⊥ : X ⟶ C) ≫ elems) u ys ↔ ys = [] := by
  simp only [Λ_elems, Rel.Lang.lamDen_iff]
  constructor
  · rintro ⟨-, h⟩
    exact List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)
  · rintro rfl
    exact ⟨List.Pairwise.nil, fun b => by simp⟩

/-- The right fold of the empty list is its seed: `nil ⦇e, f⦈ʳ = ⊤ e`, `nil` from any source. -/
@[rel law] theorem foldrNil {X : Obj} (e : Obj.one ⟶ B) (f : A × B ⟶ B) :
    (Λ (⊥ : X ⟶ A) ≫ elems) ≫ ⦇e, f⦈ʳ = ⊤ ≫ e := by
  funext u b
  apply propext
  constructor
  · rintro ⟨ys, hy, h⟩
    rw [lamBotElems_iff] at hy
    subst hy
    exact ⟨(), trivial, (foldR_iff e f [] b).1 h⟩
  · rintro ⟨⟨⟩, -, h⟩
    exact ⟨[], (lamBotElems_iff u []).2 rfl, (foldR_iff e f [] b).2 h⟩

/-- `nil` from `1` after `⊤` is `nil` from any source: `⊤ nil = nil`. -/
@[rel law] theorem topNil {X : Obj} : (⊤ : X ⟶ Obj.one) ≫ Λ (⊥ : Obj.one ⟶ A) ≫ elems = Λ (⊥ : X ⟶ A) ≫ elems := by
  funext u ys
  apply propext
  rw [lamBotElems_iff]
  constructor
  · rintro ⟨_, -, h⟩
    exact (lamBotElems_iff _ _).1 h
  · rintro rfl
    exact ⟨(), trivial, (lamBotElems_iff _ _).2 rfl⟩

/-- Companion (2.7b) p.13, the `nil` leg of `α` natural: `nil L(R) = nil`, the `_den` bridge `Lang.nilNat_den`. -/
@[rel law] theorem nilNat {X : Obj} (R : A ⟶ B) : (Λ (⊥ : X ⟶ A) ≫ elems) ≫ L R = Λ (⊥ : X ⟶ B) ≫ elems := by
  have h : ∀ C : Obj, (Λ (⊥ : X ⟶ C) ≫ elems) = Core.Rel.graph fun _ => [] :=
    fun C => Core.Rel.ext fun u ys => by rw [lamBotElems_iff]; simp only [Core.Rel.graph]
  rw [h, h, L]; exact Lang.nilNat_den R

/-- Companion (2.7b) p.13, the `cons` leg of `α` natural: `cons L(S) = (S × L(S)) cons`, the `_den` bridge
    `Lang.consNat_den` (`L(S)` is `List.Forall₂ S`, defined by `cons`). -/
@[rel law] theorem consNat (S : A ⟶ B) : cons ≫ L S = (S × L S) ≫ cons := Lang.consNat_den S

/-- `L` is the type functor of the right fold (AOP §5.5, (2.13)): `L(S) = ⦇nil, (S × 𝟙) cons⦈ʳ`, the universal property
    `foldrUP` at `α` natural (`nilNat`, `consNat`). -/
@[rel law] theorem typeFunctor (S : A ⟶ B) : L S = ⦇Λ (⊥ : Obj.one ⟶ B) ≫ elems, (S × 𝟙) ≫ cons⦈ʳ :=
  (foldrUP _ _ (L S)).2 ⟨nilNat S,
    (consNat S).trans (by rel_step [] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 S (L S) 𝟙))⟩

/-- `zip` is lax natural: `(L(S) × L(T)) zip ⊑ zip L(S × T)`, an equality only on lists of one length. -/
@[rel law] theorem zipLax {C D : Obj} (S : A ⟶ B) (T : C ⟶ D) : (L S × L T) ≫ zip ≤ zip ≫ L (S × T) := by
  rintro ⟨xs, ys⟩ ws ⟨⟨us, vs⟩, ⟨h1, h2⟩, hw⟩
  change ws = List.zip us vs at hw
  subst hw
  refine ⟨List.zip xs ys, rfl, ?_⟩
  simp only [L, ← Lang.mapDen_eq_listRelator, Lang.mapDen_all2] at h1 h2 ⊢
  induction h1 generalizing ys vs with
  | nil => exact .nil
  | cons ha _ ih =>
    cases h2 with
    | nil => exact .nil
    | cons hb h2 => exact .cons (by simp only [prod, Core.Rel.rprodMap]; exact ⟨ha, hb⟩) (ih _ _ h2)

/-- A list `L(S)`-related to `zs ++ [c]` is `ws ++ [a]` with `L(S)` on `ws`, `S` on `a`. -/
theorem unsnocL {S : A ⟶ B} {xs : List A.El} {zs : List B.El} {c : B.El} (h : L S xs (zs ++ [c])) :
    ∃ ws a, xs = ws ++ [a] ∧ L S ws zs ∧ S a c := by
  simp only [L, ← Lang.mapDen_eq_listRelator, Lang.mapDen_all2] at h ⊢
  have h' := List.forall₂_reverse_iff.2 h
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.forall₂_cons_right_iff] at h'
  obtain ⟨a, us, ha, hu, hx⟩ := h'
  refine ⟨us.reverse, a, ?_, ?_, ha⟩
  · rw [← List.reverse_reverse xs, hx, List.reverse_cons]
  · simpa only [List.reverse_reverse] using List.forall₂_reverse_iff.2 hu

/-- `last = snoc° π₂` is lax natural: `L(S) last ⊑ last S` (`snoc` as the prelude writes it). -/
@[rel law] theorem lastLax (S : A ⟶ B) :
    L S ≫ ((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ : B.L × B ⟶ B.L)° ≫ π₂ ≤
      (((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ : A.L × A ⟶ A.L)° ≫ π₂) ≫ S := by
  rw [snocRow, snocRow]
  rintro xs b ⟨ys, h, ⟨zs, c⟩, hy, hc⟩
  change ys = zs ++ [c] at hy
  change b = c at hc
  subst hy hc
  obtain ⟨ws, a, rfl, -, ha⟩ := unsnocL h
  exact ⟨a, ⟨(ws, a), rfl, rfl⟩, ha⟩

/-- `init = snoc° π₁` is lax natural: `L(S) init ⊑ init L(S)`. -/
@[rel law] theorem initLax (S : A ⟶ B) :
    L S ≫ ((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ : B.L × B ⟶ B.L)° ≫ π₁ ≤
      (((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ : A.L × A ⟶ A.L)° ≫ π₁) ≫ L S := by
  rw [snocRow, snocRow]
  rintro xs zs ⟨ys, h, ⟨zs', c⟩, hy, hc⟩
  change ys = zs' ++ [c] at hy
  change zs = zs' at hc
  subst hy hc
  obtain ⟨ws, a, rfl, hw, -⟩ := unsnocL h
  exact ⟨ws, ⟨(ws, a), rfl, rfl⟩, hw⟩

attribute [rel] Core.BiRelator.map
attribute [rel law] Core.BiRelator.map_mono Core.BiRelator.map_id Core.BiRelator.map_comp Core.BiRelator.map_recip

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

-- the sum relator slides into a case analysis: `[R inl, S inr] [T, U] = [R T, S U]`
attribute [rel law] Core.Rel.sumMap_junc

/-- `[inl, S inr] = 𝟙 + S`: `Core.Rel.junc_inl_inr_eq_liftRel` at a left side already read as `𝟙` (`𝟙 inl` is `inl`). -/
@[rel law] theorem junc_inl_eq_liftRel {α β δ : Type} (S : _root_.Rel β δ) :
    Core.Rel.junc (Core.Rel.inl : _root_.Rel α (α ⊕ δ)) (S ≫ Core.Rel.inr) = Sum.LiftRel Eq S := by
  simpa only [Relation.eq_comp] using Core.Rel.junc_inl_inr_eq_liftRel Eq S

/-- The base functor `X ↦ 1 + X × A` of snoc lists over `A` (B&dM (10.2) p.256, the `F` of `α = [nil, snoc]`):
    `F(T) = [inl, (T × 𝟙) inr]` is `BiRelator.sum` at `(𝟙, T × 𝟙)` (`junc_inl_eq_liftRel`), so its laws are `+`'s and
    `×`'s. On carriers, not `Obj` as `sectRelator`, because `Relator.pres_in_context` is stated on the set model. -/
-- `map` spelled as a program writes `F`, not `BiRelator.comp`'s `Sum.LiftRel`: a law stated in program terms (`costAlgK`)
-- is then a hypothesis of `pres_in_context` by unfolding, where `Sum.LiftRel` needs a rewrite no argument can make
@[rel law] def snocBase (A : Type) : Core.Relator where
  F X := Unit ⊕ (X × A)
  map T := Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap T (@Eq A) ≫ Core.Rel.inr)
  map_mono h := Core.Rel.junc_mono le_rfl (Core.Rel.comp_mono (Core.BiRelator.prod.map_mono h le_rfl) le_rfl)
  map_id X := by
    simp only [junc_inl_eq_liftRel]
    exact (congrArg (Sum.LiftRel Eq) (Core.BiRelator.prod.map_id X A)).trans (Core.BiRelator.sum.map_id _ _)
  map_comp R S := by
    simp only [junc_inl_eq_liftRel]
    rw [Core.BiRelator.sum.map_comp, Core.BiRelator.prod.map_comp, Relation.eq_comp, Relation.eq_comp]
  map_recip T := by
    simp only [junc_inl_eq_liftRel]
    rw [← Core.BiRelator.sum.map_recip, ← Core.BiRelator.prod.map_recip,
      show (@Eq A)° = @Eq A from Core.Rel.ext fun _ _ => eq_comm, show (@Eq Unit)° = @Eq Unit from Core.Rel.ext fun _ _ => eq_comm]

-- Proposition 9.3, cited at `snocBase` by B&dM (10.2)
attribute [rel law] Core.Relator.pres_in_context

/-- The section `F(A, -)` of `F(A, X) = A + A × X` (B&dM §7.4, the base functor of `L⁺` at a fixed `A`):
    `F(A, T) = [inl, (𝟙 × T) inr]` is `sumRelator` at `(𝟙, 𝟙 × T)`, so its laws are `sumRelator`'s and `×`'s. -/
@[rel law] def sectRelator (A : Obj) : Core.Relator Obj.El where
  F := Obj.F A
  map T := [inl, (𝟙 × T) ≫ inr]
  map_mono h := Core.Rel.junc_mono le_rfl (Core.Rel.comp_mono (Core.BiRelator.prod.map_mono le_rfl h) le_rfl)
  map_id B := by
    simp only [junc, inl, inr, prod, junc_inl_eq_liftRel]
    exact (congrArg (Sum.LiftRel Eq) (Core.BiRelator.prod.map_id A.El B.El)).trans (Core.BiRelator.sum.map_id _ _)
  map_comp X Y := by
    simp only [junc, inl, inr, prod, junc_inl_eq_liftRel]
    rw [Core.BiRelator.sum.map_comp, Core.BiRelator.prod.map_comp, Relation.eq_comp]
  map_recip T := by
    simp only [junc, inl, inr, prod, junc_inl_eq_liftRel]
    rw [← Core.BiRelator.sum.map_recip, ← Core.BiRelator.prod.map_recip,
      show ((𝟙 : A ⟶ A))° = 𝟙 from Core.Rel.ext fun _ _ => eq_comm]

/-- `F(A, -)` keeps joins: `F(A, R ∪ S) = F(A, R) ∪ F(A, S)`, from `×` and `[ , ]` keeping them. -/
@[rel law] theorem sectSup {B C : Obj} (R S : B ⟶ C) :
    ([inl, (𝟙 × (R ⊔ S)) ≫ inr] : Obj.F A B ⟶ Obj.F A C) = ([inl, (𝟙 × R) ≫ inr] : Obj.F A B ⟶ Obj.F A C) ⊔ [inl, (𝟙 × S) ≫ inr] :=
  calc ([inl, (𝟙 × (R ⊔ S)) ≫ inr] : Obj.F A B ⟶ Obj.F A C)
      = ([inl, ((𝟙 × R) ⊔ (𝟙 × S)) ≫ inr] : Obj.F A B ⟶ Obj.F A C) := by rel_step [] (Core.Rel.rprodMap_sup (𝟙 : A ⟶ A) R S)
    _ = ([inl, (𝟙 × R) ≫ inr ⊔ (𝟙 × S) ≫ inr] : Obj.F A B ⟶ Obj.F A C) := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (𝟙 × R) (𝟙 × S) (inr : A × C ⟶ Obj.F A C))
    _ = ([inl ⊔ inl, (𝟙 × R) ≫ inr ⊔ (𝟙 × S) ≫ inr] : Obj.F A B ⟶ Obj.F A C) := by rel_step [] (sup_idem (inl : A ⟶ Obj.F A C))
    _ = ([inl, (𝟙 × R) ≫ inr] : Obj.F A B ⟶ Obj.F A C) ⊔ [inl, (𝟙 × S) ≫ inr] := by rel_step [] (Core.Rel.junc_sup (inl : A ⟶ Obj.F A C) inl ((𝟙 × R) ≫ inr) ((𝟙 × S) ≫ inr))

/-! ### Converse and domain (Freyd §2.1, §2.13): the laws S2_10 states that Core has not -/

-- composition distributes over joins on the left as well as on the right (`Core.Rel.union_comp`)
attribute [rel law] Core.DistributiveAllegory.comp_sup
-- the coreflexive commutation laws a calc row cites (`quicksort.checkPerm`)
attribute [rel law] Core.Allegory.corefl_comp_eq_of_le Core.Allegory.corefl_inf_comp_le Core.Allegory.dom_comp_le_comp_dom_of

/-- Freyd.Alg.Allegory.recip_inter: converse keeps meets, pointwise by definition. -/
@[rel law] theorem recipInter (R S : A ⟶ B) : (R ⊓ S)° = R° ⊓ S° := rfl

/-- Freyd.Alg.dom_inter: `dom(R ∩ S) = 𝟙 ∩ S R°`, the points where `R` and `S` share an image. -/
@[rel law] theorem domInter (R S : A ⟶ B) : dom (R ⊓ S) = 𝟙 ⊓ S ≫ R° := by
  unfold dom
  refine Core.Rel.ext fun a a' => and_congr_right fun e => ?_
  subst e
  refine Iff.intro ?_ ?_
  · rintro ⟨b, ⟨-, hs⟩, hr, -⟩; exact ⟨b, hs, hr⟩
  · rintro ⟨b, hs, hr⟩; exact ⟨b, ⟨hr, hs⟩, hr, hs⟩

/-- (7.5) on arrays, the bridge to Core's `est`: the extremum of `Λ(S)`'s set is Core's `Λ(S) est(Q)` on the points
    where `Λ(S)` has a set (`dom (Λ S)`, a finite image), both being `S ⊓ ((Q ⊔ 𝟙) / S)°` there
    (`Core.PowerAllegory.Λ_comp_est`). -/
@[rel law] theorem lamEstDom (S : A ⟶ B) (Q : B ⟶ B) :
    Λ S ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) =
      dom (Λ S) ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) S ≫
        Core.PowerAllegory.est (C := Core.RelObj) Q := by
  refine Eq.trans ?_ (congrArg (dom (Λ S) ≫ ·)
    (Core.PowerAllegory.Λ_comp_est (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) S Q).symm)
  have key {a : A.El} {s : B.P.El} (h : Λ S a s) (c : B.El) : (elems ≫ «∋») s c ↔ S a c := by
    rw [lam_eq] at h
    obtain ⟨X, hX, hs⟩ := h
    have := congrArg (c ∈ ·) (hX.symm.trans hs)
    simp at this
    exact this.symm
  funext a b; apply propext; constructor
  · rintro ⟨s, h1, hm, hq⟩
    exact ⟨a, ⟨rfl, s, h1, h1⟩, (key h1 b).1 hm, fun c hc => hq c ((key h1 c).2 hc)⟩
  · rintro ⟨a', ⟨rfl, s, h1, -⟩, hs, hq⟩
    exact ⟨s, h1, (key h1 b).2 hs, fun c hc => hq c ((key h1 c).1 hc)⟩

/-- `lamEstDom` where `Λ(S)` has a set at every point. -/
@[rel law] theorem lamEst (S : A ⟶ B) (Q : B ⟶ B) (h : dom (Λ S) = 𝟙) :
    Λ S ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) =
      Core.PowerAllegory.lam (C := Core.RelObj) (X := .of A.El) (Y := .of B.El) S ≫
        Core.PowerAllegory.est (C := Core.RelObj) Q := by
  rw [lamEstDom, h]; exact Relation.eq_comp

/-- `Λ T est(Q)` at a number object, pointwise: a `T`-image `Q`-below or equal to every `T`-image -/
theorem lamEstIff {Z : Obj} (T : Z ⟶ Obj.long) (Q : Obj.long ⟶ Obj.long) (a : Z.El) (m : Obj.long.El) :
    (Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°)) a m ↔ T a m ∧ ∀ c, T a c → (Q ⊔ 𝟙) m c := by
  rw [lamEst T _ (lamLongEntire T)]
  exact Iff.of_eq (congrFun (congrFun (Core.PowerAllegory.Λ_comp_est (C := Core.RelObj) (X := .of _)
    (Y := .of Obj.long.El) T Q) a) m)

/-- a number relation has a greatest image wherever it has one: its images lie in a list (`lamDomBound`) -/
theorem longGreatest {X : Obj} (S : X ⟶ Obj.long) (a : X.El) (h : ∃ b, S a b) :
    ∃ m, S a m ∧ ∀ c, S a c → c ≤ m := by
  classical
  obtain ⟨l, hl⟩ := lamDomBound (lamLongEntire S) a
  obtain ⟨b, hb⟩ := h
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (l.toFinset.filter (S a ·)) Int64.toInt
    ⟨b, by simp [hl b hb, hb]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hm hmax
  exact ⟨m, hm.2, fun c hc => Int64.le_iff_toInt_le.2 (hmax c ⟨hl c hc, hc⟩)⟩

/-- a simple relation before the choices moves out of the least: `f°f ⊑ 𝟙 ⟹ Λ(f S) est(Q) = f Λ(S) est(Q)`, at any
    target: off `dom f` both sides are empty, since the least of the empty set is none (`lamFusionDom` on `dom f`) -/
@[rel law] theorem lamSimpleEst {X Y B : Obj} {f : X ⟶ Y} (S : Y ⟶ B) (Q : B ⟶ B) (hf : f° ≫ f ≤ 𝟙) :
    Λ (f ≫ S) ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) = f ≫ Λ S ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) := by
  have e a s := congrFun (congrFun (lamFusionDom S hf) a) s
  funext a m; apply propext; constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨b, hb, -⟩ := ((Rel.Lang.lamSet_iff (f ≫ S) a s).1 hs m).1 ((Lang.elemsDen_memDen s m).mp he.1)
    obtain ⟨b', hb', h⟩ := (e a s).mp ⟨a, ⟨rfl, b, hb, hb⟩, hs⟩
    exact ⟨b', hb', s, h, he⟩
  · rintro ⟨b, hb, s, h, he⟩
    obtain ⟨_, ⟨rfl, -⟩, hs⟩ := (e a s).mpr ⟨b, hb, h⟩
    exact ⟨s, hs, he⟩

/-- the least of a 0/1 choice, `0` where `T` is defined and `1` where `S` is: `1` only off `dom T`:
    `Λ(dom(T) ⊤ 0 ⊔ dom(S) ⊤ 1) est(≤) = dom(T) ⊤ 0 ⊔ (𝟙 - dom T) dom(S) ⊤ 1` -/
@[rel law] theorem lamIndicatorEst {X Y Z : Obj} (T : X ⟶ Y) (S : X ⟶ Z) :
    Λ (dom T ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long) ⊔ dom S ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long)) ≫ ((elems ≫ «∋») ⊓ (((· ≤ ·) ⊔ 𝟙) / (elems ≫ «∋»))°) =
      dom T ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ dom S ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) := by
  have hT : dom T ≤ 𝟙 := inf_le_left; have hS : dom S ≤ 𝟙 := inf_le_left
  generalize dom T = T at hT ⊢; generalize dom S = S at hS ⊢
  funext a m; apply propext
  rw [lamEstIff]
  have e : ∀ v c : Obj.long.El, (∃ b, ({((), v)} : Obj.one ⟶ Obj.long) b c) ↔ c = v :=
    fun v c => Iff.intro (fun h => h.elim fun b h => congrArg Prod.snd (show (b, c) = ((), v) from h))
      fun h => by subst h; exact Exists.intro () rfl
  have hx : ∀ {R : X ⟶ X}, R ≤ 𝟙 → ((∃ x, R a x) ↔ R a a) := fun h =>
    Iff.intro (fun h' => h'.elim fun x hx => (h _ _ hx : a = x) ▸ hx) (Exists.intro a)
  simp [Relation.Comp]
  simp only [hx hT, hx hS, e, Pi.sup_apply, sup_Prop_eq]
  clear hx e hT hS
  by_cases h1 : T a a <;> by_cases h2 : S a a <;> by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;> subst_vars <;>
    simp only [*, true_and, false_and, and_true, and_false, or_false, false_or, not_true_eq_false, not_false_eq_true, forall_eq, forall_eq_or_imp]
  all_goals decide

/-- a map carries a complement of a domain: `f ⊑` a map `⟹ f (𝟙 - dom R) = (𝟙 - dom(f R)) f` -/
@[rel law] theorem mapComplDom {X Y Z : Obj} {f : X ⟶ Y} (R : Y ⟶ Z) (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) :
    f ≫ (𝟙 - dom R) = (𝟙 - dom (f ≫ R)) ≫ f := by
  funext a b; apply propext
  constructor
  · rintro ⟨c, hf, rfl, hn⟩
    exact ⟨a, ⟨rfl, fun ⟨_, z, ⟨d, hd, hz⟩, _⟩ => hn ⟨rfl, z, by rw [hs _ _ ⟨a, hf, hd⟩]; exact hz, by rw [hs _ _ ⟨a, hf, hd⟩]; exact hz⟩⟩, hf⟩
  · rintro ⟨c, ⟨rfl, hn⟩, hf⟩
    exact ⟨b, hf, rfl, fun ⟨_, z, hz, _⟩ => hn ⟨rfl, z, ⟨b, hf, hz⟩, ⟨b, hf, hz⟩⟩⟩

/-- a domain carries the complement of a domain through itself: `dom D (𝟙 - dom R) = dom D (𝟙 - dom(dom D R))` -/
@[rel law] theorem corefComplDom (D : A ⟶ B) (R : A ⟶ C) : dom D ≫ (𝟙 - dom R) = dom D ≫ (𝟙 - dom (dom D ≫ R)) := by
  funext a a'; apply propext; constructor
  · rintro ⟨_, ⟨rfl, hd⟩, rfl, hn⟩
    refine ⟨a, ⟨rfl, hd⟩, rfl, fun h => hn ?_⟩
    obtain ⟨_, c, ⟨_, ⟨rfl, -⟩, hc⟩, -⟩ := h; exact ⟨rfl, c, hc, hc⟩
  · rintro ⟨_, ⟨rfl, hd⟩, rfl, hn⟩
    refine ⟨a, ⟨rfl, hd⟩, rfl, fun h => hn ?_⟩
    obtain ⟨_, c, hc, -⟩ := h; exact ⟨rfl, c, ⟨a, ⟨rfl, hd⟩, hc⟩, ⟨a, ⟨rfl, hd⟩, hc⟩⟩

/-- a domain is idempotent: `dom R dom R = dom R` -/
@[rel law] theorem domIdem (R : A ⟶ B) : dom R ≫ dom R = dom R := by
  funext a a'; apply propext; constructor
  · rintro ⟨_, ⟨rfl, h⟩, rfl, -⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨a, ⟨rfl, h⟩, rfl, h⟩

/-- the domain of a first-projection composite: `dom(π₁ S) = dom S × 𝟙` -/
@[rel law] theorem domFst {B C : Obj} (S : A ⟶ C) : dom (π₁ ≫ S : A × B ⟶ C) = (dom S × 𝟙 : A × B ⟶ A × B) := by
  funext p p'; obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'; apply propext; constructor
  · rintro ⟨h, w, ⟨_, rfl, hw⟩, -⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨rfl, w, hw, hw⟩, rfl⟩
  · rintro ⟨⟨rfl, w, hw, -⟩, rfl⟩
    exact ⟨rfl, w, ⟨_, rfl, hw⟩, ⟨_, rfl, hw⟩⟩

/-- a simple arrow commutes with a domain: `f dom(R) = dom(f R) f` -/
@[rel law] theorem simpleDomComp {C : Obj} {f : A ⟶ B} (R : B ⟶ C) (hf : f° ≫ f ≤ 𝟙) : f ≫ dom R = dom (f ≫ R) ≫ f :=
  calc f ≫ dom R = f ≫ dom (R ⊓ R) := by rel_step [] (inf_idem R)
    _ = f ≫ (𝟙 ⊓ R ≫ R°) := by rel_step [] (domInter R R)
    _ = f ≫ 𝟙 ⊓ f ≫ R ≫ R° := by rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) hf 𝟙 (R ≫ R°))
    _ = (𝟙 ⊓ (f ≫ R ≫ R°) ≫ f°) ≫ f := le_antisymm (by rel_step [] (Core.Rel.modular 𝟙 f (f ≫ R ≫ R°))) (by rel_step [] (Core.Allegory.inf_comp_simple_le (C := Core.RelObj) hf 𝟙 (f ≫ R ≫ R°)))
    _ = (𝟙 ⊓ (f ≫ R) ≫ (f ≫ R)°) ≫ f := by rel_step [] rfl
    _ = dom ((f ≫ R) ⊓ (f ≫ R)) ≫ f := by rel_step [] (domInter (f ≫ R) (f ≫ R))
    _ = dom (f ≫ R) ≫ f := by rel_step [] (inf_idem (f ≫ R))

/-- `𝟙` is entire. -/
@[rel law] theorem domId : dom (𝟙 : A ⟶ A) = 𝟙 := Core.Rel.ext fun _ b => ⟨fun h => h.1, fun h => ⟨h, b, h, rfl⟩⟩

/-- `Λ(∋)` of a set is entire: it is `𝟙` (`lamFusion` at `elems`, `elemsSetify`). -/
@[rel law] theorem lamSetMemDom : dom (Λ (elems ≫ «∋» : A.P ⟶ A)) = 𝟙 :=
  (congrArg dom ((lamFusion «∋» elemsEntire elemsSimple).trans elemsSetify)).trans domId

/-- A domain is coreflexive (Freyd §2.13; companion (5.2a), p.17): `dom R ⊑ 𝟙`. -/
@[rel law] theorem domLeId (R : A ⟶ B) : dom R ≤ 𝟙 := inf_le_left

/-- a domain contained in `dom R` is absorbed by `dom (R ⊔ S)` -/
@[rel law] theorem domCompDomSup {C : Obj} {P : A ⟶ B} {R S : A ⟶ C} (h : dom P ≫ dom R = dom P) :
    dom P ≫ dom (R ⊔ S) = dom P :=
  calc dom P ≫ dom (R ⊔ S)
      = dom P ≫ (dom R ⊔ dom S) := by rel_step [] (Core.DistributiveAllegory.dom_sup (C := Core.RelObj) R S)
    _ = dom P ≫ dom R ⊔ dom P ≫ dom S := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (dom P) (dom R) (dom S))
    _ = dom P ⊔ dom P ≫ dom S := by rel_step [] h
    _ = dom P := by rel_step [] (sup_of_le_left (Core.Rel.comp_mono (le_refl (dom P)) (domLeId S)))

/-- mapping an entire relation is entire: `dom f = 𝟙 ⟹ dom (L f) = 𝟙` -/
@[rel law] theorem mapEntire {A B : Obj} {f : A ⟶ B} (hf : dom f = 𝟙) : dom (L f) = 𝟙 := by
  funext xs ys; apply propext; constructor
  · exact fun h => h.1
  · rintro rfl
    have h : ∃ ys, List.Forall₂ f xs ys := by
      induction xs with
      | nil => exact ⟨[], .nil⟩
      | cons a t ih =>
        have ha : dom f a a := by rw [hf]
        obtain ⟨-, b, hb, -⟩ := ha
        obtain ⟨ys, hys⟩ := ih
        exact ⟨b :: ys, .cons hb hys⟩
    obtain ⟨ys, hys⟩ := h
    exact ⟨rfl, ys, hys, hys⟩

/-- An entire `R` reaches every point, so `R ⊤ S = ⊤ S` (Freyd §2.1, `1 ⊑ RR°` composed with `⊤`); stated with the
    tail `S` because a calc step compares right-associated composites. -/
@[rel law] theorem compTopEntire {R : A ⟶ B} (h : dom R = 𝟙) (S : C ⟶ D) : R ≫ (⊤ : B ⟶ C) ≫ S = ⊤ ≫ S :=
  le_antisymm (fun a d ⟨b, _, c, _, hs⟩ => ⟨c, trivial, hs⟩) fun a d ⟨c, _, hs⟩ => by
    obtain ⟨b, hb, -⟩ := idLeOfEntire h a a rfl; exact ⟨b, hb, c, trivial, hs⟩

/-- a map distributes through a two-branch constant test on a domain -/
@[rel law] theorem mapBranch {C D : Obj} {f : A ⟶ B} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙)
    (R : B ⟶ C) (e₁ e₀ : Obj.one ⟶ D) :
    f ≫ (dom R ≫ (⊤ : B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom R) ≫ ⊤ ≫ e₀) =
      dom (f ≫ R) ≫ (⊤ : A ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (f ≫ R)) ≫ ⊤ ≫ e₀ :=
  calc f ≫ (dom R ≫ (⊤ : B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom R) ≫ ⊤ ≫ e₀)
      = f ≫ dom R ≫ ⊤ ≫ e₁ ⊔ f ≫ (𝟙 - dom R) ≫ ⊤ ≫ e₀ := by
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) f (dom R ≫ ⊤ ≫ e₁) ((𝟙 - dom R) ≫ ⊤ ≫ e₀))
    _ = dom (f ≫ R) ≫ f ≫ ⊤ ≫ e₁ ⊔ f ≫ (𝟙 - dom R) ≫ ⊤ ≫ e₀ := by
        rel_step [] (simpleDomComp R hs)
    _ = dom (f ≫ R) ≫ (⊤ : A ⟶ Obj.one) ≫ e₁ ⊔ f ≫ (𝟙 - dom R) ≫ ⊤ ≫ e₀ := by
        rel_step [] (compTopEntire he e₁)
    _ = dom (f ≫ R) ≫ (⊤ : A ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (f ≫ R)) ≫ f ≫ ⊤ ≫ e₀ := by
        rel_step [] (mapComplDom R hs he)
    _ = dom (f ≫ R) ≫ (⊤ : A ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (f ≫ R)) ≫ ⊤ ≫ e₀ := by
        rel_step [] (compTopEntire he e₀)

/-- `range lo hi ≤ 𝟙`: every range is a coreflexive. -/
@[rel law] theorem rangeLeId (lo hi : Int) : range lo hi ≤ 𝟙 := fun _ _ h => h.1

/-- `range lo hi ≫ range lo hi = range lo hi`: a coreflexive is idempotent. `rel`, not `rel law`: read as a word law,
    its right side `range` would match its own left side again. -/
@[rel] theorem rangeIdem (lo hi : Int) : range lo hi ≫ range lo hi = range lo hi := Core.Rel.corefl_comp_self _

/-- `ran R ≫ R° = R°`: the converse starts in `R`'s range, the universe a definition reading `R°` writes. -/
@[rel] theorem ranConv (R : A ⟶ B) : ran R ≫ R° = R° := by
  funext b a; apply propext; simp [ran, Relation.Comp, flip]; aesop

/-! ### Products and coproducts (Freyd §2.4, AOP §5.2-5.3): `⟨R, S⟩` and `[R, S]` are Core's `rpair` and `junc` -/

-- the class laws Quicksort's calcs read at the root `Rel`
attribute [rel law] Core.Allegory.le_comp_dom

-- the coproduct's cancellation and fusion, `⟨R, S⟩ (T × U) = ⟨R T, S U⟩` and monotonicity are Core's
attribute [rel law] Core.Rel.inr_junc Core.Rel.junc_comp Core.Rel.junc_recip Core.Rel.junc_mono Core.Rel.rpair_mono
  Core.Rel.junc_recip_junc
-- the junction/split exchange `[⟨R₁, S₁⟩, ⟨R₂, S₂⟩] = ⟨[R₁, R₂], [S₁, S₂]⟩`
attribute [rel law] Core.Rel.junc_rpair
-- the pair of simple arrows is simple; a projection of a pair whose other side is entire
-- `graph` a functor preserving `×` and pairs: a calc over graphs of functions reduces each side to one graph
attribute [rel law] Core.Rel.graph_comp Core.Rel.rpair_graph

attribute [rel law] Core.Rel.rpair_simple Core.Rel.rpair_fst Core.Rel.rpair_snd Core.Rel.rpair_swap Core.Rel.graph_simple
  Rel.Lang.sumMap_inter_junc_recip

section
variable {C D E : Obj}

/-- Freyd.Alg.RelProd.pair_outl: `⟨R, S⟩ π₁ = dom(S) R`, the first projection keeps `R` where `S` is defined. -/
@[rel law] theorem pairOutl (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₁ = dom S ≫ R := by
  rw [pair, Core.Rel.rpair_eq_pair]; exact Core.Allegory.pair_outl (C := Core.RelObj) Core.Rel.isProduct R S

/-- Freyd.Alg.RelProd.pair_outr: `⟨R, S⟩ π₂ = dom(R) S`. -/
@[rel law] theorem pairOutr (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₂ = dom R ≫ S := by
  rw [pair, Core.Rel.rpair_eq_pair]; exact Core.Allegory.pair_outr (C := Core.RelObj) Core.Rel.isProduct R S

/-- `π₁` is entire: every pair has a first component. -/
@[rel law] theorem outlEntire : dom (π₁ : A × B ⟶ A) = 𝟙 := Core.Rel.dom_graph _

/-- `π₂` is entire: every pair has a second component. -/
@[rel law] theorem outrEntire : dom (π₂ : A × B ⟶ B) = 𝟙 := Core.Rel.dom_graph _

/-- `!` (`⊤` into the unit) is simple: the unit has one element, `!° ! ⊑ 𝟙`. -/
@[rel law] theorem topOneSimple : (⊤ : A ⟶ Obj.one)° ≫ ⊤ ≤ 𝟙 :=
  -- `le_top`, then the bridge `⊤ ≤ 𝟙` on the one-element carrier
  le_top.trans Core.Rel.unitObj.top_le_id

/-- `π₂` is simple: a pair has one second component. -/
@[rel law] theorem outrSimple : (π₂ : A × B ⟶ B)° ≫ π₂ ≤ 𝟙 := Core.Rel.isProduct.g_simple

/-- `π₁` is simple: a pair has one first component. -/
@[rel law] theorem outlSimple : (π₁ : A × B ⟶ A)° ≫ π₁ ≤ 𝟙 := Core.Rel.isProduct.f_simple

/-- A test `dom(R)` is simple: a coreflexive relates a point to itself only. -/
@[rel law] theorem domSimple (R : A ⟶ B) : (dom R)° ≫ dom R ≤ 𝟙 := fun _ _ ⟨_, h1, h2⟩ => h1.1.symm.trans h2.1

-- a test and its rest `𝟙 - dom(R)` partition `𝟙`: the guards of a two-branch conditional
attribute [rel law] sup_sdiff_cancel_right inf_sdiff_self_right

-- the est of a two-branch join over a partition (filter-step, takewhile-step) at sets
attribute [rel law] Core.PowerAllegory.lam_sup_comp_est

/-- The step of Freyd.Alg.pair_conditional (01-intro.typ): under `⟨𝟙, p⟩` the test `dom(π₂ K)` on the pair, then `π₁`, is
    the test `dom(p K)`. -/
@[rel law] theorem pairDomOutl (p : A ⟶ C) (K : C ⟶ D) (R : A ⟶ E) :
    ⟨𝟙, p⟩ ≫ dom (π₂ ≫ K) ≫ π₁ ≫ R = dom (p ≫ K) ≫ R := by
  refine Core.Rel.ext fun a e => ?_
  simp only [pair, dom, π₁, π₂, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq,
    Prod.exists]
  aesop

/-- `×` keeps `⊔` in its left factor, as `rprodMap_sup` does in its right: `(R ⊔ S) × T = R × T ⊔ S × T` -/
@[rel law] theorem prodSupLeft {C D : Obj} (R S : A ⟶ C) (T : B ⟶ D) : ((R ⊔ S) × T : A × B ⟶ C × D) = (R × T) ⊔ (S × T) :=
  funext fun _ => funext fun _ => propext or_and_right

/-- The product of entire relations is entire. -/
@[rel law] theorem prodEntire {R : A ⟶ B} {S : C ⟶ D} (hR : dom R = 𝟙) (hS : dom S = 𝟙) : dom (R × S) = 𝟙 := by
  rw [prod, ← Core.Rel.rpair_comp_eq_rprodMap, Core.Rel.rpair_eq_pair]; exact Core.Allegory.prod_entire (C := Core.RelObj) Core.Rel.isProduct Core.Rel.isProduct hR hS

/-- The converse of a product is the product of the converses: `(R × S)° = R° × S°`, componentwise. -/
@[rel law] theorem prodRecip (R : A ⟶ B) (S : C ⟶ D) : (R × S)° = (R° × S° : B × D ⟶ A × C) := rfl

/-- `π₁` is lax natural for `×`: `(R × S) π₁ ≤ π₁ R`, an equality when `S` is entire. -/
@[rel law] theorem prodCompFst (R : A ⟶ B) (S : C ⟶ D) : (R × S) ≫ π₁ ≤ π₁ ≫ R := by
  rw [prod, ← Core.Rel.rpair_comp_eq_rprodMap, Core.Rel.rpair_eq_pair]; exact Core.Allegory.prod_outl_le (C := Core.RelObj) Core.Rel.isProduct R S

/-- `π₂` is lax natural for `×`: `(R × S) π₂ ≤ π₂ S`, an equality when `R` is entire. -/
@[rel law] theorem prodCompSnd (R : A ⟶ B) (S : C ⟶ D) : (R × S) ≫ π₂ ≤ π₂ ≫ S := by
  rw [prod, ← Core.Rel.rpair_comp_eq_rprodMap, Core.Rel.rpair_eq_pair]; exact Core.Allegory.prod_outr_le (C := Core.RelObj) Core.Rel.isProduct R S

/-- `prodCompFst` with `S` entire is an equality, `(R × S) π₁ = π₁ R`: each second component has an `S`-image. -/
@[rel law] theorem prodCompFstEntire (R : A ⟶ B) {S : C ⟶ D} (hS : dom S = 𝟙) : (R × S) ≫ π₁ = π₁ ≫ R := by
  rw [prod, ← Core.Rel.rpair_comp_eq_rprodMap, Core.Rel.rpair_eq_pair]; exact Core.Allegory.prod_outl (C := Core.RelObj) Core.Rel.isProduct Core.Rel.isProduct R hS

/-- The product of simple relations is simple. -/
@[rel law] theorem prodSimple {R : A ⟶ B} {S : C ⟶ D} (hR : R° ≫ R ≤ 𝟙) (hS : S° ≫ S ≤ 𝟙) : (R × S)° ≫ (R × S) ≤ 𝟙 := by
  rw [prod, ← Core.Rel.rpair_comp_eq_rprodMap, Core.Rel.rpair_eq_pair]; exact Core.Allegory.prod_simple (C := Core.RelObj) Core.Rel.isProduct Core.Rel.isProduct hR hS

/-- simple relations compose to a simple one: `f°f ⊑ 𝟙, g°g ⊑ 𝟙 ⟹ (fg)°(fg) ⊑ 𝟙` -/
@[rel law] theorem simpleComp {f : A ⟶ B} {g : B ⟶ C} (hf : f° ≫ f ≤ 𝟙) (hg : g° ≫ g ≤ 𝟙) : (f ≫ g)° ≫ (f ≫ g) ≤ 𝟙 := by
  rintro c c' ⟨a, ⟨b, hab, hbc⟩, ⟨b', hab', hbc'⟩⟩
  obtain rfl := hf b b' ⟨a, hab, hab'⟩; exact hg c c' ⟨b, hbc, hbc'⟩

/-- `M` reads the same at every `W`-image of an input, so a part `f` of `W` defined where `W` is gives `W M`:
    `f ⊑ W, dom W ⊑ dom f, W°W M ⊑ M ⟹ W M = f M` -/
@[rel law] theorem simpleCover {f W : A ⟶ B} (M : B ⟶ C) (hf : f ≤ W) (hd : dom W ≤ dom f) (hM : W° ≫ W ≫ M ≤ M) :
    W ≫ M = f ≫ M := by
  apply le_antisymm
  · rintro a c ⟨b, hw, hm⟩
    obtain ⟨-, b', hf', -⟩ := hd a a ⟨rfl, b, hw, hw⟩
    exact ⟨b', hf', hM b' c ⟨a, hf a b' hf', b, hw, hm⟩⟩
  · rintro a c ⟨b, hb, hm⟩; exact ⟨b, hf a b hb, hm⟩

/-- `prodCompSnd` with `R` entire is an equality, `(R × S) π₂ = π₂ S`: each first component has an `R`-image. -/
@[rel law] theorem prodCompSndEntire {R : A ⟶ B} (S : C ⟶ D) (hR : dom R = 𝟙) : (R × S) ≫ π₂ = π₂ ≫ S := by
  rw [prod, ← Core.Rel.rpair_comp_eq_rprodMap, Core.Rel.rpair_eq_pair]; exact Core.Allegory.prod_outr (C := Core.RelObj) Core.Rel.isProduct Core.Rel.isProduct S hR

/-- `Λ 𝟙`, a value to its singleton set, is entire: `𝟙` is simple (`lamSimpleEntire`). -/
@[rel law] theorem lamIdEntire : dom (Λ (𝟙 : A ⟶ A)) = 𝟙 :=
  lamSimpleEntire (le_of_eq (by rel_step [] (Relation.comp_eq (r := (𝟙 : A ⟶ A)°))))

/-- `Λ 𝟙 elems ∋ = 𝟙`: the one-element array's only member is its element (`lamEps` at `𝟙`). -/
@[rel law] theorem wrapMem : (Λ (𝟙 : A ⟶ A) ≫ elems) ≫ «∋» = 𝟙 :=
  calc (Λ (𝟙 : A ⟶ A) ≫ elems) ≫ «∋» = Λ 𝟙 ≫ (elems ≫ «∋») := Relation.comp_assoc ..
    _ = 𝟙 := lamEps 𝟙 lamIdEntire

/-- `snoc ∋ = π₁ ∋ ∪ π₂`: a member of `xs ++ [x]` is a member of `xs` or `x`; `catMem`, then `wrapMem`. -/
@[rel law] theorem snocMem : ((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ : A.L × A ⟶ A.L) ≫ «∋» = π₁ ≫ «∋» ⊔ π₂ :=
  calc ((𝟙 × (Λ 𝟙 ≫ elems)) ≫ ⦇𝟙, cons⦈ʳₚ : A.L × A ⟶ A.L) ≫ «∋» = (𝟙 × (Λ 𝟙 ≫ elems)) ≫ (π₁ ≫ «∋» ⊔ π₂ ≫ «∋») := by
        rel_step [] (catMem (C := A))
    _ = (𝟙 × (Λ 𝟙 ≫ elems)) ≫ π₁ ≫ «∋» ⊔ (𝟙 × (Λ 𝟙 ≫ elems)) ≫ π₂ ≫ «∋» := by
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (𝟙 × (Λ 𝟙 ≫ elems) : A.L × A ⟶ A.L × A.L) (π₁ ≫ «∋») (π₂ ≫ «∋»))
    _ = π₁ ≫ «∋» ⊔ (𝟙 × (Λ 𝟙 ≫ elems)) ≫ π₂ ≫ «∋» := by
        rel_step [] (prodCompFstEntire (𝟙 : A.L ⟶ A.L) (S := (Λ 𝟙 ≫ elems : A ⟶ A.L))
          ((Core.Allegory.dom_comp_entire (C := Core.RelObj) (Λ (𝟙 : A ⟶ A)) elemsEntire).trans lamIdEntire))
    _ = π₁ ≫ «∋» ⊔ π₂ ≫ (Λ 𝟙 ≫ elems) ≫ «∋» := by
        rel_step [] (prodCompSndEntire (R := (𝟙 : A.L ⟶ A.L)) (Λ 𝟙 ≫ elems : A ⟶ A.L) domId)
    _ = π₁ ≫ «∋» ⊔ π₂ := by rel_step [] (wrapMem (A := A))

/-- `cons ∋ = π₁ ∪ π₂ ∋`: a member of `a :: xs` is `a` or a member of `xs` (`List.mem_cons`); the `cons` sibling of
    `snocMem`. -/
@[rel law] theorem consMem : (cons : A × A.L ⟶ A.L) ≫ «∋» = π₁ ⊔ π₂ ≫ «∋» := by
  refine Core.Rel.ext fun p x => ?_
  rcases p with ⟨a, xs⟩
  simp only [cons, π₁, π₂, Core.Rel.graph, Relation.Comp, Pi.sup_apply, sup_Prop_eq, exists_eq_left]
  exact List.mem_cons


/-- The reassociation `⟨π₁π₁, ⟨π₁π₂, π₂⟩⟩ : (A × C) × P ⟶ A × (C × P)` is natural for `×`:
    `((R × S) × T) assocr = assocr (R × (S × T))`. -/
@[rel law] theorem prodAssocNat {C E P Q : Obj} (R : A ⟶ B) (S : C ⟶ E) (T : P ⟶ Q) :
    ((R × S) × T) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ = ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (R × (S × T)) := by
  simp only [prod, pair, ← Core.Rel.rpair_comp_eq_rprodMap, Core.Rel.rpair_eq_pair]
  exact Core.Allegory.assocr_nat (C := Core.RelObj) Core.Rel.isProduct Core.Rel.isProduct Core.Rel.isProduct
    Core.Rel.isProduct Core.Rel.isProduct Core.Rel.isProduct Core.Rel.isProduct Core.Rel.isProduct Core.Rel.isProduct
    Core.Rel.isProduct Core.Rel.isProduct Core.Rel.isProduct R S T

/-- `×` is a functor in both arguments (`Core.BiRelator.prod`): `(R × T) (S × U) = RS × TU`. -/
@[rel law] theorem prodComp {C E P Q : Obj} (R : A ⟶ B) (S : B ⟶ C) (T : E ⟶ P) (U : P ⟶ Q) :
    (R × T) ≫ (S × U) = prod (R ≫ S) (T ≫ U) := Core.BiRelator.prod.map_comp R S T U

/-- `×` preserves identities (`Core.BiRelator.prod`): `𝟙 × 𝟙 = 𝟙`. -/
@[rel law] theorem prodId : ((𝟙 : A ⟶ A) × (𝟙 : B ⟶ B)) = 𝟙 := Core.BiRelator.prod.map_id A.El B.El

/-- Pairing then reassociating: `(⟨R, S⟩ × 𝟙) assocr = ⟨π₁ R, S × 𝟙⟩`, both relate `(a, j)` to `(r, (s, j))`. -/
@[rel law] theorem pairProdAssocr {C P : Obj} (R : A ⟶ B) (S : A ⟶ C) :
    (⟨R, S⟩ × (𝟙 : P ⟶ P)) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ = ⟨π₁ ≫ R, S × (𝟙 : P ⟶ P)⟩ :=
  have hI : ∀ {X : Obj}, (𝟙 : X ⟶ X)° ≫ 𝟙 ≤ 𝟙 := le_of_eq (by simp only [rel_recip, rel_norm])
  have hE : ∀ {X : Obj}, (𝟙 : X ⟶ X) ≤ 𝟙 ≫ 𝟙° := ge_of_eq (by simp only [rel_recip, rel_norm])
  have hD : dom (⟨𝟙, 𝟙⟩ : A ⟶ A × A) = 𝟙 := by
    rw [pair, Core.Rel.rpair_eq_pair]; exact Core.Allegory.pair_entire (C := Core.RelObj) Core.Rel.isProduct domId domId
  calc (⟨R, S⟩ × (𝟙 : P ⟶ P)) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩
      = ((⟨𝟙, 𝟙⟩ ≫ (R × S) : A ⟶ B × C) × (𝟙 : P ⟶ P)) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ := by
        rel_step [] (Core.Rel.rpair_rprodMap (𝟙 : A ⟶ A) 𝟙 R S)
    _ = ((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ ((R × S) × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ := by
        rel_step [] (prodComp (⟨𝟙, 𝟙⟩ : A ⟶ A × A) (R × S) (𝟙 : P ⟶ P) 𝟙)
    _ = ((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (R × (S × 𝟙)) := by
        rel_step [] (prodAssocNat R S (𝟙 : P ⟶ P))
    _ = ⟨((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ π₁ ≫ π₁, ((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ ⟨π₁ ≫ π₂, π₂⟩⟩
          ≫ (R × (S × 𝟙)) := by
        rel_step [] (Core.Rel.simple_comp_rpair (prodSimple (Core.Rel.rpair_simple hI hI) hI) (π₁ ≫ π₁ : (A × A) × P ⟶ A)
          (⟨π₁ ≫ π₂, π₂⟩ : (A × A) × P ⟶ A × P))
    _ = ⟨π₁ ≫ (⟨𝟙, 𝟙⟩ : A ⟶ A × A) ≫ π₁, ((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (R × (S × 𝟙)) := by
        rel_step [] (prodCompFstEntire (⟨𝟙, 𝟙⟩ : A ⟶ A × A) (domId (A := P)))
    _ = ⟨π₁, ((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (R × (S × 𝟙)) := by
        rel_step [] (Core.Rel.rpair_fst (R := (𝟙 : A ⟶ A)) (S := (𝟙 : A ⟶ A)) hE)
    _ = ⟨π₁, ⟨((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ π₁ ≫ π₂, ((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ π₂⟩⟩
          ≫ (R × (S × 𝟙)) := by
        rel_step [] (Core.Rel.simple_comp_rpair (prodSimple (Core.Rel.rpair_simple hI hI) hI) (π₁ ≫ π₂ : (A × A) × P ⟶ A)
          (π₂ : (A × A) × P ⟶ P))
    _ = ⟨π₁, ⟨π₁ ≫ (⟨𝟙, 𝟙⟩ : A ⟶ A × A) ≫ π₂, ((⟨𝟙, 𝟙⟩ : A ⟶ A × A) × (𝟙 : P ⟶ P)) ≫ π₂⟩⟩ ≫ (R × (S × 𝟙)) := by
        rel_step [] (prodCompFstEntire (⟨𝟙, 𝟙⟩ : A ⟶ A × A) (domId (A := P)))
    _ = ⟨π₁, ⟨π₁ ≫ (⟨𝟙, 𝟙⟩ : A ⟶ A × A) ≫ π₂, π₂⟩⟩ ≫ (R × (S × 𝟙)) := by
        rel_step [] (prodCompSndEntire (𝟙 : P ⟶ P) hD)
    _ = ⟨π₁, ⟨π₁, π₂⟩⟩ ≫ (R × (S × 𝟙)) := by
        rel_step [] (Core.Rel.rpair_snd (R := (𝟙 : A ⟶ A)) (S := (𝟙 : A ⟶ A)) hE)
    _ = ⟨π₁, 𝟙⟩ ≫ (R × (S × 𝟙)) := by rel_step [] (Core.Rel.rpair_fst_snd (α := A.El) (β := P.El))
    _ = ⟨π₁ ≫ R, S × (𝟙 : P ⟶ P)⟩ := by rel_step [] (Core.Rel.rpair_rprodMap π₁ 𝟙 R (S × (𝟙 : P ⟶ P)))

/-- The interchange law of the bifunctor `×`: `(R × 𝟙)(𝟙 × S) = (𝟙 × S)(R × 𝟙)`, both `R × S`. -/
@[rel law] theorem prodInterchange {C D : Obj} (R : A ⟶ B) (S : C ⟶ D) :
    (R × (𝟙 : C ⟶ C)) ≫ ((𝟙 : B ⟶ B) × S) = ((𝟙 : A ⟶ A) × S) ≫ (R × (𝟙 : D ⟶ D)) := by
  rw [prodComp, prodComp, Relation.comp_eq, Relation.eq_comp, Relation.eq_comp, Relation.comp_eq]

/-- Companion (2.7c) p.13, type functor fusion `T(f) ⦇h⦈ = ⦇F(f,𝟙) h⦈` on the right fold with a parameter:
    `(L(S) × k) ⦇e, f⦈ʳₚ = ⦇k e, (S × 𝟙) f⦈ʳₚ`, by `foldRP_up` with `L(S)` moved past `nil` (`nilNat`) and `cons`
    (`consNat`). -/
@[rel law] theorem foldRP_fmapFusion {D P Q : Obj} (S : A ⟶ D) (k : P ⟶ Q) (e : Q ⟶ B) (f : D × B ⟶ B) :
    (L S × k) ≫ ⦇e, f⦈ʳₚ = ⦇k ≫ e, (S × 𝟙) ≫ f⦈ʳₚ := by
  obtain ⟨h1, h2⟩ := (foldRP_up e f _).1 rfl
  refine (foldRP_up _ _ _).2 ⟨?_, ?_⟩
  · calc ((Λ (⊥ : Obj.one ⟶ A) ≫ elems) × 𝟙) ≫ (L S × k) ≫ ⦇e, f⦈ʳₚ
        = ((Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ L S × 𝟙 ≫ k) ≫ ⦇e, f⦈ʳₚ := by
          rel_step [] (Core.BiRelator.prod.map_comp (Λ (⊥ : Obj.one ⟶ A) ≫ elems) (L S) 𝟙 k)
      _ = ((Λ (⊥ : Obj.one ⟶ D) ≫ elems) × k) ≫ ⦇e, f⦈ʳₚ := by rel_step [] (nilNat (X := Obj.one) S)
      _ = ((𝟙 × k) ≫ ((Λ (⊥ : Obj.one ⟶ D) ≫ elems) × 𝟙)) ≫ ⦇e, f⦈ʳₚ := by
          rel_step [] (Core.BiRelator.prod.map_comp 𝟙 (Λ (⊥ : Obj.one ⟶ D) ≫ elems) k 𝟙)
      _ = (𝟙 × k) ≫ π₂ ≫ e := by rel_step [] h1
      _ = π₂ ≫ k ≫ e := by rel_step [] (prodCompSndEntire k (domId (A := Obj.one)))
  · calc (cons × 𝟙) ≫ (L S × k) ≫ ⦇e, f⦈ʳₚ
        = (cons ≫ L S × 𝟙 ≫ k) ≫ ⦇e, f⦈ʳₚ := by rel_step [] (Core.BiRelator.prod.map_comp cons (L S) 𝟙 k)
      _ = ((S × L S) ≫ cons × k) ≫ ⦇e, f⦈ʳₚ := by rel_step [] (consNat S)
      _ = (((S × L S) × k) ≫ (cons × 𝟙)) ≫ ⦇e, f⦈ʳₚ := by rel_step [] (Core.BiRelator.prod.map_comp (S × L S) cons k 𝟙)
      _ = ((S × L S) × k) ≫ ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × ⦇e, f⦈ʳₚ) ≫ f := by rel_step [] h2
      _ = ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (S × (L S × k)) ≫ (𝟙 × ⦇e, f⦈ʳₚ) ≫ f := by rel_step [] (prodAssocNat S (L S) k)
      _ = ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (S × (L S × k) ≫ ⦇e, f⦈ʳₚ) ≫ f := by
          rel_step [] (Core.BiRelator.prod.map_comp S 𝟙 (L S × k) (⦇e, f⦈ʳₚ))
      _ = ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × (L S × k) ≫ ⦇e, f⦈ʳₚ) ≫ (S × 𝟙) ≫ f := by
          rel_step [] (Core.BiRelator.prod.map_comp 𝟙 S ((L S × k) ≫ ⦇e, f⦈ʳₚ) 𝟙)

/-- `cat` is natural (companion (2.7c) p.13): `(L S × L S) cat = cat L S`, both sides the fold
    `⦇L(S), (S × 𝟙) cons⦈ʳₚ`: the left by type functor fusion (`foldRP_fmapFusion`), the right by fusion
    (`foldRP_fusion`) at `consNat`. -/
@[rel law] theorem catNat (S : A ⟶ B) : (L S × L S) ≫ ⦇𝟙, cons⦈ʳₚ = ⦇𝟙, cons⦈ʳₚ ≫ L S :=
  calc (L S × L S) ≫ ⦇𝟙, cons⦈ʳₚ
      = ⦇L S ≫ 𝟙, (S × 𝟙) ≫ cons⦈ʳₚ := foldRP_fmapFusion S (L S) 𝟙 cons
    _ = ⦇𝟙 ≫ L S, (S × 𝟙) ≫ cons⦈ʳₚ := by rw [Relation.comp_eq, Relation.eq_comp]
    _ = ⦇𝟙, cons⦈ʳₚ ≫ L S := (foldRP_fusion 𝟙 cons (L S) _
      ((consNat S).trans (by rel_step [] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 S (L S) 𝟙)))).symm

/-- `concat` is natural: `⦇nil, cat⦈ L(R) = L(L(R)) ⦇nil, cat⦈`, by `foldFusion` (premises `nilNat`, `catNat`) and
    `fmapFusion`. -/
@[rel law] theorem concatNat (R : A ⟶ B) :
    ⦇Λ (⊥ : Obj.one ⟶ A) ≫ elems, (⦇𝟙, cons⦈ʳₚ)⦈ ≫ L R = L (L R) ≫ ⦇Λ (⊥ : Obj.one ⟶ B) ≫ elems, (⦇𝟙, cons⦈ʳₚ)⦈ := by
  have hS : ⦇𝟙, cons⦈ʳₚ ≫ L R = (L R × 𝟙) ≫ (𝟙 × L R) ≫ ⦇𝟙, cons⦈ʳₚ := by
    rw [← catNat, ← Relation.comp_assoc]
    congr 1
    funext p q
    simp [prod, Core.Rel.rprodMap, Relation.Comp]
  rw [foldFusion (nilNat R) hS, fmapFusion]

/-- Fusion into a left fold whose step may drop the element (AOP (6.4)):
    `⦇e, f ∪ π₁⦈ T = ⦇e', g ∪ π₁⦈` when `e T = e'` and `f T = (T × 𝟙) g`; the drop branch fuses by `π₁`'s naturality. -/
@[rel law] theorem foldDropFusion {C : Obj} {e : Obj.one ⟶ B} {f : B × A ⟶ B} {e' : Obj.one ⟶ C} {g : C × A ⟶ C}
    {T : B ⟶ C} (he : e ≫ T = e') (hS : f ≫ T = (T × 𝟙) ≫ g) : ⦇e, f ⊔ π₁⦈ ≫ T = ⦇e', g ⊔ π₁⦈ :=
  foldFusion he <|
  calc (f ⊔ π₁) ≫ T = f ≫ T ⊔ π₁ ≫ T := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) f π₁ T)
    _ = (T × 𝟙) ≫ g ⊔ π₁ ≫ T := by rel_step [] hS
    _ = (T × 𝟙) ≫ g ⊔ (T × 𝟙) ≫ π₁ := by rel_step [] (prodCompFstEntire T (domId (A := A))).symm
    _ = (T × 𝟙) ≫ (g ⊔ π₁) := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (T × 𝟙) g π₁).symm

/-- Freyd.Alg.RelProd.pair_recip_pair: `⟨X, Y⟩ ⟨R, S⟩° = X R° ∩ Y S°`. -/
@[rel law] theorem pairRecipPair (X : C ⟶ A) (Y : C ⟶ B) (R : D ⟶ A) (S : D ⟶ B) :
    ⟨X, Y⟩ ≫ ⟨R, S⟩° = X ≫ R° ⊓ Y ≫ S° := by
  unfold pair; rw [Core.Rel.rpair_eq_pair, Core.Rel.rpair_eq_pair]
  exact Core.Allegory.pair_recip_pair (C := Core.RelObj) Core.Rel.isProduct Core.Rel.isProduct Core.Rel.isProduct X Y R S

/-- Freyd.Alg.RelProd.recip_pair_pair_le: `⟨R, S⟩° ⟨U, V⟩ ⊑ ⟨π₁ R° U, π₂ S° V⟩`. -/
@[rel law] theorem recipPairPairLe (R : C ⟶ A) (S : C ⟶ B) (U : C ⟶ D) (V : C ⟶ E) :
    ⟨R, S⟩° ≫ ⟨U, V⟩ ≤ ⟨π₁ ≫ (R° ≫ U), π₂ ≫ (S° ≫ V)⟩ := by
  unfold pair; rw [Core.Rel.rpair_eq_pair, Core.Rel.rpair_eq_pair, Core.Rel.rpair_eq_pair]
  exact Core.Allegory.recip_pair_pair_le (C := Core.RelObj) R S U V

/-- Freyd.Alg.RelProd.comp_pair_le: `X ⟨R, S⟩ ⊑ ⟨X R, X S⟩`. -/
@[rel law] theorem compPairLe (X : D ⟶ C) (R : C ⟶ A) (S : C ⟶ B) : X ≫ ⟨R, S⟩ ≤ ⟨X ≫ R, X ≫ S⟩ :=
  Core.Rel.comp_rpair_le X R S

/-- `⟨R, S⟩ π₁ ⊑ R`: the first projection of a pair; `Allegory.pair_outl` (`dom S R`) then `dom S ⊑ 𝟙`. -/
@[rel law] theorem pairFstLe (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₁ ≤ R := by
  rw [pair, Core.Rel.rpair_eq_pair]
  exact (Core.Allegory.pair_outl (C := Core.RelObj) Core.Rel.isProduct R S).le.trans ((Core.Rel.comp_mono inf_le_left le_rfl).trans Relation.eq_comp.le)

/-- `⟨R, S⟩ π₂ ⊑ S`: the second projection of a pair; `Allegory.pair_outr` (`dom R S`) then `dom R ⊑ 𝟙`. -/
@[rel law] theorem pairSndLe (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₂ ≤ S := by
  rw [pair, Core.Rel.rpair_eq_pair]
  exact (Core.Allegory.pair_outr (C := Core.RelObj) Core.Rel.isProduct R S).le.trans ((Core.Rel.comp_mono inf_le_left le_rfl).trans Relation.eq_comp.le)

/-- The pair of the projections is the identity (Freyd.Alg.RelProd.pair_fst_snd): `⟨π₁, π₂⟩ = 𝟙`. -/
@[rel law] theorem pairFstSnd : (⟨π₁, π₂⟩ : A × B ⟶ A × B) = 𝟙 := Core.Rel.rpair_fst_snd

/-- The `⊒` of Freyd.Alg.RelProd.map_comp_pair: a simple `f` reaches one point, so the two composites meet there. -/
@[rel law] theorem mapCompPairGe {f : D ⟶ C} (R : C ⟶ A) (S : C ⟶ B) (hs : f° ≫ f ≤ 𝟙) :
    ⟨f ≫ R, f ≫ S⟩ ≤ f ≫ ⟨R, S⟩ := by
  unfold pair
  rintro _ _ ⟨⟨c, hx, hr⟩, ⟨c', hx', hs'⟩⟩; exact ⟨c, hx, hr, (hs c' c ⟨_, hx', hx⟩) ▸ hs'⟩

/-- pairing is a join in its second arm: `⟨R, S⟩ ⊔ ⟨R, S'⟩ = ⟨R, S ⊔ S'⟩` -/
@[rel law] theorem pairSup (R : C ⟶ A) (S S' : C ⟶ B) : (⟨R, S⟩ ⊔ ⟨R, S'⟩ : C ⟶ A × B) = ⟨R, S ⊔ S'⟩ :=
  funext fun _ => funext fun _ => propext and_or_left.symm

/-- `⟨𝟙, R⟩` is defined where `R` is: `dom ⟨𝟙, R⟩ = dom R` -/
@[rel law] theorem pairIdDom (R : A ⟶ B) : dom (⟨𝟙, R⟩ : A ⟶ A × B) = dom R := by
  funext a a'; apply propext; constructor
  · rintro ⟨rfl, ⟨_, b⟩, ⟨-, hb⟩, -⟩; exact ⟨rfl, b, hb, hb⟩
  · rintro ⟨rfl, b, hb, -⟩; exact ⟨rfl, (a, b), ⟨rfl, hb⟩, ⟨rfl, hb⟩⟩

/-- `simpleCover` specialized to `⟨𝟙, ·⟩`: `f ⊑ W, dom W = dom f, ⟨𝟙, W⟩°⟨𝟙, W⟩ M ⊑ M ⟹ ⟨𝟙, W⟩ M = ⟨𝟙, f⟩ M` -/
@[rel law] theorem pairIdCover {C : Obj} {f W : A ⟶ B} (M : A × B ⟶ C) (hf : f ≤ W) (hd : dom W = dom f)
    (hM : (⟨𝟙, W⟩ : A ⟶ A × B)° ≫ ⟨𝟙, W⟩ ≫ M ≤ M) :
    ⟨𝟙, W⟩ ≫ M = ⟨𝟙, f⟩ ≫ M :=
  simpleCover M (Core.Rel.rpair_mono le_rfl hf) (le_of_eq ((pairIdDom W).trans (hd.trans (pairIdDom f).symm))) hM

/-- a domain before `⟨𝟙, R⟩` moves to its first arm: `dom D ⟨𝟙, R⟩ = ⟨𝟙, R⟩ (dom D × 𝟙)` -/
@[rel law] theorem pairIdCorefDom (D : A ⟶ B) (R : A ⟶ C) : dom D ≫ ⟨𝟙, R⟩ = ⟨𝟙, R⟩ ≫ (dom D × 𝟙) := by
  funext a p; obtain ⟨a', c⟩ := p; apply propext; constructor
  · rintro ⟨_, ⟨rfl, hd⟩, rfl, hr⟩; exact ⟨(a, c), ⟨rfl, hr⟩, ⟨rfl, hd⟩, rfl⟩
  · rintro ⟨⟨_, _⟩, ⟨rfl, hr⟩, ⟨rfl, hd⟩, rfl⟩; exact ⟨a, ⟨rfl, hd⟩, rfl, hr⟩

/-- `⟨𝟙, V⟩` before a pair whose first arm reads the input: `⟨𝟙, V⟩⟨π₁ f, M⟩ = ⟨dom V f, ⟨𝟙, V⟩ M⟩` -/
@[rel law] theorem pairIdPairFst (V : A ⟶ B) (f : A ⟶ C) (M : A × B ⟶ D) :
    (⟨𝟙, V⟩ : A ⟶ A × B) ≫ ⟨π₁ ≫ f, M⟩ = ⟨dom V ≫ f, ⟨𝟙, V⟩ ≫ M⟩ := by
  funext a p; obtain ⟨y, m⟩ := p; apply propext; constructor
  · rintro ⟨⟨_, b⟩, ⟨rfl, hb⟩, ⟨_, rfl, hf⟩, hm⟩; exact ⟨⟨_, ⟨rfl, b, hb, hb⟩, hf⟩, (_, b), ⟨rfl, hb⟩, hm⟩
  · rintro ⟨⟨_, ⟨rfl, -⟩, hf⟩, ⟨_, b⟩, ⟨rfl, hb⟩, hm⟩; exact ⟨(_, b), ⟨rfl, hb⟩, ⟨_, rfl, hf⟩, hm⟩

/-- a simple arrow passes through a domain and distributes over a pair -/
@[rel law] theorem simpleCompDomPair {C D E : Obj} {f : A ⟶ B} (hf : f° ≫ f ≤ 𝟙) (P : B ⟶ C) (R : B ⟶ D) (S : B ⟶ E) :
    f ≫ dom P ≫ ⟨R, S⟩ = dom (f ≫ P) ≫ ⟨f ≫ R, f ≫ S⟩ :=
  calc f ≫ dom P ≫ ⟨R, S⟩ = dom (f ≫ P) ≫ f ≫ ⟨R, S⟩ := by rel_step [] (simpleDomComp P hf)
    _ = dom (f ≫ P) ≫ ⟨f ≫ R, f ≫ S⟩ := by rel_step [] (Core.Rel.simple_comp_rpair hf R S)

/-- `dom (⟨𝟙, g⟩ ≫ dom (π₁ ≫ P)) = dom (dom P ≫ g)` -/
@[rel law] theorem pairIdDomFst {C : Obj} (P : A ⟶ B) (g : A ⟶ C) :
    dom (⟨𝟙, g⟩ ≫ dom (π₁ ≫ P)) = dom (dom P ≫ g) :=
  calc dom (⟨𝟙, g⟩ ≫ dom (π₁ ≫ P))
      = dom (⟨𝟙, g⟩ ≫ (dom P × 𝟙)) := by rel_step [] (domFst (B := C) P)
    _ = dom (dom P ≫ ⟨𝟙, g⟩) := by rel_step [] (pairIdCorefDom P g)
    _ = dom (dom P ≫ dom ⟨𝟙, g⟩) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (dom P) (pair 𝟙 g))
    _ = dom (dom P ≫ dom g) := by rel_step [] (pairIdDom g)
    _ = dom (dom P ≫ g) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (dom P) g)

/-- swapping a pair twice is the identity: `⟨π₂, π₁⟩ ⟨π₂, π₁⟩ = 𝟙` -/
@[rel law] theorem swapSwap : (⟨π₂, π₁⟩ ≫ ⟨π₂, π₁⟩ : A × B ⟶ A × B) = 𝟙 :=
  calc (⟨π₂, π₁⟩ ≫ ⟨π₂, π₁⟩ : A × B ⟶ A × B) = ⟨π₁, π₂⟩ := Core.Rel.rpair_swap (π₂ : A × B ⟶ B) (π₁ : A × B ⟶ A)
    _ = 𝟙 := pairFstSnd

/-- swapping a pair is its own converse: `⟨π₂, π₁⟩° = ⟨π₂, π₁⟩` -/
@[rel law] theorem swapConv : (⟨π₂, π₁⟩ : A × B ⟶ B × A)° = ⟨π₂, π₁⟩ :=
  calc (⟨π₂, π₁⟩ : A × B ⟶ B × A)°
      = (𝟙 : B × A ⟶ B × A) ≫ (⟨π₂, π₁⟩ : A × B ⟶ B × A)° := by rel_step [] rfl
    _ = ⟨π₁, π₂⟩ ≫ (⟨π₂, π₁⟩ : A × B ⟶ B × A)° := by rw [pairFstSnd (A := B) (B := A)]
    _ = (π₁ : B × A ⟶ B) ≫ (π₂ : A × B ⟶ B)° ⊓ (π₂ : B × A ⟶ A) ≫ (π₁ : A × B ⟶ A)° :=
        pairRecipPair (π₁ : B × A ⟶ B) (π₂ : B × A ⟶ A) (π₂ : A × B ⟶ B) (π₁ : A × B ⟶ A)
    _ = (π₂ : B × A ⟶ A) ≫ (π₁ : A × B ⟶ A)° ⊓ (π₁ : B × A ⟶ B) ≫ (π₂ : A × B ⟶ B)° :=
        inf_comm _ _
    _ = ⟨π₂, π₁⟩ ≫ (⟨π₁, π₂⟩ : A × B ⟶ A × B)° :=
        (pairRecipPair (π₂ : B × A ⟶ A) (π₁ : B × A ⟶ B) (π₁ : A × B ⟶ A) (π₂ : A × B ⟶ B)).symm
    _ = (⟨π₂, π₁⟩ : B × A ⟶ A × B) ≫ (𝟙 : A × B ⟶ A × B)° := by rw [pairFstSnd (A := A) (B := B)]
    _ = ⟨π₂, π₁⟩ := by rel_step [] rfl

/-- swapping a pair is simple: `⟨π₂, π₁⟩° ⟨π₂, π₁⟩ ≤ 𝟙` -/
@[rel law] theorem swapSimple : (⟨π₂, π₁⟩ : A × B ⟶ B × A)° ≫ ⟨π₂, π₁⟩ ≤ 𝟙 :=
  Core.Rel.rpair_simple outrSimple outlSimple

/-- swapping a pair is entire: `dom ⟨π₂, π₁⟩ = 𝟙` -/
@[rel law] theorem swapEntire : dom (⟨π₂, π₁⟩ : A × B ⟶ B × A) = 𝟙 := by
  rw [pair, Core.Rel.rpair_eq_pair]
  exact Core.Allegory.pair_entire (C := Core.RelObj) Core.Rel.isProduct outrEntire outlEntire

/-- first projection after swapping: `⟨π₂, π₁⟩ π₁ = π₂` -/
@[rel law] theorem swapFst : (⟨π₂, π₁⟩ ≫ π₁ : A × B ⟶ B) = π₂ :=
  calc (⟨π₂, π₁⟩ ≫ π₁ : A × B ⟶ B) = dom (π₁ : A × B ⟶ A) ≫ π₂ := pairOutl π₂ π₁
    _ = 𝟙 ≫ π₂ := by rel_step [] (outlEntire (A := A) (B := B))
    _ = π₂ := by rel_step [] rfl

/-- second projection after swapping: `⟨π₂, π₁⟩ π₂ = π₁` -/
@[rel law] theorem swapSnd : (⟨π₂, π₁⟩ ≫ π₂ : A × B ⟶ A) = π₁ :=
  calc (⟨π₂, π₁⟩ ≫ π₂ : A × B ⟶ A) = dom (π₂ : A × B ⟶ B) ≫ π₁ := pairOutr π₂ π₁
    _ = 𝟙 ≫ π₁ := by rel_step [] (outrEntire (A := A) (B := B))
    _ = π₁ := by rel_step [] rfl

/-- swapping preserves the union of projections on a square: `⟨π₂, π₁⟩ (π₁ ⊔ π₂) = π₁ ⊔ π₂` -/
@[rel law] theorem swapCompSup : (⟨π₂, π₁⟩ ≫ (π₁ ⊔ π₂) : A × A ⟶ A) = π₁ ⊔ π₂ :=
  calc (⟨π₂, π₁⟩ ≫ (π₁ ⊔ π₂) : A × A ⟶ A) = ⟨π₂, π₁⟩ ≫ π₁ ⊔ ⟨π₂, π₁⟩ ≫ π₂ := by
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) ⟨π₂, π₁⟩ (π₁ : A × A ⟶ A) π₂)
    _ = π₂ ⊔ ⟨π₂, π₁⟩ ≫ π₂ := by rel_step [] (swapFst (A := A) (B := A))
    _ = π₂ ⊔ π₁ := by rel_step [] (swapSnd (A := A) (B := A))
    _ = π₁ ⊔ π₂ := sup_comm _ _

/-- a constant from the unit is simple when its target relation is: `(⊤ e)° (⊤ e) ≤ 𝟙` -/
@[rel law] theorem topCompSimple {e : Obj.one ⟶ B} (he : e° ≫ e ≤ 𝟙) :
    ((⊤ : A ⟶ Obj.one) ≫ e)° ≫ ((⊤ : A ⟶ Obj.one) ≫ e) ≤ 𝟙 :=
  simpleComp topOneSimple he

/-- first projection of a constant-tagged relation: `⟨f, ⊤ e⟩ π₁ = f` when `e` is entire -/
@[rel law] theorem pairTopFst (f : C ⟶ A) {e : Obj.one ⟶ B} (he : dom e = 𝟙) :
    ⟨f, (⊤ : C ⟶ Obj.one) ≫ e⟩ ≫ π₁ = f :=
  calc ⟨f, (⊤ : C ⟶ Obj.one) ≫ e⟩ ≫ π₁ = dom ((⊤ : C ⟶ Obj.one) ≫ e) ≫ f := pairOutl f (⊤ ≫ e)
    _ = 𝟙 ≫ f := by rel_step [] (topCompEntire (C := C) e he)
    _ = f := by rel_step [] rfl

/-- second projection of a constant-tagged relation: `⟨f, ⊤ e⟩ π₂ = ⊤ e` when `f` is entire -/
@[rel law] theorem pairTopSnd {f : C ⟶ A} (hf : dom f = 𝟙) (e : Obj.one ⟶ B) :
    ⟨f, (⊤ : C ⟶ Obj.one) ≫ e⟩ ≫ π₂ = (⊤ : C ⟶ Obj.one) ≫ e :=
  calc ⟨f, (⊤ : C ⟶ Obj.one) ≫ e⟩ ≫ π₂ = dom f ≫ (⊤ : C ⟶ Obj.one) ≫ e := pairOutr f (⊤ ≫ e)
    _ = 𝟙 ≫ (⊤ : C ⟶ Obj.one) ≫ e := by rel_step [] hf
    _ = (⊤ : C ⟶ Obj.one) ≫ e := by rel_step [] rfl

/-- a constant-tagged simple relation is simple -/
@[rel law] theorem pairTopSimple {f : C ⟶ A} {e : Obj.one ⟶ B} (hf : f° ≫ f ≤ 𝟙) (he : e° ≫ e ≤ 𝟙) :
    (⟨f, (⊤ : C ⟶ Obj.one) ≫ e⟩ : C ⟶ A × B)° ≫ ⟨f, ⊤ ≫ e⟩ ≤ 𝟙 :=
  Core.Rel.rpair_simple hf (topCompSimple he)

/-- a constant-tagged entire relation is entire -/
@[rel law] theorem pairTopEntire {f : C ⟶ A} {e : Obj.one ⟶ B} (hf : dom f = 𝟙) (he : dom e = 𝟙) :
    dom (⟨f, (⊤ : C ⟶ Obj.one) ≫ e⟩ : C ⟶ A × B) = 𝟙 := by
  rw [pair, Core.Rel.rpair_eq_pair]
  exact Core.Allegory.pair_entire (C := Core.RelObj) Core.Rel.isProduct hf (topCompEntire (C := C) e he)

/-- a map on the left factor pushes into `π₁ R ⊓ π₂` -/
@[rel law] theorem prodFstInfSnd {f : A ⟶ B} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) (R : B ⟶ D) :
    (f × (𝟙 : D ⟶ D)) ≫ (π₁ ≫ R ⊓ π₂) = π₁ ≫ f ≫ R ⊓ π₂ :=
  calc (f × (𝟙 : D ⟶ D)) ≫ (π₁ ≫ R ⊓ π₂)
      = (f × 𝟙) ≫ π₁ ≫ R ⊓ (f × 𝟙) ≫ π₂ := by
        rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (prodSimple (S := (𝟙 : D ⟶ D)) hs (by rel_step [] rfl)) (π₁ ≫ R) π₂)
    _ = π₁ ≫ f ≫ R ⊓ (f × 𝟙) ≫ π₂ := by rel_step [] (prodCompFstEntire f (domId (A := D)))
    _ = π₁ ≫ f ≫ R ⊓ π₂ := by rel_step [] (prodCompSndEntire (𝟙 : D ⟶ D) he)

/-- testing `R` on a constant-tagged map `⟨g, ⊤ e⟩` returns `e` where `g R` matches the right input -/
@[rel law] theorem prodPairTopTag {g : A ⟶ B} {e : Obj.one ⟶ C}
    (hgs : g° ≫ g ≤ 𝟙) (hge : dom g = 𝟙) (hes : e° ≫ e ≤ 𝟙) (hee : dom e = 𝟙) (R : B ⟶ D) :
    (⟨g, (⊤ : A ⟶ Obj.one) ≫ e⟩ × (𝟙 : D ⟶ D)) ≫ dom (π₁ ≫ π₁ ≫ R ⊓ π₂) ≫ π₁ ≫ π₂ =
      dom (π₁ ≫ g ≫ R ⊓ π₂) ≫ (⊤ : A × D ⟶ Obj.one) ≫ e :=
  calc (⟨g, (⊤ : A ⟶ Obj.one) ≫ e⟩ × (𝟙 : D ⟶ D)) ≫ dom (π₁ ≫ π₁ ≫ R ⊓ π₂) ≫ π₁ ≫ π₂
      = dom ((⟨g, (⊤ : A ⟶ Obj.one) ≫ e⟩ × (𝟙 : D ⟶ D)) ≫ (π₁ ≫ π₁ ≫ R ⊓ π₂)) ≫ (⟨g, ⊤ ≫ e⟩ × 𝟙) ≫ π₁ ≫ π₂ := by
        rel_step [] (simpleDomComp (f := ⟨g, ⊤ ≫ e⟩ × 𝟙) (π₁ ≫ π₁ ≫ R ⊓ π₂) (prodSimple (pairTopSimple hgs hes) (by rel_step [] rfl)))
    _ = dom (π₁ ≫ ⟨g, (⊤ : A ⟶ Obj.one) ≫ e⟩ ≫ π₁ ≫ R ⊓ π₂) ≫ (⟨g, ⊤ ≫ e⟩ × 𝟙) ≫ π₁ ≫ π₂ := by
        rel_step [] (prodFstInfSnd (pairTopSimple hgs hes) (pairTopEntire hge hee) (π₁ ≫ R))
    _ = dom (π₁ ≫ g ≫ R ⊓ π₂) ≫ (⟨g, (⊤ : A ⟶ Obj.one) ≫ e⟩ × 𝟙) ≫ π₁ ≫ π₂ := by
        rel_step [] (pairTopFst g hee)
    _ = dom (π₁ ≫ g ≫ R ⊓ π₂) ≫ π₁ ≫ ⟨g, (⊤ : A ⟶ Obj.one) ≫ e⟩ ≫ π₂ := by
        rel_step [] (prodCompFstEntire (⟨g, (⊤ : A ⟶ Obj.one) ≫ e⟩ : A ⟶ B × C) (domId (A := D)))
    _ = dom (π₁ ≫ g ≫ R ⊓ π₂) ≫ π₁ ≫ (⊤ : A ⟶ Obj.one) ≫ e := by
        rel_step [] (pairTopSnd hge e)
    _ = dom (π₁ ≫ g ≫ R ⊓ π₂) ≫ (⊤ : A × D ⟶ Obj.one) ≫ e := by
        rel_step [] (compTopEntire (outlEntire (A := A) (B := D)) e)

/-- Freyd.Alg.junc_unique: `[R, S]` is the one relation out of `A + B` whose arms are `R` and `S`. -/
@[rel law] theorem juncUnique {R : A ⟶ C} {S : B ⟶ C} {T : A + B ⟶ C} (h₁ : inl ≫ T = R) (h₂ : inr ≫ T = S) :
    T = [R, S] :=
  calc T = [inl ≫ T, inr ≫ T] := (Core.Rel.junc_eta T).symm
    _ = [R, S] := by rw [h₁, h₂]

/-- A junction is its arms: `[R, S] = [P, Q] ↔ R = P ∧ S = Q`, by `inl`/`inr` cancellation one way, congruence the other. -/
@[rel law] theorem juncEq (R P : A ⟶ C) (S Q : B ⟶ C) : ([R, S] : A + B ⟶ C) = [P, Q] ↔ R = P ∧ S = Q :=
  Core.Rel.junc_inj

/-- Freyd.Alg.Coproduct.u₁_self_comp_recip (05-datatypes.typ:180): `inl` is monic, `inl inl° = 𝟙`. -/
@[rel law] theorem inlInlRecip : (inl : A ⟶ A + B) ≫ inl° = 𝟙 :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inl_injective (h1.symm.trans h2), fun e => ⟨_, rfl, e ▸ rfl⟩⟩

/-- `inl` is simple: a left summand comes from one value, `inl° inl ⊑ 𝟙` (a part of `Core.Rel.inl_inr_union`). -/
@[rel law] theorem inlSimple : (inl : A ⟶ A + B)° ≫ inl ≤ 𝟙 :=
  (le_sup_left (b := (inr : B ⟶ A + B)° ≫ inr)).trans (Core.Rel.inl_inr_union (α := A.El) (β := B.El)).le

/-- `inr` is simple: a right summand comes from one value, `inr° inr ⊑ 𝟙` (a part of `Core.Rel.inl_inr_union`). -/
@[rel law] theorem inrSimple {B : Obj} : (inr : B ⟶ A + B)° ≫ inr ≤ 𝟙 :=
  (le_sup_right (a := (inl : A ⟶ A + B)° ≫ inl)).trans (Core.Rel.inl_inr_union (α := A.El) (β := B.El)).le

/-- Freyd.Alg.Coproduct.u₂_self_comp_recip (05-datatypes.typ:180): `inr` is monic, `inr inr° = 𝟙`. -/
@[rel law] theorem inrInrRecip : (inr : B ⟶ A + B) ≫ inr° = 𝟙 :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inr_injective (h1.symm.trans h2), fun e => ⟨_, rfl, e ▸ rfl⟩⟩

/-- Freyd.Alg.Coproduct.u₁_u₂_recip (05-datatypes.typ:187): the images are disjoint, `inl inr° = 𝟘`. -/
@[rel law] theorem inlInrRecip : (inl : A ⟶ A + B) ≫ inr° = ⊥ :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inl_ne_inr (h1.symm.trans h2), False.elim⟩

/-- Freyd.Alg.Coproduct.u₂_u₁_recip (05-datatypes.typ:187): `inr inl° = 𝟘`. -/
@[rel law] theorem inrInlRecip : (inr : B ⟶ A + B) ≫ inl° = ⊥ :=
  Core.Rel.ext fun _ _ => ⟨fun ⟨_, h1, h2⟩ => Sum.inr_ne_inl (h1.symm.trans h2), False.elim⟩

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

end


/-! ### Division (the allegory's, Freyd §2.31): AOP §7.1 `min R = ∈ ∩ (R / ∋)` and its forms -/

/-- The converse of a right division is the left division of the converses, pointwise by definition. -/
@[rel law] theorem recipRdiv {C : Obj} (X : A ⟶ C) (S : B ⟶ C) : (X / S)° = S° \ X° := rfl

/-- `𝟙` is the unit of left division: `𝟙 \ R = R`. -/
@[rel law] theorem ldivId (R : A ⟶ B) : 𝟙 \ R = R :=
  Core.Rel.ext fun b _ => ⟨fun h => h b rfl, fun h _ e => e ▸ h⟩

/-- Left division by `X` is monotone in the dividend, `X \ ·` being the upper adjoint of `X ≫ ·`; registered for
    `gcongr` so a `rel_step` rewrites under it. -/
@[gcongr] theorem ldivMono {C : Obj} (X : A ⟶ B) {Y Y' : A ⟶ C} (h : Y ≤ Y') : X \ Y ≤ X \ Y' :=
  (Core.Rel.galois_ldiv X).monotone_u h

/-- AOP (4.29) cancellation, the counit of `X ≫ · ⊣ X \ ·`: `X (X \ R) ⊑ R`. -/
@[rel law] theorem ldivCancel {C : Obj} (X : A ⟶ B) (R : A ⟶ C) : X ≫ (X \ R) ≤ R := (Core.Rel.galois_ldiv X).l_u_le R

/-- AOP Ex 7.5: for a transitive `R`, `(X \ R) R ⊑ X \ R`, shunted through the division's Galois connection. -/
@[rel law] theorem ldivTrans {C : Obj} {R : B ⟶ B} (h : R ≫ R ≤ R) (X : B ⟶ C) : (X \ R) ≫ R ≤ X \ R :=
  (Core.Rel.galois_ldiv X).le_u
    (calc (X ≫ (X \ R) ≫ R : B ⟶ B)
        ≤ R ≫ R := by rel_step [] (ldivCancel X R)
      _ ≤ R := by rel_step [] h)

/-- The reflexive closure of a transitive `S` is transitive; `min R`'s divisor is `R ⊔ 𝟙`, so Ex 7.5 needs it. -/
@[rel law] theorem supIdTrans {S : B ⟶ B} (h : S ≫ S ≤ S) : (S ⊔ 𝟙) ≫ (S ⊔ 𝟙) ≤ S ⊔ 𝟙 :=
  calc ((S ⊔ 𝟙) ≫ (S ⊔ 𝟙) : B ⟶ B)
      = (S ≫ (S ⊔ 𝟙)) ⊔ (𝟙 ≫ (S ⊔ 𝟙)) := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) S 𝟙 (S ⊔ 𝟙))
    _ = ((S ≫ S) ⊔ S) ⊔ (S ⊔ 𝟙) := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) S S 𝟙)
    _ ≤ (S ⊔ S) ⊔ (S ⊔ 𝟙) := by rel_step [] h
    _ = S ⊔ (S ⊔ 𝟙) := by rel_step [] (sup_idem S)
    _ = S ⊔ 𝟙 := by rel_step [] (sup_left_idem S 𝟙)


/-! ### Along a map (Freyd §2.1, `doc/rel-architecture.zh.typ` on `f*`, `∃_f`, `∀_f`): the prelude's `pull`, `any`, `all`
    unfold to `dom`, `ran` and `-`; these are `Core.Rel.any_inter_pull` (Frobenius) and `Core.Rel.every` in those words -/

/-- A one-pair literal on the diagonal is coreflexive; `sup_le` extends it to a literal set `{(a,a), (b,b), …}`. -/
@[rel law] theorem litDiagLe (a : A.El) : (lit (a, a) : A ⟶ A) ≤ 𝟙 := fun _ _ h => by
  cases h; rfl

/-- Frobenius T3′ at `P = dom(f)`: `∃_f(f*(Q)) = ran(f) ∩ Q` for a simple `f` and a coreflexive `Q`. -/
@[rel law] theorem ranDomComp {f : A ⟶ B} {Q : B ⟶ B} (hQ : Q ≤ 𝟙) (hf : f° ≫ f ≤ 𝟙) :
    ran (dom (f ≫ Q) ≫ f) = ran f ⊓ Q :=
  Core.Rel.ext fun b b' => by
    constructor
    · rintro ⟨rfl, a, ⟨a', ⟨rfl, c, ⟨d, hd, hQd⟩, -⟩, h₁⟩, -⟩
      obtain rfl := hQ d c hQd
      obtain rfl : d = b := hf d b ⟨a, hd, h₁⟩
      exact ⟨⟨rfl, a, h₁, h₁⟩, hQd⟩
    · rintro ⟨⟨rfl, a, h₁, -⟩, hQ'⟩
      have w : (dom (f ≫ Q) ≫ f) a b := ⟨a, ⟨rfl, b, ⟨b, h₁, hQ'⟩, ⟨b, h₁, hQ'⟩⟩, h₁⟩
      exact ⟨rfl, a, w, w⟩

/-- `∀_f` by left division (T5's corollary): for a coreflexive `P`, the `b` of `ran(f)` all of whose preimages lie
    in `P` are those with no preimage in `dom(f) - P`. -/
@[rel law] theorem ranLdivSdiff {f : A ⟶ B} {P : A ⟶ A} (hP : P ≤ 𝟙) :
    ran f ⊓ f \ (P ≫ f) = ran f - ran ((dom f - P) ≫ f) :=
  Core.Rel.ext fun b b' => by
    constructor
    · rintro ⟨⟨rfl, a, ha, -⟩, hd⟩
      refine ⟨⟨rfl, a, ha, ha⟩, ?_⟩
      rintro ⟨-, a', ⟨x, ⟨⟨rfl, -⟩, hnP⟩, hx⟩, -⟩
      obtain ⟨y, hPxy, -⟩ := hd _ hx
      obtain rfl := hP _ y hPxy
      exact hnP hPxy
    · rintro ⟨⟨rfl, a, ha, -⟩, hn⟩
      refine ⟨⟨rfl, a, ha, ha⟩, fun x hx => ⟨x, Classical.byContradiction fun hnP => ?_, hx⟩⟩
      have w : ((dom f - P) ≫ f) x b := ⟨x, ⟨⟨rfl, b, hx, hx⟩, hnP⟩, hx⟩
      exact hn ⟨rfl, x, w, w⟩

/-- AC-3's `νX : s ∩ U (A\(X C)) V` is a fixed point of its body: `X ↦ s ∩ U (A\(X C)) V` is monotone, as `A\` is a
    right adjoint; `U`, `V` the universes the division reads. -/
@[rel law] theorem nuLdivFix (s : A ⟶ B) (U : A ⟶ A) (V : B ⟶ B) (R : A ⟶ A) (S : B ⟶ B) :
    Core.Rel.nu (fun X => s ⊓ U ≫ (R \ (X ≫ S)) ≫ V) =
      s ⊓ U ≫ (R \ (Core.Rel.nu (fun X => s ⊓ U ≫ (R \ (X ≫ S)) ≫ V) ≫ S)) ≫ V :=
  (Core.Rel.nu_fix fun _ _ h => inf_le_inf_left s (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono
    ((Core.Rel.galois_ldiv R).monotone_u (Core.Rel.comp_mono h le_rfl)) le_rfl))).symm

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
/-- The `_den` bridge of `concat = ⦇nil, cat⦈`: it relates a list of lists to its flattening (`foldDen_snoc`). -/
theorem flatten_le_concat : (Core.Rel.graph List.flatten : B.L.L ⟶ B.L) ≤ ⦇Λ (⊥ : Obj.one ⟶ B) ≫ elems, (⦇𝟙, cons⦈ʳₚ)⦈ := by
  rintro xss _ rfl
  obtain ⟨yss, rfl⟩ : ∃ yss, xss = yss.reverse := ⟨xss.reverse, xss.reverse_reverse.symm⟩
  induction yss with
  | nil => exact (Rel.Lang.foldDen_empty _ _ _).2 ⟨[], rfl, (), (lamBotElems_iff _ _).2 rfl, (lamBotElems_iff _ _).2 rfl⟩
  | cons ys yss ih =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (Rel.Lang.foldDen_snoc _ _ _ _ _).2 ⟨_, ih, (catRP_iff _ _ _).2 rfl⟩

/-- `estConcat`: with `S` transitive, a minimum of the lists' minima is a minimum of their concatenation
    (`concat = ⦇nil, cat⦈`, the min `est(S) = ∋ ⊓ ((S ⊔ 𝟙) / ∋)°`): `Core.Membership.map_est_comp_est_le` at the list
    membership and `c = flatten` (`listMem_flatten`), then `flatten ≤ concat`. -/
@[rel law] theorem estConcat {S : B ⟶ B} (h : S ≫ S ≤ S) :
    L (∋ ⊓ ((S ⊔ 𝟙) / ∋)°) ≫ (∋ ⊓ ((S ⊔ 𝟙) / ∋)°) ≤
      ⦇Λ (⊥ : Obj.one ⟶ B) ≫ elems, (⦇𝟙, cons⦈ʳₚ)⦈ ≫ (∋ ⊓ ((S ⊔ 𝟙) / ∋)°) :=
  calc L (∋ ⊓ ((S ⊔ 𝟙) / ∋)°) ≫ (∋ ⊓ ((S ⊔ 𝟙) / ∋)°)
      ≤ Core.Rel.graph List.flatten ≫ (∋ ⊓ ((S ⊔ 𝟙) / ∋)° : B.L ⟶ B) :=
        Rel.Lang.listMembership.map_est_comp_est_le h (Core.Rel.graph_map _).1 (Core.Rel.graph_map _).2 (Rel.Lang.listMem_flatten _)
    _ ≤ ⦇Λ (⊥ : Obj.one ⟶ B) ≫ elems, (⦇𝟙, cons⦈ʳₚ)⦈ ≫ (∋ ⊓ ((S ⊔ 𝟙) / ∋)°) := Core.Rel.comp_mono flatten_le_concat le_rfl

/-- B&dM (7.13), p.182, at \`F(A, X) = A × X\` (B&dM p.126 \`cp ≜ Λ(𝟙 × ∋)\`): with \`R\` monotone for \`cons\`, the minimum under
    a new head is beaten by the minimum of the candidates, each with that head in front. -/
@[rel law] theorem cons713 {R : B.L ⟶ B.L} (h : prod (𝟙 : B ⟶ B) R ≤ cons ≫ R ≫ cons°) :
    prod (𝟙 : B ⟶ B) (∋ ⊓ ((R ⊔ 𝟙) / ∋)° : B.L.L ⟶ B.L) ≫ cons ≤
      Λ (prod (𝟙 : B ⟶ B) (∋ : B.L.L ⟶ B.L)) ≫ elems ≫ L cons ≫ (∋ ⊓ ((R ⊔ 𝟙) / ∋)° : B.L.L ⟶ B.L) := by
  have hR : ∀ m x, dom (π₁ ≫ R ⊓ π₂) (m, x) (m, x) ↔ R m x := fun m x => by
    simp [dom, π₁, π₂, flip, Relation.Comp, Core.Rel.graph]
  have hmo : ∀ (a : B.El) (m x : List B.El), R m x → R (a :: m) (a :: x) := fun a m x hx => by
    obtain ⟨_, h1, _, hr, he⟩ := h (a, m) (a, x) (by simp [prod, Core.Rel.rprodMap, Relation.Comp, hx])
    simp only [flip, cons, Core.Rel.graph] at h1 he
    subst h1 he
    exact hr
  rw [← Row.est_cor, Row.est, L, ← Lang.mapDen_eq_listRelator, ← Relation.comp_assoc]
  simp only [Λ_elems]
  rintro ⟨a, xss⟩ c ⟨⟨a', m⟩, hp, hc⟩
  simp only [prod, Core.Rel.rprodMap, cons, Core.Rel.graph, Relation.Comp] at hp hc
  obtain ⟨rfl, hm⟩ := hp
  subst hc
  have hT : ∀ p : B.El × List B.El, prod (𝟙 : B ⟶ B) (∋ : B.L.L ⟶ B.L) (a, xss) p ↔ p.1 = a ∧ p.2 ∈ xss := fun p => by
    simp [prod, Core.Rel.rprodMap, «∋», Lang.memDen, Lang.listMem, eq_comm]
  obtain ⟨ys, hys⟩ := Rel.Lang.lamDen_total (prod (𝟙 : B ⟶ B) (∋ : B.L.L ⟶ B.L)) (a, xss) (xss.map (a, ·))
    (fun p hp => List.mem_map.2 ⟨p.2, ((hT p).1 hp).2, Prod.ext ((hT p).1 hp).1.symm rfl⟩)
    fun p q hp hq e => by
      obtain ⟨b, x⟩ := p
      obtain ⟨c, y⟩ := q
      obtain ⟨h1, -⟩ := (hT _).1 hp
      obtain ⟨h2, -⟩ := (hT _).1 hq
      dsimp only at h1 h2
      subst h1 h2
      simp only [Obj.key] at e
      rw [Obj.key_inj _ x y (List.append_cancel_left e)]
  have hmem : ∀ p, p ∈ ys ↔ p.1 = a ∧ p.2 ∈ xss := fun p => (((Rel.Lang.lamDen_iff _ _ _).1 hys).2 p).trans (hT p)
  obtain ⟨hmx, hmax⟩ := (Rel.Lang.estDen_iff' _ _ _).1 hm
  refine ⟨ys, hys, ys.map fun p => p.1 :: p.2, (Rel.Lang.mapDen_iff _ _ _).2 ⟨by simp, fun t ht ht' => by
    simp [cons, Core.Rel.graph]⟩, (Rel.Lang.estDen_iff' _ _ _).2 ⟨List.mem_map.2 ⟨(a, m), (hmem _).2 ⟨rfl, hmx⟩, rfl⟩, ?_⟩⟩
  intro d hd hne
  obtain ⟨⟨a', x⟩, hp, rfl⟩ := List.mem_map.1 hd
  obtain ⟨ha', hx⟩ := (hmem _).1 hp
  dsimp only at ha' hx
  subst a'
  exact (hR _ _).2 (hmo a m x ((hR _ _).1 (hmax x hx fun e => hne (e ▸ rfl))))

/-- A minimum of a mapped list is a minimum of the mapped set, `L(S) E ⊑ Λ(∋) P(S) elems E` for
    `E = ∋ ⊓ (Q / ∋)°`, any `Q`: `E` reads only the members, and `P(S)` relates the members of both sides. -/
@[rel law] theorem mapEstSetify {C : Obj} {S : A ⟶ C} {Q : C ⟶ C} :
    L S ≫ («∋» ⊓ (Q / «∋»)°) ≤ Λ «∋» ≫ powerRelator.map S ≫ elems ≫ («∋» ⊓ (Q / «∋»)°) := by
  rintro xs b ⟨ys, hL, hm, hd⟩
  obtain ⟨s, hs⟩ := Rel.Lang.set_of_list (B := A) xs
  obtain ⟨t, ht⟩ := Rel.Lang.set_of_list (B := C) ys
  obtain ⟨hl, hT⟩ := (Rel.Lang.mapDen_iff S xs ys).1 (by rw [Lang.mapDen_eq_listRelator]; exact hL)
  refine ⟨s, (Rel.Lang.lamSet_iff _ _ _).2 fun a => hs a, t, (powerMap_iff _ _ _).2 ⟨fun c hc => ?_, fun a ha => ?_⟩,
    Obj.elems t, rfl, (Obj.mem_elems _ _).2 ((ht b).2 hm), fun c hc => hd c ((ht c).1 ((Obj.mem_elems _ _).1 hc))⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((ht c).1 hc)
    exact ⟨xs[i]'(by omega), (hs _).2 (List.getElem_mem _), hT i (by omega) hi⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hs a).1 ha)
    exact ⟨ys[i]'(by omega), (ht _).2 (List.getElem_mem _), hT i hi (by omega)⟩
end Rel.Prog


/-! ### Theorem 10.1 in program words, at the list relator `F(X) = 1 + D × X`

`[inl, (𝟙 × X) inr]` is `(foldrF D).relator.map X` (`junc_inl_eq_liftRel`) and `Λ(S) est(Q)` on `Obj.P` is Core's
`lam S ≫ est Q` for an entire `Λ(S)` (`Prog.lamEst`), so the program spelling is an instance of `InitialAlgebra.greedy`. -/

namespace Rel.Prog
variable {D I E : Obj}

/-- **Theorem 10.1** (companion 10-greedy p.136, B&dM p.245) at `F(X) = 1 + D × X`, in program words:
    `μX. Λ(T) est(Q) F(X) α ⊑ Λ(H) est(R)` for `H = T F(H) α`, `α` simple and monotonic on the preorder `R`, and the
    greedy condition `Q F(H) α ⊑ F(H) α R`; `Λ(T)`, `Λ(H)` entire. It is `Core.InitialAlgebra.greedy` at
    `(foldrF D).relator` and `T°`, read through `lamEst` at both ends; Core's condition on `Q ⊔ 𝟙` (the prelude's `est(Q)`
    is freyd's `est(Q ∪ 𝟙)`) follows from this one and `R` reflexive. -/
@[rel law] theorem greedyCons (T : I ⟶ Obj.one + (D × I)) (Q : Obj.one + (D × I) ⟶ Obj.one + (D × I))
    (α : Obj.one + (D × E) ⟶ E) (H : I ⟶ E) (R : E ⟶ E) (hT : dom (Λ T) = 𝟙) (hHd : dom (Λ H) = 𝟙)
    (hH : T ≫ [inl, (𝟙 × H) ≫ inr] ≫ α = H) (hR1 : 𝟙 ≤ R) (hR : R ≫ R ≤ R)
    (hp : [inl, (𝟙 × R) ≫ inr] ≫ α ≤ α ≫ R) (hs : α° ≫ α ≤ 𝟙)
    (hc : Q ≫ [inl, (𝟙 × H) ≫ inr] ≫ α ≤ [inl, (𝟙 × H) ≫ inr] ≫ α ≫ R) :
    Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (𝟙 × X) ≫ inr] ≫ α) ≤
      Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) :=
  have e {X Y : Obj} (S : X ⟶ Y) : ([inl, (𝟙 × S) ≫ inr] : Obj.one + (D × X) ⟶ Obj.one + (D × Y)) =
      (Rel.Lang.foldrF D).relator.map S := junc_inl_eq_liftRel _
  have hc' : (Q ⊔ 𝟙) ≫ [inl, (𝟙 × H) ≫ inr] ≫ α ≤ [inl, (𝟙 × H) ≫ inr] ≫ α ≫ R :=
    le_of_eq_of_le (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) Q 𝟙 ([inl, (𝟙 × H) ≫ inr] ≫ α))
      (sup_le hc (le_of_eq_of_le Relation.eq_comp
        (Core.Rel.comp_mono le_rfl (le_of_eq_of_le Relation.comp_eq.symm (Core.Rel.comp_mono le_rfl hR1)))))
  calc Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (𝟙 × X) ≫ inr] ≫ α)
      = Core.Rel.mu (fun X => Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El)
          (Y := .of (Obj.one + (D × I)).El) T ≫ Core.PowerAllegory.est (C := Core.RelObj) Q ≫
            (Rel.Lang.foldrF D).relator.map X ≫ α) :=
        congrArg Core.Rel.mu (funext fun X => by
          rw [← Relation.comp_assoc, lamEst T Q hT, Relation.comp_assoc, e]; rfl)
    _ ≤ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El) (Y := .of E.El) H ≫
          Core.PowerAllegory.est (C := Core.RelObj) R :=
        Core.InitialAlgebra.greedy (R := (Rel.Lang.foldrF D).relator) (T := T°) (e H ▸ hH) hR1 hR (e R ▸ hp) hs
          (e H ▸ hc')
    _ = Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) := (lamEst H R hHd).symm

/-- **Theorem 10.1** (companion 10-greedy p.136, B&dM p.245) at the snoc base functor `F(X) = 1 + X × D`, as
    `greedyCons` at `F(X) = 1 + D × X`: `Core.InitialAlgebra.greedy` at `(foldF D).relator`, read through `lamEst`. -/
@[rel law] theorem greedySnoc (T : I ⟶ Obj.one + (I × D)) (Q : Obj.one + (I × D) ⟶ Obj.one + (I × D))
    (α : Obj.one + (E × D) ⟶ E) (H : I ⟶ E) (R : E ⟶ E) (hT : dom (Λ T) = 𝟙) (hHd : dom (Λ H) = 𝟙)
    (hH : T ≫ [inl, (H × 𝟙) ≫ inr] ≫ α = H) (hR1 : 𝟙 ≤ R) (hR : R ≫ R ≤ R)
    (hp : [inl, (R × 𝟙) ≫ inr] ≫ α ≤ α ≫ R) (hs : α° ≫ α ≤ 𝟙)
    (hc : Q ≫ [inl, (H × 𝟙) ≫ inr] ≫ α ≤ [inl, (H × 𝟙) ≫ inr] ≫ α ≫ R) :
    Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr] ≫ α) ≤
      Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) :=
  have e {X Y : Obj} (S : X ⟶ Y) : ([inl, (S × 𝟙) ≫ inr] : Obj.one + (X × D) ⟶ Obj.one + (Y × D)) =
      (Rel.Lang.foldF D).relator.map S := junc_inl_eq_liftRel _
  have hc' : (Q ⊔ 𝟙) ≫ [inl, (H × 𝟙) ≫ inr] ≫ α ≤ [inl, (H × 𝟙) ≫ inr] ≫ α ≫ R :=
    le_of_eq_of_le (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) Q 𝟙 ([inl, (H × 𝟙) ≫ inr] ≫ α))
      (sup_le hc (le_of_eq_of_le Relation.eq_comp
        (Core.Rel.comp_mono le_rfl (le_of_eq_of_le Relation.comp_eq.symm (Core.Rel.comp_mono le_rfl hR1)))))
  calc Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr] ≫ α)
      = Core.Rel.mu (fun X => Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El)
          (Y := .of (Obj.one + (I × D)).El) T ≫ Core.PowerAllegory.est (C := Core.RelObj) Q ≫
            (Rel.Lang.foldF D).relator.map X ≫ α) :=
        congrArg Core.Rel.mu (funext fun X => by
          rw [← Relation.comp_assoc, lamEst T Q hT, Relation.comp_assoc, e]; rfl)
    _ ≤ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El) (Y := .of E.El) H ≫
          Core.PowerAllegory.est (C := Core.RelObj) R :=
        Core.InitialAlgebra.greedy (R := (Rel.Lang.foldF D).relator) (T := T°) (e H ▸ hH) hR1 hR (e R ▸ hp) hs
          (e H ▸ hc')
    _ = Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) := (lamEst H R hHd).symm

/-- **Theorem 10.1 in context** (B&dM p.255) at the snoc base functor `F(X) = 1 + X × D`, as `greedySnoc`, on the inputs
    of a coreflexive `P` closed under unfolding (`P T ≤ P T F(P)`): `Core.InitialAlgebra.greedy_context` at
    `(foldF D).relator`, read through `lamEst`; monotonicity only on `R° ⊓ H° H` between outputs of decompositions of one
    `P`-input (`F(H°) T° P T F(H)`), the greedy condition only on `Q ⊓ T° T` (decompositions of one input), and `Λ(H)` a
    set only on `P` (`hHd`); `Λ(T)` needs none, as `μ` grows when `dom (Λ T)` is dropped (`lamEstDom`). `P = 𝟙`
    (`sectId`) is §10.3's case. -/
@[rel law] theorem greedySnocContext (T : I ⟶ Obj.one + (I × D)) (Q : Obj.one + (I × D) ⟶ Obj.one + (I × D))
    (α : Obj.one + (E × D) ⟶ E) (H : I ⟶ E) (R : E ⟶ E) (P : I ⟶ I) (hP1 : P ≤ 𝟙)
    (hP : P ≫ T ≤ P ≫ T ≫ [inl, (P × 𝟙) ≫ inr]) (hHd : P ≤ dom (Λ H))
    (hH : T ≫ [inl, (H × 𝟙) ≫ inr] ≫ α = H) (hR1 : 𝟙 ≤ R) (hR : R ≫ R ≤ R)
    (hp : ([inl, ((R° ⊓ H° ≫ H) × 𝟙) ≫ inr] ⊓ [inl, (H° × 𝟙) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (H × 𝟙) ≫ inr]) ≫ α ≤
      α ≫ R°) (hs : α° ≫ α ≤ 𝟙)
    (hc : (Q ⊓ T° ≫ T) ≫ [inl, (H × 𝟙) ≫ inr] ≫ α ≤ [inl, (H × 𝟙) ≫ inr] ≫ α ≫ R) :
    P ≫ Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr] ≫ α) ≤
      Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) :=
  have e {X Y : Obj} (S : X ⟶ Y) : ([inl, (S × 𝟙) ≫ inr] : Obj.one + (X × D) ⟶ Obj.one + (Y × D)) =
      (Rel.Lang.foldF D).relator.map S := junc_inl_eq_liftRel _
  have hp' : α° ≫ ([inl, ((R° ⊓ H° ≫ H) × 𝟙) ≫ inr] ⊓ [inl, (H° × 𝟙) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (H × 𝟙) ≫ inr]) ≫ α ≤
      R° :=
    calc α° ≫ ([inl, ((R° ⊓ H° ≫ H) × 𝟙) ≫ inr] ⊓ [inl, (H° × 𝟙) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (H × 𝟙) ≫ inr]) ≫ α
      _ ≤ α° ≫ α ≫ R° := by rel_step [] hp
      _ ≤ R° := by rel_step [] hs
  have hp'' : α° ≫ ((Rel.Lang.foldF D).relator.map (R° ⊓ H° ≫ H) ⊓ (Rel.Lang.foldF D).relator.map H° ≫ T° ≫ P ≫ T ≫
      (Rel.Lang.foldF D).relator.map H) ≫ α ≤ R° := by rw [← e, ← e, ← e]; exact hp'
  have hc' : ((Q ⊔ 𝟙) ⊓ T° ≫ T) ≫ [inl, (H × 𝟙) ≫ inr] ≫ α ≤ [inl, (H × 𝟙) ≫ inr] ≫ α ≫ R :=
    le_trans (Core.Rel.comp_mono (le_of_eq_of_le (inf_sup_right Q 𝟙 (T° ≫ T)) (sup_le_sup_left inf_le_left _)) le_rfl)
      (le_of_eq_of_le (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (Q ⊓ T° ≫ T) 𝟙 ([inl, (H × 𝟙) ≫ inr] ≫ α))
        (sup_le hc (le_of_eq_of_le Relation.eq_comp
          (Core.Rel.comp_mono le_rfl (le_of_eq_of_le Relation.comp_eq.symm (Core.Rel.comp_mono le_rfl hR1))))))
  calc P ≫ Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (X × 𝟙) ≫ inr] ≫ α)
      ≤ P ≫ Core.Rel.mu (fun X => Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El)
          (Y := .of (Obj.one + (I × D)).El) T ≫ Core.PowerAllegory.est (C := Core.RelObj) Q ≫
            (Rel.Lang.foldF D).relator.map X ≫ α) :=
        Core.Rel.comp_mono le_rfl (Core.Rel.mu_mono fun X => by
          rw [← Relation.comp_assoc, lamEstDom T Q, e]
          exact le_of_le_of_eq (Core.Rel.comp_mono (Core.Rel.comp_mono inf_le_left le_rfl) le_rfl)
            (by rw [Relation.eq_comp, Relation.comp_assoc]; rfl))
    _ = P ≫ P ≫ Core.Rel.mu (fun X => Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El)
          (Y := .of (Obj.one + (I × D)).El) T ≫ Core.PowerAllegory.est (C := Core.RelObj) Q ≫
            (Rel.Lang.foldF D).relator.map X ≫ α) := by
        rel_step [] (Core.Allegory.corefl_comp_self (C := Core.RelObj) hP1)
    _ ≤ P ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El) (Y := .of E.El) H ≫
          Core.PowerAllegory.est (C := Core.RelObj) R :=
        Core.Rel.comp_mono le_rfl (Core.InitialAlgebra.greedy_context (R := (Rel.Lang.foldF D).relator) (T := T°) P hP1
          (e P ▸ hP) (e H ▸ hH) hR1 hR hp'' (e H ▸ hc'))
    _ ≤ dom (Λ H) ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El) (Y := .of E.El) H ≫
          Core.PowerAllegory.est (C := Core.RelObj) R := Core.Rel.comp_mono hHd le_rfl
    _ = Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) := (lamEstDom H R).symm

/-- **Theorem 10.1 in context** (B&dM p.255) at the cons base functor `F(X) = 1 + D × X`, as `greedySnocContext`:
    `Core.InitialAlgebra.greedy_context` at `(foldrF D).relator`, read through `lamEst`, on the inputs of a coreflexive
    `P` closed under unfolding (`P T ≤ P T F(P)`) on which `Λ(H)` has a set (`hHd`). `P = 𝟙` (`sectId`) is
    `greedyCons`' case. -/
@[rel law] theorem greedyConsContext (T : I ⟶ Obj.one + (D × I)) (Q : Obj.one + (D × I) ⟶ Obj.one + (D × I))
    (α : Obj.one + (D × E) ⟶ E) (H : I ⟶ E) (R : E ⟶ E) (P : I ⟶ I) (hP1 : P ≤ 𝟙)
    (hP : P ≫ T ≤ P ≫ T ≫ [inl, (𝟙 × P) ≫ inr]) (hHd : P ≤ dom (Λ H))
    (hH : T ≫ [inl, (𝟙 × H) ≫ inr] ≫ α = H) (hR1 : 𝟙 ≤ R) (hR : R ≫ R ≤ R)
    (hp : ([inl, (𝟙 × (R° ⊓ H° ≫ H)) ≫ inr] ⊓ [inl, (𝟙 × H°) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (𝟙 × H) ≫ inr]) ≫ α ≤
      α ≫ R°) (hs : α° ≫ α ≤ 𝟙)
    (hc : (Q ⊓ T° ≫ T) ≫ [inl, (𝟙 × H) ≫ inr] ≫ α ≤ [inl, (𝟙 × H) ≫ inr] ≫ α ≫ R) :
    P ≫ Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (𝟙 × X) ≫ inr] ≫ α) ≤
      Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) :=
  have e {X Y : Obj} (S : X ⟶ Y) : ([inl, (𝟙 × S) ≫ inr] : Obj.one + (D × X) ⟶ Obj.one + (D × Y)) =
      (Rel.Lang.foldrF D).relator.map S := junc_inl_eq_liftRel _
  have hp' : α° ≫ ([inl, (𝟙 × (R° ⊓ H° ≫ H)) ≫ inr] ⊓ [inl, (𝟙 × H°) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (𝟙 × H) ≫ inr]) ≫ α ≤
      R° :=
    calc α° ≫ ([inl, (𝟙 × (R° ⊓ H° ≫ H)) ≫ inr] ⊓ [inl, (𝟙 × H°) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (𝟙 × H) ≫ inr]) ≫ α
      _ ≤ α° ≫ α ≫ R° := by rel_step [] hp
      _ ≤ R° := by rel_step [] hs
  have hp'' : α° ≫ ((Rel.Lang.foldrF D).relator.map (R° ⊓ H° ≫ H) ⊓ (Rel.Lang.foldrF D).relator.map H° ≫ T° ≫ P ≫ T ≫
      (Rel.Lang.foldrF D).relator.map H) ≫ α ≤ R° := by rw [← e, ← e, ← e]; exact hp'
  have hc' : ((Q ⊔ 𝟙) ⊓ T° ≫ T) ≫ [inl, (𝟙 × H) ≫ inr] ≫ α ≤ [inl, (𝟙 × H) ≫ inr] ≫ α ≫ R :=
    le_trans (Core.Rel.comp_mono (le_of_eq_of_le (inf_sup_right Q 𝟙 (T° ≫ T)) (sup_le_sup_left inf_le_left _)) le_rfl)
      (le_of_eq_of_le (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (Q ⊓ T° ≫ T) 𝟙 ([inl, (𝟙 × H) ≫ inr] ≫ α))
        (sup_le hc (le_of_eq_of_le Relation.eq_comp
          (Core.Rel.comp_mono le_rfl (le_of_eq_of_le Relation.comp_eq.symm (Core.Rel.comp_mono le_rfl hR1))))))
  calc P ≫ Core.Rel.mu (fun X => Λ T ≫ ((elems ≫ «∋») ⊓ ((Q ⊔ 𝟙) / (elems ≫ «∋»))°) ≫ [inl, (𝟙 × X) ≫ inr] ≫ α)
      ≤ P ≫ Core.Rel.mu (fun X => Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El)
          (Y := .of (Obj.one + (D × I)).El) T ≫ Core.PowerAllegory.est (C := Core.RelObj) Q ≫
            (Rel.Lang.foldrF D).relator.map X ≫ α) :=
        Core.Rel.comp_mono le_rfl (Core.Rel.mu_mono fun X => by
          rw [← Relation.comp_assoc, lamEstDom T Q, e]
          exact le_of_le_of_eq (Core.Rel.comp_mono (Core.Rel.comp_mono inf_le_left le_rfl) le_rfl)
            (by rw [Relation.eq_comp, Relation.comp_assoc]; rfl))
    _ = P ≫ P ≫ Core.Rel.mu (fun X => Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El)
          (Y := .of (Obj.one + (D × I)).El) T ≫ Core.PowerAllegory.est (C := Core.RelObj) Q ≫
            (Rel.Lang.foldrF D).relator.map X ≫ α) := by
        rel_step [] (Core.Allegory.corefl_comp_self (C := Core.RelObj) hP1)
    _ ≤ P ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El) (Y := .of E.El) H ≫
          Core.PowerAllegory.est (C := Core.RelObj) R :=
        Core.Rel.comp_mono le_rfl (Core.InitialAlgebra.greedy_context (R := (Rel.Lang.foldrF D).relator) (T := T°) P hP1
          (e P ▸ hP) (e H ▸ hH) hR1 hR hp'' (e H ▸ hc'))
    _ ≤ dom (Λ H) ≫ Core.PowerAllegory.lam (C := Core.RelObj) (X := .of I.El) (Y := .of E.El) H ≫
          Core.PowerAllegory.est (C := Core.RelObj) R := Core.Rel.comp_mono hHd le_rfl
    _ = Λ H ≫ ((elems ≫ «∋») ⊓ ((R ⊔ 𝟙) / (elems ≫ «∋»))°) := (lamEstDom H R).symm

/-- The snoc base functor keeps identities, `F(𝟙) = 𝟙`: `[inl, (𝟙 × 𝟙) inr] = 𝟙 + 𝟙 = 𝟙` (`prodId`,
    `junc_inl_eq_liftRel`, `Sum.liftRel_eq`); the invariant `P = 𝟙` of `greedySnocContext` is closed by it. -/
@[rel law] theorem sectId {C A B : Obj} : ([inl, (𝟙 × 𝟙) ≫ inr] : C + (A × B) ⟶ C + (A × B)) = 𝟙 := by
  rw [prodId]
  refine (junc_inl_eq_liftRel _).trans (funext fun x => funext fun y => propext ⟨?_, ?_⟩)
  · rintro (⟨h⟩ | ⟨h⟩) <;> exact congrArg _ h
  · rintro rfl; cases x <;> constructor <;> rfl

/-- `⦇h⦈` is the fold of the initial algebra `listPlus` (B&dM §8.2): `foldUP` at its cancellation, with
    `[inl, (𝟙 × X) inr] = F(X)` (`junc_inl_eq_liftRel`). -/
@[rel law] theorem foldInitial {A B : Obj} (h : Obj.F A B ⟶ B) : ⦇h⦈ = (Rel.Lang.listPlus A).fold h :=
  (foldUP h _).2 (by
    rw [show ([inl, (𝟙 × (Rel.Lang.listPlus A).fold h) ≫ inr] : Obj.F A A.L⁺ ⟶ Obj.F A B) =
      (Rel.Lang.plusF A).relator.map ((Rel.Lang.listPlus A).fold h) from junc_inl_eq_liftRel _]
    exact (Rel.Lang.listPlus A).fold_cancel h) |>.symm

/-- `⦇e, f⦈ʳₚ` is the fold of the initial algebra `listParam` of `F(X) = P + A × X` (AOP §3.5 Thm 3.1): it solves
    `α X = F(X) [e, f]` (`fold_unique`), `([], p)` to `e(p)`, `(a :: xs, p)` to `f(a, X(xs, p))` (`foldRP_iff`). -/
@[rel law] theorem foldRPInitial {A P B : Obj} (e : P ⟶ B) (f : A × B ⟶ B) :
    ⦇e, f⦈ʳₚ = (Rel.Lang.listParam A P).fold [e, f] := by
  refine (Rel.Lang.listParam A P).fold_unique _ (funext fun s => funext fun b => propext ⟨?_, ?_⟩)
  · rintro ⟨x, hx, hb⟩
    obtain rfl : x = Rel.Lang.alphaParam s := hx
    rcases s with p | ⟨a, xs, p⟩
    · exact ⟨.inl p, Sum.LiftRel.inl rfl, Or.inl ⟨p, rfl, (foldRP_iff e f [] p b).1 hb⟩⟩
    · obtain ⟨c, hc, hf⟩ := (foldRP_iff e f (a :: xs) p b).1 hb
      exact ⟨.inr (a, c), Sum.LiftRel.inr ⟨rfl, (foldRP_iff e f xs p c).2 hc⟩, Or.inr ⟨(a, c), rfl, hf⟩⟩
  · rintro ⟨t, ht, hj⟩
    rcases s with p | ⟨a, xs, p⟩ <;> rcases t with p' | ⟨a', c⟩
    · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 ht
      rcases hj with ⟨y, hy, he⟩ | ⟨y, hy, -⟩
      · obtain rfl : p = y := Sum.inl_injective hy
        exact ⟨([], p), rfl, (foldRP_iff e f [] p b).2 he⟩
      · cases hy
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · obtain ⟨rfl, hc⟩ := Sum.liftRel_inr_inr.1 ht
      rcases hj with ⟨y, hy, -⟩ | ⟨y, hy, hf⟩
      · cases hy
      · obtain rfl : (a, c) = y := Sum.inr_injective hy
        exact ⟨(a :: xs, p), rfl, (foldRP_iff e f (a :: xs) p b).2 ⟨c, (foldRP_iff e f xs p c).1 hc, hf⟩⟩

open Core.PowerAllegory Core.DivisionAllegory in
/-- **Corollary 8.1** (companion 08-thinning p.85, B&dM p.195) at `F(A, X) = A + A × X` (`listPlus`), in program words:
    `⦇Λ(F(𝟙, ∋) S) thin(Q)⦈ est(T) ⊑ Λ⦇S⦈ est(T)` for `𝟙 ⊑ Q ⊑ T`, `Q`, `T` transitive, `F(Q) S ⊑ S Q`, `Λ⦇S⦈` entire.
    It is `Core.InitialAlgebra.thinning_est`: the fold into `Obj.P` (finite sets) is carried into Core's `Set` by the
    map `Λᶜ(elems ∋)` (`lam_eq`'s right factor) through lax fusion (`fold_comp_le`), `est` read by `lamEst` at both ends. -/
@[rel law] theorem lamThin {A B : Obj} (S : Obj.F A B ⟶ B) {Q T : B ⟶ B} (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQT : Q ≤ T)
    (hT : T ≫ T ≤ T) (hS : [inl, (𝟙 × Q) ≫ inr] ≫ S ≤ S ≫ Q) (hd : dom (Λ ⦇S⦈) = 𝟙) :
    ⦇Λ ([inl, (𝟙 × (elems ≫ «∋»)) ≫ inr] ≫ S) ≫ thin (C := Core.RelObj) (X := .of B.El) (Y := .of B.P.El) (elems ≫ «∋») Q⦈ ≫ ((elems ≫ «∋») ⊓ ((T ⊔ 𝟙) / (elems ≫ «∋»))°) ≤
      Λ ⦇S⦈ ≫ ((elems ≫ «∋») ⊓ ((T ⊔ 𝟙) / (elems ≫ «∋»))°) :=
  have F {X Y : Obj} (U : X ⟶ Y) : ([inl, (𝟙 × U) ≫ inr] : Obj.F A X ⟶ Obj.F A Y) = (Rel.Lang.plusF A).relator.map U :=
    junc_inl_eq_liftRel _
  have h1 : Λ (elems ≫ «∋» : B.P ⟶ B) = 𝟙 := (lamFusion «∋» elemsEntire elemsSimple).trans elemsSetify
  have he : (elems ≫ «∋») ⊓ ((T ⊔ 𝟙) / (elems ≫ «∋»))° = lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋») ≫ est (C := Core.RelObj) T := by
    have := lamEst (elems ≫ «∋» : B.P ⟶ B) T (by rw [h1]; exact domId)
    rwa [h1, Relation.eq_comp] at this
  have hl {X : Obj} (R : X ⟶ B) : Λ R ≫ lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋») ≤ lam (C := Core.RelObj) (X := .of X.El) (Y := .of B.El) R := by
    rw [lam_eq, Relation.comp_assoc]
    exact le_of_le_of_eq (Core.Rel.comp_mono le_rfl (lam_simple (C := Core.RelObj) _)) Relation.comp_eq
  have ht : thin (C := Core.RelObj) (X := .of B.El) (Y := .of B.P.El) (elems ≫ «∋») Q ≫ lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋») ≤ lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋») ≫ thin (C := Core.RelObj) (mem (C := Core.RelObj) (.of B.El)) Q := fun p s ⟨p', hth, hj⟩ => ⟨_, rfl, hj ▸ hth⟩
  have hF : (Rel.Lang.plusF A).relator.map (elems ≫ «∋» : B.P ⟶ B) =
      (Rel.Lang.plusF A).relator.map (lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋»)) ≫ (Rel.Lang.plusF A).relator.map (mem (C := Core.RelObj) (.of B.El)) :=
    (congrArg (Rel.Lang.plusF A).relator.map (Λ_eps_eq (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋»)).symm).trans
      ((Rel.Lang.plusF A).relator.map_comp _ _).symm
  have hm := comp_Λ_of_map (C := Core.RelObj) (Core.Relator.map_entire (Rel.Lang.plusF A).relator (lam_entire (C := Core.RelObj) (elems ≫ «∋» : B.P ⟶ B)))
    (Core.Relator.map_simple (Rel.Lang.plusF A).relator (lam_simple (C := Core.RelObj) (elems ≫ «∋» : B.P ⟶ B))) ((Rel.Lang.plusF A).relator.map (mem (C := Core.RelObj) (.of B.El)) ≫ S)
  have e : lam (C := Core.RelObj) ([inl, (𝟙 × (elems ≫ «∋»)) ≫ inr] ≫ S) =
      (Rel.Lang.plusF A).relator.map (lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋»)) ≫ lam (C := Core.RelObj) ((Rel.Lang.plusF A).relator.map (mem (C := Core.RelObj) (.of B.El)) ≫ S) := by
    rw [F, hF]; exact (congrArg (lam (C := Core.RelObj)) (Relation.comp_assoc ..)).trans hm.symm
  have hb : (Λ ([inl, (𝟙 × (elems ≫ «∋»)) ≫ inr] ≫ S) ≫ thin (C := Core.RelObj) (X := .of B.El) (Y := .of B.P.El) (elems ≫ «∋») Q) ≫ lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋») ≤
      (Rel.Lang.plusF A).relator.map (lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋»)) ≫ lam (C := Core.RelObj) ((Rel.Lang.plusF A).relator.map (mem (C := Core.RelObj) (.of B.El)) ≫ S) ≫ thin (C := Core.RelObj) (mem (C := Core.RelObj) (.of B.El)) Q :=
    (le_of_eq (Relation.comp_assoc ..)).trans <| (Core.Rel.comp_mono le_rfl ht).trans <|
      (le_of_eq (Relation.comp_assoc ..).symm).trans <| (Core.Rel.comp_mono (hl _) le_rfl).trans <|
        le_of_eq ((congrArg (· ≫ thin (C := Core.RelObj) (mem (C := Core.RelObj) (.of B.El)) Q) e).trans (Relation.comp_assoc ..))
  have e1 : ⦇Λ ([inl, (𝟙 × (elems ≫ «∋»)) ≫ inr] ≫ S) ≫ thin (C := Core.RelObj) (X := .of B.El) (Y := .of B.P.El) (elems ≫ «∋») Q⦈ ≫ ((elems ≫ «∋») ⊓ ((T ⊔ 𝟙) / (elems ≫ «∋»))°) =
      ((Rel.Lang.listPlus A).fold (Λ ([inl, (𝟙 × (elems ≫ «∋»)) ≫ inr] ≫ S) ≫ thin (C := Core.RelObj) (X := .of B.El) (Y := .of B.P.El) (elems ≫ «∋») Q) ≫ lam (C := Core.RelObj) (X := .of B.P.El) (Y := .of B.El) (elems ≫ «∋»)) ≫ est (C := Core.RelObj) T := by
    rw [he, foldInitial, Relation.comp_assoc]; rfl
  le_of_eq_of_le e1 <| (Core.Rel.comp_mono (Core.InitialAlgebra.fold_comp_le (Rel.Lang.listPlus A) _ _ _ hb) le_rfl).trans <|
    (Core.InitialAlgebra.thinning_est (Rel.Lang.listPlus A) S hQ1 hQ hQT hT (F Q ▸ hS)).trans <|
      le_of_eq (by rw [← foldInitial]; exact (lamEst _ T hd).symm)

end Rel.Prog
