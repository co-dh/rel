module

public import Rel.Lang.Den
public import Rel.Lang.PreludeRows
public import Rel.Core.Initial
public import Rel.Lang.Laws.Relator

public section

namespace Rel.Lang
open Rel.Kernel Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc
open Rel.Core (hyloStep)

/-! ### `foldStep = [nil, snoc]° F(X) [⊤ ran(e), S]` and its `ʳ` twin, so `foldUP` `foldrUP` are Theorem 6.3 (a) -/

/-- `F(X) = 1 + X × E`, the shape of `[nil, snoc]`. -/
abbrev foldF (E : Obj) : PF Obj true := .sum .one (.prod (.X 0) (.const E) rfl) rfl

/-- `F(X) = 1 + E × X`, the shape of `[nil, cons]`. -/
abbrev foldrF (E : Obj) : PF Obj true := .sum .one (.prod (.const E) (.X 0) rfl) rfl

/-- `[nil, snoc]°`: an array to `inl ()` when empty, to `inr (xs, x)` when it is `xs ++ [x]`. -/
abbrev foldC (E : Obj) : _root_.Rel (List E.El) ((foldF E).El (List E.El)) :=
  (Core.Rel.junc (graph fun _ : Unit => ([] : List E.El)) (graph fun p : List E.El × E.El => p.1 ++ [p.2]))°

/-- `[nil, cons]°`. -/
abbrev foldrC (E : Obj) : _root_.Rel (List E.El) ((foldrF E).El (List E.El)) :=
  (Core.Rel.junc (graph fun _ : Unit => ([] : List E.El)) (graph fun p : E.El × List E.El => p.1 :: p.2))°

/-- `[⊤ ran(e), S]`: the empty array's value is the range of `e`, a step is `S`. -/
abbrev foldH {E V : Obj} (Te : _root_.Rel V.El V.El) (TS : _root_.Rel (V.El × E.El) V.El) :
    _root_.Rel ((foldF E).El V.El) V.El :=
  Core.Rel.junc (Top.top ≫ (𝟙 _ ⊓ Te° ≫ Top.top)) TS

abbrev foldrH {E V : Obj} (Te : _root_.Rel V.El V.El) (TS : _root_.Rel (E.El × V.El) V.El) :
    _root_.Rel ((foldrF E).El V.El) V.El :=
  Core.Rel.junc (Top.top ≫ (𝟙 _ ⊓ Te° ≫ Top.top)) TS

theorem foldStep_eq {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) :
    foldStep Te TS = hyloStep (foldF E).relator.toMonoRelator (foldC E) (foldH Te TS) := by
  funext X xs w
  refine propext ?_
  simp only [foldStep, hyloStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, Core.Rel.inter_apply,
    flip, Function.flip_def, Core.Rel.graph, Core.Rel.rprodMap]
  have hm : ∀ Y : _root_.Rel E.arr.El V.El, (foldF E).relator.map Y = Sum.LiftRel (𝟙 Unit) (rprodMap Y (𝟙 E.El)) :=
    fun _ => rfl
  simp only [hm]
  constructor
  · rintro (⟨_, ⟨rfl, h0⟩, w', -, hw, b1, hb1, -⟩ | ⟨b, hxs, b1, hb1, hS⟩)
    · exact ⟨.inl (), junc_inl.2 h0.symm, .inl (), Sum.liftRel_inl_inl.2 rfl, junc_inl.2 ⟨w', trivial, hw, b1, hb1, trivial⟩⟩
    · exact ⟨.inr b, junc_inr.2 hxs, .inr b1, Sum.liftRel_inr_inr.2 hb1, junc_inr.2 hS⟩
  · rintro ⟨s, hs, t, ht, hh⟩
    rcases s with u | b <;> rcases t with v | b1
    · obtain ⟨w', -, hw, b1, hb1, -⟩ := junc_inl.1 hh
      exact Or.inl ⟨xs, ⟨rfl, (junc_inl.1 hs).symm⟩, w', trivial, hw, b1, hb1, trivial⟩
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · have h2 := (Sum.liftRel_inr_inr (r := 𝟙 Unit) (s := rprodMap X (𝟙 E.El))).1 ht
      have h1 := junc_inr.1 hs
      have h3 := junc_inr.1 hh
      exact Or.inr ⟨b, h1, b1, h2, h3⟩

theorem foldrStep_eq {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) :
    foldrStep Te TS = hyloStep (foldrF E).relator.toMonoRelator (foldrC E) (foldrH Te TS) := by
  funext X xs w
  refine propext ?_
  simp only [foldrStep, hyloStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, Core.Rel.inter_apply,
    flip, Function.flip_def, Core.Rel.graph, Core.Rel.rprodMap]
  have hm : ∀ Y : _root_.Rel E.arr.El V.El, (foldrF E).relator.map Y = Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 E.El) Y) :=
    fun _ => rfl
  simp only [hm]
  constructor
  · rintro (⟨_, ⟨rfl, h0⟩, w', -, hw, b1, hb1, -⟩ | ⟨b, hxs, b1, hb1, hS⟩)
    · exact ⟨.inl (), junc_inl.2 h0.symm, .inl (), Sum.liftRel_inl_inl.2 rfl, junc_inl.2 ⟨w', trivial, hw, b1, hb1, trivial⟩⟩
    · exact ⟨.inr b, junc_inr.2 hxs, .inr b1, Sum.liftRel_inr_inr.2 hb1, junc_inr.2 hS⟩
  · rintro ⟨s, hs, t, ht, hh⟩
    rcases s with u | b <;> rcases t with v | b1
    · obtain ⟨w', -, hw, b1, hb1, -⟩ := junc_inl.1 hh
      exact Or.inl ⟨xs, ⟨rfl, (junc_inl.1 hs).symm⟩, w', trivial, hw, b1, hb1, trivial⟩
    · exact (Sum.not_liftRel_inl_inr ht).elim
    · exact (Sum.not_liftRel_inr_inl ht).elim
    · have h2 := (Sum.liftRel_inr_inr (r := 𝟙 Unit) (s := rprodMap (𝟙 E.El) X)).1 ht
      have h1 := junc_inr.1 hs
      have h3 := junc_inr.1 hh
      exact Or.inr ⟨b, h1, b1, h2, h3⟩

/-- `c ∋ᶠ` of the left fold: below `xs ++ [x]` is `xs`, so it is well-founded by length. -/
theorem foldWf (E : Obj) (xs : List E.El) :
    Acc (fun x a => ∃ s, foldC E a s ∧ (foldF E).mem (List E.El) s x) xs := by
  induction h : xs.length using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    refine Acc.intro xs fun y ⟨s, hs, hy⟩ => ?_
    rcases s with u | ⟨ys, x⟩
    · exact (junc_inl.1 hy).elim
    · have h1 := junc_inr.1 hs
      have hxs : xs = (show List E.El from ys) ++ [(show E.El from x)] := h1
      rcases junc_inr.1 hy with ⟨c, hc, hcy⟩ | ⟨c, hc, hz⟩
      · obtain rfl : c = ys := hc
        obtain rfl : c = y := hcy
        exact ih c.length (by rw [← h, hxs, List.length_append]; exact Nat.lt_succ_self _) c rfl
      · exact hz.elim

/-- `c ∋ᶠ` of the right fold: below `x :: xs` is `xs`. -/
theorem foldrWf (E : Obj) (xs : List E.El) :
    Acc (fun x a => ∃ s, foldrC E a s ∧ (foldrF E).mem (List E.El) s x) xs := by
  induction h : xs.length using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    refine Acc.intro xs fun y ⟨s, hs, hy⟩ => ?_
    rcases s with u | ⟨x, ys⟩
    · exact (junc_inl.1 hy).elim
    · have h1 := junc_inr.1 hs
      have hxs : xs = (show E.El from x) :: (show List E.El from ys) := h1
      rcases junc_inr.1 hy with ⟨c, hc, hz⟩ | ⟨c, hc, hcy⟩
      · exact hz.elim
      · obtain rfl : c = ys := hc
        obtain rfl : c = y := hcy
        exact ih c.length (by rw [← h, hxs]; exact Nat.lt_succ_self _) c rfl

/-- `[nil, snoc]`, the initial algebra of `F(X) = 1 + X × E` on arrays (B&dM 6.1): a bijection, with `foldWf`. -/
def listSnoc (E : Obj) : Core.InitialAlgebra (foldF E).relator.toMonoRelator (List E.El) :=
  .ofWf (Sum.elim (fun _ => []) (fun p => p.1 ++ [p.2]) : Unit ⊕ (List E.El × E.El) → List E.El)
    (Core.Rel.graph_comp_recip_of_injective (α := Unit ⊕ (List E.El × E.El)) fun s t h => by
      rcases s with ⟨⟩ | ⟨xs, x⟩ <;> rcases t with ⟨⟩ | ⟨ys, y⟩ <;> simp_all)
    (Core.Rel.recip_comp_graph_of_surjective (α := Unit ⊕ (List E.El × E.El)) fun l => by
      rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
      exacts [⟨.inl (), rfl⟩, ⟨.inr (L, b), by simp⟩])
    (foldF E).membership
    fun a => by
      show Acc (fun x a => ∃ s, (graph (α := Unit ⊕ (List E.El × E.El)) (Sum.elim (fun _ => []) fun p => p.1 ++ [p.2]))° a s ∧
        (foldF E).mem (List E.El) s x) a
      rw [← Core.Rel.junc_graph]
      exact foldWf E a

/-- `cpL` of `F(X) = 1 + X × E` (B&dM §8.3, Ex 8.19): `inl` is `[inl]`, `inr (xs, e)` pairs each element of `xs` with
    `e`, so (8.11) holds of the specification `Sorting` and `listSnoc` meets Theorem 8.2's `ListCp`. -/
def listSnocCp (E : Obj) : Core.ListCp (foldF E).relator Core.Sorting.spec where
  cpL := Core.Rel.graph (Sum.elim (fun u => [Sum.inl u]) fun p => p.1.map fun a => Sum.inr (a, p.2))
  sort_cpL le := by
    rintro (u | ⟨s, e⟩) m ⟨t, h, rfl⟩ <;>
      simp only [PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at h ⊢
    · rcases t with u' | _
      · refine ⟨_, rfl, Set.ext fun w => ?_, List.pairwise_singleton _ _⟩
        rcases w with ⟨⟩ | _
        · exact ⟨fun _ => Sum.LiftRel.inl rfl, fun _ => List.mem_singleton.2 rfl⟩
        · exact ⟨fun h' => absurd (List.mem_singleton.1 h') Sum.inr_ne_inl, fun h' => (Sum.not_liftRel_inl_inr h').elim⟩
      · exact (Sum.not_liftRel_inl_inr h).elim
    · rcases t with _ | ⟨l, e'⟩
      · exact (Sum.not_liftRel_inr_inl h).elim
      · obtain ⟨⟨hs, hp⟩, he⟩ := Sum.liftRel_inr_inr.1 h
        obtain rfl : e = e' := he
        subst hs
        refine ⟨_, rfl, Set.ext fun w => ?_, List.pairwise_map.2 (hp.imp fun h => Sum.LiftRel.inr ⟨h, rfl⟩)⟩
        rcases w with _ | ⟨a, e''⟩
        · exact ⟨fun h' => by obtain ⟨_, _, h'⟩ := List.mem_map.1 h'; exact (Sum.inr_ne_inl h').elim, fun h' => (Sum.not_liftRel_inr_inl h').elim⟩
        · refine ⟨fun h' => ?_, fun h' => ?_⟩
          · obtain ⟨b, hb, h'⟩ := List.mem_map.1 h'
            cases h'
            exact Sum.LiftRel.inr ⟨hb, rfl⟩
          · obtain ⟨ha, rfl⟩ := Sum.liftRel_inr_inr.1 h'
            exact List.mem_map.2 ⟨a, ha, rfl⟩

/-- **inl-cpL** (A8_3, companion (8.4.2a) step 10, p.96): `inl cpL = inl τ`, the base shape's one candidate: both
    sides are graphs, composed by `graph_comp`. -/
theorem inl_cpL (E : Obj) {A : Type} :
    (Core.Rel.inl : _root_.Rel Unit (Unit ⊕ (List A × E.El))) ≫ (listSnocCp E).cpL =
      Core.Rel.inl ≫ Core.Rel.graph fun x => [x] :=
  calc ((Core.Rel.inl : _root_.Rel Unit (Unit ⊕ (List A × E.El))) ≫ (listSnocCp E).cpL :
        _root_.Rel Unit (List (Unit ⊕ (A × E.El))))
      = Core.Rel.graph fun u : Unit => [(Sum.inl u : Unit ⊕ (A × E.El))] := Core.Rel.graph_comp _ _
    _ = (Core.Rel.inl : _root_.Rel Unit (Unit ⊕ (A × E.El))) ≫ Core.Rel.graph fun x => [x] :=
        (Core.Rel.graph_comp Sum.inl fun x : Unit ⊕ (A × E.El) => [x]).symm

/-- **inr-cpL** (A8_3, companion (8.4.2a) step 13, p.96): `inr cpL = cpr list(inr)`, each kept list's elements paired
    with the item: `graph_comp`, `map` of a composite, `graph_comp` back, and `list(graph inr) = graph (map inr)`. -/
theorem inr_cpL (E : Obj) {A : Type} :
    (Core.Rel.inr : _root_.Rel (List A × E.El) (Unit ⊕ (List A × E.El))) ≫ (listSnocCp E).cpL =
      Core.Rel.graph (fun p : List A × E.El => p.1.map fun a => (a, p.2)) ≫ List.Forall₂ (Core.Rel.graph Sum.inr) :=
  calc ((Core.Rel.inr : _root_.Rel (List A × E.El) (Unit ⊕ (List A × E.El))) ≫ (listSnocCp E).cpL :
        _root_.Rel (List A × E.El) (List (Unit ⊕ (A × E.El))))
      = Core.Rel.graph fun p : List A × E.El => p.1.map fun a => (Sum.inr (a, p.2) : Unit ⊕ (A × E.El)) :=
        Core.Rel.graph_comp _ _
    _ = Core.Rel.graph fun p : List A × E.El =>
          (p.1.map fun a => (a, p.2)).map (Sum.inr : A × E.El → Unit ⊕ (A × E.El)) :=
        congrArg Core.Rel.graph (funext fun p => (List.map_map (g := Sum.inr) (f := fun a => (a, p.2)) (l := p.1)).symm)
    _ = Core.Rel.graph (fun p : List A × E.El => p.1.map fun a => (a, p.2)) ≫
          Core.Rel.graph (List.map (Sum.inr : A × E.El → Unit ⊕ (A × E.El))) :=
        (Core.Rel.graph_comp _ _).symm
    _ = Core.Rel.graph (fun p : List A × E.El => p.1.map fun a => (a, p.2)) ≫
          List.Forall₂ (Core.Rel.graph (Sum.inr : A × E.El → Unit ⊕ (A × E.El))) :=
        congrArg _ (forall₂_graph _).symm

/-- `[nil, cons]`, the initial algebra of `F(X) = 1 + E × X` on arrays, with `foldrWf`. -/
def listCons (E : Obj) : Core.InitialAlgebra (foldrF E).relator.toMonoRelator (List E.El) :=
  .ofWf (Sum.elim (fun _ => []) (fun p => p.1 :: p.2) : Unit ⊕ (E.El × List E.El) → List E.El)
    (Core.Rel.graph_comp_recip_of_injective (α := Unit ⊕ (E.El × List E.El)) fun s t h => by
      rcases s with ⟨⟩ | ⟨x, xs⟩ <;> rcases t with ⟨⟩ | ⟨y, ys⟩ <;> simp_all)
    (Core.Rel.recip_comp_graph_of_surjective (α := Unit ⊕ (E.El × List E.El)) fun l => by
      rcases l with _ | ⟨b, L⟩
      exacts [⟨.inl (), rfl⟩, ⟨.inr (b, L), rfl⟩])
    (foldrF E).membership
    fun a => by
      show Acc (fun x a => ∃ s, (graph (α := Unit ⊕ (E.El × List E.El)) (Sum.elim (fun _ => []) fun p => p.1 :: p.2))° a s ∧
        (foldrF E).mem (List E.El) s x) a
      rw [← Core.Rel.junc_graph]
      exact foldrWf E a

/-- B&dM (5.12), the fold's universal property on arrays: `foldStep` has the one fixed point `foldDen`. It is Theorem 6.3 (a)
    (`thm63_unique`) at `F(X) = 1 + X × E`, `c = [nil, snoc]°`, well-founded by length. -/
theorem foldUP {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V))
    (X : _root_.Rel (Obj.El (.arr E)) (Obj.El V)) : X = foldStep Te TS X ↔ X = foldDen Te TS := by
  show X = foldStep Te TS X ↔ X = mu (foldStep Te TS)
  rw [foldStep_eq]
  exact ⟨fun hX => Rel.Core.thm63_unique (foldF E).membership _ (Rel.Core.inductive_of_acc (foldWf E)) hX
    (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm, fun e => e ▸ (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm⟩

/-- Universal property of `fold(e, S)` over `[nil, cons]`: `foldrStep` has the one fixed point `foldrDen`. -/
theorem foldrUP {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V))
    (X : _root_.Rel (Obj.El (.arr E)) (Obj.El V)) : X = foldrStep Te TS X ↔ X = foldrDen Te TS := by
  show X = foldrStep Te TS X ↔ X = mu (foldrStep Te TS)
  rw [foldrStep_eq]
  exact ⟨fun hX => Rel.Core.thm63_unique (foldrF E).membership _ (Rel.Core.inductive_of_acc (foldrWf E)) hX
    (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm, fun e => e ▸ (Rel.Core.Rel.mu_fix (Rel.Core.hyloStep_mono _ _ _)).symm⟩

/-- `⦇e,S⦈ = hylo([nil,snoc]°, [⊤ ran(e), S])`: the fold is the least fixed point of `c F(X) h`. -/
theorem fold_eq_hylo {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) :
    foldDen Te TS = mu (hyloStep (foldF E).relator.toMonoRelator (foldC E) (foldH Te TS)) := by
  show mu (foldStep Te TS) = _
  rw [foldStep_eq]

/-- `⦇e,S⦈` is the fold of the initial algebra `listSnoc` at `[⊤ ran(e), S]`: `fold_eq_hylo`, then `[nil, snoc] = α`. -/
theorem foldDen_eq_fold {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) :
    foldDen Te TS = (listSnoc E).fold (foldH Te TS) :=
  (fold_eq_hylo Te TS).trans
    (congrArg (fun c => mu (hyloStep (foldF E).relator.toMonoRelator c° (foldH Te TS))) (Core.Rel.junc_graph _ _))

/-- `⦇e,S⦈ʳ = hylo([nil,cons]°, [⊤ ran(e), S])`. -/
theorem foldr_eq_hylo {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) :
    foldrDen Te TS = mu (hyloStep (foldrF E).relator.toMonoRelator (foldrC E) (foldrH Te TS)) := by
  show mu (foldrStep Te TS) = _
  rw [foldrStep_eq]

/-- `⦇e,S⦈ʳ` is the fold of the initial algebra `listCons` at `[⊤ ran(e), S]`: `foldr_eq_hylo`, then `[nil, cons] = α`. -/
theorem foldrDen_eq_fold {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) :
    foldrDen Te TS = (listCons E).fold (foldrH Te TS) :=
  (foldr_eq_hylo Te TS).trans
    (congrArg (fun c => mu (hyloStep (foldrF E).relator.toMonoRelator c° (foldrH Te TS))) (Core.Rel.junc_graph _ _))

/-- `nil` closed over the singleton source universe, as built before taking its converse. -/
abbrev Tm.closedNil (E : Obj) : Tm .one (.arr E) :=
  .comp (.uni (Gen.oneV false 1).1) .nil

/-- The singleton source universe supplies the unit value of `nil`. -/
theorem Tm.closedNil_den (E : Obj) (ρ : Val) :
    (Tm.closedNil E).den ρ = nilDen (A := .one) (B := E) := by
  funext u xs
  apply propext
  simp only [Tm.nil, Tm.den, Prim.den_nilRow, nilDen, flip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨(), ⟨⟨0, by simp⟩, trivial, rfl⟩, h⟩

theorem foldSeed_den {E V : Obj} (ρ : Val) (e : Tm .one V) :
    (Tm.comp (Tm.closedNil E).conv e).den ρ =
      corefl (Eq ([] : List E.El)) ≫ Top.top ≫ (𝟙 _ ⊓ ((Tm.ran e).den ρ)° ≫ Top.top) := by
  change ((Tm.closedNil E).den ρ)° ≫ e.den ρ = _
  rw [Tm.closedNil_den, Tm.ran_den]
  funext xs w
  apply propext
  constructor
  · rintro ⟨u, rfl, h⟩
    exact ⟨[], ⟨rfl, rfl⟩, w, trivial, rfl, w, ⟨rfl, u, h, h⟩, trivial⟩
  · rintro ⟨_, ⟨rfl, rfl⟩, _, _, rfl, _, ⟨rfl, u, hu, _⟩, _⟩
    exact ⟨u, rfl, hu⟩

theorem pairComp_den {A B C D : Obj} (ρ : Val) (R : Tm A C) (S : Tm B D) :
    (Tm.pair (.comp .outl R) (.comp .outr S)).den ρ = rprodMap (R.den ρ) (S.den ρ) := by
  funext p q
  simp [Tm.den, rpair, rprodMap, graph]

/-- The denotation of the prelude's left fold equation is the fixed-point premise of `foldUP`. -/
theorem Tm.foldUP_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod V E) V} {X : Tm (.arr E) V}
    (ρ : Val)
    (h : X.den ρ = (Tm.join (.comp (Tm.closedNil E).conv e)
      (.comp (.comp (.prim (rowOf "unsnoc")) (.pair (.comp .outl X) (.comp .outr .id))) S)).den ρ) :
    X.den ρ = (Tm.fold (Tm.ran e) S).den ρ := by
  refine (foldUP (E := E) (V := V) ((Tm.ran e).den ρ) (S.den ρ) (X.den ρ)).1 ?_
  simpa only [foldStep, ↓foldSeed_den, ↓pairComp_den, Tm.den, Prim.den_unsnoc, Relation.comp_assoc] using h

/-- The denotation of the prelude's right fold equation is the fixed-point premise of `foldrUP`. -/
theorem Tm.foldrUP_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} {X : Tm (.arr E) V}
    (ρ : Val)
    (h : X.den ρ = (Tm.join (.comp (Tm.closedNil E).conv e)
      (.comp (.comp (.prim (rowOf "uncons")) (.pair (.comp .outl .id) (.comp .outr X))) S)).den ρ) :
    X.den ρ = (Tm.foldr (Tm.ran e) S).den ρ := by
  refine (foldrUP (E := E) (V := V) ((Tm.ran e).den ρ) (S.den ρ) (X.den ρ)).1 ?_
  simpa only [foldrStep, ↓foldSeed_den, ↓pairComp_den, Tm.den, Prim.den_uncons, Relation.comp_assoc] using h

/-! ### `fold1(w,S)` on plain relations: every `fold1` law is proved here once; the `Tm` laws and rows cite it -/

/-- The step of `fold1(w,S)`: `((𝟙×inl°) π₁ w ∪ (𝟙×inr°) S) inr`, on `α × (1+β)`. -/
def fold1StepDen {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) :
    _root_.Rel (Obj.prod A (.sum .one B)).El (Obj.sum .one B).El :=
  (rpair (graph Prod.fst) (graph Prod.snd ≫ Core.Rel.inl°) ≫ graph Prod.fst ≫ w ⊔
    rpair (graph Prod.fst) (graph Prod.snd ≫ Core.Rel.inr°) ≫ S) ≫ Core.Rel.inr

/-- `fold1(w,S) = ⦇[inl, step]⦈ʳ inr°`, the prelude's `fold1` (`Rel.Prog.fold1Row` equates it with the prelude's `snoc° ⦇w, S⦈ʳₚ`). -/
def fold1Den {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) :
    _root_.Rel (List A.El) B.El :=
  foldrDen (𝟙 _ ⊓ (Core.Rel.inl : _root_.Rel Unit (Unit ⊕ B.El))° ≫ Core.Rel.inl) (fold1StepDen w S) ≫ Core.Rel.inr°

theorem fold1StepDen_iff {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) (a : A.El)
    (u v : Unit ⊕ B.El) : fold1StepDen w S (a, u) v ↔ ∃ b, v = Sum.inr b ∧
      ((∃ x, u = Sum.inl x) ∧ w a b ∨ ∃ c, u = Sum.inr c ∧ S (a, c) b) := by
  simp only [fold1StepDen, Relation.Comp, Pi.sup_apply, sup_Prop_eq, Core.Rel.rpair, Core.Rel.graph,
    Function.flip_def]
  simp [Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Prod.exists]
  exact exists_congr fun b => and_comm

/-- The fold lands in `inl` exactly on the empty list. -/
theorem fold1Den_inl {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) (ys : List A.El)
    (x : Unit) :
    foldrDen (𝟙 _ ⊓ (Core.Rel.inl : _root_.Rel Unit (Unit ⊕ B.El))° ≫ Core.Rel.inl) (fold1StepDen w S) ys (Sum.inl x) ↔
      ys = [] := by
  cases ys with
  | nil => exact ⟨fun _ => rfl, fun _ => (foldrDen_empty _ _ _).2 ⟨Sum.inl x, rfl, x, rfl, rfl⟩⟩
  | cons a ys =>
    refine ⟨fun h => ?_, fun h => nomatch h⟩
    obtain ⟨u, -, hs⟩ := (foldrDen_cons _ _ _ _ _).1 h
    obtain ⟨b, hb, -⟩ := (fold1StepDen_iff w S a u _).1 hs
    cases hb

theorem fold1Den_nil {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) (b : B.El) :
    ¬ fold1Den w S [] b := by
  rintro ⟨v, hv, hb⟩
  obtain ⟨_, _, t, _, ht⟩ := (foldrDen_empty _ _ _).1 hv
  exact Sum.inl_ne_inr (ht.symm.trans hb)

theorem fold1Den_cons {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) (a : A.El)
    (ys : List A.El) (b : B.El) :
    fold1Den w S (a :: ys) b ↔ (ys = [] ∧ w a b) ∨ ∃ c, fold1Den w S ys c ∧ S (a, c) b := by
  constructor
  · rintro ⟨_, hF, rfl⟩
    obtain ⟨u, hu, hs⟩ := (foldrDen_cons _ _ _ _ _).1 hF
    obtain ⟨b', hb', (⟨⟨x, rfl⟩, hw⟩ | ⟨c, rfl, hS⟩)⟩ := (fold1StepDen_iff w S a u _).1 hs
    · obtain rfl := Sum.inr.inj hb'
      exact Or.inl ⟨(fold1Den_inl w S ys x).1 hu, hw⟩
    · obtain rfl := Sum.inr.inj hb'
      exact Or.inr ⟨c, ⟨_, hu, rfl⟩, hS⟩
  · rintro (⟨rfl, hw⟩ | ⟨c, ⟨_, hc, rfl⟩, hS⟩)
    · exact ⟨_, (foldrDen_cons _ _ _ _ _).2 ⟨Sum.inl (), (fold1Den_inl w S [] ()).2 rfl,
        (fold1StepDen_iff w S a _ _).2 ⟨b, rfl, Or.inl ⟨⟨(), rfl⟩, hw⟩⟩⟩, rfl⟩
    · exact ⟨_, (foldrDen_cons _ _ _ _ _).2 ⟨Sum.inr c, hc,
        (fold1StepDen_iff w S a _ _).2 ⟨b, rfl, Or.inr ⟨c, rfl, hS⟩⟩⟩, rfl⟩

/-- `τ fold1(w,S) = w`: the singleton `[a]` has no tail to recurse on. -/
theorem fold1Den_tau {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) :
    graph (fun a : A.El => [a]) ≫ fold1Den w S = w := by
  refine Core.Rel.ext fun a b => ⟨?_, fun hw => ⟨[a], rfl, (fold1Den_cons w S a [] b).2 (Or.inl ⟨rfl, hw⟩)⟩⟩
  rintro ⟨_, rfl, h⟩
  rcases (fold1Den_cons w S a [] b).1 h with ⟨-, hw⟩ | ⟨c, hc, -⟩
  · exact hw
  · exact absurd hc (fold1Den_nil w S c)

/-- `fold1(w,S)` is the one `X` with `X(xs) = w` on `[a]` and `(𝟙×X) S` on `a :: ys`: induction on the list. -/
theorem fold1Den_unique {A B : Obj} {w : _root_.Rel A.El B.El} {S : _root_.Rel (A.El × B.El) B.El}
    {X : _root_.Rel (List A.El) B.El}
    (hp : ∀ xs b, X xs b ↔ (∃ a, xs = [a] ∧ w a b) ∨ ∃ a ys c, xs = a :: ys ∧ X ys c ∧ S (a, c) b) :
    X = fold1Den w S := by
  refine funext fun (xs : List A.El) => funext fun b => propext ?_
  induction xs generalizing b with
  | nil =>
    refine ⟨fun hx => ?_, fun hF => absurd hF (fold1Den_nil w S b)⟩
    rcases (hp [] b).1 hx with ⟨a, ha, -⟩ | ⟨a, ys, c, ha, -⟩ <;> cases ha
  | cons a ys ih =>
    rw [hp, fold1Den_cons]
    constructor
    · rintro (⟨a', hxs, hw⟩ | ⟨a', ys', c, hxs, hX, hS⟩)
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
        exact Or.inl ⟨rfl, hw⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
        exact Or.inr ⟨c, (ih c).1 hX, hS⟩
    · rintro (⟨rfl, hw⟩ | ⟨c, hF, hS⟩)
      · exact Or.inl ⟨a, rfl, hw⟩
      · exact Or.inr ⟨a, ys, c, rfl, (ih c).2 hF, hS⟩

/-- `fold1(w,S)` is the one solution of `X = τ° w ∪ cons° (𝟙×X) S` (the form of `foldrUP`). -/
theorem fold1Den_UP {A B : Obj} {w : _root_.Rel A.El B.El} {S : _root_.Rel (A.El × B.El) B.El}
    {X : _root_.Rel (List A.El) B.El}
    (h : X = (graph fun a : A.El => [a])° ≫ w ⊔
      (graph fun p : A.El × List A.El => p.1 :: p.2)° ≫ rprodMap (𝟙 _) X ≫ S) : X = fold1Den w S :=
  fold1Den_unique fun xs b => (Iff.of_eq (congrFun (congrFun h xs) b)).trans
    ⟨by rintro (⟨a, ha, hw⟩ | ⟨⟨a, ys⟩, hc, ⟨_, c⟩, ⟨rfl, hX⟩, hS⟩)
        exacts [Or.inl ⟨a, ha, hw⟩, Or.inr ⟨a, ys, c, hc, hX, hS⟩],
      by rintro (⟨a, ha, hw⟩ | ⟨a, ys, c, hc, hX, hS⟩)
         exacts [Or.inl ⟨a, ha, hw⟩, Or.inr ⟨(a, ys), hc, (a, c), ⟨rfl, hX⟩, hS⟩]⟩

/-- `nonEmpty fold1(w,S) = fold1(w,S)`: `fold1` has no image on `[]`. -/
theorem fold1Den_nonEmpty {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) :
    (fun xs ys : List A.El => ys = xs ∧ 0 < xs.length) ≫ fold1Den w S = fold1Den w S := by
  refine Core.Rel.ext fun xs b => ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ?_⟩
  cases xs with
  | nil => exact absurd h (fold1Den_nil w S b)
  | cons a ys => exact ⟨_, ⟨rfl, by simp⟩, h⟩

/-- `(𝟙×nonEmpty) cons fold1(w,S) = (𝟙×fold1(w,S)) S`: the tail's `fold1` already forces it non-empty. -/
theorem fold1Den_consNE {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (A.El × B.El) B.El) :
    rprodMap (𝟙 _) (fun xs ys : List A.El => ys = xs ∧ 0 < xs.length) ≫
        (graph fun p : A.El × List A.El => p.1 :: p.2) ≫ fold1Den w S =
      rprodMap (𝟙 _) (fold1Den w S) ≫ S := by
  refine Core.Rel.ext fun ⟨a, ys⟩ b => ⟨?_, ?_⟩
  · rintro ⟨⟨a', ys'⟩, ⟨ha, hys, hlen⟩, _, hc, hF⟩
    dsimp only at ha hys hlen hc
    subst ha hys hc
    rcases (fold1Den_cons w S _ _ b).1 hF with ⟨rfl, -⟩ | ⟨c, hc, hS⟩
    · exact absurd hlen (by simp)
    · exact ⟨(a, c), ⟨rfl, hc⟩, hS⟩
  · rintro ⟨⟨_, c⟩, ⟨rfl, hc⟩, hS⟩
    refine ⟨(a, ys), ⟨rfl, rfl, ?_⟩, _, rfl, (fold1Den_cons w S a ys b).2 (Or.inr ⟨c, hc, hS⟩)⟩
    cases ys with
    | nil => exact absurd hc (fold1Den_nil w S c)
    | cons _ _ => simp

/-- `L(f) fold1(w, S) = fold1(f w, (f×𝟙) S)`: induction on the list, `L(f)` read pointwise by `mapDen_all2`. -/
theorem fold1Den_fmap {C A B : Obj} (f : _root_.Rel C.El A.El) (w : _root_.Rel A.El B.El)
    (S : _root_.Rel (A.El × B.El) B.El) :
    mapDen f ≫ fold1Den w S = fold1Den (f ≫ w) (rprodMap f (𝟙 _) ≫ S) := by
  refine funext fun (xs : List C.El) => funext fun b => propext ?_
  induction xs generalizing b with
  | nil =>
    refine ⟨fun ⟨ys, hm, hF⟩ => ?_, fun h => absurd h (fold1Den_nil _ _ b)⟩
    cases (mapDen_all2 _ _ _).1 hm
    exact absurd hF (fold1Den_nil w S b)
  | cons a xs ih =>
    rw [fold1Den_cons]
    constructor
    · rintro ⟨_, hm, hF⟩
      obtain ⟨a', ys', hfa, hm', rfl⟩ := List.forall₂_cons_left_iff.1 ((mapDen_all2 _ _ _).1 hm)
      rcases (fold1Den_cons w S a' ys' b).1 hF with ⟨rfl, hw⟩ | ⟨c, hc, hS⟩
      · exact Or.inl ⟨List.forall₂_nil_right_iff.1 hm', a', hfa, hw⟩
      · exact Or.inr ⟨c, (ih c).1 ⟨ys', (mapDen_all2 _ _ _).2 hm', hc⟩, (a', c), ⟨hfa, rfl⟩, hS⟩
    · rintro (⟨rfl, a', hfa, hw⟩ | ⟨c, hc, ⟨a', c'⟩, ⟨hfa, rfl⟩, hS⟩)
      · exact ⟨[a'], (mapDen_all2 _ _ _).2 (List.Forall₂.cons hfa .nil),
          (fold1Den_cons w S a' [] b).2 (Or.inl ⟨rfl, hw⟩)⟩
      · obtain ⟨ys', hm', hF⟩ := (ih c).2 hc
        exact ⟨a' :: ys', (mapDen_all2 _ _ _).2 (List.Forall₂.cons hfa ((mapDen_all2 _ _ _).1 hm')),
          (fold1Den_cons w S a' ys' b).2 (Or.inr ⟨c, hF, hS⟩)⟩

/-- `fold1(w, S) ⊑ fold1(w', S') T` when `w ⊑ w' T` and `(𝟙×T) S ⊑ S' T`: induction on the list. -/
theorem fold1Den_lax {A B B' : Obj} {w : _root_.Rel A.El B.El} {S : _root_.Rel (A.El × B.El) B.El}
    {w' : _root_.Rel A.El B'.El} {S' : _root_.Rel (A.El × B'.El) B'.El} {T : _root_.Rel B'.El B.El}
    (hw : w ≤ w' ≫ T) (hS : rprodMap (𝟙 _) T ≫ S ≤ S' ≫ T) : fold1Den w S ≤ fold1Den w' S' ≫ T := by
  intro xs
  induction xs with
  | nil => exact fun b h => absurd h (fold1Den_nil w S b)
  | cons a ys ih =>
    intro b h
    rcases (fold1Den_cons w S a ys b).1 h with ⟨rfl, hw0⟩ | ⟨c, hc, hS0⟩
    · obtain ⟨b', hw', hT⟩ := hw a b hw0
      exact ⟨b', (fold1Den_cons w' S' a [] b').2 (Or.inl ⟨rfl, hw'⟩), hT⟩
    · obtain ⟨c', hc', hT⟩ := ih c hc
      obtain ⟨b', hS', hT'⟩ := hS (a, c') b ⟨(a, c), ⟨rfl, hT⟩, hS0⟩
      exact ⟨b', (fold1Den_cons w' S' a ys b').2 (Or.inr ⟨c', hc', hS'⟩), hT'⟩

/-- `α` is injective: its two cases give lists of different lengths, and each case is read back off its list. -/
theorem alphaNonEmptyEl_inj {A : Obj} {x x' : (Obj.sum A (.prod A A.L⁺)).El}
    (h : alphaNonEmptyEl x = alphaNonEmptyEl x') : x = x' := by
  have h := congrArg Subtype.val h
  rcases x with a | ⟨a, ⟨t, ht⟩⟩ <;> rcases x' with a' | ⟨a', ⟨t', ht'⟩⟩ <;>
    simp only [alphaNonEmptyEl] at h
  · cases h; rfl
  · cases h; exact absurd rfl ht'
  · cases h; exact absurd rfl ht
  · cases h; rfl

/-- `α` is onto: a non-empty list is a singleton or a head in front of a non-empty tail. -/
theorem alphaNonEmptyEl_onto {A : Obj} (y : A.L⁺.El) :
    ∃ x : (Obj.sum A (.prod A A.L⁺)).El, y = alphaNonEmptyEl x := by
  obtain ⟨l, hl⟩ := y
  match l, hl with
  | [a], _ => exact ⟨.inl a, rfl⟩
  | a :: b :: t, _ => exact ⟨.inr (a, ⟨b :: t, List.cons_ne_nil _ _⟩), rfl⟩

/-- `F(A, B, X) = A + B × X`, the base functor of cons-lists with start object `A` and element object `B` (freyd
    `ConsList A B`); `B` defaults to `A`, the base functor of non-empty lists (B&dM §8.2 paths, freyd `Paths.F`), so
    `plusF A` is the A = B case. -/
abbrev plusF (A : Obj) (B : Obj := A) : PF Obj true := .sum (.const A) (.prod (.const B) (.X 0) rfl) rfl

/-- `α° ∋` of the non-empty fold is well-founded: below `a :: t` is `t`. -/
theorem plusWf (A : Obj) (y : A.L⁺.El) :
    Acc (fun x a => ∃ s, (Core.Rel.graph (alphaNonEmptyEl (B := A)))° a s ∧ (plusF A).mem A.L⁺.El s x) y := by
  obtain ⟨l, hl⟩ := y
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    refine ⟨_, fun x ⟨s, hs, hm⟩ => ?_⟩
    rcases s with b | ⟨b, ⟨t', ht'⟩⟩
    · rcases hm with ⟨c, -, h⟩ | ⟨c, hc, -⟩
      · exact h.elim
      · simp [flip, Core.Rel.graph, Core.Rel.inr] at hc
    · simp [flip, Core.Rel.graph, alphaNonEmptyEl] at hs
      obtain ⟨-, rfl⟩ := hs
      rcases hm with ⟨c, hc, -⟩ | ⟨c, hc, h⟩
      · simp [flip, Core.Rel.graph, Core.Rel.inl] at hc
      · simp only [flip, Core.Rel.graph, Core.Rel.inr] at hc
        cases hc
        rcases h with ⟨d, -, h⟩ | ⟨d, hd, rfl⟩
        · exact h.elim
        · simp [flip, Core.Rel.graph] at hd
          subst hd
          exact ih ht'

/-- `[τ, cons]`, the initial algebra of `F(A, X) = A + A × X` on non-empty arrays (freyd `alphaR_F`), as `listCons`. -/
def listPlus (A : Obj) : Core.InitialAlgebra (plusF A).relator.toMonoRelator A.L⁺.El :=
  .ofWf alphaNonEmptyEl
    (Core.Rel.graph_comp_recip_of_injective fun _ _ h => alphaNonEmptyEl_inj h)
    (Core.Rel.recip_comp_graph_of_surjective fun y => (alphaNonEmptyEl_onto y).imp fun _ h => h.symm)
    (plusF A).membership (plusWf A)

/-- `cpL` of `F(A, B, X) = A + B × X` (B&dM §8.3, Ex 8.19): `inl a` is `[inl a]`, `inr (b, xs)` pairs `b` with each
    element of `xs`, so (8.11) holds of the specification `Sorting`; at `B = A` it is `listPlus`'s, and at the tour's
    `(City × City) + City × X` (§8.6) `PF.initial`'s. -/
def listPlusCp (A : Obj) (B : Obj := A) : Core.ListCp (plusF A B).relator Core.Sorting.spec where
  cpL := Core.Rel.graph (Sum.elim (fun a => [Sum.inl a]) fun p => p.2.map fun x => Sum.inr (p.1, x))
  sort_cpL le := by
    rintro (a | ⟨a, s⟩) m ⟨t, h, rfl⟩ <;>
      simp only [PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
        Core.Relator.idR] at h ⊢
    · rcases t with a' | _
      · obtain rfl : a = a' := Sum.liftRel_inl_inl.1 h
        refine ⟨_, rfl, Set.ext fun w => ?_, List.pairwise_singleton _ _⟩
        rcases w with b | _
        · refine ⟨fun h' => ?_, fun h' => ?_⟩
          · obtain rfl : b = a := Sum.inl_injective (List.mem_singleton.1 h')
            exact Sum.LiftRel.inl rfl
          · obtain rfl : a = b := Sum.liftRel_inl_inl.1 h'
            exact List.mem_singleton.2 rfl
        · exact ⟨fun h' => absurd (List.mem_singleton.1 h') Sum.inr_ne_inl, fun h' => (Sum.not_liftRel_inl_inr h').elim⟩
      · exact (Sum.not_liftRel_inl_inr h).elim
    · rcases t with _ | ⟨a', l⟩
      · exact (Sum.not_liftRel_inr_inl h).elim
      · obtain ⟨ha, hs, hp⟩ := Sum.liftRel_inr_inr.1 h
        obtain rfl : a = a' := ha
        subst hs
        refine ⟨_, rfl, Set.ext fun w => ?_, List.pairwise_map.2 (hp.imp fun h => Sum.LiftRel.inr ⟨rfl, h⟩)⟩
        rcases w with _ | ⟨b, x⟩
        · exact ⟨fun h' => by obtain ⟨_, _, h'⟩ := List.mem_map.1 h'; exact (Sum.inr_ne_inl h').elim, fun h' => (Sum.not_liftRel_inr_inl h').elim⟩
        · refine ⟨fun h' => ?_, fun h' => ?_⟩
          · obtain ⟨y, hy, h'⟩ := List.mem_map.1 h'
            cases h'
            exact Sum.LiftRel.inr ⟨rfl, hy⟩
          · obtain ⟨rfl, hx⟩ := Sum.liftRel_inr_inr.1 h'
            exact List.mem_map.2 ⟨x, hx, rfl⟩

/-- `α` of `F(X) = P + A × X` on `[A] × P` (`plusF P A`): `p` is `([], p)`, `(a, (xs, p))` is `(a :: xs, p)` -/
def alphaParam {A P : Obj} : (Obj.sum P (A.prod (A.L.prod P))).El → (A.L.prod P).El :=
  Sum.elim (fun p => ([], p)) fun q => (q.1 :: q.2.1, q.2.2)

theorem alphaParam_inj {A P : Obj} : Function.Injective (alphaParam (A := A) (P := P)) := by
  rintro (p | ⟨a, xs, p⟩) (p' | ⟨a', xs', p'⟩) h <;> simp_all [alphaParam]

theorem alphaParam_onto {A P : Obj} (y : (A.L.prod P).El) : ∃ s, alphaParam (A := A) (P := P) s = y := by
  obtain ⟨_ | ⟨a, xs⟩, p⟩ := y
  exacts [⟨.inl p, rfl⟩, ⟨.inr (a, xs, p), rfl⟩]

/-- `α° ∋` of the parametrised fold is well-founded: below `(a :: xs, p)` is `(xs, p)`. -/
theorem paramWf (A P : Obj) (y : (A.L.prod P).El) :
    Acc (fun x a => ∃ s, (Core.Rel.graph (alphaParam (A := A) (P := P)))° a s ∧ (plusF P A).mem (A.L.prod P).El s x) y := by
  obtain ⟨l, p⟩ := y
  induction l with
  | nil =>
    refine ⟨_, fun x ⟨s, hs, hm⟩ => ?_⟩
    rcases s with q | ⟨b, t, q⟩
    · rcases hm with ⟨c, -, h⟩ | ⟨c, hc, -⟩
      · exact h.elim
      · simp [flip, Core.Rel.graph, Core.Rel.inr] at hc
    · simp [flip, Core.Rel.graph, alphaParam] at hs
  | cons a t ih =>
    refine ⟨_, fun x ⟨s, hs, hm⟩ => ?_⟩
    rcases s with q | ⟨b, t', q⟩
    · simp [flip, Core.Rel.graph, alphaParam] at hs
    · simp [flip, Core.Rel.graph, alphaParam] at hs
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hs
      rcases hm with ⟨c, hc, -⟩ | ⟨c, hc, h⟩
      · simp [flip, Core.Rel.graph, Core.Rel.inl] at hc
      · simp only [flip, Core.Rel.graph, Core.Rel.inr] at hc
        cases hc
        rcases h with ⟨d, -, h⟩ | ⟨d, hd, rfl⟩
        · exact h.elim
        · simp [Core.Rel.graph] at hd
          subst hd
          exact ih

/-- `[([], 𝟙), cons]`, the initial algebra of `F(X) = P + A × X` on `[A] × P`: `μ(P + A × X) ≅ [A] × P`, a list of
    `A`'s ended by one `P` (freyd `ConsList P A`), whose fold is the parametrised right fold `⦇e, f⦈ʳₚ`
    (`Prog.foldRPInitial`). -/
def listParam (A P : Obj) : Core.InitialAlgebra (plusF P A).relator.toMonoRelator (A.L.prod P).El :=
  .ofWf alphaParam
    (Core.Rel.graph_comp_recip_of_injective fun _ _ h => alphaParam_inj h)
    (Core.Rel.recip_comp_graph_of_surjective alphaParam_onto)
    (plusF P A).membership (paramWf A P)

end Rel.Lang

