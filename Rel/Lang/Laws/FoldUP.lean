module

public import Rel.Lang.Den
public import Rel.Lang.PreludeRows
public import Rel.Lang.Laws.HyloUP

public section

namespace Rel.Lang
open Rel.Kernel Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-! ### `foldStep = [nil, snoc]° F(X) [⊤ ran(e), S]` and its `ʳ` twin, so `foldUP` `foldrUP` are `hyloUP` -/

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
  Core.Rel.junc (top ≫ (𝟙 _ ∩ Te° ≫ top)) TS

abbrev foldrH {E V : Obj} (Te : _root_.Rel V.El V.El) (TS : _root_.Rel (E.El × V.El) V.El) :
    _root_.Rel ((foldrF E).El V.El) V.El :=
  Core.Rel.junc (top ≫ (𝟙 _ ∩ Te° ≫ top)) TS

theorem foldStep_eq {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) :
    foldStep Te TS = hyloStep (foldF E).relator.toMonoRelator (foldC E) (foldH Te TS) := by
  funext X xs w
  refine propext ?_
  simp only [foldStep, hyloStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, Core.Rel.inter_apply,
    Core.Rel.id, Core.Rel.top, Core.Rel.recip, Function.flip_def, Core.Rel.graph, Core.Rel.rprodMap]
  have hm : ∀ Y : _root_.Rel E.arr.El V.El, (foldF E).relator.map Y = Core.Rel.sumMap (𝟙 Unit) (rprodMap Y (𝟙 E.El)) :=
    fun _ => rfl
  simp only [hm]
  constructor
  · rintro (⟨_, ⟨rfl, h0⟩, w', -, hw, b1, hb1, -⟩ | ⟨b, hxs, b1, hb1, hS⟩)
    · exact ⟨.inl (), junc_inl.2 h0.symm, .inl (), Core.Rel.sumMap_inl_inl.2 rfl, junc_inl.2 ⟨w', trivial, hw, b1, hb1, trivial⟩⟩
    · exact ⟨.inr b, junc_inr.2 hxs, .inr b1, Core.Rel.sumMap_inr_inr.2 hb1, junc_inr.2 hS⟩
  · rintro ⟨s, hs, t, ht, hh⟩
    rcases s with u | b <;> rcases t with v | b1
    · obtain ⟨w', -, hw, b1, hb1, -⟩ := junc_inl.1 hh
      exact Or.inl ⟨xs, ⟨rfl, (junc_inl.1 hs).symm⟩, w', trivial, hw, b1, hb1, trivial⟩
    · exact (Core.Rel.sumMap_inl_inr ht).elim
    · exact (Core.Rel.sumMap_inr_inl ht).elim
    · have h2 := (Core.Rel.sumMap_inr_inr (R := 𝟙 Unit) (S := rprodMap X (𝟙 E.El))).1 ht
      have h1 := junc_inr.1 hs
      have h3 := junc_inr.1 hh
      exact Or.inr ⟨b, h1, b1, h2, h3⟩

theorem foldrStep_eq {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) :
    foldrStep Te TS = hyloStep (foldrF E).relator.toMonoRelator (foldrC E) (foldrH Te TS) := by
  funext X xs w
  refine propext ?_
  simp only [foldrStep, hyloStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, Core.Rel.inter_apply,
    Core.Rel.id, Core.Rel.top, Core.Rel.recip, Function.flip_def, Core.Rel.graph, Core.Rel.rprodMap]
  have hm : ∀ Y : _root_.Rel E.arr.El V.El, (foldrF E).relator.map Y = Core.Rel.sumMap (𝟙 Unit) (rprodMap (𝟙 E.El) Y) :=
    fun _ => rfl
  simp only [hm]
  constructor
  · rintro (⟨_, ⟨rfl, h0⟩, w', -, hw, b1, hb1, -⟩ | ⟨b, hxs, b1, hb1, hS⟩)
    · exact ⟨.inl (), junc_inl.2 h0.symm, .inl (), Core.Rel.sumMap_inl_inl.2 rfl, junc_inl.2 ⟨w', trivial, hw, b1, hb1, trivial⟩⟩
    · exact ⟨.inr b, junc_inr.2 hxs, .inr b1, Core.Rel.sumMap_inr_inr.2 hb1, junc_inr.2 hS⟩
  · rintro ⟨s, hs, t, ht, hh⟩
    rcases s with u | b <;> rcases t with v | b1
    · obtain ⟨w', -, hw, b1, hb1, -⟩ := junc_inl.1 hh
      exact Or.inl ⟨xs, ⟨rfl, (junc_inl.1 hs).symm⟩, w', trivial, hw, b1, hb1, trivial⟩
    · exact (Core.Rel.sumMap_inl_inr ht).elim
    · exact (Core.Rel.sumMap_inr_inl ht).elim
    · have h2 := (Core.Rel.sumMap_inr_inr (R := 𝟙 Unit) (S := rprodMap (𝟙 E.El) X)).1 ht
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

/-- B&dM (5.12), the fold's universal property on arrays: `foldStep` has the one fixed point `foldDen`. It is `hyloUP`
    at `F(X) = 1 + X × E`, `c = [nil, snoc]°`, well-founded by length. -/
theorem foldUP {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V))
    (X : _root_.Rel (Obj.El (.arr E)) (Obj.El V)) : X = foldStep Te TS X ↔ X = foldDen Te TS := by
  show X = foldStep Te TS X ↔ X = mu (foldStep Te TS)
  rw [foldStep_eq]
  exact hyloUP _ _ _ (foldF E).mem (fun R S s h t => (foldF E).mapDen_local R S s h t) (foldWf E) X

/-- Universal property of `fold(e, S)` over `[nil, cons]`: `foldrStep` has the one fixed point `foldrDen`. -/
theorem foldrUP {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V))
    (X : _root_.Rel (Obj.El (.arr E)) (Obj.El V)) : X = foldrStep Te TS X ↔ X = foldrDen Te TS := by
  show X = foldrStep Te TS X ↔ X = mu (foldrStep Te TS)
  rw [foldrStep_eq]
  exact hyloUP _ _ _ (foldrF E).mem (fun R S s h t => (foldrF E).mapDen_local R S s h t) (foldrWf E) X

/-- `⦇e,S⦈ = hylo([nil,snoc]°, [⊤ ran(e), S])`: the fold is the least fixed point of `c F(X) h`. -/
theorem fold_eq_hylo {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) :
    foldDen Te TS = mu (hyloStep (foldF E).relator.toMonoRelator (foldC E) (foldH Te TS)) := by
  show mu (foldStep Te TS) = _
  rw [foldStep_eq]

/-- `⦇e,S⦈ʳ = hylo([nil,cons]°, [⊤ ran(e), S])`. -/
theorem foldr_eq_hylo {E V : Obj} (Te : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) :
    foldrDen Te TS = mu (hyloStep (foldrF E).relator.toMonoRelator (foldrC E) (foldrH Te TS)) := by
  show mu (foldrStep Te TS) = _
  rw [foldrStep_eq]

/-- `nil` closed over the singleton source universe, as built before taking its converse. -/
abbrev Tm.closedNil (E : Obj) : Tm .one (.arr E) :=
  .comp (.uni (Gen.oneV false 1).1) .nil

/-- The singleton source universe supplies the unit value of `nil`. -/
theorem Tm.closedNil_den (E : Obj) (ρ : Val) :
    (Tm.closedNil E).den ρ = nilDen (A := .one) (B := E) := by
  funext u xs
  apply propext
  simp only [Tm.nil, Tm.den, Prim.den_nilRow, nilDen, Core.Rel.comp, Core.Rel.recip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨(), ⟨⟨0, by simp⟩, trivial, trivial⟩, h⟩

theorem foldSeed_den {E V : Obj} (ρ : Val) (e : Tm .one V) :
    (Tm.comp (Tm.closedNil E).conv e).den ρ =
      corefl (Eq ([] : List E.El)) ≫ top ≫ (𝟙 _ ∩ ((Tm.ran e).den ρ)° ≫ top) := by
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
  simp [Tm.den, rpair, rprodMap, Core.Rel.comp, graph]

/-- The denotation of the prelude's left fold equation is the fixed-point premise of `foldUP`. -/
theorem Tm.foldUP_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod V E) V} {X : Tm (.arr E) V}
    (ρ : Val)
    (h : X.den ρ = (Tm.join (.comp (Tm.closedNil E).conv e)
      (.comp (.comp (.prim (rowOf "unsnoc")) (.pair (.comp .outl X) (.comp .outr .id))) S)).den ρ) :
    X.den ρ = (Tm.fold (Tm.ran e) S).den ρ := by
  refine (foldUP (E := E) (V := V) ((Tm.ran e).den ρ) (S.den ρ) (X.den ρ)).1 ?_
  simpa only [foldStep, ↓foldSeed_den, ↓pairComp_den, Tm.den, Prim.den_unsnoc, Core.Rel.comp_assoc] using h

/-- The denotation of the prelude's right fold equation is the fixed-point premise of `foldrUP`. -/
theorem Tm.foldrUP_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} {X : Tm (.arr E) V}
    (ρ : Val)
    (h : X.den ρ = (Tm.join (.comp (Tm.closedNil E).conv e)
      (.comp (.comp (.prim (rowOf "uncons")) (.pair (.comp .outl .id) (.comp .outr X))) S)).den ρ) :
    X.den ρ = (Tm.foldr (Tm.ran e) S).den ρ := by
  refine (foldrUP (E := E) (V := V) ((Tm.ran e).den ρ) (S.den ρ) (X.den ρ)).1 ?_
  simpa only [foldrStep, ↓foldSeed_den, ↓pairComp_den, Tm.den, Prim.den_uncons, Core.Rel.comp_assoc] using h

end Rel.Lang
