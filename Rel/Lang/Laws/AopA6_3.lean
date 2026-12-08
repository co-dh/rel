import Rel.Lang.Laws.AopA6_2

/-! # Hylomorphisms (freyd §6.3, `AOP/A6_3.lean`) at the list datatype, on the concrete core

freyd's `H = ⦇T⦈°⦇h⦈` with `T = [e,S]`, `h = [e',S']` is `⦇[e,S]⦈° ⦇[e',S']⦈ : V ⟶ W`, and its recursion body
`T°F(X)h` is `e°e' ∪ (S°(X×𝟙)S')`, since `[e,S]° F(X) [e',S'] = e°e' ∪ S°(X×𝟙)S'`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- Any nonempty universe at the unit is `𝟙`. -/
theorem Tm.uni_den {m : USize} (U : Vals .one m) (h0 : 0 < m.toNat) (ρ : Val) :
    Tm.den ρ (.uni U) = 𝟙 Obj.one.El := by
  funext a b; apply propext
  cases a; cases b
  simp only [Tm.den, Function.flip_def, Core.Rel.graph]
  exact ⟨fun _ => trivial, fun _ => ⟨⟨0, h0⟩, trivial, rfl⟩⟩

/-- `Tm.uni_den` under the cast `Tm.instObj` leaves at `A = .one`. -/
theorem Tm.uni_cast_den {m : USize} (U : Vals .one m) (h0 : 0 < m.toNat) {A : Obj} (hA : A = .one)
    (h : Tm .one .one = Tm A A) (ρ : Val) :
    Tm.den ρ (cast h (Tm.uni U)) = 𝟙 A.El := by
  subst hA; exact Tm.uni_den U h0 ρ

/-- `Tm.uni_cast_den` specialized to the unit generator `Gen.oneV false 1` with no proof obligation argument. -/
theorem Tm.oneV_uni_cast_den {A : Obj} (hA : A = .one) (h : Tm .one .one = Tm A A) (ρ : Val) :
    Tm.den ρ (cast h (Tm.uni (Gen.oneV false (USize.ofNat 1)).1)) = 𝟙 A.El :=
  Tm.uni_cast_den _ (by simp) hA h ρ

theorem flip_eq_den {α : Type} : flip (Eq : _root_.Rel α α) = Eq :=
  Core.Rel.ext fun _ _ => eq_comm

theorem junc_flip_den {α β γ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β γ) :
    flip (Relation.Comp (flip Core.Rel.inl) R ⊔ Relation.Comp (flip Core.Rel.inr) S) =
      Relation.Comp (flip R) Core.Rel.inl ⊔ Relation.Comp (flip S) Core.Rel.inr :=
  Core.Rel.ext fun _ x => by
    cases x <;> simp [flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph]

theorem rpair_fst_comp_den {α β γ δ : Type} (X : _root_.Rel β α) (Y : _root_.Rel β γ) :
    Core.Rel.rpair (Relation.Comp (Core.Rel.graph (Prod.fst : α × δ → α)) (Relation.Comp (flip X) Y))
        (Core.Rel.graph (Prod.snd : α × δ → δ)) =
      Relation.Comp
        (flip (Core.Rel.rpair (Relation.Comp (Core.Rel.graph (Prod.fst : β × δ → β)) X) (Core.Rel.graph Prod.snd)))
        (Core.Rel.rpair (Relation.Comp (Core.Rel.graph (Prod.fst : β × δ → β)) Y) (Core.Rel.graph Prod.snd)) := by
  refine Core.Rel.ext fun p q => ?_
  obtain ⟨a, d⟩ := p; obtain ⟨c, d'⟩ := q
  simp only [Core.Rel.rpair, Relation.Comp, flip, Core.Rel.graph]
  constructor
  · rintro ⟨⟨x, hxa, b, hX, hY⟩, hdd'⟩
    subst hxa; subst hdd'
    exact ⟨(b, _), ⟨⟨_, rfl, hX⟩, rfl⟩, ⟨_, rfl, hY⟩, rfl⟩
  · rintro ⟨⟨b, d''⟩, ⟨⟨x1, h1, hX⟩, h2⟩, ⟨x2, h3, hY⟩, h4⟩
    subst h1; subst h2; subst h3; subst h4
    exact ⟨⟨_, rfl, _, hX, hY⟩, rfl⟩

theorem Tm.nil_snoc_recip_eq {E : Obj} (ρ : Val) :
    Relation.Comp
      (flip ((Tm.join (.comp (.conv .inl) (Tm.prim nilRow : Tm .one (.arr E)))
        (.comp (.conv .inr) (Tm.prim (rowOf "snoc") : Tm (.prod (.arr E) E) (.arr E)))).den ρ))
      ((Tm.join (.comp (.conv .inl) (Tm.prim nilRow : Tm .one (.arr E)))
        (.comp (.conv .inr) (Tm.prim (rowOf "snoc") : Tm (.prod (.arr E) E) (.arr E)))).den ρ) = 𝟙 (List E.El) := by
  simp only [Tm.den]
  rw [junc_flip_den]
  refine Core.Rel.ext fun xs ys => ?_
  simp only [Relation.Comp, Core.Rel.union_apply, Function.flip_def, Prim.den_nilRow,
    nilDen, Prim.den_snoc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph]
  constructor
  · rintro ⟨w, (⟨_, hw, rfl⟩ | ⟨_, hw, rfl⟩), (⟨_, hw', rfl⟩ | ⟨⟨_, _⟩, hw', rfl⟩)⟩
    · exact hw
    · subst hw; exact absurd hw' (by simp)
    · exact absurd hw' (by simp)
    · subst hw; exact Sum.inr.inj hw' ▸ rfl
  · rintro rfl
    rcases List.eq_nil_or_concat xs with rfl | ⟨L, x, rfl⟩
    · exact ⟨Sum.inl (), Or.inl ⟨(), rfl, rfl⟩, Or.inl ⟨(), rfl, rfl⟩⟩
    · exact ⟨Sum.inr (L, x), Or.inr ⟨(L, x), by simp, by simp⟩, Or.inr ⟨(L, x), by simp, by simp⟩⟩

theorem Tm.nil_snoc_recip_comp_den {E : Obj} (ρ : Val) {α : Type} (X : _root_.Rel (List E.El) α) :
    Relation.Comp
      (flip ((Tm.join (.comp (.conv .inl) (Tm.prim nilRow : Tm .one (.arr E)))
        (.comp (.conv .inr) (Tm.prim (rowOf "snoc") : Tm (.prod (.arr E) E) (.arr E)))).den ρ))
      (Relation.Comp
        ((Tm.join (.comp (.conv .inl) (Tm.prim nilRow : Tm .one (.arr E)))
          (.comp (.conv .inr) (Tm.prim (rowOf "snoc") : Tm (.prod (.arr E) E) (.arr E)))).den ρ)
        X) = X := by
  rw [← Relation.comp_assoc, Tm.nil_snoc_recip_eq, Relation.eq_comp]

/-- The hylomorphism `⦇[e,S]⦈° ⦇[e',S']⦈` as the program elaborates it. -/
abbrev Tm.hyloL {E V W : Obj} (e : Tm .one V) (S : Tm (.prod V E) V) (e' : Tm .one W) (S' : Tm (.prod W E) W) : Tm V W :=
  Tm.comp (Tm.comp Tm.id (Tm.fold (Tm.ran e) S)).conv (Tm.fold (Tm.ran e') S')

/-- The hylomorphism body `e°e' ∪ (S°(X×𝟙)S')` as the program elaborates it. -/
abbrev Tm.hyloStep {E V W : Obj} (e : Tm .one V) (S : Tm (.prod V E) V) (e' : Tm .one W) (S' : Tm (.prod W E) W)
    (X : Tm V W) : Tm V W :=
  Tm.join (.comp e.conv e')
    (.comp (.comp S.conv (.pair (.comp .outl X) (.comp .outr .id))) S')

theorem Tm.hyloStep_iff {E V W : Obj} (ρ : Val) (e : Tm .one V) (S : Tm (.prod V E) V) (e' : Tm .one W)
    (S' : Tm (.prod W E) W) (X : Tm V W) (a : V.El) (b : W.El) :
    (Tm.hyloStep e S e' S' X).den ρ a b ↔
      (∃ m, e.den ρ m a ∧ e'.den ρ m b) ∨ ∃ a' x b', S.den ρ (a', x) a ∧ X.den ρ a' b' ∧ S'.den ρ (b', x) b := by
  simp only [Tm.den, ↓pairComp_den, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.recip_apply]
  simp only [Core.Rel.rprodMap, Prod.exists]
  constructor
  · rintro (h | ⟨b', x, ⟨a', y, hS, hX, rfl⟩, hS'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a', y, b', hS, hX, hS'⟩
  · rintro (h | ⟨a', x, b', hS, hX, hS'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b', x, ⟨a', x, hS, hX, rfl⟩, hS'⟩

theorem Tm.hyloL_iff {E V W : Obj} (ρ : Val) (e : Tm .one V) (S : Tm (.prod V E) V) (e' : Tm .one W)
    (S' : Tm (.prod W E) W) (a : V.El) (b : W.El) :
    (Tm.hyloL e S e' S').den ρ a b ↔
      ∃ xs, foldDen ((Tm.ran e).den ρ) (S.den ρ) xs a ∧ foldDen ((Tm.ran e').den ρ) (S'.den ρ) xs b := by
  simp only [Tm.den, Core.Rel.comp_apply, Core.Rel.recip_apply]
  constructor
  · rintro ⟨_, ⟨xs, hy, h1⟩, h2⟩
    exact ⟨xs, h1, hy ▸ h2⟩
  · rintro ⟨xs, h1, h2⟩
    exact ⟨xs, ⟨xs, rfl, h1⟩, h2⟩

/-- The two seeds of the hylomorphism step read at the empty array: `ran e` reaches `a` iff `e` does. -/
theorem hyloSeed_iff {E V W : Obj} (ρ : Val) (e : Tm .one V) (e' : Tm .one W) (S : Tm (.prod V E) V)
    (S' : Tm (.prod W E) W) (a : V.El) (b : W.El) :
    (foldDen ((Tm.ran e).den ρ) (S.den ρ) [] a ∧ foldDen ((Tm.ran e').den ρ) (S'.den ρ) [] b) ↔
      ∃ m, e.den ρ m a ∧ e'.den ρ m b := by
  rw [foldDen_empty, foldDen_empty, ranSeed_iff, ranSeed_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    cases m; cases n
    exact ⟨_, hm, hn⟩
  · rintro ⟨m, hm, hn⟩
    exact ⟨⟨m, hm⟩, ⟨m, hn⟩⟩

/-- freyd `hylo_le_of_prefixed`: `T°F(X)h ≤ X → ⦇T⦈°⦇h⦈ ≤ X`, by induction on the array. -/
theorem Tm.hylo_le_of_prefixed_den {E V W : Obj} {e : Tm .one V} {S : Tm (.prod V E) V} {e' : Tm .one W}
    {S' : Tm (.prod W E) W} {X : Tm V W} (ρ : Val)
    (h : (Tm.hyloStep e S e' S' X).den ρ ≤ X.den ρ) : (Tm.hyloL e S e' S').den ρ ≤ X.den ρ := by
  refine fun a b hab => ?_
  obtain ⟨xs, hA, hB⟩ := (Tm.hyloL_iff ρ e S e' S' a b).1 hab
  clear hab
  induction xs using snocInd generalizing a b with
  | nil => exact h a b ((Tm.hyloStep_iff ρ e S e' S' X a b).2 (Or.inl ((hyloSeed_iff ρ e e' S S' a b).1 ⟨hA, hB⟩)))
  | snoc L x ih =>
    obtain ⟨a', hA', hS⟩ := (foldDen_snoc _ _ _ _ _).1 hA
    obtain ⟨b', hB', hS'⟩ := (foldDen_snoc _ _ _ _ _).1 hB
    exact h a b ((Tm.hyloStep_iff ρ e S e' S' X a b).2 (Or.inr ⟨a', x, b', hS, ih a' b' hA' hB', hS'⟩))


/-- freyd `relCata_alpha`: `⦇α⦈ = 𝟙` at `α = [nil, snoc]`, the seed `ran nil` the program elaborates for `nil`. -/
theorem Tm.fold_nil_snoc_den {E : Obj} (ρ : Val) :
    (Tm.fold (Tm.ran (Tm.closedNil E)) (Tm.prim (rowOf "snoc") : Tm (.prod (.arr E) E) (.arr E))).den ρ =
      (Tm.id : Tm (.arr E) (.arr E)).den ρ := by
  funext xs w
  apply propext
  simp only [Tm.den]
  rw [Prim.den_snoc]
  induction xs using snocInd generalizing w with
  | nil =>
    erw [foldDen_empty]
    rw [ranSeed_iff, Tm.closedNil_den]
    simp only [nilDen, Core.Rel.graph]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩
  | snoc L x ih =>
    erw [foldDen_snoc]
    simp only [ih]
    exact ⟨fun ⟨u, h1, h2⟩ => by subst h1; exact h2.symm, fun h => ⟨L, rfl, h.symm⟩⟩

end Rel.Lang
