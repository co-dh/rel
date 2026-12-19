module

public import Rel.Lang.Den
public import Rel.Lang.Laws.FoldUP
public import Rel.Core.Step
public meta import Rel.Lang.Den
public meta import Rel.Lang.Laws.FoldUP
public meta import Rel.Core.Step

@[expose] public section

/-! A literal with one row is a map: `dom(T) = 𝟙` and `T°T ≤ 𝟙`. The two laws are about any relation `T` (`dom_of_entire`,
    `simple_of_fun`); `Tm.dom_single` reads the first off a `Tm.val` table of one row, the form a `{(∗,0)}` literal
    takes, so a `theorem t : dom(zero) = 𝟙 by Rel.Lang.Tm.dom_single` closes its goal as it stands. `Tm.simple_tab`
    (`T°T ≤ 𝟙`) and `Tm.corefl_tab` (`T ≤ 𝟙`) read a literal of any number of rows, its rows decided by the kernel. -/

namespace Rel.Lang
open Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- The domain coreflexive `𝟙 ∩ T T°` of a relation with an image at every point is the identity. -/
theorem dom_of_entire {α β : Type} {T : _root_.Rel α β} (h : Relator.LeftTotal T) : 𝟙 α ⊓ T ≫ T° = 𝟙 α :=
  funext fun a => funext fun _ => propext
    ⟨fun e => e.1, fun e => ⟨e, e ▸ (h a).elim fun b hb => ⟨b, hb, hb⟩⟩⟩

/-- A relation with at most one image at every point is simple: `T° T ≤ 𝟙`. -/
theorem simple_of_fun {α β : Type} {T : _root_.Rel α β} (h : Relator.RightUnique T) : T° ≫ T ≤ 𝟙 β :=
  fun _ _ ⟨_, h₁, h₂⟩ => h h₁ h₂

/-- The table `T` of one row at a key of `1` has the single position `0`: its relation is entire. -/
theorem Tab.entire_of_one {B : Obj} (T : Tab .one B) (hn : T.n.toNat = 1) : Relator.LeftTotal (rep T) :=
  fun _ => ⟨_, ⟨0, by omega⟩, rfl, rfl⟩

/-- … and simple: any two positions are `0`. -/
theorem Tab.simple_of_one {B : Obj} (T : Tab .one B) (hn : T.n.toNat = 1) : Relator.RightUnique (rep T) :=
  fun ⦃_ _ _⦄ ⟨i, _, hb⟩ ⟨i', _, hb'⟩ => hb.symm.trans (congrArg T.val.row (Fin.ext (by omega)) ▸ hb')

/-- `dom(T) = 𝟙` for a table `T : 1 ⟶ B` of one row, `U` a universe of `1` with a row (`Tm.uni U ≫ 𝟙` is the identity
    on its values). The side conditions are decided at the table, so the lemma applies by name. -/
theorem Tm.dom_single {B : Obj} {T : Tab .one B} {m : USize} {U : Vals .one m}
    (hn : T.n.toNat = 1 := by first | decide | simp [Rel.Lang.Gen.relV, USize.toNat_ofNat_of_lt_32]) (hm : 0 < m.toNat := by first | decide | simp [Rel.Lang.Gen.relV, USize.toNat_ofNat_of_lt_32]) (ρ : Val) :
    Tm.den ρ ((Tm.prim domRow).arg (Tm.val T)) = Tm.den ρ ((Tm.uni U).comp Tm.id) := by
  simp only [Tm.den, Tm.argDen, Prim.den_domRow, Relation.comp_eq]
  rw [dom_of_entire (Tab.entire_of_one T hn)]
  exact funext fun a => funext fun _ => propext
    ⟨fun e => ⟨⟨0, hm⟩, rfl, e ▸ rfl⟩, fun _ => rfl⟩

-- unhygienic: the names resolve where the default is run, as the text written there would
set_option hygiene false in
/-- Decides a statement about the rows of literal tables over `Fin k` with the kernel. The lengths are read as
    literals first (`System.Platform.numBits` is opaque to the kernel). A row of a literal column is read from its
    text (`Gen.atom_get`), so the kernel never runs the encoder. -/
macro "rows_decide" : tactic => `(tactic| (
  simp (disch := first | decide +kernel |
      (simp only [Nat.reducePow, Nat.reduceLT, USize.toNat_ofNat_of_lt_32]; decide +kernel)) only
    [Nat.reducePow, Nat.reduceLT, USize.toNat_ofNat_of_lt_32, Rel.Lang.Gen.atom_get, Rel.Lang.Gen.relV,
      Rel.ValsB.row, Rel.ColB.get]
  decide +kernel))

/-- A table of `k` rows relates only the pairs it lists, in position order: the bridge from `rep T` to a finite
    list (`Tab.holds_iff_mem_toList`) whose length the kernel can read, so a law about a literal table is decided
    over its rows (`rows_decide`). `k` is read off the literal, `System.Platform.numBits` being opaque. -/
theorem Tab.mem_of_rep {A B : Obj} {T : Tab A B} {k : Nat} {a : A.El} {b : B.El} (h : rep T a b)
    (hk : T.n.toNat = k := by exact USize.toNat_ofNat_of_lt_32 (by omega)) :
    (a, b) ∈ List.ofFn fun i : Fin k => (T.key.row (i.cast hk.symm), T.val.row (i.cast hk.symm)) := by
  subst hk; exact (Tab.holds_iff_mem_toList T a b).1 h

/-- `T ≤ 𝟙` for a table `T : A ⟶ A` of `k` rows whose key and value agree on every row, `U` a universe of `A` holding
    them (`Tm.uni U ≫ 𝟙`). The side condition is decided at the table, so the lemma applies by name. -/
theorem Tm.corefl_tab {A : Obj} {T : Tab A A} {m : USize} {U : Vals A m} {k l : Nat}
    (hk : T.n.toNat = k := by exact USize.toNat_ofNat_of_lt_32 (by omega))
    (hl : m.toNat = l := by exact USize.toNat_ofNat_of_lt_32 (by omega))
    (hT : ∀ i : Fin k, T.key.row (i.cast hk.symm) = T.val.row (i.cast hk.symm) ∧
      ∃ j : Fin l, U.row (j.cast hl.symm) = T.val.row (i.cast hk.symm) := by rows_decide)
    (ρ : Val) :
    Tm.den ρ (Tm.val T) ≤ (Tm.den ρ ((Tm.uni U).comp Tm.id)) := by
  subst hk hl
  simp only [Tm.den, Relation.comp_eq]
  refine fun a b ⟨i, ha, hb⟩ => ?_
  obtain ⟨e, j, hj⟩ := hT i
  exact ⟨j, (hj.trans (e.symm.trans ha)).symm, (hj.trans hb).symm⟩

/-- `T° T ≤ 𝟙` for a table `T : A ⟶ B` of `k` rows where two rows of one key hold one value, `U` a universe of `B`
    holding the values (`Tm.uni U ≫ 𝟙`). The side conditions are decided at the table, so the lemma applies by name. -/
theorem Tm.simple_tab {A B : Obj} {T : Tab A B} {m : USize} {U : Vals B m} {k l : Nat}
    (hk : T.n.toNat = k := by exact USize.toNat_ofNat_of_lt_32 (by omega))
    (hl : m.toNat = l := by exact USize.toNat_ofNat_of_lt_32 (by omega))
    (hT : ∀ i i' : Fin k, T.key.row (i.cast hk.symm) = T.key.row (i'.cast hk.symm) →
      T.val.row (i.cast hk.symm) = T.val.row (i'.cast hk.symm) := by rows_decide)
    (hU : ∀ i : Fin k, ∃ j : Fin l, U.row (j.cast hl.symm) = T.val.row (i.cast hk.symm) := by rows_decide)
    (ρ : Val) :
    Tm.den ρ ((Tm.val T).conv.comp (Tm.val T)) ≤ (Tm.den ρ ((Tm.uni U).comp Tm.id)) := by
  subst hk hl
  simp only [Tm.den, Relation.comp_eq]
  refine fun b b' h => ?_
  obtain ⟨_, ⟨i, ha, hb⟩, ⟨i', ha', hb'⟩⟩ := h
  obtain ⟨j, hj⟩ := hU i
  exact ⟨j, (hj.trans hb).symm, ((hj.trans (hT i i' (ha.trans ha'.symm))).trans hb').symm⟩

/-- Naturality of `α = [nil, snoc]` under the type functor (2.7b), at `Obj`: `α F(T) = F(F(T),𝟙) F(𝟙,T) α`, `alphaNat`
    at `T` with `L(T) × T` split as `(L(T) × 𝟙)(𝟙 × T)`, `+` and `×` being bifunctors. -/
theorem alpha_mapDen {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    graph (listSnoc A).alpha ≫ mapDen T = (foldF A).relator.map (mapDen T) ≫
      Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 (List B.El)) T) ≫ graph (listSnoc B).alpha :=
  calc (graph (listSnoc A).alpha ≫ mapDen T : _root_.Rel (Unit ⊕ (List A.El × A.El)) (List B.El))
      = (Sum.LiftRel (𝟙 Unit) (rprodMap (Core.listRelator.map T) T) ≫ graph (listSnoc B).alpha :
          _root_.Rel (Unit ⊕ (List A.El × A.El)) (List B.El)) := by
        rw [mapDen_eq_listRelator]; exact (alphaNat.naturality T).symm
    _ = (Sum.LiftRel (𝟙 Unit) (rprodMap (mapDen T) T) ≫ graph (listSnoc B).alpha : _root_.Rel (Unit ⊕ (List A.El × A.El)) (List B.El)) := by
        rel_step [] (mapDen_eq_listRelator T)
    -- `L(T) × T = (L(T) × 𝟙)(𝟙 × T)`: `+` and `×` are bifunctors
    _ = (Sum.LiftRel (𝟙 Unit) (rprodMap (mapDen T) (𝟙 A.El) ≫ rprodMap (𝟙 (List B.El)) T) ≫
          graph (listSnoc B).alpha : _root_.Rel (Unit ⊕ (List A.El × A.El)) (List B.El)) := by
        rel_step [] (Core.BiRelator.prod.map_comp (mapDen T) (𝟙 (List B.El)) (𝟙 A.El) T)
    _ = (((foldF A).relator.map (mapDen T) ≫ Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 (List B.El)) T)) ≫
          graph (listSnoc B).alpha : _root_.Rel (Unit ⊕ (List A.El × A.El)) (List B.El)) := by
        rel_step [] (Core.BiRelator.sum.map_comp (𝟙 Unit) (𝟙 Unit) (rprodMap (mapDen T) (𝟙 A.El))
          (rprodMap (𝟙 (List B.El)) T))
    _ = _ := Relation.comp_assoc ..

/-- The type functor on arrays is a fold of `listSnoc`: `F(T) = ⦇F(𝟙,T) α⦈` (2.13), by `fold_up` at `alpha_mapDen`. -/
theorem mapDen_eq_fold {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    mapDen T = (listSnoc A).fold (Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 (List B.El)) T) ≫ graph (listSnoc B).alpha) :=
  (listSnoc A).fold_unique _ (alpha_mapDen T)

/-- Type functor fusion (2.14) on lists (companion (2.7c) p.13): `F(T) ⦇Te,TS⦈ = ⦇Te, ⟨π₁, π₂ T⟩ TS⦈`, the generic
    `fold_comp_fold_nat` at `n = F(𝟙,T)`, natural by `×` and `+` being bifunctors. -/
theorem mapDen_foldDen {A B V : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) (Te : _root_.Rel (Obj.El V) (Obj.El V))
    (TS : _root_.Rel (Obj.El (.prod V B)) (Obj.El V)) :
    mapDen T ≫ foldDen Te TS = foldDen Te (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 _) (Core.Rel.graph Prod.snd ≫ T) ≫ TS) :=
  calc mapDen T ≫ foldDen Te TS
      = (listSnoc A).fold (Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 (List B.El)) T) ≫ graph (listSnoc B).alpha) ≫
          (listSnoc B).fold (foldH Te TS) := by rw [mapDen_eq_fold, foldDen_eq_fold]
    -- (2.14): F(𝟙,T) is natural in the recursive position, by interchange in × and +
    _ = (listSnoc A).fold (Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 V.El) T) ≫ foldH Te TS) :=
        (listSnoc A).fold_comp_fold_nat (listSnoc B) ⟨fun X => Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 X) T),
          fun {X Y} S => by
            show Sum.LiftRel (𝟙 Unit) (rprodMap S (𝟙 A.El)) ≫ Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 Y) T) =
              Sum.LiftRel (𝟙 Unit) (rprodMap (𝟙 X) T) ≫ Sum.LiftRel (𝟙 Unit) (rprodMap S (𝟙 B.El))
            rw [Core.BiRelator.sum.map_comp, Core.BiRelator.sum.map_comp, Core.BiRelator.prod.map_comp,
              Core.BiRelator.prod.map_comp]
            simp only [Relation.comp_eq, Relation.eq_comp]⟩
          (foldH Te TS)
    -- [a, b] after 𝟙 + (𝟙 × T) is [a, (𝟙 × T) b]
    _ = (listSnoc A).fold (foldH Te (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 _) (Core.Rel.graph Prod.snd ≫ T) ≫ TS)) := by
        rw [Core.Rel.rpair_comp_eq_rprodMap]
        refine congrArg (listSnoc A).fold ?_
        calc Sum.LiftRel (@Eq Unit) (rprodMap (@Eq V.El) T) ≫ Core.Rel.junc (⊤ ≫ (Eq ⊓ Te° ≫ ⊤) : _root_.Rel Unit V.El) TS
            = Core.Rel.junc (@Eq Unit ≫ Core.Rel.inl) (rprodMap (@Eq V.El) T ≫ Core.Rel.inr) ≫ Core.Rel.junc (⊤ ≫ (Eq ⊓ Te° ≫ ⊤) : _root_.Rel Unit V.El) TS := by rw [Core.Rel.junc_inl_inr_eq_liftRel]
          _ = Core.Rel.junc (@Eq Unit ≫ (⊤ ≫ (Eq ⊓ Te° ≫ ⊤) : _root_.Rel Unit V.El)) (rprodMap (@Eq V.El) T ≫ TS) := Core.Rel.sumMap_junc ..
          _ = _ := by rw [Relation.eq_comp]; rfl
    _ = foldDen Te (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 _) (Core.Rel.graph Prod.snd ≫ T) ≫ TS) :=
        (foldDen_eq_fold _ _).symm

end Rel.Lang
