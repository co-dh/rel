import Rel.Programs.Tex
import Rel.Programs.Aop.A10_4_Tex
import Rel.Lang.PreludeLeanDen
import Mathlib.Data.Set.Finite.List

/-! # Den bridge of TeX (AOP §10.4): Theorem 10.1 at the interval state

`Rel.Programs.Aop.texLaws` at the words of `Rel.Programs.tex` (owner R 12-18, option D): the state `((p, q), k)`,
`T = [arb, step]°` with (10.9) and the digit budget, `H` the least `X = T F(X) [nil, cons]`, `P` the states the
recursion reaches, `U` the inputs `[0, 2¹⁶)`. `H` is here and not in `Tex.lean`: `hyloL` runs on no demand. -/

namespace Rel.Programs.tex
open Rel Rel.Prog Rel.Prelude

/-- tex-defn: `H ≜ ⦇[arb, step]⦈°`, the least `X = T F(X) [nil, cons]` -/
noncomputable def H : Ix ⟶ Num.L := hyloL T [nil, cons]
/-- the inputs `[0, 2¹⁶)` -/
def U : Num ⟶ Num := range 0 65535
/-- tex-defn: `R ≜ length ≤ length°` -/
def R : Num.L ⟶ Num.L := Row.length ≫ leq Len.U ≫ Row.length°

/-- `H` is a fixed point of its body: `T F(H) [nil, cons] = H` (`mu_fix`) -/
theorem texH : T ≫ [inl, (𝟙 × H) ≫ inr] ≫ [nil, cons] = H :=
  Core.Rel.mu_fix (φ := fun (X : Ix ⟶ Num.L) => T ≫ [inl, (𝟙 × X) ≫ inr] ≫ [nil, cons]) fun X Y h =>
    Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (Core.Rel.junc_mono le_rfl
      (Core.Rel.comp_mono (Core.Rel.rprodMap_mono le_rfl h) le_rfl)) le_rfl)

/-- `P` is coreflexive, a composite of domains -/
theorem texP1 : P ≤ 𝟙 :=
  le_trans (Core.Rel.comp_mono (domLeId _) (Core.Rel.comp_mono (domLeId _) (Core.Rel.comp_mono (domLeId _)
    (domLeId _)))) (by rw [Relation.eq_comp, Relation.eq_comp, Relation.eq_comp])

/-- `[nil, cons]` is injective -/
theorem texα : ([nil, cons] : Obj.one + (Num × Num.L) ⟶ Num.L)° ≫ [nil, cons] ≤ 𝟙 := by
  rintro (u | ⟨d, x⟩) (v | ⟨e, y⟩) ⟨l, h1, h2⟩ <;>
    simp_all [junc, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, cons, Core.Rel.graph, nilIff, flip, Relation.Comp]

/-- `R` pointwise: the first no longer than the second, both of at most 20 digits (`Len.U`) -/
theorem RIff (x y : Num.L.El) : R x y ↔ x.length ≤ y.length ∧ y.length ≤ 20 := by
  have hw : ∀ (l : Num.L.El) (v : Int64), (Row.length : Num.L ⟶ Obj.long) l v ↔ v.toInt = l.length :=
    fun l v => (lengthWord_iff (A := Num) l v).symm.trans eq_comm
  simp only [R, Len.U, Relation.Comp, flip, hw, leqRangeIff]
  constructor
  · rintro ⟨a, ha, b, ⟨-, ⟨-, h4⟩, h5⟩, hb⟩; omega
  · rintro ⟨h1, h2⟩
    refine ⟨Int64.ofInt x.length, Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.ofInt y.length,
      ?_, Int64.toInt_ofInt_of_le (by omega) (by omega)⟩
    rw [Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.toInt_ofInt_of_le (by omega) (by omega)]
    omega

/-- `R ⊔ 𝟙` is transitive -/
theorem texR : (R ⊔ 𝟙) ≫ (R ⊔ 𝟙) ≤ R ⊔ 𝟙 := by
  rintro x z ⟨y, h1 | rfl, h2 | rfl⟩
  · exact Or.inl ((RIff _ _).2 (by have := (RIff _ _).1 h1; have := (RIff _ _).1 h2; omega))
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr rfl

/-- a row of the arithmetic table is simple: `stepDen_iff` names its one value -/
theorem stepSimple (k : UInt8) : (Lang.stepDen k)° ≫ Lang.stepDen k ≤ 𝟙 := by
  rintro a b ⟨p, h1, h2⟩
  exact ((Lang.stepDen_iff k p a).1 h1).1.trans ((Lang.stepDen_iff k p b).1 h2).1.symm

/-- `interval` is simple: each component is a composite of simple rows -/
theorem texs : interval° ≫ interval ≤ 𝟙 := by
  have hx : ∀ (c : Obj.one ⟶ Num), c° ≫ c ≤ 𝟙 → ∀ (S : Num × Num ⟶ Num), S° ≫ S ≤ 𝟙 →
      (⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ c⟩ ≫ S : Num ⟶ Num)° ≫ (⟨⟨⊤ ≫ two, 𝟙⟩ ≫ Row.times, ⊤ ≫ c⟩ ≫ S) ≤ 𝟙 :=
    fun c hc S hS => Core.Allegory.simple_comp (C := Core.RelObj) (pairTopSimple (Core.Allegory.simple_comp
      (C := Core.RelObj) (Core.Rel.rpair_simple (topCompSimple (litOneSimple _)) (Core.Allegory.id_simple
        (C := Core.RelObj))) (stepSimple _)) hc) hS
  exact pairTopSimple (Core.Rel.rpair_simple (hx _ (litOneSimple _) _ (stepSimple _))
    (hx _ (litOneSimple _) _ (stepSimple _))) (litOneSimple _)

/-! ## Pointwise readings of the words at bounded operands -/

/-- `Row.lt` is the test `a < b` -/
theorem ltIff (a b : Int64) (c : (Num × Num).El) : (Row.lt : Num × Num ⟶ Num × Num) (a, b) c ↔ c = (a, b) ∧ a.toInt < b.toInt := by
  simp only [Row.lt]; unfold Lang.ordDen; simp [Core.Rel.graph, Lang.ltAt, Int64.lt_iff_toInt_lt, eq_comm]
  rintro rfl; rfl

/-- the literal words read as integer conditions -/
theorem lensIff (u : Unit) (a : Int64) : lens u a ↔ 0 ≤ a.toInt ∧ a.toInt ≤ 13 := by
  change (u, a) ∈ ({((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9), ((), 10), ((), 11), ((), 12), ((), 13)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

theorem digitIff (u : Unit) (a : Int64) : digit u a ↔ 0 ≤ a.toInt ∧ a.toInt ≤ 9 := by
  change (u, a) ∈ ({((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

theorem zeroIff (u : Unit) (a : Int64) : zeroN u a ↔ a.toInt = 0 := by
  change (u, a) ∈ ({((), 0)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

theorem oneIff (u : Unit) (a : Int64) : oneN u a ↔ a.toInt = 1 := by
  change (u, a) ∈ ({((), 1)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

theorem twoIff (u : Unit) (a : Int64) : two u a ↔ a.toInt = 2 := by
  change (u, a) ∈ ({((), 2)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

theorem tenIff (u : Unit) (a : Int64) : ten u a ↔ a.toInt = 10 := by
  change (u, a) ∈ ({((), 10)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

theorem wIff (u : Unit) (a : Int64) : w u a ↔ a.toInt = 131072 := by
  change (u, a) ∈ ({((), 131072)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

theorem thirteenIff (u : Unit) (a : Int64) : thirteen u a ↔ a.toInt = 13 := by
  change (u, a) ∈ ({((), 13)} : Set (Unit × Int64)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, ← Int64.toInt_inj, Int64.reduceToInt]
  all_goals omega

/-- `minus` where neither operand nor the difference reaches `±2⁶²`: the integer difference -/
theorem subIff (x c m : Int64) (hx : -2^61 < x.toInt ∧ x.toInt < 2^61) (hc : -2^61 < c.toInt ∧ c.toInt < 2^61) :
    Lang.stepDen Kernel.Ew.sub (x, c) m ↔ m.toInt = x.toInt - c.toInt := by
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  have hne : ∀ y : Int64, -2^62 < y.toInt → y ≠ Alg.nul := fun y hy e => by subst e; omega
  have hs : (x - c).toInt = x.toInt - c.toInt := by rw [Int64.toInt_sub]; simp only [Int.bmod]; split <;> omega
  rw [Lang.stepDen_iff]; simp only [Rel.Verify.Ew.intStep_sub, ite_eq_right (not_or.2 ⟨hne x (by omega), hne c (by omega)⟩),
    show (Kernel.Ew.sub == Kernel.Ew.add) = false from rfl, show (Kernel.Ew.sub == Kernel.Ew.sub) = true from rfl,
    ite_true, Bool.false_eq_true, ite_false, Int64.le_iff_toInt_le, show (0 : Int64).toInt = 0 from rfl]
  constructor
  · rintro ⟨rfl, -, -⟩; exact hs
  · intro h; have e : m = x - c := Int64.toInt_inj.1 (h.trans hs.symm)
    subst e; exact ⟨rfl, hne _ (by omega), by omega⟩

/-- `times` where the product stays inside `±2⁶²`: the integer product -/
theorem mulIff (x c m : Int64) (hx : -2^62 < x.toInt) (hc : -2^62 < c.toInt)
    (hb : -2^62 < x.toInt * c.toInt ∧ x.toInt * c.toInt < 2^62) :
    Lang.stepDen Kernel.Ew.mul (x, c) m ↔ m.toInt = x.toInt * c.toInt := by
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  have hne : ∀ y : Int64, -2^62 < y.toInt → y ≠ Alg.nul := fun y hy e => by subst e; omega
  have hs : (x * c).toInt = x.toInt * c.toInt := by rw [Int64.toInt_mul]; simp only [Int.bmod]; split <;> omega
  rw [Lang.stepDen_iff]; simp only [Rel.Verify.Ew.intStep_mul, ite_eq_right (not_or.2 ⟨hne x (by omega), hne c (by omega)⟩),
    show (Kernel.Ew.mul == Kernel.Ew.add) = false from rfl, show (Kernel.Ew.mul == Kernel.Ew.sub) = false from rfl,
    show (Kernel.Ew.mul == Kernel.Ew.mul) = true from rfl, ite_true, Bool.false_eq_true, ite_false, Rel.Verify.Ew.intStep_idiv]
  constructor
  · rintro ⟨rfl, -, -⟩; exact hs
  · intro h; have e : m = x * c := Int64.toInt_inj.1 (h.trans hs.symm)
    subst e; refine ⟨rfl, hne _ (by omega), ?_⟩
    by_cases h0 : x = 0
    · exact Or.inr h0
    · have h0' : x.toInt ≠ 0 := fun h' => h0 (Int64.toInt_inj.1 (h'.trans rfl))
      left; rw [ite_eq_right (by rintro (h1 | h1 | h1) <;> [exact hne _ (by omega) h1; exact hne _ (by omega) h1; exact h0 h1]), hs,
        Int.mul_fdiv_cancel_left _ h0', Int64.ofInt_toInt]

/-- `stopT`: the interval holds `0` strictly, within the budget -/
theorem stopIff (s t : Ix.El) : stopT s t ↔ t = s ∧ s.1.1.toInt < 0 ∧ 0 < s.1.2.toInt ∧ 0 ≤ s.2.toInt ∧ s.2.toInt ≤ 13 := by
  have hl : ∀ (p q : (Num × Num).El), Lang.ordDen true Num p q ↔ q = p ∧ p.1.toInt < p.2.toInt := fun p q => ltIff p.1 p.2 q
  simp [stopT, dom, rel_den, rel_hom, hl, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff, zeroIff, lensIff]
  constructor
  · rintro ⟨⟨b, hb, h1, -⟩, ⟨a, ha, h2, -⟩, ⟨⟨e1, e2⟩, e3⟩, h4, -⟩
    exact ⟨⟨⟨e1.symm, e2.symm⟩, e3.symm⟩, by omega, by omega, h4⟩
  · rintro ⟨⟨⟨e1, e2⟩, e3⟩, h1, h2, h3, h4⟩
    exact ⟨⟨0, rfl, h1, rfl⟩, ⟨0, rfl, h2, rfl⟩, ⟨⟨e1.symm, e2.symm⟩, e3.symm⟩, ⟨h3, h4⟩, e3, ⟨e3 ▸ h3, e3 ▸ h4⟩, h3, h4⟩

/-- `unstep` spends one unit of the budget and emits a digit, whatever the interval -/
theorem unstepK {s t : Ix.El} {d : Int64} (h : unstep s (d, t)) :
    0 ≤ d.toInt ∧ d.toInt ≤ 9 ∧ 0 < s.2.toInt ∧ s.2.toInt ≤ 13 ∧ t.2.toInt = s.2.toInt - 1 := by
  have hl : ∀ (p q : (Num × Num).El), Lang.ordDen true Num p q ↔ q = p ∧ p.1.toInt < p.2.toInt := fun p q => ltIff p.1 p.2 q
  simp [unstep, back, dom, rel_den, rel_hom, hl, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff, zeroIff,
    lensIff, digitIff, oneIff, tenIff, wIff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨z, hz, hzk, -⟩⟩, ⟨⟨-, -⟩, ⟨o, ho, hko⟩⟩, -, -⟩
  have s3 := (subIff _ o _ (by omega) (by omega)).1 hko
  omega

/-- `unstep` at an interval inside `±2⁵⁰`: (10.9), `(p, q) ↦ (10p − wd, 10q − wd)`, the new `q` inside `(0, w)` -/
theorem unstepTo {s t : Ix.El} {d : Int64} (hp : -2^50 < s.1.1.toInt ∧ s.1.1.toInt < 2^50)
    (hq : -2^50 < s.1.2.toInt ∧ s.1.2.toInt < 2^50) (h : unstep s (d, t)) :
    0 ≤ d.toInt ∧ d.toInt ≤ 9 ∧ 0 < s.2.toInt ∧ s.2.toInt ≤ 13 ∧ t.1.1.toInt = 10 * s.1.1.toInt - 131072 * d.toInt ∧
      t.1.2.toInt = 10 * s.1.2.toInt - 131072 * d.toInt ∧ t.2.toInt = s.2.toInt - 1 ∧ 0 < t.1.2.toInt ∧
      t.1.2.toInt < 131072 := by
  have hl : ∀ (p q : (Num × Num).El), Lang.ordDen true Num p q ↔ q = p ∧ p.1.toInt < p.2.toInt := fun p q => ltIff p.1 p.2 q
  simp [unstep, back, dom, rel_den, rel_hom, hl, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff, zeroIff,
    lensIff, digitIff, oneIff, tenIff, wIff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨z, hz, hzk, -⟩⟩, ⟨⟨⟨a, b, ⟨⟨c, hc, ha⟩, ⟨e, he, hb⟩⟩, hab⟩,
    ⟨a', b', ⟨⟨c', hc', ha'⟩, ⟨e', he', hb'⟩⟩, hab'⟩⟩, ⟨o, ho, hko⟩⟩, ⟨z2, hz2, hzq, -⟩, ⟨w2, hw2, hqw, -⟩⟩
  have m1 := (mulIff c _ a (by omega) (by omega) (by rw [hc]; omega)).1 ha; rw [hc] at m1
  have m2 := (mulIff e _ b (by omega) (by omega) (by rw [he]; omega)).1 hb; rw [he] at m2
  have m3 := (mulIff c' _ a' (by omega) (by omega) (by rw [hc']; omega)).1 ha'; rw [hc'] at m3
  have m4 := (mulIff e' _ b' (by omega) (by omega) (by rw [he']; omega)).1 hb'; rw [he'] at m4
  have s1 := (subIff a b _ (by omega) (by omega)).1 hab
  have s2 := (subIff a' b' _ (by omega) (by omega)).1 hab'
  have s3 := (subIff _ o _ (by omega) (by omega)).1 hko
  omega

/-- `T` read on its two branches -/
theorem TInl {s : Ix.El} {u : Unit} (h : T s (Sum.inl u)) :
    s.1.1.toInt < 0 ∧ 0 < s.1.2.toInt ∧ 0 ≤ s.2.toInt ∧ s.2.toInt ≤ 13 := by
  rcases h with ⟨t, ht, -⟩ | ⟨v, -, hv⟩
  · exact ((stopIff s t).1 ht).2
  · simp [rel_hom, Core.Rel.inr, Core.Rel.graph] at hv

theorem TInr {s t : Ix.El} {d : Int64} (h : T s (Sum.inr (d, t))) : unstep s (d, t) := by
  rcases h with ⟨t', -, hv⟩ | ⟨v, h1, hv⟩
  · simp [rel_hom, rel_den, Relation.Comp, Core.Rel.inl, Core.Rel.graph] at hv
  · simp [rel_hom, Core.Rel.inr, Core.Rel.graph] at hv; exact hv ▸ h1

/-- every list `H` relates a state to is within its digit budget -/
theorem Hlen : H ≤ fun s x => (x.length : Int) ≤ s.2.toInt := by
  refine Core.Rel.mu_le (φ := fun (X : Ix ⟶ Num.L) => T ≫ [inl, (𝟙 × X) ≫ inr] ≫ [nil, cons]) ?_
  rintro s x ⟨v, hT, v', hF, hα⟩
  rcases v with u | ⟨d, t⟩ <;> rcases v' with u' | ⟨d', y⟩ <;>
    simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, nilIff, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.rprodMap] at hF hα
  · subst hα; have := TInl hT; simp; omega
  · obtain ⟨rfl, hy⟩ := hF; subst hα
    have := unstepK (TInr hT); simp; omega

/-- (10.4d) `hr`: a stop never loses to a digit, every answer being within the budget `≤ 13` -/
theorem texr : (((inl : Obj.one ⟶ Obj.one + (Num × Ix))° ≫ (⊤ : Num × Ix ⟶ Obj.one)° ≫ (inr : Num × Ix ⟶ Obj.one + (Num × Ix))) ⊓ T° ≫ T) ≫
      ([inl, (𝟙 × H) ≫ inr] : Obj.one + (Num × Ix) ⟶ Obj.one + (Num × Num.L)) ≫ [nil, cons] ≤
        ([inl, (𝟙 × H) ≫ inr] : Obj.one + (Num × Ix) ⟶ Obj.one + (Num × Num.L)) ≫ [nil, cons] ≫ (R ⊔ 𝟙) := by
  rintro v x ⟨v'', ⟨⟨u, hu, ⟨d, t⟩, -, hv⟩, s, hs1, hs2⟩, w', hF, hα⟩
  simp [rel_hom, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip] at hu hv
  subst hu hv
  rcases w' with u' | ⟨d', y⟩ <;>
    simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, nilIff, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.rprodMap] at hF hα
  obtain ⟨rfl, hy⟩ := hF; subst hα
  have hk := unstepK (TInr hs2); have hl := Hlen t y hy
  refine ⟨Sum.inl u, by simp [rel_hom, Core.Rel.junc, Core.Rel.inl, Core.Rel.graph, Relation.Comp], [], ?_, Or.inl ((RIff _ _).2 ?_)⟩
  · simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, nilIff, Core.Rel.inl, Core.Rel.inr]
  · simp; omega

/-- (10.4d) `hp`: `cons` is monotone in `R` on the lists `H` reaches -/
theorem texp : ([inl, (𝟙 × ((R ⊔ 𝟙)° ⊓ H° ≫ H)) ≫ inr] ⊓ [inl, (𝟙 × H°) ≫ inr] ≫ T° ≫ P ≫ T ≫ [inl, (𝟙 × H) ≫ inr]) ≫
      ([nil, cons] : Obj.one + (Num × Num.L) ⟶ Num.L) ≤ [nil, cons] ≫ (R ⊔ 𝟙)° := by
  rintro w x' ⟨w', ⟨h1, u, h2, s, h3, s', hP, v, h4, h5⟩, hα⟩
  rcases w with a | ⟨d, y⟩ <;> rcases w' with a' | ⟨d', y'⟩ <;>
    simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, nilIff, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.rprodMap, flip] at h1 h2 hα ⊢
  · exact Or.inr hα
  · obtain ⟨rfl, hR | rfl, -⟩ := h1
    · obtain ⟨a, b, c, hy, rfl⟩ := h2; subst hα
      have hk := unstepK (TInr h3); have hl := Hlen _ _ hy; have hr := (RIff _ _).1 hR
      exact Or.inl ((RIff _ _).2 (by simp; omega))
    · exact Or.inr hα

/-- `minus` never wraps: its overflow test makes the word the integer difference -/
theorem subTo {x c m : Int64} (h : Lang.stepDen Kernel.Ew.sub (x, c) m) : m.toInt = x.toInt - c.toInt := by
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  rw [Lang.stepDen_iff] at h
  simp only [Rel.Verify.Ew.intStep_sub, show (Kernel.Ew.sub == Kernel.Ew.add) = false from rfl,
    show (Kernel.Ew.sub == Kernel.Ew.sub) = true from rfl, ite_true, Bool.false_eq_true, ite_false, Int64.le_iff_toInt_le,
    show (0 : Int64).toInt = 0 from rfl] at h
  obtain ⟨rfl, hn, hs⟩ := h
  by_cases hx : x = Alg.nul ∨ c = Alg.nul
  · rw [if_pos hx] at hn; exact absurd rfl hn
  · rw [if_neg hx] at hs ⊢
    have := Int64.toInt_lt x; have := Int64.le_toInt x; have := Int64.toInt_lt c; have := Int64.le_toInt c
    rw [Int64.toInt_sub] at hs ⊢; simp only [Int.bmod] at hs ⊢; split at hs <;> split <;> omega

theorem widIff (a b : Int64) : wid a b ↔ (a, b) ∈ ({(0, 20000000000000), (1, 2000000000000), (2, 200000000000), (3, 20000000000), (4, 2000000000), (5, 200000000), (6, 20000000), (7, 2000000), (8, 200000), (9, 20000), (10, 2000), (11, 200), (12, 20), (13, 2)} : Set (Int64 × Int64)) := Iff.rfl

/-- `wid k = 2·10^(13−k)`, read as the bounds `hP` needs -/
theorem widBound {a b : Int64} (h : wid a b) : 0 ≤ a.toInt ∧ a.toInt ≤ 13 ∧ 0 < b.toInt ∧ b.toInt ≤ 20000000000000 := by
  rw [widIff] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, ← Int64.toInt_inj, Int64.reduceToInt] at h
  omega

/-- one digit spent: `wid (k − 1) = 10 · wid k` -/
theorem widStep {a b a' b' : Int64} (h : wid a b) (ha : a'.toInt = a.toInt - 1) (h0 : 0 < a.toInt)
    (hb : b'.toInt = 10 * b.toInt) : wid a' b' := by
  rw [widIff] at h ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, ← Int64.toInt_inj, Int64.reduceToInt] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, ← Int64.toInt_inj, Int64.reduceToInt]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h0 <;> rw [ha, hb, h1, h2] <;> first | decide | exact absurd h0 (by decide)

/-- `P` read forward: the budget, `0 < q < w` and the width `q − p = wid k` -/
theorem PTo {s t : Ix.El} (h : P s t) : t = s ∧ 0 ≤ s.2.toInt ∧ s.2.toInt ≤ 13 ∧ 0 < s.1.2.toInt ∧ s.1.2.toInt < 131072 ∧
    ∃ v : Int64, wid s.2 v ∧ v.toInt = s.1.2.toInt - s.1.1.toInt := by
  have hl : ∀ (p q : (Num × Num).El), Lang.ordDen true Num p q ↔ q = p ∧ p.1.toInt < p.2.toInt := fun p q => ltIff p.1 p.2 q
  simp [P, dom, rel_den, rel_hom, hl, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff, zeroIff, lensIff, wIff] at h
  rcases h with ⟨⟨h1, h2⟩, ⟨z, hz, hzq, -⟩, ⟨w2, hw2, hqw, -⟩, ⟨⟨e1, e2⟩, e3⟩, v, ⟨hv, hs⟩, -⟩
  exact ⟨Prod.ext (Prod.ext e1.symm e2.symm) e3.symm, h1, h2, by omega, by omega, v, hv, subTo hs⟩

/-- `P` built from its reading -/
theorem PMk {s : Ix.El} {v : Int64} (h1 : 0 ≤ s.2.toInt) (h2 : s.2.toInt ≤ 13) (h3 : 0 < s.1.2.toInt)
    (h4 : s.1.2.toInt < 131072) (hv : wid s.2 v) (he : v.toInt = s.1.2.toInt - s.1.1.toInt) : P s s := by
  have hl : ∀ (p q : (Num × Num).El), Lang.ordDen true Num p q ↔ q = p ∧ p.1.toInt < p.2.toInt := fun p q => ltIff p.1 p.2 q
  have hb := widBound hv
  have hs := (subIff s.1.2 s.1.1 v (by omega) (by omega)).2 he
  simp [P, dom, rel_den, rel_hom, hl, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff, zeroIff, lensIff, wIff]
  exact ⟨⟨h1, h2⟩, ⟨0, rfl, h3, rfl⟩, ⟨131072, rfl, h4, rfl⟩, v, hv, hs⟩

/-- (10.4d) `hP`: a state `P` admits steps only to states `P` admits — (10.9) scales the width by 10 as `wid` does -/
theorem texP : P ≫ T ≤ P ≫ T ≫ [inl, (𝟙 × P) ≫ inr] := by
  rintro s v ⟨s', hP, hT⟩
  obtain ⟨rfl, h1, h2, h3, h4, c, hc, he⟩ := PTo hP
  refine ⟨s', hP, v, hT, ?_⟩
  rcases v with u | ⟨d, t⟩
  · simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, Core.Rel.inl]
  · have hb := widBound hc
    obtain ⟨-, -, hk, -, e1, e2, e3, e4, e5⟩ := unstepTo (by omega) (by omega) (TInr hT)
    have h10 : (Int64.ofInt (10 * c.toInt)).toInt = 10 * c.toInt := Int64.toInt_ofInt_of_le (by omega) (by omega)
    have hP' := PMk (s := t) (by omega) (by omega) e4 e5 (widStep (b' := Int64.ofInt (10 * c.toInt)) hc e3 hk h10)
      (by omega)
    simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, Core.Rel.inr, Core.Rel.rprodMap]
    exact Or.inr hP'

/-- `interval` on `U`: `n ↦ ((2n − 1, 2n + 1), 13)` -/
theorem intervalTo {n : Int64} {s : Ix.El} (hn : 0 ≤ n.toInt ∧ n.toInt ≤ 65535) (h : interval n s) :
    s.1.1.toInt = 2 * n.toInt - 1 ∧ s.1.2.toInt = 2 * n.toInt + 1 ∧ s.2.toInt = 13 := by
  simp [interval, start, rel_den, rel_hom, Core.Rel.rpair, Relation.Comp, twoIff, oneIff, thirteenIff] at h
  rcases h with ⟨⟨⟨a, b, ⟨⟨c, hc, ha⟩, hb⟩, hab⟩, ⟨a', b', ⟨⟨c', hc', ha'⟩, hb'⟩, hab'⟩⟩, h13⟩
  have m1 := (mulIff c _ a (by omega) (by omega) (by rw [hc]; omega)).1 ha; rw [hc] at m1
  have m2 := (mulIff c' _ a' (by omega) (by omega) (by rw [hc']; omega)).1 ha'; rw [hc'] at m2
  have s1 := (subIff a b _ (by omega) (by omega)).1 hab
  obtain ⟨-, -, -, -, e⟩ := (Lang.stepDen_add_iff _ _ _).1 hab'
  have s2 : s.1.2.toInt = a'.toInt + b'.toInt := by
    rw [e, Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- (10.4d) `hU`: the inputs `U` start in `P` — width `2 = wid 13`, `0 < 2n + 1 < w` -/
theorem texU : U ≫ interval ≤ interval ≫ P := by
  rintro n s ⟨m, hU, hI⟩
  simp [U, rel_den, rel_hom, Core.Rel.corefl] at hU
  obtain ⟨rfl, hn⟩ := hU
  obtain ⟨e1, e2, e3⟩ := intervalTo hn hI
  have hw : wid s.2 2 := by
    rw [widIff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, ← Int64.toInt_inj, Int64.reduceToInt, e3]
    decide
  exact ⟨s, hI, PMk (by omega) (by omega) (by omega) (by omega) hw (by rw [show (2 : Int64).toInt = 2 from rfl]; omega)⟩

/-- (10.4d) `hi`: `round°` is `interval` then `inrange`, the decimals naming the reals in the open interval -/
theorem texi : intern° = interval ≫ inrange ≫ (Dec ≫ val)° := by
  have hc0 : inT ≤ 𝟙 := le_trans (Core.Rel.comp_mono (domLeId _) (domLeId _)) (by rw [Relation.eq_comp])
  have hc : ∀ a b, inT a b → b = a := fun a b h => (hc0 a b h).symm
  refine Core.Rel.ext fun n x => ?_
  simp [intern, round, inrange, rel_den, rel_hom, Core.Rel.rpair, Relation.Comp, flip, dom, Core.Rel.graph]
  constructor
  · rintro ⟨d, hD, a, b1, hv, a1, b, a2, b2, ⟨p, q, k, hI, hiv⟩, a3, b3, a4, b4, a5, b5, hT1, -⟩
    have e := hc _ _ hT1; simp only [Prod.mk.injEq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := e
    exact ⟨p, q, k, hI, a5, b5, ⟨a3, b3, a4, b4, hiv, a5, b5, a3, b3, a4, b4, hT1⟩, d, hD, hv⟩
  · rintro ⟨p, q, k, hI, a1, b2, ⟨a2, b3, a3, b4, hiv, a, b, a4, b5, a5, b6, hT⟩, d, hD, hv⟩
    have e := hc _ _ hT; simp only [Prod.mk.injEq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := e
    exact ⟨d, hD, a1, b2, hv, a4, b5, a5, b6, ⟨p, q, k, hI, hiv⟩, a4, b5, a5, b6, a1, b2, hT, a4, b5, a5, b6, hT, p, q, k, hI, hiv⟩

/-- (10.4d) `hHe`: on `P`, `H` has a set of answers — lists within the budget `≤ 13` are finitely many -/
theorem texHe : P ≤ dom (Λ H) := by
  have : Finite Int64 := Finite.of_injective (fun x : Int64 => x.toBitVec.toFin) fun a b h => Int64.toBitVec_inj.1 (BitVec.toFin_inj.1 h)
  rintro s t hP
  obtain ⟨he, -, hk, -⟩ := PTo hP; subst he
  have hF : {x : Num.L.El | H t x}.Finite :=
    (List.finite_length_le Int64 13).subset fun x hx => by have := Hlen t x hx; simp; omega
  refine ⟨rfl, hF.toFinset, ?_, ?_⟩ <;> exact (Rel.Lang.lamSet_iff H t _).2 fun b => by simp

/-- companion (10.4d) `tex-laws` at the interval state: `texLaws` with the premises proved here discharged; the rest
    (`hT`) is its open obligation. -/
theorem texLawsState (hT : P ≫ Λ H ≫ est R ≤ P ≫ Λ (inrange ≫ (Dec ≫ val)°) ≫ est R) :
    U ≫ interval ≫ Core.Rel.mu (fun X => Λ T ≫ est Q ≫ [inl, (𝟙 × X) ≫ inr] ≫ [nil, cons]) ≤ Λ (intern°) ≫ est R :=
  Aop.texLaws T Q [nil, cons] H R interval inrange (Dec ≫ val) intern U P texU texP1 texP texHe texH texR texp texα rfl texr hT texi texs

end Rel.Programs.tex
