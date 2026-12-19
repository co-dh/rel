module public import Rel.Programs.Tex
public import Rel.Programs.Aop.A10_4_Tex
public import Rel.Lang.PreludeLeanDen
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith public meta import Rel.Programs.Tex public meta import Rel.Programs.Aop.A10_4_Tex public meta import Rel.Lang.PreludeLeanDen public meta import Mathlib.Data.Set.Finite.List public meta import Mathlib.Tactic.Ring public meta import Mathlib.Tactic.Linarith @[expose] public section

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

/-- `plus` where neither operand reaches `±2⁶¹`: the integer sum -/
theorem addIff (x c m : Int64) (hx : -2^61 < x.toInt ∧ x.toInt < 2^61) (hc : -2^61 < c.toInt ∧ c.toInt < 2^61) :
    Lang.stepDen Kernel.Ew.add (x, c) m ↔ m.toInt = x.toInt + c.toInt := by
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  have hne : ∀ y : Int64, -2^62 < y.toInt → y ≠ Alg.nul := fun y hy e => by subst e; omega
  have hs : (x + c).toInt = x.toInt + c.toInt := by rw [Int64.toInt_add]; simp only [Int.bmod]; split <;> omega
  rw [Lang.stepDen_add_iff]
  constructor
  · rintro ⟨-, -, -, -, rfl⟩; exact hs
  · intro h; exact ⟨hne x (by omega), hne c (by omega), by omega, by omega, Int64.toInt_inj.1 (h.trans hs.symm)⟩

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

/-! ## Readings of the reals: `lt`, `inrange`, `shift`, `val` -/

theorem ordIff (p q : (Num × Num).El) : Lang.ordDen true Num p q ↔ q = p ∧ p.1.toInt < p.2.toInt := ltIff p.1 p.2 q

/-- `lt` by cross-multiplication, where the products stay inside `±2⁶²` -/
theorem ltRIff (a b : Real.El) (c : (Real × Real).El) (ha : -2^62 < a.1.toInt ∧ -2^62 < a.2.toInt)
    (hb : -2^62 < b.1.toInt ∧ -2^62 < b.2.toInt) (h1 : -2^62 < a.1.toInt * b.2.toInt ∧ a.1.toInt * b.2.toInt < 2^62)
    (h2 : -2^62 < b.1.toInt * a.2.toInt ∧ b.1.toInt * a.2.toInt < 2^62) :
    lt (a, b) c ↔ c = (a, b) ∧ a.1.toInt * b.2.toInt < b.1.toInt * a.2.toInt := by
  obtain ⟨⟨c11, c12⟩, c21, c22⟩ := c
  simp [lt, dom, rel_den, rel_hom, ordIff, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff]
  constructor
  · rintro ⟨e, x, y, ⟨hx, hy⟩, hxy, -⟩
    exact ⟨⟨⟨e.1.1.symm, e.1.2.symm⟩, e.2.1.symm, e.2.2.symm⟩, by
      rw [← (mulIff _ _ x ha.1 hb.2 h1).1 hx, ← (mulIff _ _ y hb.1 ha.2 h2).1 hy]; exact hxy⟩
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, h⟩
    have hx := (mulIff a.1 b.2 (a.1 * b.2) ha.1 hb.2 h1).2 (by
      rw [Int64.toInt_mul]; simp only [Int.bmod]; split <;> omega)
    have hy := (mulIff b.1 a.2 (b.1 * a.2) hb.1 ha.2 h2).2 (by
      rw [Int64.toInt_mul]; simp only [Int.bmod]; split <;> omega)
    refine ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, _, _, ⟨hx, hy⟩, ?_, hx, hy⟩
    rw [(mulIff _ _ _ ha.1 hb.2 h1).1 hx, (mulIff _ _ _ hb.1 ha.2 h2).1 hy]; exact h

/-- `shift (d, (m, D)) = (d·D + m, 10·D)` on bounded words -/
theorem shiftIff (d : Int64) (r r' : Real.El) (hd : 0 ≤ d.toInt ∧ d.toInt ≤ 9) (hr : 0 ≤ r.1.toInt ∧ r.1.toInt < 2^50)
    (hD : 0 < r.2.toInt ∧ r.2.toInt < 2^50) :
    shift (d, r) r' ↔ r'.1.toInt = d.toInt * r.2.toInt + r.1.toInt ∧ r'.2.toInt = 10 * r.2.toInt := by
  have hb : 0 ≤ d.toInt * r.2.toInt ∧ d.toInt * r.2.toInt ≤ 9 * r.2.toInt :=
    ⟨Int.mul_nonneg hd.1 (by omega), Int.mul_le_mul_of_nonneg_right hd.2 (by omega)⟩
  have hdD : (d * r.2).toInt = d.toInt * r.2.toInt := by rw [Int64.toInt_mul]; simp only [Int.bmod]; split <;> omega
  have hten : (10 * r.2).toInt = 10 * r.2.toInt := by rw [Int64.toInt_mul, show (10 : Int64).toInt = 10 from rfl]; simp only [Int.bmod]; split <;> omega
  simp [shift, rel_den, rel_hom, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff, tenIff]
  constructor
  · rintro ⟨⟨a, ha, hadd⟩, t, ht, hm⟩
    have m1 := (mulIff d r.2 a (by omega) (by omega) (by omega)).1 ha
    have a1 := (addIff a r.1 _ (by omega) (by omega)).1 hadd
    have m2 := (mulIff t r.2 _ (by omega) (by omega) (by rw [ht]; omega)).1 hm; rw [ht] at m2
    omega
  · rintro ⟨e1, e2⟩
    refine ⟨⟨d * r.2, (mulIff d r.2 _ (by omega) (by omega) (by omega)).2 hdD, (addIff _ r.1 _ (by omega) (by omega)).2
      (by omega)⟩, 10, rfl, (mulIff 10 r.2 _ (by decide) (by omega) (by
        rw [show (10 : Int64).toInt = 10 from rfl]; omega)).2 (by rw [show (10 : Int64).toInt = 10 from rfl]; omega)⟩

/-- `val [] = 0/1` -/
theorem valNil (r : Real.El) : val [] r ↔ r.1.toInt = 0 ∧ r.2.toInt = 1 := by
  rw [val, foldR_iff, List.foldr_nil]
  simp [zero, rel_den, rel_hom, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, zeroIff, oneIff]

/-- `val (d :: x) = shift (d, val x)` -/
theorem valCons (d : Int64) (x : Num.L.El) (r : Real.El) : val (d :: x) r ↔ ∃ r', val x r' ∧ shift (d, r') r := by
  simp only [val, foldR_iff, List.foldr_cons]

/-- a decimal of at most 13 digits `0…9` is worth `m/10ⁿ` with `0 ≤ m < 10ⁿ`, `n` its length -/
theorem valB : ∀ (x : Num.L.El) (r : Real.El), (∀ d ∈ x, 0 ≤ d.toInt ∧ d.toInt ≤ 9) → x.length ≤ 13 → val x r →
    r.2.toInt = 10 ^ x.length ∧ 0 ≤ r.1.toInt ∧ r.1.toInt < r.2.toInt
  | [], r, _, _, h => by have := (valNil r).1 h; simp; omega
  | d :: x, r, hd, hl, h => by
    obtain ⟨r', hv, hs⟩ := (valCons d x r).1 h
    have hd0 := hd d (List.mem_cons_self ..)
    obtain ⟨e2, e1, e3⟩ := valB x r' (fun c hc => hd c (List.mem_cons_of_mem _ hc)) (by simp at hl; omega) hv
    have hp : (10 : Int) ^ x.length ≤ 10 ^ 12 := by
      have := Nat.pow_le_pow_right (by decide : 10 > 0) (show x.length ≤ 12 by simp at hl; omega); exact_mod_cast this
    have hp0 : (0 : Int) < 10 ^ x.length := Int.pow_pos (by decide)
    obtain ⟨f1, f2⟩ := (shiftIff d r' r hd0 ⟨e1, by omega⟩ ⟨by omega, by omega⟩).1 hs
    have hb : d.toInt * r'.2.toInt ≤ 9 * r'.2.toInt := Int.mul_le_mul_of_nonneg_right hd0.2 (by omega)
    have hb0 : 0 ≤ d.toInt * r'.2.toInt := Int.mul_nonneg hd0.1 (by omega)
    refine ⟨by rw [f2, e2, List.length_cons, pow_succ]; omega, by omega, by omega⟩

/-- every decimal of at most 13 digits `0…9` has a value -/
theorem valE : ∀ (x : Num.L.El), (∀ d ∈ x, 0 ≤ d.toInt ∧ d.toInt ≤ 9) → x.length ≤ 13 → ∃ r, val x r
  | [], _, _ => ⟨(0, 1), (valNil _).2 ⟨rfl, rfl⟩⟩
  | d :: x, hd, hl => by
    have hd0 := hd d (List.mem_cons_self ..)
    have hx : ∀ c ∈ x, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := fun c hc => hd c (List.mem_cons_of_mem _ hc)
    have hl' : x.length ≤ 13 := by simp at hl; omega
    obtain ⟨r', hv⟩ := valE x hx hl'
    obtain ⟨e2, e1, e3⟩ := valB x r' hx hl' hv
    have hp : (10 : Int) ^ x.length ≤ 10 ^ 12 := by
      have := Nat.pow_le_pow_right (by decide : 10 > 0) (show x.length ≤ 12 by simp at hl; omega); exact_mod_cast this
    have hb : d.toInt * r'.2.toInt ≤ 9 * r'.2.toInt := Int.mul_le_mul_of_nonneg_right hd0.2 (by omega)
    have hb0 : 0 ≤ d.toInt * r'.2.toInt := Int.mul_nonneg hd0.1 (by omega)
    have h1 : (d * r'.2).toInt = d.toInt * r'.2.toInt := by rw [Int64.toInt_mul]; simp only [Int.bmod]; split <;> omega
    have h2 : (d * r'.2 + r'.1).toInt = d.toInt * r'.2.toInt + r'.1.toInt := by
      rw [Int64.toInt_add, h1]; simp only [Int.bmod]; split <;> omega
    have h3 : (10 * r'.2).toInt = 10 * r'.2.toInt := by
      rw [Int64.toInt_mul, show (10 : Int64).toInt = 10 from rfl]; simp only [Int.bmod]; split <;> omega
    exact ⟨(d * r'.2 + r'.1, 10 * r'.2), (valCons d x _).2 ⟨r', hv, (shiftIff d r' _ hd0 ⟨e1, by omega⟩
      ⟨by omega, by omega⟩).2 ⟨h2, h3⟩⟩⟩

/-- `inrange`: `p/w < m/D < q/w` by cross-multiplication, for a value `m/D` with `0 ≤ m < D ≤ 10¹³` and
    `p·D`, `q·D` inside `±2⁶²` -/
theorem inrIff (s : Ix.El) (r : Real.El) (hr : 0 ≤ r.1.toInt ∧ r.1.toInt < r.2.toInt ∧ r.2.toInt ≤ 10 ^ 13)
    (hp : -2^62 < s.1.1.toInt * r.2.toInt ∧ s.1.1.toInt * r.2.toInt < 2^62 ∧ -2^62 < s.1.1.toInt)
    (hq : -2^62 < s.1.2.toInt * r.2.toInt ∧ s.1.2.toInt * r.2.toInt < 2^62 ∧ -2^62 < s.1.2.toInt) :
    inrange s r ↔ s.1.1.toInt * r.2.toInt < r.1.toInt * 131072 ∧ r.1.toInt * 131072 < s.1.2.toInt * r.2.toInt := by
  simp [inrange, iv, inT, dom, rel_den, rel_hom, Core.Rel.rpair, Core.Rel.graph, Relation.Comp, Prod.ext_iff, wIff]
  have hw : ∀ b : Int64, b.toInt = 131072 → -2^62 < r.1.toInt * b.toInt ∧ r.1.toInt * b.toInt < 2^62 := fun b hb => by
    rw [hb]; omega
  constructor
  · rintro ⟨b, b1, ⟨hb, hb1⟩, ⟨a, b2, a1, b3, h1⟩, ⟨a', b', a1', b2', h2⟩⟩
    have l1 := ((ltRIff (s.1.1, b) r _ ⟨hp.2.2, show -2^62 < b.toInt by omega⟩ ⟨by omega, by omega⟩ ⟨hp.1, hp.2.1⟩ (hw b hb)).1 h1).2
    have l2 := ((ltRIff r (s.1.2, b1) _ ⟨by omega, by omega⟩ ⟨hq.2.2, show -2^62 < b1.toInt by omega⟩ (hw b1 hb1) ⟨hq.1, hq.2.1⟩).1 h2).2
    simp only [hb, hb1] at l1 l2; exact ⟨l1, l2⟩
  · rintro ⟨l1, l2⟩
    have hb : (131072 : Int64).toInt = 131072 := rfl
    refine ⟨131072, 131072, ⟨hb, hb⟩, ⟨_, _, _, _, ((ltRIff (s.1.1, 131072) r _ ⟨hp.2.2, by simp only [hb]; omega⟩
      ⟨by omega, by omega⟩ ⟨hp.1, hp.2.1⟩ (hw _ hb)).2 ⟨rfl, by simp only [hb]; exact l1⟩)⟩, ⟨_, _, _, _,
      ((ltRIff r (s.1.2, 131072) _ ⟨by omega, by omega⟩ ⟨hq.2.2, by simp only [hb]; omega⟩ (hw _ hb) ⟨hq.1, hq.2.1⟩).2
        ⟨rfl, by simp only [hb]; exact l2⟩)⟩⟩

/-- `H` unfolded once (`texH`): a stop answers `[]`, a step `d` answers `d` before the next state's answer -/
theorem HIff (s : Ix.El) (x : Num.L.El) : H s x ↔ (x = [] ∧ T s (Sum.inl ())) ∨
    ∃ d x' t, x = d :: x' ∧ T s (Sum.inr (d, t)) ∧ H t x' := by
  conv_lhs => rw [← texH]
  constructor
  · rintro ⟨v, hT, v', hF, hα⟩
    rcases v with u | ⟨d, t⟩ <;> rcases v' with u' | ⟨d', y⟩ <;>
      simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, nilIff, Core.Rel.inl, Core.Rel.inr,
        Core.Rel.rprodMap] at hF hα
    · exact Or.inl ⟨hα, hT⟩
    · obtain ⟨rfl, hy⟩ := hF; exact Or.inr ⟨d, y, t, hα, hT, hy⟩
  · rintro (⟨rfl, hT⟩ | ⟨d, x', t, rfl, hT, hx⟩)
    · exact ⟨_, hT, Sum.inl (), by simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, Core.Rel.inl],
        by simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, nilIff, Core.Rel.inl]⟩
    · refine ⟨_, hT, Sum.inr (d, x'), ?_, by simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, Core.Rel.inr]⟩
      simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, Core.Rel.inr, Core.Rel.rprodMap]
      exact Or.inr hx

/-- `wid k · 10ᵏ = 2·10¹³` -/
theorem widPow {a b : Int64} (h : wid a b) : b.toInt * 10 ^ a.toInt.toNat = 2 * 10 ^ 13 := by
  rw [widIff] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, ← Int64.toInt_inj, Int64.reduceToInt] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

/-- on `P`, `p·10ⁿ` and `q·10ⁿ` stay inside `±2⁶²` for `n` within the budget -/
theorem PBound {s : Ix.El} (hP : P s s) (n : Nat) (hn : (n : Int) ≤ s.2.toInt) :
    -2^62 < s.1.1.toInt * 10 ^ n ∧ s.1.1.toInt * 10 ^ n < 2^62 ∧ -2^62 < s.1.1.toInt ∧
    -2^62 < s.1.2.toInt * 10 ^ n ∧ s.1.2.toInt * 10 ^ n < 2^62 ∧ -2^62 < s.1.2.toInt ∧ (10 : Int) ^ n ≤ 10 ^ 13 := by
  obtain ⟨-, h1, h2, h3, h4, v, hv, he⟩ := PTo hP
  have hb := widBound hv; have hw := widPow hv
  have hD : (10 : Int) ^ n ≤ 10 ^ s.2.toInt.toNat := by
    have := Nat.pow_le_pow_right (by decide : 10 > 0) (show n ≤ s.2.toInt.toNat by omega); exact_mod_cast this
  have hD13 : (10 : Int) ^ s.2.toInt.toNat ≤ 10 ^ 13 := by
    have := Nat.pow_le_pow_right (by decide : 10 > 0) (show s.2.toInt.toNat ≤ 13 by omega); exact_mod_cast this
  have hD0 : (0 : Int) < 10 ^ n := Int.pow_pos (by decide)
  have k1 : v.toInt * 10 ^ n ≤ 2 * 10 ^ 13 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by omega, by nlinarith, by nlinarith, by omega, by omega⟩

/-- one step keeps `P`: (10.9) scales the width by 10 as `wid` does -/
theorem PStep {s t : Ix.El} {d : Int64} (hP : P s s) (hT : T s (Sum.inr (d, t))) : P t t := by
  obtain ⟨-, h1, h2, h3, h4, c, hc, he⟩ := PTo hP
  have hb := widBound hc
  obtain ⟨-, -, hk, -, e1, e2, e3, e4, e5⟩ := unstepTo (by omega) (by omega) (TInr hT)
  have h10 : (Int64.ofInt (10 * c.toInt)).toInt = 10 * c.toInt := Int64.toInt_ofInt_of_le (by omega) (by omega)
  exact PMk (s := t) (by omega) (by omega) e4 e5 (widStep (b' := Int64.ofInt (10 * c.toInt)) hc e3 hk h10) (by omega)

/-- (10.4d) `hP`: a state `P` admits steps only to states `P` admits — (10.9) scales the width by 10 as `wid` does -/
theorem texP : P ≫ T ≤ P ≫ T ≫ [inl, (𝟙 × P) ≫ inr] := by
  rintro s v ⟨s', hP, hT⟩
  obtain ⟨rfl, -⟩ := PTo hP
  refine ⟨s', hP, v, hT, ?_⟩
  rcases v with u | ⟨d, t⟩
  · simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, Core.Rel.inl]
  · simp [rel_hom, rel_den, Core.Rel.junc, Core.Rel.graph, Relation.Comp, Core.Rel.inr, Core.Rel.rprodMap]
    exact Or.inr (PStep hP hT)

/-- `Dec` pointwise: a coreflexive on decimals of at most 13 digits `0…9` -/
theorem DecIff (x y : Num.L.El) : Dec x y ↔ y = x ∧ (∀ d ∈ x, 0 ≤ d.toInt ∧ d.toInt ≤ 9) ∧ x.length ≤ 13 := by
  have hw : ∀ (l : Num.L.El) (v : Int64), (Row.length : Num.L ⟶ Obj.long) l v ↔ v.toInt = l.length :=
    fun l v => (lengthWord_iff (A := Num) l v).symm.trans eq_comm
  have hd : ∀ d e : Int64, (𝟙 ⊓ digit° ≫ digit) d e ↔ e = d ∧ 0 ≤ d.toInt ∧ d.toInt ≤ 9 := fun d e => by
    simp only [Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, digitIff]
    constructor
    · rintro ⟨rfl, -, h, -⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, (), h, h⟩
  have hl : ∀ x b : List Int64, List.Forall₂ (𝟙 ⊓ digit° ≫ digit) x b ↔ b = x ∧ ∀ d ∈ x, 0 ≤ d.toInt ∧ d.toInt ≤ 9 := by
    intro x; induction x with
    | nil => intro b; cases b <;> simp
    | cons a x ih =>
      intro b; rcases b with _ | ⟨c, b⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
      · rw [List.forall₂_cons, hd, ih, List.cons.injEq, List.forall_mem_cons]
        exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  simp only [Dec, dom, ran]; unfold L
  simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, hw, lensIff]
  constructor
  · rintro ⟨b, hb, rfl, b1, ⟨b2, h2, rfl, -, h13, -⟩, -⟩
    obtain ⟨rfl, h⟩ := (hl x b).1 hb
    exact ⟨rfl, h, by omega⟩
  · rintro ⟨hyx, h, h13⟩
    subst hyx
    have e := Int64.toInt_ofInt_of_le (n := (y.length : Int)) (by omega) (by omega)
    exact ⟨y, (hl y y).2 ⟨rfl, h⟩, rfl, _, ⟨_, e, rfl, (), ⟨by omega, by omega⟩, by omega, by omega⟩,
      ⟨_, e, rfl, (), ⟨by omega, by omega⟩, by omega, by omega⟩⟩

/-- (10.4d) every answer of `H` on `P` is a decimal within the budget whose value lies in the state's interval -/
theorem HSound : ∀ (x : Num.L.El) (s : Ix.El), P s s → H s x →
    (∀ d ∈ x, 0 ≤ d.toInt ∧ d.toInt ≤ 9) ∧ (x.length : Int) ≤ s.2.toInt ∧ ∃ r, val x r ∧ inrange s r
  | [], s, hP, hH => by
    have hl := Hlen s [] hH
    rcases (HIff s []).1 hH with ⟨-, hT⟩ | ⟨d, x', t, h, -⟩
    · obtain ⟨h1, h2, -, -⟩ := TInl hT
      obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := PBound hP 0 (by simp at hl ⊢; omega)
      simp only [pow_zero, Int.mul_one] at b1 b2 b4 b5
      have e1 : ((0, 1) : Real.El).1.toInt = 0 := rfl
      have e2 : ((0, 1) : Real.El).2.toInt = 1 := rfl
      refine ⟨by simp, hl, (0, 1), (valNil _).2 ⟨e1, e2⟩, (inrIff s (0, 1) ⟨by omega, by omega, by omega⟩
        ⟨by rw [e2]; omega, by rw [e2]; omega, b3⟩ ⟨by rw [e2]; omega, by rw [e2]; omega, b6⟩).2 ⟨?_, ?_⟩⟩ <;>
        rw [e1, e2] <;> omega
    · cases h
  | d :: x', s, hP, hH => by
    have hl := Hlen s _ hH
    rcases (HIff s _).1 hH with ⟨h, -⟩ | ⟨d', x'', t, h, hT, hx⟩
    · cases h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      obtain ⟨-, h1, h2, h3, h4, v, hv, he⟩ := PTo hP
      have hb := widBound hv
      obtain ⟨hd0, hd9, hk, hk13, f1, f2, f3, f4, f5⟩ := unstepTo (by omega) (by omega) (TInr hT)
      have hPt := PStep hP hT
      obtain ⟨hdig, hlen, r', hv', hin'⟩ := HSound x' t hPt hx
      obtain ⟨g2, g1, g3⟩ := valB x' r' hdig (by omega) hv'
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := PBound hPt x'.length hlen
      obtain ⟨d1, d2, -, d4, d5, -, d7⟩ := PBound hP (x'.length + 1) (by simp at hl; omega)
      rw [← g2] at c1 c2 c4 c5 c7
      rw [pow_succ (10 : Int) x'.length, ← g2] at d1 d2 d4 d5 d7
      have I := (inrIff t r' ⟨g1, g3, c7⟩ ⟨c1, c2, c3⟩ ⟨c4, c5, c6⟩).1 hin'
      have hb0 : 0 ≤ d.toInt * r'.2.toInt := Int.mul_nonneg hd0 (by omega)
      have hb9 : d.toInt * r'.2.toInt ≤ 9 * r'.2.toInt := Int.mul_le_mul_of_nonneg_right hd9 (by omega)
      have m1 : (d * r'.2).toInt = d.toInt * r'.2.toInt := by rw [Int64.toInt_mul]; simp only [Int.bmod]; split <;> omega
      have m2 : (d * r'.2 + r'.1).toInt = d.toInt * r'.2.toInt + r'.1.toInt := by
        rw [Int64.toInt_add, m1]; simp only [Int.bmod]; split <;> omega
      have m3 : (10 * r'.2).toInt = 10 * r'.2.toInt := by
        rw [Int64.toInt_mul, show (10 : Int64).toInt = 10 from rfl]; simp only [Int.bmod]; split <;> omega
      have q1 : t.1.1.toInt * r'.2.toInt = 10 * (s.1.1.toInt * r'.2.toInt) - 131072 * (d.toInt * r'.2.toInt) := by
        rw [f1]; ring
      have q2 : t.1.2.toInt * r'.2.toInt = 10 * (s.1.2.toInt * r'.2.toInt) - 131072 * (d.toInt * r'.2.toInt) := by
        rw [f2]; ring
      have q3 : ∀ a : Int, a * (10 * r'.2.toInt) = 10 * (a * r'.2.toInt) := fun a => by ring
      have q4 : ∀ a : Int, a * (r'.2.toInt * 10) = 10 * (a * r'.2.toInt) := fun a => by ring
      simp only [q4] at d1 d2 d4 d5
      refine ⟨fun c hc => ?_, by rw [List.length_cons]; push_cast; omega, (d * r'.2 + r'.1, 10 * r'.2), (valCons d x' _).2 ⟨r', hv',
        (shiftIff d r' _ ⟨hd0, hd9⟩ ⟨g1, by omega⟩ ⟨by omega, by omega⟩).2 ⟨m2, m3⟩⟩, ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨hd0, hd9⟩
        · exact hdig c hc
      · have J := inrIff s (d * r'.2 + r'.1, 10 * r'.2)
        simp only [m2, m3, q3] at J
        refine (J ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩).2 ⟨?_, ?_⟩
        · have : (d.toInt * r'.2.toInt + r'.1.toInt) * 131072 = (131072 : Int) * (d.toInt * r'.2.toInt) + r'.1.toInt * 131072 := by ring
          omega
        · have : (d.toInt * r'.2.toInt + r'.1.toInt) * 131072 = (131072 : Int) * (d.toInt * r'.2.toInt) + r'.1.toInt * 131072 := by ring
          omega

/-- a state of `P` holding `0` stops: `[] ∈ H s` -/
theorem HStop {s : Ix.El} (hP : P s s) (hp : s.1.1.toInt < 0) : H s [] := by
  obtain ⟨-, h1, h2, h3, -⟩ := PTo hP
  refine (HIff s []).2 (Or.inl ⟨rfl, Or.inl ⟨s, (stopIff s s).2 ⟨rfl, hp, h3, h1, h2⟩, (), trivial, ?_⟩⟩)
  simp [rel_hom, Core.Rel.inl, Core.Rel.graph]

/-- tex_short (B&dM p.262): a decimal `y` within the budget whose value lies in the interval of `s ∈ P` is no shorter
    than some answer of `H` at `s`, given any answer `x` there (the digit `H` takes first) -/
theorem HShort : ∀ (y : Num.L.El) (s : Ix.El) (x : Num.L.El) (r : Real.El), P s s → H s x →
    (∀ d ∈ y, 0 ≤ d.toInt ∧ d.toInt ≤ 9) → (y.length : Int) ≤ s.2.toInt → val y r → inrange s r →
    ∃ z, H s z ∧ z.length ≤ y.length
  | [], s, x, r, hP, hx, _, hl, hv, hin => by
    obtain ⟨e1, e2⟩ := (valNil r).1 hv
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := PBound hP 0 (by simp at hl ⊢; omega)
    simp only [pow_zero, Int.mul_one] at b1 b2 b4 b5
    have I := (inrIff s r ⟨by omega, by omega, by omega⟩ ⟨by rw [e2]; omega, by rw [e2]; omega, b3⟩
      ⟨by rw [e2]; omega, by rw [e2]; omega, b6⟩).1 hin
    rw [e1, e2] at I
    exact ⟨[], HStop hP (by omega), le_refl _⟩
  | e :: y, s, x, r, hP, hx, hd, hl, hv, hin => by
    obtain ⟨r', hv', hs⟩ := (valCons e y r).1 hv
    have he := hd e (List.mem_cons_self ..)
    have hy : ∀ c ∈ y, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := fun c hc => hd c (List.mem_cons_of_mem _ hc)
    obtain ⟨-, h1, h2, h3, h4, v, hw, hwe⟩ := PTo hP
    have hb := widBound hw
    simp only [List.length_cons] at hl; push_cast at hl
    obtain ⟨g2, g1, g3⟩ := valB y r' hy (by omega) hv'
    have hD : (0 : Int) < r'.2.toInt := by rw [g2]; exact Int.pow_pos (by decide)
    have hD12 : r'.2.toInt ≤ 10 ^ 12 := by
      rw [g2]; have := Nat.pow_le_pow_right (by decide : 10 > 0) (show y.length ≤ 12 by omega); exact_mod_cast this
    obtain ⟨f1, f2⟩ := (shiftIff e r' r he ⟨g1, by omega⟩ ⟨hD, by omega⟩).1 hs
    by_cases hp : s.1.1.toInt < 0
    · exact ⟨[], HStop hP hp, Nat.zero_le _⟩
    rcases (HIff s x).1 hx with ⟨-, hT⟩ | ⟨d, x', t, -, hT, hx'⟩
    · exact absurd (TInl hT).1 hp
    obtain ⟨hd0, hd9, hk, hk13, u1, u2, u3, u4, u5⟩ := unstepTo (by omega) (by omega) (TInr hT)
    have hPt := PStep hP hT
    have g2r : r.2.toInt = 10 ^ (y.length + 1) := by rw [f2, g2, pow_succ]; ring
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := PBound hP (y.length + 1) (by omega)
    rw [← g2r] at d1 d2 d4 d5 d7
    have hC0 : 0 ≤ e.toInt * r'.2.toInt := Int.mul_nonneg he.1 (by omega)
    have hC9 : e.toInt * r'.2.toInt ≤ 9 * r'.2.toInt := Int.mul_le_mul_of_nonneg_right he.2 (by omega)
    have I := (inrIff s r ⟨by omega, by omega, d7⟩ ⟨d1, d2, d3⟩ ⟨d4, d5, d6⟩).1 hin
    rw [f1, f2] at I
    have k1 : s.1.1.toInt * (10 * r'.2.toInt) = 10 * (s.1.1.toInt * r'.2.toInt) := by ring
    have k2 : s.1.2.toInt * (10 * r'.2.toInt) = 10 * (s.1.2.toInt * r'.2.toInt) := by ring
    have k3 : (e.toInt * r'.2.toInt + r'.1.toInt) * 131072 = (131072 : Int) * (e.toInt * r'.2.toInt) + 131072 * r'.1.toInt := by ring
    have k4 : t.1.1.toInt * r'.2.toInt = 10 * (s.1.1.toInt * r'.2.toInt) - 131072 * (d.toInt * r'.2.toInt) := by
      rw [u1]; ring
    have k5 : t.1.2.toInt * r'.2.toInt = 10 * (s.1.2.toInt * r'.2.toInt) - 131072 * (d.toInt * r'.2.toInt) := by
      rw [u2]; ring
    rw [k1, k2, k3] at I
    rcases lt_trichotomy e.toInt d.toInt with hlt | heq | hgt
    · have m : (e.toInt + 1) * r'.2.toInt ≤ d.toInt * r'.2.toInt := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have m' : (e.toInt + 1) * r'.2.toInt = e.toInt * r'.2.toInt + r'.2.toInt := by ring
      have hneg : t.1.1.toInt < 0 := by
        by_contra hc
        have : 0 ≤ t.1.1.toInt * r'.2.toInt := Int.mul_nonneg (by omega) (by omega)
        omega
      exact ⟨[d], (HIff s _).2 (Or.inr ⟨d, [], t, rfl, hT, HStop hPt hneg⟩), by simp⟩
    · have hed : e = d := Int64.toInt_inj.1 heq
      subst hed
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := PBound hPt y.length (by omega)
      rw [← g2] at c1 c2 c4 c5 c7
      have J := (inrIff t r' ⟨g1, g3, c7⟩ ⟨c1, c2, c3⟩ ⟨c4, c5, c6⟩).2 ⟨by omega, by omega⟩
      obtain ⟨z, hz, hzl⟩ := HShort y t x' r' hPt hx' hy (by omega) hv' J
      exact ⟨e :: z, (HIff s _).2 (Or.inr ⟨e, z, t, rfl, hT, hz⟩), by simp; omega⟩
    · have m : (d.toInt + 1) * r'.2.toInt ≤ e.toInt * r'.2.toInt := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have m' : (d.toInt + 1) * r'.2.toInt = d.toInt * r'.2.toInt + r'.2.toInt := by ring
      have hq : t.1.2.toInt * r'.2.toInt < 131072 * r'.2.toInt := Int.mul_lt_mul_of_pos_right u5 hD
      omega

/-- `est Q` pointwise: a member of the set no member beats -/
theorem estIff {A : Obj} (Q : A ⟶ A) (S : A.P.El) (x : A.El) :
    est Q S x ↔ x ∈ (S : Finset A.El) ∧ ∀ c ∈ (S : Finset A.El), Q x c ∨ x = c := by
  simp [est, rel_den, rel_hom, Relation.Comp, flip, Lang.elemsDen, Core.Rel.graph, Lang.memDen, Obj.mem_elems]

/-- `val (d :: x)` adds `d·10^|x|` to the numerator of `val x` -/
theorem valConsTo {d : Int64} {x : Num.L.El} {r : Real.El} (hd : 0 ≤ d.toInt ∧ d.toInt ≤ 9)
    (hx : ∀ c ∈ x, 0 ≤ c.toInt ∧ c.toInt ≤ 9) (hl : x.length ≤ 12) (h : val (d :: x) r) :
    ∃ r', val x r' ∧ r.1.toInt = d.toInt * 10 ^ x.length + r'.1.toInt := by
  obtain ⟨r', hv', hs⟩ := (valCons d x r).1 h
  obtain ⟨g2, g1, g3⟩ := valB x r' hx (by omega) hv'
  have hD : r'.2.toInt ≤ 10 ^ 12 := by
    rw [g2]; have := Nat.pow_le_pow_right (by decide : 10 > 0) hl; exact_mod_cast this
  have hD0 : (0 : Int) < r'.2.toInt := by rw [g2]; exact Int.pow_pos (by decide)
  obtain ⟨f1, -⟩ := (shiftIff d r' r hd ⟨g1, by omega⟩ ⟨hD0, by omega⟩).1 hs
  exact ⟨r', hv', by rw [f1, g2]⟩

/-- (10.4d) every `interval n` of `U` holds a decimal of 5 digits, `m = ⌊(2n−1)·10⁵/w⌋ + 1`: its width `2·10⁵/w`
    exceeds `1/10⁵` -/
theorem texFive {n : Int64} (hn : 0 ≤ n.toInt ∧ n.toInt ≤ 65535) {s : Ix.El} (hs : interval n s) :
    ∃ y, Dec y y ∧ y.length = 5 ∧ ∃ r, val y r ∧ inrange s r := by
  obtain ⟨e1, e2, -⟩ := intervalTo hn hs
  generalize hm : ((2 * n.toInt - 1) * 100000 : Int) / (131072 : Int) + 1 = m
  have hM0 : 0 ≤ m := by omega
  have hM1 : m < 100000 := by omega
  have g : ∀ v : Int, 0 ≤ v → v ≤ 9 → (Int64.ofInt v).toInt = v := fun v h0 h9 =>
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  have ga := g (m / 10000) (by omega) (by omega); have gb := g (m / 1000 % 10) (by omega) (by omega)
  have gc := g (m / 100 % 10) (by omega) (by omega); have gd := g (m / 10 % 10) (by omega) (by omega)
  have ge := g (m % 10) (by omega) (by omega)
  let y : Num.L.El := [Int64.ofInt (m / 10000), Int64.ofInt (m / 1000 % 10), Int64.ofInt (m / 100 % 10),
    Int64.ofInt (m / 10 % 10), Int64.ofInt (m % 10)]
  have hy : ∀ c ∈ y, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := by
    simp only [y, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl) <;> omega
  obtain ⟨r, hv⟩ := valE y hy (by simp [y])
  obtain ⟨g2, g1, g3⟩ := valB y r hy (by simp [y]) hv
  have hd : ∀ v : Int, 0 ≤ v → v ≤ 9 → 0 ≤ (Int64.ofInt v).toInt ∧ (Int64.ofInt v).toInt ≤ 9 := fun v h0 h9 => by
    rw [g v h0 h9]; omega
  have m4 : ∀ c ∈ y.tail, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := fun c hc => hy c (List.mem_of_mem_tail hc)
  have m3 : ∀ c ∈ y.tail.tail, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := fun c hc => m4 c (List.mem_of_mem_tail hc)
  have m2 : ∀ c ∈ y.tail.tail.tail, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := fun c hc => m3 c (List.mem_of_mem_tail hc)
  have m1 : ∀ c ∈ y.tail.tail.tail.tail, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := fun c hc => m2 c (List.mem_of_mem_tail hc)
  have m0 : ∀ c ∈ y.tail.tail.tail.tail.tail, 0 ≤ c.toInt ∧ c.toInt ≤ 9 := fun c hc => m1 c (List.mem_of_mem_tail hc)
  obtain ⟨r1, v1, h1⟩ := valConsTo (hd (m / 10000) (by omega) (by omega)) m4 (by simp [y]) hv
  obtain ⟨r2, v2, h2⟩ := valConsTo (hd (m / 1000 % 10) (by omega) (by omega)) m3 (by simp [y]) v1
  obtain ⟨r3, v3, h3⟩ := valConsTo (hd (m / 100 % 10) (by omega) (by omega)) m2 (by simp [y]) v2
  obtain ⟨r4, v4, h4⟩ := valConsTo (hd (m / 10 % 10) (by omega) (by omega)) m1 (by simp [y]) v3
  obtain ⟨r5, v5, h5⟩ := valConsTo (hd (m % 10) (by omega) (by omega)) m0 (by simp [y]) v4
  obtain ⟨h6, -⟩ := (valNil r5).1 (by simpa [y] using v5)
  simp only [y, List.tail_cons, List.length_cons, List.length_nil, ga, gb, gc, gd, ge, pow_zero, Int.mul_one, Nat.zero_add, Nat.reduceAdd, Int.reducePow] at h1 h2 h3 h4 h5
  have q1 : (m / 1000 / 10 : Int) = m / 10000 := Int.ediv_ediv_of_nonneg (by decide)
  have q2 : (m / 100 / 10 : Int) = m / 1000 := Int.ediv_ediv_of_nonneg (by decide)
  have q3 : (m / 10 / 10 : Int) = m / 100 := Int.ediv_ediv_of_nonneg (by decide)
  have hr1 : r.1.toInt = m := by omega
  have hr2 : r.2.toInt = 100000 := by
    rw [g2]; simp only [y, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Int.reducePow]
  refine ⟨y, (DecIff y y).2 ⟨rfl, hy, by simp [y]⟩, rfl, r, hv, (inrIff s r ⟨by omega, by omega, by omega⟩
    ⟨by rw [hr2]; omega, by rw [hr2]; omega, by omega⟩ ⟨by rw [hr2]; omega, by rw [hr2]; omega, by omega⟩).2 ⟨?_, ?_⟩⟩ <;>
    rw [hr1, hr2] <;> clear h1 h2 h3 h4 h5 q1 q2 q3 g1 g2 g3 hy hd m0 m1 m2 m3 m4 ga gb gc gd ge <;> omega

/-- (10.4d) `hT`: on `P`, the shortest answer of `H` is a shortest decimal in the interval -/
theorem texT : P ≫ Λ H ≫ est R ≤ P ≫ Λ (inrange ≫ (Dec ≫ val)°) ≫ est R := by
  rintro s x ⟨s', hP, S, hS, hx⟩
  obtain ⟨rfl, -, hk13, -⟩ := PTo hP
  have hS' := Lang.lamSet_iff _ _ _ |>.1 hS
  obtain ⟨hxS, hmin⟩ := (estIff R S x).1 hx
  have hHx := (hS' x).1 hxS
  obtain ⟨hdx, hlx, r, hvx, hinx⟩ := HSound x s' hP hHx
  have : Finite Int64 := Finite.of_injective (fun x : Int64 => x.toBitVec.toFin) fun a b h => Int64.toBitVec_inj.1 (BitVec.toFin_inj.1 h)
  have hF : {y : Num.L.El | (inrange ≫ (Dec ≫ val)°) s' y}.Finite :=
    (List.finite_length_le Int64 13).subset fun y ⟨_, _, z, hz, _⟩ => ((DecIff y z).1 hz).2.2
  refine ⟨s', hP, hF.toFinset, (Lang.lamSet_iff _ _ _).2 (fun y => Set.Finite.mem_toFinset hF), (estIff R _ x).2 ⟨?_, ?_⟩⟩
  · exact (Set.Finite.mem_toFinset hF).2 ⟨r, hinx, x, (DecIff x x).2 ⟨rfl, hdx, by omega⟩, hvx⟩
  · intro c hc
    obtain ⟨r', hin', z, hz, hvz⟩ := (Set.Finite.mem_toFinset hF).1 hc
    obtain ⟨rfl, hdc, hlc⟩ := (DecIff c z).1 hz
    refine Or.inl ((RIff x z).2 ⟨?_, by omega⟩)
    by_cases hk : (z.length : Int) ≤ s'.2.toInt
    · obtain ⟨w, hw, hwl⟩ := HShort z s' x r' hP hHx hdc hk hvz hin'
      rcases hmin w ((hS' w).2 hw) with h | rfl
      · exact le_trans ((RIff x w).1 h).1 hwl
      · exact hwl
    · omega

/-- (10.4d) on `U` the shortest decimal in `interval n` has at most 5 digits (`texFive`), so the bound of 13 that
    `Dec` and the budget set never changes the answer -/
theorem texShortest {n : Int64} (hn : 0 ≤ n.toInt ∧ n.toInt ≤ 65535) {x : Num.L.El}
    (h : (interval ≫ Λ (inrange ≫ (Dec ≫ val)°) ≫ est R) n x) : x.length ≤ 5 := by
  obtain ⟨s, hs, S, hS, hx⟩ := h
  obtain ⟨y, hy, hl, r, hv, hin⟩ := texFive hn hs
  obtain ⟨-, hmin⟩ := (estIff R S x).1 hx
  rcases hmin y ((Lang.lamSet_iff _ _ _ |>.1 hS y).2 ⟨r, hin, y, hy, hv⟩) with h | rfl
  · exact hl ▸ ((RIff x y).1 h).1
  · exact hl.le

/-- companion (10.4d) `tex-laws` at the interval state: `texLaws` with every premise discharged -/
theorem texLawsState :
    U ≫ interval ≫ Core.Rel.mu (fun X => Λ T ≫ est Q ≫ [inl, (𝟙 × X) ≫ inr] ≫ [nil, cons]) ≤ Λ (intern°) ≫ est R :=
  Aop.texLaws T Q [nil, cons] H R interval inrange (Dec ≫ val) intern U P texU texP1 texP texHe texH texR texp texα rfl texr texT texi texs

end Rel.Programs.tex
