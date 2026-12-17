import Rel.Programs.Prelude.Lean
import Rel.Lang.PreludeRows
import Rel.Lang.PreludeLeanDen
import Rel.Lang.PreludeBridge
import Rel.Lang.Laws.AopA7_7_TakeWhile
import Mathlib.Data.List.DropRight
open Rel Rel.Prog Rel.Prelude
/-! The rows `take` `drop` `rtake` `rdrop` of the prelude (q's `n#x` `n_x` `-n#x` `-n_x`, owner D) are Mathlib's
    `List.take` `List.drop` `List.rtake` `List.rdrop` at a count `0 ≤ n` on a list shorter than `2^63` (where
    `length` at `long` is exact): the den bridge, pointwise. -/

namespace Rel.Prelude
variable {A : Obj}

/-- `length` at `long` is the left fold of `succ` (`Ew.intStep add`, wrapping) from `0`. -/
theorem lengthLong_iff (xs : List A.El) (w : Int64) :
    (length 𝟙 : A.L ⟶ Obj.long) xs w ↔ w = xs.foldl (fun u _ => Kernel.Ew.intStep Kernel.Ew.add Alg.nul u 1) 0 := by
  have hS : ∀ (a : Obj.long.El) (x : A.El) (w : Obj.long.El),
      (Core.Rel.graph Prod.fst ≫ Lang.succOn Obj.long) (a, x) w ↔ w = Kernel.Ew.intStep Kernel.Ew.add Alg.nul a 1 := by
    intro a x w
    simp only [Relation.Comp, Core.Rel.graph, exists_eq_left]
    show Core.Rel.graph (fun u => Kernel.Ew.intStep Kernel.Ew.add Alg.nul u 1) a w ↔ _
    simp only [Core.Rel.graph]
  unfold length succ
  simp only [rel_den, rel_hom]
  rw [Lang.foldDen_seed (T' := fun _ b => b = 0) _ (fun v => by simp [Singleton.singleton, lit])]
  exact Lang.foldDen_foldl (E := A) (V := Obj.long) hS xs 0 w

/-- Below `2^63` the fold of `succ` counts exactly: the length as a word. -/
theorem foldlSucc_eq : ∀ (xs : List A.El), xs.length < 2 ^ 63 →
    xs.foldl (fun u _ => Kernel.Ew.intStep Kernel.Ew.add Alg.nul u 1) 0 = Int64.ofNat xs.length := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro; rfl
  | append_singleton l x ih =>
    intro h
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton] at h ⊢
    rw [ih (by omega), Verify.Ew.intStep_add]
    have hk : (Int64.ofNat l.length).toInt = l.length := Int64.toInt_ofNat_of_lt (by omega)
    have hn : Int64.ofNat l.length ≠ Alg.nul := fun e => by
      have : (Alg.nul : Int64).toInt = -2 ^ 63 := by decide
      rw [← Int64.toInt_inj, hk, this] at e; omega
    rw [if_neg (by simp [hn, show (1 : Int64) ≠ Alg.nul by decide])]
    apply Int64.toInt_inj.1
    rw [Int64.toInt_add, hk, Int64.toInt_ofNat_of_lt (by omega)]
    rw [show (1 : Int64).toInt = 1 by decide]; simp only [Int.bmod]; split <;> omega

/-- `length` at `long` of a list shorter than `2^63` names the count `n ≥ 0` exactly when the length is `n`. -/
theorem lengthLong_eq (zs : List A.El) (hz : zs.length < 2 ^ 63) (n : Int64) (hn : 0 ≤ n.toInt) :
    (length 𝟙 : A.L ⟶ Obj.long) zs n ↔ zs.length = n.toInt.toNat := by
  rw [lengthLong_iff, foldlSucc_eq zs hz, ← Int64.toInt_inj, Int64.toInt_ofNat_of_lt hz]
  omega

/-- `≤` at `long` with the universe `𝟙` is `Int64`'s order. -/
theorem leqLong_iff (a b : Int64) : (leq 𝟙 : Obj.long ⟶ Obj.long) a b ↔ a ≤ b := by
  simp [leq, Lang.ordRelDen_eq, Tab.ordAt, Lang.leAt]

/-- The cut of a row: `xs = a ⧺ b` with the half `fp(a, b)` of length `n`, read as `fq(a, b)`. -/
theorem cut_iff (p q : A.L × A.L ⟶ A.L) (fp fq : List A.El × List A.El → List A.El)
    (hp : ∀ u v, p u v ↔ v = fp u) (hq : ∀ u v, q u v ↔ v = fq u) (n : Int64) (xs ys : List A.El) :
    (⟨π₁, π₂ ≫ cat°⟩ ≫ dom (π₂ ≫ p ≫ length 𝟙 ⊓ π₁) ≫ π₂ ≫ q : Obj.long × A.L ⟶ A.L) (n, xs) ys ↔
      ∃ a b, xs = a ++ b ∧ (length 𝟙 : A.L ⟶ Obj.long) (fp (a, b)) n ∧ ys = fq (a, b) := by
  simp only [Relation.Comp, pair, Core.Rel.rpair, dom, Pi.inf_apply, inf_Prop_eq, π₁, π₂, Core.Rel.π₁,
    Core.Rel.π₂, Core.Rel.graph, flip, cat, hp, hq]
  simp [Prod.exists]
  exact exists_congr fun a => exists_congr fun b => and_congr_left fun _ => catRP_iff a b xs

/-- The saturated arm of a row: the length of `xs` is at most `n`, then `r`. -/
theorem sat_iff (r : Obj.long × A.L ⟶ A.L) (n : Int64) (xs ys : List A.El) :
    (dom (π₂ ≫ length 𝟙 ≫ leq 𝟙 ⊓ π₁) ≫ r : Obj.long × A.L ⟶ A.L) (n, xs) ys ↔
      (∃ w, (length 𝟙 : A.L ⟶ Obj.long) xs w ∧ w ≤ n) ∧ r (n, xs) ys := by
  simp only [Relation.Comp, dom, Pi.inf_apply, inf_Prop_eq, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph]
  simp
  intro _
  simp [Core.Rel.graph]
  exact exists_congr fun w => and_congr_right fun _ => leqLong_iff w n

/-- A row `cut(p, q) ⊔ sat ≫ r` at `n ≥ 0` on a list shorter than `2^63`: a cut whose half `fp` has length `n`, read
    by `fq`, or `fr xs` once `n` reaches the length. -/
theorem cutSat_iff (p q : A.L × A.L ⟶ A.L) (fp fq : List A.El × List A.El → List A.El)
    (hp : ∀ u v, p u v ↔ v = fp u) (hq : ∀ u v, q u v ↔ v = fq u) (hfp : ∀ u, (fp u).length ≤ u.1.length + u.2.length)
    (r : Obj.long × A.L ⟶ A.L) (fr : List A.El → List A.El) (n : Int64) (hn : 0 ≤ n) (xs ys : List A.El)
    (hr : r (n, xs) ys ↔ ys = fr xs) (hx : xs.length < 2 ^ 63) :
    ((⟨π₁, π₂ ≫ cat°⟩ ≫ dom (π₂ ≫ p ≫ length 𝟙 ⊓ π₁) ≫ π₂ ≫ q) ⊔ dom (π₂ ≫ length 𝟙 ≫ leq 𝟙 ⊓ π₁) ≫ r :
        Obj.long × A.L ⟶ A.L) (n, xs) ys ↔
      (∃ a b, xs = a ++ b ∧ (fp (a, b)).length = n.toInt.toNat ∧ ys = fq (a, b)) ∨
        (xs.length ≤ n.toInt.toNat ∧ ys = fr xs) := by
  have h0 : 0 ≤ n.toInt := by have := Int64.le_iff_toInt_le.1 hn; simpa using this
  simp only [Pi.sup_apply, sup_Prop_eq]
  rw [cut_iff p q fp fq hp hq, sat_iff, hr]
  refine or_congr (exists_congr fun a => exists_congr fun b => ?_) (and_congr_left fun _ => ?_)
  · have : (fp (a, b)).length ≤ a.length + b.length := hfp (a, b)
    constructor
    · rintro ⟨rfl, hl, e⟩
      simp only [List.length_append] at hx
      exact ⟨rfl, (lengthLong_eq _ (by omega) n h0).1 hl, e⟩
    · rintro ⟨rfl, hl, e⟩
      simp only [List.length_append] at hx
      exact ⟨rfl, (lengthLong_eq _ (by omega) n h0).2 hl, e⟩
  · constructor
    · rintro ⟨w, hw, hle⟩
      rw [lengthLong_iff, foldlSucc_eq xs hx] at hw; subst hw
      rw [Int64.le_iff_toInt_le, Int64.toInt_ofNat_of_lt hx] at hle; omega
    · intro h
      refine ⟨_, (lengthLong_iff _ _).2 (foldlSucc_eq xs hx).symm, ?_⟩
      rw [Int64.le_iff_toInt_le, Int64.toInt_ofNat_of_lt hx]; omega

/-- A projection read pointwise. -/
theorem hπ₁ (u : List A.El × List A.El) (v : List A.El) : (π₁ : A.L × A.L ⟶ A.L) u v ↔ v = u.1 := by
  simp [π₁, Core.Rel.π₁, Core.Rel.graph, eq_comm]

/-- A projection read pointwise. -/
theorem hπ₂ (u : List A.El × List A.El) (v : List A.El) : (π₂ : A.L × A.L ⟶ A.L) u v ↔ v = u.2 := by
  simp [π₂, Core.Rel.π₂, Core.Rel.graph, eq_comm]

/-- `take` is Mathlib's `List.take`. -/
theorem take_iff (n : Int64) (hn : 0 ≤ n) (xs ys : List A.El) (hx : xs.length < 2 ^ 63) :
    (take : Obj.long × A.L ⟶ A.L) (n, xs) ys ↔ ys = xs.take n.toInt.toNat := by
  rw [take, cutSat_iff π₁ π₁ Prod.fst Prod.fst hπ₁ hπ₁ (fun u => by simp) π₂ id n hn
    xs ys (by simp [π₂, Core.Rel.π₂, Core.Rel.graph, eq_comm]) hx]
  generalize n.toInt.toNat = k
  constructor
  · rintro (⟨a, b, rfl, h, rfl⟩ | ⟨h, rfl⟩)
    · exact (List.take_left' h).symm
    · exact (List.take_of_length_le h).symm
  · rintro rfl
    by_cases h : xs.length ≤ k
    · exact Or.inr ⟨h, List.take_of_length_le h⟩
    · exact Or.inl ⟨_, _, (List.take_append_drop _ xs).symm, by simp; omega, rfl⟩

/-- `drop` is Mathlib's `List.drop`. -/
theorem drop_iff (n : Int64) (hn : 0 ≤ n) (xs ys : List A.El) (hx : xs.length < 2 ^ 63) :
    (drop : Obj.long × A.L ⟶ A.L) (n, xs) ys ↔ ys = xs.drop n.toInt.toNat := by
  rw [drop, cutSat_iff π₁ π₂ Prod.fst Prod.snd hπ₁ hπ₂ (fun u => by simp) nil
    (fun _ => []) n hn xs ys (Prog.nil_iff _ _) hx]
  generalize n.toInt.toNat = k
  constructor
  · rintro (⟨a, b, rfl, h, rfl⟩ | ⟨h, rfl⟩)
    · exact (List.drop_left' h).symm
    · exact (List.drop_of_length_le h).symm
  · rintro rfl
    by_cases h : xs.length ≤ k
    · exact Or.inr ⟨h, List.drop_of_length_le h⟩
    · exact Or.inl ⟨_, _, (List.take_append_drop _ xs).symm, by simp; omega, rfl⟩

/-- `rtake` is Mathlib's `List.rtake`. -/
theorem rtake_iff (n : Int64) (hn : 0 ≤ n) (xs ys : List A.El) (hx : xs.length < 2 ^ 63) :
    (rtake : Obj.long × A.L ⟶ A.L) (n, xs) ys ↔ ys = xs.rtake n.toInt.toNat := by
  rw [rtake, cutSat_iff π₂ π₂ Prod.snd Prod.snd hπ₂ hπ₂ (fun u => by simp) π₂ id n hn
    xs ys (by simp [π₂, Core.Rel.π₂, Core.Rel.graph, eq_comm]) hx]
  generalize n.toInt.toNat = k
  simp only [List.rtake]
  constructor
  · rintro (⟨a, b, rfl, h, rfl⟩ | ⟨h, rfl⟩)
    · exact (List.drop_left' (by simp; omega)).symm
    · simp [Nat.sub_eq_zero_of_le h]
  · rintro rfl
    by_cases h : xs.length ≤ k
    · exact Or.inr ⟨h, by simp [Nat.sub_eq_zero_of_le h]⟩
    · exact Or.inl ⟨_, _, (List.take_append_drop _ xs).symm, by simp; omega, rfl⟩

/-- `rdrop` is Mathlib's `List.rdrop`. -/
theorem rdrop_iff (n : Int64) (hn : 0 ≤ n) (xs ys : List A.El) (hx : xs.length < 2 ^ 63) :
    (rdrop : Obj.long × A.L ⟶ A.L) (n, xs) ys ↔ ys = xs.rdrop n.toInt.toNat := by
  rw [rdrop, cutSat_iff π₂ π₁ Prod.snd Prod.fst hπ₂ hπ₁ (fun u => by simp) nil
    (fun _ => []) n hn xs ys (Prog.nil_iff _ _) hx]
  generalize n.toInt.toNat = k
  simp only [List.rdrop]
  constructor
  · rintro (⟨a, b, rfl, h, rfl⟩ | ⟨h, rfl⟩)
    · exact (List.take_left' (by simp; omega)).symm
    · simp [Nat.sub_eq_zero_of_le h]
  · rintro rfl
    by_cases h : xs.length ≤ k
    · exact Or.inr ⟨h, by simp [Nat.sub_eq_zero_of_le h]⟩
    · exact Or.inl ⟨_, _, (List.take_append_drop _ xs).symm, by simp; omega, rfl⟩
end Rel.Prelude
