module

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Rel.FloatMono

open Float.Model Float.Model.UnpackedFloat

/-!
Monotonicity of `Float.Model.minimum` and `Float.Model.maximum` outside `NaN`.
-/

/-! ### Part A: `pack` / `unpack` round-trip -/

private theorem sign_toBitVec_ofBitVec (b : BitVec 1) : (Sign.ofBitVec b).toBitVec = b := by
  have hlt : b.toNat < 2 := b.isLt
  have hcases : b.toNat = 0 ∨ b.toNat = 1 := by omega
  rcases hcases with h | h
  · have hb : b = 0#1 := BitVec.toNat_inj.mp h
    subst hb
    rfl
  · have hb : b = 1#1 := BitVec.toNat_inj.mp h
    subst hb
    rfl

private theorem packComponents_unpack {spec : Format} (b : BitVec spec.numBits) :
    packComponents spec (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  ext i hi
  simp only [packComponents, sign_toBitVec_ofBitVec, unpackSign, unpackExponent, unpackMantissa]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · rename_i h1
    simp [h1]
  · rename_i h1
    split
    · rename_i h2
      have hidx : spec.mantissaBitsWithoutImplicit + (i - spec.mantissaBitsWithoutImplicit) = i := by
        omega
      simp [h2, hidx]
    · rename_i h2
      have h3 : (i - spec.mantissaBitsWithoutImplicit) - spec.exponentBits < 1 := by
        dsimp [Format.numBits] at hi
        omega
      have hidx : spec.mantissaBitsWithoutImplicit + spec.exponentBits +
          ((i - spec.mantissaBitsWithoutImplicit) - spec.exponentBits) = i := by
        omega
      simp [h3, hidx]

private theorem pack_unpack_bitvec {spec : Format} {b : BitVec spec.numBits}
    (hvalid : spec.Valid b) : UnpackedFloat.pack spec (UnpackedFloat.unpack spec b) = b := by
  unfold UnpackedFloat.unpack
  dsimp only
  split
  · rename_i hE1
    split
    · rename_i hM0
      unfold UnpackedFloat.pack packedInfinity
      have hE1' : (-1#spec.exponentBits) = unpackExponent b := hE1.symm
      have hM0' : (0 : BitVec spec.mantissaBitsWithoutImplicit) = unpackMantissa b := hM0.symm
      rw [hE1', hM0']
      exact packComponents_unpack b
    · rename_i hM0
      unfold UnpackedFloat.pack
      exact (hvalid.eq_packedNaN hE1 hM0).symm
  · rename_i hE1
    split
    · rename_i hE0
      split
      · rename_i hM0
        unfold UnpackedFloat.pack packedZero
        have hE0' : (0 : BitVec spec.exponentBits) = unpackExponent b := hE0.symm
        have hM0' : (0 : BitVec spec.mantissaBitsWithoutImplicit) = unpackMantissa b := hM0.symm
        rw [hE0', hM0']
        exact packComponents_unpack b
      · rename_i hM0
        unfold UnpackedFloat.pack
        dsimp only
        have hE0_nat : (unpackExponent b).toNat = 0 := by
          rw [hE0]
          rfl
        have hbias_eq : (((((unpackExponent b).toNat : Int) -
            (↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit) + 1) +
            ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit).toNat) = 1 := by
          rw [hE0_nat]
          omega
        have hpow_ge : 4 ≤ 2 ^ spec.exponentBits := by
          calc
            4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ spec.exponentBits := Nat.pow_le_pow_right (by omega) spec.he
        have hm_ne : (unpackMantissa b).toNat ≠ 0 := by
          intro hzero
          apply hM0
          exact BitVec.toNat_inj.mp hzero
        have hlog_lt : (unpackMantissa b).toNat.log2 < spec.mantissaBitsWithoutImplicit :=
          (Nat.log2_lt hm_ne).mpr (unpackMantissa b).isLt
        have hE0' : (0#spec.exponentBits) = unpackExponent b := hE0.symm
        have hm_bv : BitVec.ofNat spec.mantissaBitsWithoutImplicit (unpackMantissa b).toNat =
            unpackMantissa b := by
          apply BitVec.toNat_inj.mp
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (unpackMantissa b).isLt]
        split
        · exfalso
          omega
        · split
          · exfalso
            dsimp [Format.mantissaBits] at *
            omega
          · rw [hm_bv, hE0']
            exact packComponents_unpack b
    · rename_i hE0
      unfold UnpackedFloat.pack
      have hbias_eq : (((((unpackExponent b).toNat : Int) -
          (↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit)) +
          ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit).toNat) =
          (unpackExponent b).toNat := by
        omega
      have hE_ne_allOnes : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
        intro hEq
        apply hE1
        apply BitVec.toNat_inj.mp
        rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes, hEq]
      have hE_lt : (unpackExponent b).toNat + 1 < 2 ^ spec.exponentBits := by
        have := (unpackExponent b).isLt
        omega
      have h1m : (1#1 ++ unpackMantissa b).toNat =
          2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]
        simp
      have hpow_pos : 1 ≤ 2 ^ spec.mantissaBitsWithoutImplicit := Nat.one_le_two_pow
      have hm_lt : (unpackMantissa b).toNat < 2 ^ spec.mantissaBitsWithoutImplicit :=
        (unpackMantissa b).isLt
      have h1m_ne : (1#1 ++ unpackMantissa b).toNat ≠ 0 := by omega
      have h1m_lt : (1#1 ++ unpackMantissa b).toNat < 2 ^ (spec.mantissaBitsWithoutImplicit + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      have h1m_ge : 2 ^ spec.mantissaBitsWithoutImplicit ≤ (1#1 ++ unpackMantissa b).toNat := by
        omega
      have hlog_eq : (1#1 ++ unpackMantissa b).toNat.log2 = spec.mantissaBitsWithoutImplicit :=
        (Nat.log2_eq_iff h1m_ne).mpr ⟨h1m_ge, h1m_lt⟩
      have he_bv : BitVec.ofNat spec.exponentBits (unpackExponent b).toNat = unpackExponent b := by
        apply BitVec.toNat_inj.mp
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (unpackExponent b).isLt]
      have hm_bv : BitVec.ofNat spec.mantissaBitsWithoutImplicit (1#1 ++ unpackMantissa b).toNat =
          unpackMantissa b := by
        apply BitVec.toNat_inj.mp
        rw [BitVec.toNat_ofNat, h1m, Nat.add_mod_left, Nat.mod_eq_of_lt hm_lt]
      dsimp only
      split
      · exfalso
        omega
      · rw [hbias_eq, he_bv, hm_bv]
        split
        · exact packComponents_unpack b
        · exfalso
          dsimp [Format.mantissaBits] at *
          omega

private theorem pack_unpack (a : Float.Model) : Float.Model.pack a.unpack = a := by
  cases a with
  | mk bits valid =>
    simp only [Float.Model.pack, Float.Model.unpack]
    congr 1
    rw [pack_unpack_bitvec valid]

/-! ### Part B: Total preorder on non-NaN `UnpackedFloat` -/

private theorem isLE_lex_iff {e₁ e₂ : Int} {m₁ m₂ : Nat} :
    ((compare e₁ e₂).then (compare m₁ m₂)).isLE = true ↔ e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ ≤ m₂) := by
  by_cases he1 : e₁ < e₂ <;> by_cases he2 : e₁ = e₂ <;>
    by_cases hm1 : m₁ < m₂ <;> by_cases hm2 : m₁ = m₂ <;>
    simp [compare, compareOfLessAndEq, Ordering.then, Ordering.isLE, he1, he2, hm1, hm2] <;>
    omega

private theorem isLE_lex_swap_iff {e₁ e₂ : Int} {m₁ m₂ : Nat} :
    ((compare e₁ e₂).then (compare m₁ m₂)).swap.isLE = true ↔
      e₂ < e₁ ∨ (e₂ = e₁ ∧ m₂ ≤ m₁) := by
  by_cases he1 : e₁ < e₂ <;> by_cases he2 : e₁ = e₂ <;>
    by_cases hm1 : m₁ < m₂ <;> by_cases hm2 : m₁ = m₂ <;>
    simp [compare, compareOfLessAndEq, Ordering.then, Ordering.swap, Ordering.isLE,
      he1, he2, hm1, hm2] <;>
    omega

private def rank : UnpackedFloat → Nat
  | .infinity .negative => 0
  | .finite .negative _ _ _ => 1
  | .zero _ => 2
  | .finite .positive _ _ _ => 3
  | .infinity .positive => 4
  | .notANumber => 5

private theorem rank_lt_five_of_not_isNaN {a : UnpackedFloat} (ha : a.isNaN = false) :
    rank a < 5 := by
  cases a with
  | notANumber => contradiction
  | infinity s => cases s <;> simp [rank]
  | zero _ => simp [rank]
  | finite s _ _ _ => cases s <;> simp [rank]

private theorem rank_le_of_le {a b : UnpackedFloat} (h : a.le b = true) :
    rank a ≤ rank b ∧ rank b < 5 := by
  cases a with
  | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
  | infinity sa =>
    cases sa <;> cases b with
    | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | infinity sb => cases sb <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, compare, Ordering.isLE, rank]
    | zero _ => simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank]
    | finite sb _ _ _ => cases sb <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank]
  | zero _ =>
    cases b with
    | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | infinity sb => cases sb <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank]
    | zero _ => simp [rank]
    | finite sb _ _ _ => cases sb <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank]
  | finite sa _ _ _ =>
    cases sa <;> cases b with
    | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | infinity sb => cases sb <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank]
    | zero _ => simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank]
    | finite sb _ _ _ => cases sb <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank]

private theorem le_of_rank_lt {a b : UnpackedFloat} (hlt : rank a < rank b) (hb : rank b < 5) :
    a.le b = true := by
  cases a with
  | notANumber =>
    cases b with
    | notANumber => simp [rank] at hlt
    | zero _ => simp [rank] at hlt
    | infinity sb => cases sb <;> simp [rank] at hlt
    | finite sb _ _ _ => cases sb <;> simp [rank] at hlt
  | infinity sa =>
    cases sa <;> cases b with
    | notANumber => simp [rank] at hb
    | infinity sb => cases sb <;> first | rfl | simp [rank] at hlt
    | zero _ => first | rfl | simp [rank] at hlt
    | finite sb _ _ _ => cases sb <;> first | rfl | simp [rank] at hlt
  | zero _ =>
    cases b with
    | notANumber => simp [rank] at hb
    | infinity sb => cases sb <;> first | rfl | simp [rank] at hlt
    | zero _ => simp [rank] at hlt
    | finite sb _ _ _ => cases sb <;> first | rfl | simp [rank] at hlt
  | finite sa _ _ _ =>
    cases sa <;> cases b with
    | notANumber => simp [rank] at hb
    | infinity sb => cases sb <;> first | rfl | simp [rank] at hlt
    | zero _ => first | rfl | simp [rank] at hlt
    | finite sb _ _ _ => cases sb <;> first | rfl | simp [rank] at hlt

private theorem unpacked_le_refl {a : UnpackedFloat} (ha : a.isNaN = false) : a.le a = true := by
  cases a with
  | notANumber => contradiction
  | infinity s => cases s <;> rfl
  | zero _ => rfl
  | finite s m e hm =>
    cases s
    · simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some]
      exact isLE_lex_swap_iff.mpr (Or.inr ⟨rfl, Nat.le_refl m⟩)
    · simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some]
      exact isLE_lex_iff.mpr (Or.inr ⟨rfl, Nat.le_refl m⟩)

private theorem unpacked_le_total_of_rank_eq {a b : UnpackedFloat} (h : rank a = rank b)
    (ha : rank a < 5) : a.le b = true ∨ b.le a = true := by
  cases a with
  | notANumber => simp [rank] at ha
  | infinity sa =>
    cases sa <;> cases b with
    | infinity sb => cases sb <;> simp [rank] at h; exact Or.inl rfl
    | notANumber | zero _ => simp [rank] at h
    | finite sb _ _ _ => cases sb <;> simp [rank] at h
  | zero _ =>
    cases b with
    | zero _ => exact Or.inl rfl
    | notANumber => simp [rank] at h
    | infinity sb => cases sb <;> simp [rank] at h
    | finite sb _ _ _ => cases sb <;> simp [rank] at h
  | finite sa ma ea _ =>
    cases sa
    · cases b with
      | finite sb mb eb _ =>
        cases sb <;> simp [rank] at h
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, isLE_lex_swap_iff]
        omega
      | notANumber | zero _ => simp [rank] at h
      | infinity sb => cases sb <;> simp [rank] at h
    · cases b with
      | finite sb mb eb _ =>
        cases sb <;> simp [rank] at h
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, isLE_lex_iff]
        omega
      | notANumber | zero _ => simp [rank] at h
      | infinity sb => cases sb <;> simp [rank] at h

private theorem unpacked_le_total {a b : UnpackedFloat} (ha : a.isNaN = false)
    (hb : b.isNaN = false) : a.le b = true ∨ b.le a = true := by
  have hra := rank_lt_five_of_not_isNaN ha
  have hrb := rank_lt_five_of_not_isNaN hb
  by_cases hlt : rank a < rank b
  · exact Or.inl (le_of_rank_lt hlt hrb)
  · by_cases hgt : rank b < rank a
    · exact Or.inr (le_of_rank_lt hgt hra)
    · exact unpacked_le_total_of_rank_eq (by omega) hra

private theorem unpacked_le_trans_of_rank_eq {a b c : UnpackedFloat}
    (h1 : rank a = rank b) (h2 : rank b = rank c) (hc : rank c < 5)
    (hab : a.le b = true) (hbc : b.le c = true) : a.le c = true := by
  cases a with
  | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at hab
  | infinity sa =>
    cases sa <;> cases b with
    | infinity sb =>
      cases sb <;> simp [rank] at h1; cases c with
      | infinity sc => cases sc <;> simp [rank] at h2; rfl
      | notANumber | zero _ => simp [rank] at h2
      | finite sc _ _ _ => cases sc <;> simp [rank] at h2
    | notANumber | zero _ => simp [rank] at h1
    | finite sb _ _ _ => cases sb <;> simp [rank] at h1
  | zero _ =>
    cases b with
    | zero _ =>
      cases c with
      | zero _ => rfl
      | notANumber => simp [rank] at h2
      | infinity sc => cases sc <;> simp [rank] at h2
      | finite sc _ _ _ => cases sc <;> simp [rank] at h2
    | notANumber => simp [rank] at h1
    | infinity sb => cases sb <;> simp [rank] at h1
    | finite sb _ _ _ => cases sb <;> simp [rank] at h1
  | finite sa ma ea _ =>
    cases sa
    · cases b with
      | finite sb mb eb _ =>
        cases sb <;> simp [rank] at h1
        cases c with
        | finite sc mc ec _ =>
          cases sc <;> simp [rank] at h2
          simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some,
            isLE_lex_swap_iff] at hab hbc ⊢
          omega
        | notANumber | zero _ => simp [rank] at h2
        | infinity sc => cases sc <;> simp [rank] at h2
      | notANumber | zero _ => simp [rank] at h1
      | infinity sb => cases sb <;> simp [rank] at h1
    · cases b with
      | finite sb mb eb _ =>
        cases sb <;> simp [rank] at h1
        cases c with
        | finite sc mc ec _ =>
          cases sc <;> simp [rank] at h2
          simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some,
            isLE_lex_iff] at hab hbc ⊢
          omega
        | notANumber | zero _ => simp [rank] at h2
        | infinity sc => cases sc <;> simp [rank] at h2
      | notANumber | zero _ => simp [rank] at h1
      | infinity sb => cases sb <;> simp [rank] at h1

private theorem unpacked_le_trans {a b c : UnpackedFloat} (hab : a.le b = true)
    (hbc : b.le c = true) : a.le c = true := by
  have ⟨hrab, hrb5⟩ := rank_le_of_le hab
  have ⟨hrbc, hrc5⟩ := rank_le_of_le hbc
  by_cases hlt : rank a < rank c
  · exact le_of_rank_lt hlt hrc5
  · exact unpacked_le_trans_of_rank_eq (by omega) (by omega) hrc5 hab hbc

/-! ### Part C1: `minimum` helpers and `unpack_minimum` -/

private theorem unpacked_minimum_eq_left_or_right (a b : UnpackedFloat) :
    a.minimum b = a ∨ a.minimum b = b := by
  cases a with
  | notANumber => left; rfl
  | infinity _ =>
    cases b with
    | notANumber => right; rfl
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split <;> first | (left; rfl) | (right; rfl)
  | zero sa =>
    cases sa <;> cases b with
    | notANumber => right; rfl
    | zero sb => cases sb <;> first | (left; rfl) | (right; rfl)
    | infinity _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split <;> first | (left; rfl) | (right; rfl)
  | finite _ _ _ _ =>
    cases b with
    | notANumber => right; rfl
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split <;> first | (left; rfl) | (right; rfl)

private theorem unpack_minimum (a b : Float.Model) :
    (a.minimum b).unpack = a.unpack.minimum b.unpack := by
  unfold Float.Model.minimum
  rcases unpacked_minimum_eq_left_or_right a.unpack b.unpack with h | h <;> rw [h, pack_unpack]

private theorem unpacked_minimum_le_left {a b : UnpackedFloat} (ha : a.isNaN = false)
    (hb : b.isNaN = false) : (a.minimum b).le a = true := by
  cases a with
  | notANumber => contradiction
  | zero sa =>
    cases b with
    | notANumber => contradiction
    | zero sb =>
      cases sa <;> cases sb <;> rfl
    | infinity _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split
      · exact unpacked_le_refl ha
      · rename_i h
        rcases unpacked_le_total ha hb with h' | h'
        · exact absurd h' h
        · exact h'
  | infinity _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split
      · exact unpacked_le_refl ha
      · rename_i h
        rcases unpacked_le_total ha hb with h' | h'
        · exact absurd h' h
        · exact h'
  | finite _ _ _ _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split
      · exact unpacked_le_refl ha
      · rename_i h
        rcases unpacked_le_total ha hb with h' | h'
        · exact absurd h' h
        · exact h'

private theorem unpacked_minimum_le_right {a b : UnpackedFloat} (ha : a.isNaN = false)
    (hb : b.isNaN = false) : (a.minimum b).le b = true := by
  cases a with
  | notANumber => contradiction
  | zero sa =>
    cases b with
    | notANumber => contradiction
    | zero sb =>
      cases sa <;> cases sb <;> rfl
    | infinity _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split
      · assumption
      · exact unpacked_le_refl hb
  | infinity _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split
      · assumption
      · exact unpacked_le_refl hb
  | finite _ _ _ _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.minimum]
      split
      · assumption
      · exact unpacked_le_refl hb

private theorem unpacked_le_minimum {a b c : UnpackedFloat} (ha : c.le a = true)
    (hb : c.le b = true) : c.le (a.minimum b) = true := by
  rcases unpacked_minimum_eq_left_or_right a b with h | h <;> rw [h]
  · exact ha
  · exact hb

/-! ### Part C2: `maximum` helpers and `unpack_maximum` -/

private theorem unpacked_maximum_eq_left_or_right (a b : UnpackedFloat) :
    a.maximum b = a ∨ a.maximum b = b := by
  cases a with
  | notANumber => left; rfl
  | infinity _ =>
    cases b with
    | notANumber => right; rfl
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split <;> first | (right; rfl) | (left; rfl)
  | zero sa =>
    cases sa <;> cases b with
    | notANumber => right; rfl
    | zero sb => cases sb <;> first | (left; rfl) | (right; rfl)
    | infinity _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split <;> first | (right; rfl) | (left; rfl)
  | finite _ _ _ _ =>
    cases b with
    | notANumber => right; rfl
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split <;> first | (right; rfl) | (left; rfl)

private theorem unpack_maximum (a b : Float.Model) :
    (a.maximum b).unpack = a.unpack.maximum b.unpack := by
  unfold Float.Model.maximum
  rcases unpacked_maximum_eq_left_or_right a.unpack b.unpack with h | h <;> rw [h, pack_unpack]

private theorem unpacked_le_maximum_left {a b : UnpackedFloat} (ha : a.isNaN = false)
    (hb : b.isNaN = false) : a.le (a.maximum b) = true := by
  cases a with
  | notANumber => contradiction
  | zero sa =>
    cases b with
    | notANumber => contradiction
    | zero sb =>
      cases sa <;> cases sb <;> rfl
    | infinity _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split
      · assumption
      · exact unpacked_le_refl ha
  | infinity _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split
      · assumption
      · exact unpacked_le_refl ha
  | finite _ _ _ _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split
      · assumption
      · exact unpacked_le_refl ha

private theorem unpacked_le_maximum_right {a b : UnpackedFloat} (ha : a.isNaN = false)
    (hb : b.isNaN = false) : b.le (a.maximum b) = true := by
  cases a with
  | notANumber => contradiction
  | zero sa =>
    cases b with
    | notANumber => contradiction
    | zero sb =>
      cases sa <;> cases sb <;> rfl
    | infinity _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split
      · exact unpacked_le_refl hb
      · rename_i h
        rcases unpacked_le_total ha hb with h' | h'
        · exact absurd h' h
        · exact h'
  | infinity _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split
      · exact unpacked_le_refl hb
      · rename_i h
        rcases unpacked_le_total ha hb with h' | h'
        · exact absurd h' h
        · exact h'
  | finite _ _ _ _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ | finite _ _ _ _ =>
      simp only [UnpackedFloat.maximum]
      split
      · exact unpacked_le_refl hb
      · rename_i h
        rcases unpacked_le_total ha hb with h' | h'
        · exact absurd h' h
        · exact h'

private theorem unpacked_maximum_le {a b c : UnpackedFloat} (ha : a.le c = true)
    (hb : b.le c = true) : (a.maximum b).le c = true := by
  rcases unpacked_maximum_eq_left_or_right a b with h | h <;> rw [h]
  · exact ha
  · exact hb

/-! ### Part D: Monotonicity theorems -/

theorem minimum_mono_left {a a' b : Float.Model} (ha : a.isNaN = false) (ha' : a'.isNaN = false)
    (hb : b.isNaN = false) (h : a.le a' = true) : (a.minimum b).le (a'.minimum b) = true := by
  have _ := ha'
  unfold Float.Model.le
  rw [unpack_minimum, unpack_minimum]
  apply unpacked_le_minimum
  · exact unpacked_le_trans (unpacked_minimum_le_left ha hb) h
  · exact unpacked_minimum_le_right ha hb

theorem minimum_mono_right {a b b' : Float.Model} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hb' : b'.isNaN = false) (h : b.le b' = true) : (a.minimum b).le (a.minimum b') = true := by
  have _ := hb'
  unfold Float.Model.le
  rw [unpack_minimum, unpack_minimum]
  apply unpacked_le_minimum
  · exact unpacked_minimum_le_left ha hb
  · exact unpacked_le_trans (unpacked_minimum_le_right ha hb) h

theorem maximum_mono_left {a a' b : Float.Model} (ha : a.isNaN = false) (ha' : a'.isNaN = false)
    (hb : b.isNaN = false) (h : a.le a' = true) : (a.maximum b).le (a'.maximum b) = true := by
  have _ := ha
  unfold Float.Model.le
  rw [unpack_maximum, unpack_maximum]
  apply unpacked_maximum_le
  · exact unpacked_le_trans h (unpacked_le_maximum_left ha' hb)
  · exact unpacked_le_maximum_right ha' hb

theorem maximum_mono_right {a b b' : Float.Model} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hb' : b'.isNaN = false) (h : b.le b' = true) : (a.maximum b).le (a.maximum b') = true := by
  have _ := hb
  unfold Float.Model.le
  rw [unpack_maximum, unpack_maximum]
  apply unpacked_maximum_le
  · exact unpacked_le_maximum_left ha hb'
  · exact unpacked_le_trans h (unpacked_le_maximum_right ha hb')

/-! ### Part E: Exact rational semantics (`add` / `mul` Step 1) -/

private theorem minExponent_eq (spec : Format) :
    spec.minExponent = 1 - (↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit) := by
  have h2 : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
  dsimp only [Format.minExponent, Format.exponentBias, Format.mantissaBits]
  rw [Nat.cast_sub h2]
  push_cast
  omega

private def IsCanonical (spec : Format) : UnpackedFloat → Prop
  | .finite _ m e _ =>
    (e = spec.minExponent ∧ m < 2 ^ spec.mantissaBitsWithoutImplicit) ∨
    (spec.minExponent ≤ e ∧ 2 ^ spec.mantissaBitsWithoutImplicit ≤ m ∧ m < 2 ^ spec.mantissaBits)
  | _ => True

private theorem unpack_isCanonical {spec : Format} (b : BitVec spec.numBits) :
    IsCanonical spec (UnpackedFloat.unpack spec b) := by
  unfold UnpackedFloat.unpack
  dsimp only
  split
  · split <;> trivial
  · split
    · rename_i hE0
      split
      · trivial
      · left
        have hE0_nat : (unpackExponent b).toNat = 0 := by
          rw [hE0]
          rfl
        refine ⟨?_, (unpackMantissa b).isLt⟩
        rw [minExponent_eq, hE0_nat]
        omega
    · rename_i hE0
      right
      have hE_ne0 : (unpackExponent b).toNat ≠ 0 := by
        intro hzero
        exact hE0 (BitVec.toNat_inj.mp hzero)
      have hmin : spec.minExponent ≤
          ↑(unpackExponent b).toNat - (↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit) := by
        rw [minExponent_eq]
        omega
      have h1m : (1#1 ++ unpackMantissa b).toNat =
          2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]
        simp
      have hm_lt : (unpackMantissa b).toNat < 2 ^ spec.mantissaBitsWithoutImplicit :=
        (unpackMantissa b).isLt
      have hpow_eq : 2 ^ (1 + spec.mantissaBitsWithoutImplicit) =
          2 * 2 ^ spec.mantissaBitsWithoutImplicit := by
        rw [Nat.pow_add, Nat.pow_one]
      dsimp only [Format.mantissaBits]
      rw [hpow_eq]
      refine ⟨hmin, by omega, by omega⟩

private theorem targetExponent_eq_of_isCanonical {spec : Format} {s : Sign} {m : Nat} {e : Int}
    {hm : 0 < m} (hc : IsCanonical spec (.finite s m e hm)) :
    spec.targetExponent (totalExponent m e) = e := by
  have hm_ne : m ≠ 0 := Nat.ne_zero_of_lt hm
  rcases hc with ⟨he, hm_lt⟩ | ⟨he, hm_ge, hm_lt⟩
  · have hlog : m.log2 < spec.mantissaBitsWithoutImplicit := (Nat.log2_lt hm_ne).mpr hm_lt
    dsimp only [Format.targetExponent, totalExponent, Format.mantissaBits]
    omega
  · have hm_lt' : m < 2 ^ (spec.mantissaBitsWithoutImplicit + 1) := by
      dsimp only [Format.mantissaBits] at hm_lt
      rwa [Nat.add_comm] at hm_lt
    have hlog : m.log2 = spec.mantissaBitsWithoutImplicit :=
      (Nat.log2_eq_iff hm_ne).mpr ⟨hm_ge, hm_lt'⟩
    dsimp only [Format.targetExponent, totalExponent, Format.mantissaBits]
    rw [hlog]
    omega

private def toRat : UnpackedFloat → ℚ
  | .finite .positive m e _ => (m : ℚ) * (2 : ℚ) ^ e
  | .finite .negative m e _ => -((m : ℚ) * (2 : ℚ) ^ e)
  | _ => 0

private theorem toRat_pos_of_finite_pos {m : Nat} {e : Int} {hm : 0 < m} :
    0 < toRat (.finite .positive m e hm) := by
  dsimp only [toRat]
  exact mul_pos (Nat.cast_pos.mpr hm) (zpow_pos (by norm_num) e)

private theorem toRat_neg_of_finite_neg {m : Nat} {e : Int} {hm : 0 < m} :
    toRat (.finite .negative m e hm) < 0 := by
  dsimp only [toRat]
  have h : (0 : ℚ) < (m : ℚ) * (2 : ℚ) ^ e :=
    mul_pos (Nat.cast_pos.mpr hm) (zpow_pos (by norm_num) e)
  linarith

private theorem canonical_pos_lt_of_exp_lt {spec : Format} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {hm₁ : 0 < m₁} {hm₂ : 0 < m₂}
    (hc₁ : IsCanonical spec (.finite .positive m₁ e₁ hm₁))
    (hc₂ : IsCanonical spec (.finite .positive m₂ e₂ hm₂))
    (hlt : e₁ < e₂) :
    (m₁ : ℚ) * (2 : ℚ) ^ e₁ < (m₂ : ℚ) * (2 : ℚ) ^ e₂ := by
  have hm1_lt : m₁ < 2 ^ spec.mantissaBits := by
    rcases hc₁ with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact Nat.lt_trans h (Nat.pow_lt_pow_right (by omega) (by dsimp [Format.mantissaBits]; omega))
    · exact h
  have he1_ge : spec.minExponent ≤ e₁ := by
    rcases hc₁ with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
  have hm2_ge : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m₂ := by
    rcases hc₂ with ⟨h, _⟩ | ⟨_, h, _⟩
    · omega
    · exact h
  have h1_nat : m₁ < 2 * 2 ^ spec.mantissaBitsWithoutImplicit := by
    dsimp [Format.mantissaBits] at hm1_lt
    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two] at hm1_lt
    omega
  have h1_q : (m₁ : ℚ) < 2 * (2 : ℚ) ^ spec.mantissaBitsWithoutImplicit := by
    have hlt' : (m₁ : ℚ) < ((2 * 2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) :=
      Nat.cast_lt.mpr h1_nat
    simpa [Nat.cast_mul, Nat.cast_pow] using hlt'
  have h2_q : (2 : ℚ) ^ spec.mantissaBitsWithoutImplicit ≤ (m₂ : ℚ) := by
    have hle' : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) ≤ (m₂ : ℚ) :=
      Nat.cast_le.mpr hm2_ge
    simpa [Nat.cast_pow] using hle'
  have h2e1_pos : (0 : ℚ) < (2 : ℚ) ^ e₁ := zpow_pos (by norm_num) e₁
  have hm2_nonneg : (0 : ℚ) ≤ (m₂ : ℚ) := Nat.cast_nonneg m₂
  have hz_pos : (0 : ℚ) ≤ (2 : ℚ) ^ (e₁ + 1) := le_of_lt (zpow_pos (by norm_num) (e₁ + 1))
  have hz : (2 : ℚ) ^ (e₁ + 1) ≤ (2 : ℚ) ^ e₂ :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hzadd : (2 : ℚ) ^ (e₁ + 1) = (2 : ℚ) ^ e₁ * 2 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  calc
    (m₁ : ℚ) * (2 : ℚ) ^ e₁ < (2 * (2 : ℚ) ^ spec.mantissaBitsWithoutImplicit) * (2 : ℚ) ^ e₁ :=
      mul_lt_mul_of_pos_right h1_q h2e1_pos
    _ = (2 : ℚ) ^ spec.mantissaBitsWithoutImplicit * ((2 : ℚ) ^ e₁ * 2) := by
      rw [mul_comm 2 _, mul_assoc, mul_comm 2 ((2 : ℚ) ^ e₁)]
    _ = (2 : ℚ) ^ spec.mantissaBitsWithoutImplicit * (2 : ℚ) ^ (e₁ + 1) := by
      rw [← hzadd]
    _ ≤ (m₂ : ℚ) * (2 : ℚ) ^ e₂ :=
      mul_le_mul h2_q hz hz_pos hm2_nonneg

private theorem le_iff_toRat_le {spec : Format} {a b : UnpackedFloat}
    (ha : IsCanonical spec a) (hb : IsCanonical spec b)
    (hfa : a.isFinite = true) (hfb : b.isFinite = true) :
    a.le b = true ↔ toRat a ≤ toRat b := by
  cases a with
  | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfa
  | zero sa =>
    cases b with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfb
    | zero sb => simp [UnpackedFloat.le, UnpackedFloat.compare, toRat]
    | finite sb mb eb hmb =>
      cases sb
      · have hneg := toRat_neg_of_finite_neg (m := mb) (e := eb) (hm := hmb)
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE,
          Bool.false_eq_true, false_iff, toRat] at hneg ⊢
        linarith
      · have hpos := toRat_pos_of_finite_pos (m := mb) (e := eb) (hm := hmb)
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE,
          true_iff, toRat] at hpos ⊢
        linarith
  | finite sa ma ea hma =>
    cases b with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfb
    | zero sb =>
      cases sa
      · have hneg := toRat_neg_of_finite_neg (m := ma) (e := ea) (hm := hma)
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE,
          true_iff, toRat] at hneg ⊢
        linarith
      · have hpos := toRat_pos_of_finite_pos (m := ma) (e := ea) (hm := hma)
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE,
          Bool.false_eq_true, false_iff, toRat] at hpos ⊢
        linarith
    | finite sb mb eb hmb =>
      cases sa <;> cases sb
      · simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, isLE_lex_swap_iff,
          toRat, neg_le_neg_iff]
        rcases lt_trichotomy eb ea with hlt | heq | hgt
        · constructor
          · intro _
            have ha' : IsCanonical spec (.finite .positive ma ea hma) := ha
            have hb' : IsCanonical spec (.finite .positive mb eb hmb) := hb
            exact le_of_lt (canonical_pos_lt_of_exp_lt hb' ha' hlt)
          · intro _
            exact Or.inl hlt
        · rw [heq]
          have hpow : (0 : ℚ) < (2 : ℚ) ^ ea := zpow_pos (by norm_num) ea
          rw [mul_le_mul_iff_left₀ hpow]
          norm_cast
          omega
        · constructor
          · intro h
            omega
          · intro h
            have ha' : IsCanonical spec (.finite .positive ma ea hma) := ha
            have hb' : IsCanonical spec (.finite .positive mb eb hmb) := hb
            exact absurd h (not_le_of_gt (canonical_pos_lt_of_exp_lt ha' hb' hgt))
      · have hneg := toRat_neg_of_finite_neg (m := ma) (e := ea) (hm := hma)
        have hpos := toRat_pos_of_finite_pos (m := mb) (e := eb) (hm := hmb)
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE,
          true_iff, toRat] at hneg hpos ⊢
        linarith
      · have hpos := toRat_pos_of_finite_pos (m := ma) (e := ea) (hm := hma)
        have hneg := toRat_neg_of_finite_neg (m := mb) (e := eb) (hm := hmb)
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE,
          Bool.false_eq_true, false_iff, toRat] at hpos hneg ⊢
        linarith
      · simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, isLE_lex_iff, toRat]
        rcases lt_trichotomy ea eb with hlt | heq | hgt
        · constructor
          · intro _
            exact le_of_lt (canonical_pos_lt_of_exp_lt ha hb hlt)
          · intro _
            exact Or.inl hlt
        · rw [heq]
          have hpow : (0 : ℚ) < (2 : ℚ) ^ eb := zpow_pos (by norm_num) eb
          rw [mul_le_mul_iff_left₀ hpow]
          norm_cast
          omega
        · constructor
          · intro h
            omega
          · intro h
            exact absurd h (not_le_of_gt (canonical_pos_lt_of_exp_lt hb ha hgt))

private theorem neg_inf_le {b : UnpackedFloat} (hb : b.isNaN = false) :
    (UnpackedFloat.infinity .negative).le b = true := by
  cases b with
  | notANumber => contradiction
  | infinity sb => cases sb <;> rfl
  | zero _ | finite _ _ _ _ => rfl

private theorem le_pos_inf {a : UnpackedFloat} (ha : a.isNaN = false) :
    a.le (UnpackedFloat.infinity .positive) = true := by
  cases a with
  | notANumber => contradiction
  | infinity sa => cases sa <;> rfl
  | zero _ | finite _ _ _ _ => rfl

private theorem eq_pos_inf_of_pos_inf_le {b : UnpackedFloat}
    (h : (UnpackedFloat.infinity .positive).le b = true) :
    b = .infinity .positive := by
  cases b with
  | notANumber | zero _ | finite _ _ _ _ =>
    simp [UnpackedFloat.le, UnpackedFloat.compare] at h
  | infinity sb =>
    cases sb
    · simp [UnpackedFloat.le, UnpackedFloat.compare, compare, Ordering.isLE] at h
    · rfl

private theorem eq_neg_inf_of_le_neg_inf {a : UnpackedFloat}
    (h : a.le (UnpackedFloat.infinity .negative) = true) :
    a = .infinity .negative := by
  cases a with
  | notANumber | zero _ | finite _ _ _ _ =>
    simp [UnpackedFloat.le, UnpackedFloat.compare] at h
  | infinity sa =>
    cases sa
    · rfl
    · simp [UnpackedFloat.le, UnpackedFloat.compare, compare, Ordering.isLE] at h

/-! ### Part F: Monotonicity of rounding and overflow clamp (`add` / `mul` Step 2) -/

private def rneNat (r : ℚ) : Nat :=
  let n := ⌊r⌋.toNat
  let frac := r - (n : ℚ)
  if frac < 1 / 2 then n
  else if frac = 1 / 2 then n + n % 2
  else n + 1

private theorem rneNat_natCast (n : Nat) : rneNat (n : ℚ) = n := by
  dsimp only [rneNat]
  rw [Int.floor_natCast n, Int.toNat_natCast n, sub_self]
  have hlt : (0 : ℚ) < 1 / 2 := by norm_num
  simp only [hlt, ite_true]

private theorem rneNat_le_add_one (r : ℚ) : rneNat r ≤ ⌊r⌋.toNat + 1 := by
  dsimp only [rneNat]
  split
  · omega
  · split <;> omega

private theorem floor_toNat_le_rneNat (r : ℚ) : ⌊r⌋.toNat ≤ rneNat r := by
  dsimp only [rneNat]
  split
  · omega
  · split <;> omega

private theorem rneNat_le_of_lt_nat {r : ℚ} {N : Nat} (hr : 0 ≤ r) (hlt : r < (N : ℚ)) :
    rneNat r ≤ N := by
  have hf0 : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  have hflt : ⌊r⌋ < (N : ℤ) := Int.floor_lt.mpr (by simpa [Int.cast_natCast] using hlt)
  have hle : ⌊r⌋.toNat + 1 ≤ N := by omega
  exact Nat.le_trans (rneNat_le_add_one r) hle

private theorem nat_le_rneNat_of_le {r : ℚ} {N : Nat} (hle : (N : ℚ) ≤ r) :
    N ≤ rneNat r := by
  have hfl : (N : ℤ) ≤ ⌊r⌋ := Int.le_floor.mpr (by simpa [Int.cast_natCast] using hle)
  have hle' : N ≤ ⌊r⌋.toNat := by omega
  exact Nat.le_trans hle' (floor_toNat_le_rneNat r)

private theorem rneNat_mono {r₁ r₂ : ℚ} (h0 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    rneNat r₁ ≤ rneNat r₂ := by
  have hfl1 : 0 ≤ ⌊r₁⌋ := Int.floor_nonneg.mpr h0
  have hfl12 : ⌊r₁⌋ ≤ ⌊r₂⌋ := Int.floor_mono hle
  have hn12 : ⌊r₁⌋.toNat ≤ ⌊r₂⌋.toNat := by omega
  by_cases hlt : ⌊r₁⌋.toNat < ⌊r₂⌋.toNat
  · have h1 := rneNat_le_add_one r₁
    have h2 := floor_toNat_le_rneNat r₂
    omega
  · have hneq : ⌊r₁⌋.toNat = ⌊r₂⌋.toNat := by omega
    have hmod : ⌊r₁⌋.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
    dsimp only [rneNat]
    rw [← hneq]
    split
    · split
      · omega
      · split <;> omega
    · split
      · split
        · exfalso; linarith
        · split <;> omega
      · split
        · exfalso; linarith
        · split
          · exfalso
            rename_i h1a h1b _ h2b
            have h1gt : (1 : ℚ) / 2 < r₁ - (⌊r₁⌋.toNat : ℚ) :=
              lt_of_le_of_ne (not_lt.mp h1a) (Ne.symm h1b)
            linarith
          · omega

private theorem shiftRight_zero (em : ExtendedMantissa) : em >>> 0 = em := rfl

private theorem shiftRight_succ (em : ExtendedMantissa) (k : Nat) :
    em >>> (k + 1) = (em >>> k).shiftRightOne := rfl

private theorem shiftRight_mantissa (m k : Nat) :
    ((⟨m, false, false⟩ : ExtendedMantissa) >>> k).mantissa = m / 2 ^ k := by
  induction k with
  | zero => simp [shiftRight_zero]
  | succ k ih =>
    rw [shiftRight_succ]
    dsimp only [ExtendedMantissa.shiftRightOne]
    rw [ih, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem mod_two_pow_succ (m k : Nat) :
    m % 2 ^ (k + 1) = (m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k := by
  have h1 : m = (m / 2 ^ k) * 2 ^ k + m % 2 ^ k := by
    have h := Nat.div_add_mod m (2 ^ k)
    rw [Nat.mul_comm] at h
    exact h.symm
  have h2 : m / 2 ^ k = (m / 2 ^ k / 2) * 2 + m / 2 ^ k % 2 := by
    have h := Nat.div_add_mod (m / 2 ^ k) 2
    rw [Nat.mul_comm] at h
    exact h.symm
  have hdiv : m / 2 ^ k / 2 = m / 2 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hmul : m = (m / 2 ^ (k + 1)) * 2 ^ (k + 1) + ((m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k) := by
    calc
      m = (m / 2 ^ k) * 2 ^ k + m % 2 ^ k := h1
      _ = ((m / 2 ^ (k + 1)) * 2 + m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k := by rw [← hdiv, ← h2]
      _ = (m / 2 ^ (k + 1)) * (2 * 2 ^ k) + ((m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = (m / 2 ^ (k + 1)) * 2 ^ (k + 1) + ((m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  have hlt1 : m / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlt2 : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hrlt : (m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have : (m / 2 ^ k % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  conv_lhs => rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]

private theorem shiftRight_or_bits (m k : Nat) :
    let em := (⟨m, false, false⟩ : ExtendedMantissa) >>> k
    (em.roundBit || em.stickyBit) = (m % 2 ^ k != 0) := by
  induction k with
  | zero => simp [shiftRight_zero, Nat.mod_one]
  | succ k ih =>
    rw [shiftRight_succ]
    dsimp only [ExtendedMantissa.shiftRightOne] at ih ⊢
    rw [shiftRight_mantissa, ih, mod_two_pow_succ]
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> rw [h]
    · by_cases hm0 : m % 2 ^ k = 0 <;> simp [hm0]
    · have hne : 1 * 2 ^ k + m % 2 ^ k ≠ 0 := by omega
      simp [Nat.add_eq_zero_iff]

private theorem shiftRight_succ_bits (m k : Nat) :
    let em := (⟨m, false, false⟩ : ExtendedMantissa) >>> (k + 1)
    em.roundBit = (m / 2 ^ k % 2 != 0) ∧ em.stickyBit = (m % 2 ^ k != 0) := by
  rw [shiftRight_succ]
  dsimp only [ExtendedMantissa.shiftRightOne]
  rw [shiftRight_mantissa, shiftRight_or_bits]
  exact ⟨rfl, rfl⟩

private theorem shiftRight_roundedMantissa (m k : Nat) :
    ((⟨m, false, false⟩ : ExtendedMantissa) >>> k).roundedMantissa =
      rneNat ((m : ℚ) / (2 : ℚ) ^ k) := by
  cases k with
  | zero =>
    simp [shiftRight_zero, ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, rneNat_natCast]
  | succ k =>
    let q := m / 2 ^ (k + 1)
    let r := m % 2 ^ (k + 1)
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := pow_pos (by norm_num) (k + 1)
    have hpowk_pos : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos (by norm_num) k
    have hdiv_mod : m = q * 2 ^ (k + 1) + r := by
      have h := Nat.div_add_mod m (2 ^ (k + 1))
      rw [Nat.mul_comm] at h
      exact h.symm
    have hr_lt : r < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos (k + 1))
    have hm_q : (m : ℚ) = (q : ℚ) * (2 : ℚ) ^ (k + 1) + (r : ℚ) := by
      have h' : (m : ℚ) = ((q * 2 ^ (k + 1) + r : Nat) : ℚ) := congrArg Nat.cast hdiv_mod
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h'
    have hr_lt_q : (r : ℚ) < (2 : ℚ) ^ (k + 1) := by
      have h' : (r : ℚ) < ((2 ^ (k + 1) : Nat) : ℚ) := Nat.cast_lt.mpr hr_lt
      simpa [Nat.cast_pow] using h'
    have hdiv_eq : (m : ℚ) / (2 : ℚ) ^ (k + 1) = (q : ℚ) + (r : ℚ) / (2 : ℚ) ^ (k + 1) := by
      rw [hm_q, add_div, mul_div_cancel_right₀ _ (ne_of_gt hpow_pos)]
    have hfl_ge : ((q : ℤ) : ℚ) ≤ (m : ℚ) / (2 : ℚ) ^ (k + 1) := by
      rw [hdiv_eq]
      have hnonneg : (0 : ℚ) ≤ (r : ℚ) / (2 : ℚ) ^ (k + 1) :=
        div_nonneg (Nat.cast_nonneg r) (le_of_lt hpow_pos)
      simpa using le_add_of_nonneg_right (a := (q : ℚ)) hnonneg
    have hfl_lt : (m : ℚ) / (2 : ℚ) ^ (k + 1) < ((q : ℤ) : ℚ) + 1 := by
      rw [hdiv_eq]
      have : (r : ℚ) / (2 : ℚ) ^ (k + 1) < 1 := (div_lt_one hpow_pos).mpr hr_lt_q
      simpa using add_lt_add_left this (q : ℚ)
    have hfloor : ⌊(m : ℚ) / (2 : ℚ) ^ (k + 1)⌋ = (q : ℤ) :=
      Int.floor_eq_iff.mpr ⟨hfl_ge, hfl_lt⟩
    have hfrac : (m : ℚ) / (2 : ℚ) ^ (k + 1) - (q : ℚ) = (r : ℚ) / (2 : ℚ) ^ (k + 1) := by
      rw [hdiv_eq]; ring
    have hpow_succ : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by
      rw [pow_succ']
    have hhalf : (1 : ℚ) / 2 = (2 : ℚ) ^ k / (2 : ℚ) ^ (k + 1) := by
      rw [hpow_succ]
      field_simp [ne_of_gt hpowk_pos]
    have hbits := shiftRight_succ_bits m k
    have hmant : ((⟨m, false, false⟩ : ExtendedMantissa) >>> (k + 1)).mantissa = q :=
      shiftRight_mantissa m (k + 1)
    have hr_decomp : r = (m / 2 ^ k % 2) * 2 ^ k + m % 2 ^ k := mod_two_pow_succ m k
    have hm_mod_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    dsimp only [ExtendedMantissa.roundedMantissa, rneNat]
    rw [hfloor, Int.toNat_natCast, hfrac, hhalf]
    rcases em : ((⟨m, false, false⟩ : ExtendedMantissa) >>> (k + 1)) with ⟨m', rb, sb⟩
    have hm_eq : m' = q := by
      rw [← hmant, em]
    subst hm_eq
    rw [em] at hbits
    dsimp only at hbits
    rcases hbits with ⟨hrb, hsb⟩
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with hdiv2 | hdiv2
    · have hrb' : rb = false := by simp [hrb, hdiv2]
      subst hrb'
      have hr_lt_k : r < 2 ^ k := by rw [hr_decomp, hdiv2]; omega
      have hr_lt_kq : (r : ℚ) < (2 : ℚ) ^ k := by
        have h' : (r : ℚ) < ((2 ^ k : Nat) : ℚ) := Nat.cast_lt.mpr hr_lt_k
        simpa [Nat.cast_pow] using h'
      have hdiv_lt : (r : ℚ) / (2 : ℚ) ^ (k + 1) < (2 : ℚ) ^ k / (2 : ℚ) ^ (k + 1) :=
        div_lt_div_of_pos_right hr_lt_kq hpow_pos
      simp only [hdiv_lt, ite_true]
      cases sb <;> rfl
    · have hrb' : rb = true := by simp [hrb, hdiv2]
      subst hrb'
      by_cases hm0 : m % 2 ^ k = 0
      · have hsb' : sb = false := by simp [hsb, hm0]
        subst hsb'
        have hr_eq_k : r = 2 ^ k := by rw [hr_decomp, hdiv2, hm0]; omega
        have hr_eq_kq : (r : ℚ) = (2 : ℚ) ^ k := by
          have h' : (r : ℚ) = ((2 ^ k : Nat) : ℚ) := congrArg Nat.cast hr_eq_k
          simpa [Nat.cast_pow] using h'
        rw [hr_eq_kq]
        simp [ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
      · have hsb' : sb = true := by simp [hsb, hm0]
        subst hsb'
        have hr_gt_k : 2 ^ k < r := by rw [hr_decomp, hdiv2]; omega
        have hr_gt_kq : (2 : ℚ) ^ k < (r : ℚ) := by
          have h' : ((2 ^ k : Nat) : ℚ) < (r : ℚ) := Nat.cast_lt.mpr hr_gt_k
          simpa [Nat.cast_pow] using h'
        have hdiv_gt : (2 : ℚ) ^ k / (2 : ℚ) ^ (k + 1) < (r : ℚ) / (2 : ℚ) ^ (k + 1) :=
          div_lt_div_of_pos_right hr_gt_kq hpow_pos
        have hnot_lt : ¬ (r : ℚ) / (2 : ℚ) ^ (k + 1) < (2 : ℚ) ^ k / (2 : ℚ) ^ (k + 1) :=
          not_lt_of_gt hdiv_gt
        have hne : (r : ℚ) / (2 : ℚ) ^ (k + 1) ≠ (2 : ℚ) ^ k / (2 : ℚ) ^ (k + 1) :=
          ne_of_gt hdiv_gt
        simp [hnot_lt, hne, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]

private def roundPosVal (spec : Format) (q : ℚ) (t : Int) : ℚ :=
  let E := spec.targetExponent t
  (rneNat (q * (2 : ℚ) ^ (-E)) : ℚ) * (2 : ℚ) ^ E

private theorem roundPosVal_nonneg (spec : Format) (q : ℚ) (t : Int) :
    0 ≤ roundPosVal spec q t := by
  dsimp only [roundPosVal]
  exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (zpow_pos (by norm_num) _))

private theorem totalExponent_bounds {m : Nat} (hm : 0 < m) (e : Int) :
    (2 : ℚ) ^ (totalExponent m e - 1) ≤ (m : ℚ) * (2 : ℚ) ^ e ∧
      (m : ℚ) * (2 : ℚ) ^ e < (2 : ℚ) ^ (totalExponent m e) := by
  have hm_ne : m ≠ 0 := Nat.ne_zero_of_lt hm
  have hlo : 2 ^ m.log2 ≤ m := Nat.log2_self_le hm_ne
  have hhi : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have hlo_q : (2 : ℚ) ^ (m.log2 : Int) ≤ (m : ℚ) := by
    have h' : ((2 ^ m.log2 : Nat) : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hlo
    simpa [Nat.cast_pow, zpow_natCast] using h'
  have hhi_q : (m : ℚ) < (2 : ℚ) ^ ((m.log2 + 1 : Nat) : Int) := by
    have hpow_nat : (2 : ℚ) ^ ((m.log2 + 1 : Nat) : Int) = ((2 ^ (m.log2 + 1) : Nat) : ℚ) := by
      rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [hpow_nat]
    exact Nat.cast_lt.mpr hhi
  have h2e_pos : (0 : ℚ) < (2 : ℚ) ^ e := zpow_pos (by norm_num) e
  dsimp only [totalExponent]
  have hpow1 : (↑m.log2 + 1 + e - 1 : Int) = (m.log2 : Int) + e := by omega
  have hpow2 : (↑m.log2 + 1 + e : Int) = ((m.log2 + 1 : Nat) : Int) + e := by push_cast; omega
  constructor
  · rw [hpow1, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right hlo_q (le_of_lt h2e_pos)
  · rw [hpow2, zpow_add₀ (by norm_num)]
    exact mul_lt_mul_of_pos_right hhi_q h2e_pos

private theorem roundPosVal_mono {spec : Format} {q₁ q₂ : ℚ} {t₁ t₂ : Int}
    (hle : q₁ ≤ q₂)
    (h₁ : (2 : ℚ) ^ (t₁ - 1) ≤ q₁ ∧ q₁ < (2 : ℚ) ^ t₁)
    (h₂ : (2 : ℚ) ^ (t₂ - 1) ≤ q₂ ∧ q₂ < (2 : ℚ) ^ t₂) :
    roundPosVal spec q₁ t₁ ≤ roundPosVal spec q₂ t₂ := by
  have hq1_nonneg : 0 ≤ q₁ := le_trans (le_of_lt (zpow_pos (by norm_num) (t₁ - 1))) h₁.1
  have ht_lt : t₁ - 1 < t₂ :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp (lt_of_le_of_lt (le_trans h₁.1 hle) h₂.2)
  have ht_le : t₁ ≤ t₂ := by omega
  let E₁ := spec.targetExponent t₁
  let E₂ := spec.targetExponent t₂
  have hE_le : E₁ ≤ E₂ := by
    dsimp only [E₁, E₂, Format.targetExponent]
    omega
  by_cases hE_eq : E₁ = E₂
  · dsimp only [roundPosVal]
    change (rneNat (q₁ * (2 : ℚ) ^ (-E₁)) : ℚ) * (2 : ℚ) ^ E₁ ≤
      (rneNat (q₂ * (2 : ℚ) ^ (-E₂)) : ℚ) * (2 : ℚ) ^ E₂
    rw [← hE_eq]
    have h2n_pos : (0 : ℚ) ≤ (2 : ℚ) ^ (-E₁) := le_of_lt (zpow_pos (by norm_num) (-E₁))
    have h2_pos : (0 : ℚ) ≤ (2 : ℚ) ^ E₁ := le_of_lt (zpow_pos (by norm_num) E₁)
    have hrne : rneNat (q₁ * (2 : ℚ) ^ (-E₁)) ≤ rneNat (q₂ * (2 : ℚ) ^ (-E₁)) :=
      rneNat_mono (mul_nonneg hq1_nonneg h2n_pos) (mul_le_mul_of_nonneg_right hle h2n_pos)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrne) h2_pos
  · have hE_lt : E₁ < E₂ := lt_of_le_of_ne hE_le hE_eq
    have hE2_eq : E₂ = t₂ - spec.mantissaBits := by
      dsimp only [E₁, E₂, Format.targetExponent] at hE_lt ⊢
      omega
    have ht1_lt : t₁ < t₂ := by
      dsimp only [E₁, E₂, Format.targetExponent] at hE_lt
      omega
    have hP_ge : 2 ≤ (spec.mantissaBits : Int) := by
      have := spec.hm
      dsimp only [Format.mantissaBits]
      omega
    have hE1_lt_t2 : E₁ < t₂ - 1 := by omega
    let k₁ := (t₂ - 1 - E₁).toNat
    have hk₁_eq : (k₁ : Int) = t₂ - 1 - E₁ := by omega
    have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ (-E₁) := zpow_pos (by norm_num) (-E₁)
    have hq1_bound : q₁ < (2 : ℚ) ^ (t₂ - 1) :=
      lt_of_lt_of_le h₁.2 (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hq1_scaled : q₁ * (2 : ℚ) ^ (-E₁) < ((2 ^ k₁ : Nat) : ℚ) := by
      have hpow : (2 : ℚ) ^ (t₂ - 1) * (2 : ℚ) ^ (-E₁) = ((2 ^ k₁ : Nat) : ℚ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← sub_eq_add_neg, ← hk₁_eq, zpow_natCast,
          Nat.cast_pow]
        simp
      rw [← hpow]
      exact mul_lt_mul_of_pos_right hq1_bound h2n_pos
    have hrne1 : rneNat (q₁ * (2 : ℚ) ^ (-E₁)) ≤ 2 ^ k₁ :=
      rneNat_le_of_lt_nat (mul_nonneg hq1_nonneg (le_of_lt h2n_pos)) hq1_scaled
    have h_lhs : roundPosVal spec q₁ t₁ ≤ (2 : ℚ) ^ (t₂ - 1) := by
      dsimp only [roundPosVal]
      change (rneNat (q₁ * (2 : ℚ) ^ (-E₁)) : ℚ) * (2 : ℚ) ^ E₁ ≤ (2 : ℚ) ^ (t₂ - 1)
      have hrne1_q : (rneNat (q₁ * (2 : ℚ) ^ (-E₁)) : ℚ) ≤ ((2 ^ k₁ : Nat) : ℚ) :=
        Nat.cast_le.mpr hrne1
      have h2E1_nonneg : (0 : ℚ) ≤ (2 : ℚ) ^ E₁ := le_of_lt (zpow_pos (by norm_num) E₁)
      have hpow : ((2 ^ k₁ : Nat) : ℚ) * (2 : ℚ) ^ E₁ = (2 : ℚ) ^ (t₂ - 1) := by
        have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hk₁_eq, ← zpow_add₀ h2_ne]
        have hidx : t₂ - 1 - E₁ + E₁ = t₂ - 1 := by omega
        rw [hidx]
      calc
        (rneNat (q₁ * (2 : ℚ) ^ (-E₁)) : ℚ) * (2 : ℚ) ^ E₁ ≤ ((2 ^ k₁ : Nat) : ℚ) * (2 : ℚ) ^ E₁ :=
          mul_le_mul_of_nonneg_right hrne1_q h2E1_nonneg
        _ = (2 : ℚ) ^ (t₂ - 1) := hpow
    have hk2_eq : ((spec.mantissaBitsWithoutImplicit : Nat) : Int) = t₂ - 1 - E₂ := by
      dsimp only [Format.mantissaBits] at hE2_eq
      omega
    have h2n2_pos : (0 : ℚ) ≤ (2 : ℚ) ^ (-E₂) := le_of_lt (zpow_pos (by norm_num) (-E₂))
    have hq2_scaled : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) ≤ q₂ * (2 : ℚ) ^ (-E₂) := by
      have hpow : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) =
          (2 : ℚ) ^ (t₂ - 1) * (2 : ℚ) ^ (-E₂) := by
        have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hk2_eq, ← zpow_add₀ h2_ne]
        have hidx : t₂ - 1 - E₂ = t₂ - 1 + -E₂ := by omega
        rw [hidx]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right h₂.1 h2n2_pos
    have hrne2 : 2 ^ spec.mantissaBitsWithoutImplicit ≤ rneNat (q₂ * (2 : ℚ) ^ (-E₂)) :=
      nat_le_rneNat_of_le hq2_scaled
    have h_rhs : (2 : ℚ) ^ (t₂ - 1) ≤ roundPosVal spec q₂ t₂ := by
      dsimp only [roundPosVal]
      change (2 : ℚ) ^ (t₂ - 1) ≤ (rneNat (q₂ * (2 : ℚ) ^ (-E₂)) : ℚ) * (2 : ℚ) ^ E₂
      have hrne2_q : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) ≤
          (rneNat (q₂ * (2 : ℚ) ^ (-E₂)) : ℚ) := Nat.cast_le.mpr hrne2
      have h2E2_nonneg : (0 : ℚ) ≤ (2 : ℚ) ^ E₂ := le_of_lt (zpow_pos (by norm_num) E₂)
      have hpow : (2 : ℚ) ^ (t₂ - 1) = ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) * (2 : ℚ) ^ E₂ := by
        have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hk2_eq, ← zpow_add₀ h2_ne]
        have hidx : t₂ - 1 = t₂ - 1 - E₂ + E₂ := by omega
        conv_lhs => rw [hidx]
      calc
        (2 : ℚ) ^ (t₂ - 1) = ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) * (2 : ℚ) ^ E₂ := hpow
        _ ≤ (rneNat (q₂ * (2 : ℚ) ^ (-E₂)) : ℚ) * (2 : ℚ) ^ E₂ :=
          mul_le_mul_of_nonneg_right hrne2_q h2E2_nonneg
    exact le_trans h_lhs h_rhs

private theorem decreaseExponent_spec {m : Nat} (hm : 0 < m) (e tExp : Int) :
    let res := decreaseExponent m e tExp
    0 < res.1 ∧ res.2 ≤ tExp ∧
    ((res.1 : ℚ) * (2 : ℚ) ^ res.2 = (m : ℚ) * (2 : ℚ) ^ e) ∧
    totalExponent res.1 res.2 = totalExponent m e := by
  dsimp only [decreaseExponent]
  let k := (e - tExp).toNat
  have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm_shift : m <<< k = m * 2 ^ k := Nat.shiftLeft_eq m k
  have hm1 : 0 < m <<< k := by rw [hm_shift]; exact Nat.mul_pos hm hk_pos
  have he2 : e - (k : Int) ≤ tExp := by omega
  have hq : ((m <<< k : Nat) : ℚ) * (2 : ℚ) ^ (e - (k : Int)) = (m : ℚ) * (2 : ℚ) ^ e := by
    have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
    rw [hm_shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
    rw [mul_assoc, ← zpow_add₀ h2_ne]
    have hidx : (k : Int) + (e - (k : Int)) = e := by omega
    rw [hidx]
  have hlog : (m * 2 ^ k).log2 = m.log2 + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm_k_ne : m * 2 ^ k ≠ 0 := Nat.ne_zero_of_lt (Nat.mul_pos hm (Nat.two_pow_pos k))
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (m * 2 ^ k) 2, Nat.log2_two_mul hm_k_ne, ih]
      omega
  have htot : totalExponent (m <<< k) (e - (k : Int)) = totalExponent m e := by
    dsimp only [totalExponent]
    rw [hm_shift, hlog]
    push_cast
    omega
  exact ⟨hm1, he2, hq, htot⟩

private theorem shiftToTargetExponent_exact_eq (spec : Format) (m : Nat) (e : Int) :
    shiftToTargetExponent spec m e .exact =
      ((⟨m, false, false⟩ : ExtendedMantissa) >>> (spec.targetExponent (totalExponent m e) - e).toNat,
        e + ↑(spec.targetExponent (totalExponent m e) - e).toNat) := rfl

private theorem roundWithAccuracy_eq_zero {spec : Format} {s : Sign} {m : Nat} {e : Int}
    {acc : Accuracy}
    (h : (shiftToTargetExponent spec (shiftToTargetExponent spec m e acc).1.roundedMantissa
        (shiftToTargetExponent spec m e acc).2 .exact).1.mantissa = 0) :
    roundWithAccuracy spec s m e acc = .zero s :=
  dite_eq_left h

private theorem roundWithAccuracy_eq_finite {spec : Format} {s : Sign} {m : Nat} {e : Int}
    {acc : Accuracy} {m_out : Nat} {e_out : Int} (hm_out : 0 < m_out)
    (hm_eq : (shiftToTargetExponent spec (shiftToTargetExponent spec m e acc).1.roundedMantissa
        (shiftToTargetExponent spec m e acc).2 .exact).1.mantissa = m_out)
    (he_eq : (shiftToTargetExponent spec (shiftToTargetExponent spec m e acc).1.roundedMantissa
        (shiftToTargetExponent spec m e acc).2 .exact).2 = e_out) :
    roundWithAccuracy spec s m e acc = .finite s m_out e_out hm_out := by
  have hne : (shiftToTargetExponent spec (shiftToTargetExponent spec m e acc).1.roundedMantissa
      (shiftToTargetExponent spec m e acc).2 .exact).1.mantissa ≠ 0 := by
    rw [hm_eq]
    exact Nat.ne_zero_of_lt hm_out
  unfold roundWithAccuracy
  dsimp only
  rw [dite_eq_right hne]
  simp only [hm_eq, he_eq]

private theorem roundWithAccuracy_exact_spec {spec : Format} (s : Sign) {m' : Nat} {e' : Int}
    (hm' : 0 < m') (he' : e' ≤ spec.targetExponent (totalExponent m' e')) :
    let r := roundWithAccuracy spec s m' e' .exact
    IsCanonical spec r ∧ r.isFinite = true ∧
    toRat r = (match s with | .positive => 1 | .negative => -1) *
      roundPosVal spec ((m' : ℚ) * (2 : ℚ) ^ e') (totalExponent m' e') := by
  let t := totalExponent m' e'
  let E := spec.targetExponent t
  have he't : e' ≤ E := he'
  let k := (E - e').toNat
  have hk_eq : (k : Int) = E - e' := by omega
  have he1 : e' + (k : Int) = E := by omega
  let em₁ := (⟨m', false, false⟩ : ExtendedMantissa) >>> k
  let roundedEm₁ := em₁.roundedMantissa
  have hshift1 : shiftToTargetExponent spec m' e' .exact = (em₁, E) := by
    rw [shiftToTargetExponent_exact_eq, he1]
  have hrounded : roundedEm₁ = rneNat (((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E)) := by
    dsimp only [roundedEm₁, em₁]
    rw [shiftRight_roundedMantissa]
    congr 1
    rw [← zpow_natCast, hk_eq, div_eq_mul_inv, ← zpow_neg, mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2
    omega
  have hq_nonneg : 0 ≤ (m' : ℚ) * (2 : ℚ) ^ e' :=
    mul_nonneg (Nat.cast_nonneg m') (le_of_lt (zpow_pos (by norm_num) e'))
  have hq_bounds := totalExponent_bounds hm' e'
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ (-E) := zpow_pos (by norm_num) (-E)
  have htE_le : t - E ≤ (spec.mantissaBits : Int) := by
    dsimp only [E, t, Format.targetExponent]
    omega
  have hscaled_lt : ((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E) < ((2 ^ spec.mantissaBits : Nat) : ℚ) := by
    have hlt1 : ((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E) < (2 : ℚ) ^ t * (2 : ℚ) ^ (-E) :=
      mul_lt_mul_of_pos_right hq_bounds.2 h2n_pos
    have hpow : (2 : ℚ) ^ t * (2 : ℚ) ^ (-E) ≤ (2 : ℚ) ^ (spec.mantissaBits : Int) := by
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hcast : (2 : ℚ) ^ (spec.mantissaBits : Int) = ((2 ^ spec.mantissaBits : Nat) : ℚ) := by
      rw [zpow_natCast, Nat.cast_pow]
      simp
    exact lt_of_lt_of_le hlt1 (hcast ▸ hpow)
  have hrounded_le : roundedEm₁ ≤ 2 ^ spec.mantissaBits := by
    rw [hrounded]
    exact rneNat_le_of_lt_nat (mul_nonneg hq_nonneg (le_of_lt h2n_pos)) hscaled_lt
  have hE_min : spec.minExponent ≤ E := by
    dsimp only [E, Format.targetExponent]
    omega
  have h2P_eq : 2 ^ spec.mantissaBits = 2 * 2 ^ spec.mantissaBitsWithoutImplicit := by
    dsimp only [Format.mantissaBits]
    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two, Nat.two_mul]
  by_cases h0 : roundedEm₁ = 0
  · have hshift0 : ∀ n : Nat, ((⟨0, false, false⟩ : ExtendedMantissa) >>> n).mantissa = 0 := by
      intro n
      rw [shiftRight_mantissa, Nat.zero_div]
    have hfin0 : (shiftToTargetExponent spec (shiftToTargetExponent spec m' e' .exact).1.roundedMantissa
        (shiftToTargetExponent spec m' e' .exact).2 .exact).1.mantissa = 0 := by
      rw [hshift1]
      change ((⟨roundedEm₁, false, false⟩ : ExtendedMantissa) >>>
        (spec.targetExponent (totalExponent roundedEm₁ E) - E).toNat).mantissa = 0
      rw [h0, hshift0]
    dsimp only
    rw [roundWithAccuracy_eq_zero hfin0]
    refine ⟨trivial, rfl, ?_⟩
    have hrne0 : rneNat (((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E)) = 0 := by
      rw [← hrounded, h0]
    dsimp only [toRat, roundPosVal]
    change 0 = (match s with | .positive => 1 | .negative => -1) *
      ((rneNat (((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E)) : ℚ) * (2 : ℚ) ^ E)
    rw [hrne0]
    simp
  · have hpos_r : 0 < roundedEm₁ := Nat.pos_of_ne_zero h0
    by_cases hfull : roundedEm₁ = 2 ^ spec.mantissaBits
    · have hlog_full : roundedEm₁.log2 = spec.mantissaBits := by
        rw [hfull, Nat.log2_two_pow]
      have ht2 : totalExponent roundedEm₁ E = spec.mantissaBits + 1 + E := by
        dsimp only [totalExponent]
        rw [hlog_full]
      have hE2 : spec.targetExponent (totalExponent roundedEm₁ E) = E + 1 := by
        dsimp only [Format.targetExponent]
        rw [ht2]
        omega
      have hsh2 : (spec.targetExponent (totalExponent roundedEm₁ E) - E).toNat = 1 := by
        rw [hE2]
        omega
      have hshift2 : shiftToTargetExponent spec (shiftToTargetExponent spec m' e' .exact).1.roundedMantissa
          (shiftToTargetExponent spec m' e' .exact).2 .exact =
          ((⟨roundedEm₁, false, false⟩ : ExtendedMantissa) >>> 1, E + 1) := by
        rw [hshift1]
        change ((⟨roundedEm₁, false, false⟩ : ExtendedMantissa) >>>
          (spec.targetExponent (totalExponent roundedEm₁ E) - E).toNat,
          E + ↑(spec.targetExponent (totalExponent roundedEm₁ E) - E).toNat) = _
        rw [hsh2]
        simp
      have hfin_eq : (shiftToTargetExponent spec (shiftToTargetExponent spec m' e' .exact).1.roundedMantissa
          (shiftToTargetExponent spec m' e' .exact).2 .exact).1.mantissa =
          2 ^ spec.mantissaBitsWithoutImplicit := by
        rw [hshift2]
        dsimp only
        rw [shiftRight_mantissa, hfull, h2P_eq, Nat.pow_one, Nat.mul_comm 2 _,
          Nat.mul_div_left _ (by omega)]
      have hexp_eq : (shiftToTargetExponent spec (shiftToTargetExponent spec m' e' .exact).1.roundedMantissa
          (shiftToTargetExponent spec m' e' .exact).2 .exact).2 = E + 1 := by
        rw [hshift2]
      dsimp only
      rw [roundWithAccuracy_eq_finite (Nat.two_pow_pos spec.mantissaBitsWithoutImplicit) hfin_eq hexp_eq]
      refine ⟨?_, rfl, ?_⟩
      · right
        refine ⟨by omega, le_refl _, ?_⟩
        rw [h2P_eq]
        have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit
        omega
      · cases s
        · dsimp only [toRat, roundPosVal]
          change -(((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) * (2 : ℚ) ^ (E + 1)) =
            -1 * ((rneNat (((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E)) : ℚ) * (2 : ℚ) ^ E)
          rw [← hrounded, hfull, h2P_eq, neg_one_mul, neg_inj, Nat.cast_mul, Nat.cast_ofNat,
            zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
          ring
        · dsimp only [toRat, roundPosVal]
          change ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) * (2 : ℚ) ^ (E + 1) =
            1 * ((rneNat (((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E)) : ℚ) * (2 : ℚ) ^ E)
          rw [← hrounded, hfull, h2P_eq, one_mul, Nat.cast_mul, Nat.cast_ofNat,
            zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
          ring
    · have hlt_full : roundedEm₁ < 2 ^ spec.mantissaBits := by omega
      have hlog_lt : roundedEm₁.log2 < spec.mantissaBits :=
        (Nat.log2_lt h0).mpr hlt_full
      have hE2_le : spec.targetExponent (totalExponent roundedEm₁ E) ≤ E := by
        dsimp only [Format.targetExponent, totalExponent]
        omega
      have hE2_ge : E ≤ spec.targetExponent (totalExponent roundedEm₁ E) := by
        by_cases hEmin : E = spec.minExponent
        · dsimp only [Format.targetExponent]
          omega
        · have hEt : E = t - spec.mantissaBits := by
            dsimp only [E, Format.targetExponent] at hEmin ⊢
            omega
          have hge_M : 2 ^ spec.mantissaBitsWithoutImplicit ≤ roundedEm₁ := by
            have hk_sub : ((spec.mantissaBitsWithoutImplicit : Nat) : Int) = t - 1 - E := by
              dsimp only [Format.mantissaBits] at hEt
              omega
            have hscaled_ge : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) ≤
                ((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E) := by
              have hpow : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) =
                  (2 : ℚ) ^ (t - 1) * (2 : ℚ) ^ (-E) := by
                have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
                rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hk_sub, ← zpow_add₀ h2_ne]
                have hidx : t - 1 - E = t - 1 + -E := by omega
                rw [hidx]
              rw [hpow]
              exact mul_le_mul_of_nonneg_right hq_bounds.1 (le_of_lt h2n_pos)
            rw [hrounded]
            exact nat_le_rneNat_of_le hscaled_ge
          have hlog_ge : spec.mantissaBitsWithoutImplicit ≤ roundedEm₁.log2 :=
            (Nat.le_log2 h0).mpr hge_M
          dsimp only [Format.targetExponent, totalExponent, Format.mantissaBits]
          omega
      have hE2_eq : spec.targetExponent (totalExponent roundedEm₁ E) = E :=
        le_antisymm hE2_le hE2_ge
      have hsh2 : (spec.targetExponent (totalExponent roundedEm₁ E) - E).toNat = 0 := by
        rw [hE2_eq]
        omega
      have hshift2 : shiftToTargetExponent spec (shiftToTargetExponent spec m' e' .exact).1.roundedMantissa
          (shiftToTargetExponent spec m' e' .exact).2 .exact =
          (⟨roundedEm₁, false, false⟩, E) := by
        rw [hshift1]
        change ((⟨roundedEm₁, false, false⟩ : ExtendedMantissa) >>>
          (spec.targetExponent (totalExponent roundedEm₁ E) - E).toNat,
          E + ↑(spec.targetExponent (totalExponent roundedEm₁ E) - E).toNat) = _
        rw [hsh2, shiftRight_zero]
        simp
      have hfin_eq : (shiftToTargetExponent spec (shiftToTargetExponent spec m' e' .exact).1.roundedMantissa
          (shiftToTargetExponent spec m' e' .exact).2 .exact).1.mantissa = roundedEm₁ := by
        rw [hshift2]
      have hexp_eq : (shiftToTargetExponent spec (shiftToTargetExponent spec m' e' .exact).1.roundedMantissa
          (shiftToTargetExponent spec m' e' .exact).2 .exact).2 = E := by
        rw [hshift2]
      dsimp only
      rw [roundWithAccuracy_eq_finite hpos_r hfin_eq hexp_eq]
      refine ⟨?_, rfl, ?_⟩
      · by_cases hsub : roundedEm₁ < 2 ^ spec.mantissaBitsWithoutImplicit
        · left
          refine ⟨?_, hsub⟩
          by_contra hE_ne
          have hEt : E = t - spec.mantissaBits := by
            dsimp only [E, Format.targetExponent] at hE_ne ⊢
            omega
          have hk_sub : ((spec.mantissaBitsWithoutImplicit : Nat) : Int) = t - 1 - E := by
            dsimp only [Format.mantissaBits] at hEt
            omega
          have hscaled_ge : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) ≤
              ((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E) := by
            have hpow : ((2 ^ spec.mantissaBitsWithoutImplicit : Nat) : ℚ) =
                (2 : ℚ) ^ (t - 1) * (2 : ℚ) ^ (-E) := by
              have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hk_sub, ← zpow_add₀ h2_ne]
              have hidx : t - 1 - E = t - 1 + -E := by omega
              rw [hidx]
            rw [hpow]
            exact mul_le_mul_of_nonneg_right hq_bounds.1 (le_of_lt h2n_pos)
          have hge_M : 2 ^ spec.mantissaBitsWithoutImplicit ≤ roundedEm₁ := by
            rw [hrounded]
            exact nat_le_rneNat_of_le hscaled_ge
          omega
        · right
          exact ⟨hE_min, by omega, hlt_full⟩
      · cases s
        · dsimp only [toRat, roundPosVal]
          change -((roundedEm₁ : ℚ) * (2 : ℚ) ^ E) =
            -1 * ((rneNat (((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E)) : ℚ) * (2 : ℚ) ^ E)
          rw [← hrounded]
          simp
        · dsimp only [toRat, roundPosVal]
          change (roundedEm₁ : ℚ) * (2 : ℚ) ^ E =
            1 * ((rneNat (((m' : ℚ) * (2 : ℚ) ^ e') * (2 : ℚ) ^ (-E)) : ℚ) * (2 : ℚ) ^ E)
          rw [← hrounded]
          simp

private theorem round_spec (spec : Format) (s : Sign) {m : Nat} (hm : 0 < m) (e : Int) :
    let r := UnpackedFloat.round spec s m e
    IsCanonical spec r ∧ r.isFinite = true ∧
    toRat r = (match s with | .positive => 1 | .negative => -1) *
      roundPosVal spec ((m : ℚ) * (2 : ℚ) ^ e) (totalExponent m e) := by
  dsimp only [UnpackedFloat.round]
  have hdec := decreaseExponent_spec hm e (spec.targetExponent (totalExponent m e))
  dsimp only at hdec
  rcases hdec with ⟨hm', he', hq, htot⟩
  have he'' : (decreaseExponent m e (spec.targetExponent (totalExponent m e))).2 ≤
      spec.targetExponent (totalExponent (decreaseExponent m e (spec.targetExponent (totalExponent m e))).1
        (decreaseExponent m e (spec.targetExponent (totalExponent m e))).2) := by
    rw [htot]
    exact he'
  have hrw := roundWithAccuracy_exact_spec s hm' he''
  dsimp only at hrw
  rw [hq, htot] at hrw
  exact hrw

private theorem toRat_round_canonical {spec : Format} {s : Sign} {m : Nat} {e : Int}
    {hm : 0 < m} (hc : IsCanonical spec (.finite s m e hm)) :
    toRat (UnpackedFloat.round spec s m e) = toRat (.finite s m e hm) := by
  have hr := round_spec spec s hm e
  dsimp only at hr
  rw [hr.2.2]
  dsimp only [roundPosVal]
  rw [targetExponent_eq_of_isCanonical hc]
  have hmul : ((m : ℚ) * (2 : ℚ) ^ e) * (2 : ℚ) ^ (-e) = (m : ℚ) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  rw [hmul, rneNat_natCast]
  cases s <;> dsimp only [toRat] <;> simp

private theorem normalize_isCanonical (spec : Format) (m e : Int) (z : Sign) :
    IsCanonical spec (normalize spec m e z) := by
  dsimp only [normalize]
  split
  · have hm : 0 < (-m).toNat := by
      rename_i hcmp
      have hlt : m < 0 := by
        by_cases h1 : m < 0
        · exact h1
        · by_cases h2 : m = 0
          · simp [compare, compareOfLessAndEq, h2] at hcmp
          · simp [compare, compareOfLessAndEq, h1, h2] at hcmp
      omega
    exact (round_spec spec .negative hm e).1
  · trivial
  · have hm : 0 < m.toNat := by
      rename_i hcmp
      have hgt : 0 < m := by
        by_cases h1 : m < 0
        · simp [compare, compareOfLessAndEq, h1] at hcmp
        · by_cases h2 : m = 0
          · simp [compare, compareOfLessAndEq, h2] at hcmp
          · omega
      omega
    exact (round_spec spec .positive hm e).1

private theorem normalize_isFinite (spec : Format) (m e : Int) (z : Sign) :
    (normalize spec m e z).isFinite = true := by
  dsimp only [normalize]
  split
  · have hm : 0 < (-m).toNat := by
      rename_i hcmp
      have hlt : m < 0 := by
        by_cases h1 : m < 0
        · exact h1
        · by_cases h2 : m = 0
          · simp [compare, compareOfLessAndEq, h2] at hcmp
          · simp [compare, compareOfLessAndEq, h1, h2] at hcmp
      omega
    exact (round_spec spec .negative hm e).2.1
  · rfl
  · have hm : 0 < m.toNat := by
      rename_i hcmp
      have hgt : 0 < m := by
        by_cases h1 : m < 0
        · simp [compare, compareOfLessAndEq, h1] at hcmp
        · by_cases h2 : m = 0
          · simp [compare, compareOfLessAndEq, h2] at hcmp
          · omega
      omega
    exact (round_spec spec .positive hm e).2.1

private theorem normalize_toRat_mono {spec : Format} {m₁ m₂ e₁ e₂ : Int} {z₁ z₂ : Sign}
    (hle : (m₁ : ℚ) * (2 : ℚ) ^ e₁ ≤ (m₂ : ℚ) * (2 : ℚ) ^ e₂) :
    toRat (normalize spec m₁ e₁ z₁) ≤ toRat (normalize spec m₂ e₂ z₂) := by
  have hval_lt_0 : ∀ {m : Int} {e : Int}, m < 0 → (m : ℚ) * (2 : ℚ) ^ e < 0 := by
    intro m e hm
    have hm_q : (m : ℚ) < 0 := Int.cast_lt_zero.mpr hm
    exact mul_neg_of_neg_of_pos hm_q (zpow_pos (by norm_num) e)
  have hval_gt_0 : ∀ {m : Int} {e : Int}, 0 < m → 0 < (m : ℚ) * (2 : ℚ) ^ e := by
    intro m e hm
    have hm_q : (0 : ℚ) < (m : ℚ) := Int.cast_pos.mpr hm
    exact mul_pos hm_q (zpow_pos (by norm_num) e)
  have hle_neg : ∀ {m : Int} {e : Int} (hm : m < 0),
      ((-m).toNat : ℚ) * (2 : ℚ) ^ e = -((m : ℚ) * (2 : ℚ) ^ e) := by
    intro m e hm
    have h1 : ((-m).toNat : Int) = -m := by omega
    have h2 : ((-m).toNat : ℚ) = -(m : ℚ) := by
      rw [← Int.cast_natCast, h1, Int.cast_neg]
    rw [h2, neg_mul]
  have hle_pos : ∀ {m : Int} {e : Int} (hm : 0 < m),
      (m.toNat : ℚ) * (2 : ℚ) ^ e = (m : ℚ) * (2 : ℚ) ^ e := by
    intro m e hm
    have h1 : (m.toNat : Int) = m := by omega
    have h2 : (m.toNat : ℚ) = (m : ℚ) := by
      rw [← Int.cast_natCast, h1]
    rw [h2]
  dsimp only [normalize]
  rcases lt_trichotomy m₁ 0 with hm1_lt | hm1_eq | hm1_gt <;>
    rcases lt_trichotomy m₂ 0 with hm2_lt | hm2_eq | hm2_gt
  · have hcmp1 : compare m₁ 0 = .lt := by simp [compare, compareOfLessAndEq, hm1_lt]
    have hcmp2 : compare m₂ 0 = .lt := by simp [compare, compareOfLessAndEq, hm2_lt]
    rw [hcmp1, hcmp2]
    have hp1 : 0 < (-m₁).toNat := by omega
    have hp2 : 0 < (-m₂).toNat := by omega
    rw [(round_spec spec .negative hp1 e₁).2.2, (round_spec spec .negative hp2 e₂).2.2]
    dsimp only
    rw [hle_neg hm1_lt, hle_neg hm2_lt]
    have hmono := roundPosVal_mono (spec := spec) (neg_le_neg hle)
      (by simpa [hle_neg hm2_lt] using totalExponent_bounds hp2 e₂)
      (by simpa [hle_neg hm1_lt] using totalExponent_bounds hp1 e₁)
    linarith
  · subst hm2_eq
    have hcmp1 : compare m₁ 0 = .lt := by simp [compare, compareOfLessAndEq, hm1_lt]
    have hcmp2 : compare (0 : Int) 0 = .eq := by simp [compare, compareOfLessAndEq]
    rw [hcmp1, hcmp2]
    have hp1 : 0 < (-m₁).toNat := by omega
    rw [(round_spec spec .negative hp1 e₁).2.2]
    dsimp only [toRat]
    have hn1 := roundPosVal_nonneg spec ((-m₁).toNat * (2 : ℚ) ^ e₁) (totalExponent (-m₁).toNat e₁)
    linarith
  · have hcmp1 : compare m₁ 0 = .lt := by simp [compare, compareOfLessAndEq, hm1_lt]
    have hcmp2 : compare m₂ 0 = .gt := by
      have h1 : ¬ m₂ < 0 := by omega
      have h2 : m₂ ≠ 0 := by omega
      simp [compare, compareOfLessAndEq, h1, h2]
    rw [hcmp1, hcmp2]
    have hp1 : 0 < (-m₁).toNat := by omega
    have hp2 : 0 < m₂.toNat := by omega
    rw [(round_spec spec .negative hp1 e₁).2.2, (round_spec spec .positive hp2 e₂).2.2]
    dsimp only
    have hn1 := roundPosVal_nonneg spec ((-m₁).toNat * (2 : ℚ) ^ e₁) (totalExponent (-m₁).toNat e₁)
    have hn2 := roundPosVal_nonneg spec (m₂.toNat * (2 : ℚ) ^ e₂) (totalExponent m₂.toNat e₂)
    linarith
  · subst hm1_eq
    have hv2 := hval_lt_0 (e := e₂) hm2_lt
    simp at hle
    linarith
  · subst hm1_eq hm2_eq
    simp [compare, compareOfLessAndEq, toRat]
  · subst hm1_eq
    have hcmp1 : compare (0 : Int) 0 = .eq := by simp [compare, compareOfLessAndEq]
    have hcmp2 : compare m₂ 0 = .gt := by
      have h1 : ¬ m₂ < 0 := by omega
      have h2 : m₂ ≠ 0 := by omega
      simp [compare, compareOfLessAndEq, h1, h2]
    rw [hcmp1, hcmp2]
    have hp2 : 0 < m₂.toNat := by omega
    rw [(round_spec spec .positive hp2 e₂).2.2]
    dsimp only [toRat]
    have hn2 := roundPosVal_nonneg spec (m₂.toNat * (2 : ℚ) ^ e₂) (totalExponent m₂.toNat e₂)
    linarith
  · have hv1 := hval_gt_0 (e := e₁) hm1_gt
    have hv2 := hval_lt_0 (e := e₂) hm2_lt
    linarith
  · subst hm2_eq
    have hv1 := hval_gt_0 (e := e₁) hm1_gt
    simp at hle
    linarith
  · have hcmp1 : compare m₁ 0 = .gt := by
      have h1 : ¬ m₁ < 0 := by omega
      have h2 : m₁ ≠ 0 := by omega
      simp [compare, compareOfLessAndEq, h1, h2]
    have hcmp2 : compare m₂ 0 = .gt := by
      have h1 : ¬ m₂ < 0 := by omega
      have h2 : m₂ ≠ 0 := by omega
      simp [compare, compareOfLessAndEq, h1, h2]
    rw [hcmp1, hcmp2]
    have hp1 : 0 < m₁.toNat := by omega
    have hp2 : 0 < m₂.toNat := by omega
    rw [(round_spec spec .positive hp1 e₁).2.2, (round_spec spec .positive hp2 e₂).2.2]
    dsimp only
    rw [hle_pos hm1_gt, hle_pos hm2_gt]
    have hmono := roundPosVal_mono (spec := spec) hle
      (by simpa [hle_pos hm1_gt] using totalExponent_bounds hp1 e₁)
      (by simpa [hle_pos hm2_gt] using totalExponent_bounds hp2 e₂)
    linarith

private theorem normalize_mono {spec : Format} {m₁ m₂ e₁ e₂ : Int} {z₁ z₂ : Sign}
    (hle : (m₁ : ℚ) * (2 : ℚ) ^ e₁ ≤ (m₂ : ℚ) * (2 : ℚ) ^ e₂) :
    (normalize spec m₁ e₁ z₁).le (normalize spec m₂ e₂ z₂) = true :=
  (le_iff_toRat_le (normalize_isCanonical spec m₁ e₁ z₁) (normalize_isCanonical spec m₂ e₂ z₂)
    (normalize_isFinite spec m₁ e₁ z₁) (normalize_isFinite spec m₂ e₂ z₂)).mpr
    (normalize_toRat_mono hle)

private def clamp (spec : Format) : UnpackedFloat → UnpackedFloat
  | .finite s m e hm =>
    let biasedExponent := (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat
    if 2 ^ spec.exponentBits ≤ biasedExponent + 1 then .infinity s else .finite s m e hm
  | f => f

private theorem clamp_isNaN (spec : Format) (f : UnpackedFloat) :
    (clamp spec f).isNaN = f.isNaN := by
  cases f with
  | notANumber | infinity _ | zero _ => rfl
  | finite _ _ _ _ =>
    dsimp only [clamp]
    split <;> rfl

private theorem clamp_mono (spec : Format) {a b : UnpackedFloat} (h : a.le b = true) :
    (clamp spec a).le (clamp spec b) = true := by
  have hna : a.isNaN = false := by
    cases a with
    | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | infinity _ | zero _ | finite _ _ _ _ => rfl
  have hnb : b.isNaN = false := by
    cases b with
    | notANumber =>
      cases a <;> simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | infinity _ | zero _ | finite _ _ _ _ => rfl
  have hca_nan : (clamp spec a).isNaN = false := by rw [clamp_isNaN, hna]
  have hcb_nan : (clamp spec b).isNaN = false := by rw [clamp_isNaN, hnb]
  cases a with
  | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
  | infinity sa =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ => exact h
    | finite sb mb eb hmb =>
      dsimp only [clamp]
      split
      · cases sb
        · cases sa <;> first | rfl | simp [UnpackedFloat.le, UnpackedFloat.compare, Ordering.isLE] at h
        · exact le_pos_inf hca_nan
      · exact h
  | zero _ =>
    cases b with
    | notANumber => contradiction
    | infinity _ | zero _ => exact h
    | finite sb mb eb hmb =>
      dsimp only [clamp]
      split
      · cases sb
        · simp [UnpackedFloat.le, UnpackedFloat.compare] at h
        · exact le_pos_inf hca_nan
      · exact h
  | finite sa ma ea hma =>
    cases sa
    · dsimp only [clamp]
      split
      · exact neg_inf_le hcb_nan
      · cases b with
        | notANumber => contradiction
        | infinity _ | zero _ => exact h
        | finite sb mb eb hmb =>
          cases sb
          · dsimp only [clamp]
            split
            · exfalso
              simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some,
                isLE_lex_swap_iff] at h
              omega
            · exact h
          · dsimp only [clamp]
            split <;> rfl
    · dsimp only [clamp]
      split
      · cases b with
        | notANumber => contradiction
        | infinity sb =>
          cases sb
          · simp [UnpackedFloat.le, UnpackedFloat.compare] at h
          · rfl
        | zero _ => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
        | finite sb mb eb hmb =>
          cases sb
          · simp [UnpackedFloat.le, UnpackedFloat.compare] at h
          · dsimp only [clamp]
            split
            · rfl
            · exfalso
              simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some,
                isLE_lex_iff] at h
              omega
      · cases b with
        | notANumber => contradiction
        | infinity _ | zero _ => exact h
        | finite sb mb eb hmb =>
          cases sb
          · simp [UnpackedFloat.le, UnpackedFloat.compare] at h
          · dsimp only [clamp]
            split
            · exact le_pos_inf hna
            · exact h

/-! ### Part G: `UnpackedFloat.add` monotonicity (`add` / `mul` Step 3) -/

private theorem add_isCanonical {spec : Format} {x y : UnpackedFloat}
    (hx : IsCanonical spec x) (hy : IsCanonical spec y) :
    IsCanonical spec (x.add spec y) := by
  cases x with
  | notANumber => trivial
  | infinity sx =>
    cases y with
    | notANumber | zero _ | finite _ _ _ _ => trivial
    | infinity sy => dsimp only [UnpackedFloat.add]; split <;> trivial
  | zero _ =>
    cases y with
    | notANumber | infinity _ => trivial
    | zero _ => dsimp only [UnpackedFloat.add]; split <;> trivial
    | finite _ _ _ _ => exact hy
  | finite sx mx ex hmx =>
    cases y with
    | notANumber | infinity _ => trivial
    | zero _ => exact hx
    | finite sy my ey hmy =>
      exact normalize_isCanonical spec _ _ .positive

private theorem add_isFinite_of_isFinite {spec : Format} {x y : UnpackedFloat}
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (x.add spec y).isFinite = true := by
  cases x with
  | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hx
  | zero _ =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hy
    | zero _ => dsimp only [UnpackedFloat.add]; split <;> rfl
    | finite _ _ _ _ => exact hy
  | finite _ _ _ _ =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hy
    | zero _ => exact hx
    | finite _ _ _ _ =>
      exact normalize_isFinite spec _ _ .positive

private theorem signApply_toRat {s : Sign} {m : Nat} (hm : 0 < m) (e : Int) :
    ((s.apply (m : Int) : Int) : ℚ) * (2 : ℚ) ^ e = toRat (.finite s m e hm) := by
  cases s <;> simp [Sign.apply, toRat, neg_mul]

private theorem add_toRat_eq_normalize {spec : Format} {x y : UnpackedFloat}
    (hx : IsCanonical spec x) (hy : IsCanonical spec y)
    (hfx : x.isFinite = true) (hfy : y.isFinite = true) :
    ∃ (m e : Int) (z : Sign),
      (m : ℚ) * (2 : ℚ) ^ e = toRat x + toRat y ∧
      toRat (x.add spec y) = toRat (normalize spec m e z) := by
  cases x with
  | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfx
  | zero _ =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfy
    | zero _ =>
      refine ⟨0, 0, .positive, ?_, ?_⟩
      · simp [toRat]
      · dsimp only [UnpackedFloat.add, normalize, compare, compareOfLessAndEq]
        split <;> simp [toRat]
    | finite sy my ey hmy =>
      refine ⟨sy.apply my, ey, .positive, ?_, ?_⟩
      · simp [toRat, signApply_toRat hmy ey]
      · dsimp only [UnpackedFloat.add]
        cases sy
        · have hlt : Sign.negative.apply (my : Int) < 0 := by simp [Sign.apply]; omega
          have hcmp : compare (Sign.negative.apply (my : Int)) 0 = .lt := by
            simp [compare, compareOfLessAndEq, hlt]
          dsimp only [normalize]
          rw [hcmp]
          have htoNat : (-Sign.negative.apply (my : Int)).toNat = my := by simp [Sign.apply]
          simp_rw [htoNat]
          exact (toRat_round_canonical hy).symm
        · have hgt : 0 < Sign.positive.apply (my : Int) := by simp [Sign.apply]; omega
          have hcmp : compare (Sign.positive.apply (my : Int)) 0 = .gt := by
            have h1 : ¬ Sign.positive.apply (my : Int) < 0 := by omega
            have h2 : Sign.positive.apply (my : Int) ≠ 0 := by omega
            simp [compare, compareOfLessAndEq, h1, h2]
          dsimp only [normalize]
          rw [hcmp]
          have htoNat : (Sign.positive.apply (my : Int)).toNat = my := by simp [Sign.apply]
          simp_rw [htoNat]
          exact (toRat_round_canonical hy).symm
  | finite sx mx ex hmx =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfy
    | zero _ =>
      refine ⟨sx.apply mx, ex, .positive, ?_, ?_⟩
      · simp [toRat, signApply_toRat hmx ex]
      · dsimp only [UnpackedFloat.add]
        cases sx
        · have hlt : Sign.negative.apply (mx : Int) < 0 := by simp [Sign.apply]; omega
          have hcmp : compare (Sign.negative.apply (mx : Int)) 0 = .lt := by
            simp [compare, compareOfLessAndEq, hlt]
          dsimp only [normalize]
          rw [hcmp]
          have htoNat : (-Sign.negative.apply (mx : Int)).toNat = mx := by simp [Sign.apply]
          simp_rw [htoNat]
          exact (toRat_round_canonical hx).symm
        · have hgt : 0 < Sign.positive.apply (mx : Int) := by simp [Sign.apply]; omega
          have hcmp : compare (Sign.positive.apply (mx : Int)) 0 = .gt := by
            have h1 : ¬ Sign.positive.apply (mx : Int) < 0 := by omega
            have h2 : Sign.positive.apply (mx : Int) ≠ 0 := by omega
            simp [compare, compareOfLessAndEq, h1, h2]
          dsimp only [normalize]
          rw [hcmp]
          have htoNat : (Sign.positive.apply (mx : Int)).toNat = mx := by simp [Sign.apply]
          simp_rw [htoNat]
          exact (toRat_round_canonical hx).symm
    | finite sy my ey hmy =>
      let e := min ex ey
      have hdx := decreaseExponent_spec hmx ex e
      have hdy := decreaseExponent_spec hmy ey e
      dsimp only at hdx hdy
      have hex_eq : (decreaseExponent mx ex e).2 = e := by
        dsimp only [decreaseExponent, e]
        omega
      have hey_eq : (decreaseExponent my ey e).2 = e := by
        dsimp only [decreaseExponent, e]
        omega
      have hqx : ((decreaseExponent mx ex e).1 : ℚ) * (2 : ℚ) ^ e = (mx : ℚ) * (2 : ℚ) ^ ex := by
        have := hdx.2.2.1
        rwa [hex_eq] at this
      have hqy : ((decreaseExponent my ey e).1 : ℚ) * (2 : ℚ) ^ e = (my : ℚ) * (2 : ℚ) ^ ey := by
        have := hdy.2.2.1
        rwa [hey_eq] at this
      refine ⟨sx.apply (decreaseExponent mx ex e).1 + sy.apply (decreaseExponent my ey e).1, e,
        .positive, ?_, rfl⟩
      rw [Int.cast_add, add_mul]
      have hx_term : ((sx.apply (decreaseExponent mx ex e).1 : Int) : ℚ) * (2 : ℚ) ^ e =
          toRat (.finite sx mx ex hmx) := by
        cases sx <;> simp [Sign.apply, toRat, neg_mul, hqx]
      have hy_term : ((sy.apply (decreaseExponent my ey e).1 : Int) : ℚ) * (2 : ℚ) ^ e =
          toRat (.finite sy my ey hmy) := by
        cases sy <;> simp [Sign.apply, toRat, neg_mul, hqy]
      rw [hx_term, hy_term]

private theorem add_inf_of_isFinite {spec : Format} {s : Sign} {y : UnpackedFloat}
    (hy : y.isFinite = true) : (UnpackedFloat.infinity s).add spec y = .infinity s := by
  cases y with
  | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hy
  | zero _ | finite _ _ _ _ => rfl

private theorem unpacked_add_mono_left_of_isFinite_y {spec : Format} {x x' y : UnpackedFloat}
    (hx : IsCanonical spec x) (hx' : IsCanonical spec x') (hy : IsCanonical spec y)
    (hfy : y.isFinite = true) (h : x.le x' = true)
    (hl : (x.add spec y).isNaN = false) (hr : (x'.add spec y).isNaN = false) :
    (x.add spec y).le (x'.add spec y) = true := by
  by_cases hfx : x.isFinite = true
  · by_cases hfx' : x'.isFinite = true
    · have hcanl := add_isCanonical hx hy (spec := spec)
      have hcanr := add_isCanonical hx' hy (spec := spec)
      have hfl := add_isFinite_of_isFinite hfx hfy (spec := spec)
      have hfr := add_isFinite_of_isFinite hfx' hfy (spec := spec)
      rw [le_iff_toRat_le hcanl hcanr hfl hfr]
      have hle_rat : toRat x ≤ toRat x' := (le_iff_toRat_le hx hx' hfx hfx').mp h
      rcases add_toRat_eq_normalize hx hy hfx hfy with ⟨m₁, e₁, z₁, hv₁, heq₁⟩
      rcases add_toRat_eq_normalize hx' hy hfx' hfy with ⟨m₂, e₂, z₂, hv₂, heq₂⟩
      rw [heq₁, heq₂]
      apply normalize_toRat_mono
      rw [hv₁, hv₂]
      linarith
    · cases x' with
      | notANumber =>
        cases x <;> simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | zero _ | finite _ _ _ _ => simp [UnpackedFloat.isFinite] at hfx'
      | infinity sx' =>
        cases sx'
        · have hxeq := eq_neg_inf_of_le_neg_inf h
          subst hxeq
          simp [UnpackedFloat.isFinite] at hfx
        · rw [add_inf_of_isFinite hfy]
          exact le_pos_inf hl
  · cases x with
    | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | zero _ | finite _ _ _ _ => simp [UnpackedFloat.isFinite] at hfx
    | infinity sx =>
      cases sx
      · rw [add_inf_of_isFinite hfy]
        exact neg_inf_le hr
      · have hx'eq := eq_pos_inf_of_pos_inf_le h
        subst hx'eq
        rw [add_inf_of_isFinite hfy]
        rfl

private theorem unpacked_add_mono_left {spec : Format} {x x' y : UnpackedFloat}
    (hx : IsCanonical spec x) (hx' : IsCanonical spec x') (hy : IsCanonical spec y)
    (h : x.le x' = true)
    (hl : (x.add spec y).isNaN = false) (hr : (x'.add spec y).isNaN = false) :
    (x.add spec y).le (x'.add spec y) = true := by
  cases y with
  | notANumber =>
    exfalso
    cases x <;> simp [UnpackedFloat.add, UnpackedFloat.isNaN] at hl
  | infinity sy =>
    have hxl : x.add spec (.infinity sy) = .infinity sy := by
      cases x with
      | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | zero _ | finite _ _ _ _ => rfl
      | infinity sx =>
        dsimp only [UnpackedFloat.add] at hl ⊢
        cases sx <;> cases sy <;> simp [UnpackedFloat.isNaN] at hl <;> rfl
    have hxr : x'.add spec (.infinity sy) = .infinity sy := by
      cases x' with
      | notANumber =>
        cases x <;> simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | zero _ | finite _ _ _ _ => rfl
      | infinity sx' =>
        dsimp only [UnpackedFloat.add] at hr ⊢
        cases sx' <;> cases sy <;> simp [UnpackedFloat.isNaN] at hr <;> rfl
    rw [hxl, hxr]
    cases sy <;> rfl
  | zero _ =>
    exact unpacked_add_mono_left_of_isFinite_y hx hx' hy rfl h hl hr
  | finite _ _ _ _ =>
    exact unpacked_add_mono_left_of_isFinite_y hx hx' hy rfl h hl hr

/-! ### Part H: `UnpackedFloat.mul` monotonicity (`add` / `mul` Step 4) -/

private theorem minExponent_nonpos (spec : Format) : spec.minExponent ≤ 0 := by
  have h1 : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    have hexp : 1 ≤ spec.exponentBits - 1 := by
      have := spec.he
      omega
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (spec.exponentBits - 1) := Nat.pow_le_pow_right (by omega) hexp
  have hbias : 1 ≤ spec.exponentBias := by
    dsimp only [Format.exponentBias]
    omega
  have hm : 0 < spec.mantissaBitsWithoutImplicit := spec.hm
  rw [minExponent_eq]
  omega

private theorem mul_exponent_le_target {spec : Format} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {hm₁ : 0 < m₁} {hm₂ : 0 < m₂}
    (h₁ : IsCanonical spec (.finite s₁ m₁ e₁ hm₁))
    (h₂ : IsCanonical spec (.finite s₂ m₂ e₂ hm₂)) :
    e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂)) := by
  have hm_pos : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  have hm_ne : m₁ * m₂ ≠ 0 := Nat.ne_zero_of_lt hm_pos
  by_cases hM1 : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m₁
  · have hM : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m₁ * m₂ :=
      Nat.le_trans hM1 (Nat.le_mul_of_pos_right _ hm₂)
    have hlog : spec.mantissaBitsWithoutImplicit ≤ (m₁ * m₂).log2 :=
      (Nat.le_log2 hm_ne).mpr hM
    dsimp only [Format.targetExponent, totalExponent, Format.mantissaBits]
    omega
  · by_cases hM2 : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m₂
    · have hM : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m₁ * m₂ :=
        Nat.le_trans hM2 (Nat.le_mul_of_pos_left _ hm₁)
      have hlog : spec.mantissaBitsWithoutImplicit ≤ (m₁ * m₂).log2 :=
        (Nat.le_log2 hm_ne).mpr hM
      dsimp only [Format.targetExponent, totalExponent, Format.mantissaBits]
      omega
    · have he1 : e₁ = spec.minExponent := by
        rcases h₁ with ⟨h, _⟩ | ⟨_, h, _⟩
        · exact h
        · exact absurd h hM1
      have he2 : e₂ = spec.minExponent := by
        rcases h₂ with ⟨h, _⟩ | ⟨_, h, _⟩
        · exact h
        · exact absurd h hM2
      have hmin : spec.minExponent ≤ 0 := minExponent_nonpos spec
      dsimp only [Format.targetExponent]
      omega

private theorem mul_isCanonical {spec : Format} {x y : UnpackedFloat}
    (hx : IsCanonical spec x) (hy : IsCanonical spec y) :
    IsCanonical spec (x.mul spec y) := by
  cases x with
  | notANumber => trivial
  | infinity _ => cases y <;> trivial
  | zero _ => cases y <;> trivial
  | finite sx mx ex hmx =>
    cases y with
    | notANumber | infinity _ | zero _ => trivial
    | finite sy my ey hmy =>
      exact (roundWithAccuracy_exact_spec (sx * sy) (Nat.mul_pos hmx hmy)
        (mul_exponent_le_target hx hy)).1

private theorem mul_isFinite_of_isFinite {spec : Format} {x y : UnpackedFloat}
    (hx : x.isFinite = true) (hy : y.isFinite = true) :
    (x.mul spec y).isFinite = true := by
  cases x with
  | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hx
  | zero _ =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hy
    | zero _ | finite _ _ _ _ => rfl
  | finite sx mx ex hmx =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hy
    | zero _ => rfl
    | finite sy my ey hmy =>
      dsimp only [UnpackedFloat.mul]
      have hm_pos : 0 < mx * my := Nat.mul_pos hmx hmy
      by_cases hle : ex + ey ≤ spec.targetExponent (totalExponent (mx * my) (ex + ey))
      · exact (roundWithAccuracy_exact_spec (sx * sy) hm_pos hle).2.1
      · dsimp only [roundWithAccuracy]
        split <;> rfl

private theorem mul_toRat_eq_normalize {spec : Format} {x y : UnpackedFloat}
    (hx : IsCanonical spec x) (hy : IsCanonical spec y)
    (hfx : x.isFinite = true) (hfy : y.isFinite = true) :
    ∃ (m e : Int) (z : Sign),
      (m : ℚ) * (2 : ℚ) ^ e = toRat x * toRat y ∧
      toRat (x.mul spec y) = toRat (normalize spec m e z) := by
  cases x with
  | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfx
  | zero _ =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfy
    | zero _ | finite _ _ _ _ =>
      refine ⟨0, 0, .positive, ?_, ?_⟩
      · simp [toRat]
      · simp [UnpackedFloat.mul, normalize, compare, compareOfLessAndEq, toRat]
  | finite sx mx ex hmx =>
    cases y with
    | notANumber | infinity _ => simp [UnpackedFloat.isFinite] at hfy
    | zero _ =>
      refine ⟨0, 0, .positive, ?_, ?_⟩
      · simp [toRat]
      · simp [UnpackedFloat.mul, normalize, compare, compareOfLessAndEq, toRat]
    | finite sy my ey hmy =>
      refine ⟨(sx * sy).apply ((mx * my : Nat) : Int), ex + ey, .positive, ?_, ?_⟩
      · rw [signApply_toRat (Nat.mul_pos hmx hmy) (ex + ey)]
        have hpow : (2 : ℚ) ^ (ex + ey) = (2 : ℚ) ^ ex * (2 : ℚ) ^ ey :=
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) ex ey
        cases sx <;> cases sy
        · have hmul : Sign.negative * Sign.negative = .positive := rfl
          rw [hmul]; dsimp only [toRat]; rw [hpow]; push_cast; ring
        · have hmul : Sign.negative * Sign.positive = .negative := rfl
          rw [hmul]; dsimp only [toRat]; rw [hpow]; push_cast; ring
        · have hmul : Sign.positive * Sign.negative = .negative := rfl
          rw [hmul]; dsimp only [toRat]; rw [hpow]; push_cast; ring
        · have hmul : Sign.positive * Sign.positive = .positive := rfl
          rw [hmul]; dsimp only [toRat]; rw [hpow]; push_cast; ring
      · have hm_pos : 0 < mx * my := Nat.mul_pos hmx hmy
        have hrw := roundWithAccuracy_exact_spec (sx * sy) hm_pos (mul_exponent_le_target hx hy)
        dsimp only at hrw
        dsimp only [UnpackedFloat.mul]
        rw [hrw.2.2]
        cases hsign : sx * sy
        · have hlt : Sign.negative.apply ((mx * my : Nat) : Int) < 0 := by
            simp [Sign.apply]; omega
          have hcmp : compare (Sign.negative.apply ((mx * my : Nat) : Int)) 0 = .lt := by
            dsimp only [compare, compareOfLessAndEq]
            split
            · rfl
            · exfalso; contradiction
          dsimp only [normalize]
          rw [hcmp]
          have htoNat : (-Sign.negative.apply ((mx * my : Nat) : Int)).toNat = mx * my := by
            dsimp only [Sign.apply]
            rw [Int.neg_neg]
            exact Int.toNat_natCast (mx * my)
          have hpos' : 0 < (-Sign.negative.apply ((mx * my : Nat) : Int)).toNat := by
            rw [htoNat]; exact hm_pos
          have hr := (round_spec spec .negative hpos' (ex + ey)).2.2
          dsimp only at hr
          rw [hr]
          simp only [htoNat]
        · have hgt : 0 < Sign.positive.apply ((mx * my : Nat) : Int) := by
            simp [Sign.apply]; omega
          have hcmp : compare (Sign.positive.apply ((mx * my : Nat) : Int)) 0 = .gt := by
            dsimp only [compare, compareOfLessAndEq]
            split
            · exfalso; omega
            · split
              · exfalso; omega
              · rfl
          dsimp only [normalize]
          rw [hcmp]
          have htoNat : (Sign.positive.apply ((mx * my : Nat) : Int)).toNat = mx * my := by
            dsimp only [Sign.apply]
            exact Int.toNat_natCast (mx * my)
          have hpos' : 0 < (Sign.positive.apply ((mx * my : Nat) : Int)).toNat := by
            rw [htoNat]; exact hm_pos
          have hr := (round_spec spec .positive hpos' (ex + ey)).2.2
          dsimp only at hr
          rw [hr]
          simp only [htoNat]

private theorem zero_lt_iff {y : UnpackedFloat} :
    (UnpackedFloat.zero .positive).lt y = true ↔
      y = .infinity .positive ∨ ∃ m e hm, y = .finite .positive m e hm := by
  cases y with
  | notANumber => simp [UnpackedFloat.lt, UnpackedFloat.compare]
  | zero _ => simp [UnpackedFloat.lt, UnpackedFloat.compare]
  | infinity s =>
    cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare]
  | finite s m e hm =>
    cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare, hm]

private theorem unpacked_mul_mono_left {spec : Format} {x x' y : UnpackedFloat}
    (hx : IsCanonical spec x) (hx' : IsCanonical spec x') (hy : IsCanonical spec y)
    (hy_pos : (UnpackedFloat.zero .positive).lt y = true)
    (h : x.le x' = true)
    (hl : (x.mul spec y).isNaN = false) (hr : (x'.mul spec y).isNaN = false) :
    (x.mul spec y).le (x'.mul spec y) = true := by
  rcases zero_lt_iff.mp hy_pos with rfl | ⟨my, ey, hmy, rfl⟩
  · cases x with
    | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | zero _ => simp [UnpackedFloat.mul, UnpackedFloat.isNaN] at hl
    | infinity sx =>
      cases sx
      · have hxl : (UnpackedFloat.infinity .negative).mul spec (.infinity .positive) =
            .infinity .negative := rfl
        rw [hxl]
        exact neg_inf_le hr
      · have hx'eq := eq_pos_inf_of_pos_inf_le h
        subst hx'eq
        rfl
    | finite sx mx ex hmx =>
      cases sx
      · have hxl : (UnpackedFloat.finite .negative mx ex hmx).mul spec (.infinity .positive) =
            .infinity .negative := rfl
        rw [hxl]
        exact neg_inf_le hr
      · cases x' with
        | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
        | zero _ => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
        | infinity sx' =>
          cases sx'
          · simp [UnpackedFloat.le, UnpackedFloat.compare] at h
          · rfl
        | finite sx' mx' ex' hmx' =>
          cases sx'
          · simp [UnpackedFloat.le, UnpackedFloat.compare] at h
          · rfl
  · by_cases hfx : x.isFinite = true
    · by_cases hfx' : x'.isFinite = true
      · have hcanl := mul_isCanonical hx hy (spec := spec)
        have hcanr := mul_isCanonical hx' hy (spec := spec)
        have hfy : (UnpackedFloat.finite .positive my ey hmy).isFinite = true := rfl
        have hfl := mul_isFinite_of_isFinite (spec := spec) hfx hfy
        have hfr := mul_isFinite_of_isFinite (spec := spec) hfx' hfy
        rw [le_iff_toRat_le hcanl hcanr hfl hfr]
        have hle_rat : toRat x ≤ toRat x' := (le_iff_toRat_le hx hx' hfx hfx').mp h
        rcases mul_toRat_eq_normalize hx hy hfx rfl with ⟨m₁, e₁, z₁, hv₁, heq₁⟩
        rcases mul_toRat_eq_normalize hx' hy hfx' rfl with ⟨m₂, e₂, z₂, hv₂, heq₂⟩
        rw [heq₁, heq₂]
        apply normalize_toRat_mono
        rw [hv₁, hv₂]
        have hy_nonneg : 0 ≤ toRat (.finite .positive my ey hmy) :=
          le_of_lt toRat_pos_of_finite_pos
        exact mul_le_mul_of_nonneg_right hle_rat hy_nonneg
      · cases x' with
        | notANumber =>
          cases x <;> simp [UnpackedFloat.le, UnpackedFloat.compare] at h
        | zero _ | finite _ _ _ _ => simp [UnpackedFloat.isFinite] at hfx'
        | infinity sx' =>
          cases sx'
          · have hxeq := eq_neg_inf_of_le_neg_inf h
            subst hxeq
            simp [UnpackedFloat.isFinite] at hfx
          · have hxr : (UnpackedFloat.infinity .positive).mul spec (.finite .positive my ey hmy) =
                .infinity .positive := rfl
            rw [hxr]
            exact le_pos_inf hl
    · cases x with
      | notANumber => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | zero _ | finite _ _ _ _ => simp [UnpackedFloat.isFinite] at hfx
      | infinity sx =>
        cases sx
        · have hxl : (UnpackedFloat.infinity .negative).mul spec (.finite .positive my ey hmy) =
              .infinity .negative := rfl
          rw [hxl]
          exact neg_inf_le hr
        · have hx'eq := eq_pos_inf_of_pos_inf_le h
          subst hx'eq
          rfl

/-! ### Part I: `pack` / `unpack` transfer and public theorems (`add` / `mul` Step 5) -/

private theorem unpackSign_packComponents {spec : Format} {sign : Sign}
    {exponent : BitVec spec.exponentBits}
    {mantissa : BitVec spec.mantissaBitsWithoutImplicit} :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  simp only [unpackSign, packComponents]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬ (spec.mantissaBitsWithoutImplicit + spec.exponentBits <
      spec.mantissaBitsWithoutImplicit) := by
    omega
  have h2 : ¬ (spec.mantissaBitsWithoutImplicit + spec.exponentBits -
      spec.mantissaBitsWithoutImplicit < spec.exponentBits) := by
    omega
  have hidx : (spec.mantissaBitsWithoutImplicit + spec.exponentBits -
      spec.mantissaBitsWithoutImplicit) - spec.exponentBits = 0 := by
    omega
  have hlt : spec.mantissaBitsWithoutImplicit + spec.exponentBits < spec.numBits := by
    dsimp [Format.numBits]
    omega
  simp [h1]

private theorem sign_ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

private theorem finite_eq_of_eq {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {hm₁ : 0 < m₁} {hm₂ : 0 < m₂} (hs : s₁ = s₂) (hm : m₁ = m₂) (he : e₁ = e₂) :
    UnpackedFloat.finite s₁ m₁ e₁ hm₁ = UnpackedFloat.finite s₂ m₂ e₂ hm₂ := by
  subst hs hm he
  rfl

private theorem zero_ne_neg_one_exponent (spec : Format) :
    (0#spec.exponentBits) ≠ -1#spec.exponentBits := by
  intro h
  have htoNat := congrArg BitVec.toNat h
  rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes, BitVec.toNat_ofNat] at htoNat
  have hexp : 4 ≤ 2 ^ spec.exponentBits := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ spec.exponentBits := Nat.pow_le_pow_right (by omega) spec.he
  rw [Nat.zero_mod] at htoNat
  omega

private theorem nan_mant_ne_zero (spec : Format) :
    (1#spec.mantissaBitsWithoutImplicit <<< (spec.mantissaBitsWithoutImplicit - 1)) ≠
      0#spec.mantissaBitsWithoutImplicit := by
  intro h
  have htoNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod] at htoNat
  have hm : 0 < spec.mantissaBitsWithoutImplicit := spec.hm
  have hpow1 : 2 ≤ 2 ^ spec.mantissaBitsWithoutImplicit := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ spec.mantissaBitsWithoutImplicit := Nat.pow_le_pow_right (by omega) hm
  have h1 : 1 % 2 ^ spec.mantissaBitsWithoutImplicit = 1 := Nat.mod_eq_of_lt (by omega)
  have hsh : 1 <<< (spec.mantissaBitsWithoutImplicit - 1) =
      2 ^ (spec.mantissaBitsWithoutImplicit - 1) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hlt : 2 ^ (spec.mantissaBitsWithoutImplicit - 1) <
      2 ^ spec.mantissaBitsWithoutImplicit := by
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  rw [h1, hsh, Nat.mod_eq_of_lt hlt] at htoNat
  have hpos : 0 < 2 ^ (spec.mantissaBitsWithoutImplicit - 1) := Nat.pow_pos (by omega)
  omega

private theorem unpack_pack_isCanonical {spec : Format} {r : UnpackedFloat}
    (hr : IsCanonical spec r) :
    UnpackedFloat.unpack spec (UnpackedFloat.pack spec r) = clamp spec r := by
  cases r with
  | notANumber =>
    dsimp only [UnpackedFloat.pack, packedNaN, UnpackedFloat.unpack, clamp]
    simp only [unpackExponent_packComponents, unpackMantissa_packComponents]
    split
    · split
      · exact absurd ‹_› (nan_mant_ne_zero spec)
      · rfl
    · contradiction
  | infinity s =>
    dsimp only [UnpackedFloat.pack, packedInfinity, UnpackedFloat.unpack, clamp]
    simp only [unpackExponent_packComponents, unpackMantissa_packComponents,
      unpackSign_packComponents, sign_ofBitVec_toBitVec]
    split
    · split
      · rfl
      · contradiction
    · contradiction
  | zero s =>
    dsimp only [UnpackedFloat.pack, packedZero, UnpackedFloat.unpack, clamp]
    simp only [unpackExponent_packComponents, unpackMantissa_packComponents,
      unpackSign_packComponents, sign_ofBitVec_toBitVec]
    split
    · exact absurd ‹_› (zero_ne_neg_one_exponent spec)
    · split
      · split
        · rfl
        · contradiction
      · contradiction
  | finite s m e hm =>
    dsimp only [UnpackedFloat.pack, clamp]
    split
    · rename_i hov
      dsimp only [packedInfinity, UnpackedFloat.unpack]
      simp only [unpackExponent_packComponents, unpackMantissa_packComponents,
        unpackSign_packComponents, sign_ofBitVec_toBitVec]
      split
      · split
        · rfl
        · contradiction
      · contradiction
    · rename_i hov
      rcases hr with ⟨he, hm_lt⟩ | ⟨he, hm_ge, hm_lt⟩
      · have hlog : m.log2 < spec.mantissaBitsWithoutImplicit :=
          (Nat.log2_lt (Nat.ne_zero_of_lt hm)).mpr hm_lt
        have hne : m.log2 + 1 ≠ spec.mantissaBits := by
          dsimp only [Format.mantissaBits]
          omega
        split
        · exact absurd ‹_› hne
        · dsimp only [UnpackedFloat.unpack]
          simp only [unpackExponent_packComponents, unpackMantissa_packComponents,
            unpackSign_packComponents, sign_ofBitVec_toBitVec]
          have hm_mod : (BitVec.ofNat spec.mantissaBitsWithoutImplicit m).toNat = m := by
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt hm_lt
          have hm_vec_ne : BitVec.ofNat spec.mantissaBitsWithoutImplicit m ≠ 0#_ := by
            intro hzero
            have h0 := congrArg BitVec.toNat hzero
            rw [hm_mod, BitVec.toNat_ofNat, Nat.zero_mod] at h0
            omega
          split
          · exact absurd ‹_› (zero_ne_neg_one_exponent spec)
          · split
            · refine finite_eq_of_eq rfl hm_mod ?_
              have h0nat : (0#spec.exponentBits).toNat = 0 := by
                rw [BitVec.toNat_ofNat, Nat.zero_mod]
              rw [h0nat, he, minExponent_eq]
              omega
            · contradiction
      · have hm_lt' : m < 2 ^ (spec.mantissaBitsWithoutImplicit + 1) := by
          dsimp only [Format.mantissaBits] at hm_lt
          rwa [Nat.add_comm] at hm_lt
        have hlog : m.log2 = spec.mantissaBitsWithoutImplicit :=
          (Nat.log2_eq_iff (Nat.ne_zero_of_lt hm)).mpr ⟨hm_ge, hm_lt'⟩
        have heq_bits : m.log2 + 1 = spec.mantissaBits := by
          dsimp only [Format.mantissaBits]
          omega
        split
        · dsimp only [UnpackedFloat.unpack]
          simp only [unpackExponent_packComponents, unpackMantissa_packComponents,
            unpackSign_packComponents, sign_ofBitVec_toBitVec]
          set bExp := (e + ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit).toNat
          have he_ge : 1 ≤ e + ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit := by
            rw [minExponent_eq] at he
            omega
          have hbExp_pos : 1 ≤ bExp := by
            change 1 ≤ (e + ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit).toNat
            omega
          have hbExp_lt : bExp < 2 ^ spec.exponentBits - 1 := by
            change (e + ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit).toNat <
              2 ^ spec.exponentBits - 1
            omega
          have hbExp_mod : (BitVec.ofNat spec.exponentBits bExp).toNat = bExp := by
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by omega)
          have hne_neg1 : BitVec.ofNat spec.exponentBits bExp ≠ -1#_ := by
            intro h
            have ht := congrArg BitVec.toNat h
            rw [hbExp_mod, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at ht
            omega
          have hne_0 : BitVec.ofNat spec.exponentBits bExp ≠ 0#_ := by
            intro h
            have ht := congrArg BitVec.toNat h
            rw [hbExp_mod, BitVec.toNat_ofNat, Nat.zero_mod] at ht
            omega
          split
          · exact absurd ‹_› hne_neg1
          · refine finite_eq_of_eq rfl ?_ ?_
            · rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              have hm_2lt : m < 2 * 2 ^ spec.mantissaBitsWithoutImplicit := by
                dsimp only [Format.mantissaBits] at hm_lt
                rwa [Nat.pow_add, Nat.pow_one] at hm_lt
              have hsub : m - 2 ^ spec.mantissaBitsWithoutImplicit <
                  2 ^ spec.mantissaBitsWithoutImplicit := by
                omega
              rw [Nat.mod_eq_sub_mod hm_ge, Nat.mod_eq_of_lt hsub]
              have h12 : 1 % 2 ^ 1 = 1 := by decide
              rw [h12]
              omega
            · rw [hbExp_mod]
              change ((e + ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit).toNat : Int) -
                (↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit) = e
              omega
        · exact absurd heq_bits ‹_›

private theorem unpack_pack_model {r : UnpackedFloat} (hr : IsCanonical Format.binary64 r) :
    (Float.Model.pack r).unpack = clamp Format.binary64 r := by
  unfold Float.Model.pack Float.Model.unpack
  exact unpack_pack_isCanonical hr

private theorem unpack_ofNat_zero :
    (Float.Model.ofNat 0).unpack = .zero .positive := by
  have hof : UnpackedFloat.ofNat Format.binary64 0 = .zero .positive := rfl
  have hcan : IsCanonical Format.binary64 (.zero .positive) := trivial
  unfold Float.Model.ofNat
  rw [hof, unpack_pack_model hcan]
  rfl

/-- Left monotonicity of `Float.Model.add` when neither sum is `NaN`. -/
theorem add_mono_left {a a' c : Float.Model} (h : a.le a' = true)
    (hl : (a.add c).isNaN = false) (hr : (a'.add c).isNaN = false) :
    (a.add c).le (a'.add c) = true := by
  have ha : IsCanonical Format.binary64 a.unpack :=
    unpack_isCanonical (spec := Format.binary64) a.toBits.toBitVec
  have ha' : IsCanonical Format.binary64 a'.unpack :=
    unpack_isCanonical (spec := Format.binary64) a'.toBits.toBitVec
  have hc : IsCanonical Format.binary64 c.unpack :=
    unpack_isCanonical (spec := Format.binary64) c.toBits.toBitVec
  have hcanl := add_isCanonical ha hc
  have hcanr := add_isCanonical ha' hc
  change (Float.Model.pack (a.unpack.add Format.binary64 c.unpack)).unpack.isNaN = false at hl
  change (Float.Model.pack (a'.unpack.add Format.binary64 c.unpack)).unpack.isNaN = false at hr
  rw [unpack_pack_model hcanl, clamp_isNaN] at hl
  rw [unpack_pack_model hcanr, clamp_isNaN] at hr
  change (Float.Model.pack (a.unpack.add Format.binary64 c.unpack)).unpack.le
    (Float.Model.pack (a'.unpack.add Format.binary64 c.unpack)).unpack = true
  rw [unpack_pack_model hcanl, unpack_pack_model hcanr]
  exact clamp_mono Format.binary64 (unpacked_add_mono_left ha ha' hc h hl hr)

/-- Left monotonicity of `Float.Model.mul` by a positive float when neither product is `NaN`. -/
theorem mul_mono_left {a a' c : Float.Model} (hc : (Float.Model.ofNat 0).lt c = true) (h : a.le a' = true)
    (hl : (a.mul c).isNaN = false) (hr : (a'.mul c).isNaN = false) :
    (a.mul c).le (a'.mul c) = true := by
  have ha : IsCanonical Format.binary64 a.unpack :=
    unpack_isCanonical (spec := Format.binary64) a.toBits.toBitVec
  have ha' : IsCanonical Format.binary64 a'.unpack :=
    unpack_isCanonical (spec := Format.binary64) a'.toBits.toBitVec
  have hcc : IsCanonical Format.binary64 c.unpack :=
    unpack_isCanonical (spec := Format.binary64) c.toBits.toBitVec
  have hcanl := mul_isCanonical ha hcc
  have hcanr := mul_isCanonical ha' hcc
  have hc_pos : (UnpackedFloat.zero .positive).lt c.unpack = true := by
    change (Float.Model.ofNat 0).unpack.lt c.unpack = true at hc
    rwa [unpack_ofNat_zero] at hc
  change (Float.Model.pack (a.unpack.mul Format.binary64 c.unpack)).unpack.isNaN = false at hl
  change (Float.Model.pack (a'.unpack.mul Format.binary64 c.unpack)).unpack.isNaN = false at hr
  rw [unpack_pack_model hcanl, clamp_isNaN] at hl
  rw [unpack_pack_model hcanr, clamp_isNaN] at hr
  change (Float.Model.pack (a.unpack.mul Format.binary64 c.unpack)).unpack.le
    (Float.Model.pack (a'.unpack.mul Format.binary64 c.unpack)).unpack = true
  rw [unpack_pack_model hcanl, unpack_pack_model hcanr]
  exact clamp_mono Format.binary64 (unpacked_mul_mono_left ha ha' hcc hc_pos h hl hr)

end Rel.FloatMono
