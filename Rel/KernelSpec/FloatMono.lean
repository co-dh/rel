module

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
    | infinity sb => cases sb <;> simp_all [UnpackedFloat.le, UnpackedFloat.compare, rank] <;> contradiction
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
    | infinity sb => cases sb <;> simp [rank] at hlt <;> rfl
    | zero _ => simp [rank] at hlt <;> rfl
    | finite sb _ _ _ => cases sb <;> simp [rank] at hlt <;> rfl
  | zero _ =>
    cases b with
    | notANumber => simp [rank] at hb
    | infinity sb => cases sb <;> simp [rank] at hlt <;> rfl
    | zero _ => simp [rank] at hlt
    | finite sb _ _ _ => cases sb <;> simp [rank] at hlt <;> rfl
  | finite sa _ _ _ =>
    cases sa <;> cases b with
    | notANumber => simp [rank] at hb
    | infinity sb => cases sb <;> simp [rank] at hlt <;> rfl
    | zero _ => simp [rank] at hlt <;> rfl
    | finite sb _ _ _ => cases sb <;> simp [rank] at hlt <;> rfl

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
    | infinity sb => cases sb <;> simp [rank] at h <;> exact Or.inl rfl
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
      cases sb <;> simp [rank] at h1 <;> cases c with
      | infinity sc => cases sc <;> simp [rank] at h2 <;> rfl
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

end Rel.FloatMono
