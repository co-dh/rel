module

-- core only, no Mathlib: the kernel modules that read a float word (`Rel.Kernel.Cast`) import it
public import Init.Data.Float

@[expose] public section

/-! A float word and the float it is: `unpack` then `pack` gives the word back unless it is a NaN, so outside NaN
`Float.ofBits` holds the word itself. `Rel.FloatMono` builds its order and monotonicity on these. -/

namespace Rel.FloatBits

open Float.Model Float.Model.UnpackedFloat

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

theorem pack_unpack_bitvec {spec : Format} {b : BitVec spec.numBits}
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

theorem pack_unpack (a : Float.Model) : Float.Model.pack a.unpack = a := by
  cases a with
  | mk bits valid =>
    simp only [Float.Model.pack, Float.Model.unpack]
    congr 1
    rw [pack_unpack_bitvec valid]

/-- A word unpacks to a NaN exactly when its exponent field is all ones and its fraction is not zero. -/
theorem isNaN_unpack {spec : Format} (b : BitVec spec.numBits) :
    (unpack spec b).isNaN = (unpackExponent b == -1#_ && unpackMantissa b != 0#_) := by
  unfold UnpackedFloat.unpack; dsimp only; repeat' split
  all_goals simp_all [UnpackedFloat.isNaN]

/-- A word no NaN is valid (`Format.Valid` constrains only the NaNs). -/
theorem valid_of_isNaN {spec : Format} {b : BitVec spec.numBits} (h : (unpack spec b).isNaN = false) : spec.Valid b :=
  ⟨fun hE hM => by simp [isNaN_unpack, hE, hM] at h⟩

/-- **`Float.ofBits` keeps a word that is no NaN**: its model unpacks to the word's own unpacking. -/
theorem unpack_ofBits {a : UInt64} (h : (unpack .binary64 a.toBitVec).isNaN = false) :
    (Float.ofBits a).toModel.unpack = unpack .binary64 a.toBitVec := by
  simp only [Float.ofBits, Float.Model.ofBits, Float.Model.pack, Float.Model.unpack, UInt64.toBitVec_ofBitVec,
    pack_unpack_bitvec (valid_of_isNaN h)]

theorem unpack_ofBits32 {a : UInt32} (h : (unpack .binary32 a.toBitVec).isNaN = false) :
    (Float32.ofBits a).toModel.unpack = unpack .binary32 a.toBitVec := by
  simp only [Float32.ofBits, Float32.Model.ofBits, Float32.Model.pack, Float32.Model.unpack,
    UInt32.toBitVec_ofBitVec, pack_unpack_bitvec (valid_of_isNaN h)]

/-- **A float word is a NaN as `Float` reads it** exactly when it unpacks to one. -/
theorem isNaN_ofBits (a : UInt64) : (Float.ofBits a).isNaN = (unpack .binary64 a.toBitVec).isNaN := by
  cases h : (unpack .binary64 a.toBitVec).isNaN
  · simp only [Float.isNaN, Float.Model.isNaN, unpack_ofBits h, h]
  · have : unpack .binary64 a.toBitVec = .notANumber := by cases hu : unpack .binary64 a.toBitVec <;> simp_all [UnpackedFloat.isNaN]
    simp only [Float.isNaN, Float.ofBits, Float.Model.ofBits, this]; rfl

theorem isNaN_ofBits32 (a : UInt32) : (Float32.ofBits a).isNaN = (unpack .binary32 a.toBitVec).isNaN := by
  cases h : (unpack .binary32 a.toBitVec).isNaN
  · simp only [Float32.isNaN, Float32.Model.isNaN, unpack_ofBits32 h, h]
  · have : unpack .binary32 a.toBitVec = .notANumber := by cases hu : unpack .binary32 a.toBitVec <;> simp_all [UnpackedFloat.isNaN]
    simp only [Float32.isNaN, Float32.ofBits, Float32.Model.ofBits, this]; rfl

/-- **The IEEE order of two held words is the order of their fields**: outside NaN and `-0`, `a < b` exactly when `a`
is negative and `b` is not, or both are non-negative and `a`'s (exponent, fraction) is lexicographically below
`b`'s, or both are negative and above it. The fields read in bits: `unpackSign`, `unpackExponent`, `unpackMantissa`. -/
theorem lt_unpack {spec : Format} {b c : BitVec spec.numBits}
    (hb : (unpack spec b).isNaN = false) (hc : (unpack spec c).isNaN = false)
    (hb0 : ¬ ((unpackSign b).toNat = 1 ∧ (unpackExponent b).toNat = 0 ∧ (unpackMantissa b).toNat = 0))
    (hc0 : ¬ ((unpackSign c).toNat = 1 ∧ (unpackExponent c).toNat = 0 ∧ (unpackMantissa c).toNat = 0)) :
    (unpack spec b).lt (unpack spec c) = true ↔
      (unpackSign b).toNat = 1 ∧ (unpackSign c).toNat = 0 ∨
      (unpackSign b).toNat = 0 ∧ (unpackSign c).toNat = 0 ∧ ((unpackExponent b).toNat < (unpackExponent c).toNat ∨
        (unpackExponent b).toNat = (unpackExponent c).toNat ∧ (unpackMantissa b).toNat < (unpackMantissa c).toNat) ∨
      (unpackSign b).toNat = 1 ∧ (unpackSign c).toNat = 1 ∧ ((unpackExponent c).toNat < (unpackExponent b).toNat ∨
        (unpackExponent c).toNat = (unpackExponent b).toNat ∧ (unpackMantissa c).toNat < (unpackMantissa b).toNat) := by
  rw [isNaN_unpack] at hb hc
  unfold UnpackedFloat.unpack; dsimp only
  have sg (x : BitVec 1) : (Sign.ofBitVec x = .positive ↔ x.toNat = 0) ∧ (Sign.ofBitVec x = .negative ↔ x.toNat = 1) := by
    unfold Sign.ofBitVec; have := x.isLt; constructor <;> split <;> simp_all [← BitVec.toNat_inj] <;> omega
  have h1 (x : BitVec spec.mantissaBitsWithoutImplicit) :
      (1#1 ++ x).toNat = 2 ^ spec.mantissaBitsWithoutImplicit + x.toNat := by
    rw [BitVec.toNat_append_eq_mul_add]; simp
  have := (unpackSign b).isLt; have := (unpackSign c).isLt; have := (unpackMantissa b).isLt
  have := (unpackMantissa c).isLt; have := (unpackExponent b).isLt; have := (unpackExponent c).isLt
  have hP : 1 ≤ 2 ^ spec.mantissaBitsWithoutImplicit := Nat.one_le_two_pow
  have hE : 2 ≤ 2 ^ spec.exponentBits - 1 := by have := Nat.pow_le_pow_right (n := 2) (by omega) spec.he; omega
  generalize hS : Sign.ofBitVec (unpackSign b) = S; generalize hS' : Sign.ofBitVec (unpackSign c) = S'
  have hn : ∀ {n} (x : BitVec n), x = -1#n ↔ x.toNat = 2 ^ n - 1 := fun x => by
    rw [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, BitVec.toNat_allOnes]
  have hz : ∀ {n} (x : BitVec n), x = 0#n ↔ x.toNat = 0 := fun x => by rw [← BitVec.toNat_inj]; rfl
  simp only [hn, hz, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, ne_eq] at hb hc
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
  have : compare Sign.negative Sign.positive = .lt := rfl
  cases S <;> cases S' <;> simp only [sg] at hS hS' <;> repeat' split
  all_goals simp only [this, beq_iff_eq, Option.some.injEq, reduceCtorEq, UnpackedFloat.lt, UnpackedFloat.compare, h1, Ordering.then_eq_lt, Ordering.swap_eq_lt, Ordering.then_eq_gt, Int.compare_eq_eq, Int.compare_eq_gt, Int.compare_eq_lt, Nat.compare_eq_gt, Nat.compare_eq_lt]
  all_goals first | omega | (simp only [false_iff, true_iff]; omega) | (constructor <;> intro <;> omega)

end Rel.FloatBits
