module

public import Rel.RepLevels
public import Rel.RepCata

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! Specs of the kernel steps of `Tab.cataRelStep` (`Rel/Run/Cata.lean`), read off `Tab.levels` (`levels_wf`). -/

namespace Rel
open Rel.Kernel Rel.Verify Enc Rel.Rep

/-- **`Levels.bounds` from the first words** (`levels_wf`): with `Fs` the first sorted row of each level (word `j` of
`L.first` is `Fs[j]`) and `N` the node count, level `l` starts at `Fs[l]` and ends at `Fs[l+1]`, `N` at the last level. -/
theorem Levels.bounds_eq {L : Levels} {Fs : List Nat} {N : Nat} {dep : Nat → Nat} (hT : L.T.toNat = N)
    (hnl : L.nlev = Fs.length)
    (hfw : ∀ j (hj : j < Fs.length), (raw .i64 L.nlev.toUSize L.first)[j]?.getD 0 = Fs[j].toUInt64)
    (hmono : ∀ a b, a ≤ b → b < N → dep a ≤ dep b)
    (hFs : ∀ j (hj : j < Fs.length), Fs[j] < N ∧ dep Fs[j] = j ∧ ∀ q < Fs[j], dep q ≠ j)
    (l : Nat) (hl : l < Fs.length) :
    ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat = Fs[l] ∧ a'.toNat = (Fs ++ [N]).getD (l + 1) 0 ∧
      c.toNat = (Fs ++ [N]).getD (l + 1) 0 - Fs[l] := by
  have hN : N < USize.size := by rw [← hT]; exact L.T.toNat_lt_size
  have hlt : ∀ j (hj : j < Fs.length), Fs[j] < N := fun j hj => (hFs j hj).1
  have hup : Fs[l] < (Fs ++ [N]).getD (l + 1) 0 ∧ (Fs ++ [N]).getD (l + 1) 0 ≤ N := by
    by_cases h : l + 1 < Fs.length
    · have e : (Fs ++ [N]).getD (l + 1) 0 = Fs[l + 1] := by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h]; simp [h]
      rw [e]
      refine ⟨Decidable.byContradiction fun hc => ?_, Nat.le_of_lt (hlt _ h)⟩
      have := hmono _ _ (by omega : Fs[l + 1] ≤ Fs[l]) (hlt l hl)
      rw [(hFs (l + 1) h).2.1, (hFs l hl).2.1] at this; omega
    · have e : (Fs ++ [N]).getD (l + 1) 0 = N := by
        have : l + 1 = Fs.length := by omega
        simp [List.getD_eq_getElem?_getD, this]
      rw [e]; exact ⟨hlt l hl, Nat.le_refl _⟩
  have hU : USize.size ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]
  have hw : ∀ j (hj : j < Fs.length), ((raw .i64 L.nlev.toUSize L.first).getD j 0).toUSize.toNat = Fs[j] := fun j hj => by
    rw [Array.getD_eq_getD_getElem?, hfw j hj, UInt64.toNat_toUSize, UInt64.toNat_ofNat_of_lt' (by have := hlt j hj; have : UInt64.size = 2 ^ 64 := rfl; omega)]
    exact Nat.mod_eq_of_lt (by have := hlt j hj; have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)
  generalize hf : raw .i64 L.nlev.toUSize L.first = f at hw
  have ha : (f.getD l 0).toUSize.toNat = Fs[l] := hw l hl
  obtain ⟨a', hae, hat⟩ : ∃ a' : USize, (if l + 1 < L.nlev then (f.getD (l + 1) 0).toUSize else L.T) = a' ∧
      a'.toNat = (Fs ++ [N]).getD (l + 1) 0 := by
    by_cases h : l + 1 < Fs.length
    · refine ⟨_, if_pos (by omega), ?_⟩
      rw [hw (l + 1) h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]; simp [h]
    · refine ⟨_, if_neg (by omega), ?_⟩
      have : l + 1 = Fs.length := by omega
      rw [hT]; simp [List.getD_eq_getElem?_getD, this]
  have hle : (f.getD l 0).toUSize ≤ a' := by rw [USize.le_iff_toNat_le, ha, hat]; omega
  refine ⟨(f.getD l 0).toUSize, a' - (f.getD l 0).toUSize, a', ?_, ha, hat, ?_⟩
  · unfold Levels.bounds
    rw [if_neg (by omega)]
    simp only [hf, hae]
    rw [if_neg (by rw [USize.lt_iff_toNat_lt, hat, ha]; omega)]
    rfl
  · rw [USize.toNat_sub_of_le _ _ hle, ha, hat]

end Rel
