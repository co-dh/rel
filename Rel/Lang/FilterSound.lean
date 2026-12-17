module

public import Rel.Run.Distinct
public import Rel.RepCols
public import Rel.KernelSpec.Scan
public import Rel.RepTabCompBase
public import Rel.Run.Lang.TmGen
public import Rel.Lang.GenKSpec
public import Rel.RepCanon

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `filterBy(p, x)` fused (`Tm.filterGen`) means its definition `dom(x) asc(pull(x, p)) x`: the keys checked to be
the positions (`Tab.keysArePos_spec`), `p` run row-aligned (`Tm.filt?_spec`), the kept rows numbered `0 … k-1`
(`Tab.filterPos_spec`). -/

namespace Rel
open Rel.Kernel

/-- A running `or` from `0` of `0`/`1` words that ends at `0` read no `1`: each row of the prefix `P` is `0`/`1`, and a
set word stays set in every later row. -/
theorem prefix_or_zero {n : Nat} {d P : Nat → UInt64} (hd : ∀ i < n, d i = 0 ∨ d i = 1)
    (hP : ∀ i < n, P i = (if i = 0 then 0 else P (i - 1)) ||| d i) (hl : 0 < n → P (n - 1) = 0) :
    ∀ i < n, d i = 0 := by
  have h01 : ∀ k < n, P k = 0 ∨ P k = 1 := by
    intro k hk
    induction k with
    | zero => rw [hP 0 hk]; rcases hd 0 hk with h | h <;> simp [h]
    | succ k ih =>
      rw [hP _ hk, if_neg (by omega), Nat.add_sub_cancel]
      rcases ih (by omega) with h | h <;> rcases hd _ hk with h' | h' <;> simp [h, h'] <;> decide
  have hset : ∀ i < n, d i = 1 → ∀ k, i ≤ k → k < n → P k = 1 := by
    intro i hi h1 k hik hk
    induction k with
    | zero => have : i = 0 := by omega
              subst this; rw [hP 0 hk, h1]; simp
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hik with e | lt
      · subst e; rw [hP _ hk, h1, if_neg (by omega), Nat.add_sub_cancel]
        rcases h01 k (by omega) with h | h <;> rw [h] <;> decide
      · rw [hP _ hk, if_neg (by omega), Nat.add_sub_cancel, ih (by omega) (by omega)]
        rcases hd _ hk with h' | h' <;> rw [h'] <;> decide
  intro i hi
  rcases hd i hi with h | h
  · exact h
  · have := hset i hi h (n - 1) (by omega) (by omega); rw [hl (by omega)] at this; exact absurd this (by decide)

namespace Tab

/-- **`keysArePos` true means the keys are the positions**: row `i` of the key column is `i`. The `ne` words against
`.pos` are `0`/`1` (`colMap_raw`); their running `or` (`colTotal`, the fold result of `kscan` with `ends`, `kscan_ends`) is
its last row (`kscan_last`) of the prefix `colPrefix .or` (`colPrefix_raw`), `0` only where every word is (`prefix_or_zero`). -/
theorem keysArePos_spec {B : Obj} {x : Tab .long B} (h : x.keysArePos = .ok true) (i : Fin x.n.toNat) :
    ValsB.row x.key i = (i.1.toUInt64).toInt64 := by
  unfold keysArePos at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i d hd
  split at h; · cases h
  rename_i c hc
  simp only [Except.ok.injEq, beq_iff_eq] at h; subst h
  have hk : hasNul (Arr.enc (t := .i64) x.key) = false := x.key.2.2
  obtain ⟨-, -, -, hne⟩ := colMap_raw (s := .i64) hd
  obtain ⟨-, -, hdn⟩ := colMap_closed (by simp [kscanStream]) hd
  unfold colTotal at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc; · cases hc
  rename_i z hz
  split at hc; · cases hc
  rename_i r' hr'
  simp only [Except.ok.injEq] at hc
  obtain ⟨r, hr⟩ := kscan_ends_ok hr'
  have hs : kscanStream .or [(x.n, z), (x.n, d)] [] [] = false := by simp [kscanStream]
  have hF : Op.or.nulFold = none ∨ ∀ p ∈ [(x.n, z), (x.n, d)], hasNul p.2 = false := by
    right; intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl; exacts [(colConst_plain hz).2, hdn]
  have he := (kscan_ends rfl hs hF hr hr').1
  have hl := kscan_last rfl hs hF hr
  have hpre : colPrefix .or x.n d = .ok r.1 := by simp [colPrefix, hz, hr, bind, Except.bind, pure, Except.pure]
  obtain ⟨-, hPs, hP⟩ := colPrefix_raw hpre
  have hdi : ∀ j < x.n.toNat, (Enc.raw .i64 x.n d)[j]?.getD 0 = 0 := by
    refine prefix_or_zero (P := fun j => (Enc.raw .i64 x.n r.1)[j]?.getD 0) (fun j hj => ?_) (fun j hj => ?_) (fun hn => ?_)
    · have := hne j hj; simp only [Op.eval, Except.ok.injEq] at this; rw [← this]; unfold Op.w; split <;> simp
    · have := hP j hj; simp only [Op.eval, Except.ok.injEq] at this; exact this.symm
    · rw [he, hl] at hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      rw [Array.getElem?_eq_getElem (by omega)] at hc ⊢
      simp only [Option.getD_some] at hc ⊢
      have h01 : ∀ k < x.n.toNat, (Enc.raw .i64 x.n r.1)[k]?.getD 0 = 0 ∨ (Enc.raw .i64 x.n r.1)[k]?.getD 0 = 1 := by
        intro k hk
        induction k with
        | zero => have := hP 0 hk; have h2 := hne 0 hk
                  simp only [Op.eval, Except.ok.injEq, if_pos] at this h2
                  rw [← this, ← h2]; unfold Op.w; split <;> simp
        | succ k ih =>
          have := hP _ hk; have h2 := hne _ hk
          simp only [Op.eval, Except.ok.injEq, if_neg (show k + 1 ≠ 0 by omega), Nat.add_sub_cancel] at this h2
          rw [← this, ← h2]; rcases ih (by omega) with e | e <;> rw [e] <;> unfold Op.w <;> split <;> decide
      rcases h01 (x.n.toNat - 1) (by omega) with e | e
      · rw [Array.getElem?_eq_getElem (by omega), Option.getD_some] at e; exact e
      · rw [Array.getElem?_eq_getElem (by omega), Option.getD_some] at e; rw [e] at hc; simp [foldCount] at hc
  have := hne i.1 i.2
  rw [hdi i.1 i.2, raw_pos_word i.2] at this
  simp only [Op.eval, Except.ok.injEq] at this
  rw [Vals.row_atom, Arr.get_i64]
  unfold Op.w at this; split at this
  · exact absurd this (by decide)
  · rename_i hb; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hb; rw [hb]

end Tab

namespace Lang

/-- **`filterPos` keeps `Tab.WF`**: its answer is `x` or the positions beside `x`'s gathered values. -/
theorem Tab.filterPos_wf {B : Obj} {m : (n : USize) → Vals B n → Except String (Vals B n × Option Enc)}
    {x T : Tab .long B} (h : Tab.filterPos m x = .ok (some T)) (hx : x.WF) : T.WF := by
  unfold Tab.filterPos at h
  obtain ⟨b, -, h⟩ := GenK.bind_ok h
  split at h
  · simp [pure, Except.pure] at h
  obtain ⟨⟨y, mk⟩, -, h⟩ := GenK.bind_ok h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h; exact hx
  · obtain ⟨⟨k, sel⟩, -, h⟩ := GenK.bind_ok h
    obtain ⟨p, -, h⟩ := GenK.bind_ok h
    obtain ⟨v, hv, h⟩ := GenK.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], Vals.gather_wf hv hx.2⟩

end Lang
end Rel
