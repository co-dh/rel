module

public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeDfn
public import Rel.Lang.PreludeCat
public import Rel.Lang.PreludePositions
public import Rel.Programs.Prelude

@[expose] public section

/-! `take(n : 1 ⟶ ζ) : [α] ⟶ [α] ≜ (cat° dom(π₁ length n°) π₁) ∪ (cat° dom(π₂ length (⟨{(∗,0)}, n⟩minus)°) π₂)` and `drop(n)`,
    the same with the last factors swapped (`Programs/Prelude.lean`): q's `n#x` and `n_x`. `cat°` cuts `xs` into
    `a ⧺ b`, `dom(…)` keeps the cuts whose half has length `n` (the first half) or `−n` (the second half), the last
    factor picks the half. The universe of `ζ` is the variable 0, `n` the variable 2. -/

namespace Rel.Lang

open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc
open Classical

/-- The shape of both bodies: `cat°` cut to the cuts `(a, b)` whose first half has the count `N` (`L` the count) or
    whose second half has the count `M`, then `s₁` or `s₂` picks the half. -/
def Tm.cutBody {B : Obj} (L : Tm (.arr B) .long) (N M : Tm .one .long) (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B)) :
    Tm (.arr B) (.arr B) :=
  .join
    (.comp (.comp (B := .prod (.arr B) (.arr B)) (.prim (rowOf "uncat"))
      (.arg (.prim domRow) (.comp (.comp (Tm.outl : Tm (.prod (.arr B) (.arr B)) (.arr B)) L) N.conv))) s₁)
    (.comp (.comp (B := .prod (.arr B) (.arr B)) (.prim (rowOf "uncat"))
      (.arg (.prim domRow) (.comp (.comp (Tm.outr : Tm (.prod (.arr B) (.arr B)) (.arr B)) L) M.conv))) s₂)

theorem Tm.cutBody_den (ρ : Val) {B : Obj} (L : Tm (.arr B) .long) (N M : Tm .one .long)
    (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B)) (xs ys : List B.El) :
    (Tm.cutBody L N M s₁ s₂).den ρ xs ys ↔ ∃ a b, xs = a ++ b ∧
      (((∃ w, L.den ρ a w ∧ N.den ρ () w) ∧ s₁.den ρ (a, b) ys) ∨
       ((∃ w, L.den ρ b w ∧ M.den ρ () w) ∧ s₂.den ρ (a, b) ys)) := by
  simp only [Tm.cutBody, Tm.den, Tm.argDen, Prim.den_domRow, Prim.den_uncat, Core.Rel.comp, Core.Rel.union,
    Core.Rel.inter, Core.Rel.id, Core.Rel.recip]
  simp only [Core.Rel.graph, Prod.exists, Prod.mk.injEq, exists_eq_left]
  constructor <;> grind

/-- **The two cuts, given the counts**: `L` counts a list (`hL`: its length, in `P`), `N`, `M` the counts `Nr`, `Mr` of
    the first and the second half, and `s₁`, `s₂` pick the half (`f₁`, `f₂`). The first arm cuts `xs` after `k` elements, the
    second before the last `k`, `k` at most the length of `xs`. -/
theorem Tm.cutBody_key (ρ : Val) {B : Obj} (L : Tm (.arr B) .long) (N M : Tm .one .long)
    (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B)) (P : Int64 → Prop) (Nr Mr : Int64 → Prop)
    (f₁ f₂ : List B.El × List B.El → List B.El)
    (hL : ∀ zs w, zs.length < 2 ^ 63 → (L.den ρ zs w ↔ w = Int64.ofNat zs.length ∧ P w))
    (hN : ∀ w, N.den ρ () w ↔ Nr w) (hM : ∀ w, M.den ρ () w ↔ Mr w)
    (h₁ : ∀ p ys, s₁.den ρ p ys ↔ ys = f₁ p) (h₂ : ∀ p ys, s₂.den ρ p ys ↔ ys = f₂ p)
    (xs ys : List B.El) (hx : xs.length < 2 ^ 63) :
    (Tm.cutBody L N M s₁ s₂).den ρ xs ys ↔
      (∃ k ≤ xs.length, P (Int64.ofNat k) ∧ Nr (Int64.ofNat k) ∧ ys = f₁ (xs.take k, xs.drop k)) ∨
      (∃ k ≤ xs.length, P (Int64.ofNat k) ∧ Mr (Int64.ofNat k) ∧
        ys = f₂ (xs.take (xs.length - k), xs.drop (xs.length - k))) := by
  rw [Tm.cutBody_den]
  have hl : ∀ zs : List B.El, zs.length ≤ xs.length → ∀ w, L.den ρ zs w ↔ w = Int64.ofNat zs.length ∧ P w :=
    fun zs h w => hL zs w (by omega)
  constructor
  · rintro ⟨a, b, rfl, ⟨⟨w, hw, hn⟩, hs⟩ | ⟨⟨w, hw, hn⟩, hs⟩⟩
    · obtain ⟨rfl, hP⟩ := (hl a (by simp) w).1 hw
      exact Or.inl ⟨a.length, by simp, hP, (hN _).1 hn, by simp [(h₁ _ _).1 hs]⟩
    · obtain ⟨rfl, hP⟩ := (hl b (by simp) w).1 hw
      exact Or.inr ⟨b.length, by simp, hP, (hM _).1 hn, by simp [(h₂ _ _).1 hs]⟩
  · rintro (⟨k, hk, hP, hn, rfl⟩ | ⟨k, hk, hP, hn, rfl⟩)
    · have hlen : (xs.take k).length = k := by simp; omega
      refine ⟨xs.take k, xs.drop k, (List.take_append_drop k xs).symm, Or.inl ⟨⟨Int64.ofNat k, ?_, (hN _).2 hn⟩, (h₁ _ _).2 rfl⟩⟩
      rw [hl _ (by simp <;> omega), hlen]; exact ⟨rfl, hP⟩
    · have hlen : (xs.drop (xs.length - k)).length = k := by simp; omega
      refine ⟨xs.take (xs.length - k), xs.drop (xs.length - k), (List.take_append_drop _ xs).symm,
        Or.inr ⟨⟨Int64.ofNat k, ?_, (hM _).2 hn⟩, (h₂ _ _).2 rfl⟩⟩
      rw [hl _ (by simp <;> omega), hlen]; exact ⟨rfl, hP⟩

theorem Prim.den_minusRow {t : QAtomicType} :
    Prim.den (arithRow "minus") (.prod (.atom t) (.atom t)) (.atom t) [] = stepAt t Kernel.Ew.sub := by
  have ho : ∀ ps, (arithRow "minus").objs (.prod (.atom t) (.atom t)) (.atom t) ps = some [.atom t] := by
    simp [Prim.objs, Option.orElse, arithRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (arithRow "minus").sym) =
      some ⟨⟨"minus", fun σ => (.prod (σ₁ σ) (σ₁ σ), σ₁ σ)⟩, fun σ _ => stepOn Kernel.Ew.sub (σ₁ σ)⟩ := rfl
  unfold Prim.den; rw [hf, ho]; dsimp only; rw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `0 − n` in `Int64` as the verb `minus` answers it: `−n`, none at the null `n`. -/
theorem stepDen_zero_sub (n w : Int64) :
    stepDen Kernel.Ew.sub (0, n) w ↔ n ≠ Alg.nul ∧ w = 0 - n ∧ (0 ≤ n ↔ w ≤ 0) := by
  rw [stepDen_iff, Rel.Verify.Ew.intStep_sub]
  by_cases h : n = Alg.nul
  · subst h; simp only [show (0 : Int64) ≠ Alg.nul by decide, or_true, if_true]; simp; exact fun a b => absurd a b
  · simp only [h, show (0 : Int64) ≠ Alg.nul by decide, or_self, if_false, show (Kernel.Ew.sub == Kernel.Ew.add) = false by decide,
      show (Kernel.Ew.sub == Kernel.Ew.sub) = true by decide, Bool.false_eq_true, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨rfl, -, h2⟩; exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h2⟩
      refine ⟨rfl, fun e => h ?_, h2⟩
      have : (0 : Int64) - (0 - n) = n := by first | simp | bv_decide | (rw [Int64.sub_eq_add_neg]; simp)
      rw [← this, e]; decide

end Rel.Lang
