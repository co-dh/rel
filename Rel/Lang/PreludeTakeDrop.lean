module

public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeDfn
public import Rel.Lang.PreludeCat
public import Rel.Lang.PreludePositions
public import Rel.Programs.Prelude
-- `Array.range`, read when an autoParam of `Gen.relVLit_den` unfolds `wordsFoR`
import all Init.Data.Array.Basic

@[expose] public section

/-! `take(n : 1 ⟶ ℤ) : [α] ⟶ [α] ≜ (cat° dom(π₁ length n°) π₁) ∪ (cat° dom(π₂ length (⟨{(∗,0)}, n⟩minus)°) π₂)` and `drop(n)`,
    the same with the last factors swapped (`Programs/Prelude.lean`): q's `n#x` and `n_x`. `cat°` cuts `xs` into
    `a ⧺ b`, `dom(…)` keeps the cuts whose half has length `n` (the first half) or `−n` (the second half), the last
    factor picks the half. `α` is the variable 0, `n` the variable 1. -/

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
    (f₁ f₂ : List B.El × List B.El → List B.El) (xs ys : List B.El)
    (hL : ∀ zs w, zs.length ≤ xs.length → (L.den ρ zs w ↔ w = Int64.ofNat zs.length ∧ zs.length < 2 ^ 63 ∧ P w))
    (hN : ∀ w, N.den ρ () w ↔ Nr w) (hM : ∀ w, M.den ρ () w ↔ Mr w)
    (h₁ : ∀ p ys, s₁.den ρ p ys ↔ ys = f₁ p) (h₂ : ∀ p ys, s₂.den ρ p ys ↔ ys = f₂ p)
    :
    (Tm.cutBody L N M s₁ s₂).den ρ xs ys ↔
      (∃ k ≤ xs.length, k < 2 ^ 63 ∧ P (Int64.ofNat k) ∧ Nr (Int64.ofNat k) ∧ ys = f₁ (xs.take k, xs.drop k)) ∨
      (∃ k ≤ xs.length, k < 2 ^ 63 ∧ P (Int64.ofNat k) ∧ Mr (Int64.ofNat k) ∧
        ys = f₂ (xs.take (xs.length - k), xs.drop (xs.length - k))) := by
  rw [Tm.cutBody_den]
  constructor
  · rintro ⟨a, b, rfl, ⟨⟨w, hw, hn⟩, hs⟩ | ⟨⟨w, hw, hn⟩, hs⟩⟩
    · obtain ⟨rfl, hk, hP⟩ := (hL a w (by simp)).1 hw
      exact Or.inl ⟨a.length, by simp, hk, hP, (hN _).1 hn, by simp [(h₁ _ _).1 hs]⟩
    · obtain ⟨rfl, hk, hP⟩ := (hL b w (by simp)).1 hw
      exact Or.inr ⟨b.length, by simp, hk, hP, (hM _).1 hn, by simp [(h₂ _ _).1 hs]⟩
  · rintro (⟨k, hk, hk63, hP, hn, rfl⟩ | ⟨k, hk, hk63, hP, hn, rfl⟩)
    · have hlen : (xs.take k).length = k := by simp; omega
      refine ⟨xs.take k, xs.drop k, (List.take_append_drop k xs).symm, Or.inl ⟨⟨Int64.ofNat k, ?_, (hN _).2 hn⟩, (h₁ _ _).2 rfl⟩⟩
      rw [hL _ _ (by simp <;> omega), hlen]; exact ⟨rfl, hk63, hP⟩
    · have hlen : (xs.drop (xs.length - k)).length = k := by simp; omega
      refine ⟨xs.take (xs.length - k), xs.drop (xs.length - k), (List.take_append_drop _ xs).symm,
        Or.inr ⟨⟨Int64.ofNat k, ?_, (hM _).2 hn⟩, (h₂ _ _).2 rfl⟩⟩
      rw [hL _ _ (by simp <;> omega), hlen]; exact ⟨rfl, hk63, hP⟩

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

/-- `cutBody` whose first half has length `n` and second half length `−n` (`0 − n` by `minus`): for `0 ≤ n` the cut
    at `n` read by `f₁`, else the cut `|n|` from the end read by `f₂`; `|n|` past the length has no image. `n = 0`
    is both cuts, so `f₁` and `f₂` must agree there (`h0`). -/
theorem Tm.cutBody_int (ρ : Val) {B : Obj} (L : Tm (.arr B) .long) (N M : Tm .one .long)
    (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B)) (n : Int64) (f₁ f₂ : List B.El × List B.El → List B.El)
    (xs ys : List B.El)
    (hL : ∀ zs w, zs.length ≤ xs.length →
      (L.den ρ zs w ↔ w = Int64.ofNat zs.length ∧ zs.length < 2 ^ 63 ∧ (fun _ => True) w))
    (hN : ∀ w, N.den ρ () w ↔ w = n) (hM : ∀ w, M.den ρ () w ↔ n ≠ Alg.nul ∧ w = 0 - n ∧ (0 ≤ n ↔ w ≤ 0))
    (h₁ : ∀ p ys, s₁.den ρ p ys ↔ ys = f₁ p) (h₂ : ∀ p ys, s₂.den ρ p ys ↔ ys = f₂ p)
    (h0 : ∀ xs, f₂ (xs, []) = f₁ ([], xs)) :
    (Tm.cutBody L N M s₁ s₂).den ρ xs ys ↔ n ≠ Alg.nul ∧ n.toInt.natAbs ≤ xs.length ∧
      ys = if 0 ≤ n.toInt then f₁ (xs.take n.toInt.toNat, xs.drop n.toInt.toNat)
        else f₂ (xs.take (xs.length - n.toInt.natAbs), xs.drop (xs.length - n.toInt.natAbs)) := by
  rw [Tm.cutBody_key ρ L N M s₁ s₂ (fun _ => True) (· = n) (fun w => n ≠ Alg.nul ∧ w = 0 - n ∧ (0 ≤ n ↔ w ≤ 0))
    f₁ f₂ xs ys hL hN hM h₁ h₂]
  have hk : ∀ k < 2 ^ 63, (Int64.ofNat k).toInt = k := fun k h => Int64.toInt_ofNat_of_lt h
  have hlo := n.le_toInt; have hhi := n.toInt_lt
  have hmin : (Alg.nul : Int64).toInt = -2 ^ 63 := by decide
  have hne : n ≠ Alg.nul ↔ n.toInt ≠ -2 ^ 63 := by rw [Ne, ← Int64.toInt_inj, hmin]
  have e1 : ∀ k < 2 ^ 63, (Int64.ofNat k = n ↔ (k : Int) = n.toInt) := by
    intro k h; rw [← Int64.toInt_inj, hk k h]
  have e2 : ∀ k < 2 ^ 63, (n ≠ Alg.nul ∧ Int64.ofNat k = 0 - n ∧ (0 ≤ n ↔ Int64.ofNat k ≤ 0)) ↔
      (k : Int) = -n.toInt := by
    intro k h
    rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, ← Int64.toInt_inj, Int64.toInt_sub, hk k h, Ne,
      ← Int64.toInt_inj, hmin]
    simp only [Int64.toInt_zero, Int.zero_sub, Int.bmod]
    split <;> omega
  simp only [true_and]
  constructor
  · rintro (⟨k, hk', hk63, he, rfl⟩ | ⟨k, hk', hk63, he, rfl⟩)
    · rw [e1 k hk63] at he
      refine ⟨hne.2 (by omega), by omega, ?_⟩
      rw [if_pos (by omega), show n.toInt.toNat = k by omega]
    · rw [e2 k hk63] at he
      refine ⟨hne.2 (by omega), by omega, ?_⟩
      by_cases hz : n.toInt = 0
      · rw [if_pos (by omega), show n.toInt.toNat = 0 by omega, show k = 0 by omega]
        simp only [Nat.sub_zero, List.take_zero, List.drop_zero, List.take_length, List.drop_length]
        exact h0 xs
      · rw [if_neg (by omega), show n.toInt.natAbs = k by omega]
  · rintro ⟨hn, hl, rfl⟩
    have h63 : n.toInt.natAbs < 2 ^ 63 := by have := hne.1 hn; omega
    by_cases hz : 0 ≤ n.toInt
    · exact Or.inl ⟨n.toInt.toNat, by omega, by omega, (e1 _ (by omega)).2 (by omega), by rw [if_pos hz]⟩
    · exact Or.inr ⟨n.toInt.natAbs, hl, h63, (e2 _ h63).2 (by omega), by rw [if_neg hz]⟩

/-- A row elaborated at its number atoms (`num`, set when a call is specialised) means what the row means: `Prim.den`
    reads only `sym` and `sig`. -/
theorem Prim.den_num (r : Prim) (ns : List (String × List QAtomicType)) :
    Prim.den {r with num := ns} = Prim.den r := rfl

/-- **An `i64` literal `{(∗, w)}`** of a body, its column the payload `m`, `p` that `Expand.atomE` writes for
    `wordsFoR #[w]`: its one value is `w`. `he` evaluates both payloads, as `Gen.atom_zero` does for `0`. -/
theorem Gen.relVLit_den (ρ : Val) (w : Int64) {m p : List String}
    (he : Enc.foR (Gen.unhex m) (Gen.unhex p) = Kernel.wordsFoR #[w.toUInt64] := by
      set_option maxRecDepth 100000 in
      (unfold Kernel.wordsFoR; congr 1 <;> apply ByteArray.ext <;> apply Array.toList_inj.1 <;>
        rw [Gen.unhex_toList] <;> with_unfolding_all rfl))
    (a : Obj.one.El) (b : Int64) :
    (Tm.val (Gen.relV Obj.one (.atom .i64) (USize.ofNat 1) (Gen.oneV false (USize.ofNat 1))
      (Gen.atom .i64 (USize.ofNat 1) m p)).fst).den ρ a b ↔ b = w := by
  have hc := Rel.Verify.wordsFoR_closed #[w.toUInt64] (n := USize.ofNat 1) (by simp [USize.toNat_ofNat])
  rw [Gen.atom_eq he (hc.2.2 rfl (fun h => absurd h (by decide))) (fun _ _ _ h => absurd h (by decide))
    (Rel.Verify.hasNul_wordsFoR _)]
  have hr : ∀ i, ValsB.row (o := false) (A := .atom .i64) (Arr.mk (Kernel.wordsFoR #[w.toUInt64])
      (hc.2.2 rfl (fun h => absurd h (by decide))) (Rel.Verify.hasNul_wordsFoR _)) i = w := by
    intro i
    have hi : i.1 = 0 := by have := i.2; simp [USize.toNat_ofNat] at this; omega
    rw [Vals.row_atom, Arr.get_word _ rfl]
    have h1 : Enc.raw .i64 1 (Kernel.wordsFoR #[w.toUInt64]) = #[w.toUInt64] := hc.2.1
    simp only [Arr.enc, hi]; erw [h1]; simp [QAtomicType.ofBits]
  exact (Tm.relV_den (A := .one) (B := .atom .i64) (n := USize.ofNat 1) ρ (Gen.oneV false (USize.ofNat 1)) _ a b).trans
    ⟨fun ⟨i, _, h⟩ => by rw [← h, hr], fun h => ⟨⟨0, by simp [USize.toNat_ofNat]⟩, Subsingleton.elim _ _, by rw [hr, h]⟩⟩

/-- `0 − n` as a specialised call's body states it: the literal `z` (`0`) paired with the count, the variable `k`, then
    `minus`, every universe `𝟙`. -/
def Tm.negVar (k : Nat) (z : Tm .one .long) : Tm .one .long :=
  .comp (B := .prod .long .long) (.pair z (.var k))
    (.comp (B := .prod .long .long) (.pair (.comp .outl .id) (.comp .outr .id)) (.comp (.prim (arithRow "minus")) .id))

/-- The `i64` literal `{(∗, w)}` of a body, `m` the payload `Expand.atomE` writes for `w` (`Gen.relVLit_den`). -/
def Tm.litI64 (m : List String) : Tm .one .long :=
  .val (Gen.relV .one (.atom .i64) (USize.ofNat 1) (Gen.oneV false (USize.ofNat 1)) (Gen.atom .i64 (USize.ofNat 1) m [])).fst

/-- `take({(∗,w)})` (`s₁ = π₁`, `s₂ = π₂`) or `drop({(∗,w)})` (the converse) as a program elaborates it, the call
    `c`, `cv`, `os` (a prelude body: `prelude.drop`, its converse, `[B]`) binding the variable `k`, `m` the payload of `w`. -/
def Tm.cutLit (B : Obj) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (k : Nat)
    (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B)) (m : List String) :
    Tm (.arr B) (.arr B) :=
  (Tm.call [k] c cv os (Tm.cutBody (.prim {lengthRow with num := [("ℕ", [.i64])]}) (.var k)
    (Tm.negVar k (Tm.litI64 ["0000000000000000000000000000000000000000000000000000000000000000",
      "000000000000008001000000000000000a0000000000000000"])) s₁ s₂)).arg (Tm.litI64 m)

/-- **The body of `take` or `drop` at an `i64` count**: `cutBody` with `length` at `i64`, the count the variable `k`
    (`hn`: `n` in `ρ`), the second half's count `Tm.negVar k z` (`z` the literal `0`). `take` picks `s₁ = π₁`,
    `s₂ = π₂`; `drop` the converse. -/
theorem Tm.cutVar_den (ρ : Val) {B : Obj} (k : Nat) (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B))
    (f₁ f₂ : List B.El × List B.El → List B.El) (h₁ : ∀ p ys, s₁.den ρ p ys ↔ ys = f₁ p)
    (h₂ : ∀ p ys, s₂.den ρ p ys ↔ ys = f₂ p) (h0 : ∀ xs, f₂ (xs, []) = f₁ ([], xs)) (z : Tm .one .long)
    (hz : ∀ u w, z.den ρ u w ↔ w = 0) (n : Int64) (hn : ∀ u v, ρ k .one .long u v ↔ v = n) (xs ys : List B.El) :
    (Tm.cutBody (.prim {lengthRow with num := [("ℕ", [.i64])]}) (.var k) (Tm.negVar k z) s₁ s₂).den ρ xs ys ↔
      n ≠ Alg.nul ∧ n.toInt.natAbs ≤ xs.length ∧
      ys = if 0 ≤ n.toInt then f₁ (xs.take n.toInt.toNat, xs.drop n.toInt.toNat)
        else f₂ (xs.take (xs.length - n.toInt.natAbs), xs.drop (xs.length - n.toInt.natAbs)) := by
  refine Tm.cutBody_int ρ _ _ _ _ _ n f₁ f₂ xs ys ?_ ?_ ?_ h₁ h₂ h0
  · intro zs w _; simp only [Tm.den]; rw [Prim.den_num, Prim.den_lengthRow]; simp
  · intro w; simp only [Tm.den, hn]
  · intro w
    simp only [Tm.negVar, Tm.den]
    erw [Prim.den_minusRow]
    simp only [Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id, hz, hn, Prod.exists, exists_eq_left,
      exists_eq_right]
    rw [← stepDen_zero_sub]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, h⟩; exact h
    · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, h⟩

/-- **A call `take(a)` or `drop(a)` at an `i64` count**, the node `rel_program` emits: `Tm.cutVar_den` with the
    variable `k` bound to `a` (`k` the number of the caller's binders plus 2). The names `c`, `cv` and the objects
    `os` are free: `Tm.den` does not read them, and the emitted name is qualified by the calling program. -/
theorem Tm.cutCall_den (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (k : Nat)
    (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B)) (f₁ f₂ : List B.El × List B.El → List B.El)
    (h₁ : ∀ ρ p ys, s₁.den ρ p ys ↔ ys = f₁ p) (h₂ : ∀ ρ p ys, s₂.den ρ p ys ↔ ys = f₂ p)
    (h0 : ∀ xs, f₂ (xs, []) = f₁ ([], xs)) (z a : Tm .one .long) (hz : ∀ ρ u w, z.den ρ u w ↔ w = 0) (n : Int64)
    (ha : ∀ u w, a.den ρ u w ↔ w = n) (xs ys : List B.El) :
    ((Tm.call [k] c cv os (Tm.cutBody (.prim {lengthRow with num := [("ℕ", [.i64])]}) (.var k) (Tm.negVar k z)
        s₁ s₂)).arg a).den ρ xs ys ↔ n ≠ Alg.nul ∧ n.toInt.natAbs ≤ xs.length ∧
      ys = if 0 ≤ n.toInt then f₁ (xs.take n.toInt.toNat, xs.drop n.toInt.toNat)
        else f₂ (xs.take (xs.length - n.toInt.natAbs), xs.drop (xs.length - n.toInt.natAbs)) :=
  Tm.cutVar_den _ k s₁ s₂ f₁ f₂ (h₁ _) (h₂ _) h0 z (hz _) n (by intro u v; simp [Val.args, Val.bind, ha]) xs ys

/-- **`take`'s text means q's `n#xs`** (`n` the variable 1, `α` the variable 0): the first `n` elements for `0 ≤ n`,
    the last `|n|` for `n < 0`; none when `|n|` exceeds the length. -/
theorem Tm.takeDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val) (n : Int64)
    (hn : ∀ u v, ρ 1 .one .long u v ↔ v = n)
    {t' : Tm ((Obj.arr (Obj.atom .general)).inst ph σ) ((Obj.arr (Obj.atom .general)).inst ph σ)}
    (ht : Rel.Programs.prelude.take.body.instObj ph σ = .ok t') (xs ys) (hx : xs.length < 2 ^ 63) :
    t'.den ρ xs ys ↔ n.toInt.natAbs ≤ xs.length ∧
      ys = if 0 ≤ n.toInt then xs.take n.toInt.toNat else xs.drop (xs.length - n.toInt.natAbs) := by
  obtain rfl := Except.ok.inj ht
  refine (Tm.cutVar_den ρ 1 Tm.outl Tm.outr Prod.fst Prod.snd (fun _ _ => by simp [Tm.den, Core.Rel.graph])
    (fun _ _ => by simp [Tm.den, Core.Rel.graph]) (fun _ => rfl) _ ?_ n hn xs ys).trans ?_
  · intro u w; simp only [cast_eq]; exact Gen.relVLit_den ρ 0 (a := u) (b := w)
  · refine and_iff_right_iff_imp.2 fun h hn => ?_
    subst hn; have h1 := h.1; have : (Alg.nul : Int64).toInt = -2 ^ 63 := by decide
    rw [this] at h1; simp at h1; omega

/-- **`drop`'s text means q's `n_xs`**, as `Tm.takeDef_den`: all but the first `n` for `0 ≤ n`, all but the last `|n|`
    for `n < 0`; none when `|n|` exceeds the length. -/
theorem Tm.dropDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val) (n : Int64)
    (hn : ∀ u v, ρ 1 .one .long u v ↔ v = n)
    {t' : Tm ((Obj.arr (Obj.atom .general)).inst ph σ) ((Obj.arr (Obj.atom .general)).inst ph σ)}
    (ht : Rel.Programs.prelude.drop.body.instObj ph σ = .ok t') (xs ys) (hx : xs.length < 2 ^ 63) :
    t'.den ρ xs ys ↔ n.toInt.natAbs ≤ xs.length ∧
      ys = if 0 ≤ n.toInt then xs.drop n.toInt.toNat else xs.take (xs.length - n.toInt.natAbs) := by
  obtain rfl := Except.ok.inj ht
  refine (Tm.cutVar_den ρ 1 Tm.outr Tm.outl Prod.snd Prod.fst (fun _ _ => by simp [Tm.den, Core.Rel.graph])
    (fun _ _ => by simp [Tm.den, Core.Rel.graph]) (fun _ => rfl) _ ?_ n hn xs ys).trans ?_
  · intro u w; simp only [cast_eq]; exact Gen.relVLit_den ρ 0 (a := u) (b := w)
  · refine and_iff_right_iff_imp.2 fun h hn => ?_
    subst hn; have h1 := h.1; have : (Alg.nul : Int64).toInt = -2 ^ 63 := by decide
    rw [this] at h1; simp at h1; omega

/-- `drop({(∗,1)})` drops the head: `Tm.cutCall_den` at the count `1`. -/
theorem Tm.cutLit_dropOne (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (k : Nat)
    (xs ys : (Obj.arr B).El) :
    (Tm.cutLit B c cv os k .outr .outl ["0100000000000000010000000000000000000000000000000100000000000000",
      "000000000000008001000000000000000a0000000000000000"]).den ρ xs ys ↔ ∃ a, xs = a :: ys := by
  refine (Tm.cutCall_den ρ k .outr .outl Prod.snd Prod.fst (fun _ _ _ => by simp [Tm.den, Core.Rel.graph])
    (fun _ _ _ => by simp [Tm.den, Core.Rel.graph]) (fun _ => rfl) _ _ ?hz 1
    ?ha xs ys).trans ?_
  case hz => exact fun ρ u w => Gen.relVLit_den ρ 0 (a := u) (b := w)
  case ha => exact fun u w => Gen.relVLit_den ρ 1 (a := u) (b := w)
  have h1 : (1 : Int64).toInt = 1 := by decide
  simp only [h1]
  cases xs <;> simp [eq_comm, show Alg.nul ≠ (1 : Int64) by decide]

/-- `take`/`drop` at the count `−1`, `Tm.cutCall_den` at `n = −1`: `xs` non-empty, `ys` the last cut `|n| = 1`. -/
theorem Tm.cutLit_negOne (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (k : Nat)
    (s₁ s₂ : Tm (.prod (.arr B) (.arr B)) (.arr B)) (f₁ f₂ : List B.El × List B.El → List B.El)
    (h₁ : ∀ ρ p ys, s₁.den ρ p ys ↔ ys = f₁ p) (h₂ : ∀ ρ p ys, s₂.den ρ p ys ↔ ys = f₂ p)
    (h0 : ∀ xs, f₂ (xs, []) = f₁ ([], xs)) (xs ys : (Obj.arr B).El) :
    (Tm.cutLit B c cv os k s₁ s₂ ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
      "000000000000008001000000000000000a0000000000000000"]).den ρ xs ys ↔
      ∃ bs a, xs = bs ++ [a] ∧ ys = f₂ (bs, [a]) := by
  refine (Tm.cutCall_den ρ k s₁ s₂ f₁ f₂ h₁ h₂ h0 _ _ ?hz (-1) ?ha xs ys).trans ?_
  case hz => exact fun ρ u w => Gen.relVLit_den ρ 0 (a := u) (b := w)
  case ha => exact fun u w => Gen.relVLit_den ρ (-1) (a := u) (b := w)
  rw [show (-1 : Int64).toInt = -1 by decide]
  simp only [show (-1 : Int64) ≠ Alg.nul by decide, ne_eq, not_false_eq_true, true_and,
    show ¬ (0 : Int) ≤ -1 by decide, if_false, show (-1 : Int).natAbs = 1 by decide]
  rcases List.eq_nil_or_concat xs with rfl | ⟨bs, a, rfl⟩
  · simp
  · rw [List.concat_eq_append]
    have ht : (bs ++ [a]).take ((bs ++ [a]).length - 1) = bs := by simp
    have hd : (bs ++ [a]).drop ((bs ++ [a]).length - 1) = [a] := by simp
    rw [ht, hd]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨bs, a, rfl, rfl⟩
    · rintro ⟨bs', a', h, rfl⟩
      obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
      exact ⟨by simp, by rw [h2]⟩

/-- `drop({(∗,-1)})` drops the last element (`init`). -/
theorem Tm.cutLit_dropLast (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (k : Nat)
    (xs ys : (Obj.arr B).El) :
    (Tm.cutLit B c cv os k .outr .outl ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
      "000000000000008001000000000000000a0000000000000000"]).den ρ xs ys ↔ ∃ a, xs = ys ++ [a] := by
  rw [Tm.cutLit_negOne ρ k .outr .outl Prod.snd Prod.fst (fun _ _ _ => by simp [Tm.den, Core.Rel.graph])
    (fun _ _ _ => by simp [Tm.den, Core.Rel.graph]) (fun _ => rfl)]
  exact ⟨fun ⟨bs, a, h, e⟩ => ⟨a, e ▸ h⟩, fun ⟨a, h⟩ => ⟨ys, a, h, rfl⟩⟩

/-- `take({(∗,-1)})` keeps the last element. -/
theorem Tm.cutLit_takeLast (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (k : Nat)
    (xs ys : (Obj.arr B).El) :
    (Tm.cutLit B c cv os k .outl .outr ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
      "000000000000008001000000000000000a0000000000000000"]).den ρ xs ys ↔ ∃ bs a, xs = bs ++ [a] ∧ ys = [a] :=
  Tm.cutLit_negOne ρ k .outl .outr Prod.fst Prod.snd (fun _ _ _ => by simp [Tm.den, Core.Rel.graph])
    (fun _ _ _ => by simp [Tm.den, Core.Rel.graph]) (fun _ => rfl) xs ys

end Rel.Lang
