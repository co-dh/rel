/-
  q's `asc` order on every side `A : Obj`: the order qlean's sort kernels implement (`c/sort.c`,
  `QLean/Kernel/Sort.lean`), lifted from atoms to products, arrays and sums.
-/
module

public import Rel.Run.Core
public import Rel.Kernel.Asc
public import Rel.KernelSpec.Search
-- v4.33: a `#guard` evaluates at compile time, so what it runs is imported `meta`
public meta import Rel.Run.Core

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

namespace Rel

open Tab Rel.Dep Rel.Kernel

theorem Obj.lt_irrefl (A : Obj) (x : A.El) : ¬ A.lt x x := List.lt_irrefl _


theorem Obj.lt_asymm (A : Obj) {x y : A.El} : A.lt x y → ¬ A.lt y x := List.lt_asymm

/-- **Trichotomy**: two elements are ordered one way, the other, or have one key. -/
theorem Obj.lt_trichotomy (A : Obj) (x y : A.El) : A.lt x y ∨ A.key x = A.key y ∨ A.lt y x := by
  unfold Obj.lt
  generalize A.key x = a; generalize A.key y = b
  induction a generalizing b with
  | nil => cases b with
    | nil => exact .inr (.inl rfl)
    | cons v b => exact .inl (List.nil_lt_cons v b)
  | cons u a ih => cases b with
    | nil => exact .inr (.inr (List.nil_lt_cons u a))
    | cons v b =>
      simp only [List.cons_lt_cons_iff, List.cons.injEq]
      rcases Nat.lt_trichotomy u v with h | rfl | h
      · exact .inl (.inl h)
      · rcases ih b with h | h | h
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr (.inl ⟨rfl, h⟩)
        · exact .inr (.inr (.inr ⟨rfl, h⟩))
      · exact .inr (.inr (.inl h))

/-- **A list keyed element by element is self-delimiting** where each element's key `k` is: the key of an `arr` or a
`fix F` element. -/
theorem listKey_prefix {β : Type} (k : β → List Nat) : (xs ys : List β) →
    (∀ x ∈ xs, ∀ y ∈ ys, ∀ r s, k x ++ r = k y ++ s → k x = k y) → (r s : List Nat) → xs.foldr (fun x t => 1 :: k x ++ t) [0] ++ r =
      ys.foldr (fun x t => 1 :: k x ++ t) [0] ++ s →
      xs.foldr (fun x t => 1 :: k x ++ t) [0] = ys.foldr (fun x t => 1 :: k x ++ t) [0]
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, y :: ys, hk, r, s, h => by
    simp only [List.foldr_cons, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h ⊢
    have e := hk x (.head _) y (.head _) _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [e]; exact congrArg (k y ++ ·)
      (listKey_prefix k xs ys (fun x hx y hy => hk x (.tail _ hx) y (.tail _ hy)) r s h)

mutual
/-- **Keys are self-delimiting**: a key that a key extends is that key. -/
theorem Obj.key_prefix : (A : Obj) → (x y : A.El) → (r s : List Nat) →
    A.key x ++ r = A.key y ++ s → A.key x = A.key y
  | .atom t, x, y, r, s, h => by
    cases t <;> exact (List.append_inj h (by simp [Obj.key, atomKey, QAtom.type, ascOrd, ascLayout, orderKind])).1
  | .prod a b, (x, y), (x', y'), r, s, h => by
    simp only [Obj.key, List.append_assoc] at h ⊢
    have e := Obj.key_prefix a x x' _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [e, Obj.key_prefix b y y' _ _ h]
  | .arr b, xs, ys, r, s, h => listKey_prefix b.key xs ys (fun x _ y _ r s h => Obj.key_prefix b x y r s h) r s h
  | .sum a b, .inl x, .inl y, r, s, h => by
    simp only [Obj.key, List.cons_append, List.cons.injEq, true_and] at h ⊢; exact Obj.key_prefix a x y _ _ h
  | .sum a b, .inr x, .inr y, r, s, h => by
    simp only [Obj.key, List.cons_append, List.cons.injEq, true_and] at h ⊢; exact Obj.key_prefix b x y _ _ h
  | .sum _ _, .inl _, .inr _, _, _, h => by simp [Obj.key] at h
  | .sum _ _, .inr _, .inl _, _, _, h => by simp [Obj.key] at h
  | .one, (), (), _, _, _ => rfl
  | .set b, x, y, r, s, h => listKey_prefix b.key x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) r s h
  | .vec _ b, x, y, r, s, h => listKey_prefix b.key x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) r s h
  | .nonEmpty b, x, y, r, s, h => listKey_prefix b.key x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) r s h
  | .bag b, x, y, r, s, h => listKey_prefix id _ _ (fun _ hx _ hy r s h => by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hx)
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hy)
      exact Obj.key_prefix b x y r s h) r s h
  | .fix F, x, y, r, s, h =>
    listKey_prefix F.shKey x.1 y.1 (fun x _ y _ r s h => Lang.PF.shKey_prefix F x y r s h) r s h
/-- **Shape-row keys are self-delimiting**, `Obj.key_prefix` of `F(1)`. -/
theorem Lang.PF.shKey_prefix : {b : Bool} → (F : Lang.PF Obj b) → (x y : F.Sh.1) → (r s : List Nat) →
    F.shKey x ++ r = F.shKey y ++ s → F.shKey x = F.shKey y
  | _, .one, _, _, _, _, _ => rfl
  | _, .X _, _, _, _, _, _ => rfl
  | _, .const A, x, y, r, s, h => Obj.key_prefix A x y r s h
  | _, .prod f g _, x, x', r, s, h => by
    simp only [Lang.PF.shKey, List.append_assoc] at h ⊢
    have e := Lang.PF.shKey_prefix f _ _ _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [e, Lang.PF.shKey_prefix g _ _ _ _ h]
  | _, .sum f g _, x, y, r, s, h => by
    revert h
    match (x : Sum f.Sh.1 g.Sh.1), (y : Sum f.Sh.1 g.Sh.1) with
    | .inl x, .inl y => simp only [Lang.PF.shKey, List.cons_append, List.cons.injEq, true_and]
                        exact Lang.PF.shKey_prefix f x y _ _
    | .inr x, .inr y => simp only [Lang.PF.shKey, List.cons_append, List.cons.injEq, true_and]
                        exact Lang.PF.shKey_prefix g x y _ _
    | .inl _, .inr _ => simp [Lang.PF.shKey]
    | .inr _, .inl _ => simp [Lang.PF.shKey]
end

/-- Two different self-delimiting keys (`hp`), each extended: ordered as the keys are. -/
theorem lt_append_iff_of {a b : List Nat} (hp : ∀ r s, a ++ r = b ++ s → a = b) (ne : a ≠ b) (r s : List Nat) :
    a ++ r < b ++ s ↔ a < b := by
  induction a generalizing b with
  | nil => exact absurd (hp b [] (by simp)) ne
  | cons u a ih => cases b with
    | nil => exact absurd (hp [] (u :: a) (by simp)) ne
    | cons v b =>
      simp only [List.cons_append, List.cons_lt_cons_iff]
      by_cases e : u = v
      · subst e
        have ne' : a ≠ b := fun h => ne (by rw [h])
        have hp' : ∀ r s, a ++ r = b ++ s → a = b := fun r s h => by
          have := hp r s (by simp [h]); simpa using this
        simp only [Nat.lt_irrefl, true_and, false_or, ih hp' ne']
      · simp [e]
/-- Two different keys of `A`, each extended: ordered as the keys are. -/
theorem Obj.lt_append_iff (A : Obj) {x y : A.El} (ne : A.key x ≠ A.key y) (r s : List Nat) :
    A.key x ++ r < A.key y ++ s ↔ A.lt x y := lt_append_iff_of (Obj.key_prefix A x y) ne r s

/-- **An array keyed element by element** (`k` self-delimiting, `hk`), lexicographically: by its first element, then
on a tie of keys by the rest. -/
theorem listKey_lt_cons {β : Type} (k : β → List Nat) (hk : ∀ x y r s, k x ++ r = k y ++ s → k x = k y)
    (x y : β) (xs ys : List β) :
    (x :: xs).foldr (fun x t => 1 :: k x ++ t) [0] < (y :: ys).foldr (fun x t => 1 :: k x ++ t) [0] ↔
      k x < k y ∨ k x = k y ∧ xs.foldr (fun x t => 1 :: k x ++ t) [0] < ys.foldr (fun x t => 1 :: k x ++ t) [0] := by
  simp only [List.foldr_cons, List.cons_append, List.cons_lt_cons_iff, Nat.lt_irrefl, false_or, true_and]
  by_cases e : k x = k y
  · rw [e, List.append_left_lt_iff]
    exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (List.lt_irrefl _)) (·.2)⟩
  · rw [lt_append_iff_of (hk x y) e]; exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 e⟩


/-- **A pair**: by its first component, then on a tie of keys by its second. -/
theorem Obj.lt_prod (a b : Obj) (x x' : a.El) (y y' : b.El) :
    (Obj.prod a b).lt (x, y) (x', y') ↔ a.lt x x' ∨ a.key x = a.key x' ∧ b.lt y y' := by
  show a.key x ++ b.key y < a.key x' ++ b.key y' ↔ _
  by_cases e : a.key x = a.key x'
  · rw [e, List.append_left_lt_iff]
    exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => by rw [Obj.lt, e] at h; exact absurd h (List.lt_irrefl _)) (·.2)⟩
  · rw [a.lt_append_iff e]; exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 e⟩


theorem Obj.lt_inl (a b : Obj) (x y : a.El) : (Obj.sum a b).lt (.inl x) (.inl y) ↔ a.lt x y := by
  show 0 :: a.key x < 0 :: a.key y ↔ _; simp [Obj.lt]

theorem Obj.lt_inr (a b : Obj) (x y : b.El) : (Obj.sum a b).lt (.inr x) (.inr y) ↔ b.lt x y := by
  show 1 :: b.key x < 1 :: b.key y ↔ _; simp [Obj.lt]

/-- **A sum is ordered as Mathlib's `Sum.Lex`**: every `inl` before every `inr`, each side by its own order. -/
theorem Obj.lt_sum_lex (a b : Obj) : (Obj.sum a b).lt = Sum.Lex a.lt b.lt := by
  funext x y; apply propext
  match x, y with
  | .inl x, .inl y => exact (Obj.lt_inl a b x y).trans Sum.lex_inl_inl.symm
  | .inr x, .inr y => exact (Obj.lt_inr a b x y).trans Sum.lex_inr_inr.symm
  | .inl _, .inr _ => exact iff_of_true (List.cons_lt_cons_iff.2 (.inl Nat.zero_lt_one)) (.sep _ _)
  | .inr _, .inl _ => exact iff_of_false (Obj.lt_asymm _ (List.cons_lt_cons_iff.2 (.inl Nat.zero_lt_one))) Sum.lex_inr_inl

/-- **Every atom's carrier is ordered**, by its own order at a written type (the instance each case names), so an
atom variable's `<` is the one `Obj.lt_atom` ties to the key order. -/
instance Dep.Carrier.instLinearOrder : (t : QAtomicType) → LinearOrder (Carrier t)
  | .general => inferInstanceAs (LinearOrder Unit) | .u1 => inferInstanceAs (LinearOrder Bool)
  | .u8 | .char => inferInstanceAs (LinearOrder UInt8) | .i16 => inferInstanceAs (LinearOrder Int16)
  | .i32 | .date => inferInstanceAs (LinearOrder Int32) | .i8 => inferInstanceAs (LinearOrder Int8)
  | .i64 | .datetime => inferInstanceAs (LinearOrder Int64) | .f32 => inferInstanceAs (LinearOrder F32Bits)
  | .f64 => inferInstanceAs (LinearOrder F64Bits) | .sym => inferInstanceAs (LinearOrder SymId)
  | .nat => inferInstanceAs (LinearOrder Nat)

example : (inferInstance : LT (Carrier .i64)) = (Carrier.instLinearOrder .i64).toLT := by
  with_reducible_and_instances rfl

/-- **An array**, lexicographically: the empty array first, a proper prefix before what extends it. -/
theorem Obj.lt_nil_cons (b : Obj) (y : b.El) (ys : List b.El) : (Obj.arr b).lt ([] : List b.El) (y :: ys) :=
  List.cons_lt_cons_iff.2 (.inl Nat.zero_lt_one)


theorem Obj.lt_cons (b : Obj) (x y : b.El) (xs ys : List b.El) :
    (Obj.arr b).lt (x :: xs) (y :: ys) ↔ b.lt x y ∨ b.key x = b.key y ∧ (Obj.arr b).lt xs ys :=
  listKey_lt_cons b.key (Obj.key_prefix b) x y xs ys

/-- **An atom's key is its order code**: at every type `ascLayout` orders, a float included, `Obj.key` of the atom a
raw word `a` reads as (`atomOfBits`, at `u1` a word below `2`) is `[ordCode a]`, so `kasc`'s code order on such a
column is the value order `Obj.lt`. -/
theorem Obj.key_ordCode {t : QAtomicType} {w : Nat} {f s : Bool} (ht : ascLayout t = some (w, f, s))
    (hg : t ≠ .general) (a : UInt64) (hu : t = .u1 → a < 2) :
    Obj.key (.atom t) ((Carrier.of? t (Column.atomOfBits t a hg)).getD default) =
      [(ordCode w f s a).toNat] := by
  -- `ordCode` reads only the low `8 * w` bits (`toNat_and_mask`), which `bitsOf ∘ atomOfBits` keeps
  have low : ∀ {w : Nat} (x : UInt64), 1 ≤ w → w ≤ 8 → x.toNat % 2 ^ (8 * w) = a.toNat % 2 ^ (8 * w) →
      [(ordCode w f s x).toNat] = [(ordCode w f s a).toNat] := fun x h1 h8 h => by
    have hm := UInt64.toNat_inj.1 ((Verify.toNat_and_mask h1 h8 x).trans (h.trans (Verify.toNat_and_mask h1 h8 a).symm))
    simp only [ordCode, hm]
  cases t <;> simp only [ascLayout, orderKind, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at ht <;> obtain ⟨rfl, rfl, rfl⟩ := ht <;>
    simp only [Obj.key, atomKey, Column.atomOfBits, Carrier.of?, Option.getD_some, QAtom.type, ascOrd, ascLayout,
      orderKind, Option.map_some, Column.bitsOf, Scan.Kind.width]
  case nat =>
    simp [ordCode]
    rw [show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_eq_of_lt a.toBitVec.isLt).symm
  case u1 =>
    have ha : a.toNat < 2 := hu rfl
    rcases (by omega : a.toNat = 0 ∨ a.toNat = 1) with h | h
    · obtain rfl : a = 0 := UInt64.toNat_inj.1 h; rfl
    · obtain rfl : a = 1 := UInt64.toNat_inj.1 h; rfl
  all_goals exact low _ (by decide) (by decide) (by simp)

namespace Lang

/-- The list key `1 :: k x₁ ++ … ++ 1 :: k xₙ ++ [0]` is injective when the element key `k` is injective (`hk`) and
prefix-free (`hp`): `1`/`0` mark "another element"/"end", and `hp` says where each `k xᵢ` stops. -/
theorem listKey_inj {β : Type} (k : β → List Nat) (hk : ∀ x y, k x = k y → x = y) : ∀ xs ys : List β,
    (∀ x ∈ xs, ∀ y ∈ ys, ∀ r s, k x ++ r = k y ++ s → k x = k y) → xs.foldr (fun x t => 1 :: k x ++ t) [0] = ys.foldr (fun x t => 1 :: k x ++ t) [0] → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, hp, h => by
    simp only [List.foldr_cons, List.cons_append, List.cons.injEq, true_and] at h
    have e := hp x (.head _) y (.head _) _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [hk x y e, listKey_inj k hk xs ys (fun x hx y hy => hp x (.tail _ hx) y (.tail _ hy)) h]

mutual
/-- **`A.key` is injective at every object `A`**: `A.key x = A.key y → x = y` (a `general` atom has one element); so `Λ`
    has an array wherever the image is finite (`lamDen_total`). -/
theorem _root_.Rel.Obj.key_inj : (A : Obj) → (x y : A.El) → A.key x = A.key y → x = y
  | .atom t, x, y, h => by
    cases t
    case general => cases x; cases y; rfl
    all_goals simp only [Obj.key] at h
    case u1 => simpa using atomKey_inj (t := .u1) (a := .u1 x) (b := .u1 y) rfl rfl (by decide) h
    case u8 => simpa using atomKey_inj (t := .u8) (a := .u8 x) (b := .u8 y) rfl rfl (by decide) h
    case char => simpa using atomKey_inj (t := .char) (a := .char x) (b := .char y) rfl rfl (by decide) h
    case i8 => simpa using atomKey_inj (t := .i8) (a := .i8 x) (b := .i8 y) rfl rfl (by decide) h
    case i16 => simpa using atomKey_inj (t := .i16) (a := .i16 x) (b := .i16 y) rfl rfl (by decide) h
    case i32 => simpa using atomKey_inj (t := .i32) (a := .i32 x) (b := .i32 y) rfl rfl (by decide) h
    case date => simpa using atomKey_inj (t := .date) (a := .date x) (b := .date y) rfl rfl (by decide) h
    case i64 => simpa using atomKey_inj (t := .i64) (a := .i64 x) (b := .i64 y) rfl rfl (by decide) h
    case datetime => simpa using atomKey_inj (t := .datetime) (a := .datetime x) (b := .datetime y) rfl rfl (by decide) h
    case f32 => simpa using atomKey_inj (t := .f32) (a := .f32 x) (b := .f32 y) rfl rfl (by decide) h
    case f64 => simpa using atomKey_inj (t := .f64) (a := .f64 x) (b := .f64 y) rfl rfl (by decide) h
    case sym => simpa using atomKey_inj (t := .sym) (a := .sym x) (b := .sym y) rfl rfl (by decide) h
    case nat => simpa using h
  | .prod a b, (x, y), (x', y'), h => by
    simp only [Obj.key] at h
    have e := Obj.key_prefix a x x' _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [Obj.key_inj a x x' e, Obj.key_inj b y y' h]
  | .arr b, xs, ys, h => listKey_inj b.key (fun x y h => Obj.key_inj b x y h) xs ys (fun x _ y _ r s h => Obj.key_prefix b x y r s h) h
  | .sum a b, .inl x, .inl x', h => by
    simp only [Obj.key, List.cons.injEq, true_and] at h
    rw [Obj.key_inj a x x' h]
  | .sum a b, .inr y, .inr y', h => by
    simp only [Obj.key, List.cons.injEq, true_and] at h
    rw [Obj.key_inj b y y' h]
  | .sum _ _, .inl _, .inr _, h => by simp [Obj.key] at h
  | .sum _ _, .inr _, .inl _, h => by simp [Obj.key] at h
  | .one, (), (), _ => rfl
  | .fix F, x, y, h => Subtype.ext (listKey_inj F.shKey (fun x y h => PF.shKey_inj F x y h) x.1 y.1
      (fun x _ y _ r s h => Lang.PF.shKey_prefix F x y r s h) h)
  | .set b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y h => Obj.key_inj b x y h) x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) h)
  | .vec _ b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y h => Obj.key_inj b x y h) x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) h)
  | .nonEmpty b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y h => Obj.key_inj b x y h) x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) h)
  | .bag b, x, y, h => by
    -- equal keys give equal sorted member keys (`listKey_inj` at `id`), hence equal key multisets
    have e := congrArg ((↑) : List (List Nat) → Multiset (List Nat)) (listKey_inj id (fun _ _ h => h) _ _
      (fun _ hx _ hy r s h => by
        obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hx)
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hy)
        exact Obj.key_prefix b x y r s h) h)
    simp only [Multiset.sort_eq] at e
    exact Multiset.map_injective (fun x y e => Obj.key_inj b x y e) e
/-- **`F.shKey` is injective on the shapes of `F`**: `F.shKey x = F.shKey y → x = y`, by `Obj.key_inj` at each constant. -/
theorem PF.shKey_inj : {b : Bool} → (F : Lang.PF Obj b) → (x y : F.Sh.1) → F.shKey x = F.shKey y → x = y
  | _, .one, _, _, _ => rfl
  | _, .X _, _, _, _ => rfl
  | _, .const A, x, y, h => Obj.key_inj A x y h
  | _, .prod f g _, x, x', h => by
    simp only [Lang.PF.shKey] at h
    have e := Lang.PF.shKey_prefix f _ _ _ _ h
    rw [e, List.append_cancel_left_eq] at h
    exact Prod.ext (PF.shKey_inj f _ _ e) (PF.shKey_inj g _ _ h)
  | _, .sum f g _, x, y, h => by
    revert h
    match (x : Sum f.Sh.1 g.Sh.1), (y : Sum f.Sh.1 g.Sh.1) with
    | .inl x, .inl y => simp only [Lang.PF.shKey, List.cons.injEq, true_and]
                        exact fun h => congrArg Sum.inl (PF.shKey_inj f x y h)
    | .inr x, .inr y => simp only [Lang.PF.shKey, List.cons.injEq, true_and]
                        exact fun h => congrArg Sum.inr (PF.shKey_inj g x y h)
    | .inl _, .inr _ => simp [Lang.PF.shKey]
    | .inr _, .inl _ => simp [Lang.PF.shKey]
end

instance (A : Obj) : IsStrictTotalOrder A.El A.lt where
  irrefl := A.lt_irrefl
  trans _ _ _ := List.lt_trans
  trichotomous x y h₁ h₂ := Obj.key_inj A x y (((A.lt_trichotomy x y).resolve_left h₁).resolve_right h₂)

/-- **The order of every object** is `Obj.lt`, the key order `El (.set b)` sorts by (`Obj.set_pw`), total since keys
    are injective; so `(· < ·) : A ⟶ A` is `A.lt` by `rfl` and Mathlib's order lemmas apply. Only at an object variable:
    `Obj.El` is reducible, so at a written `A × B`, `.atom .f64`, … instance search finds the carrier's own order. -/
instance Obj.instLinearOrder (A : Obj) : LinearOrder A.El := linearOrderOfSTO A.lt

/-- **A pair is ordered as Mathlib's `Prod.Lex`**: `Obj.lt_prod`'s tie of keys is a tie of elements (`Obj.key_inj`). -/
theorem _root_.Rel.Obj.lt_prod_lex (a b : Obj) : (Obj.prod a b).lt = Prod.Lex a.lt b.lt := by
  funext ⟨x, y⟩ ⟨x', y'⟩
  rw [Prod.lex_def]
  exact propext ((Obj.lt_prod a b x x' y y').trans
    (or_congr_right (and_congr_left fun _ => ⟨Obj.key_inj a x x', congrArg a.key⟩)))

/-- `ordCode` of a signed `w`-byte word `u` is `u mod 2^(8w)` with its top bit flipped,
`(u mod 2^(8w) + 2^(8w-1)) mod 2^(8w)`, so negatives sort below non-negatives. -/
theorem ordCode_signed {w : Nat} (h1 : 1 ≤ w) (h8 : w ≤ 8) (u : UInt64) :
    (ordCode w false true u).toNat = (u.toNat % 2 ^ (8 * w) + 2 ^ (8 * w - 1)) % 2 ^ (8 * w) := by
  have hm := Verify.toNat_and_mask h1 h8 u
  have ht : ((2 ^ (8 * w - 1)).toUInt64 : UInt64).toNat = 2 ^ (8 * w - 1) := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  have hx := Nat.mod_lt u.toNat (Nat.two_pow_pos (8 * w))
  have e : 8 * w = 8 * w - 1 + 1 := by omega
  simp only [ordCode, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_xor, hm, ht]
  rw [e] at hx ⊢
  rw [Nat.add_sub_cancel, Verify.xor_top _ _ hx]
  have hb : 2 ^ (8 * w - 1 + 1) = 2 * 2 ^ (8 * w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hb] at hx ⊢
  generalize u.toNat % (2 * 2 ^ (8 * w - 1)) = m at hx ⊢
  generalize 2 ^ (8 * w - 1) = d at hx ⊢
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- `ordCode` of an unsigned `w`-byte word `u` is its low `8w` bits, `u mod 2^(8w)`. -/
theorem ordCode_unsigned {w : Nat} (h1 : 1 ≤ w) (h8 : w ≤ 8) (u : UInt64) :
    (ordCode w false false u).toNat = u.toNat % 2 ^ (8 * w) := by
  simp only [ordCode, Bool.false_eq_true, ↓reduceIte]; exact Verify.toNat_and_mask h1 h8 u

/-- `ordCode` of a float `w`-byte word `u` is IEEE totalOrder on `m = u mod 2^(8w)`: a negative one (top bit set)
goes to `2^(8w) - 1 - m`, a non-negative one to `m + 2^(8w-1)`. -/
theorem ordCode_float {w : Nat} (h1 : 1 ≤ w) (h8 : w ≤ 8) (u : UInt64) :
    (ordCode w true false u).toNat = if 2 ^ (8 * w - 1) ≤ u.toNat % 2 ^ (8 * w)
      then 2 ^ (8 * w) - 1 - u.toNat % 2 ^ (8 * w) else u.toNat % 2 ^ (8 * w) + 2 ^ (8 * w - 1) := by
  have hm := Verify.toNat_and_mask h1 h8 u
  have ht : ((2 ^ (8 * w - 1)).toUInt64 : UInt64).toNat = 2 ^ (8 * w - 1) := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  have hM : (if w == 8 then (0xffffffffffffffff : UInt64) else (2 ^ (8 * w) - 1).toUInt64).toNat = 2 ^ (8 * w) - 1 := by
    have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have e : 8 * w = 8 * w - 1 + 1 := by omega
  have hx := Nat.mod_lt u.toNat (Nat.two_pow_pos (8 * w))
  have hand (m k : Nat) : m &&& 2 ^ k = if m.testBit k then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi; cases m.testBit k <;> simp [Nat.testBit_two_pow_self]
    · cases m.testBit k <;> simp [hi]
  have cpl (n m : Nat) (h : m < 2 ^ n) : m ^^^ (2 ^ n - 1) = 2 ^ n - 1 - m := by
    have := BitVec.toNat_xor (BitVec.ofNat n m) (BitVec.allOnes n)
    rw [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt h] at this
    exact this.symm
  unfold ordCode; dsimp only; simp only [↓reduceIte]
  generalize (if w == 8 then (0xffffffffffffffff : UInt64) else (2 ^ (8 * w) - 1).toUInt64) = mk at hm hM ⊢
  generalize (2 ^ (8 * w - 1)).toUInt64 = T at ht ⊢
  have hb : (u &&& mk &&& T != 0) = (u.toNat % 2 ^ (8 * w)).testBit (8 * w - 1) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, hm, ht, hand, UInt64.toNat_zero]
    cases (u.toNat % 2 ^ (8 * w)).testBit (8 * w - 1) <;> simp
  rw [hb]
  generalize hmm : u.toNat % 2 ^ (8 * w) = m at hx hm
  rw [e] at hx
  by_cases hT : 2 ^ (8 * w - 1) ≤ m
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hT hx]; simp only [↓reduceIte]; rw [ite_eq_left_of_eq_true _ _ (eq_true hT), UInt64.toNat_xor, hm, hM, cpl _ _ (e ▸ hx)]
  · rw [Nat.testBit_lt_two_pow (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ ite_eq_right_of_eq_false _ _ (eq_false hT), UInt64.toNat_or, hm, ht, Nat.or_two_pow_eq_add_of_lt (by omega)]

/-- What the order proofs read off an integer-stored atom `t`: its storage atom `r`, width `w` bytes and signedness
`s`, its layout, and the range of `num`. -/
theorem intOrd_shape {t : QAtomicType} (h : t.intOrd = true) : ∃ r w s, t.ordNum = some r ∧
    r.storeFmt? = some (.int s (8 * w)) ∧ t.storeFmt? = some (.int s (8 * w)) ∧ ascLayout t = some (w, false, s) ∧
    (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ (s = false → w = 1) ∧ (∀ x, r.num (QAtomicType.ofBits r x) = t.num (QAtomicType.ofBits t x)) ∧
    ∀ v : (Obj.atom t).El, if s then -2 ^ (8 * w - 1) ≤ t.num v ∧ t.num v < 2 ^ (8 * w - 1)
      else 0 ≤ t.num v ∧ t.num v < 2 ^ (8 * w) := by
  cases t <;> first | exact absurd h (by decide) | skip
  case u8 => exact ⟨.u8, 1, false, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := v.toNat_lt; simp [QAtomicType.num]; omega⟩
  case char => exact ⟨.u8, 1, false, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := v.toNat_lt; simp [QAtomicType.num]; omega⟩
  case i8 => exact ⟨.i8, 1, true, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := Int8.le_toInt v; have := Int8.toInt_lt v; simp [QAtomicType.num]; omega⟩
  case i16 => exact ⟨.i16, 2, true, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := Int16.le_toInt v; have := Int16.toInt_lt v; simp [QAtomicType.num]; omega⟩
  case i32 => exact ⟨.i32, 4, true, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := Int32.le_toInt v; have := Int32.toInt_lt v; simp [QAtomicType.num]; omega⟩
  case date => exact ⟨.i32, 4, true, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := Int32.le_toInt v; have := Int32.toInt_lt v; simp [QAtomicType.num]; omega⟩
  case i64 => exact ⟨.i64, 8, true, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := Int64.le_toInt v; have := Int64.toInt_lt v; simp [QAtomicType.num]; omega⟩
  case datetime => exact ⟨.i64, 8, true, rfl, rfl, rfl, rfl, by omega, by decide, fun _ => rfl, fun v => by
    have := Int64.le_toInt v; have := Int64.toInt_lt v; simp [QAtomicType.num]; omega⟩

/-- An integer-stored atom's key is `[num v + off]` with `num v + off ≥ 0`, one `off` for all `v` (`2^(8w-1)` when
signed, else `0`), so the key orders as `num`. -/
theorem key_num {t : QAtomicType} (h : t.intOrd = true) : ∃ off : Int, ∀ v : (Obj.atom t).El,
    Obj.key (.atom t) v = [(t.num v + off).toNat] ∧ 0 ≤ t.num v + off := by
  obtain ⟨r, w, s, -, -, hst, hl, hw, -, -, hb⟩ := intOrd_shape h
  refine ⟨if s then 2 ^ (8 * w - 1) else 0, fun v => ?_⟩
  have hs : t.storeFmt?.isSome := by rw [hst]; rfl
  have hg : t ≠ .general := by rintro rfl; cases hst
  have k := Obj.key_ordCode hl hg (QAtomicType.word t v) (fun e => by subst e; cases hst)
  have ho : (Dep.Carrier.of? t (Column.atomOfBits t (QAtomicType.word t v) hg)).getD default =
      QAtomicType.ofBits t (QAtomicType.word t v) := by
    cases t <;> first | rfl | exact absurd hs (by decide)
  rw [ho, QAtomicType.ofBits_word v hs] at k
  have hv := hb v
  have hu : (QAtomicType.word t v).toNat = (t.num v % 2 ^ 64).toNat := by
    simp [QAtomicType.word, UInt64.ofInt]; omega
  refine ⟨?_, ?_⟩
  · rw [k, List.cons.injEq]; refine ⟨?_, rfl⟩
    cases s
    · rw [ordCode_unsigned (by omega) (by omega), hu]
      rcases hw with rfl | rfl | rfl | rfl <;> simp at hv ⊢ <;> omega
    · rw [ordCode_signed (by omega) (by omega), hu]
      rcases hw with rfl | rfl | rfl | rfl <;> simp at hv ⊢ <;> omega
  · cases s <;> simp at hv ⊢ <;> omega

end Lang

/-- **An integer-stored atom is ordered by `num`**: its key is `num` moved by one offset (`key_num`). -/
theorem Obj.lt_atom_num {t : QAtomicType} (h : t.intOrd = true) (a b : (Obj.atom t).El) :
    Obj.lt (.atom t) a b ↔ t.num a < t.num b := by
  obtain ⟨off, hk⟩ := Lang.key_num h
  obtain ⟨ka, ha⟩ := hk a; obtain ⟨kb, hb⟩ := hk b
  simp only [Obj.lt, ka, kb, List.cons_lt_cons_iff, List.lt_irrefl, and_false, or_false]
  omega

/-- **An atom's key order is its carrier's `<`** at every atomic type: an integer-stored one through `num`
(`Obj.lt_atom_num`), `f32 f64 sym` by definition, `nat` by its key `[x]` (their carriers are ordered by the key), `u1` and `general` by cases. -/
theorem Obj.lt_atom (t : QAtomicType) (x y : Dep.Carrier t) : (Obj.atom t).lt x y ↔ x < y := by
  cases t
  case general => cases x; cases y; exact iff_of_false (List.lt_irrefl _) (_root_.lt_irrefl ())
  case u1 => cases x <;> cases y <;> decide
  case f32 | f64 | sym => exact Iff.rfl
  case nat => simp only [Obj.lt, Obj.key, List.cons_lt_cons_iff, List.lt_irrefl, and_false, or_false]
  all_goals refine (Obj.lt_atom_num (by decide) x y).trans ?_
  all_goals simp [QAtomicType.num, Int8.lt_iff_toInt_lt, Int16.lt_iff_toInt_lt, Int32.lt_iff_toInt_lt,
    Int64.lt_iff_toInt_lt, UInt8.lt_iff_toNat_lt]

/-- **On held words the key order of a float atom is IEEE `<`**: `Obj.lt` at `f64` (`ordCode`'s totalOrder) is
`Float`'s `<` of the words read back, once neither is NaN nor `-0` (the words a column holds, `nonCanonical`). -/
theorem Obj.lt_atom_f64 {x y : F64Bits} (hx : QAtomicType.nonCanonical .f64 x = false)
    (hy : QAtomicType.nonCanonical .f64 y = false) : (Obj.atom .f64).lt x y ↔ Float.ofBits x < Float.ofBits y := by
  simp only [QAtomicType.nonCanonical, Bool.or_eq_false_iff, FloatBits.isNaN_ofBits, beq_eq_false_iff_ne, ne_eq,
    ← UInt64.toNat_inj] at hx hy
  obtain ⟨nx, zx⟩ := hx; obtain ⟨ny, zy⟩ := hy
  rw [show (9223372036854775808 : UInt64).toNat = 2 ^ 63 from rfl] at zx zy
  have fields (a : UInt64) : (Float.Model.UnpackedFloat.unpackSign (spec := .binary64) a.toBitVec).toNat = a.toNat / 2 ^ 63 % 2 ∧
      (Float.Model.UnpackedFloat.unpackExponent (spec := .binary64) a.toBitVec).toNat = a.toNat / 2 ^ 52 % 2 ^ 11 ∧
      (Float.Model.UnpackedFloat.unpackMantissa (spec := .binary64) a.toBitVec).toNat = a.toNat % 2 ^ 52 := by
    simp only [Float.Model.UnpackedFloat.unpackSign, Float.Model.UnpackedFloat.unpackExponent,
      Float.Model.UnpackedFloat.unpackMantissa, BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec,
      Nat.shiftRight_eq_div_pow]
    simp
  have hL : (Obj.atom .f64).lt x y ↔ (ordCode 8 true false x).toNat < (ordCode 8 true false y).toNat := by
    show [(ordCode 8 true false x).toNat] < [(ordCode 8 true false y).toNat] ↔ _
    simp only [List.cons_lt_cons_iff, List.lt_irrefl, and_false, or_false]
  rw [hL, Lang.ordCode_float (by omega) (by omega), Lang.ordCode_float (by omega) (by omega)]
  show _ ↔ (Float.ofBits x).toModel.unpack.lt (Float.ofBits y).toModel.unpack = true
  obtain ⟨sx, ex, fx⟩ := fields x; obtain ⟨sy, ey, fy⟩ := fields y
  have := x.toNat_lt; have := y.toNat_lt
  rw [FloatBits.unpack_ofBits nx, FloatBits.unpack_ofBits ny, FloatBits.lt_unpack nx ny (by rw [sx, ex, fx]; omega) (by rw [sy, ey, fy]; omega),
    sx, ex, fx, sy, ey, fy]
  change (if 2 ^ 63 ≤ x.toNat % 2 ^ 64 then 2 ^ 64 - 1 - x.toNat % 2 ^ 64 else x.toNat % 2 ^ 64 + 2 ^ 63) <
    (if 2 ^ 63 ≤ y.toNat % 2 ^ 64 then 2 ^ 64 - 1 - y.toNat % 2 ^ 64 else y.toNat % 2 ^ 64 + 2 ^ 63) ↔ _
  clear hL; split <;> split <;> omega

/-- `Obj.lt_atom_f64` at `f32`. -/
theorem Obj.lt_atom_f32 {x y : F32Bits} (hx : QAtomicType.nonCanonical .f32 x.toUInt64 = false)
    (hy : QAtomicType.nonCanonical .f32 y.toUInt64 = false) : (Obj.atom .f32).lt x y ↔ Float32.ofBits x < Float32.ofBits y := by
  simp only [QAtomicType.nonCanonical, Bool.or_eq_false_iff, UInt32.toUInt32_toUInt64, FloatBits.isNaN_ofBits32, beq_eq_false_iff_ne, ne_eq,
    ← UInt32.toNat_inj] at hx hy
  obtain ⟨nx, zx⟩ := hx; obtain ⟨ny, zy⟩ := hy
  rw [show (2147483648 : UInt32).toNat = 2 ^ 31 from rfl] at zx zy
  have fields (a : UInt32) : (Float.Model.UnpackedFloat.unpackSign (spec := .binary32) a.toBitVec).toNat = a.toNat / 2 ^ 31 % 2 ∧
      (Float.Model.UnpackedFloat.unpackExponent (spec := .binary32) a.toBitVec).toNat = a.toNat / 2 ^ 23 % 2 ^ 8 ∧
      (Float.Model.UnpackedFloat.unpackMantissa (spec := .binary32) a.toBitVec).toNat = a.toNat % 2 ^ 23 := by
    simp only [Float.Model.UnpackedFloat.unpackSign, Float.Model.UnpackedFloat.unpackExponent,
      Float.Model.UnpackedFloat.unpackMantissa, BitVec.extractLsb'_toNat, UInt32.toNat_toBitVec,
      Nat.shiftRight_eq_div_pow]
    simp
  have hL : (Obj.atom .f32).lt x y ↔ (ordCode 4 true false x.toUInt64).toNat < (ordCode 4 true false y.toUInt64).toNat := by
    show [(ordCode 4 true false x.toUInt64).toNat] < [(ordCode 4 true false y.toUInt64).toNat] ↔ _
    simp only [List.cons_lt_cons_iff, List.lt_irrefl, and_false, or_false]
  rw [hL, Lang.ordCode_float (by omega) (by omega), Lang.ordCode_float (by omega) (by omega)]
  show _ ↔ (Float32.ofBits x).toModel.unpack.lt (Float32.ofBits y).toModel.unpack = true
  obtain ⟨sx, ex, fx⟩ := fields x; obtain ⟨sy, ey, fy⟩ := fields y
  have := x.toNat_lt; have := y.toNat_lt; simp only [UInt32.toNat_toUInt64]
  rw [FloatBits.unpack_ofBits32 nx, FloatBits.unpack_ofBits32 ny, FloatBits.lt_unpack nx ny (by rw [sx, ex, fx]; omega) (by rw [sy, ey, fy]; omega),
    sx, ex, fx, sy, ey, fy]
  change (if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then 2 ^ 32 - 1 - x.toNat % 2 ^ 32 else x.toNat % 2 ^ 32 + 2 ^ 31) <
    (if 2 ^ 31 ≤ y.toNat % 2 ^ 32 then 2 ^ 32 - 1 - y.toNat % 2 ^ 32 else y.toNat % 2 ^ 32 + 2 ^ 31) ↔ _
  clear hL; split <;> split <;> omega

#guard (Obj.arr .long).key ([] : List Int64) < (Obj.arr .long).key ([1] : List Int64)
#guard (Obj.arr .long).key ([1] : List Int64) < (Obj.arr .long).key ([1, 0] : List Int64)
#guard (Obj.atom .i64).key (-1 : Int64) < (Obj.atom .i64).key (0 : Int64)
-- q's `asc 3 0N`: the null `inl ∗` of `1+atom` before every value, by the standard sum order
#guard (Obj.sum .one (.atom .i64)).key (.inl ()) < (Obj.sum .one (.atom .i64)).key (.inr (3 : Int64))
#guard (Obj.atom .sym).key (0 : UInt64) < (Obj.atom .sym).key (1 : UInt64)
-- a float by its bits: `-1.0 < -0.0 < 0.0 < 1.0`, the two zeros two keys
#guard (Obj.atom .f64).key (0xbff0000000000000 : UInt64) < (Obj.atom .f64).key (0x8000000000000000 : UInt64)
#guard (Obj.atom .f64).key (0x8000000000000000 : UInt64) < (Obj.atom .f64).key (0 : UInt64)
#guard (Obj.atom .f64).key (0 : UInt64) < (Obj.atom .f64).key (0x3ff0000000000000 : UInt64)
#guard (Obj.atom .f32).key (0x80000000 : UInt32) < (Obj.atom .f32).key (0 : UInt32)


end Rel
