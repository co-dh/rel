/-
  q's `asc` order on every side `A : Obj`: the order qlean's sort kernels implement (`c/sort.c`,
  `QLean/Kernel/Sort.lean`), lifted from atoms to products, arrays and sums.
-/
module

public import Rel.Run.Core
public import Rel.Kernel.Asc
public import Rel.KernelSpec.Search

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

namespace Rel

open Tab Rel.Dep Rel.Kernel

/-- A fixed-width atom's key: the order code `kasc` sorts by (`ascOrd`) of its stored bits (`Column.bitsOf`), one to
    one on those bits (`ordCode_inj`), so a float's NaNs and zeros are as many keys as bit patterns (PLAN decision G). -/
def atomKey (a : QAtom) : List Nat := match ascOrd a.type with
  | some f => [(f (Column.bitsOf a)).toNat]
  | none => []

mutual
/-- The key of an element, a list of naturals compared lexicographically (`Obj.lt`). At a fixed-width atom it is
    `atomKey` (a symbol at its id, ordered as `i64`). Each key is
    self-delimiting (`Obj.key_prefix`), so a pair's key is its components' keys side by side and orders
    them lexicographically; an array's elements each follow a `1` and the array ends in `0`, so a proper
    prefix sorts first; a sum's tag leads, `inl` before `inr`. A `fix F` element is keyed as the array of its
    preorder shape rows (`Lang.PF.shKey`), the order of its `cells` key. A general atom has no kernel order
    (`orderKind .general = none`) and keys as `[]`: all general atoms tie. -/
def Obj.key : (A : Obj) → A.El → List Nat
  | .atom .u1, x => atomKey (.u1 (x : Bool))
  | .atom .u8, x => atomKey (.u8 (x : UInt8))
  | .atom .char, x => atomKey (.char (x : UInt8))
  | .atom .i8, x => atomKey (.i8 (x : Int8))
  | .atom .i16, x => atomKey (.i16 (x : Int16))
  | .atom .i32, x => atomKey (.i32 (x : Int32))
  | .atom .date, x => atomKey (.date (x : Int32))
  | .atom .i64, x => atomKey (.i64 (x : Int64))
  | .atom .datetime, x => atomKey (.datetime (x : Int64))
  | .atom .f32, x => atomKey (.f32 (x : UInt32))
  | .atom .f64, x => atomKey (.f64 (x : UInt64))
  | .atom .sym, x => atomKey (.sym (x : UInt64))
  | .atom .general, _ => []
  | .prod a b, (x, y) => a.key x ++ b.key y
  | .arr b, xs => (xs : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
  | .sum a _, .inl x => 0 :: a.key x
  | .sum _ b, .inr y => 1 :: b.key y
  | .one, () => []
  | .fix F, l => (l.1 : List F.Sh.1).foldr (fun s k => 1 :: F.shKey s ++ k) [0]
/-- The key of a shape row of `F`, as `Obj.key` of `F(1)`: a constant by its object's key, a sum's tag first (a band's
null `inl` first), a product its components' keys side by side, `1` and `X` nothing. -/
def Lang.PF.shKey : {b : Bool} → (F : Lang.PF Obj b) → F.Sh.1 → List Nat
  | _, .one, _ => []
  | _, .const A, x => A.key x
  | _, .X _, _ => []
  | _, .sum f g _, x => match (x : Sum f.Sh.1 g.Sh.1) with
    | .inl x => 0 :: f.shKey x
    | .inr y => 1 :: g.shKey y
  | _, .prod f g _, x => f.shKey (x : f.Sh.1 × g.Sh.1).1 ++ g.shKey (x : f.Sh.1 × g.Sh.1).2
end

/-- q's `asc` order on `A`: `x` before `y`, the lexicographic order of their keys (`Obj.key`). -/
def Obj.lt (A : Obj) (x y : A.El) : Prop := A.key x < A.key y

instance (A : Obj) (x y : A.El) : Decidable (A.lt x y) := inferInstanceAs (Decidable (A.key x < A.key y))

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
theorem listKey_prefix {β : Type} (k : β → List Nat) (hk : ∀ x y r s, k x ++ r = k y ++ s → k x = k y) :
    (xs ys : List β) → (r s : List Nat) → xs.foldr (fun x t => 1 :: k x ++ t) [0] ++ r =
      ys.foldr (fun x t => 1 :: k x ++ t) [0] ++ s →
      xs.foldr (fun x t => 1 :: k x ++ t) [0] = ys.foldr (fun x t => 1 :: k x ++ t) [0]
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, r, s, h => by
    simp only [List.foldr_cons, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h ⊢
    have e := hk x y _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [e]; exact congrArg (k y ++ ·) (listKey_prefix k hk xs ys r s h)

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
  | .arr b, xs, ys, r, s, h => listKey_prefix b.key (fun x y r s h => Obj.key_prefix b x y r s h) xs ys r s h
  | .sum a b, .inl x, .inl y, r, s, h => by
    simp only [Obj.key, List.cons_append, List.cons.injEq, true_and] at h ⊢; exact Obj.key_prefix a x y _ _ h
  | .sum a b, .inr x, .inr y, r, s, h => by
    simp only [Obj.key, List.cons_append, List.cons.injEq, true_and] at h ⊢; exact Obj.key_prefix b x y _ _ h
  | .sum _ _, .inl _, .inr _, _, _, h => by simp [Obj.key] at h
  | .sum _ _, .inr _, .inl _, _, _, h => by simp [Obj.key] at h
  | .one, (), (), _, _, _ => rfl
  | .fix F, x, y, r, s, h =>
    listKey_prefix F.shKey (fun x y r s h => Lang.PF.shKey_prefix F x y r s h) x.1 y.1 r s h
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

/-- A common prefix does not change the order. -/
theorem lt_append_left_iff (l : List Nat) {a b : List Nat} : l ++ a < l ++ b ↔ a < b := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, List.cons_lt_cons_iff, Nat.lt_irrefl, false_or, true_and, ih]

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
  · rw [e, lt_append_left_iff]
    exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (List.lt_irrefl _)) (·.2)⟩
  · rw [lt_append_iff_of (hk x y) e]; exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 e⟩


/-- **A pair**: by its first component, then on a tie of keys by its second. -/
theorem Obj.lt_prod (a b : Obj) (x x' : a.El) (y y' : b.El) :
    (Obj.prod a b).lt (x, y) (x', y') ↔ a.lt x x' ∨ a.key x = a.key x' ∧ b.lt y y' := by
  show a.key x ++ b.key y < a.key x' ++ b.key y' ↔ _
  by_cases e : a.key x = a.key x'
  · rw [e, lt_append_left_iff]
    exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => by rw [Obj.lt, e] at h; exact absurd h (List.lt_irrefl _)) (·.2)⟩
  · rw [a.lt_append_iff e]; exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 e⟩

/-- **A sum**: `inl` before `inr`, each side by its own order. -/
theorem Obj.lt_inl_inr (a b : Obj) (x : a.El) (y : b.El) : (Obj.sum a b).lt (.inl x) (.inr y) :=
  List.cons_lt_cons_iff.2 (.inl Nat.zero_lt_one)


theorem Obj.lt_inl (a b : Obj) (x y : a.El) : (Obj.sum a b).lt (.inl x) (.inl y) ↔ a.lt x y := by
  show 0 :: a.key x < 0 :: a.key y ↔ _; simp [Obj.lt]

theorem Obj.lt_inr (a b : Obj) (x y : b.El) : (Obj.sum a b).lt (.inr x) (.inr y) ↔ b.lt x y := by
  show 1 :: b.key x < 1 :: b.key y ↔ _; simp [Obj.lt]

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
  case u1 =>
    have ha : a.toNat < 2 := hu rfl
    rcases (by omega : a.toNat = 0 ∨ a.toNat = 1) with h | h
    · obtain rfl : a = 0 := UInt64.toNat_inj.1 h; rfl
    · obtain rfl : a = 1 := UInt64.toNat_inj.1 h; rfl
  all_goals exact low _ (by decide) (by decide) (by simp)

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
