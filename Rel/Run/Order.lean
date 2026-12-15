/-
  The key order of every object, `Obj.lt`: total since keys are injective and prefix-free, so a set (a `Finset`) is
  listed in ascending order (`Obj.elems`). In `Rel.Run` because the run path lists sets; `Rel.ObjOrder` builds on it.
-/
module

public import Rel.Run.Core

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

/-- **A multiset's key is self-delimiting** (`msetKey`) where each member's key `k` is: a `set` or `bag` element. -/
theorem msetKey_prefix {β : Type} (k : β → List Nat) (hk : ∀ x y r s, k x ++ r = k y ++ s → k x = k y)
    (m m' : Multiset β) (r s : List Nat) (h : msetKey k m ++ r = msetKey k m' ++ s) : msetKey k m = msetKey k m' :=
  listKey_prefix id _ _ (fun _ hx _ hy r s h => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hx)
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hy)
    exact hk x y r s h) r s h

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
  | .set b, x, y, r, s, h => msetKey_prefix b.key (fun x y r s h => Obj.key_prefix b x y r s h) x.val y.val r s h
  | .vec _ b, x, y, r, s, h => listKey_prefix b.key x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) r s h
  | .nonEmpty b, x, y, r, s, h => listKey_prefix b.key x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) r s h
  | .bag b, x, y, r, s, h => msetKey_prefix b.key (fun x y r s h => Obj.key_prefix b x y r s h) x y r s h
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

/-- **A multiset's key is injective** (`msetKey`) where each member's key `k` is injective and prefix-free: equal keys
    give equal sorted member keys (`listKey_inj` at `id`), hence equal key multisets. -/
theorem msetKey_inj {β : Type} (k : β → List Nat) (hk : ∀ x y, k x = k y → x = y)
    (hp : ∀ x y r s, k x ++ r = k y ++ s → k x = k y) (m m' : Multiset β) (h : msetKey k m = msetKey k m') :
    m = m' := by
  have e := congrArg ((↑) : List (List Nat) → Multiset (List Nat)) (listKey_inj id (fun _ _ h => h) _ _
    (fun _ hx _ hy r s h => by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hx)
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 hy)
      exact hp x y r s h) h)
  simp only [Multiset.sort_eq] at e
  exact Multiset.map_injective hk e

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
  | .set b, x, y, h => Finset.val_injective (msetKey_inj b.key (fun x y h => Obj.key_inj b x y h)
      (fun x y r s h => Obj.key_prefix b x y r s h) x.val y.val h)
  | .vec _ b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y h => Obj.key_inj b x y h) x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) h)
  | .nonEmpty b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y h => Obj.key_inj b x y h) x.1 y.1 (fun x _ y _ r s h => Obj.key_prefix b x y r s h) h)
  | .bag b, x, y, h => msetKey_inj b.key (fun x y h => Obj.key_inj b x y h)
      (fun x y r s h => Obj.key_prefix b x y r s h) x y h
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

/-- **The order of every object** is `Obj.lt`, the key order `Obj.elems` sorts a set by, total since keys
    are injective; so `(· < ·) : A ⟶ A` is `A.lt` by `rfl` and Mathlib's order lemmas apply. Only at an object variable:
    `Obj.El` is reducible, so at a written `A × B`, `.atom .f64`, … instance search finds the carrier's own order. -/
instance Obj.instLinearOrder (A : Obj) : LinearOrder A.El := linearOrderOfSTO A.lt

end Lang

/-- `elems`: a set's members in ascending order, the one place a set is sorted (architecture §power, L2). -/
def Obj.elems {b : Obj} (s : (Obj.set b).El) : List b.El := Finset.sort (s : Finset b.El) (· ≤ ·)

theorem Obj.set_sorted {b : Obj} (s : (Obj.set b).El) : (Obj.elems s).Pairwise b.lt :=
  ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun {x y} (h : x ≤ y ∧ x ≠ y) => (lt_of_le_of_ne h.1 h.2 : x < y)

theorem Obj.mem_elems {b : Obj} (s : (Obj.set b).El) (x : b.El) : x ∈ Obj.elems s ↔ x ∈ (s : Finset b.El) :=
  Finset.mem_sort _

theorem Obj.elems_setOf (b : Obj) (l : List b.El) (h : l.Pairwise b.lt) : Obj.elems (b.setOf l h) = l :=
  (Multiset.coe_sort _ _).trans (List.mergeSort_eq_self _ (h.imp fun {x y} (h : x < y) => le_of_lt h))

theorem Obj.setOf_elems {b : Obj} (s : (Obj.set b).El) : b.setOf (Obj.elems s) (Obj.set_sorted s) = s :=
  Finset.val_injective (Multiset.sort_eq _ _)

/-- Two sets with one ascending list are one set. -/
theorem Obj.elems_inj {b : Obj} {s t : (Obj.set b).El} (h : Obj.elems s = Obj.elems t) : s = t := by
  rw [← Obj.setOf_elems s, ← Obj.setOf_elems t]; simp only [h]

/-- An ascending list is read as the set it lists (`Obj.setRd` checks only that the keys are distinct). -/
theorem Obj.setRd_of_pairwise {b : Obj} {l : List b.El} (h : l.Pairwise b.lt) : b.setRd l = b.setOf l h := by
  rw [Obj.setRd, dif_pos (show (l.map b.key).Nodup from List.Pairwise.map b.key (fun _ _ h => ne_of_lt h) h)]; rfl


/-- A list non-decreasing by key is keyed as its bag: its member keys already ascend, so `msetKey`'s sort keeps them. -/
theorem Obj.key_bag (b : Obj) (l : List b.El) (h : l.Pairwise fun x y => b.key x ≤ b.key y) :
    (Obj.bag b).key (l : Multiset b.El) = l.foldr (fun x t => 1 :: b.key x ++ t) [0] := by
  simp only [Obj.key, msetKey, Multiset.map_coe, Multiset.coe_sort]
  rw [List.mergeSort_eq_self _ ((h.map b.key fun _ _ h => h).imp fun h => by simpa using h), List.foldr_map]

/-- An ascending list's set is keyed as the list, as its bag is (`Obj.key_bag`). -/
theorem Obj.key_setOf (b : Obj) (l : List b.El) (h : l.Pairwise b.lt) :
    (Obj.set b).key (b.setOf l h) = l.foldr (fun x t => 1 :: b.key x ++ t) [0] :=
  Obj.key_bag b l (h.imp fun {x y} (h : b.lt x y) => le_of_lt (show b.key x < b.key y from h))

end Rel
