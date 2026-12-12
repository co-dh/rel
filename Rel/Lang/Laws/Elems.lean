module
public import Rel.Lang.Laws.LamTotal
@[expose] public section

/-! The row `elems : P(B) ⟶ [B]` (`doc/set-type.zh.typ` §3–§4): `set_ext` and `set_of_list` make `El (P B)` the finite
    sets of `B`; `elems` splits the coreflexive of the strictly ascending lists (`elems elems° = 𝟙`,
    `elems° elems = corefl(ascending)`), so `Λ(R) elems = lam R`: the elimination of `elems° ≫ elems` after `lam`. -/

namespace Rel.Lang
open Rel Rel.Core Rel.Core.Rel

variable {A B : Obj}

/-- A list keyed element by element is told apart by its key where each element's key `k` is. -/
theorem listKey_inj {β : Type} (k : β → List Nat) (hp : ∀ x y r s, k x ++ r = k y ++ s → k x = k y)
    (hk : ∀ x y, k x = k y → x = y) : ∀ xs ys : List β,
    xs.foldr (fun x t => 1 :: k x ++ t) [0] = ys.foldr (fun x t => 1 :: k x ++ t) [0] → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.foldr_cons, List.cons_append, List.cons.injEq, true_and] at h
    have e := hp x y _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [hk x y e, listKey_inj k hp hk xs ys h]

mutual
/-- **Keys tell the elements of every object apart** (a `general` atom has one element), so `Λ` has an array wherever
    the image is finite (`lamDen_total`). -/
theorem Obj.key_inj : (A : Obj) → (x y : A.El) → A.key x = A.key y → x = y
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
  | .prod a b, (x, y), (x', y'), h => by
    simp only [Obj.key] at h
    have e := Obj.key_prefix a x x' _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [Obj.key_inj a x x' e, Obj.key_inj b y y' h]
  | .arr b, xs, ys, h => listKey_inj b.key (fun x y r s h => Obj.key_prefix b x y r s h)
      (fun x y h => Obj.key_inj b x y h) xs ys h
  | .sum a b, .inl x, .inl x', h => by
    simp only [Obj.key, List.cons.injEq, true_and] at h
    rw [Obj.key_inj a x x' h]
  | .sum a b, .inr y, .inr y', h => by
    simp only [Obj.key, List.cons.injEq, true_and] at h
    rw [Obj.key_inj b y y' h]
  | .sum _ _, .inl _, .inr _, h => by simp [Obj.key] at h
  | .sum _ _, .inr _, .inl _, h => by simp [Obj.key] at h
  | .one, (), (), _ => rfl
  | .fix F, x, y, h => Subtype.ext (listKey_inj F.shKey (fun x y r s h => Lang.PF.shKey_prefix F x y r s h)
      (fun x y h => PF.shKey_inj F x y h) x.1 y.1 h)
  | .set b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y r s h => Obj.key_prefix b x y r s h)
      (fun x y h => Obj.key_inj b x y h) x.1 y.1 h)
  | .nonEmpty b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y r s h => Obj.key_prefix b x y r s h)
      (fun x y h => Obj.key_inj b x y h) x.1 y.1 h)
/-- The keys of the shape rows of `F` tell them apart, `Obj.key_inj` of `F(1)`. -/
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

/-- Two sets with the same members are one: their ascending lists are one list (`pw_eq`). -/
theorem set_ext {s t : (Obj.set B).El} : s = t ↔ ∀ b, b ∈ s.1 ↔ b ∈ t.1 :=
  ⟨fun h _ => h ▸ Iff.rfl, fun h => Subtype.ext (pw_eq (Obj.set_sorted s) (Obj.set_sorted t) h)⟩

/-- Every list's members are a set: its members sorted, each once (`sort_pw`, keys injective by `Obj.key_inj`). -/
theorem set_of_list (l : List B.El) : ∃ s : (Obj.set B).El, ∀ b, b ∈ s.1 ↔ b ∈ l := by
  obtain ⟨L, hL, hm⟩ := sort_pw (B := B) l fun x _ y _ e => Obj.key_inj B x y e
  exact ⟨B.setOf L hL, hm⟩

/-- `∋` on `P(B)` is `elems ∋` (§5): `{1,2} {elems} [1 2] {∋} 2`, so a set is related to exactly its members, `P`'s
    membership as the array's `∋` is `[B]`'s. The elaborator builds `elems ≫ mem` for a `∋` whose source is a set. -/
theorem elemsDen_memDen (s : (Obj.set B).El) (b : B.El) : (elemsDen ∘r memDen) s b ↔ b ∈ s.1 :=
  ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩

/-- `elems elems° = 𝟙`: one set has one ascending list. -/
theorem elemsDen_comp_conv : elemsDen (B := B) ∘r elemsDen° = 𝟙 _ :=
  ext fun s t => (graph_recip_graph _ _ s t).trans ⟨Subtype.ext, fun h => h ▸ rfl⟩

/-- `elems° elems = corefl(ascending)`: the lists that are a set's are the strictly ascending ones. -/
theorem elemsDen_conv_comp : elemsDen° ∘r elemsDen (B := B) = corefl (List.Pairwise B.lt) :=
  ext fun l l' => ⟨fun ⟨s, h1, h2⟩ => ⟨h1.trans h2.symm, h1 ▸ Obj.set_sorted s⟩,
    fun ⟨e, hp⟩ => ⟨B.setOf l hp, rfl, e ▸ rfl⟩⟩

/-- `Λ(T) elems° elems = Λ(T)`: `Λ`'s lists ascend (`lamDen_iff`), where `elems° elems` is the identity. What lets
    the elaborator drop `elems° ≫ elems` after `lam`, so `Λ(R) elems` is today's `lam R`. -/
theorem lamDen_elems (T : _root_.Rel (Obj.El A) (Obj.El B)) : lamDen T ∘r elemsDen° ∘r elemsDen = lamDen T := by
  rw [elemsDen_conv_comp]
  exact ext fun a l => ⟨fun ⟨_, h, e, _⟩ => e ▸ h, fun h => ⟨l, h, rfl, ((lamDen_iff T a l).1 h).1⟩⟩

/-- `elems setify = 𝟙`: the members of a set's ascending array are that set (`setify = Λ(∋)` is a retraction of
    `elems`). -/
theorem elemsDen_setify : elemsDen (B := B) ∘r (lamDen memDen ∘r elemsDen°) = 𝟙 _ := by
  funext s t
  refine propext ⟨fun ⟨l, e, h⟩ => set_ext.2 fun b => ?_, fun e => e ▸ ⟨s.1, rfl, (lamSet_iff _ _ _).2 fun _ => Iff.rfl⟩⟩
  rw [(lamSet_iff _ _ _).1 h b, ← e]

/-- On an ascending array `setify` is `elems°`: the one set whose array it is (`elemsDen_setify`). -/
theorem setify_of_asc {l : List B.El} (hp : l.Pairwise B.lt) (s : (Obj.set B).El) :
    (lamDen memDen ∘r elemsDen°) l s ↔ l = s.1 := by
  have e := Iff.of_eq (congrFun (congrFun (elemsDen_setify (B := B)) (B.setOf l hp)) s)
  refine ⟨fun h => congrArg Subtype.val (e.1 ⟨l, rfl, h⟩), fun h => ?_⟩
  obtain ⟨m, hm, hx⟩ := e.2 (Subtype.ext h)
  exact (show m = l from hm) ▸ hx

/-- `Λ(T) setify = Λ(T) elems°`: `Λ(T)`'s array ascends, so `setify` after it only reads it as the set
    (`lamDen_elems`, `elemsDen_setify`). -/
theorem lamDen_setify (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    lamDen T ∘r (lamDen memDen ∘r elemsDen°) = lamDen T ∘r elemsDen° := by
  conv_lhs => rw [← lamDen_elems T]
  rw [Relation.comp_assoc, Relation.comp_assoc, elemsDen_setify, Relation.comp_eq]

/-- `lamDen_elems` on terms: `lam R ≫ elems° ≫ elems` means `lam R`. -/
theorem Tm.lam_elems_den (ρ : Val) (R : Tm A B) :
    (Tm.comp (.lam R) (.comp (.conv (.prim elemsRow : Tm (.set B) (.arr B))) (.prim elemsRow))).den ρ =
      (Tm.lam R).den ρ := by
  simp only [Tm.den, Prim.den_elemsRow]; exact lamDen_elems _

end Rel.Lang
