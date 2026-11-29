module

public import Rel.Run.Alpha
public import Rel.RepTabDiv
public import Rel.RepPack
public import Rel.Lang.Alpha
public import Rel.Lang.Laws.Relator

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Vals.alpha` (`Rel/Run/Alpha.lean`) against `Lang.PF.alpha`: row `i` of `X` goes to the tree `α(e)` of the `e` that
`X[i]` stands for (`Vals.alpha_spec`), so `Tab.alpha X` denotes `X ≫ α` (`Tab.alpha_holds`). -/

namespace Rel
open Rel.Kernel Rel.Verify

/-- A row of `G(1)` as the shape row of `G` it stores (`Lang.PF.toV`): the same value, `X` read as `()`. -/
def Lang.PF.shOf : {b : Bool} → (G : Lang.PF Obj b) → (G.app fun _ => Obj.one).El → G.Sh.1
  | _, .one, x => x
  | _, .const _, x => x
  | _, .X _, _ => ()
  | _, .sum f g _, x => match x with
    | .inl a => .inl (Lang.PF.shOf f a)
    | .inr b => .inr (Lang.PF.shOf g b)
  | _, .prod f g _, x => (Lang.PF.shOf f x.1, Lang.PF.shOf g x.2)

/-- The band row of `f + g` at `G(1)` read as a shape row is `Lang.PF.optEl`'s reading of it. -/
theorem Lang.PF.shOf_optEl {a b c : Bool} (f : Lang.PF Obj a) (g : Lang.PF Obj b) (e : c = (a || b))
    {t : QAtomicType} (h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) = some t) (v : Option (Obj.atom t).El) :
    Lang.PF.shOf (.sum f g e) (Obj.optEl h v) = Lang.PF.optEl f g h v := by
  -- `optEl` takes `Obj.band_some h` apart with a motive that ignores it (as `Lang.PF.optEl_inj`)
  have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
    fun _ p => by cases p; rfl
  obtain ⟨hf, hg⟩ := Obj.band_some h
  cases g <;> simp only [Lang.PF.app, reduceCtorEq] at hg
  subst hg
  cases f <;> simp only [Lang.PF.app, reduceCtorEq] at hf
  all_goals (try subst hf); (unfold Obj.optEl Lang.PF.optEl; cases v <;> simp [k, Lang.PF.shOf])

theorem Lang.PF.toV_row : {o b : Bool} → {G : Lang.PF Obj b} → {n : USize} → (c : Lang.PF.Cols o G n) →
    (i : Fin n.toNat) → Lang.PF.shOf G (ValsB.row (Lang.PF.toV c) i) = Lang.PF.row c i
  | _, _, .one, _, _, _ => rfl
  | _, _, .const _, _, _, _ => rfl
  | _, _, .X _, _, _, _ => rfl
  | _, _, .sum f g _, _, s, i => by
    rcases hv : scView _ s with ⟨h, x⟩ | ⟨h, tag, x, y⟩
    · simp only [Lang.PF.toV, hv, Lang.PF.row, ValsB.row, ValsB.view_ofOpt, sumRowOf]
      exact Lang.PF.shOf_optEl f g _ h _
    · simp only [Lang.PF.toV, hv, Lang.PF.row, ValsB.row, ValsB.view_ofGen, sumRowOf]
      split <;> simp only [Lang.PF.shOf, Lang.PF.toV_row]
  | _, _, .prod _ _ _, _, x, i => by
    simp only [Lang.PF.toV, ValsB.row, Lang.PF.shOf, Lang.PF.row, Lang.PF.toV_row]

theorem Lang.PF.ofV_row : {o b : Bool} → {G : Lang.PF Obj b} → {n : USize} →
    (v : ValsB o (G.app fun _ => .one) n) → (i : Fin n.toNat) →
    Lang.PF.row (Lang.PF.ofV v) i = Lang.PF.shOf G (ValsB.row v i)
  | _, _, .one, _, _, _ => rfl
  | _, _, .const _, _, _, _ => rfl
  | _, _, .X _, _, _, _ => rfl
  | _, _, .sum f g _, _, s, i => by
    rcases hv : ValsB.view s with ⟨h, x⟩ | ⟨h, tag, x, y⟩
    · simp only [Lang.PF.ofV, hv, Lang.PF.row, ValsB.row, scView_cols, sumRowOf]
      exact (Lang.PF.shOf_optEl f g _ h _).symm
    · simp only [Lang.PF.ofV, hv, Lang.PF.row, ValsB.row, scView_cols, sumRowOf]
      split <;> simp only [Lang.PF.shOf, Lang.PF.ofV_row]
  | _, _, .prod _ _ _, _, x, i => by
    simp only [Lang.PF.ofV, ValsB.row, Lang.PF.shOf, Lang.PF.row, Lang.PF.ofV_row]

theorem Lang.PF.toV_wf : {o b : Bool} → {G : Lang.PF Obj b} → {n : USize} → (c : Lang.PF.Cols o G n) →
    (P : Fin n.toNat → Prop) → Lang.PF.WFOn c P → ValsB.WFOn (Lang.PF.toV c) P
  | _, _, .one, _, _, _, _ => trivial
  | _, _, .const _, _, _, _, h => h
  | _, _, .X _, _, _, _, _ => trivial
  | _, _, .sum f g _, _, s, P, hc => by
    rcases hv : scView _ s with ⟨h, x⟩ | ⟨h, tag, x, y⟩
    · simp only [Lang.PF.WFOn, hv, sumWFOf] at hc
      simpa only [Lang.PF.toV, hv, ValsB.WFOn, ValsB.view_ofOpt, sumWFOf] using hc
    · simp only [Lang.PF.WFOn, hv, sumWFOf] at hc
      simp only [Lang.PF.toV, hv, ValsB.WFOn, ValsB.view_ofGen, sumWFOf]
      exact ⟨hc.1, Lang.PF.toV_wf x _ hc.2.1, Lang.PF.toV_wf y _ hc.2.2⟩
  | _, _, .prod _ _ _, _, x, P, hc => ⟨Lang.PF.toV_wf x.1 P hc.1, Lang.PF.toV_wf x.2 P hc.2⟩

theorem Lang.PF.ofV_wf : {o b : Bool} → {G : Lang.PF Obj b} → {n : USize} →
    (v : ValsB o (G.app fun _ => .one) n) → (P : Fin n.toNat → Prop) → ValsB.WFOn v P →
    Lang.PF.WFOn (Lang.PF.ofV (G := G) v) P
  | _, _, .one, _, _, _, _ => trivial
  | _, _, .const _, _, _, _, h => h
  | _, _, .X _, _, _, _, _ => trivial
  | _, _, .sum f g _, _, s, P, hc => by
    rcases hv : ValsB.view s with ⟨h, x⟩ | ⟨h, tag, x, y⟩
    · simp only [ValsB.WFOn, hv, sumWFOf] at hc
      simpa only [Lang.PF.ofV, hv, Lang.PF.WFOn, scView_cols, sumWFOf] using hc
    · simp only [ValsB.WFOn, hv, sumWFOf] at hc
      simp only [Lang.PF.ofV, hv, Lang.PF.WFOn, scView_cols, sumWFOf]
      exact ⟨hc.1, Lang.PF.ofV_wf x _ hc.2.1, Lang.PF.ofV_wf y _ hc.2.2⟩
  | _, _, .prod _ _ _, _, x, P, hc => ⟨Lang.PF.ofV_wf x.1 P hc.1, Lang.PF.ofV_wf x.2 P hc.2⟩

theorem sliceRows_map {α β : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat)
    (r : Fin m.toNat → α) (h : α → β) : (sliceRows lo hi i r).map h = sliceRows lo hi i (fun j => h (r j)) := by
  simp only [sliceRows, List.map_filterMap]
  congr; funext j; split <;> rfl

theorem sliceRows_congr {α : Type} {o o' : Bool} {n n' m : USize} {lo hi : ColB o .i64 n} {lo' hi' : ColB o' .i64 n'}
    {i : Fin n.toNat} {i' : Fin n'.toNat} (r : Fin m.toNat → α) (h₁ : (ColB.get lo i).toInt = (ColB.get lo' i').toInt)
    (h₂ : (ColB.get hi i).toInt = (ColB.get hi' i').toInt) : sliceRows lo hi i r = sliceRows lo' hi' i' r := by
  simp only [sliceRows, h₁, h₂]

theorem Arr.of_enc {t : QAtomicType} {n : USize} {w : String} {y : Arr t n} (a : Arr t n)
    (h : Arr.of t n a.enc w = .ok y) : y = a := by
  unfold Arr.of at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- **`ColB.bound`**: a row that is a value `≥ 0` reads unchanged, a null row (`o = true`) reads `0`. -/
theorem ColB.bound_get {o : Bool} {n : USize} {x : ColB o .i64 n} {y : Arr .i64 n} (h : ColB.bound x = .ok y)
    (i : Fin n.toNat) : (ColB.get (o := false) y i).toInt = max (ColB.get x i).toInt 0 ∨
      (o = false ∧ ColB.get (o := false) y i = ColB.get x i) := by
  cases o
  · simp only [ColB.bound, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inr ⟨rfl, rfl⟩
  · simp only [ColB.bound, bind, Except.bind] at h
    split at h; · cases h
    rename_i z hz
    split at h; · cases h
    rename_i s hs
    obtain ⟨a, rfl, ha⟩ := Opt.maxZero x hz hs
    rw [Arr.of_enc a h]; exact .inl (ha i)

/-- **`Vals.child`**: a well-formed side of cells whose owned row `i` is the tree `x[i]`'s preorder rows (each read as
its shape, `Lang.PF.shOf`), an unowned row the empty cell. -/
theorem Vals.child_spec {F : Lang.PF Obj true} {o : Bool} {n : USize} {x : ValsB o (.fix F) n}
    {c : Vals (.arr (.prod .long (F.app fun _ => .one))) n} (h : Vals.child x = .ok c) {P : Fin n.toNat → Prop}
    (hP : o = false → ∀ i, P i) (hx : ValsB.WFOn x P) :
    Vals.WF c ∧ (∀ i, P i → (ValsB.row c i).map (fun p => Lang.PF.shOf F p.2) = (ValsB.row x i).1) ∧
      ∀ i, ¬P i → ValsB.row c i = [] := by
  obtain ⟨m, lo, hi, d, f⟩ := x
  simp only [Vals.child, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i lo' hlo
  split at h; · cases h
  rename_i hi' hhi
  cases h
  obtain ⟨hl, hh, hb, hf, ht⟩ := hx
  have own : ∀ i, P i → (ColB.get (o := false) lo' i).toInt = (ColB.get lo i).toInt ∧
      (ColB.get (o := false) hi' i).toInt = (ColB.get hi i).toInt :=
    fun i hp => by
      have b := hb i hp
      rcases ColB.bound_get hlo i with e₁ | ⟨-, e₁⟩ <;> rcases ColB.bound_get hhi i with e₂ | ⟨-, e₂⟩ <;>
        (simp only [e₁, e₂, and_true, true_and]; try omega)
  have unown : ∀ i, ¬P i → (ColB.get (o := false) lo' i).toInt = 0 ∧ (ColB.get (o := false) hi' i).toInt = 0 :=
    fun i hp => by
    cases o
    · exact absurd (hP rfl i) hp
    · rcases ColB.bound_get hlo i with e₁ | ⟨h₁, -⟩
      · rcases ColB.bound_get hhi i with e₂ | ⟨h₂, -⟩
        · rw [e₁, e₂, ColB.get_unowned hl hp, ColB.get_unowned hh hp]; omega
        · cases h₂
      · cases h₁
  refine ⟨⟨trivial, trivial, fun i _ => ?_, trivial, Lang.PF.toV_wf f _ hf⟩, fun i hp => ?_, fun i hp => ?_⟩
  · by_cases hp : P i
    · have := hb i hp; have := own i hp; omega
    · have := unown i hp; omega
  · simp only [ValsB.row, sliceRows_map]
    rw [show (fun j => Lang.PF.shOf F (ValsB.row (Lang.PF.toV f) j)) = Lang.PF.row f from
      funext fun j => Lang.PF.toV_row f j, sliceRows_congr _ (own i hp).1 (own i hp).2]
    simp only [Obj.treeOf, dif_pos (ht i hp)]
  · simp only [ValsB.row, sliceRows, (unown i hp).1, (unown i hp).2]
    exact List.filterMap_eq_nil_iff.2 fun j _ => if_neg fun ⟨h1, h2⟩ => by omega

end Rel
