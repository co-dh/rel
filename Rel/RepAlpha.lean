module

public import Rel.Run.Alpha
public import Rel.RepTabDiv
public import Rel.RepPack
public import Rel.RepCata
public import Rel.Lang.Alpha
public import Rel.Lang.Laws.Relator
public import Rel.Lang.Laws.Lambek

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
    rw [Subtype.ext (Arr.of_enc h)]; exact .inl (ha i)

/-- A cell of `(depth, shape)` rows that is empty or one tree, whose depths less the first are its preorder depths (the
depth clause of `ValsB.WFOn`, read on the cell's own rows as `depthBadAt_cell` reads it). -/
def DepthCell {S : Type} (ar : S → Nat) (l : List (Int × S)) : Prop :=
  (l = [] ∨ TreeOK ar (l.map (·.2))) ∧
    depthBadAt ar (l.map (·.2)).toArray (l.map (·.1)).toArray ((l.map (·.1)).headD 0) l.length 0 [] = none

/-- **`Vals.child`**: a well-formed side of cells whose owned row `i` is the tree `x[i]`'s preorder rows (each read as
its shape, `Lang.PF.shOf`), an unowned row the empty cell. -/
theorem Vals.child_spec {F : Lang.PF Obj true} {o : Bool} {n : USize} {x : ValsB o (.fix F) n}
    {c : Vals (.arr (.prod .long (F.app fun _ => .one))) n} (h : Vals.child x = .ok c) {P : Fin n.toNat → Prop}
    (hP : o = false → ∀ i, P i) (hx : ValsB.WFOn x P) :
    Vals.WF c ∧ (∀ i, P i → (ValsB.row c i).map (fun p => Lang.PF.shOf F p.2) = (ValsB.row x i).1) ∧
      (∀ i, ¬P i → ValsB.row c i = []) ∧
      ∀ i, DepthCell F.Sh.2 ((ValsB.row c i).map fun p => (p.1.toInt, Lang.PF.shOf F p.2)) := by
  obtain ⟨m, lo, hi, d, f⟩ := x
  simp only [Vals.child, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i lo' hlo
  split at h; · cases h
  rename_i hi' hhi
  cases h
  obtain ⟨hl, hh, hb, hf, ht, hd⟩ := hx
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
  have hun : ∀ i, ¬P i → ValsB.row (o := false) (A := .arr (.prod .long (F.app fun _ => .one)))
      ⟨m, lo', hi', (d, Lang.PF.toV f)⟩ i = [] := fun i hp => by
    simp only [ValsB.row, sliceRows, (unown i hp).1, (unown i hp).2]
    exact List.filterMap_eq_nil_iff.2 fun j _ => if_neg fun ⟨h1, h2⟩ => by omega
  -- an owned cell is the slice `[lo, hi)` of `(d, shape)` rows
  have hsl : ∀ i, P i → (ValsB.row (o := false) (A := .arr (.prod .long (F.app fun _ => .one)))
      ⟨m, lo', hi', (d, Lang.PF.toV f)⟩ i).map (fun p => (p.1.toInt, Lang.PF.shOf F p.2)) =
      sliceRows lo hi i (fun j => ((d.get j).toInt, Lang.PF.row f j)) := fun i hp => by
    simp only [ValsB.row, sliceRows_map]
    rw [sliceRows_congr _ (own i hp).1 (own i hp).2]
    congr 1; funext j; rw [Lang.PF.toV_row]; rfl
  refine ⟨⟨trivial, trivial, fun i _ => ?_, trivial, Lang.PF.toV_wf f _ hf⟩, fun i hp => ?_, hun, fun i => ?_⟩
  · by_cases hp : P i
    · have := hb i hp; have := own i hp; omega
    · have := unown i hp; omega
  · simp only [ValsB.row, sliceRows_map]
    rw [show (fun j => Lang.PF.shOf F (ValsB.row (Lang.PF.toV f) j)) = Lang.PF.row f from
      funext fun j => Lang.PF.toV_row f j, sliceRows_congr _ (own i hp).1 (own i hp).2]
    simp only [Obj.treeOf, dif_pos (ht i hp)]
  · by_cases hp : P i
    · rw [hsl i hp]
      have e1 : (sliceRows lo hi i fun j => ((d.get j).toInt, Lang.PF.row f j)).map (·.2) =
          sliceRows lo hi i (Lang.PF.row f) := by rw [sliceRows_map]
      have e2 : (sliceRows lo hi i fun j => ((d.get j).toInt, Lang.PF.row f j)).map (·.1) =
          sliceRows lo hi i (fun j => (d.get j).toInt) := by rw [sliceRows_map]
      have e3 : (sliceRows lo hi i fun j => ((d.get j).toInt, Lang.PF.row f j)).length =
          (sliceRows lo hi i (Lang.PF.row f)).length := by rw [← e1, List.length_map]
      refine ⟨.inr (by rw [e1]; exact ht i hp), ?_⟩
      rw [e1, e2, e3]
      have hdi := hd i hp
      rw [Lang.PF.rowsImpl_eq] at hdi
      exact (depthBadAt_cell F.Sh.2 (Lang.PF.row f) (fun j => (d.get j).toInt) lo hi i).1 hdi
    · rw [hun i hp]; exact ⟨.inl rfl, by simp [depthBadAt]⟩

/-- Cells that are all empty at row `i` join to no shape row there. -/
theorem flatten_rows_nil {B : Obj} {S : Type} {n : USize} (φ : B.El → S) (cs : List (Vals (.arr B) n))
    (i : Fin n.toNat) (h : ∀ c ∈ cs, ValsB.row c i = []) : (cs.map fun c => List.map φ (ValsB.row c i)).flatten = [] := by
  simp only [List.flatten_eq_nil_iff, List.mem_map]
  rintro _ ⟨c, hc, rfl⟩; rw [h c hc, List.map_nil]

/-- **`Lang.PF.unroll`** on a side `x` of `G(fix F)` owned on `P`: the root shape rows `r` owned on `P`, well-formed
cells `cs`, empty off `P`; on `P`, for the `e` that `x[i]` stands for, `r[i]` is `e`'s shape row and the cells joined
are the preorder rows of `e`'s subtrees. -/
theorem Lang.PF.unroll_spec (F : Lang.PF Obj true) : {o b : Bool} → (G : Lang.PF Obj b) → {n : USize} →
    (x : ValsB o (G.app fun _ => .fix F) n) → (P : Fin n.toNat → Prop) → (o = false → ∀ i, P i) →
    ValsB.WFOn x P → (r : ValsB o (G.app fun _ => .one) n) →
    (cs : List (Vals (.arr (.prod .long (F.app fun _ => .one))) n)) → Lang.PF.unroll F G x = .ok (r, cs) →
    ValsB.WFOn r P ∧ (∀ c ∈ cs, Vals.WF c ∧
      ∀ i, DepthCell F.Sh.2 ((ValsB.row c i).map fun p => (p.1.toInt, Lang.PF.shOf F p.2))) ∧
    (∀ i, ¬P i → ∀ c ∈ cs, ValsB.row c i = []) ∧
    ∀ i, P i → ∀ e : G.El (Obj.fix F).El, G.toEl e = ValsB.row x i →
      Lang.PF.shOf G (ValsB.row r i) = (G.split e).1 ∧
      (cs.map fun c => List.map (fun p => Lang.PF.shOf F p.2) (ValsB.row c i)).flatten =
        ((G.split e).2.map (·.1)).flatten
  | _, _, .one, _, _, _, _, _, r, cs, h => by
    simp only [Lang.PF.unroll, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, by simp, by simp, fun _ _ _ _ => ⟨rfl, by simp [Lang.PF.split]⟩⟩
  | _, _, .const _, _, x, _, _, hx, r, cs, h => by
    simp only [Lang.PF.unroll, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hx, by simp, by simp, fun _ _ e he => ⟨he.symm, by simp [Lang.PF.split]⟩⟩
  | _, _, .X _, _, x, P, hP, hx, r, cs, h => by
    simp only [Lang.PF.unroll, bind, pure, Except.pure] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨wc, own, unown, dc⟩ := Vals.child_spec hc hP hx
    refine ⟨trivial, by simpa using ⟨wc, dc⟩, fun i hp => by simpa using unown i hp, fun i hp e he => ⟨rfl, ?_⟩⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Lang.PF.split]
    rw [own i hp]; simp only [Lang.PF.toEl] at he; rw [he]
  | _, _, .prod f g _, _, x, P, hP, hx, r, cs, h => by
    simp only [Lang.PF.unroll, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨r₁, c₁⟩, h₁, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨r₂, c₂⟩, h₂, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨w₁, k₁, u₁, s₁⟩ := Lang.PF.unroll_spec F f x.1 P hP hx.1 r₁ c₁ h₁
    obtain ⟨w₂, k₂, u₂, s₂⟩ := Lang.PF.unroll_spec F g x.2 P hP hx.2 r₂ c₂ h₂
    refine ⟨⟨w₁, w₂⟩, fun c hc => ?_, fun i hp c hc => ?_, fun i hp e he => ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact k₁ c hc
      · exact k₂ c hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact u₁ i hp c hc
      · exact u₂ i hp c hc
    · obtain ⟨a, b⟩ := e
      simp only [Lang.PF.toEl, ValsB.row] at he
      obtain ⟨e₁, e₂⟩ := s₁ i hp a (Prod.mk.inj he).1
      obtain ⟨e₃, e₄⟩ := s₂ i hp b (Prod.mk.inj he).2
      refine ⟨by simp only [ValsB.row, Lang.PF.shOf, Lang.PF.split, e₁, e₃], ?_⟩
      simp only [Lang.PF.split, List.map_append, List.flatten_append, e₂, e₄]
  | _, _, .sum f g hfg, _, x, P, hP, hx, r, cs, h => by
    -- `optEl` takes `Obj.band_some h` apart with a motive that ignores it (as `Lang.PF.optEl_inj`)
    have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
      fun _ p => by cases p; rfl
    rcases hv : ValsB.view x with ⟨hb, y⟩ | ⟨hb, tag, x₁, x₂⟩
    · -- a band `1 + t` at `G(fix F)`: `f` is `1` (or the constant `1`), `g` the constant `t`, no `X` place
      have hw : ∀ i, ¬P i → y.get i = Option.none := by simpa only [ValsB.WFOn, hv, sumWFOf] using hx
      have hrow : ∀ i, ValsB.row x i = Obj.optEl hb (y.get i) := fun i => by simp only [ValsB.row, hv, sumRowOf]
      simp only [Lang.PF.unroll, hv] at h
      obtain ⟨hf, hg⟩ := Obj.band_some hb
      cases g <;> simp only [Lang.PF.app, reduceCtorEq] at hg
      subst hg
      cases f <;> simp only [Lang.PF.app, reduceCtorEq] at hf
      all_goals (try subst hf)
      all_goals
        split at h
        · rename_i t' h'
          split at h
          · rename_i ht; subst ht
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨by simpa only [ValsB.WFOn, ValsB.view_ofOpt, sumWFOf] using hw, by simp, by simp,
              fun i hp e he => ⟨?_, by cases e <;> simp [Lang.PF.split]⟩⟩
            rw [hrow] at he
            simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf, Lang.PF.shOf_optEl]
            revert he; generalize y.get i = v; unfold Obj.optEl Lang.PF.optEl
            cases v <;> cases e <;> simp [k, Lang.PF.toEl, Lang.PF.split]
            all_goals (intro he; cases he; rfl)
          · cases h
        · rename_i h'; cases h'.symm.trans hb
    · obtain ⟨htag, w₁, w₂⟩ : (∀ i, ¬P i → tag.get i = false) ∧ ValsB.WFOn x₁ (fun i => P i ∧ tag.get i = false) ∧
          ValsB.WFOn x₂ (fun i => P i ∧ tag.get i = true) := by simpa only [ValsB.WFOn, hv, sumWFOf] using hx
      have hrow : ∀ i, ValsB.row x i = if tag.get i then .inr (ValsB.row x₂ i) else .inl (ValsB.row x₁ i) :=
        fun i => by simp only [ValsB.row, hv, sumRowOf]
      simp only [Lang.PF.unroll, hv, bind] at h
      rw [Except.bind_eq_ok'] at h; obtain ⟨⟨r₁, c₁⟩, h₁, h⟩ := h
      rw [Except.bind_eq_ok'] at h; obtain ⟨⟨r₂, c₂⟩, h₂, h⟩ := h
      obtain ⟨v₁, k₁, u₁, s₁⟩ := Lang.PF.unroll_spec F f x₁ _ nofun w₁ r₁ c₁ h₁
      obtain ⟨v₂, k₂, u₂, s₂⟩ := Lang.PF.unroll_spec F g x₂ _ nofun w₂ r₂ c₂ h₂
      have kc : ∀ c ∈ c₁ ++ c₂, Vals.WF c ∧ ∀ i, DepthCell F.Sh.2 ((ValsB.row c i).map fun p =>
          (p.1.toInt, Lang.PF.shOf F p.2)) := fun c hc => (List.mem_append.1 hc).elim (k₁ c) (k₂ c)
      have uc : ∀ i, ¬P i → ∀ c ∈ c₁ ++ c₂, ValsB.row c i = [] := fun i hp c hc =>
        (List.mem_append.1 hc).elim (u₁ i (hp ·.1) c) (u₂ i (hp ·.1) c)
      -- `e`'s summand: its root shape row and its cells; the other summand's cells are empty at this row
      have cl : ∀ i, P i → ∀ e : (Lang.PF.sum f g hfg).El (Obj.fix F).El, Lang.PF.toEl _ e = ValsB.row x i →
          (if tag.get i then .inr (Lang.PF.shOf g (ValsB.row r₂ i)) else .inl (Lang.PF.shOf f (ValsB.row r₁ i)) :
            Sum f.Sh.1 g.Sh.1) = ((Lang.PF.sum f g hfg).split e).1 ∧
          ((c₁ ++ c₂).map fun c => List.map (fun p => Lang.PF.shOf F p.2) (ValsB.row c i)).flatten =
            (((Lang.PF.sum f g hfg).split e).2.map (·.1)).flatten := by
        intro i hp e he
        rw [hrow] at he
        cases ht : tag.get i <;> cases e <;> simp only [ht, Lang.PF.toEl, Bool.false_eq_true, ite_false, ite_true,
          reduceCtorEq] at he ⊢
        · obtain ⟨e₁, e₂⟩ := s₁ i ⟨hp, ht⟩ _ (Sum.inl.inj he)
          simp only [Lang.PF.split, e₁, List.map_append, List.flatten_append, e₂,
            flatten_rows_nil _ c₂ i (u₂ i fun h => by simp_all), List.append_nil, and_self]
        · obtain ⟨e₁, e₂⟩ := s₂ i ⟨hp, ht⟩ _ (Sum.inr.inj he)
          simp only [Lang.PF.split, e₁, List.map_append, List.flatten_append, e₂,
            flatten_rows_nil _ c₁ i (u₁ i fun h => by simp_all), List.nil_append, and_self]
      split at h
      · rename_i h'
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, kc, uc, fun i hp e he => ?_⟩
        · simp only [ValsB.WFOn, ValsB.view_ofGen, sumWFOf]; exact ⟨htag, v₁, v₂⟩
        · obtain ⟨e₁, e₂⟩ := cl i hp e he
          refine ⟨?_, e₂⟩; rw [← e₁]
          simp only [ValsB.row, ValsB.view_ofGen, sumRowOf]; split <;> rfl
      · -- a band `1 + t` at `G(1)` only: `f` is `X`, `g` the constant `t`, whose column is the band
        rename_i t h'
        obtain ⟨hf, hg⟩ := Obj.band_some h'
        cases g <;> simp only [Lang.PF.app, reduceCtorEq] at hg
        subst hg
        cases f <;> simp only [Lang.PF.app, reduceCtorEq] at hf
        all_goals (try subst hf)
        all_goals (try cases h'.symm.trans hb)
        simp only [Lang.PF.unroll, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h₂
        obtain ⟨rfl, rfl⟩ := h₂
        simp only [ValsB.asOpt, Lang.PF.app, dite_true] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have hg : t ≠ .general := by rintro rfl; simp [Obj.band, QAtomicType.width, Lang.PF.app] at h'
        -- the band is null exactly where the tag names `X`
        have hn : ∀ i, ¬(P i ∧ tag.get i = true) → Opt.get x₂ i = Option.none := fun i hp =>
          ((w₂ i).2 hp).trans (Opt.filler_ne hg)
        refine ⟨?_, kc, uc, fun i hp e he => ?_⟩
        · simp only [ValsB.WFOn, ValsB.view_ofOpt, sumWFOf]
          exact fun i hp => hn i fun h => hp h.1
        · obtain ⟨e₁, e₂⟩ := cl i hp e he
          refine ⟨?_, e₂⟩; rw [← e₁]
          simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf, Lang.PF.shOf_optEl]
          cases ht : tag.get i
          · rw [hn i fun h => by simp_all]; unfold Lang.PF.optEl; simp [k, Lang.PF.shOf]
          · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ((w₂ i).1 ⟨hp, ht⟩)
            simp only [ColB.get, hw]; unfold Lang.PF.optEl; simp [k, Lang.PF.shOf]

/-- **`Vals.cat` stays below its bound**: `n` cells over the right side's payload below `2^63` (its guard). -/
theorem Vals.cat_bound {B : Obj} {n : USize} {X Y Z : Vals (.arr B) n} (h : Vals.cat X Y = .ok Z) :
    n.toNat * Y.1.toNat + n.toNat + Y.1.toNat < 2 ^ 63 := by
  obtain ⟨m₁, lo₁, up₁, f₁⟩ := X
  obtain ⟨m₂, lo₂, up₂, f₂⟩ := Y
  simp only [Vals.cat] at h
  split at h; · cases h
  rename_i hb; dsimp only; rw [Nat.mul_add] at hb; omega

/-- **`Vals.cat` folded over `cs`** keeps `Vals.WF` and `Vals.Dense`, joins each row's cells in order, and each cell
is below `Vals.cat`'s bound. -/
theorem Vals.cat_foldlM {B : Obj} {n : USize} : (cs : List (Vals (.arr B) n)) → (Z₀ Z : Vals (.arr B) n) →
    cs.foldlM Vals.cat Z₀ = .ok Z → Vals.WF Z₀ → Vals.Dense Z₀ → (∀ c ∈ cs, Vals.WF c) →
    Vals.WF Z ∧ (∀ i, ValsB.row Z i = ValsB.row Z₀ i ++ (cs.map (ValsB.row · i)).flatten) ∧ Vals.Dense Z ∧
      ∀ c ∈ cs, n.toNat * c.1.toNat + n.toNat + c.1.toNat < 2 ^ 63
  | [], Z₀, Z, h, w, d, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp [w, d]
  | c :: cs, Z₀, Z, h, w, d, wc => by
    rw [List.foldlM_cons] at h; simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨Z₁, h₁, h⟩ := h
    have wc₀ := wc c List.mem_cons_self
    obtain ⟨wZ, rZ, dZ, bZ⟩ := Vals.cat_foldlM cs Z₁ Z h (Vals.cat_wf h₁ w wc₀) (Vals.cat_row h₁ w wc₀).2.2
      fun c hc => wc c (List.mem_cons_of_mem _ hc)
    exact ⟨wZ, fun i => by rw [rZ, (Vals.cat_row h₁ w wc₀).2.1]; simp, dZ,
      fun c' hc' => (List.mem_cons.1 hc').elim (fun e => e ▸ Vals.cat_bound h₁) (bZ c')⟩


/-- **`alphaDepth`** over well-formed cells `cs` below `Vals.cat`'s bound: row `i` the root depth `z[i]`, then each
cell's depths less the cell's first plus one, laid out densely. -/
theorem alphaDepth_spec {B : Obj} {n : USize} {z : Arr .i64 n} {cs : List (Vals (.arr (.prod .long B)) n)}
    {D : Vals (.arr .long) n} (h : alphaDepth z cs = .ok D) (hn : n.toNat < 2 ^ 63)
    (hc : ∀ c ∈ cs, Vals.WF c ∧ n.toNat * c.1.toNat + n.toNat + c.1.toNat < 2 ^ 63) :
    Vals.WF D ∧ Vals.Dense D ∧ ∀ i, ValsB.row D i = z.get i ::
      (cs.map fun c => List.map (fun p => p.1 - (List.map (·.1) (ValsB.row c i)).headD 0 + 1) (ValsB.row c i)).flatten := by
  simp only [alphaDepth, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z₀, h₀, h⟩ := h
  have r₀ := Vals.tau_row h₀ hn
  suffices key : Vals.WF Z₀ → Vals.Dense Z₀ → Vals.WF D ∧ Vals.Dense D ∧ ∀ i, ValsB.row D i = ValsB.row Z₀ i ++
      (cs.map fun c => List.map (fun p => p.1 - (List.map (·.1) (ValsB.row c i)).headD 0 + 1) (ValsB.row c i)).flatten by
    obtain ⟨w, dD, rD⟩ := key (Vals.tau_wf h₀ hn trivial) (Vals.tau_dense h₀ hn)
    exact ⟨w, dD, fun i => by rw [rD, r₀]; rfl⟩
  clear h₀ r₀
  induction cs generalizing Z₀ with
  | nil =>
    intro w d; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp [w, d]
  | cons c cs ih =>
    intro wZ dZ
    rw [List.foldlM_cons] at h; simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨Z₁, h₁, h⟩ := h
    obtain ⟨wc, hb⟩ := hc c List.mem_cons_self
    obtain ⟨m, lo, hi, d, fs⟩ := c
    dsimp only at hb h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨w, hw, h₁⟩ := h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨⟨T, G, u⟩, hex, h₁⟩ := h₁; try dsimp only at h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨sg, hsg, h₁⟩ := h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨ix, hix, h₁⟩ := h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨ga, hga, h₁⟩ := h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨gb, hgb, h₁⟩ := h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨e, he, h₁⟩ := h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨p, hp, h₁⟩ := h₁
    rw [Except.bind_eq_ok'] at h₁; obtain ⟨Y, hY, h₁⟩ := h₁
    have hb' : ¬2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat := by omega
    have hse : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧
        (hi.get i).toInt ≤ (m.toNat : Int) := fun i => wc.2.2.1 i trivial
    obtain ⟨SN, EN, hse', hb1, hrow⟩ := cellSpan_spec (B := .prod .long B) hse (by omega) (d, fs)
    -- payload row `t` of group `i` is `d[ix[t]] - d[lo[i]] + 1`
    have hpay : ∀ t : Fin T.toNat, ∃ j : Fin m.toNat, ((Enc.raw .i64 T ix)[t.1]?.getD 0).toNat = j.1 ∧
        ∀ i : Fin n.toNat, ((Enc.raw .i64 T G)[t.1]?.getD 0).toNat = i.1 →
          ValsB.row (o := false) (A := .long) p t = ValsB.row d j - ((Enc.raw .i64 m d.enc)[SN i.1]?.getD 0).toInt64 + 1 := fun t => by
      obtain ⟨hjm, ea⟩ := kgather_word hga d.plain t.1 t.2
      obtain ⟨-, es⟩ := kgather_word hsg lo.plain t.1 t.2
      obtain ⟨-, eb⟩ := kgather_word hgb d.plain t.1 t.2
      refine ⟨⟨_, hjm⟩, rfl, fun i hi => ?_⟩
      obtain ⟨x, y, v, w', hx, hy, hv, hw', hE⟩ := (colMap_chain he).2.2.2 t.1 t.2
      simp [chain, Op.eval, pure, Except.pure] at hx hy hv hw'
      rw [hi, (hse' i.1 i.2).1] at es
      rw [es, toNat_toUInt64 (by have := hb1 i.1; omega)] at eb
      simp only [bind, Except.bind, Except.ok.injEq] at hw'; subst hw' hx hy hv
      rw [ea, eb] at hE
      simp only [ValsB.row, ColB.get, Arr.get_i64, Arr.of_enc hp, hE]
      apply Int64.toBitVec_inj.1; simp <;> ac_rfl
    have hrY : ∀ i, ValsB.row Y i = (ValsB.row (o := false) (A := .arr (.prod .long B)) ⟨m, lo, hi, (d, fs)⟩ i).map
        fun q => q.1 - ((ValsB.row (o := false) (A := .arr (.prod .long B)) ⟨m, lo, hi, (d, fs)⟩ i).map
          (·.1)).headD 0 + 1 := fun i => by
      have e1 : ValsB.row (o := false) (A := .arr .long) ⟨m, lo, hi, d⟩ i =
          (ValsB.row (o := false) (A := .arr (.prod .long B)) ⟨m, lo, hi, (d, fs)⟩ i).map (·.1) := by
        simp only [ValsB.row, sliceRows_map]
      rw [Vals.cells_expand_row (f := d) (g := fun i x => x - ((Enc.raw .i64 m d.enc)[SN i.1]?.getD 0).toInt64 + 1)
        hb' hse hw hex hsg hix hpay hY i, e1, List.map_map, hrow i]
      rcases Nat.eq_zero_or_pos (EN i.1 - SN i.1) with h0 | h0
      · simp [h0]
      · have hS : SN i.1 < m.toNat := by have := hb1 i.1; omega
        obtain ⟨k, hk⟩ : ∃ k, EN i.1 - SN i.1 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
        have hh : (((List.range' (SN i.1) (EN i.1 - SN i.1)).map fun k => if h : k < m.toNat then
            ValsB.row (o := false) (A := .prod .long B) (d, fs) ⟨k, h⟩ else (Obj.prod .long B).dflt).map
              (·.1)).headD 0 = ((Enc.raw .i64 m d.enc)[SN i.1]?.getD 0).toInt64 := by
          rw [hk, List.range'_succ]
          simp only [List.map_cons, List.headD_cons, dif_pos hS]
          simp [ValsB.row, ColB.get, Arr.get_i64]
        rw [hh]; rfl
    have wY : Vals.WF Y := Vals.cells_dense_wf hb' hse hw hex hY trivial
    obtain ⟨-, rC, dC⟩ := Vals.cat_row h₁ wZ wY
    obtain ⟨wD, dD, rD⟩ := ih Z₁ h (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) (Vals.cat_wf h₁ wZ wY) dC
    refine ⟨wD, dD, fun i => ?_⟩
    rw [rD, rC, hrY i]; simp only [List.map_cons, List.flatten_cons, List.append_assoc]

theorem dropZ_append {T : List Nat} (S : List Nat) (h : 0 < T.sum) :
    (T ++ S).dropWhile (· == 0) = T.dropWhile (· == 0) ++ S := by
  induction T with
  | nil => simp at h
  | cons t T ih =>
    by_cases ht : t = 0
    · subst ht; simpa [List.dropWhile_cons] using ih (by simpa using h)
    · simp [ht]
/-- `treeNeed` of the rows `l` read through `f`: `treeNeed` of `l` under `ar ∘ f`. -/
theorem treeNeed_map {α β : Type} (ar : β → Nat) (f : α → β) :
    ∀ (k : Nat) (l : List α), treeNeed ar k (l.map f) = treeNeed (ar ∘ f) k l
  | _, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, a :: l => by simp only [List.map_cons, treeNeed]; exact treeNeed_map ar f _ l

/-- `depthRows` of a cell's own `(depth, shape)` rows `l`, read from `j` where `ds` holds `l`'s depths: each row its
depth less `base` and its arity. -/
theorem depthRows_eq {S : Type} (ar : S → Nat) (ds : Array Int) (base : Int) :
    ∀ (l : List (Int × S)) (j : Nat), (∀ k (h : k < l.length), ds[j + k]?.getD 0 = l[k].1) →
      depthRows ar ds base (l.map (·.2)) j = l.map fun p => ((p.1 - base).toNat, ar p.2)
  | [], _, _ => rfl
  | p :: l, j, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have ih := depthRows_eq ar ds base l (j + 1) fun k hk => by
      have := h (k + 1) (by simp; omega); rwa [show j + (k + 1) = j + 1 + k by omega] at this
    simp only [depthRows, List.map_cons, List.zipIdx_cons] at ih ⊢
    rw [h0, ih]

/-- **`depthBadAt` passes where `depthRun` does** on the rows it reads, each depth `ds - base` nonnegative
(`depthBadAt_none`'s converse). -/
theorem depthBadAt_of_run {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (base : Int) :
    ∀ fuel j st st', (∀ i, j ≤ i → i < j + fuel → i < rs.size → 0 ≤ (ds[i]?.getD 0) - base) →
      depthRun st (depthRows ar ds base ((rs.toList.drop j).take fuel) j) = some st' →
      depthBadAt ar rs ds base fuel j st = none
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, j, st, st', hn, h => by
    by_cases hj : j < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using hj)] at h
      simp only [depthRows, List.take_succ_cons, List.zipIdx_cons, List.map_cons, depthRun, depthStep,
        Array.getElem_toList] at h
      split at h
      · rename_i he
        simp only [Option.bind_some] at h
        have h0 := hn j (Nat.le_refl _) (by omega) hj
        simp only [depthBadAt, dif_pos hj]
        rw [if_pos (by simp only [beq_iff_eq]; omega)]
        exact depthBadAt_of_run ar rs ds base fuel (j + 1) _ st' (fun i h1 h2 h3 => hn i (by omega) (by omega) h3) h
      · simp at h
    · simp [depthBadAt, dif_neg hj]

/-- Levels that owe nothing close away: below them the scan reads only `S`. -/
theorem dropZ_zeros : ∀ (T S : List Nat), T.sum = 0 → (T ++ S).dropWhile (· == 0) = S.dropWhile (· == 0)
  | [], _, _ => rfl
  | v :: T, S, h => by
    rw [List.sum_cons] at h
    obtain rfl : v = 0 := by omega
    simpa [List.dropWhile_cons] using dropZ_zeros T S (by omega)

/-- **A forest one level deeper**: rows that run from `st` to `st'` run, each one level deeper, from `st ++ [c]` to
`st' ++ [c']`, where the level `c` owes a tree for each one the rows start at the bottom (`treeNeed` never at `0`). -/
theorem depthRun_deeper : ∀ (xs : List (Nat × Nat)) (st st' : List Nat) (c : Nat),
    depthRun st xs = some st' → treeNeed Prod.snd (st.sum + c) xs ≠ none →
    ∃ c', depthRun (st ++ [c]) (xs.map fun x => (x.1 + 1, x.2)) = some (st' ++ [c'])
  | [], st, st', c, h, _ => by
    simp only [depthRun, Option.some.injEq] at h; subst h; exact ⟨c, by simp [depthRun]⟩
  | x :: xs, st, st', c, h, hn => by
    obtain ⟨k, hk⟩ : ∃ k, st.sum + c = k + 1 := by
      cases e : st.sum + c with
      | zero => rw [e] at hn; simp [treeNeed] at hn
      | succ k => exact ⟨k, rfl⟩
    rw [hk] at hn; simp only [treeNeed] at hn
    simp only [depthRun, depthStep] at h
    simp only [List.map_cons, depthRun, depthStep]
    split at h
    · rename_i hd
      simp only [Option.bind_some] at h
      by_cases h0 : st.sum = 0
      · have e1 : st.dropWhile (· == 0) = [] := by simpa using dropZ_zeros st [] h0
        have e2 : (st ++ [c]).dropWhile (· == 0) = [c] := by
          rw [dropZ_zeros st [c] h0]; simp only [List.dropWhile_cons, List.dropWhile_nil]
          rw [if_neg (by simp only [beq_iff_eq]; omega)]
        rw [e1] at hd h; rw [e2, if_pos (by simp at hd ⊢; omega), Option.bind_some]
        obtain ⟨c', hc'⟩ := depthRun_deeper xs [x.2] st' (c - 1) h (by
          rw [show [x.2].sum + (c - 1) = k + x.2 by simp; omega]; exact hn)
        exact ⟨c', by simpa using hc'⟩
      · have e2 := dropZ_append [c] (T := st) (by omega)
        have hsum := dropZ_sum st
        have hne := dropZ_head st
        rcases e : st.dropWhile (· == 0) with _ | ⟨t, r⟩
        · rw [e] at hsum; simp at hsum; omega
        · have ht := hne t r e
          rw [e] at hd h e2 hsum
          rw [e2, if_pos (by simp at hd ⊢; omega), Option.bind_some]
          obtain ⟨c', hc'⟩ := depthRun_deeper xs (x.2 :: (t - 1) :: r) st' c h (by
            rw [show (x.2 :: (t - 1) :: r).sum + c = k + x.2 by simp at hsum ⊢; omega]; exact hn)
          exact ⟨c', by simpa using hc'⟩
    · simp at h

/-- A `DepthCell`'s depths, less its first, are naturals: row `i` at most `i`. -/
theorem DepthCell.depth {S : Type} {ar : S → Nat} {l : List (Int × S)} (h : DepthCell ar l) (i : Nat)
    (hi : i < l.length) : ∃ D : Nat, l[i].1 - (l.map (·.1)).headD 0 = D ∧ D ≤ i := by
  obtain ⟨D, hD, hD2⟩ := depthBadAt_nonneg ar _ _ _ _ 0 [] h.2 i (Nat.zero_le _) (by omega) (by simpa using hi)
  exact ⟨D, by simpa [hi] using hD, by simpa using hD2⟩

/-- A `DepthCell`'s `(depth − first depth, arity)` rows are a `DepthForest`. -/
theorem DepthCell.forest {S : Type} {ar : S → Nat} {l : List (Int × S)} (h : DepthCell ar l) :
    DepthForest (l.map fun p => ((p.1 - (l.map (·.1)).headD 0).toNat, ar p.2)) := by
  rcases h.1 with rfl | ht
  · exact ⟨[], rfl, rfl⟩
  have e : ((l.map (·.2)).toArray.toList.drop 0).take l.length = l.map (·.2) := by simp; exact List.take_of_length_le (by simp)
  have hf := DepthForest.of_cell (by rw [e]; exact ht) h.2
  rwa [e, depthRows_eq ar _ _ l 0 fun k hk => by simp [hk]] at hf

/-- **A root over its subtree cells is one `DepthCell`**: the root `s` at depth `0` owing `ar s` trees, which the
cells `ls` (each a `DepthCell`) are in turn, each read one level deeper than its own first depth. -/
theorem DepthCell.root {S : Type} (ar : S → Nat) (s : S) (ls : List (List (Int × S)))
    (hc : ∀ l ∈ ls, DepthCell ar l) (ht : treeNeed ar (ar s) (ls.map (·.map (·.2))).flatten = some 0) :
    DepthCell ar ((0, s) :: (ls.map fun l => l.map fun p => (p.1 - (l.map (·.1)).headD 0 + 1, p.2)).flatten) := by
  generalize hW : (0, s) :: (ls.map fun l => l.map fun p => (p.1 - (l.map (·.1)).headD 0 + 1, p.2)).flatten = W
  have hpos : ∀ l ∈ ls, ∀ p ∈ l, 0 ≤ p.1 - (l.map (·.1)).headD 0 := fun l hl p hp => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨D, hD, -⟩ := (hc l hl).depth i hi; omega
  have hWpos : ∀ p ∈ W, 0 ≤ p.1 := by
    subst hW; intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Int.le_refl 0
    · obtain ⟨_, hl', hq⟩ := List.mem_flatten.1 hp
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      obtain ⟨q, hq2, rfl⟩ := List.mem_map.1 hq
      have := hpos l hl q hq2; dsimp only; omega
  let ys := (ls.map fun l => l.map fun p => ((p.1 - (l.map (·.1)).headD 0).toNat, ar p.2)).flatten
  have hrows : W.map (fun p => ((p.1 - 0).toNat, ar p.2)) = (0, ar s) :: ys.map fun x => (x.1 + 1, x.2) := by
    subst hW
    simp only [ys, List.map_cons, List.map_flatten, List.map_map, Int.sub_zero, Int.toNat_zero, List.cons.injEq,
      true_and]
    congr 1; apply List.map_congr_left; intro l hl
    simp only [Function.comp_apply, List.map_map]
    apply List.map_congr_left; intro p hp
    have := hpos l hl p hp
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega
  have hf : DepthForest ys := DepthForest.flatten _ fun c hc' => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc'; exact (hc l hl).forest
  obtain ⟨st', hr, -⟩ := hf
  have hys : ys.map Prod.snd = ((ls.map (·.map (·.2))).flatten).map ar := by
    simp [ys, List.map_flatten, List.map_map, Function.comp_def]
  obtain ⟨c', hc'⟩ := depthRun_deeper ys [] st' (ar s) hr (by
    have := treeNeed_map id Prod.snd (ar s) ys
    rw [Function.id_comp] at this
    rw [List.sum_nil, Nat.zero_add, ← this, hys, treeNeed_map, Function.id_comp, ht]; simp)
  have hW0 : (W.map (·.1)).headD 0 = 0 := by subst hW; rfl
  refine ⟨.inr ?_, ?_⟩
  · subst hW
    simp only [TreeOK, List.map_cons, treeNeed, Nat.zero_add, List.map_flatten, List.map_map, Function.comp_def]
    simpa [Function.comp_def] using ht
  · rw [hW0]
    have e : ((W.map (·.2)).toArray.toList.drop 0).take W.length = W.map (·.2) := by simp; exact List.take_of_length_le (by simp)
    refine depthBadAt_of_run ar _ _ 0 W.length 0 [] (st' ++ [c']) (fun i _ h2 h3 => ?_) ?_
    · have hi : i < W.length := by simpa using h3
      simpa [hi] using hWpos _ (List.getElem_mem hi)
    · rw [e, depthRows_eq ar _ 0 W 0 fun k hk => by simp [hk], hrows]
      simpa [depthRun, depthStep] using hc'

/-- **`Vals.alpha` is `α` row by row**: a well-formed side whose row `i` is the tree `α(e)` of the `e` that `X[i]`
stands for. -/
theorem Vals.alpha_spec {F : Lang.PF Obj true} {n : USize} {X : Vals (F.app fun _ => .fix F) n}
    {Z : Vals (.fix F) n} (h : Vals.alpha X = .ok Z) (hX : Vals.WF X) :
    Vals.WF Z ∧ ∀ i (e : F.El (Obj.fix F).El), F.toEl e = ValsB.row X i → ValsB.row Z i = F.alpha e := by
  simp only [Vals.alpha] at h
  split at h; · cases h
  rename_i hn; have hn : n.toNat < 2 ^ 63 := by omega
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨r, cs⟩, hu, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cz, hcz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z₀, h₀, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨m, lo, hi, d', g⟩, hf, h⟩ := h
  -- the depths (`alphaDepth`): laid out as the shapes are (`Vals.Dense`), each row the root's `0` and the cells' depths
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨m', loD, hiD, d⟩, hD, h⟩ := h
  obtain rfl : m = m' := by
    split at h
    · exact (by assumption : m' = m).symm
    · cases h
  rw [dif_pos rfl] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨wr, kc, -, s⟩ := Lang.PF.unroll_spec F F X (fun _ => True) (fun _ _ => trivial) hX r cs hu
  obtain ⟨⟨-, -, hb, wg⟩, rZ, dZ, bc⟩ := Vals.cat_foldlM cs Z₀ _ hf (Vals.tau_wf h₀ hn ⟨trivial, wr⟩)
    (Vals.tau_dense h₀ hn) fun c hc => (kc c hc).1
  obtain ⟨-, dD, rD⟩ := alphaDepth_spec hD hn fun c hc => ⟨(kc c hc).1, bc c hc⟩
  -- the owned slice of row `i` read as shape rows: the root's shape row, then its cells'
  have hS : ∀ i, sliceRows lo hi i (Lang.PF.row (Lang.PF.ofV g)) = Lang.PF.shOf F (ValsB.row r i) ::
      (cs.map fun (c : Vals (.arr (.prod .long (F.app fun _ => .one))) n) =>
        List.map (fun p => Lang.PF.shOf F p.2) (ValsB.row c i)).flatten := fun i => by
    have hz : List.map (fun p => Lang.PF.shOf F p.2)
        (ValsB.row (o := false) (A := .arr (.prod .long (F.app fun _ => .one))) ⟨m, lo, hi, (d', g)⟩ i) =
        sliceRows lo hi i (Lang.PF.row (Lang.PF.ofV g)) := by
      simp only [ValsB.row, sliceRows_map]; congr 1; funext j; exact (Lang.PF.ofV_row g j).symm
    rw [← hz, rZ i, Vals.tau_row h₀ hn]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatten, List.map_map, Function.comp_def,
      List.singleton_append]
    rfl
  -- read through `e`, it is `α(e)`'s preorder
  have hl : ∀ i e, F.toEl e = ValsB.row X i → sliceRows lo hi i (Lang.PF.row (Lang.PF.ofV g)) = (F.alpha e).1 := by
    intro i e he
    obtain ⟨e₁, e₂⟩ := s i trivial e he
    rw [hS i, e₂]; simp only [ValsB.row, e₁, Lang.PF.alpha, List.singleton_append]
  refine ⟨⟨trivial, trivial, hb, Lang.PF.ofV_wf g _ wg.2, fun i _ => ?_, fun i _ => ?_⟩, fun i e he => ?_⟩
  · obtain ⟨e, he⟩ := F.toEl_surj (ValsB.row X i)
    rw [hl i e he]; exact (F.alpha e).2
  · obtain ⟨e, he⟩ := F.toEl_surj (ValsB.row X i)
    rw [Lang.PF.rowsImpl_eq,
      depthBadAt_cell F.Sh.2 (Lang.PF.row (Lang.PF.ofV g)) (fun j => (Arr.get d j).toInt) lo hi i]
    -- row `i`'s cells as `(depth, shape)` rows: under the root at depth `0` they are one `DepthCell` `W`
    let ls := cs.map fun (c : Vals (.arr (.prod .long (F.app fun _ => .one))) n) =>
      List.map (fun p => (p.1.toInt, Lang.PF.shOf F p.2)) (ValsB.row c i)
    let W := ((0 : Int), Lang.PF.shOf F (ValsB.row r i)) ::
      (ls.map fun l => l.map fun p => (p.1 - (l.map (·.1)).headD 0 + 1, p.2)).flatten
    have hc : ∀ l ∈ ls, DepthCell F.Sh.2 l := fun l hl' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl'; exact (kc c hc).2 i
    have ht : treeNeed F.Sh.2 (F.Sh.2 (Lang.PF.shOf F (ValsB.row r i))) (ls.map (·.map (·.2))).flatten = some 0 := by
      have := (F.alpha e).2; rw [← hl i e he, hS i] at this
      simpa [TreeOK, treeNeed, ls, List.map_flatten, Function.comp_def] using this
    have hR : DepthCell F.Sh.2 W := DepthCell.root F.Sh.2 _ ls hc ht
    have hSW : sliceRows lo hi i (Lang.PF.row (Lang.PF.ofV g)) = W.map (·.2) := by
      rw [hS i]; simp [W, ls, List.map_flatten, Function.comp_def]
    -- the depths are laid out as the shapes are (both `Vals.Dense`, rows of equal lengths)
    obtain ⟨wZ, lZ, bZ⟩ := dZ
    obtain ⟨wD, lD, bD⟩ := dD
    have hlen : ∀ j : Fin n.toNat, wZ j.1 = wD j.1 := fun j => by
      rw [← lZ j, ← lD j, rZ j, Vals.tau_row h₀ hn, rD j]; simp [List.length_flatten, Function.comp_def]
    have hsum : ((List.range i.1).map wZ).sum = ((List.range i.1).map wD).sum := by
      congr 1; apply List.map_congr_left; intro k hk
      exact hlen ⟨k, by have := List.mem_range.1 hk; omega⟩
    have elo : (ColB.get lo i).toInt = (ColB.get loD i).toInt := by
      show (Arr.get lo i).toInt = (Arr.get loD i).toInt
      rw [Arr.get_i64, Arr.get_i64]
      exact congrArg (fun w : UInt64 => w.toInt64.toInt) (((bZ i).1.trans (by rw [hsum])).trans (bD i).1.symm)
    have ehi : (ColB.get hi i).toInt = (ColB.get hiD i).toInt := by
      show (Arr.get hi i).toInt = (Arr.get hiD i).toInt
      rw [Arr.get_i64, Arr.get_i64]
      exact congrArg (fun w : UInt64 => w.toInt64.toInt) (((bZ i).2.trans (by rw [hsum, hlen i])).trans (bD i).2.symm)
    have hz0 : (z.get i).toInt = 0 := by simp [Arr.get_i64, Arr.of_enc hz, colConst_raw hcz, i.2]
    -- `p - p₀ + 1` in `Int64` is the `Int` one: `0 ≤ p - p₀ ≤ i < c.m` and `c.m + 1 < 2^63` (`Vals.cat`'s bound)
    have i64 : ∀ a b : Int64, 0 ≤ a.toInt - b.toInt → a.toInt - b.toInt + 1 < 2 ^ 63 →
        (a - b + 1).toInt = a.toInt - b.toInt + 1 := fun a b h0 h1 => by
      have e1 : (a.toInt - b.toInt).bmod (2 ^ 64) = a.toInt - b.toInt := Int.bmod_eq_of_le (by omega) (by omega)
      rw [Int64.toInt_add, Int64.toInt_sub, Int64.toInt_one, e1]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hDW : (sliceRows lo hi i fun j => (Arr.get d j).toInt) = W.map (·.1) := by
      rw [sliceRows_congr _ elo ehi, ← sliceRows_map loD hiD i (Arr.get d) Int64.toInt,
        show sliceRows loD hiD i (Arr.get d) = ValsB.row (o := false) (A := .arr .long) ⟨m, loD, hiD, d⟩ i from rfl,
        rD i]
      simp only [W, ls, List.map_cons, hz0, List.map_flatten, List.map_map, List.cons.injEq, true_and]
      congr 1; apply List.map_congr_left; intro c hc'
      simp only [Function.comp_def, List.map_map]
      apply List.map_congr_left; intro p hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨D, hD, hDk⟩ := ((kc c hc').2 i).depth k (by simpa using hk)
      rw [List.getElem_map] at hD; dsimp only at hD
      have hm : (ValsB.row c i).length ≤ c.1.toNat := by
        obtain ⟨mc, loc, hic, fc⟩ := c; simp only [ValsB.row]; rw [sliceRows_eq]; simp; omega
      have hb := bc c hc'
      have hn1 : 1 ≤ n.toNat := by have := i.2; omega
      generalize ValsB.row c i = L at hk hD hm ⊢
      cases L with
      | nil => simp at hk
      | cons q L =>
        simp only [List.map_cons, List.headD_cons, List.getElem_map] at hD ⊢
        exact i64 _ _ (by omega) (by omega)
    rw [hSW, hDW, List.length_map]; exact hR.2
  · simp only [ValsB.row, Obj.treeOf]
    rw [dif_pos (by rw [hl i e he]; exact (F.alpha e).2)]
    exact Subtype.ext (hl i e he)

/-- **`Tab.alpha X` denotes `X ≫ α`**: the rows of `X`, each to its tree (`Lang.PF.alphaDen`). -/
theorem Tab.alpha_holds {F : Lang.PF Obj true} {n : USize} {X : Vals (F.app fun _ => .fix F) n}
    {T : Tab (F.app fun _ => .fix F) (.fix F)} (h : Tab.alpha X = .ok T) (hX : Vals.WF X)
    (x : (F.app fun _ => Obj.fix F).El) (t : (Obj.fix F).El) :
    T.Holds x t ↔ (∃ i, ValsB.row X i = x) ∧ F.alphaDen x t := by
  simp only [Tab.alpha, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z, hZ, h⟩ := h
  obtain ⟨wZ, rZ⟩ := Vals.alpha_spec hZ hX
  rw [Tab.canon_holds h ⟨hX, wZ⟩]
  simp only [Tab.Holds, Lang.PF.alphaDen, Core.Rel.comp, Core.Rel.recip, Core.Rel.graph]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨e, he⟩ := F.toEl_surj (ValsB.row X i)
    exact ⟨⟨i, rfl⟩, e, he.symm, rZ i e he⟩
  · rintro ⟨⟨i, rfl⟩, e, he, rfl⟩
    exact ⟨i, rfl, rZ i e he.symm⟩

/-- **`Tab.alpha` keeps `Tab.WF`** (`Vals.alpha_spec`, `Tab.canon_wf`). -/
theorem Tab.alpha_wf {F : Lang.PF Obj true} {n : USize} {X : Vals (F.app fun _ => .fix F) n}
    {T : Tab (F.app fun _ => .fix F) (.fix F)} (h : Tab.alpha X = .ok T) (hX : Vals.WF X) : Tab.WF T := by
  simp only [Tab.alpha, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Z, hZ, h⟩ := h
  exact Tab.canon_wf h ⟨hX, (Vals.alpha_spec hZ hX).1⟩

/-- The column `ix` names the rows `Q`: row `i`'s word is `i` on `Q` and `n` off `Q` (`Arr.ownIx`). -/
def IxOn {n : USize} (ix : Arr .i64 n) (Q : Fin n.toNat → Prop) : Prop :=
  ∀ i : Fin n.toNat, (Q i → ((Enc.raw .i64 n ix.enc)[i.1]?.getD 0).toNat = i.1) ∧
    (¬Q i → ((Enc.raw .i64 n ix.enc)[i.1]?.getD 0).toNat = n.toNat)

/-- **`Arr.ownIx s tag`** narrows the rows `ix` names to those whose tag is `s`. -/
theorem Arr.ownIx_spec {n : USize} {s : Bool} {tag : Arr .u1 n} {ix ix' : Arr .i64 n} {Q : Fin n.toNat → Prop}
    (h : Arr.ownIx s tag ix = .ok ix') (hn : n.toNat < 2 ^ 63) (hix : IxOn ix Q) :
    IxOn ix' fun i => Q i ∧ tag.get i = s := by
  simp only [Arr.ownIx, bind, Except.bind] at h
  split at h; · cases h
  rename_i k hk
  intro i
  have hi := i.2
  obtain ⟨w, hw, hkw⟩ := colMap_first_chain (colArr_ok hk) i.1 i.2
  obtain ⟨v, hv, hov⟩ := (colMap_get (colArr_ok h) (hF := .inr (nulFree₂ ix.plain k.plain))).2 i.1 i.2
  simp only [if_neg (by decide : QAtomicType.i64 ≠ .u1)] at hkw hov
  rw [Tab.Arr.u1_mask] at hw
  -- the word of `k`: `n` where the tag is not `s`, else `0`
  have ek : ((Enc.raw .i64 n k.enc)[i.1]?.getD 0).toNat = if tag.get i = s then 0 else n.toNat := by
    rw [hkw, Option.getD_some]
    cases ht : tag.get i <;> cases s <;>
      simp [ht, chain, Op.eval, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure] at hw <;>
      subst hw <;> simp
  have ex := hix i
  have ha : ((Enc.raw .i64 n ix.enc)[i.1]?.getD 0).toNat ≤ n.toNat := by
    by_cases hq : Q i
    · have := ex.1 hq; omega
    · have := ex.2 hq; omega
  have hb : ((Enc.raw .i64 n k.enc)[i.1]?.getD 0).toNat ≤ n.toNat := by rw [ek]; split <;> omega
  rw [eval_max (by omega) (by omega)] at hv
  cases hv
  rw [hov, Option.getD_some]
  by_cases hq : Q i <;> by_cases ht : tag.get i = s
  · have e₁ := ex.1 hq; rw [if_pos ht] at ek
    exact ⟨fun _ => by rw [if_neg (by omega)]; exact e₁, fun h => absurd ⟨hq, ht⟩ h⟩
  · have e₁ := ex.1 hq; rw [if_neg ht] at ek
    exact ⟨fun h => absurd h.2 ht, fun _ => by rw [if_pos (by omega)]; exact ek⟩
  · have e₁ := ex.2 hq; rw [if_pos ht] at ek
    exact ⟨fun h => absurd h.1 hq, fun _ => by rw [if_neg (by omega)]; exact e₁⟩
  · have e₁ := ex.2 hq; rw [if_neg ht] at ek
    exact ⟨fun h => absurd h.1 hq, fun _ => by split <;> omega⟩

/-- **The tag of a band** (`kscan .null`, then `not`): `true` exactly at a row that is no null. -/
theorem Arr.nulTag_get {t : QAtomicType} {n : USize} {x : Opt t n} {tag : Arr .u1 n}
    (h : scanArr .null false t .u1 n Option.none [(n, x.enc)] [] [(.not, 0)] = .ok tag) (i : Fin n.toNat) :
    tag.get i = !x.isNul i := by
  unfold scanArr at h
  split at h
  · rename_i r hr
    have henc : tag.enc = r.1 := by cases h; rfl
    obtain ⟨-, hw⟩ := kscan_null_chain (by simp [kscanStream]) hr
    obtain ⟨w, hc, ho⟩ := hw i.1 i.2
    obtain ⟨a, ha, he⟩ := Arr.get_u1 tag i
    rw [henc, ho] at ha
    simp only [if_pos rfl, Option.some.injEq] at ha
    subst ha
    have hb := foRNuls_bit n x.enc i.2
    have hnul := Opt.isNul_eq_false x i
    rcases hq : (foRNuls n x.enc)[i.1]? with _ | v
    · rw [hq] at hb; cases hb
    · rw [hq] at hb
      simp only [Option.some.injEq, Option.getD_some] at hb
      simp only [hq, Option.getD_some, chain, Op.eval, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at hc
      subst hc
      by_cases hv0 : v = 0
      · subst hv0; rw [hnul.2 hq]; revert he; cases tag.get i <;> decide
      · have h1 : v = 1 := by simpa [hv0] using hb
        subst h1
        have hn : x.isNul i = true := by
          cases e : x.isNul i
          · exact absurd ((hnul.1 e).symm.trans hq) (by simp)
          · rfl
        rw [hn]; revert he; cases tag.get i <;> decide
  · cases h

/-- **`Opt.nulRow x`**: `x`'s rows, then one null row `n`. -/
theorem Opt.nulRow_get {n : USize} {x : Arr .i64 n} {y : Opt .i64 (n + 1)} (h : Opt.nulRow x = .ok y)
    (hn : n.toNat + 1 < USize.size) (j : Fin (n + 1).toNat) :
    y.get j = if hj : j.1 < n.toNat then some (x.get ⟨j.1, hj⟩) else none := by
  simp only [Opt.nulRow, bind, Except.bind] at h
  split at h; · cases h
  rename_i z hz
  have hn1 : (n + 1).toNat = n.toNat + (1 : USize).toNat := by
    rw [USize.toNat_add, Nat.mod_eq_of_lt (by simpa using hn)]
  rw [Opt.concat_get hn1 h j]
  split
  · exact Opt.get_ofArr x _
  · exact Opt.nuls_get hz _

/-- `Lang.PF.places` bounds every shape row's count of `X` places. -/
theorem Lang.PF.sh_le_places : {b : Bool} → (G : Lang.PF Obj b) → (s : G.Sh.1) → G.Sh.2 s ≤ G.places
  | _, .one, _ | _, .const _, _ | _, .X _, _ => by simp [Lang.PF.places]
  | _, .sum f g _, s => by
    cases s with
    | inl a => have := f.sh_le_places a; simp only [Lang.PF.places, Sum.elim_inl]; omega
    | inr b => have := g.sh_le_places b; simp only [Lang.PF.places, Sum.elim_inr]; omega
  | _, .prod f g _, s => by
    have := f.sh_le_places s.1; have := g.sh_le_places s.2; simp only [Lang.PF.places]; omega

/-- A non-empty slice `[lo, hi)` is its row `lo` followed by the slice `[lo + 1, hi)`. -/
theorem sliceRows_cons {α : Type} {o o' : Bool} {n m : USize} {lo hi : ColB o .i64 n} {lo' hi' : ColB o' .i64 n}
    (r : Fin m.toNat → α) (i : Fin n.toNat) (h₀ : 0 ≤ (ColB.get lo i).toInt)
    (h₁ : (ColB.get lo i).toInt < (ColB.get hi i).toInt) (h₂ : (ColB.get hi i).toInt ≤ m.toNat)
    (e₁ : (ColB.get lo' i).toInt = (ColB.get lo i).toInt + 1) (e₂ : (ColB.get hi' i).toInt = (ColB.get hi i).toInt) :
    sliceRows lo hi i r = r ⟨(ColB.get lo i).toInt.toNat, by omega⟩ :: sliceRows lo' hi' i r := by
  rw [sliceRows_eq, sliceRows_eq]
  simp only [ColB.rowsImpl_eq, Array.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some, Array.toList_ofFn, e₁, e₂]
  have hl : (ColB.get lo i).toInt.toNat < (List.ofFn r).length := by simp only [List.length_ofFn]; omega
  rw [List.drop_eq_getElem_cons hl, show (ColB.get hi i).toInt.toNat - (ColB.get lo i).toInt.toNat =
    (ColB.get hi i).toInt.toNat - ((ColB.get lo i).toInt + 1).toNat + 1 by omega, List.take_succ_cons,
    show ((ColB.get lo i).toInt + 1).toNat = (ColB.get lo i).toInt.toNat + 1 by omega]
  simp

/-- **`α°` at an `X` place of a summand**: the subtree `c[i]` at the rows `ix` names (`IxOn`), the null cell elsewhere. -/
theorem Lang.PF.rollX_spec (F : Lang.PF Obj true) {n m : USize} {lo hi : Arr .i64 n} {d : Arr .i64 m}
    {cf : Lang.PF.Cols false F m} {cl ch : Opt .i64 (n + 1)} (hcl : Opt.nulRow lo = .ok cl)
    (hch : Opt.nulRow hi = .ok ch) (hn : n.toNat + 1 < USize.size) {C : Fin n.toNat → Prop}
    (wc : ValsB.WFOn (o := false) (A := .fix F) ⟨m, lo, hi, d, cf⟩ C) (a : Nat) {ix : Arr .i64 n}
    {r : ValsB true ((Lang.PF.X a).app fun _ => .one) n} {x : ValsB true ((Lang.PF.X a).app fun _ => .fix F) n}
    (h : Lang.PF.roll F ⟨m, lo, hi, d, cf⟩ cl ch (.X a) ix r = .ok x) {P : Fin n.toNat → Prop} (hix : IxOn ix P)
    (hC : ∀ i, P i → C i) :
    ValsB.WFOn x P ∧ ∀ i, P i → ValsB.row x i = ValsB.row (o := false) (A := .fix F) ⟨m, lo, hi, d, cf⟩ i := by
  simp only [Lang.PF.roll, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gl, hgl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨gh, hgh, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  -- a gathered bound is `c`'s at an owned row, the null row `n` elsewhere
  have hg : ∀ (z : Arr .i64 n) (cz : Opt .i64 (n + 1)) (gz : Opt .i64 n), Opt.nulRow z = .ok cz →
      Opt.gather n ix.enc cz = .ok gz → ∀ i, (P i → gz.get i = some (z.get i)) ∧ (¬P i → gz.get i = Option.none) := by
    intro z cz gz hz hgz i
    have := i.2
    obtain ⟨k, hk, he⟩ := Opt.gather_row cz hgz i
    rw [he, Opt.nulRow_get hz hn k]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [(hix i).1 hp] at hk
      rw [dif_pos (by omega), Option.some.injEq]; exact congrArg z.get (Fin.ext hk.symm)
    · rw [(hix i).2 hp] at hk
      rw [dif_neg (by omega)]
  have e₁ := hg lo cl gl hcl hgl
  have e₂ := hg hi ch gh hch hgh
  obtain ⟨-, -, hb, hf, ht, hd⟩ := wc
  have own : ∀ i, P i → (ColB.get (o := true) gl i).toInt = (ColB.get (o := false) lo i).toInt ∧
      (ColB.get (o := true) gh i).toInt = (ColB.get (o := false) hi i).toInt := fun i hp => by
    simp [ColB.get, (e₁ i).1 hp, (e₂ i).1 hp]
  have ow : ∀ (gz : Opt .i64 n) (z : Arr .i64 n), (∀ i, (P i → gz.get i = some (z.get i)) ∧
      (¬P i → gz.get i = Option.none)) → ColB.OwnedOn (o := true) gz P := fun gz z e i =>
    ⟨fun hp => by rw [(e i).1 hp]; simp, fun hp => by rw [(e i).2 hp]; exact (Opt.filler_ne (by decide)).symm⟩
  refine ⟨⟨ow gl lo e₁, ow gh hi e₂, fun i hp => ?_, hf, fun i hp => ?_, fun i hp => ?_⟩, fun i hp => ?_⟩
  · rw [(own i hp).1, (own i hp).2]; exact hb i (hC i hp)
  · rw [sliceRows_congr _ (own i hp).1 (own i hp).2]; exact ht i (hC i hp)
  · have hdi := hd i (hC i hp)
    simp only [ColB.rowsImpl_eq, Array.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some] at hdi ⊢
    rw [(own i hp).1, (own i hp).2]; exact hdi
  · exact congrArg (Obj.treeOf F) (sliceRows_congr _ (own i hp).1 (own i hp).2)

/-- **`Lang.PF.roll`** on root shape rows `r` owned on `P` and positions `ix` naming `P`: a side owned on `P` whose row
`i` is the `e` of shape row `r[i]` with the subtree `c[i]` at its `X` places. `c[i]` must be a tree (`C`) only where the
shape row has an `X` place. -/
theorem Lang.PF.roll_spec (F : Lang.PF Obj true) {n m : USize} {lo hi : Arr .i64 n} {d : Arr .i64 m}
    {cf : Lang.PF.Cols false F m} {cl ch : Opt .i64 (n + 1)} (hcl : Opt.nulRow lo = .ok cl)
    (hch : Opt.nulRow hi = .ok ch) (hn : n.toNat + 1 < USize.size) (hn' : n.toNat < 2 ^ 63) {C : Fin n.toNat → Prop}
    (wc : ValsB.WFOn (o := false) (A := .fix F) ⟨m, lo, hi, d, cf⟩ C) :
    {o b : Bool} → (G : Lang.PF Obj b) → (ix : Arr .i64 n) → (r : ValsB o (G.app fun _ => .one) n) →
    (x : ValsB o (G.app fun _ => .fix F) n) → Lang.PF.roll F ⟨m, lo, hi, d, cf⟩ cl ch G ix r = .ok x →
    (P : Fin n.toNat → Prop) → (o = false → ∀ i, P i) → ValsB.WFOn r P → IxOn ix P →
    (∀ i, P i → 0 < G.Sh.2 (Lang.PF.shOf G (ValsB.row r i)) → C i) →
    ValsB.WFOn x P ∧ ∀ i, P i → ∀ e : G.El (Obj.fix F).El, (G.split e).1 = Lang.PF.shOf G (ValsB.row r i) →
      (∀ s ∈ (G.split e).2, s = ValsB.row (o := false) (A := .fix F) ⟨m, lo, hi, d, cf⟩ i) → ValsB.row x i = G.toEl e
  | _, _, .one, _, _, x, h, _, _, _, _, _ => by
    simp only [Lang.PF.roll, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨trivial, fun _ _ _ _ _ => rfl⟩
  | _, _, .const _, _, r, x, h, _, _, hr, _, _ => by
    simp only [Lang.PF.roll, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨hr, fun _ _ _ he _ => he.symm⟩
  | false, _, .X _, _, _, x, h, _, hP, _, _, hC => by
    simp only [Lang.PF.roll, pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨-, -, hb, hf, ht, hd⟩ := wc
    have hc : ∀ i, C i := fun i => hC i (hP rfl i) Nat.one_pos
    exact ⟨⟨trivial, trivial, fun i _ => hb i (hc i), hf, fun i _ => ht i (hc i), fun i _ => hd i (hc i)⟩,
      fun _ _ e _ hs => (hs e (by simp [Lang.PF.split])).symm⟩
  | true, _, .X a, _, _, x, h, _, _, _, hix, hC => by
    obtain ⟨w, s⟩ := Lang.PF.rollX_spec F hcl hch hn wc a h hix fun i hp => hC i hp Nat.one_pos
    exact ⟨w, fun i hp e _ hs => (s i hp).trans (hs e (by simp [Lang.PF.split])).symm⟩
  | _, _, .prod f g _, ix, r, x, h, P, hP, hr, hix, hC => by
    simp only [Lang.PF.roll, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨x₁, h₁, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨x₂, h₂, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨w₁, s₁⟩ := Lang.PF.roll_spec F hcl hch hn hn' wc f ix r.1 x₁ h₁ P hP hr.1 hix fun i hp h0 =>
      hC i hp (by simp only [ValsB.row, Lang.PF.shOf]; omega)
    obtain ⟨w₂, s₂⟩ := Lang.PF.roll_spec F hcl hch hn hn' wc g ix r.2 x₂ h₂ P hP hr.2 hix fun i hp h0 =>
      hC i hp (by simp only [ValsB.row, Lang.PF.shOf]; omega)
    refine ⟨⟨w₁, w₂⟩, fun i hp e he hs => ?_⟩
    obtain ⟨a, b⟩ := e
    simp only [Lang.PF.split, Lang.PF.shOf, ValsB.row, Prod.mk.injEq, List.mem_append] at he hs
    simp only [ValsB.row, Lang.PF.toEl, s₁ i hp a he.1 fun s h => hs s (.inl h),
      s₂ i hp b he.2 fun s h => hs s (.inr h)]
  | _, _, .sum f g hfg, ix, r, x, h, P, hP, hr, hix, hC => by
    -- `optEl` takes `Obj.band_some h` apart with a motive that ignores it (as `Lang.PF.optEl_inj`)
    have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
      fun _ p => by cases p; rfl
    rcases hv : ValsB.view r with @⟨t, hb, y⟩ | ⟨hb, tag, r₁, r₂⟩
    · have hw : ∀ i, ¬P i → y.get i = Option.none := by simpa only [ValsB.WFOn, hv, sumWFOf] using hr
      have hrow : ∀ i, ValsB.row r i = Obj.optEl hb (y.get i) := fun i => by simp only [ValsB.row, hv, sumRowOf]
      simp only [Lang.PF.roll, hv] at h
      obtain ⟨hf, hg⟩ := Obj.band_some hb
      cases g <;> simp only [Lang.PF.app, reduceCtorEq] at hg
      subst hg
      cases f <;> simp only [Lang.PF.app, reduceCtorEq] at hf
      all_goals (try subst hf)
      all_goals split at h
      rotate_left 4
      -- `f` is `X`: no band at `G(fix F)`; the tag is where the band holds a value, the atom's column the band
      · rename_i t' h'; simp [Obj.band, Lang.PF.app] at h'
      · rename_i h'
        have hg : t ≠ .general := by rintro rfl; simp [Obj.band, QAtomicType.width, Lang.PF.app] at hb
        simp only [bind] at h
        rw [Except.bind_eq_ok'] at h; obtain ⟨tag, htag, h⟩ := h
        simp only [ValsB.unitOf, ValsB.ofOptAt, Lang.PF.app, dite_true] at h
        rw [Except.bind_eq_ok'] at h; obtain ⟨ix₁, hix₁, h⟩ := h
        rw [Except.bind_eq_ok'] at h; obtain ⟨u, hu, h⟩ := h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        have hz : ∀ i, tag.get i = false ↔ y.get i = Option.none := fun i => by
          rw [Arr.nulTag_get htag, Opt.get_eq]; cases y.isNul i <;> simp
        obtain ⟨wu, su⟩ := Lang.PF.rollX_spec F hcl hch hn wc _ hu (Arr.ownIx_spec hix₁ hn' hix) fun i hp =>
          hC i hp.1 (by rw [hrow, Lang.PF.shOf_optEl, (hz i).1 hp.2]; unfold Lang.PF.optEl; simp [k])
        refine ⟨?_, fun i hp e he hs => ?_⟩
        · simp only [ValsB.WFOn, ValsB.view_ofGen, sumWFOf, ColB.OwnedOn]
          refine ⟨fun i hp => (hz i).2 (hw i hp), wu, fun i => ⟨fun hp hn => ?_, fun hp => ?_⟩⟩
          · have := (hz i).2 hn; rw [hp.2] at this; cases this
          · rw [Opt.filler_ne hg]
            by_cases hq : P i
            · exact (hz i).1 (Bool.eq_false_iff.2 fun ht => hp ⟨hq, ht⟩)
            · exact hw i hq
        · rw [hrow, Lang.PF.shOf_optEl] at he
          simp only [ValsB.row, ValsB.view_ofGen, sumRowOf]
          cases ht : tag.get i
          · rw [(hz i).1 ht] at he
            unfold Lang.PF.optEl at he
            cases e <;> simp [k, Lang.PF.split] at he hs ⊢
            exact congrArg Sum.inl ((su i ⟨hp, ht⟩).trans hs.symm)
          · obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 fun hn => by rw [(hz i).2 hn] at ht; cases ht
            rw [hv'] at he
            unfold Lang.PF.optEl at he
            cases e <;> simp [k, Lang.PF.split] at he ⊢
            simp [ColB.get, hv', he, Lang.PF.toEl]
      -- `f` is `1` or the constant `1`: the band at `G(fix F)` too
      all_goals first
        | (rename_i h'; cases h'.symm.trans hb; done)
        | (split at h
           · rename_i ht; cases ht
             simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
             refine ⟨by simpa only [ValsB.WFOn, ValsB.view_ofOpt, sumWFOf] using hw, fun i hp e he _ => ?_⟩
             rw [hrow, Lang.PF.shOf_optEl] at he
             simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf]
             revert he; generalize y.get i = v; unfold Obj.optEl Lang.PF.optEl
             cases v <;> cases e <;> simp [k, Lang.PF.toEl, Lang.PF.split] <;> first | rfl | (intro h; subst h; rfl)
           · cases h)
    · obtain ⟨htag, v₁, v₂⟩ : (∀ i, ¬P i → tag.get i = false) ∧ ValsB.WFOn r₁ (fun i => P i ∧ tag.get i = false) ∧
          ValsB.WFOn r₂ (fun i => P i ∧ tag.get i = true) := by simpa only [ValsB.WFOn, hv, sumWFOf] using hr
      have hrow : ∀ i, ValsB.row r i = if tag.get i then .inr (ValsB.row r₂ i) else .inl (ValsB.row r₁ i) :=
        fun i => by simp only [ValsB.row, hv, sumRowOf]
      simp only [Lang.PF.roll, hv] at h
      split at h
      · simp only [bind] at h
        rw [Except.bind_eq_ok'] at h; obtain ⟨ix₁, hix₁, h⟩ := h
        rw [Except.bind_eq_ok'] at h; obtain ⟨x₁, h₁, h⟩ := h
        rw [Except.bind_eq_ok'] at h; obtain ⟨ix₂, hix₂, h⟩ := h
        rw [Except.bind_eq_ok'] at h; obtain ⟨x₂, h₂, h⟩ := h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨w₁, s₁⟩ := Lang.PF.roll_spec F hcl hch hn hn' wc f ix₁ r₁ x₁ h₁ _ nofun v₁
          (Arr.ownIx_spec hix₁ hn' hix) fun i hp h0 => hC i hp.1 (by rw [hrow, hp.2]; simpa [Lang.PF.shOf] using h0)
        obtain ⟨w₂, s₂⟩ := Lang.PF.roll_spec F hcl hch hn hn' wc g ix₂ r₂ x₂ h₂ _ nofun v₂
          (Arr.ownIx_spec hix₂ hn' hix) fun i hp h0 => hC i hp.1 (by rw [hrow, hp.2]; simpa [Lang.PF.shOf] using h0)
        refine ⟨by simp only [ValsB.WFOn, ValsB.view_ofGen, sumWFOf]; exact ⟨htag, w₁, w₂⟩, fun i hp e he hs => ?_⟩
        rw [hrow] at he
        simp only [ValsB.row, ValsB.view_ofGen, sumRowOf]
        cases ht : tag.get i <;> cases e <;> simp only [ht, Lang.PF.split, Lang.PF.shOf, Lang.PF.toEl,
          Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at he hs ⊢
        · exact congrArg _ (s₁ i ⟨hp, ht⟩ _ he hs)
        · exact congrArg _ (s₂ i ⟨hp, ht⟩ _ he hs)
      · cases h

/-- `lo + 1` (`colArr` with the chain `add 1`) read signed, below `2^63`: no wrap. -/
theorem Arr.succ_get {n : USize} {lo lo1 : Arr .i64 n}
    (h : colArr .first n lo.enc lo.enc .i64 .i64 [] [(.add, 1)] = .ok lo1) (i : Fin n.toNat)
    (h₀ : 0 ≤ (lo.get i).toInt) (h₁ : (lo.get i).toInt + 1 < 2 ^ 63) : (lo1.get i).toInt = (lo.get i).toInt + 1 := by
  obtain ⟨w, hw, hkw⟩ := colMap_first_chain (colArr_ok h) i.1 i.2
  simp only [if_neg (by decide : QAtomicType.i64 ≠ .u1)] at hkw
  simp only [chain, Op.eval, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hw
  rw [Arr.get_i64 lo] at h₀ h₁ ⊢
  rw [Arr.get_i64 lo1, hkw, Option.getD_some, ← hw]
  obtain ⟨hl, e⟩ := toInt64_nonneg h₀
  rw [e] at h₁ ⊢
  rw [toInt64_toInt (by rw [UInt64.toNat_add]; simp; omega), UInt64.toNat_add]; simp; omega

/-- `Arr.pos n` names every row. -/
theorem Arr.pos_ixOn {n : USize} {p : Arr .i64 n} (h : Arr.pos n = .ok p) (hn : n.toNat < 2 ^ 63) (i : Fin n.toNat) :
    ((Enc.raw .i64 n p.enc)[i.1]?.getD 0).toNat = i.1 := by
  have := i.2
  have e := Arr.pos_get h i; rw [Arr.get_i64] at e
  have e₂ : ((Enc.raw .i64 n p.enc)[i.1]?.getD 0).toInt64.toInt = i.1 := by
    rw [e, toInt64_toInt (by simp; omega)]; simp; omega
  have := (toInt64_nonneg (x := (Enc.raw .i64 n p.enc)[i.1]?.getD 0) (by omega)).2; omega

/-- **A scan under `S` closed levels is the scan shifted by `|S|`**: while the stack `T` still owes a subtree before every
row (`treeNeed` meets no `0`), the levels `S` below it are never reached, so they only add `|S|` to each depth. -/
theorem depthBadAt_shift {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (b : Int) (S : List Nat) :
    ∀ fuel j (T : List Nat), treeNeed ar T.sum ((rs.toList.drop j).take fuel) ≠ none →
      (depthBadAt ar rs ds b fuel j (T ++ S) = none ↔ depthBadAt ar rs ds (b + S.length) fuel j T = none)
  | 0, _, _, _ => by simp [depthBadAt]
  | fuel + 1, j, T, hn => by
    by_cases hj : j < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using hj), List.take_succ_cons] at hn
      obtain ⟨k, hk⟩ : ∃ k, T.sum = k + 1 := by
        cases h : T.sum with
        | zero => rw [h] at hn; simp [treeNeed] at hn
        | succ k => exact ⟨k, rfl⟩
      rw [hk] at hn; simp only [treeNeed, Array.getElem_toList] at hn
      have hT : 0 < (T.dropWhile (· == 0)).sum := by rw [dropZ_sum]; omega
      simp only [depthBadAt, dif_pos hj, dropZ_append S (by omega : 0 < T.sum)]
      obtain ⟨t, r, hd⟩ : ∃ t r, T.dropWhile (· == 0) = t :: r := by
        cases h : T.dropWhile (· == 0) with
        | nil => rw [h] at hT; simp at hT
        | cons t r => exact ⟨t, r, rfl⟩
      have hs : (T.dropWhile (· == 0)).sum = t + r.sum := by rw [hd]; simp
      rw [hd]
      simp only [List.cons_append, List.length_cons, List.length_append]
      have ih := depthBadAt_shift ar rs ds b S fuel (j + 1) (ar rs[j] :: (t - 1) :: r)
        (by
          have ht0 := dropZ_head T t r hd
          rw [show (ar rs[j] :: (t - 1) :: r).sum = k + ar rs[j] by simp; rw [dropZ_sum] at hs; omega]
          exact hn)
      simp only [List.cons_append] at ih
      by_cases he : (ds[j]?.getD 0) - (b + S.length) = ((r.length + 1 : Nat) : Int)
      · rw [if_pos (by simp only [beq_iff_eq]; push_cast at he ⊢; omega),
          if_pos (by simp only [beq_iff_eq]; push_cast at he ⊢; omega)]
        exact ih
      · rw [if_neg (by simp only [beq_iff_eq]; push_cast at he ⊢; omega),
          if_neg (by simp only [beq_iff_eq]; push_cast at he ⊢; omega)]
        simp
    · simp only [depthBadAt, dif_neg hj]

/-- **The subtree of a root with one child scans as its own cell**: a cell `[a, a + L + 1)` whose root `rs[a]` has one
child scans iff the child's rows `[a + 1, a + 1 + L)` do, from its own first depth. -/
theorem depthBadAt_child {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (a L : Nat) (ha : a < rs.size)
    (h1 : ar rs[a] = 1) (ht : TreeOK ar ((rs.toList.drop (a + 1)).take L))
    (h : depthBadAt ar rs ds (ds[a]?.getD 0) (L + 1) a [] = none) :
    depthBadAt ar rs ds (ds[a + 1]?.getD 0) L (a + 1) [] = none := by
  simp only [depthBadAt, dif_pos ha, List.dropWhile_nil, List.length_nil, h1] at h
  rw [if_pos (by simp)] at h
  cases L with
  | zero => simp [depthBadAt]
  | succ L =>
    by_cases hj : a + 1 < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using hj), List.take_succ_cons] at ht
      simp only [TreeOK, treeNeed, Nat.zero_add, Array.getElem_toList] at ht
      simp only [depthBadAt, dif_pos hj, List.dropWhile_nil, List.length_nil] at h ⊢
      rw [if_pos (by simp)]
      simp only [List.dropWhile_cons, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.sub_self] at h
      by_cases he : ds[a + 1]?.getD 0 - ds[a]?.getD 0 = ((1 : Nat) : Int)
      · rw [if_pos he] at h
        have hb : ds[a + 1]?.getD 0 = ds[a]?.getD 0 + ([0] : List Nat).length := by simp; omega
        rw [hb, ← depthBadAt_shift ar rs ds _ [0] L (a + 1 + 1) [ar rs[a + 1]] (by simp [ht])]
        exact h
      · rw [if_neg he] at h; cases h
    · simp [depthBadAt, dif_neg hj]

/-- **`Vals.alphaConv` is `α°` row by row**: a well-formed side whose row `i` is the `e` with `α(e) = X[i]`. -/
theorem Vals.alphaConv_spec {F : Lang.PF Obj true} {n : USize} {X : Vals (.fix F) n}
    {Y : Vals (F.app fun _ => .fix F) n} (h : Vals.alphaConv X = .ok Y) (hX : Vals.WF X) :
    Vals.WF Y ∧ ∀ i (e : F.El (Obj.fix F).El), F.alpha e = ValsB.row X i → ValsB.row Y i = F.toEl e := by
  obtain ⟨m, lo, hi, d, f⟩ := X
  simp only [Vals.alphaConv] at h
  split at h; · cases h
  rename_i hpl
  split at h; · cases h
  rename_i hn
  have hn' : n.toNat < 2 ^ 63 := by omega
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨r, hr, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lo1, hlo1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cl, hcl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ch, hch, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨p, hp, h⟩ := h
  obtain ⟨-, -, hb, hf, ht, hd⟩ := hX
  -- the root row of tree `i` is the gathered row `lo[i]`, its subtree the slice `[lo + 1, hi)`
  have hroot : ∀ i, ∃ hk : (ColB.get (o := false) lo i).toInt.toNat < m.toNat,
      Lang.PF.shOf F (ValsB.row r i) = Lang.PF.row f ⟨_, hk⟩ := fun i => by
    obtain ⟨k, hk, he⟩ := ValsB.gather_row _ hr i
    have hk' : ((Enc.raw .i64 n (Arr.enc lo))[i.1]?.getD 0).toNat = k.1 := hk
    obtain ⟨h₀, -, -⟩ := hb i trivial
    have h₀' : 0 ≤ (Arr.get lo i).toInt := h₀
    rw [Arr.get_i64] at h₀'
    have e := (toInt64_nonneg h₀').2
    have hl : (ColB.get (o := false) lo i).toInt.toNat = k.1 := by
      show (Arr.get lo i).toInt.toNat = k.1; rw [Arr.get_i64, e]; omega
    exact ⟨hl ▸ k.2, by rw [he, Lang.PF.toV_row]; congr 1; exact Fin.ext hl.symm⟩
  have hcons : ∀ i, sliceRows lo hi i (Lang.PF.row f) ≠ [] →
      (ColB.get (o := false) lo1 i).toInt = (ColB.get (o := false) lo i).toInt + 1 ∧
      (ColB.get (o := false) lo i).toInt < (ColB.get (o := false) hi i).toInt ∧
      sliceRows lo hi i (Lang.PF.row f) = Lang.PF.row f ⟨_, (hroot i).1⟩ :: sliceRows lo1 hi i (Lang.PF.row f) :=
      fun i hne => by
    obtain ⟨h₀, h₁, h₂⟩ := hb i trivial
    have hlt : (ColB.get (o := false) lo i).toInt < (ColB.get (o := false) hi i).toInt := by
      rcases Int.lt_or_eq_of_le h₁ with hc | hc
      · exact hc
      exfalso; apply hne
      rw [sliceRows_eq]
      simp only [ColB.rowsImpl_eq, Array.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some, hc, Nat.sub_self,
        List.take_zero]
    have e₀ : (ColB.get (o := false) lo i).toInt = (Arr.get lo i).toInt := rfl
    have e₁ : (ColB.get (o := false) lo1 i).toInt = (ColB.get (o := false) lo i).toInt + 1 :=
      Arr.succ_get hlo1 i h₀ (by omega)
    exact ⟨e₁, hlt, sliceRows_cons (o := false) (o' := false) _ i h₀ hlt h₂ e₁ rfl⟩
  have hr' : ValsB.WFOn r fun _ => True := (ValsB.WFOn_congr r fun i => iff_of_true (by
    obtain ⟨k, hk, -⟩ := ValsB.gather_row _ hr i; exact ⟨k, hk, trivial⟩) trivial).1
    (ValsB.gather_wf hr _ (Lang.PF.toV_wf f _ hf))
  have hix : IxOn p fun _ => True := fun i => ⟨fun _ => Arr.pos_ixOn hp hn' i, fun hq => absurd trivial hq⟩
  have hpl1 : ∀ s, F.Sh.2 s ≤ 1 := fun s => by have := F.sh_le_places s; omega
  -- the child of a root with one `X` place is a tree, and its depths are the parent's from `lo + 1` on
  have hct : ∀ i, sliceRows lo hi i (Lang.PF.row f) ≠ [] ∧ 0 < F.Sh.2 (Lang.PF.shOf F (ValsB.row r i)) →
      F.Sh.2 (Lang.PF.row f ⟨_, (hroot i).1⟩) = 1 ∧ TreeOK F.Sh.2 (sliceRows lo1 hi i (Lang.PF.row f)) := fun i hc => by
    have hti := ht i trivial
    rw [(hcons i hc.1).2.2] at hti
    have h1 : F.Sh.2 (Lang.PF.row f ⟨_, (hroot i).1⟩) = 1 := by
      have := hpl1 (Lang.PF.row f ⟨_, (hroot i).1⟩); have := hc.2; rw [(hroot i).2] at this; omega
    simp only [TreeOK, treeNeed, Nat.zero_add] at hti; rw [h1] at hti; exact ⟨h1, hti⟩
  have wc : ValsB.WFOn (o := false) (A := .fix F) ⟨m, lo1, hi, d, f⟩ fun i =>
      sliceRows lo hi i (Lang.PF.row f) ≠ [] ∧ 0 < F.Sh.2 (Lang.PF.shOf F (ValsB.row r i)) :=
    ⟨trivial, trivial, fun i hc => by
      obtain ⟨e₁, hlt, -⟩ := hcons i hc.1; obtain ⟨h₀, -, h₂⟩ := hb i trivial; omega, hf,
      fun i hc => (hct i hc).2, fun i hc => by
      obtain ⟨e₁, hlt, -⟩ := hcons i hc.1
      obtain ⟨h₀, -, h₂⟩ := hb i trivial
      obtain ⟨h1, hti⟩ := hct i hc
      have hd0 := hd i trivial
      have r0 : (ColB.rowsImpl (o := false) lo)[i.1]?.getD 0 = ColB.get (o := false) lo i := by
        simp [ColB.rowsImpl_eq]
      have r1 : (ColB.rowsImpl (o := false) lo1)[i.1]?.getD 0 = ColB.get (o := false) lo1 i := by
        simp [ColB.rowsImpl_eq]
      have r2 : (ColB.rowsImpl (o := false) hi)[i.1]?.getD 0 = ColB.get (o := false) hi i := by
        simp [ColB.rowsImpl_eq]
      rw [sliceRows_eq, r1, r2] at hti
      rw [r0, r2, Lang.PF.rowsImpl_eq] at hd0
      rw [r1, r2, Lang.PF.rowsImpl_eq]
      have ha : (ColB.get (o := false) lo1 i).toInt.toNat = (ColB.get (o := false) lo i).toInt.toNat + 1 := by
        omega
      have hL : (ColB.get (o := false) hi i).toInt.toNat - (ColB.get (o := false) lo i).toInt.toNat =
          (ColB.get (o := false) hi i).toInt.toNat - (ColB.get (o := false) lo1 i).toInt.toNat + 1 := by omega
      rw [hL, ha] at hd0; rw [ha] at hti ⊢
      exact depthBadAt_child _ _ _ _ _ (by rw [Array.size_ofFn]; exact (hroot i).1) (by simpa using h1) hti hd0⟩
  obtain ⟨wY, sY⟩ := Lang.PF.roll_spec F hcl hch (by omega) hn' wc F p r Y h _ (fun _ _ => trivial) hr' hix
    fun i _ h0 => ⟨fun hn => by have := ht i trivial; rw [hn] at this; simp [TreeOK, treeNeed] at this, h0⟩
  refine ⟨wY, fun i e he => ?_⟩
  have hv := congrArg Subtype.val he
  simp only [ValsB.row, Obj.treeOf, dif_pos (ht i trivial), Lang.PF.alpha] at hv
  obtain ⟨-, -, hc⟩ := hcons i (by rw [← hv]; exact List.cons_ne_nil _ _)
  rw [hc, List.cons.injEq] at hv
  obtain ⟨h1, h2⟩ := hv
  refine sY i trivial e (h1.trans (hroot i).2.symm) fun s hs => ?_
  have hl := F.split_len e
  have := hpl1 (F.split e).1
  generalize (F.split e).2 = L at h2 hl hs
  rcases L with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hs
  · simp only [List.mem_singleton] at hs; subst hs
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at h2
    show s = Obj.treeOf F (sliceRows lo1 hi i (Lang.PF.row f))
    rw [← h2]; unfold Obj.treeOf; rw [dif_pos s.2]
  · simp at hl; omega

/-- **`Tab.alphaConv X` denotes `α°` on the trees `X`**: a tree of `X` beside the `F(fix F)` value `α` takes to it
(`Vals.alphaConv_spec`, `Tab.canon_holds`; every tree is some `α(e)`, `PF.alpha_surjective`). -/
theorem Tab.alphaConv_holds {F : Lang.PF Obj true} {n : USize} {X : Vals (.fix F) n}
    {T : Tab (.fix F) (F.app fun _ => .fix F)} (h : Tab.alphaConv X = .ok T) (hX : Vals.WF X)
    (t : (Obj.fix F).El) (x : (F.app fun _ => Obj.fix F).El) :
    T.Holds t x ↔ (∃ i, ValsB.row X i = t) ∧ F.alphaDen x t := by
  simp only [Tab.alphaConv, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y, hY, h⟩ := h
  obtain ⟨wY, rY⟩ := Vals.alphaConv_spec hY hX
  rw [Tab.canon_holds h ⟨hX, wY⟩]
  simp only [Tab.Holds, Lang.PF.alphaDen, Core.Rel.comp, Core.Rel.recip, Core.Rel.graph]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨e, he⟩ := F.alpha_surjective (ValsB.row X i)
    exact ⟨⟨i, rfl⟩, e, rY i e he, he.symm⟩
  · rintro ⟨⟨i, rfl⟩, e, rfl, he⟩
    exact ⟨i, rfl, rY i e he.symm⟩

/-- **`Tab.alphaConv` keeps `Tab.WF`** (`Vals.alphaConv_spec`, `Tab.canon_wf`). -/
theorem Tab.alphaConv_wf {F : Lang.PF Obj true} {n : USize} {X : Vals (.fix F) n}
    {T : Tab (.fix F) (F.app fun _ => .fix F)} (h : Tab.alphaConv X = .ok T) (hX : Vals.WF X) : Tab.WF T := by
  simp only [Tab.alphaConv, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y, hY, h⟩ := h
  exact Tab.canon_wf h ⟨hX, (Vals.alphaConv_spec hY hX).1⟩

end Rel
