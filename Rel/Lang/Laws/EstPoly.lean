module 

public import Rel.Lang.Laws.ListFix


 public import Rel.Lang.Laws.ListDen @[expose] public section

/-! Laws for the cylinder algorithm on finite sets and for its array folds (B&dM §7.4). -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

variable {A B C : Obj}

/-- `F(T)` has an image of `l` where `T` has one at each member. -/
theorem mapDen_exists (T : _root_.Rel (Obj.El A) (Obj.El B)) (l : List A.El) (h : ∀ a ∈ l, ∃ b, T a b) :
    ∃ ws : List B.El, mapDen T l ws :=
  ⟨l.attach.map fun a => Classical.choose (h a.1 a.2), (mapDen_iff _ _ _).2 ⟨by simp, fun t ht ht' => by
    simpa using Classical.choose_spec (h (l[t]'ht) (List.getElem_mem ht))⟩⟩

/-- `up ∪ 𝟙 ∪ down` of `listFix` on arrays: rotate up, stay, rotate down. -/
def RotMoves {α : Type} (xs ys : List α) : Prop :=
  (∃ a as, xs = a :: as ∧ ys = as ++ [a]) ∨ xs = ys ∨ ∃ bs c, xs = bs ++ [c] ∧ ys = c :: bs

theorem Tm.rotMoves_den (ρ : Val) {B : Obj} {os : List Obj}
    [Callee.Holds ρ.δ `Rel.Programs.listFix.up os _ _ [] (Tm.upBody B)]
    [Callee.Holds ρ.δ `Rel.Programs.listFix.down os _ _ [] (Tm.downBody B os)]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.last os _ _ [] (.comp (A := .arr B) (B := .prod (.arr B) B) (.prim (rowOf "unsnoc")) .outr)] (xs ys : Obj.El (.arr B)) :
    Tm.den ρ (((Tm.upCall B os).join .id).join (Tm.downCall B os)) xs ys ↔ RotMoves xs ys := by
  simp only [Tm.den, Pi.sup_apply, sup_Prop_eq, Tm.upCall_den, Tm.downCall_den, RotMoves, or_assoc]

theorem RotMoves.length_eq {α : Type} {xs ys : List α} (h : RotMoves xs ys) : ys.length = xs.length := by
  rcases h with ⟨a, as, rfl, rfl⟩ | rfl | ⟨bs, c, rfl, rfl⟩ <;> simp

/-- `dom(Λ(up)) = 𝟙`: `up` rotates, so each array has one image. -/
theorem Tm.upDom_den {A : Obj} {os : List Obj} (ρ : Val)
    [Callee.Holds ρ.δ `Rel.Programs.listFix.up os _ _ [] (Tm.upBody A)] :
    (Tm.dom (Tm.upCall A os).lam.toSet).den ρ = (Tm.id (A := .arr A)).den ρ := by
  rw [Tm.dom_lam_toSet]
  refine Tm.lamDom_of_bound ρ _ (fun xs => [xs.tail ++ xs.take 1]) fun xs b h => ?_
  obtain ⟨a, as, rfl, rfl⟩ := (Tm.upCall_den ρ _ _).1 h
  simp

/-- `dom(Λ(down)) = 𝟙`: `down` rotates, so each array has one image. -/
theorem Tm.downDom_den {A : Obj} {os : List Obj} (ρ : Val)
    [Callee.Holds ρ.δ `Rel.Programs.listFix.down os _ _ [] (Tm.downBody A os)]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.last os _ _ [] (.comp (A := .arr A) (B := .prod (.arr A) A) (.prim (rowOf "unsnoc")) .outr)] :
    (Tm.dom (Tm.downCall A os).lam.toSet).den ρ = (Tm.id (A := .arr A)).den ρ := by
  rw [Tm.dom_lam_toSet]
  refine Tm.lamDom_of_bound ρ _ (fun xs => [xs.reverse.take 1 ++ xs.dropLast]) fun xs b h => ?_
  obtain ⟨bs, c, rfl, rfl⟩ := (Tm.downCall_den ρ _ _).1 h
  simp

/-- Every member of a `moves` set is as long as the row it moves. -/
theorem Tm.moves_length (ρ : Val) {B : Obj} {os : List Obj}
    [Callee.Holds ρ.δ `Rel.Programs.listFix.up os _ _ [] (Tm.upBody B)]
    [Callee.Holds ρ.δ `Rel.Programs.listFix.down os _ _ [] (Tm.downBody B os)]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.last os _ _ [] (.comp (A := .arr B) (B := .prod (.arr B) B) (.prim (rowOf "unsnoc")) .outr)] {x : Obj.El (.arr B)} {xss : Obj.El (.arr (.arr B))}
    (h : (((Tm.upCall B os).join .id).join (Tm.downCall B os)).lam.den ρ x xss) : ∀ ys ∈ xss, ys.length = x.length :=
  fun ys hys => (((Tm.rotMoves_den ρ x ys).1 ((((lamDen_iff _ _ _).1 h).2 ys).1 hys))).length_eq

/-- `e ≜ (nil°×𝟙) π₂ F(τ)` of `trans`: the next row's columns, `F(τ)`, where the columns so far are none. -/
def Tm.transE (B : Obj) : Tm (.prod (.arr (.set B)) (.arr B)) (.arr (.set B)) :=
  ((Tm.pair (.comp .outl (Tm.closedNil (.set B)).conv) (.comp .outr .id)).comp .outr).comp
    ((Tm.prim mapRow : Tm (.arr B) (.arr (.set B))).arg ((Tm.prim (rowOf "τ") : Tm B (.arr B)).toSet))

/-- The transpose fold step at the term `e`. -/
def Tm.transStep (e : Tm (.prod (.arr (.set B)) (.arr B)) (.arr (.set B))) :
    Tm (.prod (.arr (.set B)) (.arr B)) (.arr (.set B)) :=
  e.join (((Tm.id.diff (Tm.dom e)).comp
      (Tm.prim (rowOf "zip") : Tm (.prod (.arr (.set B)) (.arr B)) (.arr (.prod (.set B) B)))).comp
    ((Tm.prim mapRow : Tm (.arr (.prod (.set B) B)) (.arr (.set B))).arg
      ((((Tm.outl.comp (.prim elemsRow : Tm (.set B) (.arr B))).pair (Tm.outr.comp .id)).comp
        (Tm.prim (rowOf "snoc") : Tm (.prod (.arr B) B) (.arr B))).comp (Tm.collect B))))

/-- Transpose reads the rows through `elems` and folds them into a sequence of column sets. -/
def Tm.transCall (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (B : Obj) :
    Tm (.set (.arr B)) (.arr (.set B)) :=
  .arg (.call [k] c cv os (Tm.fromSet (.fold (Tm.ran (Tm.closedNil (.set B))) (Tm.transStep (.var k))))) (Tm.transE B)

theorem Tm.transCall_iff (ρ : Val) (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj)
    [hc : Callee.Holds ρ.δ c os _ _ [k] (Tm.fromSet (.fold (Tm.ran (Tm.closedNil (.set B))) (Tm.transStep (.var k))))]
    (s : (Obj.set (.arr B)).El) (zs : (Obj.arr (.set B)).El) :
    (Tm.transCall k c cv os B).den ρ s zs ↔
      foldDen ((Tm.ran (Tm.closedNil (.set B))).den ρ) ((Tm.transStep (Tm.transE B)).den ρ) (Obj.elems s) zs := by
  simp only [Tm.transCall, Tm.den, Tm.argDen]; rw [hc.has]
  rw [Tm.fromSet_iff]
  simp only [Tm.transStep, Tm.ran, Tm.dom, Tm.nil, Tm.den, Tm.argDen]
  simp [Val.args, Val.bind, Tm.collect, Tm.den]

/-- The columns contain the entries at each position of the rows. -/
def TransCols (yss : List (List B.El)) (zs : List (Obj.set B).El) : Prop :=
  (∀ t, t < zs.length ↔ yss ≠ [] ∧ ∀ ys ∈ yss, t < ys.length) ∧
    ∀ t (h : t < zs.length), ∀ c, c ∈ (zs[t]'h) ↔ ∃ ys ∈ yss, ys[t]? = some c

theorem TransCols.unique {yss : List (List B.El)} {zs zs' : List (Obj.set B).El}
    (h : TransCols yss zs) (h' : TransCols yss zs') : zs = zs' := by
  have hl : zs.length = zs'.length := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_)
    · exact absurd ((h'.1 _).2 ((h.1 _).1 hlt)) (Nat.lt_irrefl _)
    · exact absurd ((h.1 _).2 ((h'.1 _).1 hlt)) (Nat.lt_irrefl _)
  exact List.ext_getElem hl fun t ht ht' => set_ext.2 fun c => (h.2 t ht c).trans (h'.2 t ht' c).symm

/-- `trans`'s seed is the empty array. -/
theorem Tm.transSeed (ρ : Val) (w : Obj.El (.arr (.set B))) :
    (∃ a, (Tm.ran (Tm.closedNil (.set B))).den ρ a w) ↔ w = [] := by
  simp only [Tm.ran_den, Tm.closedNil_den, Core.Rel.inter_apply, Core.Rel.comp_apply, Core.Rel.recip_apply,
    nilDen, Core.Rel.graph]
  constructor
  · rintro ⟨a, rfl, _, h, -⟩; exact h
  · rintro rfl; exact ⟨[], rfl, (), rfl, rfl⟩

/-- `trans`'s step at the columns so far `u` and the next row `y`: the row's `F(τ)` where `u` is empty, else each
    column with the row's entry put at its end, as a set. -/
theorem Tm.transStep_iff (ρ : Val) (u : List (Obj.set B).El) (y : List B.El) (w : List (Obj.set B).El) :
    (Tm.transStep (Tm.transE B)).den ρ (u, y) w ↔ (u = [] ∧ w = y.map fun a => B.setOf [a] (by simp)) ∨
      (u ≠ [] ∧ mapDen (A := .prod (.set B) B) (B := .set B)
        (fun p s => ∀ b, b ∈ s ↔ b ∈ Obj.elems p.1 ++ [p.2]) (u.zip y) w) := by
  have hτ : (Tm.prim (rowOf "τ") : Tm B (.arr B)).toSet.den ρ =
      Core.Rel.graph (fun a => B.setOf [a] (by simp)) := by
    apply Core.Rel.ext
    intro a s
    rw [Tm.toSet_iff_of_asc ρ _ (fun a l h => by simp only [Tm.den, Prim.den_tau] at h; exact h ▸ List.pairwise_singleton _ _)]
    simp only [Tm.den, Prim.den_tau, Core.Rel.graph]
    exact ⟨fun h => Obj.elems_inj (by rw [h, Obj.elems_setOf]), fun h => h ▸ Obj.elems_setOf _ _ _⟩
  have hs : ((((Tm.outl.comp (.prim elemsRow : Tm (.set B) (.arr B))).pair (Tm.outr.comp .id)).comp
        (Tm.prim (rowOf "snoc") : Tm (.prod (.arr B) B) (.arr B))).comp (Tm.collect B)).den ρ =
      fun p s => ∀ b, b ∈ s ↔ b ∈ Obj.elems p.1 ++ [p.2] := by
    apply Core.Rel.ext
    intro p s
    rw [Tm.den_comp_eq]
    simp only [Core.Rel.comp_apply, Tm.collect_iff, Tm.den, Prim.den_elemsRow, Prim.den_snoc]
    constructor
    · rintro ⟨_, ⟨q, ⟨⟨_, rfl, hl⟩, ⟨_, rfl, hr⟩⟩, rfl⟩, h⟩
      change q.1 = Obj.elems p.1 at hl
      change p.2 = q.2 at hr
      simpa only [hl, ← hr] using h
    · intro h
      exact ⟨_, ⟨(Obj.elems p.1, p.2), ⟨⟨p.1, rfl, rfl⟩, ⟨p.2, rfl, rfl⟩⟩, rfl⟩, h⟩
  have hn := Tm.closedNil_den (.set B) ρ
  simp only [Tm.den] at hn
  have he : ∀ w, (Tm.transE B).den ρ (u, y) w ↔ u = [] ∧ w = y.map fun a => B.setOf [a] (by simp) := fun w => by
    unfold Tm.transE
    rw [Tm.den_comp_eq, Tm.fmap_den, hτ]
    simp only [Tm.den, hn]
    constructor
    · rintro ⟨b, ⟨p, ⟨⟨m, hm, hm0⟩, ⟨m', hm', hid⟩⟩, hb⟩, hw⟩
      have hb' : b = (u, y).2 := hb.trans (hid.symm.trans hm')
      subst hb'
      exact ⟨hm.symm.trans hm0, (mapDen_graph (A := B) (B := .set B) (fun a => B.setOf [a] (by simp)) _ w).1 hw⟩
    · rintro ⟨hu, hw⟩
      exact ⟨y, ⟨((), y), ⟨⟨u, rfl, hu⟩, ⟨y, rfl, rfl⟩⟩, rfl⟩, (mapDen_graph (A := B) (B := .set B) (fun a => B.setOf [a] (by simp)) y w).2 hw⟩
  have hd : ¬ (Tm.dom (Tm.transE B)).den ρ (u, y) (u, y) ↔ u ≠ [] := by
    rw [Tm.dom_den]
    exact ⟨fun h hu => h ⟨rfl, _, (he _).2 ⟨hu, rfl⟩, (he _).2 ⟨hu, rfl⟩⟩, fun hu ⟨_, _, h, _⟩ => hu ((he _).1 h).1⟩
  have hmap := Tm.fmap_den ρ ((((Tm.outl.comp (.prim elemsRow : Tm (.set B) (.arr B))).pair
    (Tm.outr.comp .id)).comp (Tm.prim (rowOf "snoc") : Tm (.prod (.arr B) B) (.arr B))).comp (Tm.collect B))
  rw [hs] at hmap
  unfold Tm.transStep
  change (den ρ (Tm.transE B) ⊔ ((den ρ (Tm.id.diff (Tm.dom (Tm.transE B))) ≫ den ρ _) ≫ den ρ _)) (u, y) w ↔ _
  rw [hmap]
  simp only [Tm.den, Prim.den_zip]
  refine or_congr (he w) ⟨fun ⟨b, ⟨p, ⟨hp, hnd⟩, hb⟩, hm⟩ => ?_, fun ⟨hu, hm⟩ => ⟨_, ⟨(u, y), ⟨rfl, hd.2 hu⟩, rfl⟩, hm⟩⟩
  subst hp; subst hb
  exact ⟨hd.1 hnd, hm⟩

/-- On rows of one length, `trans`'s value is the columns. -/
theorem Tm.transCols_of_fold (ρ : Val) (n : Nat) (yss : List (List B.El)) (hn : ∀ ys ∈ yss, ys.length = n) :
    ∀ zs, foldDen ((Tm.ran (Tm.closedNil (.set B))).den ρ) ((Tm.transStep (Tm.transE B)).den ρ) yss zs →
      TransCols yss zs := by
  rw [← List.reverse_reverse yss] at hn ⊢
  generalize yss.reverse = l at hn ⊢
  induction l with
  | nil =>
    intro zs h
    obtain rfl := (Tm.transSeed ρ zs).1 ((foldDen_empty _ _ zs).1 h)
    exact ⟨fun t => by simp, fun t h => absurd h (Nat.not_lt_zero _)⟩
  | cons y l ih =>
    rw [List.reverse_cons] at hn ⊢
    generalize l.reverse = xs at hn ih ⊢
    intro zs h
    have hxs : ∀ ys ∈ xs, ys.length = n := fun ys hy => hn ys (List.mem_append_left _ hy)
    have hy : y.length = n := hn y (by simp)
    obtain ⟨u, hu, hT⟩ := (foldDen_snoc (E := .arr B) _ _ xs y zs).1 h
    have cu := ih hxs u hu
    have hall : ∀ t, (∀ ys ∈ xs ++ [y], t < ys.length) ↔ t < n := fun t =>
      ⟨fun h => hy ▸ h y (by simp), fun h ys hys => (hn ys hys) ▸ h⟩
    have hne : xs ++ [y] ≠ [] := by simp
    rcases (Tm.transStep_iff ρ u y zs).1 hT with ⟨rfl, rfl⟩ | ⟨hu0, hz⟩
    · by_cases hx : xs = []
      · subst hx
        refine ⟨fun t => by simp, fun t ht c => ?_⟩
        simp only [List.length_map] at ht
        simp [List.getElem?_eq_getElem ht, eq_comm, Obj.setOf]
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos fun hp => by
          have := (cu.1 0).2 ⟨hx, fun ys hys => (hxs ys hys) ▸ hp⟩
          simp at this
        have hy0 : y = [] := List.eq_nil_of_length_eq_zero (hy.trans hn0)
        subst hy0
        refine ⟨fun t => ?_, fun t ht => absurd ht (by simp)⟩
        simp only [List.map_nil, List.length_nil, Nat.not_lt_zero, false_iff, not_and]
        intro _ h; exact Nat.not_lt_zero _ (hn0 ▸ (hall t).1 h)
    · have hxne : xs ≠ [] := fun hx => hu0 (by
        subst hx
        exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos fun hp => by simpa using (cu.1 0).1 hp))
      obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil xs hxne
      have hul : u.length = n := by
        refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_)
        · have := ((cu.1 n).1 hlt).2 x0 hx0
          rw [hxs x0 hx0] at this; exact Nat.lt_irrefl _ this
        · exact Nat.lt_irrefl _ ((cu.1 _).2 ⟨hxne, fun ys hys => (hxs ys hys) ▸ hlt⟩)
      obtain ⟨hzl, hzt⟩ := (mapDen_iff _ _ _).1 hz
      simp only [List.length_zip, hul, hy, Nat.min_self] at hzl
      refine ⟨fun t => ?_, fun t ht => ?_⟩
      · rw [hzl, hall t]; exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩
      · have htu : t < u.length := by omega
        have hty : t < y.length := by omega
        intro c
        have hmem := hzt t (by simp; omega) ht c
        rw [hmem]
        simp only [List.getElem_zip]
        simp only [List.mem_append, List.mem_singleton, Obj.mem_elems, cu.2 t htu c]
        constructor
        · rintro (⟨ys, hys, h⟩ | rfl)
          · exact ⟨ys, .inl hys, h⟩
          · exact ⟨y, .inr rfl, List.getElem?_eq_getElem hty⟩
        · rintro ⟨ys, hys | hys, hg⟩
          · exact .inl ⟨ys, hys, hg⟩
          · subst hys; rw [List.getElem?_eq_getElem hty] at hg; exact .inr (Option.some.inj hg).symm

/-- `trans` has a value on every set of rows: `setify` is total (`lamDen_total`). -/
theorem Tm.transFold_exists (ρ : Val) (yss : List (List B.El)) :
    ∃ zs, foldDen ((Tm.ran (Tm.closedNil (.set B))).den ρ) ((Tm.transStep (Tm.transE B)).den ρ) yss zs := by
  rw [← List.reverse_reverse yss]
  generalize yss.reverse = l
  induction l with
  | nil => exact ⟨[], (foldDen_empty _ _ _).2 ((Tm.transSeed ρ _).2 rfl)⟩
  | cons y l ih =>
    rw [List.reverse_cons]
    generalize l.reverse = xs at ih ⊢
    obtain ⟨u, hu⟩ := ih
    by_cases hu0 : u = []
    · exact ⟨_, (foldDen_snoc (E := .arr B) _ _ xs y _).2 ⟨u, hu, (Tm.transStep_iff ρ u y _).2 (.inl ⟨hu0, rfl⟩)⟩⟩
    · obtain ⟨zs, hz⟩ := mapDen_exists (A := .prod (.set B) B) (B := .set B)
        (fun p s => ∀ b, b ∈ s ↔ b ∈ Obj.elems p.1 ++ [p.2]) (u.zip y)
        (fun p _ => set_of_list (B := B) (Obj.elems p.1 ++ [p.2]))
      exact ⟨zs, (foldDen_snoc (E := .arr B) _ _ xs y _).2 ⟨u, hu, (Tm.transStep_iff ρ u y _).2 (.inr ⟨hu0, hz⟩)⟩⟩

/-- On rows of one length, `trans`'s value is exactly the columns. -/
theorem Tm.transFold_iff (ρ : Val) (n : Nat) (yss : List (List B.El)) (hn : ∀ ys ∈ yss, ys.length = n)
    (zs : List (Obj.set B).El) :
    foldDen ((Tm.ran (Tm.closedNil (.set B))).den ρ) ((Tm.transStep (Tm.transE B)).den ρ) yss zs ↔
      TransCols yss zs := by
  refine ⟨Tm.transCols_of_fold ρ n yss hn zs, fun h => ?_⟩
  obtain ⟨ws, hws⟩ := Tm.transFold_exists ρ yss
  rwa [(Tm.transCols_of_fold ρ n yss hn ws hws).unique h] at hws

/-- **`transLax`** as the program elaborates it, `S` the variable `0`: `moves P(F(S)) trans ≤ moves trans F(P(S))`; on
    the range of `moves` the rows have one length, so `trans` is the columns (`Tm.transFold_iff`). -/
theorem Tm.transLax_den {A B : Obj} {os os' : List Obj} {k₁ k₂ k₃ : Nat} {c₁ c₂ c₃ : Lean.Name}
    {cv₁ cv₂ cv₃ : Option Lean.Name} {os₁ os₂ os₃ : List Obj} (ρ : Val)
    [Callee.Holds ρ.δ `Rel.Programs.listFix.up os _ _ [] (Tm.upBody A)]
    [Callee.Holds ρ.δ `Rel.Programs.listFix.down os _ _ [] (Tm.downBody A os)]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.last os _ _ [] (.comp (A := .arr A) (B := .prod (.arr A) A) (.prim (rowOf "unsnoc")) .outr)]
    [Callee.Holds ρ.δ `Rel.Programs.listFix.up os' _ _ [] (Tm.upBody A)]
    [Callee.Holds ρ.δ `Rel.Programs.listFix.down os' _ _ [] (Tm.downBody A os')]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.last os' _ _ [] (.comp (A := .arr A) (B := .prod (.arr A) A) (.prim (rowOf "unsnoc")) .outr)]
    [Callee.Holds ρ.δ c₁ os₁ _ _ [k₁] (Tm.pBody (.var k₁ : Tm (.arr A) (.arr B)) (.comp .id (.var k₁)))]
    [Callee.Holds ρ.δ c₂ os₂ _ _ [k₂] (Tm.fromSet (.fold (Tm.ran (Tm.closedNil (.set B))) (Tm.transStep (.var k₂))))]
    [Callee.Holds ρ.δ c₃ os₃ _ _ [k₃] (Tm.fromSet (.fold (Tm.ran (Tm.closedNil (.set A))) (Tm.transStep (.var k₃))))] :
    LE.le
      (Tm.den ρ (((((Tm.upCall A os).join .id).join (Tm.downCall A os)).lam.toSet.comp
          (Tm.pCall k₁ c₁ cv₁ os₁ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)))).comp
        (Tm.transCall k₂ c₂ cv₂ os₂ B)))
      (Tm.den ρ (((((Tm.upCall A os').join .id).join (Tm.downCall A os')).lam.toSet.comp (Tm.transCall k₃ c₃ cv₃ os₃ A)).comp
        ((Tm.prim mapRow : Tm (.arr (.set A)) (.arr (.set B))).arg (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0))))) := by
  refine fun x zs h => ?_
  simp only [Tm.den] at h ⊢
  obtain ⟨yss, ⟨xss, hm, hP⟩, hz⟩ := h
  have hlx := Tm.moves_length (B := A) (os := os) ρ ((Tm.toSet_iff ρ _ _ _).1 hm)
  have hmv : Tm.den ρ (((Tm.upCall A os').join .id).join (Tm.downCall A os')) =
      Tm.den ρ (((Tm.upCall A os).join .id).join (Tm.downCall A os)) :=
    funext fun a => funext fun b => propext ((Tm.rotMoves_den ρ a b).trans (Tm.rotMoves_den ρ a b).symm)
  have hm' : Tm.den ρ ((((Tm.upCall A os').join .id).join (Tm.downCall A os')).lam.toSet) x xss := by
    rw [Tm.toSet_iff] at hm ⊢
    change lamDen _ x (Obj.elems xss)
    rw [hmv]
    exact hm
  rw [Tm.pCall_den] at hP
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow] at hP
  rw [Tm.transCall_iff] at hz
  obtain ⟨hP1, hP2⟩ := (pDen_iff _ _ _).1 hP
  have hly : ∀ ys ∈ Obj.elems yss, ys.length = x.length := fun ys hys => by
    obtain ⟨xs, hxs, hr⟩ := hP1 ys ((Obj.mem_elems _ _).1 hys)
    rw [((mapDen_iff _ _ _).1 hr).1]; exact hlx xs ((Obj.mem_elems _ _).2 hxs)
  obtain ⟨hlen, hcol⟩ := (Tm.transFold_iff ρ _ (Obj.elems yss) hly zs).1 hz
  obtain ⟨ws, hws⟩ := Tm.transFold_exists ρ (Obj.elems xss)
  obtain ⟨hlenX, hcolX⟩ := (Tm.transFold_iff ρ _ (Obj.elems xss) hlx ws).1 hws
  refine ⟨ws, ⟨xss, hm', by rw [Tm.transCall_iff]; exact hws⟩, ?_⟩
  simp only [Tm.argDen, Prim.den_mapRow, Tm.pBody_den _ _ _ rfl]
  refine (mapDen_iff _ _ _).2 ?_
  have hne : Obj.elems xss ≠ [] ↔ Obj.elems yss ≠ [] :=
    ⟨fun h => let ⟨xs, hxs⟩ := List.exists_mem_of_ne_nil _ h; let ⟨ys, hys, _⟩ := hP2 xs ((Obj.mem_elems _ _).1 hxs); List.ne_nil_of_mem ((Obj.mem_elems _ _).2 hys),
     fun h => let ⟨ys, hys⟩ := List.exists_mem_of_ne_nil _ h; let ⟨xs, hxs, _⟩ := hP1 ys ((Obj.mem_elems _ _).1 hys); List.ne_nil_of_mem ((Obj.mem_elems _ _).2 hxs)⟩
  have hiff : ∀ t, (Obj.elems xss ≠ [] ∧ ∀ xs ∈ Obj.elems xss, t < xs.length) ↔
      (Obj.elems yss ≠ [] ∧ ∀ ys ∈ Obj.elems yss, t < ys.length) := fun t => by
    rw [hne]; exact and_congr_right fun h => by
      obtain ⟨ys, hys⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨xs, hxs, -⟩ := hP1 ys ((Obj.mem_elems _ _).1 hys)
      exact ⟨fun hx ys' hys' => by rw [hly ys' hys', ← hlx xs ((Obj.mem_elems _ _).2 hxs)]; exact hx xs ((Obj.mem_elems _ _).2 hxs),
        fun hy xs' hxs' => by rw [hlx xs' hxs', ← hly ys hys]; exact hy ys hys⟩
  have hlenEq : zs.length = ws.length := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_)
    · exact absurd ((hlenX _).2 ((hiff _).2 ((hlen _).1 hlt))) (Nat.lt_irrefl _)
    · exact absurd ((hlen _).2 ((hiff _).1 ((hlenX _).1 hlt))) (Nat.lt_irrefl _)
  refine ⟨hlenEq, fun t ht ht' => (pDen_iff _ _ _).2 ⟨fun c hc => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨ys, hys, hyt⟩ := (hcol t ht' c).1 hc
    obtain ⟨xs, hxs, hr⟩ := hP1 ys ((Obj.mem_elems _ _).1 hys)
    obtain ⟨hl, hrel⟩ := (mapDen_iff _ _ _).1 hr
    obtain ⟨hty, hyc⟩ := List.getElem?_eq_some_iff.1 hyt
    refine ⟨xs[t]'(by omega), (hcolX t ht _).2 ⟨xs, (Obj.mem_elems _ _).2 hxs, List.getElem?_eq_getElem _⟩, ?_⟩
    have := hrel t (by omega) hty
    rw [hyc] at this
    exact this
  · obtain ⟨xs, hxs, hxt⟩ := (hcolX t ht a).1 ha
    obtain ⟨ys, hys, hr⟩ := hP2 xs ((Obj.mem_elems _ _).1 hxs)
    obtain ⟨hl, hrel⟩ := (mapDen_iff _ _ _).1 hr
    obtain ⟨htx, hxa⟩ := List.getElem?_eq_some_iff.1 hxt
    refine ⟨ys[t]'(by omega), (hcol t ht' _).2 ⟨ys, (Obj.mem_elems _ _).2 hys, List.getElem?_eq_getElem _⟩, ?_⟩
    have := hrel t htx (by omega)
    rw [hxa] at this
    exact this

/-- `F(𝟙,S) = 𝟙 + (𝟙×S)`. -/
abbrev Tm.nonEmptyMap {A B C : Obj} (S : Tm B C) : Tm (.sum A (.prod A B)) (.sum A (.prod A C)) :=
  Tm.lpMap (Tm.id : Tm A A) S

/-- **`nonEmptyLaxF`**, B&dM lax fold fusion on `fix(NE(A))`: `NE(𝟙,T) h ≤ k T ⟹ ⦇h⦈ ≤ ⦇k⦈ T`, `⦇h⦈ = fold1(inl h, inr h)` as
    the program elaborates a one-argument fold on the `nonEmpty` view: `Tm.nonEmptyLax_den` at `[inl h, inr h] = h`. -/
theorem Tm.nonEmptyLaxFold_den {A B B' : Obj} {n n' : Lean.Name} {nv nv' : Option Lean.Name} {os os' : List Obj}
    {h : Tm (.sum A (.prod A B)) B} {k : Tm (.sum A (.prod A B')) B'} {T : Tm B' B} (ρ : Val)
    [Callee.Holds ρ.δ n os _ _ [2, 3] (Tm.fold1Body A B)]
    [Callee.Holds ρ.δ n' os' _ _ [2, 3] (Tm.fold1Body A B')]
    (hh : (Tm.comp (Tm.nonEmptyMap (A := A) T) h).den ρ ≤ (Tm.comp k T).den ρ) :
    (Tm.fold1Call n nv os (.comp .inl h) (.comp .inr h)).den ρ ≤
      (Tm.comp (Tm.fold1Call n' nv' os' (.comp .inl k) (.comp .inr k)) T).den ρ := by
  have eta : ∀ {C : Obj} (g : Tm (.sum A (.prod A C)) C),
      (Tm.join (.comp (.conv .inl) (.comp .inl g)) (.comp (.conv .inr) (.comp .inr g))).den ρ = g.den ρ := by
    intro C g
    funext x y
    rcases x with a | p <;>
      simp [Tm.den, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph]
  refine Tm.nonEmptyLax_den ρ ?_
  change Tm.den ρ _ ≫ Tm.den ρ _ ≤ Tm.den ρ _ ≫ Tm.den ρ _
  rw [eta h, eta k]
  exact hh

theorem Tm.setifyLaxP_den {R : Tm A B} (ρ : Val) :
    LE.le
      (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg R).comp (Tm.collect B) |>.den ρ)
      ((Tm.collect A).comp (Tm.pBody R R) |>.den ρ) := by
  rw [Tm.den_comp_eq, Tm.den_comp_eq, Tm.pBody_den _ _ _ rfl]
  refine fun xs t ⟨ys, hmap, ht⟩ => ?_
  obtain ⟨s, hs⟩ := set_of_list (B := A) xs
  have ht' := (Tm.collect_iff ρ _ _).1 ht
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow] at hmap
  obtain ⟨hl, hm⟩ := (mapDen_iff _ _ _).1 hmap
  refine ⟨s, (Tm.collect_iff ρ _ _).2 hs, (pDen_iff _ _ _).2 ⟨?_, ?_⟩⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((ht' y).1 hy)
    have hix : i < xs.length := by omega
    exact ⟨xs[i], (hs _).2 (List.getElem_mem hix), hm i hix hi⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hs x).1 hx)
    have hiy : i < ys.length := by omega
    exact ⟨ys[i], (ht' _).2 (List.getElem_mem hiy), hm i hi hiy⟩

theorem Tm.collectEst_den {R : Tm B B} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val)
    [Callee.Holds ρ.δ c os _ _ [k] (Tm.pBody (.var k : Tm (.set B) B) (.comp .id (.var k)))] :
    LE.le
      (((Tm.prim mapRow : Tm (.arr (.set B)) (.arr B)).arg (Tm.est (pairTest R)).fromSet).comp
        (Tm.est (pairTest R)) |>.den ρ)
      ((Tm.collect (.set B)).comp ((Tm.pCall k c cv os (Tm.est (pairTest R)).fromSet).comp
        (Tm.est (pairTest R)).fromSet) |>.den ρ) := by
  refine fun xs b ⟨ys, hmap, hest⟩ => ?_
  obtain ⟨t, ht⟩ := set_of_list (B := B) ys
  have h := (Tm.setifyLaxP_den (R := (Tm.est (pairTest R)).fromSet) ρ) xs t
    ⟨ys, hmap, (Tm.collect_iff ρ _ _).2 ht⟩
  obtain ⟨s, hs, hps⟩ := h
  have hconv : (Tm.pBody (Tm.est (pairTest R)).fromSet (Tm.est (pairTest R)).fromSet).den ρ =
      (Tm.pCall k c cv os (Tm.est (pairTest R)).fromSet).den ρ := by
    rw [Tm.pCall_den, Tm.pBody_den _ _ _ rfl]
  refine ⟨s, hs, t, hconv ▸ hps, (Tm.fromSet_iff ρ _ _ _).2 ?_⟩
  rw [Tm.est_den] at hest ⊢
  obtain ⟨hb, hmin⟩ := (estDen_iff' _ _ _).1 hest
  exact (estDen_iff' _ _ _).2 ⟨(Obj.mem_elems _ _).2 ((ht b).2 hb), fun c hc => hmin c ((ht c).1 ((Obj.mem_elems _ _).1 hc))⟩

theorem Tm.nComp_den (ρ : Val) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr C)).arg ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C))) =
    Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp
      ((Tm.prim mapRow : Tm (.arr B) (.arr C)).arg (Tm.var 1 : Tm B C))) :=
  (Tm.Fcomp_den ρ).symm

theorem Tm.nMono_den (ρ : Val) (h : LE.le (Tm.den ρ (Tm.var 0 : Tm A B)) (Tm.den ρ (Tm.var 1 : Tm A B))) :
    LE.le (Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)))
      (Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 1 : Tm A B))) :=
  Tm.fmap_mono_den ρ h

theorem Tm.nConv_den (ρ : Val) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr B) (.arr A)).arg (Tm.var 0 : Tm A B).conv) =
    Tm.den ρ (Tm.id.comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))).conv :=
  (Tm.fmap_recip_den ρ).symm

/-- `dom(Λ(F(𝟙,∋))) = 𝟙`: `Tm.lpMapLamDom_den` at `R = 𝟙`, `S = ∋`. -/
theorem Tm.cpTotal_den {A B : Obj} (ρ : Val) :
    (Tm.dom (Tm.lpMap (Tm.id : Tm A A) (Tm.setMem B)).lam.toSet).den ρ =
      (Tm.id (A := .sum A (.prod A (.set B)))).den ρ :=
  Tm.lpMapLamDom_den ρ (Tm.dom_lam_id_den ρ) (Tm.setLamMemDom_den ρ)

/-- The image of the partial algebra supplies the unique possible result of its power relator. -/
theorem Tm.alImage_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os oa : List Obj}
    (ρ : Val)
    [Callee.Holds ρ.δ c os _ _ [k] (Tm.pBody (.var k : Tm (.sum A (.prod A (.arr A))) (.arr A)) (.comp .id (.var k)))]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty oa _ _ [] (Tm.dom (Tm.headAt (B := A)))] :
    let al := alTm A oa
    let p := Tm.pCall k c cv os al
    p.den ρ = (((Tm.mem.comp al).lam.toSet.fromSet).meet p).den ρ := by
  dsimp only
  have hp := Tm.pCall_den ρ (k := k) (c := c) (cv := cv) (os := os) (alTm A oa)
  apply Core.Rel.ext
  intro s t
  constructor
  · intro h
    have hm := (pDen_iff _ _ _).1 (hp ▸ h)
    refine ⟨(Tm.fromSet_iff ρ _ _ _).2 ((Tm.toSet_iff ρ _ _ _).2 ?_), h⟩
    apply (lamDen_iff _ _ _).2
    refine ⟨Obj.set_sorted t, fun b => ⟨fun hb => ?_, ?_⟩⟩
    · obtain ⟨x, hx, h⟩ := hm.1 b ((Obj.mem_elems _ _).1 hb)
      exact ⟨x, (Obj.mem_elems _ _).2 hx, h⟩
    rintro ⟨x, hx, hxb⟩
    obtain ⟨c, hc, hxc⟩ := hm.2 x ((Obj.mem_elems _ _).1 hx)
    have e : c = b := by
      rcases x with a | ⟨a, tail⟩
      · exact ((alTm_inl ρ a c).1 hxc).trans ((alTm_inl ρ a b).1 hxb).symm
      · exact ((alTm_inr ρ a tail c).1 hxc).1.trans ((alTm_inr ρ a tail b).1 hxb).1.symm
    exact (Obj.mem_elems _ _).2 (e ▸ hc)
  · exact And.right

theorem Tm.alImageLift_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os oa : List Obj}
    (ρ : Val)
    [Callee.Holds ρ.δ c os _ _ [k] (Tm.pBody (.var k : Tm (.sum A (.prod A (.arr A))) (.arr A)) (.comp .id (.var k)))]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty oa _ _ [] (Tm.dom (Tm.headAt (B := A)))] :
    let al := alTm A oa
    let p := Tm.pCall k c cv os al
    let cp := (Tm.lpMap (Tm.id : Tm A A) (Tm.setMem (.arr A))).lam.toSet
    let image := (Tm.mem.comp al).lam.toSet.fromSet
    let lift : Tm (.arr (.sum A (.prod A (.set (.arr A))))) (.arr (.set (.arr A))) := Tm.prim mapRow
    (lift.arg (cp.comp p)).den ρ = (lift.arg (cp.comp (image.meet p))).den ρ := by
  dsimp only
  rw [Tm.fmap_den, Tm.fmap_den, Tm.den_comp_eq, Tm.den_comp_eq, Tm.alImage_den]

/-- `(R×N(R)) (𝟙×nonEmpty) cons = (𝟙×nonEmpty) cons N(R)`: `cons` is natural and `N(R)` keeps a list non-empty. -/
theorem Tm.consNonEmpty_den {A A' : Obj} {os os' : List Obj} {R : Tm A A'} (ρ : Val)
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty os _ _ [] (Tm.dom (Tm.headAt (B := A)))]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty os' _ _ [] (Tm.dom (Tm.headAt (B := A')))] :
    Tm.den ρ ((((Tm.outl.comp R).pair (Tm.outr.comp ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R))).comp
      ((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.nonEmptyCall A' os')))).comp
        (Tm.prim (rowOf "cons") : Tm (.prod A' (.arr A')) (.arr A'))) =
    Tm.den ρ ((((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.nonEmptyCall A os))).comp
        (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A))).comp ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)) := by
  have e : ∀ {X : Obj} {o : List Obj} [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty o _ _ [] (Tm.dom (Tm.headAt (B := X)))] (p : Obj.El (.prod X (.arr X))) z,
      (((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.nonEmptyCall X o))).comp
        (Tm.prim (rowOf "cons") : Tm (.prod X (.arr X)) (.arr X))).den ρ p z ↔ z = p.1 :: p.2 ∧ 0 < p.2.length := by
    intro X o _ p z
    have := alTm_inr ρ (os := o) p.1 p.2 z
    simpa [alTm, Tm.den, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.graph] using this
  rw [Tm.den_comp_eq ρ (Tm.comp _ _) (Tm.prim (rowOf "cons")), Tm.den_comp_eq ρ _ ((Tm.outl.comp Tm.id).pair _),
    Relation.comp_assoc, ← Tm.den_comp_eq ρ ((Tm.outl.comp Tm.id).pair _) (Tm.prim (rowOf "cons"))]
  funext p z
  apply propext
  rw [Tm.den_comp_eq ρ _ ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)]
  simp only [Core.Rel.comp_apply]
  obtain ⟨a, m⟩ := p
  have hpair : ∀ q, ((Tm.outl.comp R).pair (Tm.outr.comp ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R))).den ρ (a, m) q ↔
      R.den ρ a q.1 ∧ mapDen (R.den ρ) m q.2 := fun q => by
    rw [← Tm.fmap_den]; simp [Tm.den, Core.Rel.rpair, Core.Rel.graph]
  simp only [hpair, e, Tm.fmap_den]
  constructor
  · rintro ⟨⟨b, m'⟩, ⟨hb, hm⟩, rfl, hpos⟩
    have hl := ((mapDen_iff _ _ _).1 hm).1
    exact ⟨a :: m, ⟨rfl, by simp only at hl hpos ⊢; omega⟩, (mapDen_all2 _ _ _).2 (.cons hb ((mapDen_all2 _ _ _).1 hm))⟩
  · rintro ⟨_, ⟨rfl, hpos⟩, hz⟩
    rw [mapDen_all2] at hz
    cases hz with
    | cons hb hm =>
      have hl := ((mapDen_iff _ _ _).1 ((mapDen_all2 _ _ _).2 hm)).1
      exact ⟨(_, _), ⟨hb, (mapDen_all2 _ _ _).2 hm⟩, rfl, by simp only at hl hpos ⊢; omega⟩

/-- **`alpha713`** (B&dM 7.13) on sets: `R` monotone for `α` relates only non-empty tails, so the cheapest tail `m`
    being non-empty makes every tail of the set non-empty, and `P(α)` has an image for each candidate. -/
theorem Tm.alpha713Set_den {A : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os os₁ os₂ : List Obj}
    {R : Tm (.arr A) (.arr A)} (ρ : Val)
    [Callee.Holds ρ.δ c os _ _ [k] (Tm.pBody (.var k : Tm (.sum A (.prod A (.arr A))) (.arr A)) (.comp .id (.var k)))]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty os₁ _ _ [] (Tm.dom (Tm.headAt (B := A)))]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty.conv os₁ _ _ [] (Tm.dom (Tm.headAt (B := A)))]
    [Callee.Holds ρ.δ `Rel.Prelude.prelude.nonEmpty os₂ _ _ [] (Tm.dom (Tm.headAt (B := A)))]
    (hmono : LE.le (Tm.den ρ (Tm.nonEmptyMap (A := A) R)) (Tm.den ρ (((alTm A os₁).comp R).comp (alConvTm A os₁)))) :
    LE.le (Tm.den ρ ((Tm.nonEmptyMap (A := A) (Tm.est (pairTest R)).fromSet).comp (alTm A os₁)))
      (Tm.den ρ (((((Tm.lpMap (Tm.id : Tm A A) (Tm.setMem (.arr A))).lam.toSet).comp
        (Tm.pCall k c cv os (alTm A os₂))).comp (Tm.prim elemsRow)).comp (Tm.est (pairTest R)))) := by
  have hR : ∀ (a : A.El) (m x : List A.El), R.den ρ m x → 0 < x.length ∧ R.den ρ (a :: m) (a :: x) := by
    intro a m x h
    have h' := hmono (Sum.inr (a, m)) (Sum.inr (a, x))
      ((Tm.lpMap_inr ρ _ R a m _).2 ⟨a, x, by simp [Tm.den], h, rfl⟩)
    simp only [Tm.den] at h'
    obtain ⟨p, ⟨q, hq, hRq⟩, hc⟩ := h'
    rw [alConvTm_iff] at hc
    obtain ⟨rfl, -⟩ := (alTm_inr ρ a m q).1 hq
    obtain ⟨rfl, hx⟩ := (alTm_inr ρ a x p).1 hc
    exact ⟨hx, hRq⟩
  have hid : ∀ (a b : A.El), (Tm.id : Tm A A).den ρ a b ↔ b = a := fun a b => by
    simp [Tm.den, eq_comm]
  have hest : ∀ (s : (Obj.set (.arr A)).El) m, ((Tm.est (pairTest R)).fromSet).den ρ s m ↔
      m ∈ Obj.elems s ∧ ∀ d ∈ Obj.elems s, d ≠ m → R.den ρ m d := fun s m => by
    rw [Tm.fromSet_iff, Tm.est_den, estDen_iff']
    exact and_congr_right fun _ => forall₂_congr fun d _ => imp_congr_right fun _ => Tm.pairTest_den ρ R m d
  -- `cp` at `x` is the set whose members are `ys`, `P(α)` sends it to the set of the `α`-images `zs`
  have hgo : ∀ (x : (Obj.sum A (.prod A (.set (.arr A)))).El) (ys : List (Obj.sum A (.prod A (.arr A))).El)
      (zs : List (List A.El)) (w : List A.El),
      (∀ y, y ∈ ys ↔ (Tm.lpMap (Tm.id : Tm A A) (Tm.setMem (.arr A))).den ρ x y) →
      (∀ y ∈ ys, ∃ z ∈ zs, (alTm A os₂).den ρ y z) → (∀ z ∈ zs, ∃ y ∈ ys, (alTm A os₂).den ρ y z) →
      w ∈ zs → (∀ d ∈ zs, d ≠ w → R.den ρ w d) →
      Tm.den ρ (((((Tm.lpMap (Tm.id : Tm A A) (Tm.setMem (.arr A))).lam.toSet).comp
        (Tm.pCall k c cv os (alTm A os₂))).comp (Tm.prim elemsRow)).comp (Tm.est (pairTest R))) x w := by
    intro x ys zs w hys hyz hzy hw hmin
    obtain ⟨u, hu⟩ := set_of_list (B := .sum A (.prod A (.arr A))) ys
    obtain ⟨t, ht⟩ := set_of_list (B := .arr A) zs
    rw [Tm.den_comp_eq, Tm.den_comp_eq, Tm.den_comp_eq, Tm.pCall_den, Relation.comp_assoc]
    refine ⟨t, ⟨u, (Tm.toSet_iff ρ _ _ _).2 ((lamDen_iff _ _ _).2 ⟨Obj.set_sorted u, fun y => (Obj.mem_elems _ _).trans ((hu y).trans (hys y))⟩),
      (pDen_iff _ _ _).2 ⟨fun z hz => ?_, fun y hy => ?_⟩⟩,
      (hest t w).2 ⟨(Obj.mem_elems _ _).2 ((ht w).2 hw), fun d hd hne => hmin d ((ht d).1 ((Obj.mem_elems _ _).1 hd)) hne⟩⟩
    · obtain ⟨y, hy, h⟩ := hzy z ((ht z).1 hz)
      exact ⟨y, (hu y).2 hy, h⟩
    · obtain ⟨z, hz, h⟩ := hyz y ((hu y).1 hy)
      exact ⟨z, (ht z).2 hz, h⟩
  refine fun x w hw => ?_
  rw [Tm.den_comp_eq] at hw
  obtain ⟨z, hz, hal⟩ := hw
  rcases x with a | ⟨a, s⟩
  · obtain ⟨a', ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a z).1 hz
    rw [(hid _ _).1 ha] at hal
    obtain rfl := (alTm_inl ρ a w).1 hal
    refine hgo _ [Sum.inl a] [[a]] [a] (fun y => ?_) ?_ ?_ (List.mem_singleton_self _)
      (fun d hd hne => absurd (List.mem_singleton.1 hd) hne)
    · rw [Tm.lpMap_inl]
      simp [hid]
    · intro y hy
      rw [List.mem_singleton.1 hy]
      exact ⟨[a], List.mem_singleton_self _, (alTm_inl ρ a _).2 rfl⟩
    · intro z hz
      rw [List.mem_singleton.1 hz]
      exact ⟨Sum.inl a, List.mem_singleton_self _, (alTm_inl ρ a _).2 rfl⟩
  · obtain ⟨a', m, ha, hm, rfl⟩ := (Tm.lpMap_inr ρ _ _ a s z).1 hz
    rw [(hid _ _).1 ha] at hal
    obtain ⟨rfl, hpos⟩ := (alTm_inr ρ a m w).1 hal
    obtain ⟨hms, hmin⟩ := (hest s m).1 hm
    have hne : ∀ x ∈ Obj.elems s, 0 < x.length := fun x hx => by
      by_cases e : x = m
      · exact e ▸ hpos
      · exact (hR a m x (hmin x hx e)).1
    refine hgo _ ((Obj.elems s).map fun x => Sum.inr (a, x)) ((Obj.elems s).map (a :: ·)) (a :: m) (fun y => ?_) ?_ ?_
      (List.mem_map.2 ⟨m, hms, rfl⟩) ?_
    · rw [Tm.lpMap_inr, List.mem_map]
      simp only [hid, Tm.setMem_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨a, x, rfl, (Obj.mem_elems _ _).1 hx, rfl⟩
      · rintro ⟨_, x, rfl, hx, rfl⟩
        exact ⟨x, (Obj.mem_elems _ _).2 hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨a :: x, List.mem_map.2 ⟨x, hx, rfl⟩, (alTm_inr ρ a x _).2 ⟨rfl, hne x hx⟩⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact ⟨Sum.inr (a, x), List.mem_map.2 ⟨x, hx, rfl⟩, (alTm_inr ρ a x _).2 ⟨rfl, hne x hx⟩⟩
    · intro d hd hdne
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      exact (hR a m x (hmin x hx fun e => hdne (e ▸ rfl))).2

/-- **`alpha713`** (B&dM 7.13) on sets at `L⁺(A)`: the row `α` builds only non-empty lists, so no tail needs a
    non-emptiness test and `P(α)` has an image for each candidate of the cheapest tail. `α`, `α°` are the calls a
    program opening listFix elaborates its `al`, `al°` to. -/
theorem Tm.alpha713NonEmpty_den {A : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj}
    {ca cc : Lean.Name} {cav ccv : Option Lean.Name} {aos cos : List Obj} {R : Tm A.L⁺ A.L⁺} (ρ : Val)
    [Callee.Holds ρ.δ c os _ _ [k] (Tm.pBody (.var k : Tm (.sum A (.prod A A.L⁺)) A.L⁺) (.comp .id (.var k)))]
    [hca : Callee.Holds ρ.δ ca aos _ _ [] (Tm.prim alphaNonEmpty : Tm (.sum A (.prod A A.L⁺)) A.L⁺)]
    [hcc : Callee.Holds ρ.δ cc cos _ _ [] (Tm.prim alphaNonEmptyConv : Tm A.L⁺ (.sum A (.prod A A.L⁺)))]
    (hmono : LE.le (Tm.den ρ (Tm.nonEmptyMap (A := A) R))
      (Tm.den ρ (((Tm.call [] ca cav aos (Tm.prim alphaNonEmpty) : Tm (.sum A (.prod A A.L⁺)) A.L⁺).comp R).comp
        (Tm.call [] cc ccv cos (Tm.prim alphaNonEmptyConv) : Tm A.L⁺ (.sum A (.prod A A.L⁺)))))) :
    LE.le (Tm.den ρ ((Tm.nonEmptyMap (A := A) (Tm.est (pairTest R)).fromSet).comp
        (Tm.call [] ca cav aos (Tm.prim alphaNonEmpty) : Tm (.sum A (.prod A A.L⁺)) A.L⁺)))
      (Tm.den ρ (((((Tm.lpMap (Tm.id : Tm A A) (Tm.setMem A.L⁺)).lam.toSet).comp
        (Tm.pCall k c cv os (Tm.call [] ca cav aos (Tm.prim alphaNonEmpty) : Tm (.sum A (.prod A A.L⁺)) A.L⁺))).comp
          (Tm.prim elemsRow)).comp (Tm.est (pairTest R)))) := by
  have hal : ∀ x y, (Tm.call [] ca cav aos (Tm.prim alphaNonEmpty) : Tm (.sum A (.prod A A.L⁺)) A.L⁺).den ρ x y ↔
      y = alphaNonEmptyEl x := fun x y => by simp only [Tm.den]; rw [hca.has]; simp only [Tm.den, Prim.den_alphaNonEmpty]; rfl
  have halc : ∀ y x, (Tm.call [] cc ccv cos (Tm.prim alphaNonEmptyConv) : Tm A.L⁺ (.sum A (.prod A A.L⁺))).den ρ y x ↔
      y = alphaNonEmptyEl x := fun y x => by simp only [Tm.den]; rw [hcc.has]; simp only [Tm.den, Prim.den_alphaNonEmptyConv]; rfl
  have hR : ∀ (a : A.El) (m x : A.L⁺.El), R.den ρ m x →
      R.den ρ (alphaNonEmptyEl (.inr (a, m))) (alphaNonEmptyEl (.inr (a, x))) := by
    intro a m x h
    have h' := hmono (Sum.inr (a, m)) (Sum.inr (a, x))
      ((Tm.lpMap_inr ρ _ R a m _).2 ⟨a, x, by simp [Tm.den], h, rfl⟩)
    simp only [Tm.den] at h'
    obtain ⟨p, ⟨q, hq, hRq⟩, hc⟩ := h'
    rw [(hal _ _).1 hq] at hRq
    rw [(halc _ _).1 hc] at hRq
    exact hRq
  have hid : ∀ (a b : A.El), (Tm.id : Tm A A).den ρ a b ↔ b = a := fun a b => by
    simp [Tm.den, eq_comm]
  have hest : ∀ (s : (Obj.set A.L⁺).El) m, ((Tm.est (pairTest R)).fromSet).den ρ s m ↔
      m ∈ Obj.elems s ∧ ∀ d ∈ Obj.elems s, d ≠ m → R.den ρ m d := fun s m => by
    rw [Tm.fromSet_iff, Tm.est_den, estDen_iff']
    exact and_congr_right fun _ => forall₂_congr fun d _ => imp_congr_right fun _ => Tm.pairTest_den ρ R m d
  -- `cp` at `x` is the set whose members are `ys`, `P(α)` sends it to the set of the `α`-images `ys.map α`
  have hgo : ∀ (x : (Obj.sum A (.prod A (.set A.L⁺))).El)
      (ys : List (Obj.sum A (.prod A A.L⁺)).El) (w : A.L⁺.El),
      (∀ y, y ∈ ys ↔ (Tm.lpMap (Tm.id : Tm A A) (Tm.setMem A.L⁺)).den ρ x y) →
      w ∈ ys.map alphaNonEmptyEl → (∀ d ∈ ys.map alphaNonEmptyEl, d ≠ w → R.den ρ w d) →
      Tm.den ρ (((((Tm.lpMap (Tm.id : Tm A A) (Tm.setMem A.L⁺)).lam.toSet).comp
        (Tm.pCall k c cv os (Tm.call [] ca cav aos (Tm.prim alphaNonEmpty) : Tm (.sum A (.prod A A.L⁺)) A.L⁺))).comp
          (Tm.prim elemsRow)).comp (Tm.est (pairTest R))) x w := by
    intro x ys w hys hw hmin
    obtain ⟨u, hu⟩ := set_of_list (B := .sum A (.prod A A.L⁺)) ys
    obtain ⟨t, ht⟩ := set_of_list (B := A.L⁺) (ys.map alphaNonEmptyEl)
    rw [Tm.den_comp_eq, Tm.den_comp_eq, Tm.den_comp_eq, Tm.pCall_den, Relation.comp_assoc]
    refine ⟨t, ⟨u, (Tm.toSet_iff ρ _ _ _).2 ((lamDen_iff _ _ _).2 ⟨Obj.set_sorted u, fun y => (Obj.mem_elems _ _).trans ((hu y).trans (hys y))⟩),
      (pDen_iff _ _ _).2 ⟨fun z hz => ?_, fun y hy => ?_⟩⟩,
      (hest t w).2 ⟨(Obj.mem_elems _ _).2 ((ht w).2 hw), fun d hd hne => hmin d ((ht d).1 ((Obj.mem_elems _ _).1 hd)) hne⟩⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((ht z).1 hz)
      exact ⟨y, (hu y).2 hy, (hal _ _).2 rfl⟩
    · exact ⟨alphaNonEmptyEl y, (ht _).2 (List.mem_map.2 ⟨y, (hu y).1 hy, rfl⟩), (hal _ _).2 rfl⟩
  refine fun x w hw => ?_
  rw [Tm.den_comp_eq] at hw
  obtain ⟨z, hz, hw⟩ := hw
  rw [hal] at hw
  subst hw
  rcases x with a | ⟨a, s⟩
  · obtain ⟨a', ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a z).1 hz
    rw [(hid _ _).1 ha]
    refine hgo _ [Sum.inl a] _ (fun y => ?_) (List.mem_singleton_self _)
      (fun d hd hne => absurd (List.mem_singleton.1 hd) hne)
    rw [Tm.lpMap_inl]
    simp [hid]
  · obtain ⟨a', m, ha, hm, rfl⟩ := (Tm.lpMap_inr ρ _ _ a s z).1 hz
    rw [(hid _ _).1 ha]
    obtain ⟨hms, hmin⟩ := (hest s m).1 hm
    refine hgo _ ((Obj.elems s).map fun x => Sum.inr (a, x)) _ (fun y => ?_)
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨m, hms, rfl⟩, rfl⟩) ?_
    · rw [Tm.lpMap_inr, List.mem_map]
      simp only [hid, Tm.setMem_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨a, x, rfl, (Obj.mem_elems _ _).1 hx, rfl⟩
      · rintro ⟨_, x, rfl, hx, rfl⟩
        exact ⟨x, (Obj.mem_elems _ _).2 hx, rfl⟩
    · intro d hd hdne
      obtain ⟨_, hy, rfl⟩ := List.mem_map.1 hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hR a m x (hmin x hx fun e => hdne (e ▸ rfl))

end Rel.Lang
