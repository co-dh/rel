module


public import Rel.Run.Lang.TmGen
public import Rel.RepAlpha

@[expose] public section

/-! `Tm.cataOf?` finds a catamorphism body `(α° ≫ F(k)) ≫ h` (`Tm.cataBody`) read through wrappers and returns `h`
    with the evidence (`Tm.CataPeel`), so its denotation is `Tm.cataBody_den`'s (`Tm.CataPeel.den`). -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core (hyloStep)

/-- A wrapper read through (`Tm.Peel`) keeps the meaning: a nullary call means its closed body under no variable,
    which is its meaning under any `ρ` (`Tm.den_congr`). -/
theorem Tm.Peel.den {A B : Obj} {t u : Tm A B} (h : Tm.Peel t u) {ρ : Val} (hl : t.AllCalls (Callee.Has ρ.δ)) :
    t.den ρ = u.den ρ := by
  induction h with
  | refl => rfl
  | @call c _ os b _ hb _ ih =>
    rw [← ih hl.2]
    exact (hl.1 []).trans (Tm.den_congr b _ ρ (fun _ _ => by rfl) fun i hi => by rw [hb] at hi; cases hi).1

/-- The term a wrapper is read through is a part of the wrapper's body, so it keeps every call's entry. -/
theorem Tm.Peel.allCalls {P : Entry → Prop} {A B : Obj} {t u : Tm A B} (h : Tm.Peel t u) (ht : t.AllCalls P) :
    u.AllCalls P := by
  induction h with
  | refl => exact ht
  | call _ _ _ _ _ ih => exact ih ht.2

/-- A `Tm.treeMapOf?` hit at `fix F`: under `k` bound to `X` the body is one unfolding `hyloStep` of `T(f) = ⦇m α'⦈`
    (each peeled node means its wrapper, `Tm.Peel.den`; `m` is free of `k`, so `Tm.cataBody_den` applies). -/
theorem Tm.TreeMapBody.den {k : Nat} {F F' : PF Obj true} {m : Tm (F.app fun _ => .fix F') (F'.app fun _ => .fix F')}
    {b : Tm (.fix F) (.fix F')} (e : Tm.TreeMapBody k F F' m b) (ρ : Val) (X : _root_.Rel (Obj.fix F).El (Obj.fix F').El)
    (hl : b.AllCalls (Callee.Has ρ.δ)) : b.den (ρ.bind k X) =
      hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y w => (Tm.comp m (.alpha F' rfl)).den ρ (F.toEl y) w) X := by
  obtain ⟨hb, ha, hc, hc', hh, hal, hk⟩ := e
  have hu := hb.allCalls hl; have ha' := ha.allCalls hu.1; have hm := hh.allCalls hu.2
  rw [← Tm.cataBody_den (h := Tm.comp m (.alpha F' rfl)) (by simpa [Tm.fv] using hk) ρ X]
  simp only [Tm.den, hb.den (ρ := ρ.bind k X) hl, ha.den (ρ := ρ.bind k X) hu.1, hc.den (ρ := ρ.bind k X) ha'.1,
    hc'.den (ρ := ρ.bind k X) (hc.allCalls ha'.1), hh.den (ρ := ρ.bind k X) hu.2, hal.den (ρ := ρ.bind k X) hm.2]

open Core.Rel in
/-- Shape rows the map `n` of a `Tm.CMap` relates have one count of `X` places: `n` is `𝟙` at an `X` place and keeps
    the branch of a sum. -/
theorem Tm.CMap.sh_len {S : Obj} {b b' : Bool} {F : PF Obj b} {F' : PF Obj b'}
    {m : Tm (F.app fun _ => S) (F'.app fun _ => S)} {n : Tm (F.app fun _ => .one) (F'.app fun _ => .one)}
    (c : Tm.CMap S F F' m n) (ρ : Val) :
    ∀ u w, n.den ρ u w → F'.Sh.2 (PF.shOf F' w) = F.Sh.2 (PF.shOf F u) := by
  induction c with
  | one | const | X => intro _ _ _; rfl
  | prod _ _ _ _ _ ih₁ ih₂ =>
    intro u w h
    simp only [Tm.den, Core.Rel.rpair, Relation.Comp, Core.Rel.graph] at h
    obtain ⟨⟨_, rfl, h₁⟩, ⟨_, rfl, h₂⟩⟩ := h
    have := ih₁ _ _ h₁; have := ih₂ _ _ h₂
    simp only [PF.shOf]; omega
  | sum _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro u w h
    simp only [Tm.den, Pi.sup_apply, sup_Prop_eq, Relation.Comp, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph] at h
    rcases h with ⟨x, rfl, y, h₁, rfl⟩ | ⟨x, rfl, y, h₂, rfl⟩
    · exact ih₁ _ _ h₁
    · exact ih₂ _ _ h₂

open Core.Rel in
/-- **`m = F(f, 𝟙)` (`Tm.CMap`) relates two elements exactly when its map `n` relates their shape rows and their `X`
    places are equal** (`PF.split`). The prod case splits `l₁ ++ l₂` by the lengths `Tm.CMap.sh_len` makes equal. -/
theorem Tm.CMap.den {S : Obj} {b b' : Bool} {F : PF Obj b} {F' : PF Obj b'}
    {m : Tm (F.app fun _ => S) (F'.app fun _ => S)} {n : Tm (F.app fun _ => .one) (F'.app fun _ => .one)}
    (c : Tm.CMap S F F' m n) (ρ : Val) (hl : m.AllCalls (Callee.Has ρ.δ)) : ∀ (y : F.El S.El) (v : F'.El S.El),
    m.den ρ (F.toEl y) (F'.toEl v) ↔
      ((graph (PF.shOf F))° ≫ n.den ρ ≫ graph (PF.shOf F')) (F.split y).1 (F'.split v).1 ∧
        (F.split y).2 = (F'.split v).2 := by
  induction c with
  | one h =>
    intro y v; erw [h.den hl]; cases y; cases v
    simp [Tm.den, Relation.Comp, flip, Function.flip_def, Core.Rel.graph, PF.split, PF.toEl]
    exact ⟨()⟩
  | const m =>
    intro y v
    simp [Relation.Comp, flip, Function.flip_def, Core.Rel.graph, PF.split, PF.toEl, PF.shOf, -existsAndEq]
    exact ⟨fun h => ⟨_, rfl, _, h, rfl⟩, fun ⟨_, e, _, h, e'⟩ => by cases e; cases e'; exact h⟩
  | X h =>
    intro y v; erw [h.den hl]
    simp [Tm.den, Relation.Comp, flip, Function.flip_def, Core.Rel.graph, PF.split, PF.toEl]
    exact List.singleton_inj.symm
  | prod h h₁ h₂ c₁ c₂ ih₁ ih₂ =>
    intro y v; obtain ⟨a, b⟩ := y; obtain ⟨c, d⟩ := v
    have hp := h.allCalls hl
    erw [h.den hl]; simp only [Tm.den, Core.Rel.rpair]; erw [h₁.den hp.1, h₂.den hp.2]
    simp only [Tm.den, Relation.Comp, Core.Rel.graph, PF.toEl, exists_eq_left]
    rw [ih₁ (h₁.allCalls hp.1).2 a c, ih₂ (h₂.allCalls hp.2).2 b d]
    simp only [PF.split]
    refine ⟨fun ⟨⟨⟨u₁, e₁, w₁, n₁', e₃⟩, l₁⟩, ⟨⟨u₂, e₂, w₂, n₂', e₄⟩, l₂⟩⟩ =>
      ⟨⟨(u₁, u₂), Prod.ext e₁ e₂, (w₁, w₂), ⟨⟨_, rfl, n₁'⟩, ⟨_, rfl, n₂'⟩⟩, Prod.ext e₃ e₄⟩, by rw [l₁, l₂]⟩,
      fun ⟨⟨u, e, w, ⟨⟨_, hx₁, n₁'⟩, ⟨_, hx₂, n₂'⟩⟩, e'⟩, l⟩ => ?_⟩
    subst hx₁ hx₂
    simp only [flip, Function.flip_def, Core.Rel.graph, PF.shOf, Prod.mk.injEq] at e e'
    obtain ⟨e₁, e₂⟩ := e; obtain ⟨e₃, e₄⟩ := e'
    obtain ⟨l₁, l₂⟩ := List.append_inj l (by
      rw [PF.split_len, PF.split_len, e₁, e₃]; exact (c₁.sh_len ρ _ _ n₁').symm)
    exact ⟨⟨⟨_, e₁, _, n₁', e₃⟩, l₁⟩, ⟨⟨_, e₂, _, n₂', e₄⟩, l₂⟩⟩
  | sum h h₁ k₁ h₂ k₂ c₁ c₂ ih₁ ih₂ =>
    intro y v
    have hj := h.allCalls hl; have hr₁ := h₁.allCalls hj.1; have hr₂ := h₂.allCalls hj.2
    have hm₁ := (k₁.allCalls hr₁.2).1; have hm₂ := (k₂.allCalls hr₂.2).1
    erw [h.den hl]; simp only [Tm.den]; erw [h₁.den hj.1, h₂.den hj.2]; simp only [Tm.den]; erw [k₁.den hr₁.2, k₂.den hr₂.2]
    rcases y with a | a <;> rcases v with c | c <;>
      simp only [Tm.den, Pi.sup_apply, sup_Prop_eq, Relation.Comp, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, PF.toEl, PF.split, PF.shOf]
    all_goals simp [ih₁ hm₁, ih₂ hm₂, Relation.Comp, flip, Function.flip_def, Core.Rel.graph]
    · intro _
      refine ⟨fun ⟨x, e, y, hn, e'⟩ => ⟨.inl x, congrArg Sum.inl e, .inl y, .inl ⟨x, rfl, y, hn, rfl⟩,
        congrArg Sum.inl e'⟩, fun ⟨x, e, y, hn, e'⟩ => ?_⟩
      rcases hn with ⟨x, rfl, y, hn, rfl⟩ | ⟨x, rfl, y, hn, rfl⟩
      · exact ⟨x, Sum.inl.inj e, y, hn, Sum.inl.inj e'⟩
      · simp at e
    · intro x e y hn e'; rcases hn with ⟨_, rfl, _, _, rfl⟩ | ⟨_, rfl, _, _, rfl⟩ <;> simp at e e'
    · intro x e y hn e'; rcases hn with ⟨_, rfl, _, _, rfl⟩ | ⟨_, rfl, _, _, rfl⟩ <;> simp at e e'
    · intro _
      refine ⟨fun ⟨x, e, y, hn, e'⟩ => ⟨.inr x, congrArg Sum.inr e, .inr y, .inr ⟨x, rfl, y, hn, rfl⟩,
        congrArg Sum.inr e'⟩, fun ⟨x, e, y, hn, e'⟩ => ?_⟩
      rcases hn with ⟨x, rfl, y, hn, rfl⟩ | ⟨x, rfl, y, hn, rfl⟩
      · simp at e
      · exact ⟨x, Sum.inr.inj e, y, hn, Sum.inr.inj e'⟩

/-- A body read through wrappers at each node (`Tm.CataPeel`) means `cataBody k F h`: `Tm.Peel.den` at each node. -/
theorem Tm.CataPeel.den {k : Nat} {F : PF Obj true} {B : Obj} {h : Tm (F.app fun _ => B) B} {b : Tm (.fix F) B}
    (c : Tm.CataPeel k F h b) (ρ : Val) (hl : b.AllCalls (Callee.Has ρ.δ)) : b.den ρ = (Tm.cataBody k F h).den ρ := by
  obtain ⟨hb, ha, hc, hc'⟩ := c
  have hu := hb.allCalls hl; have ha' := ha.allCalls hu.1
  simp only [Tm.cataBody, Tm.den, hb.den hl, ha.den hu.1, hc.den ha'.1, hc'.den (hc.allCalls ha'.1)]

/-- A `Tm.cataOf?` hit at `fix F`: under `k` bound to `X` the body is one unfolding `hyloStep` of `⦇h⦈`, `h` read at `ρ`
    (`(α° ≫ F(X)) ≫ h`; `h` is free of `k`, so `k` binding `X` does not reach it). -/
theorem Tm.cataOf?_den {k : Nat} {F : PF Obj true} {B : Obj} {b : Tm (.fix F) B} {h : Tm (F.app fun _ => B) B}
    {hs : h.size < b.size ∧ h.fv.contains k = false ∧ Tm.CataPeel k F h b}
    (c : Tm.cataOf? k (.fix F) B b = some ⟨F, rfl, h, hs⟩) (ρ : Val) (X : _root_.Rel (Obj.fix F).El B.El)
    (hl : b.AllCalls (Callee.Has ρ.δ)) :
    b.den (ρ.bind k X) = hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => h.den ρ (F.toEl y) b) X := by
  obtain ⟨-, hk, hb⟩ := hs
  rw [hb.den (ρ.bind k X) hl]
  exact Tm.cataBody_den hk ρ X
