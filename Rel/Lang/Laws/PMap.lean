module
public import Rel.Lang.Laws.Elems
public import Rel.Lang.Laws.Lambek
public import Rel.Lang.PreludeRows

@[expose] public section

/-! `pMap` (`doc/set-type.zh.typ` §5, U1): on sets, `∋ = elems ∋`, the Egli-Milner relator
    `P(f) = (∋ f)/∋ ∩ ((∋ f°)/∋)°` of a map `f` is its existential image `E(f) = elems Λ(∋ f) elems°`, which runs.
    `Tm.isMap` decides a sufficient condition for `f` being a map (`Tm.isMap_den`); `Tm.pMap_den` is the fusion. -/

namespace Rel.Lang
open Rel Rel.Core Rel.Core.Rel

variable {A B : Obj}

/-- `pSimple`: `f° f ≤ 𝟙` alone gives `P(f) ≤ E(f)` on sets. With `f` simple but undefined at `1`, `{0,1} {P(f)} t`
    fails for every `t` (`1` has no image in `t`), while `{0,1} {E(f)} {f 0}`: the converse needs `f` entire. -/
theorem pSimpleDen (T : _root_.Rel (Obj.El A) (Obj.El B)) (hs : T° ≫ T ≤ 𝟙 _) :
    (elemsDen ≫ memDen) ≫ T / elemsDen ≫ memDen ⊓
        ((elemsDen ≫ memDen) ≫ T° / elemsDen ≫ memDen)° ≤ elemsDen ≫ EDen T ≫ elemsDen° := by
  have hs' := hs
  refine fun s t h => ⟨_, rfl, _, ?_, rfl⟩
  rw [inter_apply, recip_apply, rdiv_apply, rdiv_apply] at h; obtain ⟨h1, h2⟩ := h
  rw [EDen_iff]
  refine ⟨Obj.set_sorted t, fun c => ⟨fun hc => ?_, fun ⟨x, hx, hT⟩ => ?_⟩⟩
  · obtain ⟨b, hb, hT⟩ := h1 c ((elemsDen_memDen t c).2 ((Obj.mem_elems _ _).1 hc)); exact ⟨b, (Obj.mem_elems _ _).2 ((elemsDen_memDen s b).1 hb), hT⟩
  · obtain ⟨c', hc', hT'⟩ := h2 x ((elemsDen_memDen s x).2 ((Obj.mem_elems _ _).1 hx))
    exact (hs' c' c ⟨x, hT', hT⟩ : c' = c) ▸ (Obj.mem_elems _ _).2 ((elemsDen_memDen t c').1 hc')

/-- `pMap`: `f° f ≤ 𝟙`, `𝟙 ≤ f f°` give `P(f) = E(f)` on sets. `{0,1} {P(f)} t` says every member of `t` is an
    `f`-image of `{0,1}` and every member of `{0,1}` has its `f`-image in `t`: with `f` a map, `t = {f 0, f 1}`. -/
theorem pMapDen (T : _root_.Rel (Obj.El A) (Obj.El B)) (hs : T° ≫ T ≤ 𝟙 _) (he : 𝟙 _ ≤ T ≫ T°) :
    (elemsDen ≫ memDen) ≫ T / elemsDen ≫ memDen ⊓
        ((elemsDen ≫ memDen) ≫ T° / elemsDen ≫ memDen)° = elemsDen ≫ EDen T ≫ elemsDen° := by
  have he' := he
  refine _root_.le_antisymm (pSimpleDen T hs) (fun s t ⟨_, e1, _, h, e2⟩ => ?_)
  cases e1; cases e2; rw [EDen_iff] at h; obtain ⟨_, hmem⟩ := h
  rw [inter_apply, recip_apply, rdiv_apply, rdiv_apply]
  refine ⟨fun c hc => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, hT⟩ := (hmem c).1 ((Obj.mem_elems _ _).2 ((elemsDen_memDen t c).1 hc)); exact ⟨x, (elemsDen_memDen s x).2 ((Obj.mem_elems _ _).1 hx), hT⟩
  · obtain ⟨c, hT, -⟩ := he' a a rfl
    exact ⟨c, (elemsDen_memDen t c).2 ((Obj.mem_elems _ _).1 ((hmem c).2 ⟨a, (Obj.mem_elems _ _).2 ((elemsDen_memDen s a).1 ha), hT⟩)), hT⟩

/-- The only objects `α`'s signature `A + A×L⁺(A) ⟶ L⁺(A)` unifies with. -/
private theorem alphaNonEmpty_shape {A B : Obj} {ts}
    (hty : (alphaNonEmpty.sig.2.1.unify A [] >>= alphaNonEmpty.sig.2.2.unify B) = some ts) :
    ∃ X : Obj, A = .sum X (.prod X X.L⁺) ∧ B = X.L⁺ := by
  cases A <;> simp [alphaNonEmpty, OExp.unify, List.lookup] at hty
  next X Y =>
    cases Y <;> simp [OExp.unify, List.lookup] at hty
    next X' Y =>
      by_cases hX : X' = X <;> simp [hX] at hty
      subst X'
      cases Y <;> simp [OExp.unify, List.lookup] at hty
      next Y =>
        by_cases hY : Y = X <;> simp [hY] at hty
        subst Y
        cases B <;> simp [OExp.unify, List.lookup] at hty
        next Z =>
          by_cases hZ : Z = X <;> simp [hZ] at hty
          subst Z
          exact ⟨X, rfl, rfl⟩

/-- A successful map check uses the registered map row's object instantiation. -/
theorem Prim.mapAt_den (r : Prim) {A B : Obj} (h : r.mapAt A B = true) :
    (Prim.den r A B [])° ≫ Prim.den r A B [] ≤ 𝟙 _ ∧
      𝟙 _ ≤ Prim.den r A B [] ≫ (Prim.den r A B [])° := by
  unfold Prim.mapAt at h
  split at h
  · next p hp =>
    rcases Bool.and_eq_true_iff.mp h with ⟨hm, h⟩
    have hf : prims.filter (·.map) = [alphaNonEmpty] := rfl
    have he := List.mem_filter.2 ⟨List.mem_of_find?_eq_some hp, hm⟩
    rw [hf, List.mem_singleton] at he
    subst p
    have hs : r.sym = alphaNonEmpty.sym := by
      unfold Prim.find? at hp; have hb := List.find?_some hp; exact (beq_iff_eq.mp hb).symm
    split at h
    · next σ hσ =>
      have hr := of_decide_eq_true h
      have hd : Prim.den r A B [] = Prim.den alphaNonEmpty A B [] := by
        unfold Prim.den
        simp only [List.map_nil, hs, hr, hσ]
      have shape : ∃ X : Obj, A = .sum X (.prod X X.L⁺) ∧ B = X.L⁺ := by
        unfold Prim.objs at hσ
        cases hty : (alphaNonEmpty.sig.2.1.unify A [] >>= alphaNonEmpty.sig.2.2.unify B)
        · rw [hty] at hσ; cases hσ
        · exact alphaNonEmpty_shape hty
      obtain ⟨X, rfl, rfl⟩ := shape
      rw [hd, Prim.den_alphaNonEmpty]
      exact ⟨fun _ _ ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm,
        fun x _ e => by cases e; exact ⟨alphaNonEmptyEl x, rfl, rfl⟩⟩
    · cases h
  · cases h

/-- Each point of a map's source has one image; the recursion behind `Tm.isMap_den`, under every `ρ` that reads each
    key `m` passes as a map (`Defs.isMap_one`: a call reads its entry, the body under its own arguments). -/
theorem Tm.isMap_one {m : Calls fun _ _ => Bool} (ρ : Val)
    (hm : ∀ c os A B, m c os A B = true → ∀ a, ∃ b, ρ.δ c os [] A B a b ∧ ∀ b', ρ.δ c os [] A B a b' → b' = b) :
    {A B : Obj} → (t : Tm A B) → t.isMap m = true → ∀ a, ∃ b, t.den ρ a b ∧ ∀ b', t.den ρ a b' → b' = b
  | _, _, .id, _, a => ⟨a, rfl, fun _ h => h.symm⟩
  | _, _, .outl, _, a => ⟨a.1, rfl, fun _ h => h⟩
  | _, _, .outr, _, a => ⟨a.2, rfl, fun _ h => h⟩
  | _, _, .pi .., _, _ => ⟨_, rfl, fun _ h => h⟩
  | _, _, .inl, _, a => ⟨.inl a, rfl, fun _ h => h⟩
  | _, _, .inr, _, a => ⟨.inr a, rfl, fun _ h => h⟩
  | _, _, .alpha F h, _, a => by
    subst h
    obtain ⟨x, hx⟩ := F.toEl_surj a
    refine ⟨F.alpha x, ⟨x, hx.symm, rfl⟩, fun _ ⟨y, hy, e⟩ => ?_⟩
    exact e.trans (congrArg F.alpha (F.toEl_injective (hy.symm.trans hx.symm)))
  | _, _, .prim r, h, a => by
    obtain ⟨simple, entire⟩ := r.mapAt_den h
    obtain ⟨b, hb, -⟩ := entire a a rfl
    exact ⟨b, hb, fun b' hb' => (simple b b' ⟨a, hb, hb'⟩ : b = b').symm⟩
  | _, _, .comp R S, h, a => by
    simp only [Tm.isMap, Bool.and_eq_true] at h
    obtain ⟨b, hb, ub⟩ := Tm.isMap_one ρ hm R h.1 a
    obtain ⟨c, hc, uc⟩ := Tm.isMap_one ρ hm S h.2 b
    exact ⟨c, ⟨b, hb, hc⟩, fun _ ⟨b', hb', hc'⟩ => uc _ (ub b' hb' ▸ hc')⟩
  | _, _, .pair R S, h, a => by
    simp only [Tm.isMap, Bool.and_eq_true] at h
    obtain ⟨b, hb, ub⟩ := Tm.isMap_one ρ hm R h.1 a
    obtain ⟨c, hc, uc⟩ := Tm.isMap_one ρ hm S h.2 a
    exact ⟨(b, c), ⟨hb, hc⟩, fun p ⟨h1, h2⟩ => Prod.ext (ub _ h1) (uc _ h2)⟩
  | _, _, .call c _ os, h, a => hm c os _ _ h a

/-- **`Defs.isMap` is sound**: where `δ` reads each entry of `D` as its body, a key it passes reads a map
    (`Tm.isMap_one` on the entry's body, its calls by the entries after it). -/
theorem Defs.isMap_one {δ : Callee} {D : Defs} (hD : Callee.Tab δ D) :
    ∀ c os A B, Defs.isMap D c os A B = true → ∀ a, ∃ b, δ c os [] A B a b ∧ ∀ b', δ c os [] A B a b' → b' = b :=
  Defs.read_ind (D := D) (z := fun _ _ => false) (f := fun e m => e.t.isMap m)
    (fun c os A B v => v = true → ∀ a, ∃ b, δ c os [] A B a b ∧ ∀ b', δ c os [] A B a b' → b' = b)
    (fun _ _ _ _ h => by cases h)
    fun ⟨c, os, ks, A, B, t⟩ he m hm h => by
      rw [hD _ he []]; exact Tm.isMap_one ⟨(Val.args ks []).v, δ⟩ hm t h

/-- **`Tm.isMap` is sound**: a term it accepts denotes a map, simple (`f° f ≤ 𝟙`) and entire (`𝟙 ≤ f f°`). -/
theorem Tm.isMap_den {m : Calls fun _ _ => Bool} {A B : Obj} (t : Tm A B) (h : t.isMap m = true) (ρ : Val)
    (hm : ∀ c os A B, m c os A B = true → ∀ a, ∃ b, ρ.δ c os [] A B a b ∧ ∀ b', ρ.δ c os [] A B a b' → b' = b) :
    (t.den ρ)° ≫ t.den ρ ≤ 𝟙 _ ∧ 𝟙 _ ≤ t.den ρ ≫ (t.den ρ)° :=
  ⟨fun _ _ ⟨a, h1, h2⟩ => by
      obtain ⟨_, -, u⟩ := Tm.isMap_one ρ hm t h a; exact (u _ h1).trans (u _ h2).symm,
    fun a _ e => by obtain ⟨b, hb, -⟩ := Tm.isMap_one ρ hm t h a; exact e ▸ ⟨b, hb, hb⟩⟩

/-- **The fusion `P(f) ↦ E(f)`**: where `Tm.isMap f`, the Egli-Milner relator of `f` on sets is the term
    `elems Λ(∋ f) elems°`, which runs (`Tm.E_den`). -/
theorem Tm.pMap_den {m : Calls fun _ _ => Bool} {A B : Obj} (f : Tm A B) (h : f.isMap m = true) (ρ : Val)
    (hm : ∀ c os A B, m c os A B = true → ∀ a, ∃ b, ρ.δ c os [] A B a b ∧ ∀ b', ρ.δ c os [] A B a b' → b' = b) :
    (elemsDen ≫ memDen) ≫ f.den ρ / elemsDen ≫ memDen ⊓
        ((elemsDen ≫ memDen) ≫ (f.den ρ)° / elemsDen ≫ memDen)° =
      (Tm.comp (.prim elemsRow : Tm (.set A) (.arr A))
        (.comp (.lam (.comp .mem f)) (.conv (.prim elemsRow : Tm (.set B) (.arr B))))).den ρ := by
  simp only [Tm.den, Prim.den_elemsRow]; exact pMapDen _ (f.isMap_den h ρ hm).1 (f.isMap_den h ρ hm).2

end Rel.Lang
