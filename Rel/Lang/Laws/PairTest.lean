module

public import Rel.Lang.Laws.Power

@[expose] public section

/-! Pair tests (den-functor design step 4e): what `build` makes of a side that cannot run. `test` turns `R : A ⟶ B`
    into a coreflexive `c : A×B ⟶ A×B` on the pairs `(a, b)` with `a R b`; `onPairs s c` runs `s` and keeps the
    pairs `c` passes. The source relation is read back from `c` as `π₁° ≫ c ≫ π₂`. -/

namespace Rel.Lang

open Rel.Core.Rel (graph rpair)
open scoped Rel.Core.Rel

/-- The shapes `test` (Elab) builds, each coreflexive whatever the valuation: the Tm.WF conjunct of a pair test.
    `test`'s `.var` and `call … true` leaves are not here: they are coreflexive only by what fills them. -/
inductive Tm.Test : {X : Obj} → Tm X X → Prop
  | id {X : Obj} : Tm.Test (.id (A := X))
  | dom {X Y : Obj} (t : Tm X Y) : Tm.Test (Tm.dom t)
  | meetL {X : Obj} {c : Tm X X} (d : Tm X X) : Tm.Test c → Tm.Test (.meet c d)
  | meetR {X : Obj} (c : Tm X X) {d : Tm X X} : Tm.Test d → Tm.Test (.meet c d)
  | join {X : Obj} {c d : Tm X X} : Tm.Test c → Tm.Test d → Tm.Test (.join c d)
  | diff {X : Obj} {c : Tm X X} (d : Tm X X) : Tm.Test c → Tm.Test (.diff c d)
  | swap {A B : Obj} {c : Tm (.prod A B) (.prod A B)} : Tm.Test c → Tm.Test (.comp swapTm (.comp c swapTm))

/-- A pair test is coreflexive. -/
theorem Tm.Test.den_le {X : Obj} {c : Tm X X} (h : Tm.Test c) (ρ : Val) : c.den ρ ≤ 𝟙 _ := by
  induction h with
  | id => exact le_rfl
  | dom t => rw [Tm.dom_den]; exact inf_le_left
  | meetL _ _ ih => exact inf_le_left.trans ih
  | meetR _ _ ih => exact inf_le_right.trans ih
  | join _ _ ih ih' => exact sup_le ih ih'
  | diff _ _ ih => exact sdiff_le.trans ih
  | swap _ ih =>
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨⟨x, y⟩, ⟨h1, h2⟩, q, hc, h3, h4⟩
    obtain rfl := ih _ _ hc
    simp_all [Tm.den, graph]

variable {A B : Obj} (ρ : Val)

/-- **Meet as a pair test**: `⟨𝟙, s⟩ ≫ c ≫ π₂` is `s ∩ π₁° c π₂` for a coreflexive `c`. -/
theorem Tm.onPairs_den (s : Tm A B) (c : Tm (.prod A B) (.prod A B)) (hc : c.den ρ ≤ 𝟙 _) :
    (onPairs s c).den ρ = s.den ρ ⊓ ((graph Prod.fst)° ≫ c.den ρ ≫ graph Prod.snd) := by
  funext a b; apply propext
  simp only [onPairs, Tm.den, Relation.Comp, rpair, graph, Function.flip_def, Pi.inf_apply, inf_Prop_eq]
  constructor
  · rintro ⟨⟨a', x⟩, ⟨rfl, hs⟩, q, hq, rfl⟩
    obtain rfl := hc _ _ hq
    exact ⟨hs, _, rfl, _, hq, rfl⟩
  · rintro ⟨hs, p, rfl, q, hq, rfl⟩
    obtain rfl := hc _ _ hq
    exact ⟨_, ⟨rfl, hs⟩, _, hq, rfl⟩

/-- **Difference as a pair test**: `⟨𝟙, s⟩ ≫ (𝟙 − c) ≫ π₂` is `s − π₁° c π₂` for a coreflexive `c`. -/
theorem Tm.onPairs_diff_den (s : Tm A B) (c : Tm (.prod A B) (.prod A B)) (hc : c.den ρ ≤ 𝟙 _) :
    (onPairs s (.diff .id c)).den ρ = sdiff (s.den ρ) ((graph Prod.fst)° ≫ c.den ρ ≫ graph Prod.snd) := by
  funext a b; apply propext
  simp only [onPairs, Tm.den, Relation.Comp, rpair, graph, Function.flip_def, Pi.sdiff_apply, sdiff_eq,
    compl_iff_not, inf_Prop_eq]
  constructor
  · rintro ⟨⟨a', x⟩, ⟨rfl, hs⟩, q, ⟨rfl, hn⟩, rfl⟩
    refine ⟨hs, ?_⟩
    rintro ⟨p, rfl, q, hq, he⟩
    obtain rfl := hc _ _ hq
    obtain ⟨p1, p2⟩ := p
    simp only at he; subst he; exact hn hq
  · rintro ⟨hs, hn⟩
    exact ⟨(a, b), ⟨rfl, hs⟩, (a, b), ⟨rfl, fun hq => hn ⟨_, rfl, _, hq, rfl⟩⟩, rfl⟩

/-- **`τ(t)` reads back as `t`**: `π₁° ≫ τ(t) ≫ π₂ = t`. -/
theorem Tm.pairTest_back (t : Tm A B) :
    (graph Prod.fst)° ≫ (pairTest t).den ρ ≫ graph Prod.snd = t.den ρ := by
  funext a b; apply propext
  simp only [pairTest, Tm.dom_den, Tm.den, Relation.Comp, graph, flip, Function.flip_def, Pi.inf_apply,
    inf_Prop_eq]
  constructor
  · rintro ⟨p, rfl, q, ⟨rfl, r, h1, h2⟩, rfl⟩
    obtain ⟨x, y⟩ := p
    simp_all
  · intro h
    exact ⟨(a, b), rfl, (a, b), ⟨rfl, b, ⟨rfl, a, rfl, h⟩, rfl, a, rfl, h⟩, rfl⟩

/-! ### Reading back the shapes `test` builds -/

section back
variable {α β γ : Type}

/-- A coreflexive on pairs reads back as its diagonal: `π₁° C π₂` relates `a` to `b` when `C` keeps `(a, b)`. -/
theorem back_iff {C : _root_.Rel (α × β) (α × β)} (hC : C ≤ 𝟙 _) (a : α) (b : β) :
    ((graph Prod.fst)° ≫ C ≫ graph Prod.snd) a b ↔ C (a, b) (a, b) := by
  simp only [Relation.Comp, graph, flip]
  constructor
  · rintro ⟨p, rfl, q, hq, rfl⟩; obtain rfl := hC _ _ hq; exact hq
  · exact fun h => ⟨(a, b), rfl, (a, b), h, rfl⟩

/-- `𝟙`, `test`'s `⊤`, reads back as `⊤`. -/
theorem id_back : (graph Prod.fst)° ≫ 𝟙 (α × β) ≫ graph Prod.snd = ⊤ := by
  funext a b; exact propext ((back_iff le_rfl a b).trans (iff_true_intro rfl))

/-- Coreflexives meet as their read-backs. -/
theorem inf_back {C D : _root_.Rel (α × β) (α × β)} (hC : C ≤ 𝟙 _) (hD : D ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ (C ⊓ D) ≫ graph Prod.snd =
      ((graph Prod.fst)° ≫ C ≫ graph Prod.snd) ⊓ ((graph Prod.fst)° ≫ D ≫ graph Prod.snd) := by
  funext a b; apply propext
  simp only [Pi.inf_apply, inf_Prop_eq, back_iff (inf_le_left.trans hC), back_iff hC, back_iff hD]

/-- Coreflexives join as their read-backs. -/
theorem sup_back {C D : _root_.Rel (α × β) (α × β)} (hC : C ≤ 𝟙 _) (hD : D ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ (C ⊔ D) ≫ graph Prod.snd =
      ((graph Prod.fst)° ≫ C ≫ graph Prod.snd) ⊔ ((graph Prod.fst)° ≫ D ≫ graph Prod.snd) := by
  funext a b; apply propext
  simp only [Pi.sup_apply, sup_Prop_eq, back_iff (sup_le hC hD), back_iff hC, back_iff hD]

/-- Coreflexives subtract as their read-backs. -/
theorem sdiff_back {C D : _root_.Rel (α × β) (α × β)} (hC : C ≤ 𝟙 _) (hD : D ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ sdiff C D ≫ graph Prod.snd =
      sdiff ((graph Prod.fst)° ≫ C ≫ graph Prod.snd) ((graph Prod.fst)° ≫ D ≫ graph Prod.snd) := by
  funext a b; apply propext
  simp only [Pi.sdiff_apply, back_iff (sdiff_le.trans hC), back_iff hC, back_iff hD]

end back

variable {C M : Obj}

/-- `τ(R°) = swap τ(R) swap` reads back as the converse. -/
theorem Tm.swap_back (c : Tm (.prod A B) (.prod A B)) (hc : c.den ρ ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ (Tm.comp swapTm (.comp c swapTm)).den ρ ≫ graph Prod.snd =
      ((graph Prod.fst)° ≫ c.den ρ ≫ graph Prod.snd)° := by
  funext b a; apply propext
  simp only [swapTm, Tm.den, Relation.Comp, rpair, graph, flip]
  constructor
  · rintro ⟨⟨p1, p2⟩, rfl, ⟨q1, q2⟩, ⟨⟨r1, r2⟩, ⟨h1, h2⟩, t, ht, h3, h4⟩, rfl⟩
    obtain rfl := hc _ _ ht
    simp only at *; subst_vars; exact ⟨_, rfl, _, ht, rfl⟩
  · rintro ⟨p, h1, t, ht, h2⟩
    obtain rfl := hc _ _ ht
    subst h1 h2; exact ⟨(p.2, p.1), rfl, (p.2, p.1), ⟨p, ⟨rfl, rfl⟩, p, ht, rfl, rfl⟩, rfl⟩

/-- `τ(P T) = dom(⟨π₁P, π₂⟩ τ(T))`, `P` run, reads back as `P` then `T`'s read-back. -/
theorem Tm.testPre_back (t : Tm A M) (c : Tm (.prod M B) (.prod M B)) (hc : c.den ρ ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ (Tm.dom (.comp (.pair (.comp .outl t) .outr) c)).den ρ ≫ graph Prod.snd =
      t.den ρ ≫ (graph Prod.fst)° ≫ c.den ρ ≫ graph Prod.snd := by
  funext a b; apply propext
  rw [back_iff (by rw [Tm.dom_den]; exact inf_le_left)]
  simp only [Tm.dom_den, Tm.den, Relation.Comp, rpair, graph, flip, Function.flip_def, Pi.inf_apply, inf_Prop_eq]
  constructor
  · rintro ⟨-, y, ⟨⟨m, b'⟩, ⟨⟨_, rfl, hm⟩, rfl⟩, hq⟩, -⟩
    obtain rfl := hc _ _ hq; exact ⟨m, hm, _, rfl, _, hq, rfl⟩
  · rintro ⟨m, hm, p, rfl, q, hq, rfl⟩
    obtain rfl := hc _ _ hq
    exact ⟨trivial, p, ⟨p, ⟨⟨_, rfl, hm⟩, rfl⟩, hq⟩, p, ⟨⟨_, rfl, hm⟩, rfl⟩, hq⟩

/-- `τ(T Q) = dom(⟨π₁, π₂v⟩ τ(T))`, `v` the converse of `Q` run on demand, reads back as `T`'s read-back then
    `v°`. -/
theorem Tm.testPost_back (v : Tm B M) (c : Tm (.prod A M) (.prod A M)) (hc : c.den ρ ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ (Tm.dom (.comp (.pair .outl (.comp .outr v)) c)).den ρ ≫ graph Prod.snd =
      ((graph Prod.fst)° ≫ c.den ρ ≫ graph Prod.snd) ≫ (v.den ρ)° := by
  funext a b; apply propext
  rw [back_iff (by rw [Tm.dom_den]; exact inf_le_left)]
  simp only [Tm.dom_den, Tm.den, Relation.Comp, rpair, graph, flip, Function.flip_def, Pi.inf_apply, inf_Prop_eq]
  constructor
  · rintro ⟨-, y, ⟨⟨a', m⟩, ⟨rfl, _, rfl, hm⟩, hq⟩, -⟩
    obtain rfl := hc _ _ hq; exact ⟨m, ⟨_, rfl, _, hq, rfl⟩, hm⟩
  · rintro ⟨m, ⟨p, rfl, q, hq, rfl⟩, hm⟩
    obtain rfl := hc _ _ hq
    exact ⟨trivial, p, ⟨p, ⟨rfl, _, rfl, hm⟩, hq⟩, p, ⟨rfl, _, rfl, hm⟩, hq⟩

/-- `τ(R/S) = divTest τ(R) S` reads back as `R/S`. -/
theorem Tm.divTest_back (c : Tm (.prod A C) (.prod A C)) (s : Tm B C) (hc : c.den ρ ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ (divTest c s).den ρ ≫ graph Prod.snd =
      ((graph Prod.fst)° ≫ c.den ρ ≫ graph Prod.snd) / s.den ρ := by
  funext a b; apply propext
  rw [back_iff (by simp only [divTest, Tm.den]; exact sdiff_le), Core.Rel.rdiv_apply]
  simp only [divTest, Tm.dom_den, Tm.den, Relation.Comp, rpair, graph, flip, Function.flip_def,
    Pi.sdiff_apply, Pi.inf_apply, inf_Prop_eq, sdiff_eq, Pi.compl_apply, compl_iff_not, true_and, not_exists, not_and]
  constructor
  · intro h z hz; by_contra hn
    have hn' : ¬ c.den ρ (a, z) (a, z) := fun hq => hn ⟨_, rfl, _, hq, rfl⟩
    exact h _ ⟨(a, z), ⟨rfl, b, rfl, hz⟩, rfl, hn'⟩ (a, z) ⟨rfl, b, rfl, hz⟩ rfl hn'
  · intro h x ⟨y, ⟨h1, b', hb', hz⟩, hyx, hn⟩ _ _ _ _
    subst hyx hb'
    obtain ⟨p, hp, q, hq, hzq⟩ := h _ hz
    obtain rfl := hc _ _ hq
    obtain rfl : y = p := Prod.ext (h1.trans hp) hzq
    exact hn hq

/-- `τ(R\S) = 𝟙 − dom(⟨π₁v, π₂⟩(𝟙 − τ(S)))`, `v` the converse of `R` run on demand, reads back as `v° \ S`. -/
theorem Tm.ldivTest_back (v : Tm B A) (c : Tm (.prod A C) (.prod A C)) (hc : c.den ρ ≤ 𝟙 _) :
    (graph Prod.fst)° ≫ (Tm.diff .id (.dom (.comp (.pair (.comp .outl v) .outr) (.diff .id c)))).den ρ ≫
      graph Prod.snd = Core.Rel.ldiv (v.den ρ)° ((graph Prod.fst)° ≫ c.den ρ ≫ graph Prod.snd) := by
  funext b z; apply propext
  rw [back_iff (by simp only [Tm.den]; exact sdiff_le), Core.Rel.ldiv_apply]
  simp only [Tm.dom_den, Tm.den, Relation.Comp, rpair, graph, flip, Function.flip_def,
    Pi.sdiff_apply, Pi.inf_apply, inf_Prop_eq, sdiff_eq, Pi.compl_apply, compl_iff_not, true_and, not_exists, not_and]
  constructor
  · intro h a ha; by_contra hn
    have hn' : ¬ c.den ρ (a, z) (a, z) := fun hq => hn ⟨_, rfl, _, hq, rfl⟩
    exact h _ ⟨(a, z), ⟨⟨b, rfl, ha⟩, rfl⟩, rfl, hn'⟩ (a, z) ⟨⟨b, rfl, ha⟩, rfl⟩ rfl hn'
  · intro h x ⟨y, ⟨⟨b', hb', ha⟩, hz⟩, hyx, hn⟩ _ _ _ _
    subst hyx hb'
    obtain ⟨p, hp, q, hq, hzq⟩ := h _ ha
    obtain rfl := hc _ _ hq
    obtain rfl : y = p := Prod.ext hp (hz.trans hzq)
    exact hn hq

end Rel.Lang
