import Rel.Lang.Laws.AopS2_10
import Rel.Lang.Laws.AopA5_7_ListBeads
import Rel.Lang.PreludeHead

/-! # Laws of freyd §7.5 `AOP/A7_5_Van.lean`, on the concrete core

`Rel.Lang.Tm.<name>_den` is the law of the freyd declaration `<name>` read off `Tm.den`; `Rel/Programs/Aop/A7_5_Van.lean`
states it as `theorem <name> … by Rel.Lang.Tm.<name>_den`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- The prelude's `R ⇒ S` as the elaborator emits it: `∼R ∪ S` expanded (rule L), `⊤` onto the universe `𝟙`. -/
abbrev Tm.implC {A B : Obj} (R S : Tm A B) : Tm A B :=
  (((Tm.id : Tm B B).top : Tm A B).diff R).join S

theorem Tm.implC_den {A B : Obj} (R S : Tm A B) (ρ : Val)
    (a : Obj.El A) (b : Obj.El B) : (Tm.implC R S).den ρ a b ↔ (¬ R.den ρ a b ∨ S.den ρ a b) := by
  simp [Tm.den, Tm.argDen, Val.args, Val.bind, Core.Rel.diff_apply, Core.Rel.union_apply, Core.Rel.comp_apply]

/-- `R;H ≤ R` for `R;H ≜ R ∩ (R° ⇒ H)`. -/
theorem Tm.rh_le_r_den {A : Obj} {R H : Tm A A} (ρ : Val) :
    (Tm.meet R (Tm.implC R.conv H)).den ρ ≤ R.den ρ :=
  fun a b h => (show _ ∧ _ from h).1

/-- `R ∩ H ≤ R;H`. -/
theorem Tm.inter_le_rh_den {A : Obj} {R H : Tm A A} (ρ : Val) :
    (Tm.meet R H).den ρ ≤ (Tm.meet R (Tm.implC R.conv H)).den ρ :=
  fun a b h => by
    obtain ⟨hr, hh⟩ := (show _ ∧ _ from h)
    exact ⟨hr, (Tm.implC_den R.conv H ρ a b).2 (Or.inr hh)⟩

/-- `(𝟙×R)(T×𝟙)K = (T×R)K`: the two products act on disjoint halves of the pair. -/
theorem Tm.new_eq_cons_den {X Y Z V W : Obj} {T : Tm X V} {R : Tm Y Z} {K : Tm (.prod V Z) W} (ρ : Val) :
    (Tm.comp (Tm.pair (Tm.comp Tm.outl Tm.id) (Tm.comp Tm.outr R))
      (Tm.comp (Tm.pair (Tm.comp Tm.outl T) (Tm.comp Tm.outr Tm.id)) K)).den ρ =
    (Tm.comp (Tm.pair (Tm.comp Tm.outl T) (Tm.comp Tm.outr R)) K).den ρ := by
  refine Core.Rel.ext fun xy w => ?_
  simp only [Tm.den]
  obtain ⟨x, y⟩ := xy
  simp only [Core.Rel.rpair, Relation.Comp, Core.Rel.graph]
  simp [Prod.exists]
  constructor
  · rintro ⟨b, hR, a, hT, hk⟩
    exact ⟨a, b, ⟨hT, hR⟩, hk⟩
  · rintro ⟨a, b, ⟨hT, hR⟩, hk⟩
    exact ⟨b, hR, a, hT, hk⟩

/-- `(𝟙×R)K ≤ K R` for `R = ℓ O ℓ°` (B&dM p.186, `cons` monotonic on `R = length ≤ length°`), stated for any map `ℓ`
    (entire, simple) that `K` sends to the `u`-image of `ℓ` of its second component (`K ℓ = π₂ ℓ u`), `u` entire and
    `O`-monotone (`u° O u ≤ O`); the book's case is `ℓ = length`, `u = succ`, `O = ≤`. -/
theorem Tm.cons_mono_r_den {L G V : Obj} {K : Tm (.prod V L) L} {l : Tm L G} {O u : Tm G G} (ρ : Val)
    (ha : (Tm.comp (Tm.comp Tm.outr l) u).den ρ ≤ (Tm.comp K l).den ρ)
    (hb' : (Tm.comp K l).den ρ ≤ (Tm.comp (Tm.comp Tm.outr l) u).den ρ)
    (hb : (Tm.comp (Tm.comp u.conv O) u).den ρ ≤ O.den ρ)
    (hu : (Tm.dom u).den ρ = (Tm.id (A := G)).den ρ)
    (hl : (Tm.dom l).den ρ = (Tm.id (A := L)).den ρ)
    (hs : (Tm.comp l.conv l).den ρ ≤ (Tm.id (A := G)).den ρ) :
    (Tm.comp (Tm.pair (Tm.comp Tm.outl Tm.id) (Tm.comp Tm.outr (Tm.comp (Tm.comp l O) l.conv))) K).den ρ ≤
      (Tm.comp K (Tm.comp (Tm.comp l O) l.conv)).den ρ := by
  have eu := Tm.entire_of_dom hu
  have el := Tm.entire_of_dom hl
  have sl := fun_of_simple hs
  refine fun sx w h => ?_
  obtain ⟨s, x⟩ := sx
  simp [Tm.den, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, flip, Function.flip_def, Prod.exists] at h ha hb hb' ⊢
  obtain ⟨y, ⟨n0, ⟨m, hm, hO⟩, hy⟩, hK⟩ := h
  obtain ⟨m', hu1⟩ := eu m
  obtain ⟨v, hlw⟩ := el w
  obtain ⟨c, hKc, hlc⟩ := ha (s, x) m' ⟨m, ⟨x, rfl, hm⟩, hu1⟩
  obtain ⟨g, ⟨y', rfl, hyg⟩, hug⟩ := hb' (s, y) v ⟨w, hK, hlw⟩
  obtain rfl := sl hyg hy
  have hO' := hb m' v ⟨g, ⟨m, hu1, hO⟩, hug⟩
  exact ⟨c, hKc, v, ⟨m', hlc, hO'⟩, hlw⟩

/-- **(7.18)** `(𝟙×T) new ≤ new H` for `H = at(0) prefix° at(0)° ∪ X`, any `T` and `X`: both sides open the segment `[a]`
    of their own, so the two first segments are equal and the first branch of `H` holds by `prefix` reflexive. -/
theorem Tm.van718_den {B : Obj} {T X : Tm (.arr (.arr B)) (.arr (.arr B))}
    (ρ : Val) :
    (Tm.comp (Tm.pair (Tm.comp Tm.outl Tm.id) (Tm.comp Tm.outr T))
      (Tm.comp (Tm.pair (Tm.comp Tm.outl (Tm.prim (rowOf "τ") : Tm B (.arr B))) (Tm.comp Tm.outr Tm.id))
        (Tm.prim (rowOf "cons") : Tm (.prod (.arr B) (.arr (.arr B))) (.arr (.arr B))))).den ρ ≤
    (Tm.comp (Tm.comp (Tm.pair (Tm.comp Tm.outl (Tm.prim (rowOf "τ") : Tm B (.arr B))) (Tm.comp Tm.outr Tm.id))
        (Tm.prim (rowOf "cons") : Tm (.prod (.arr B) (.arr (.arr B))) (.arr (.arr B))))
      (Tm.join (Tm.comp (Tm.comp (Tm.headAt (B := .arr B))
        (Tm.conv (Tm.comp Tm.id (Tm.prim (rowOf "prefix") : Tm (.arr B) (.arr B)))))
        (Tm.headConvBody (B := .arr B))) X)).den ρ := by
  refine fun p r h => ?_
  obtain ⟨a, x⟩ := p
  simp only [Tm.den, Relation.Comp, Pi.sup_apply, sup_Prop_eq, Core.Rel.rpair, Core.Rel.graph, flip, Function.flip_def, Prim.den_tau, Prim.den_cons, Prod.exists] at h ⊢
  obtain ⟨a1, y, ⟨⟨a2, h1, h2⟩, x2, h3, hT⟩, a3, b1, ⟨⟨a4, h4, h5⟩, x3, h6, h7⟩, h8⟩ := h
  obtain rfl := h1.symm
  obtain rfl := h2
  obtain rfl := h3.symm
  obtain rfl := h4.symm
  obtain rfl := h5
  obtain rfl := h6.symm
  obtain rfl := h7
  obtain rfl := h8
  exact ⟨[a] :: x, ⟨[a], x, ⟨⟨a, rfl, rfl⟩, x, rfl, rfl⟩, rfl⟩, Or.inl ⟨[a],
    ⟨[a], (Tm.headAt_den ρ _ _).2 ⟨by simp, rfl⟩, [a], rfl,
      (Tm.prefixRow_iff ρ [a] [a]).2 (List.prefix_refl _)⟩,
    (Tm.headConvBody_den _ [a] ([a] :: y)).2 ⟨by simp, rfl⟩⟩⟩

end Rel.Lang
