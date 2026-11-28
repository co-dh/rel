import Rel.Lang.PreludeDfn
import Rel.RepSymRank

/-! # `∀_f` as `¬∃¬` (T5): the prelude `all` text against the Core `every`

`Tm.allDef f P = ran(f) − ran((dom(f) − P) f)` is `ran f ∩ ∀_f(P)`; the step from "no failing preimage" to "every
preimage is in `P`" is classical, so this lives outside `Rel.Core`. -/

namespace Rel.Lang
open Rel.Core.Rel (every)
open scoped Rel.Core.Rel

/-- The failing part `ran((dom(f) − P) f)` at a pair: `b` has a preimage `m` of `f` outside `P`. `Tm.den` is unfolded
    by `show`-style defeq so that `dom` and `ran` go through their own lemmas, not through the row match. -/
theorem Tm.allDef_fail_den (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (b b' : B.El) :
    (Tm.ran (.comp (.diff (.dom f) P) f)).den ρ b b' ↔ b = b' ∧ ∃ m, (∃ y, f.den ρ m y) ∧ ¬P.den ρ m m ∧ f.den ρ m b := by
  rw [Tm.ran_den']
  refine and_congr Iff.rfl ⟨fun ⟨m, k, hd, hf⟩ => ?_, fun ⟨m, ⟨y, hy⟩, hP, hf⟩ => ?_⟩
  · obtain ⟨rfl, y, hy⟩ := (Tm.dom_den' ρ f m k).1 hd.1
    have hP : ¬P.den ρ m m := hd.2
    exact ⟨m, ⟨y, hy⟩, hP, hf⟩
  · exact ⟨m, m, ⟨(Tm.dom_den' ρ f m m).2 ⟨rfl, y, hy⟩, hP⟩, hf⟩

/-- `all(f, P) = (𝟙 ∩ f° f) ∩ ∀_f(P)` for a coreflexive `P`: the `b` with some preimage, all of whose preimages lie
    in `P` (`𝟙 ∩ f° f` is `ran f`). -/
theorem Tm.allDef_den (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (hP : ∀ x y, P.den ρ x y → x = y) :
    (Tm.allDef f P).den ρ = (Core.Rel.id _ ∩ (f.den ρ)° ≫ f.den ρ) ∩ every (f.den ρ) (P.den ρ) := by
  funext b b'; apply propext
  have h : (Tm.allDef f P).den ρ b b' ↔ (Tm.ran f).den ρ b b' ∧ ¬(Tm.ran (.comp (.diff (.dom f) P) f)).den ρ b b' :=
    Iff.rfl
  rw [h, Tm.allDef_fail_den, Tm.ran_den']
  simp only [every, Core.Rel.inter, Core.Rel.comp, Core.Rel.recip, Core.Rel.ldiv_apply, Core.Rel.id]
  constructor
  · rintro ⟨⟨rfl, a, ha⟩, hn⟩
    refine ⟨⟨rfl, a, ha, ha⟩, rfl, fun x hx => ⟨x, ?_, hx⟩⟩
    refine Classical.byContradiction fun hPx => ?_
    exact hn ⟨rfl, x, ⟨_, hx⟩, hPx, hx⟩
  · rintro ⟨⟨rfl, a, ha, _⟩, -, hall⟩
    refine ⟨⟨rfl, a, ha⟩, ?_⟩
    rintro ⟨-, x, -, hnP, hx⟩
    obtain ⟨c, hc, -⟩ := hall x hx
    exact hnP (by obtain rfl := hP _ _ hc; exact hc)

/-- The `\` text inside a universe `U ⊒ ran f` is the prelude `all`: `ran(f) ∩ (f \ P f)` within `U`. -/
theorem Tm.allDef_ldiv_den (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (U : Tm B B)
    (hP : ∀ x y, P.den ρ x y → x = y) :
    (Tm.meet (Tm.ran f) (Tm.ldiv f (Tm.comp P f) U U)).den ρ = (Tm.allDef f P).den ρ := by
  funext b b'; apply propext
  have h : (Tm.allDef f P).den ρ b b' ↔ (Tm.ran f).den ρ b b' ∧ ¬(Tm.ran (.comp (.diff (.dom f) P) f)).den ρ b b' :=
    Iff.rfl
  have h2 : (Tm.meet (Tm.ran f) (Tm.ldiv f (Tm.comp P f) U U)).den ρ b b' ↔
      (Tm.ran f).den ρ b b' ∧ ldivDen (f.den ρ) (P.den ρ ≫ f.den ρ) (U.den ρ) (U.den ρ) b b' := Iff.rfl
  rw [h, h2, Tm.allDef_fail_den, Tm.ran_den', ldivDen_iff]
  simp only [Core.Rel.comp]
  constructor
  · rintro ⟨⟨rfl, a, ha⟩, hall, -⟩
    refine ⟨⟨rfl, a, ha⟩, ?_⟩
    rintro ⟨-, x, -, hnP, hx⟩
    obtain ⟨c, hc, -⟩ := hall x hx
    exact hnP (by obtain rfl := hP _ _ hc; exact hc)
  · rintro ⟨⟨rfl, a, ha⟩, hn⟩
    refine ⟨⟨rfl, a, ha⟩, fun x hx => ⟨x, ?_, hx⟩, Or.inl ⟨a, ha⟩⟩
    refine Classical.byContradiction fun hPx => ?_
    exact hn ⟨rfl, x, ⟨_, hx⟩, hPx, hx⟩

/-! ## T1′–T4′: the Core adjunction laws on the prelude `pullDef`, `anyDef` -/

/-- A `∀ x y, … → x = y` hypothesis is `⊑ 𝟙`. -/
theorem le_id_of_corefl {A : Obj} {R : Core.Rel A.El A.El} (h : ∀ x y, R x y → x = y) : R ⊑ 𝟙 A.El :=
  Core.Rel.le_iff.2 fun a b hab => h a b hab

/-- T1′ `f* ⊣ ∀_f`: `pull(f, X) ⊑ P ↔ X ⊑ ∀_f(P)` for coreflexives `X`, `P`. -/
theorem Tm.pullDef_le_iff (ρ : Val) {A B : Obj} (f : Tm A B) (X : Tm B B) (P : Tm A A)
    (hX : ∀ x y, X.den ρ x y → x = y) (hP : ∀ x y, P.den ρ x y → x = y) :
    Core.Rel.le ((Tm.pullDef f X).den ρ) (P.den ρ) ↔ Core.Rel.le (X.den ρ) (every (f.den ρ) (P.den ρ)) := by
  rw [Tm.pullDef_den ρ f X hX]
  exact Core.Rel.pull_le_iff_le_every (le_id_of_corefl hX) (le_id_of_corefl hP)

/-- T2′ `∃_f ⊣ f*`: `any(f, P) ⊑ Q ↔ P ⊑ pull(f, Q)` for simple `f` and a coreflexive `P` inside the domain of `f`. -/
theorem Tm.anyDef_le_iff (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (Q : Tm B B)
    (hP : ∀ x y, P.den ρ x y → x = y) (hf : ∀ a b c, f.den ρ a b → f.den ρ a c → b = c)
    (hd : ∀ a, P.den ρ a a → ∃ b, f.den ρ a b) :
    Core.Rel.le ((Tm.anyDef f P).den ρ) (Q.den ρ) ↔ Core.Rel.le (P.den ρ) (Core.Rel.pull (f.den ρ) (Q.den ρ)) := by
  rw [Tm.anyDef_den ρ f P hP]
  refine Core.Rel.any_le_iff_le_pull (le_id_of_corefl hP)
    (Core.Rel.le_iff.2 fun b c ⟨a, h1, h2⟩ => hf a b c h1 h2) (Core.Rel.le_iff.2 fun a a' ha => ?_)
  obtain rfl := hP a a' ha
  obtain ⟨b, hb⟩ := hd a ha
  exact ⟨b, hb, hb⟩

/-- T3′ Frobenius: `any(f, P ∩ pull(f, Q)) = any(f, P) ∩ Q` for simple `f` and coreflexive `P`, `Q`. -/
theorem Tm.anyDef_inter_pullDef (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (Q : Tm B B)
    (hP : ∀ x y, P.den ρ x y → x = y) (hQ : ∀ x y, Q.den ρ x y → x = y)
    (hf : ∀ a b c, f.den ρ a b → f.den ρ a c → b = c) :
    (Tm.anyDef f (Tm.meet P (Tm.pullDef f Q))).den ρ = (Tm.meet (Tm.anyDef f P) Q).den ρ := by
  have hpq : ∀ x y, (Tm.meet P (Tm.pullDef f Q)).den ρ x y → x = y := fun x y h => hP x y h.1
  rw [Tm.anyDef_den ρ f _ hpq]
  show Core.Rel.any _ (P.den ρ ∩ (Tm.pullDef f Q).den ρ) = (Tm.anyDef f P).den ρ ∩ Q.den ρ
  rw [Tm.pullDef_den ρ f Q hQ, Tm.anyDef_den ρ f P hP]
  exact Core.Rel.any_inter_pull (Core.Rel.le_iff.2 fun b c ⟨a, h1, h2⟩ => hf a b c h1 h2) (le_id_of_corefl hP)

/-- T3′ in program form: `any(c, pull(c, Q)) = ran(c) ∩ Q` for simple `c` and coreflexive `Q`. -/
theorem Tm.anyDef_pullDef (ρ : Val) {A B : Obj} (c : Tm A B) (Q : Tm B B)
    (hQ : ∀ x y, Q.den ρ x y → x = y) (hc : ∀ a b b', c.den ρ a b → c.den ρ a b' → b = b') :
    (Tm.anyDef c (Tm.pullDef c Q)).den ρ = (Tm.meet (Tm.ran c) Q).den ρ := by
  have hpull : ∀ x y, (Tm.pullDef c Q).den ρ x y → x = y := fun x y h => by
    rw [Tm.pullDef_den ρ c Q hQ] at h; exact h.1
  have hs : (c.den ρ)° ≫ c.den ρ ⊑ 𝟙 B.El := Core.Rel.le_iff.2 fun b b' ⟨a, h1, h2⟩ => hc a b b' h1 h2
  have h := Core.Rel.any_inter_pull (P := 𝟙 A.El) (Q := Q.den ρ) hs (Core.Rel.le_refl _)
  have e : 𝟙 A.El ∩ Core.Rel.pull (c.den ρ) (Q.den ρ) = Core.Rel.pull (c.den ρ) (Q.den ρ) :=
    Core.Rel.ext fun _ _ => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [Tm.anyDef_den ρ c _ hpull, Tm.pullDef_den ρ c Q hQ, ← e, h]
  show _ = (Tm.ran c).den ρ ∩ Q.den ρ
  rw [Tm.ran_den ρ c]
  simp only [Core.Rel.any, Core.Rel.id_comp, Core.Rel.comp_id, Core.Rel.recip_recip]

/-- T4′ `∃_{f g} = ∃_g ∃_f` for a coreflexive `P`. -/
theorem Tm.anyDef_comp (ρ : Val) {A B C : Obj} (f : Tm A B) (g : Tm B C) (P : Tm A A)
    (hP : ∀ x y, P.den ρ x y → x = y) :
    (Tm.anyDef (.comp f g) P).den ρ = (Tm.anyDef g (Tm.anyDef f P)).den ρ := by
  have h1 : ∀ x y, (Tm.anyDef f P).den ρ x y → x = y := fun x y h => by
    rw [Tm.anyDef_den ρ f P hP] at h; exact h.1
  rw [Tm.anyDef_den ρ _ P hP, Tm.anyDef_den ρ g _ h1, Tm.anyDef_den ρ f P hP]
  exact Core.Rel.any_comp _ _ _ (le_id_of_corefl hP)

/-- T4′ `f g`-pullback `= f*(g*(Q))` for a coreflexive `Q`. -/
theorem Tm.pullDef_comp (ρ : Val) {A B C : Obj} (f : Tm A B) (g : Tm B C) (Q : Tm C C)
    (hQ : ∀ x y, Q.den ρ x y → x = y) :
    (Tm.pullDef (.comp f g) Q).den ρ = (Tm.pullDef f (Tm.pullDef g Q)).den ρ := by
  have h1 : ∀ x y, (Tm.pullDef g Q).den ρ x y → x = y := fun x y h => by
    rw [Tm.pullDef_den ρ g Q hQ] at h; exact h.1
  rw [Tm.pullDef_den ρ _ Q hQ, Tm.pullDef_den ρ f _ h1, Tm.pullDef_den ρ g Q hQ]
  exact Core.Rel.pull_comp _ _ _ (le_id_of_corefl hQ)

/-! ## The laws as a program states them (P1, P2)

A program writes `all(f, P)` as the prelude call node: the body `Tm.allDef (var 2) (var 3)` given `f`, `P` (`Tm.call`
under two `Tm.arg`s), and a premise `P ⊑ 𝟙` on an object with a universe closes `𝟙` on it, `uni(U) 𝟙`. The theorems
below are stated at exactly that shape, so `theorem … if P ⊑ 𝟙 then … by` cites them. -/

/-- A premise `R ⊑ uni(U) 𝟙` (`R ⊑ 𝟙` closed on a universe) makes `R` coreflexive. -/
theorem corefl_of_le_uni {A : Obj} {m : USize} {U : Vals A m} {ρ : Val} {R : Tm A A}
    (h : Core.Rel.le (R.den ρ) ((Tm.comp (.uni U) .id).den ρ)) : ∀ x y, R.den ρ x y → x = y := fun x y hxy => by
  obtain ⟨z, ⟨i, h1, h2⟩, h3⟩ := Core.Rel.le_iff.1 h x y hxy
  exact h1.trans (h2.symm.trans h3)

/-- T5's `\` corollary at a program's shape: `ran(f) ∩ (f \ (P f)) = all(f, P)` given `P ⊑ 𝟙` on `P`'s universe. -/
theorem Tm.allCall_ldiv_den {A B : Obj} {m : USize} {UA : Vals A m} {c : Lean.Name} {cv : Option Lean.Name}
    {os : List Obj} {f : Tm A B} {P : Tm A A} {U : Tm B B} (ρ : Val)
    (hP : Core.Rel.le (P.den ρ) ((Tm.comp (.uni UA) .id).den ρ)) :
    (Tm.meet (Tm.ran f) (Tm.ldiv f (Tm.comp P f) U U)).den ρ =
      (Tm.arg (Tm.arg (Tm.call [2, 3] c cv os (Tm.allDef (.var 2 : Tm A B) (.var 3))) f) P).den ρ := by
  -- the call's body read with `f`, `P` bound at `2`, `3` is `allDef f P`
  have e : (Tm.arg (Tm.arg (Tm.call [2, 3] c cv os (Tm.allDef (.var 2 : Tm A B) (.var 3))) f) P).den ρ =
      (Tm.allDef f P).den ρ := by simp [Tm.den, Tm.argDen, Val.args, Tm.allDef, Tm.ran, Tm.dom, Val.bind]
  rw [e]; exact Tm.allDef_ldiv_den ρ f P U (corefl_of_le_uni hP)

/-- T3′ at a program's shape: `any(c, pull(c, Q)) = ran(c) ∩ Q` given `Q ⊑ 𝟙` and `c° c ⊑ 𝟙` on `Q`'s universe. -/
theorem Tm.anyCall_pullCall_den {A B : Obj} {m : USize} {UB : Vals B m} {a p : Lean.Name} {acv pcv : Option Lean.Name}
    {aos pos : List Obj} {c : Tm A B} {Q : Tm B B} (ρ : Val)
    (hQ : Core.Rel.le (Q.den ρ) ((Tm.comp (.uni UB) .id).den ρ))
    (hc : Core.Rel.le ((Tm.comp (.conv c) c).den ρ) ((Tm.comp (.uni UB) .id).den ρ)) :
    (Tm.arg (Tm.arg (Tm.call [2, 3] a acv aos (Tm.anyDef (.var 2 : Tm A B) (.var 3))) c)
        (Tm.arg (Tm.arg (Tm.call [2, 3] p pcv pos (Tm.pullDef (.var 2 : Tm A B) (.var 3))) c) Q)).den ρ =
      (Tm.meet (Tm.ran c) Q).den ρ := by
  -- the two calls' bodies read with their arguments bound at `2`, `3` are `anyDef c (pullDef c Q)`
  have e : (Tm.arg (Tm.arg (Tm.call [2, 3] a acv aos (Tm.anyDef (.var 2 : Tm A B) (.var 3))) c)
      (Tm.arg (Tm.arg (Tm.call [2, 3] p pcv pos (Tm.pullDef (.var 2 : Tm A B) (.var 3))) c) Q)).den ρ =
      (Tm.anyDef c (Tm.pullDef c Q)).den ρ := by
    simp [Tm.den, Tm.argDen, Val.args, Tm.anyDef, Tm.pullDef, Tm.ran, Tm.dom, Val.bind]
  rw [e]
  exact Tm.anyDef_pullDef ρ c Q (corefl_of_le_uni hQ) fun x b b' h1 h2 => corefl_of_le_uni hc b b' ⟨x, h1, h2⟩

end Rel.Lang

