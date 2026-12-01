import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.Eunion
import Rel.Lang.PreludeSetify
import Rel.Lang.Laws.AopA7_2

/-! The two book laws of the cylinder on the power relator `P` (B&dM §7.4 pp.179-183), `N` the array and `P` the Egli-Milner
    relator `P(S) = (∋ S)/∋ ∩ ((∋ S°)/∋)°` of the program's definition, a set held as a strictly ascending array:

* `Tm.pEst_den`: `S S ⊑ S` gives `P(est(S)) est(S) ⊑ union est(S)`, `union = Λ(∋ ∋)`;
* `Tm.transLax_den`: `P(F(S)) trans ⊑ trans F(P(S))`, `trans = ⦇F(τ), zip F(cons setify)⦈` on the rows. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

variable {A B C : Obj}

/-- The Egli-Milner relator at arrays, `P(S) = (∋ S)/∋ ∩ ((∋ S°)/∋)°` as the program defines it. -/
def pDen (S : Core.Rel (Obj.El A) (Obj.El B)) : Core.Rel (Obj.El (.arr A)) (Obj.El (.arr B)) :=
  Core.Rel.rdiv (memDen ≫ S) memDen ∩ (Core.Rel.rdiv (memDen ≫ S°) memDen)°

/-- Pointwise: each member of the target has an `S`-preimage in the source, each member of the source an `S`-image in
    the target. -/
theorem pDen_iff (S : Core.Rel (Obj.El A) (Obj.El B)) (xs ys) :
    pDen S xs ys ↔ (∀ c ∈ ys, ∃ a ∈ xs, S a c) ∧ ∀ a ∈ xs, ∃ c ∈ ys, S a c := by
  simp only [pDen, Core.Rel.inter_apply, Core.Rel.recip_apply, Core.Rel.rdiv_apply, Core.Rel.comp_apply]
/-- The body of the program's `P(S) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°` at the term `S`, its converse written `T` (`𝟙 S` in a call, `S` where
    `P(S)` is inlined as an argument). -/
def Tm.pBody (S T : Tm A B) : Tm (.arr A) (.arr B) :=
  .meet (.rdiv (.comp .id (.comp .mem S)) (.comp .id .mem) .id .id)
    (.conv (.rdiv (.comp .id (.comp .mem (.conv T))) (.comp .id .mem) .id .id))

/-- The call of the program's `P(S)` (variable `k` the argument, constant `c` at objects `os`). -/
def Tm.pCall (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (S : Tm A B) : Tm (.arr A) (.arr B) :=
  .arg (.call [k] c cv os (Tm.pBody (.var k : Tm A B) (.comp .id (.var k)))) S

theorem Tm.pBody_den (ρ : Val) (S T : Tm A B) (hT : T.den ρ = S.den ρ) :
    (Tm.pBody S T).den ρ = pDen (S.den ρ) := by
  funext xs ys
  apply propext
  rw [pDen_iff]
  simp only [Tm.pBody, Tm.den, hT]
  constructor
  · rintro ⟨h1, h2⟩
    have hA := (rdivDen_iff.1 h1).1
    have hB := (rdivDen_iff.1 h2).1
    refine ⟨fun c hc => ?_, fun a ha => ?_⟩
    · obtain ⟨_, rfl, a, ha, hS⟩ := hA c ⟨ys, rfl, hc⟩
      exact ⟨a, ha, hS⟩
    · obtain ⟨_, rfl, c, hc, hS⟩ := hB a ⟨xs, rfl, ha⟩
      exact ⟨c, hc, hS⟩
  · rintro ⟨hA, hB⟩
    refine ⟨rdivDen_iff.2 ⟨fun c ⟨_, hm, hc⟩ => ?_, .inr ⟨⟨xs, rfl⟩, ⟨ys, rfl⟩⟩⟩,
      rdivDen_iff.2 ⟨fun a ⟨_, hm, ha⟩ => ?_, .inr ⟨⟨ys, rfl⟩, ⟨xs, rfl⟩⟩⟩⟩
    · subst hm
      obtain ⟨a, ha, hS⟩ := hA c hc
      exact ⟨xs, rfl, a, ha, hS⟩
    · subst hm
      obtain ⟨c, hc, hS⟩ := hB a ha
      exact ⟨ys, rfl, c, hc, hS⟩

/-- A call of the program's `P(S)` whose body names its parameter `var k` through any `T` meaning `var k`: the call is
    `𝟙 S` (`Tm.pCall`) where `P(S)` is called, `S` where its argument is itself a call's parameter. -/
theorem Tm.pCallAt_den (ρ : Val) {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (T : Tm A B)
    (hT : ∀ ρ, T.den ρ = (Tm.var k : Tm A B).den ρ) (S : Tm A B) :
    (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm A B) T)) S).den ρ = pDen (S.den ρ) := by
  simp only [Tm.den, Tm.argDen, Val.args]
  rw [Tm.pBody_den _ _ _ (hT _)]
  simp [Tm.den, Val.bind_apply]

theorem Tm.pCall_den (ρ : Val) {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (S : Tm A B) :
    (Tm.pCall k c cv os S).den ρ = pDen (S.den ρ) :=
  Tm.pCallAt_den ρ _ (fun _ => by simp [Tm.den, Core.Rel.id_comp]) S

/-- **`pEst`**: with `TQ` transitive, a member `b` of a `TQ`-extreme `ys` of the extremes of each `xs ∈ xss` is `TQ`-below
    every `c` of the union `z` of `xss`: `c` is in some `xs`, whose extreme `y ∈ ys` is `TQ`-below `c` and `b` is below `y`. -/
theorem pEst_den (TQ : Core.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B)))
    (htr : ∀ b c d, TQ (b, c) (b, c) → TQ (c, d) (c, d) → TQ (b, d) (b, d)) :
    pDen (estDen TQ) ≫ estDen TQ ⊑ lamDen (memDen ≫ memDen) ≫ estDen TQ := by
  refine Core.Rel.le_iff.2 ?_
  rintro xss b ⟨ys, hP, hb⟩
  obtain ⟨hP1, hP2⟩ := (pDen_iff _ _ _).1 hP
  obtain ⟨hby, hbmax⟩ := (estDen_iff' TQ ys b).1 hb
  obtain ⟨z, hz⟩ := lamDen_total (memDen ≫ memDen) xss xss.flatten
    (fun c ⟨xs, hxs, hc⟩ => List.mem_flatten.2 ⟨xs, hxs, hc⟩) (fun b c _ _ h => Obj.key_inj B b c h)
  obtain ⟨-, hzm⟩ := (lamDen_iff _ xss z).1 hz
  refine ⟨z, hz, (estDen_iff' _ _ _).2 ⟨?_, fun c hc hcb => ?_⟩⟩
  · obtain ⟨xs, hxs, hest⟩ := hP1 b hby
    exact (hzm b).2 ⟨xs, hxs, ((estDen_iff' _ _ _).1 hest).1⟩
  · obtain ⟨xs, hxs, hcx⟩ := (hzm c).1 hc
    obtain ⟨y, hy, hest⟩ := hP2 xs hxs
    obtain ⟨-, hymax⟩ := (estDen_iff' _ _ _).1 hest
    by_cases hcy : c = y
    · subst hcy; exact hbmax c hy hcb
    · by_cases hyb : y = b
      · subst hyb; exact hymax c hcx hcy
      · exact htr b y c (hbmax y hy hyb) (hymax c hcx hcy)

/-- `pEst` as the program elaborates it, `S` the variable `0` with `S S ⊑ S`: `P(est(S)) est(S) ⊑ union est(S)`. -/
theorem Tm.pEst_den {B : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val)
    (h : Core.Rel.le (Tm.den ρ ((Tm.var 0 : Tm B B).comp (Tm.var 0))) (Tm.den ρ (Tm.var 0 : Tm B B))) :
    Core.Rel.le
      (Tm.den ρ ((Tm.pCall k c cv os (Tm.est (pairTest (Tm.var 0 : Tm B B)))).comp (Tm.est (pairTest (Tm.var 0 : Tm B B)))))
      (Tm.den ρ ((Tm.lam (.comp .mem .mem) : Tm (.arr (.arr B)) (.arr B)).comp (Tm.est (pairTest (Tm.var 0 : Tm B B))))) := by
  have htr : ∀ b c d, (pairTest (Tm.var 0 : Tm B B)).den ρ (b, c) (b, c) →
      (pairTest (Tm.var 0 : Tm B B)).den ρ (c, d) (c, d) → (pairTest (Tm.var 0 : Tm B B)).den ρ (b, d) (b, d) :=
    fun b c d h1 h2 => (Tm.pairTest_den ρ _ b d).2 (Core.Rel.le_iff.1 h b d
      ⟨c, (Tm.pairTest_den ρ _ b c).1 h1, (Tm.pairTest_den ρ _ c d).1 h2⟩)
  have key := Rel.Lang.pEst_den ((pairTest (Tm.var 0 : Tm B B)).den ρ) htr
  simp only [Tm.den, Tm.pCall_den, Tm.est_den]
  exact key

/-- `fold1(w, S)` as a call whose arguments are the variables `k`, `k+1` (`Tm.fold1Call` is the case `k = 2`). -/
def Tm.fold1CallAt (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (w : Tm A B)
    (S : Tm (.prod A B) B) : Tm (.arr A) B :=
  .arg (.arg (.call [k, k + 1] c cv os
    (.comp (.foldr (Tm.ran (.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.inl : Tm .one (.sum .one B))))
      (.comp (.join (.comp (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inl))) .outl) (.var k : Tm A B))
        (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inr))) (.var (k + 1) : Tm (.prod A B) B))) .inr))
      (.conv .inr))) w) S

theorem Tm.fold1CallAt_den (ρ : Val) (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (w : Tm A B)
    (S : Tm (.prod A B) B) : (Tm.fold1CallAt k c cv os w S).den ρ = (Tm.fold1Of w S).den ρ := by
  simp only [Tm.fold1CallAt, Tm.fold1Of, Tm.fold1Step, Tm.ran, Tm.den, Tm.argDen, Val.args, ↓Tm.uni_one_comp,
    Core.Rel.comp_assoc]
  simp [Val.bind_apply, Val.bind_ne]

/-- `trans ≜ ⦇F(τ), zip F(cons setify)⦈` on the rows: the base `F(τ)` and the step `zip F(cons setify)`. -/
abbrev Tm.transW (B : Obj) : Tm (.arr B) (.arr (.arr B)) :=
  (Tm.prim mapRow : Tm (.arr B) (.arr (.arr B))).arg (Tm.prim (rowOf "τ") : Tm B (.arr B))
abbrev Tm.transS (B : Obj) : Tm (.prod (.arr B) (.arr (.arr B))) (.arr (.arr B)) :=
  (Tm.prim (rowOf "zip") : Tm (.prod (.arr B) (.arr (.arr B))) (.arr (.prod B (.arr B)))).comp
    ((Tm.prim mapRow : Tm (.arr (.prod B (.arr B))) (.arr (.arr B))).arg
      ((Tm.prim (rowOf "cons") : Tm (.prod B (.arr B)) (.arr B)).comp (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B))))

/-- The call of `trans` the program elaborates. -/
def Tm.transCall (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (B : Obj) :
    Tm (.arr (.arr B)) (.arr (.arr B)) := Tm.fold1CallAt k c cv os (Tm.transW B) (Tm.transS B)

/-- `F(τ)` wraps each element of a row alone. -/
theorem Tm.transW_den (ρ : Val) (ys : List B.El) (ws : List (List B.El)) :
    (Tm.transW B).den ρ ys ws ↔ ws = ys.map fun a => [a] := by
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_tau]
  exact mapDen_graph (A := B) (B := .arr B) (fun a => [a]) ys ws

/-- `zip F(cons setify)` on `(y, c)`: each position's elements joined as the set `setify (y[t] :: c[t])`. -/
theorem Tm.transS_den (ρ : Val) (y : List B.El) (c : List (List B.El)) (zs : List (List B.El)) :
    (Tm.transS B).den ρ (y, c) zs ↔ ∃ z, z = y.zip c ∧ mapDen (A := .prod B (.arr B)) (B := .arr B) (graph (fun p : Obj.El (.prod B (.arr B)) => p.1 :: p.2) ≫
      lamDen memDen) z zs := by
  have hs : Prim.den (rowOf "setify") (.arr B) (.arr B) [] = lamDen memDen :=
    funext fun a => funext fun b => propext (Tm.setifyDef_row ρ a b).symm
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Core.Rel.comp, Prim.den_zip, Prim.den_cons, hs]
  exact Iff.rfl

/-- What `trans yss = zs` says of the rows: `yss` is non-empty, `zs` as long as the shortest row, and `zs[t]` the set (a
    strictly ascending array) of the `t`-th entries of the rows. -/
def TransCols (yss zs : List (List B.El)) : Prop :=
  yss ≠ [] ∧ (∀ t, t < zs.length ↔ ∀ ys ∈ yss, t < ys.length) ∧
    ∀ t (h : t < zs.length), (zs[t]'h).Pairwise B.lt ∧ ∀ c, c ∈ zs[t]'h ↔ ∃ ys ∈ yss, ys[t]? = some c

theorem transCols_of_fold1 (ρ : Val) : ∀ (yss zs : List (List B.El)),
    (Tm.fold1Of (Tm.transW B) (Tm.transS B)).den ρ yss zs → TransCols yss zs
  | [], zs, h => absurd h (Tm.fold1Of_nil (A := .arr B) (B := .arr (.arr B)) ρ (Tm.transW B) (Tm.transS B) zs)
  | y :: r, zs, h => by
    rcases (Tm.fold1Of_cons (A := .arr B) (B := .arr (.arr B)) ρ (Tm.transW B) (Tm.transS B) y r zs).1 h with
      ⟨rfl, hw⟩ | ⟨c, hc, hS⟩
    · rw [Tm.transW_den] at hw
      subst hw
      refine ⟨by simp, fun t => by simp, fun t ht => ⟨by simp, fun c => ?_⟩⟩
      simp only [List.length_map] at ht
      simp [List.getElem?_eq_getElem ht, eq_comm]
    · obtain ⟨hne, hlen, hcol⟩ := transCols_of_fold1 ρ r c hc
      obtain ⟨z, rfl, hz⟩ := (Tm.transS_den ρ y c zs).1 hS
      obtain ⟨hl, hrel⟩ := (mapDen_iff _ _ _).1 hz
      simp only [List.length_zip] at hl
      refine ⟨by simp, fun t => ?_, fun t ht => ?_⟩
      · rw [hl, List.forall_mem_cons, Nat.lt_min, hlen]
      · have ht1 : t < y.length := by omega
        have ht2 : t < c.length := by omega
        obtain ⟨m, rfl, hlam⟩ := hrel t (by simp; omega) ht
        obtain ⟨hp, hm⟩ := (lamDen_iff _ _ _).1 hlam
        refine ⟨hp, fun d => ?_⟩
        simp only [List.getElem_zip] at hm
        rw [hm d]
        simp only [memDen, listMem, List.mem_cons]
        constructor
        · rintro (rfl | hd)
          · exact ⟨y, .inl rfl, List.getElem?_eq_getElem ht1⟩
          · obtain ⟨ys, hys, h⟩ := ((hcol t ht2).2 d).1 hd
            exact ⟨ys, .inr hys, h⟩
        · rintro ⟨ys, hys, hy⟩
          rcases hys with rfl | hys
          · rw [List.getElem?_eq_getElem ht1] at hy
            exact .inl (Option.some.inj hy).symm
          · exact .inr (((hcol t ht2).2 d).2 ⟨ys, hys, hy⟩)

/-- `F(T)` has an image of `l` where `T` has one at each member. -/
theorem mapDen_exists (T : Core.Rel (Obj.El A) (Obj.El B)) (l : List A.El) (h : ∀ a ∈ l, ∃ b, T a b) :
    ∃ ws : List B.El, mapDen T l ws :=
  ⟨l.attach.map fun a => Classical.choose (h a.1 a.2), (mapDen_iff _ _ _).2 ⟨by simp, fun t ht ht' => by
    simpa using Classical.choose_spec (h (l[t]'ht) (List.getElem_mem ht))⟩⟩

/-- `trans` has an image of every non-empty list of rows: `setify` is total (`lamDen_total`). -/
theorem fold1_exists_trans (ρ : Val) : ∀ yss : List (List B.El), yss ≠ [] →
    ∃ zs, (Tm.fold1Of (Tm.transW B) (Tm.transS B)).den ρ yss zs
  | [], h => absurd rfl h
  | y :: r, _ => by
    by_cases hr : r = []
    · subst hr
      exact ⟨y.map fun a => [a], (Tm.fold1Of_cons (A := .arr B) (B := .arr (.arr B)) ρ (Tm.transW B) (Tm.transS B)
        y [] _).2 (.inl ⟨rfl, (Tm.transW_den ρ y _).2 rfl⟩)⟩
    · obtain ⟨c, hc⟩ := fold1_exists_trans ρ r hr
      obtain ⟨zs, hz⟩ := mapDen_exists (A := .prod B (.arr B)) (B := .arr B)
        (graph (fun p : Obj.El (.prod B (.arr B)) => p.1 :: p.2) ≫ lamDen memDen) (y.zip c) fun p _ => by
        obtain ⟨s, hs⟩ := lamDen_total (memDen (A := B)) (p.1 :: p.2) (p.1 :: p.2) (fun b hb => hb)
          (fun b c _ _ h => Obj.key_inj B b c h)
        exact ⟨s, _, rfl, hs⟩
      exact ⟨zs, (Tm.fold1Of_cons (A := .arr B) (B := .arr (.arr B)) ρ (Tm.transW B) (Tm.transS B) y r zs).2
        (.inr ⟨c, hc, (Tm.transS_den ρ y c zs).2 ⟨_, rfl, hz⟩⟩)⟩

/-- **`transLax`** as the program elaborates it, `S` the variable `0`: `P(F(S)) trans ⊑ trans F(P(S))`. -/
theorem Tm.transLax_den {A B : Obj} {k₁ k₂ k₃ : Nat} {c₁ c₂ c₃ : Lean.Name}
    {cv₁ cv₂ cv₃ : Option Lean.Name} {os₁ os₂ os₃ : List Obj} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ ((Tm.pCall k₁ c₁ cv₁ os₁ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))).comp
        (Tm.transCall k₂ c₂ cv₂ os₂ B)))
      (Tm.den ρ ((Tm.transCall k₃ c₃ cv₃ os₃ A).comp
        ((Tm.prim mapRow : Tm (.arr (.arr A)) (.arr (.arr B))).arg (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0))))) := by
  refine Core.Rel.le_iff.2 fun xss zs h => ?_
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Core.Rel.comp, Tm.pCall_den, Tm.pBody_den _ _ _ rfl, Tm.transCall, Tm.fold1CallAt_den] at h ⊢
  obtain ⟨yss, ⟨hP1, hP2⟩, hz⟩ := h
  obtain ⟨hne, hlen, hcol⟩ := transCols_of_fold1 ρ yss zs hz
  have hxne : xss ≠ [] := by
    obtain ⟨ys, hys⟩ := List.exists_mem_of_ne_nil yss hne
    obtain ⟨xs, hxs, -⟩ := hP1 ys hys
    exact List.ne_nil_of_mem hxs
  obtain ⟨ws, hws⟩ := fold1_exists_trans ρ xss hxne
  obtain ⟨-, hlenX, hcolX⟩ := transCols_of_fold1 ρ xss ws hws
  refine ⟨ws, hws, (mapDen_iff _ _ _).2 ?_⟩
  have hiff : ∀ t, (∀ xs ∈ xss, t < xs.length) ↔ (∀ ys ∈ yss, t < ys.length) := fun t =>
    ⟨fun h ys hys => by
      obtain ⟨xs, hxs, hm⟩ := hP1 ys hys
      rw [((mapDen_iff _ _ _).1 hm).1]; exact h xs hxs,
     fun h xs hxs => by
      obtain ⟨ys, hys, hm⟩ := hP2 xs hxs
      rw [← ((mapDen_iff _ _ _).1 hm).1]; exact h ys hys⟩
  have hlenEq : zs.length = ws.length := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_)
    · exact absurd ((hlenX _).2 ((hiff _).2 ((hlen _).1 hlt))) (Nat.lt_irrefl _)
    · exact absurd ((hlen _).2 ((hiff _).1 ((hlenX _).1 hlt))) (Nat.lt_irrefl _)
  refine ⟨hlenEq, fun t ht ht' => ⟨fun c hc => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨ys, hys, hyt⟩ := ((hcol t ht').2 c).1 hc
    obtain ⟨xs, hxs, hm⟩ := hP1 ys hys
    obtain ⟨hl, hrel⟩ := (mapDen_iff _ _ _).1 hm
    obtain ⟨hty, hyc⟩ := List.getElem?_eq_some_iff.1 hyt
    refine ⟨xs[t]'(by omega), ((hcolX t ht).2 _).2 ⟨xs, hxs, List.getElem?_eq_getElem _⟩, ?_⟩
    have := hrel t (by omega) hty
    rw [hyc] at this
    exact this
  · obtain ⟨xs, hxs, hxt⟩ := ((hcolX t ht).2 a).1 ha
    obtain ⟨ys, hys, hm⟩ := hP2 xs hxs
    obtain ⟨hl, hrel⟩ := (mapDen_iff _ _ _).1 hm
    obtain ⟨htx, hxa⟩ := List.getElem?_eq_some_iff.1 hxt
    refine ⟨ys[t]'(by omega), ((hcol t ht').2 _).2 ⟨ys, hys, List.getElem?_eq_getElem _⟩, ?_⟩
    have := hrel t htx (by omega)
    rw [hxa] at this
    exact this

/-- `up ∪ 𝟙 ∪ down` of `listFix` on arrays: rotate up, stay, rotate down. -/
def RotMoves {α : Type} (xs ys : List α) : Prop :=
  (∃ a as, xs = a :: as ∧ ys = as ++ [a]) ∨ xs = ys ∨ ∃ bs c, xs = bs ++ [c] ∧ ys = c :: bs

theorem Tm.rotMoves_den (ρ : Val) {B : Obj} {os : List Obj} (xs ys : Obj.El (.arr B)) :
    Tm.den ρ (((Tm.upCall B os).join .id).join (Tm.downCall B os)) xs ys ↔ RotMoves xs ys := by
  simp only [Tm.den, Core.Rel.union, Core.Rel.id, Tm.upCall_den, Tm.downCall_den, RotMoves, or_assoc]

/-- A rotation commutes with an elementwise relation: `F(R) (up ∪ 𝟙 ∪ down) ⊑ (up ∪ 𝟙 ∪ down) F(R)`. -/
theorem RotMoves.all2 {α β : Type} {R : α → β → Prop} {xs : List α} {ys zs : List β} (h : All2 R xs ys)
    (hm : RotMoves ys zs) : ∃ ws, RotMoves xs ws ∧ All2 R ws zs := by
  rcases hm with ⟨b, bs, rfl, rfl⟩ | rfl | ⟨bs, c, rfl, rfl⟩
  · cases h with | cons hab hr => exact ⟨_, .inl ⟨_, _, rfl, rfl⟩, All2.append hr (.cons hab .nil)⟩
  · exact ⟨xs, .inr (.inl rfl), h⟩
  · obtain ⟨as, d, rfl, h1, h2⟩ := All2.snoc_right h
    exact ⟨d :: as, .inr (.inr ⟨as, d, rfl, rfl⟩), .cons h2 h1⟩

/-- **`movesLax`** as the program elaborates it: `F(S) moves ⊑ moves P(F(S))`, `moves = Λ(up ∪ 𝟙 ∪ down)` at `S`'s target
    (objects `os`) and source (`os'`), `P(F(S))` the call `Tm.pCall`: `Tm.lamLax_den` at `G = F(S)`, its premises
    `RotMoves.all2` at `S` and `S°`; `Λ(up ∪ 𝟙 ∪ down)` is total, its image within three arrays. -/
theorem Tm.movesLaxP_den {A B : Obj} {os os' os₁ : List Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name}
    (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp
        (((Tm.upCall B os).join .id).join (Tm.downCall B os)).lam))
      (Tm.den ρ ((((Tm.upCall A os').join .id).join (Tm.downCall A os')).lam.comp
        (Tm.pCall k c cv os₁ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))))) := by
  have hG : ∀ xs ys, Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)) xs ys ↔
      All2 (Tm.den ρ (Tm.var 0 : Tm A B)) xs ys := fun xs ys => by
    simp only [Tm.den, Tm.argDen, Prim.den_mapRow]; exact mapDen_all2 _ xs ys
  have hdom : (Tm.dom (.lam (((Tm.upCall A os').join .id).join (Tm.downCall A os')))).den ρ = (Tm.id (A := .arr A)).den ρ := by
    rw [Tm.dom_den]
    funext xs ys
    refine propext ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨zs, hz⟩ := lamDen_total _ xs [xs, xs.tail ++ xs.take 1, xs.reverse.take 1 ++ xs.dropLast]
      (fun b hb => by rcases (Tm.rotMoves_den ρ xs b).1 hb with ⟨a, as, rfl, rfl⟩ | rfl | ⟨bs, d, rfl, rfl⟩ <;> simp)
      (fun b d _ _ => Obj.key_inj _ b d)
    exact ⟨zs, hz, (show ys = xs from h.symm) ▸ hz⟩
  have h := Tm.lamLax_den (G := (Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))
    (φ := ((Tm.upCall B os).join .id).join (Tm.downCall B os))
    (ψ := ((Tm.upCall A os').join .id).join (Tm.downCall A os'))
    (S := (Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)) ρ hdom
    (Core.Rel.le_iff.2 fun xs zs ⟨ys, hxy, hyz⟩ => by
      obtain ⟨ws, hw, hwz⟩ := RotMoves.all2 ((hG xs ys).1 hxy) ((Tm.rotMoves_den ρ ys zs).1 hyz)
      exact ⟨ws, (Tm.rotMoves_den ρ xs ws).2 hw, (hG ws zs).2 hwz⟩)
    (Core.Rel.le_iff.2 fun xs zs ⟨ys, hxy, hyz⟩ => by
      obtain ⟨ws, hw, hwz⟩ := RotMoves.all2 ((hG ys xs).1 hxy).flip ((Tm.rotMoves_den ρ ys zs).1 hyz)
      exact ⟨ws, (Tm.rotMoves_den ρ xs ws).2 hw, (hG zs ws).2 hwz.flip⟩)
  have e : (Tm.pCall k c cv os₁ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))).den ρ =
      (Tm.pBody ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))
        ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))).den ρ := by
    rw [Tm.pCall_den, Tm.pBody_den _ _ _ rfl]
  show Core.Rel.le _ (Core.Rel.comp _ ((Tm.pCall k c cv os₁ _).den ρ))
  rw [e]
  exact h

/-- `NE(𝟙,S) = 𝟙 + (𝟙×S)` on `NE(A,X) = A + A×X`, as the program elaborates the two-place `NE`. -/
abbrev Tm.neMap {A B C : Obj} (S : Tm B C) : Tm (.sum A (.prod A B)) (.sum A (.prod A C)) :=
  .join (.comp (.conv .inl) (.comp .id .inl)) (.comp (.conv .inr) (.comp (.pair (.comp .outl .id) (.comp .outr S)) .inr))

/-- `zipF = [F(inl), zip F(inr)] : NE([A],[B]) ⟶ [NE(A,B)]`, inlined as the program elaborates it. -/
abbrev Tm.zipFOf (A B : Obj) : Tm (.sum (.arr A) (.prod (.arr A) (.arr B))) (.arr (.sum A (.prod A B))) :=
  .join (.comp (.conv .inl) ((Tm.prim mapRow : Tm (.arr A) (.arr (.sum A (.prod A B)))).arg (Tm.inl : Tm A (.sum A (.prod A B)))))
    (.comp (.conv .inr) ((Tm.prim (rowOf "zip") : Tm (.prod (.arr A) (.arr B)) (.arr (.prod A B))).comp
      ((Tm.prim mapRow : Tm (.arr (.prod A B)) (.arr (.sum A (.prod A B)))).arg (Tm.inr : Tm (.prod A B) (.sum A (.prod A B))))))

/-- **`zipFLax`**, `S` the variable `0`: `NE(𝟙,F(S)) zipF ⊑ zipF F(NE(𝟙,S))`. On `inl` both sides are `F(inl)`; on
    `inr` it is `zipLax`: `zip` truncates to the shorter row and `F(S)` keeps the length. -/
theorem Tm.zipFLax_den {A B C : Obj} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ ((Tm.neMap (A := .arr A) ((Tm.prim mapRow : Tm (.arr B) (.arr C)).arg (Tm.var 0 : Tm B C))).comp
        (Tm.zipFOf A C)))
      (Tm.den ρ ((Tm.zipFOf A B).comp
        ((Tm.prim mapRow : Tm (.arr (.sum A (.prod A B))) (.arr (.sum A (.prod A C)))).arg
          (Tm.neMap (A := A) (Tm.var 0 : Tm B C))))) := by
  refine Core.Rel.le_iff.2 fun x zs h => ?_
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_zip, Core.Rel.comp] at h ⊢
  rcases x with xs | ⟨xs, ys⟩ <;>
    simp [Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair, Core.Rel.id] at h ⊢
  · obtain ⟨hl, hz⟩ := (mapDen_iff _ _ _).1 h
    refine ⟨xs.map Sum.inl, (mapDen_graph (A := A) (B := .sum A (.prod A B)) Sum.inl _ _).2 rfl,
      (mapDen_iff _ _ _).2 ⟨by simp [hl], fun t ht ht' => ?_⟩⟩
    simp only [List.length_map] at ht
    have e : zs[t] = Sum.inl (xs[t]'ht) := hz t ht ht'
    rw [e]
    simp [Core.Rel.union, Core.Rel.comp, Core.Rel.recip, Core.Rel.graph, Core.Rel.id]
  · obtain ⟨b, ⟨a, ys', ⟨rfl, hS⟩, rfl⟩, hc⟩ := h
    rcases hc with ⟨_, hb, _⟩ | ⟨a, b1, hb, hz⟩
    · cases hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hb)
    obtain ⟨hl, hSt⟩ := (mapDen_iff _ _ _).1 hS
    obtain ⟨hlz, hzt⟩ := (mapDen_iff _ _ _).1 hz
    refine ⟨(xs.zip ys).map Sum.inr, (mapDen_graph (A := .prod A B) (B := .sum A (.prod A B)) Sum.inr _ _).2 rfl,
      (mapDen_iff _ _ _).2 ⟨by simp [hlz, hl], fun t ht ht' => ?_⟩⟩
    simp only [List.length_map, List.length_zip] at ht
    have e : zs[t] = Sum.inr ((xs.zip ys')[t]'(by simp; omega)) := hzt t (by simp; omega) ht'
    rw [e]
    simpa [Core.Rel.union, Core.Rel.comp, Core.Rel.recip, Core.Rel.graph, Core.Rel.id, Core.Rel.rpair] using
      hSt t (by omega) (by omega)

/-- **`neLaxF`**, B&dM lax fold fusion on `fix(NE(A))`: `NE(𝟙,T) h ⊑ k T ⟹ ⦇h⦈ ⊑ ⦇k⦈ T`, `⦇h⦈ = fold1(inl h, inr h)` as
    the program elaborates a one-argument fold on the `ne` view: `Tm.neLax_den` at `[inl h, inr h] = h`. -/
theorem Tm.neLaxFold_den {A B B' : Obj} {n n' : Lean.Name} {nv nv' : Option Lean.Name} {os os' : List Obj}
    {h : Tm (.sum A (.prod A B)) B} {k : Tm (.sum A (.prod A B')) B'} {T : Tm B' B} (ρ : Val)
    (hh : (Tm.comp (Tm.neMap (A := A) T) h).den ρ ⊑ (Tm.comp k T).den ρ) :
    (Tm.fold1Call n nv os (.comp .inl h) (.comp .inr h)).den ρ ⊑
      (Tm.comp (Tm.fold1Call n' nv' os' (.comp .inl k) (.comp .inr k)) T).den ρ := by
  have eta : ∀ {C : Obj} (g : Tm (.sum A (.prod A C)) C),
      (Tm.join (.comp (.conv .inl) (.comp .inl g)) (.comp (.conv .inr) (.comp .inr g))).den ρ = g.den ρ := by
    intro C g
    funext x y
    rcases x with a | p <;>
      simp [Tm.den, Core.Rel.union, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph]
  refine Tm.neLax_den ρ ?_
  change Tm.den ρ _ ≫ Tm.den ρ _ ⊑ Tm.den ρ _ ≫ Tm.den ρ _
  rw [eta h, eta k]
  exact hh

/-- **`setifyLax`**: `F(S) setify ⊑ setify P(S)`, `setify = Λ(∋)` the prelude's row and `P(S)` inlined: `Tm.lamLax_den` at
    `G = F(S)`, `φ = ψ = ∋`; an `S`-related pair of lists of one length has each member related to one of the other's. -/
theorem Tm.setifyLaxP_den {A B : Obj} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp
        (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B))))
      (Tm.den ρ ((Tm.prim (rowOf "setify") : Tm (.arr A) (.arr A)).comp
        (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0 : Tm A B)))) := by
  have hG : ∀ xs ys, Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)) xs ys ↔
      All2 (Tm.den ρ (Tm.var 0 : Tm A B)) xs ys := fun xs ys => by
    simp only [Tm.den, Tm.argDen, Prim.den_mapRow]; exact mapDen_all2 _ xs ys
  have hset : ∀ {C : Obj}, (Tm.prim (rowOf "setify") : Tm (.arr C) (.arr C)).den ρ = (Tm.lam .mem).den ρ := by
    intro C; funext xs ys; exact propext (Tm.setifyDef_row ρ xs ys).symm
  have right : ∀ {R : A.El → B.El → Prop} {xs ys}, All2 R xs ys → ∀ c ∈ ys, ∃ a ∈ xs, R a c := by
    intro R xs ys h
    induction h with
    | nil => simp
    | cons hab _ ih =>
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨_, List.mem_cons_self .., hab⟩
      · obtain ⟨a, ha, hr⟩ := ih c hc; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩
  have left : ∀ {R : A.El → B.El → Prop} {xs ys}, All2 R xs ys → ∀ a ∈ xs, ∃ c ∈ ys, R a c := by
    intro R xs ys h
    induction h with
    | nil => simp
    | cons hab _ ih =>
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, List.mem_cons_self .., hab⟩
      · obtain ⟨c, hc, hr⟩ := ih a ha; exact ⟨c, List.mem_cons_of_mem _ hc, hr⟩
  have hdom : (Tm.dom (.lam (Tm.mem : Tm (.arr A) A))).den ρ = (Tm.id (A := .arr A)).den ρ := by
    rw [Tm.dom_den]
    funext xs ys
    refine propext ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨zs, hz⟩ := lamDen_total _ xs xs (fun b hb => hb) (fun b d _ _ => Obj.key_inj _ b d)
    exact ⟨zs, hz, (show ys = xs from h.symm) ▸ hz⟩
  have h := Tm.lamLax_den (G := (Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))
    (φ := (Tm.mem : Tm (.arr B) B)) (ψ := (Tm.mem : Tm (.arr A) A)) (S := (Tm.var 0 : Tm A B)) ρ hdom
    (Core.Rel.le_iff.2 fun xs c ⟨ys, hxy, hc⟩ => right ((hG xs ys).1 hxy) c hc)
    (Core.Rel.le_iff.2 fun ys a ⟨xs, hxy, ha⟩ => by
      obtain ⟨c, hc, hr⟩ := left ((hG xs ys).1 hxy) a ha
      exact ⟨c, hc, hr⟩)
  show Core.Rel.le (Core.Rel.comp _ _) (Core.Rel.comp _ _)
  rw [hset, hset]
  exact h

/-! ### The relator laws (AOP §5.1) of the program's `N(S) ≜ F(S)` and `P(S)`, as the program elaborates each row

A relator's call `G(X)` is `.arg (.call [k] …) X`, its inlined use the body at `X`; `𝟙` is `P`'s identity only on
canonical values (`setify`'s image): `pCanon`, `pEntire`, `pClass` (architecture §7). -/

/-- The call of the program's `N(S) ≜ F(S)`: the list map at the argument. -/
theorem Tm.fCall_den (ρ : Val) {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (S : Tm A B) :
    (Tm.arg (.call [k] c cv os ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (.var k : Tm A B))) S).den ρ = mapDen (S.den ρ) := by
  simp only [Tm.den, Tm.argDen, Val.args]
  simp [Val.bind_apply, Prim.den_mapRow]

theorem Tm.nComp_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (Tm.arg (.call [k] c cv os ((Tm.prim mapRow : Tm (.arr A) (.arr C)).arg (.var k : Tm A C)))
      ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C))) =
    Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp
      ((Tm.prim mapRow : Tm (.arr B) (.arr C)).arg (Tm.var 1 : Tm B C))) := by
  rw [Tm.fCall_den, Tm.Fcomp_den, Tm.fmap_den]

theorem Tm.nMono_den (ρ : Val) (h : Core.Rel.le (Tm.den ρ (Tm.var 0 : Tm A B)) (Tm.den ρ (Tm.var 1 : Tm A B))) :
    Core.Rel.le (Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)))
      (Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 1 : Tm A B))) := by
  rw [Tm.fmap_den, Tm.fmap_den]; exact mapDen_mono h

theorem Tm.nConv_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (Tm.arg (.call [k] c cv os ((Tm.prim mapRow : Tm (.arr B) (.arr A)).arg (.var k : Tm B A)))
      (Tm.var 0 : Tm A B).conv) =
    Tm.den ρ (Tm.id.comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))).conv := by
  rw [Tm.fCall_den, Tm.fmap_recip_den, Tm.fmap_den]

theorem Tm.nId_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (Tm.arg (.call [k] c cv os ((Tm.prim mapRow : Tm (.arr A) (.arr A)).arg (.var k : Tm A A))) (Tm.id : Tm A A)) =
    Tm.den ρ (Tm.id : Tm (.arr A) (.arr A)) := by
  rw [Tm.fCall_den]; exact mapDen_id A

/-- `P` composes: the middle list holds a chosen witness for each member of either end. -/
theorem pDen_comp (R : Core.Rel (Obj.El A) (Obj.El B)) (S : Core.Rel (Obj.El B) (Obj.El C)) :
    pDen (R ≫ S) = pDen R ≫ pDen S := by
  classical
  funext xs zs
  apply propext
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (pDen_iff _ _ _).1 h
    have f : ∀ a : {a // a ∈ xs}, ∃ b, R a.1 b ∧ ∃ c ∈ zs, S b c := fun ⟨a, ha⟩ => by
      obtain ⟨c, hc, b, hab, hbc⟩ := h2 a ha; exact ⟨b, hab, c, hc, hbc⟩
    have g : ∀ c : {c // c ∈ zs}, ∃ b, S b c.1 ∧ ∃ a ∈ xs, R a b := fun ⟨c, hc⟩ => by
      obtain ⟨a, ha, b, hab, hbc⟩ := h1 c hc; exact ⟨b, hbc, a, ha, hab⟩
    let ys := xs.attach.map (fun a => Classical.choose (f a)) ++ zs.attach.map (fun c => Classical.choose (g c))
    have hys : ∀ b ∈ ys, (∃ a ∈ xs, R a b) ∧ ∃ c ∈ zs, S b c := by
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb
        obtain ⟨hab, hc⟩ := Classical.choose_spec (f a)
        exact ⟨⟨a.1, a.2, hab⟩, hc⟩
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
        obtain ⟨hbc, ha⟩ := Classical.choose_spec (g c)
        exact ⟨ha, c.1, c.2, hbc⟩
    refine ⟨ys, (pDen_iff _ _ _).2 ⟨fun b hb => (hys b hb).1, fun a ha => ?_⟩,
      (pDen_iff _ _ _).2 ⟨fun c hc => ?_, fun b hb => (hys b hb).2⟩⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩),
        (Classical.choose_spec (f ⟨a, ha⟩)).1⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩),
        (Classical.choose_spec (g ⟨c, hc⟩)).1⟩
  · rintro ⟨ys, hR, hS⟩
    obtain ⟨r1, r2⟩ := (pDen_iff _ _ _).1 hR
    obtain ⟨s1, s2⟩ := (pDen_iff _ _ _).1 hS
    refine (pDen_iff _ _ _).2 ⟨fun c hc => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hb, hbc⟩ := s1 c hc
      obtain ⟨a, ha, hab⟩ := r1 b hb
      exact ⟨a, ha, b, hab, hbc⟩
    · obtain ⟨b, hb, hab⟩ := r2 a ha
      obtain ⟨c, hc, hbc⟩ := s2 b hb
      exact ⟨c, hc, b, hab, hbc⟩

theorem pDen_mono {R S : Core.Rel (Obj.El A) (Obj.El B)} (h : R ⊑ S) : pDen R ⊑ pDen S :=
  Core.Rel.le_iff.2 fun xs ys hp => by
    obtain ⟨h1, h2⟩ := (pDen_iff _ _ _).1 hp
    exact (pDen_iff _ _ _).2 ⟨fun c hc => let ⟨a, ha, r⟩ := h1 c hc; ⟨a, ha, Core.Rel.le_iff.1 h _ _ r⟩,
      fun a ha => let ⟨c, hc, r⟩ := h2 a ha; ⟨c, hc, Core.Rel.le_iff.1 h _ _ r⟩⟩

theorem pDen_recip (R : Core.Rel (Obj.El A) (Obj.El B)) : pDen R° = (pDen R)° := by
  funext ys xs
  exact propext ((pDen_iff _ _ _).trans (((pDen_iff _ _ _).trans and_comm)).symm)

theorem Tm.pComp_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm A C) (.var k)))
      ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C))) =
    Tm.den ρ ((Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)).comp (Tm.pBody (Tm.var 1 : Tm B C) (Tm.var 1))) := by
  rw [Tm.pCallAt_den ρ _ (fun _ => rfl), Tm.den_comp_eq, Tm.den_comp_eq, Tm.pBody_den _ _ _ rfl, Tm.pBody_den _ _ _ rfl]
  exact pDen_comp _ _

theorem Tm.pMono_den (ρ : Val) (h : Core.Rel.le (Tm.den ρ (Tm.var 0 : Tm A B)) (Tm.den ρ (Tm.var 1 : Tm A B))) :
    Core.Rel.le (Tm.den ρ (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)))
      (Tm.den ρ (Tm.pBody (Tm.var 1 : Tm A B) (Tm.var 1))) := by
  rw [Tm.pBody_den _ _ _ rfl, Tm.pBody_den _ _ _ rfl]; exact pDen_mono h

theorem Tm.pConv_den {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm B A) (.var k))) (Tm.var 0 : Tm A B).conv) =
    Tm.den ρ (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)).conv := by
  rw [Tm.pCallAt_den ρ _ (fun _ => rfl)]
  show pDen (Tm.den ρ (Tm.var 0 : Tm A B))° = (Tm.den ρ (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0)))°
  rw [Tm.pBody_den _ _ _ rfl]; exact pDen_recip _

/-- `setify` as the program elaborates it, `Λ(∋)`. -/
theorem Tm.setify_den {B : Obj} (ρ : Val) :
    (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B)).den ρ = lamDen memDen := by
  funext xs ys; exact propext (Tm.setifyDef_row ρ xs ys).symm

/-- (i) `ran(setify) P(𝟙) ran(setify) = ran(setify)`: two canonical lists with one member set are one list
    (`lamDen_unique` at `T = memDen`). -/
theorem Tm.pCanon_den {B : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Tm.den ρ (((Tm.ran (Tm.id.comp (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B)))).comp
      (Tm.pCall k c cv os (Tm.id : Tm B B))).comp (Tm.ran (Tm.id.comp (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B))))) =
    Tm.den ρ (Tm.ran (Tm.id.comp (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B)))) := by
  have hs : ∀ m x, (Tm.id.comp (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B))).den ρ m x ↔ lamDen memDen m x :=
    fun m x => by rw [Tm.den_comp_eq, Tm.setify_den]; exact ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨m, rfl, h⟩⟩
  funext ys zs
  apply propext
  rw [Tm.den_comp_eq, Tm.den_comp_eq, Tm.pCall_den]
  constructor
  · rintro ⟨ws, ⟨vs, hv, hp⟩, hw⟩
    obtain ⟨hyv, xs, hy⟩ := (Tm.ran_den' ρ _ ys vs).1 hv
    obtain ⟨hwz, xs', hz⟩ := (Tm.ran_den' ρ _ ws zs).1 hw
    rw [← hyv, hwz] at hp
    rw [hwz] at hz
    refine (Tm.ran_den' ρ _ ys zs).2 ⟨?_, xs, hy⟩
    obtain ⟨py, -⟩ := (lamDen_iff _ _ _).1 ((hs _ _).1 hy)
    obtain ⟨pz, -⟩ := (lamDen_iff _ _ _).1 ((hs _ _).1 hz)
    obtain ⟨h1, h2⟩ := (pDen_iff _ _ _).1 hp
    refine lamDen_unique (memDen (A := B)) (a := ys) ((lamDen_iff _ _ _).2 ⟨py, fun _ => Iff.rfl⟩)
      ((lamDen_iff _ _ _).2 ⟨pz, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩)
    · obtain ⟨a, ha, rfl⟩ := h1 b hb; exact ha
    · obtain ⟨c, hc, rfl⟩ := h2 b hb; exact hc
  · intro h
    obtain ⟨hyz, -⟩ := (Tm.ran_den' ρ _ ys zs).1 h
    refine ⟨zs, ⟨ys, (Tm.ran_den' ρ _ ys ys).2 ⟨rfl, ((Tm.ran_den' ρ _ ys zs).1 h).2⟩,
      (pDen_iff _ _ _).2 ⟨fun c hc => ⟨c, hyz ▸ hc, rfl⟩, fun a ha => ⟨a, hyz ▸ ha, rfl⟩⟩⟩,
      (Tm.ran_den' ρ _ zs zs).2 ⟨rfl, hyz ▸ ((Tm.ran_den' ρ _ ys zs).1 h).2⟩⟩

/-- (ii) `𝟙 ⊑ setify setify°`: every list has a canonical image (`lamDen_total`). -/
theorem Tm.pEntire_den {B : Obj} (ρ : Val) :
    Core.Rel.le (Tm.den ρ (Tm.id : Tm (.arr B) (.arr B)))
      (Tm.den ρ ((Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B)).comp
        (Tm.id.comp (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B))).conv)) := by
  refine Core.Rel.le_iff.2 fun xs ys h => ?_
  have e : xs = ys := h
  obtain ⟨zs, hz⟩ := lamDen_total (memDen (A := B)) xs xs (fun b hb => hb) (fun b d _ _ => Obj.key_inj _ b d)
  rw [Tm.den_comp_eq, Tm.setify_den]
  exact ⟨zs, hz, ys, rfl, by rw [Tm.setify_den, ← e]; exact hz⟩

/-- (iii) `setify ⊑ P(𝟙)`: a list and its canonical image have one member set. -/
theorem Tm.pClass_den {B : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) :
    Core.Rel.le (Tm.den ρ (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B)))
      (Tm.den ρ (Tm.pCall k c cv os (Tm.id : Tm B B))) := by
  refine Core.Rel.le_iff.2 fun xs ys h => ?_
  rw [Tm.setify_den] at h
  rw [Tm.pCall_den]
  obtain ⟨-, hm⟩ := (lamDen_iff _ _ _).1 h
  exact (pDen_iff _ _ _).2 ⟨fun c hc => ⟨c, (hm c).1 hc, rfl⟩, fun a ha => ⟨a, (hm a).2 ha, rfl⟩⟩

end Rel.Lang
