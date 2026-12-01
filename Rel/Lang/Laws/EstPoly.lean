import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.Eunion
import Rel.Lang.PreludeSetify
import Rel.Lang.Laws.AopA7_2

/-! The two book laws of the cylinder on the power relator `P` (B&dM §7.4 pp.179-183), `N` the array and `P` the Egli-Milner
    relator `P(S) = (∋ S)/∋ ∩ ((∋ S°)/∋)°` of the program's definition, a set held as a strictly ascending array:

* `Tm.pEst_den`: `S S ⊑ S` gives `P(est(S)) est(S) ⊑ union est(S)`, `union = Λ(∋ ∋)`;
* `Tm.transLax_den`: `moves P(F(S)) trans ⊑ moves trans F(P(S))`, `trans = ⦇nil, e ∪ ((𝟙 − dom(e)) zip F(snoc setify))⦈`
  on a set of rows, `e = (nil°×𝟙) π₂ F(τ)`; `Tm.transSet_den`: on the range of `moves` its result reads the set only. -/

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

/-- `F(T)` has an image of `l` where `T` has one at each member. -/
theorem mapDen_exists (T : Core.Rel (Obj.El A) (Obj.El B)) (l : List A.El) (h : ∀ a ∈ l, ∃ b, T a b) :
    ∃ ws : List B.El, mapDen T l ws :=
  ⟨l.attach.map fun a => Classical.choose (h a.1 a.2), (mapDen_iff _ _ _).2 ⟨by simp, fun t ht ht' => by
    simpa using Classical.choose_spec (h (l[t]'ht) (List.getElem_mem ht))⟩⟩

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

theorem RotMoves.length_eq {α : Type} {xs ys : List α} (h : RotMoves xs ys) : ys.length = xs.length := by
  rcases h with ⟨a, as, rfl, rfl⟩ | rfl | ⟨bs, c, rfl, rfl⟩ <;> simp

/-- Every member of a `moves` set is as long as the row it moves. -/
theorem Tm.moves_length (ρ : Val) {B : Obj} {os : List Obj} {x : Obj.El (.arr B)} {xss : Obj.El (.arr (.arr B))}
    (h : (((Tm.upCall B os).join .id).join (Tm.downCall B os)).lam.den ρ x xss) : ∀ ys ∈ xss, ys.length = x.length :=
  fun ys hys => (((Tm.rotMoves_den ρ x ys).1 ((((lamDen_iff _ _ _).1 h).2 ys).1 hys))).length_eq

/-- `e ≜ (nil°×𝟙) π₂ F(τ)` of `trans`: the next row's columns, `F(τ)`, where the columns so far are none. -/
def Tm.transE (B : Obj) : Tm (.prod (.arr (.arr B)) (.arr B)) (.arr (.arr B)) :=
  ((Tm.pair (.comp .outl (Tm.closedNil (.arr B)).conv) (.comp .outr .id)).comp .outr).comp
    ((Tm.prim mapRow : Tm (.arr B) (.arr (.arr B))).arg (Tm.prim (rowOf "τ") : Tm B (.arr B)))

/-- `trans`'s step `e ∪ ((𝟙 − dom(e)) zip F(snoc setify))` at the term `e`. -/
def Tm.transStep (e : Tm (.prod (.arr (.arr B)) (.arr B)) (.arr (.arr B))) :
    Tm (.prod (.arr (.arr B)) (.arr B)) (.arr (.arr B)) :=
  e.join (((Tm.id.diff (Tm.dom e)).comp
      (Tm.prim (rowOf "zip") : Tm (.prod (.arr (.arr B)) (.arr B)) (.arr (.prod (.arr B) B)))).comp
    ((Tm.prim mapRow : Tm (.arr (.prod (.arr B) B)) (.arr (.arr B))).arg
      ((Tm.prim (rowOf "snoc") : Tm (.prod (.arr B) B) (.arr B)).comp (Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B)))))

/-- `trans ≜ ⦇nil, e ∪ ((𝟙 − dom(e)) zip F(snoc setify))⦈ where e ≜ (nil°×𝟙) π₂ F(τ)` as the program elaborates it:
    the left fold on a set of rows, `e` the call's argument at variable `k`. -/
def Tm.transCall (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (B : Obj) :
    Tm (.arr (.arr B)) (.arr (.arr B)) :=
  .arg (.call [k] c cv os (.fold (Tm.ran (Tm.closedNil (.arr B))) (Tm.transStep (.var k)))) (Tm.transE B)

theorem Tm.transCall_den (ρ : Val) (k : Nat) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (B : Obj) :
    (Tm.transCall k c cv os B).den ρ =
      (Tm.fold (Tm.ran (Tm.closedNil (.arr B))) (Tm.transStep (Tm.transE B))).den ρ := by
  simp only [Tm.transCall, Tm.transStep, Tm.ran, Tm.dom, Tm.nil, Tm.den, Tm.argDen, Val.args]
  simp [Val.bind_apply]

/-- What `trans yss = zs` says of the rows: `zs` as long as the rows where there is one, and `zs[t]` the set (a strictly
    ascending array) of the `t`-th entries of the rows. It reads `yss` only through `∈`. -/
def TransCols (yss zs : List (List B.El)) : Prop :=
  (∀ t, t < zs.length ↔ yss ≠ [] ∧ ∀ ys ∈ yss, t < ys.length) ∧
    ∀ t (h : t < zs.length), (zs[t]'h).Pairwise B.lt ∧ ∀ c, c ∈ zs[t]'h ↔ ∃ ys ∈ yss, ys[t]? = some c

theorem TransCols.congr {xss yss : List (List B.El)} (h : ∀ ys, ys ∈ xss ↔ ys ∈ yss) (zs : List (List B.El)) :
    TransCols xss zs ↔ TransCols yss zs := by
  have hne : xss ≠ [] ↔ yss ≠ [] := by
    simp only [ne_eq, List.eq_nil_iff_forall_not_mem, h]
  simp only [TransCols, hne, h]

theorem TransCols.unique {yss zs zs' : List (List B.El)} (h : TransCols yss zs) (h' : TransCols yss zs') : zs = zs' := by
  have hl : zs.length = zs'.length := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_)
    · exact absurd ((h'.1 _).2 ((h.1 _).1 hlt)) (Nat.lt_irrefl _)
    · exact absurd ((h.1 _).2 ((h'.1 _).1 hlt)) (Nat.lt_irrefl _)
  refine List.ext_getElem hl fun t ht ht' => ?_
  have a : lamDen memDen (zs[t]'ht) (zs[t]'ht) := (lamDen_iff _ _ _).2 ⟨(h.2 t ht).1, fun _ => Iff.rfl⟩
  have b : lamDen memDen (zs[t]'ht) (zs'[t]'ht') := (lamDen_iff _ _ _).2 ⟨(h'.2 t ht').1, fun c => by
    show c ∈ _ ↔ c ∈ _
    rw [(h'.2 t ht').2 c, (h.2 t ht).2 c]⟩
  exact lamDen_unique memDen a b

/-- `trans`'s seed is the empty array. -/
theorem Tm.transSeed (ρ : Val) (w : Obj.El (.arr (.arr B))) :
    (∃ a, (Tm.ran (Tm.closedNil (.arr B))).den ρ a w) ↔ w = [] := by
  simp only [Tm.ran_den, Tm.closedNil_den, Core.Rel.inter_apply, Core.Rel.comp_apply, Core.Rel.recip_apply,
    Core.Rel.id, nilDen, Core.Rel.graph]
  constructor
  · rintro ⟨a, rfl, _, h, -⟩; exact h
  · rintro rfl; exact ⟨[], rfl, (), rfl, rfl⟩

/-- `trans`'s step at the columns so far `u` and the next row `y`: the row's `F(τ)` where `u` is empty, else each
    column with the row's entry put at its end, as a set. -/
theorem Tm.transStep_iff (ρ : Val) (u : List (List B.El)) (y : List B.El) (w : List (List B.El)) :
    (Tm.transStep (Tm.transE B)).den ρ (u, y) w ↔ (u = [] ∧ w = y.map fun a => [a]) ∨
      (u ≠ [] ∧ mapDen (A := .prod (.arr B) B) (B := .arr B)
        ((fun p ys => ys = p.1 ++ [p.2]) ≫ lamDen memDen) (u.zip y) w) := by
  have hs : Prim.den (rowOf "setify") (.arr B) (.arr B) [] = lamDen memDen :=
    funext fun a => funext fun b => propext (Tm.setifyDef_row ρ a b).symm
  have hn := Tm.closedNil_den (.arr B) ρ
  simp only [Tm.den] at hn
  have he : ∀ w, (Tm.transE B).den ρ (u, y) w ↔ u = [] ∧ w = y.map fun a => [a] := fun w => by
    simp only [Tm.transE, Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_tau, hn]
    constructor
    · rintro ⟨b, ⟨p, ⟨⟨m, hm, hm0⟩, ⟨m', hm', hid⟩⟩, hb⟩, hw⟩
      have hb' : b = (u, y).2 := hb.trans (hid.symm.trans hm')
      subst hb'
      exact ⟨hm.symm.trans hm0, (mapDen_graph (A := B) (B := .arr B) (fun a => [a]) _ w).1 hw⟩
    · rintro ⟨hu, hw⟩
      exact ⟨y, ⟨((), y), ⟨⟨u, rfl, hu⟩, ⟨y, rfl, rfl⟩⟩, rfl⟩, (mapDen_graph (A := B) (B := .arr B) (fun a => [a]) y w).2 hw⟩
  have hd : ¬ (Tm.dom (Tm.transE B)).den ρ (u, y) (u, y) ↔ u ≠ [] := by
    rw [Tm.dom_den]
    exact ⟨fun h hu => h ⟨rfl, _, (he _).2 ⟨hu, rfl⟩, (he _).2 ⟨hu, rfl⟩⟩, fun hu ⟨_, _, h, _⟩ => hu ((he _).1 h).1⟩
  simp only [Tm.transStep, Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_zip, Prim.den_snoc, hs]
  refine or_congr (he w) ⟨fun ⟨b, ⟨p, ⟨hp, hnd⟩, hb⟩, hm⟩ => ?_, fun ⟨hu, hm⟩ => ⟨_, ⟨(u, y), ⟨rfl, hd.2 hu⟩, rfl⟩, hm⟩⟩
  subst hp; subst hb
  exact ⟨hd.1 hnd, hm⟩

/-- On rows of one length, `trans`'s value is the columns. -/
theorem Tm.transCols_of_fold (ρ : Val) (n : Nat) (yss : List (List B.El)) (hn : ∀ ys ∈ yss, ys.length = n) :
    ∀ zs, foldDen ((Tm.ran (Tm.closedNil (.arr B))).den ρ) ((Tm.transStep (Tm.transE B)).den ρ) yss zs →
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
        refine ⟨fun t => by simp, fun t ht => ⟨by simp, fun c => ?_⟩⟩
        simp only [List.length_map] at ht
        simp [List.getElem?_eq_getElem ht, eq_comm]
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
        obtain ⟨m, hm, hlam⟩ := hzt t (by simp; omega) ht
        obtain ⟨hp, hmem⟩ := (lamDen_iff _ _ _).1 hlam
        refine ⟨hp, fun c => ?_⟩
        rw [hmem c]
        simp only [List.getElem_zip] at hm
        subst hm
        simp only [memDen, listMem, List.mem_append, List.mem_singleton, (cu.2 t htu).2 c]
        constructor
        · rintro (⟨ys, hys, h⟩ | rfl)
          · exact ⟨ys, .inl hys, h⟩
          · exact ⟨y, .inr rfl, List.getElem?_eq_getElem hty⟩
        · rintro ⟨ys, hys | hys, hg⟩
          · exact .inl ⟨ys, hys, hg⟩
          · subst hys; rw [List.getElem?_eq_getElem hty] at hg; exact .inr (Option.some.inj hg).symm

/-- `trans` has a value on every set of rows: `setify` is total (`lamDen_total`). -/
theorem Tm.transFold_exists (ρ : Val) (yss : List (List B.El)) :
    ∃ zs, foldDen ((Tm.ran (Tm.closedNil (.arr B))).den ρ) ((Tm.transStep (Tm.transE B)).den ρ) yss zs := by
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
    · obtain ⟨zs, hz⟩ := mapDen_exists (A := .prod (.arr B) B) (B := .arr B)
        ((fun p ys => ys = p.1 ++ [p.2]) ≫ lamDen memDen) (u.zip y) fun p _ => by
        obtain ⟨s, hs⟩ := lamDen_total (memDen (A := B)) (p.1 ++ [p.2]) (p.1 ++ [p.2]) (fun b hb => hb)
          (fun b c _ _ h => Obj.key_inj B b c h)
        exact ⟨s, _, rfl, hs⟩
      exact ⟨zs, (foldDen_snoc (E := .arr B) _ _ xs y _).2 ⟨u, hu, (Tm.transStep_iff ρ u y _).2 (.inr ⟨hu0, hz⟩)⟩⟩

/-- On rows of one length, `trans`'s value is exactly the columns. -/
theorem Tm.transFold_iff (ρ : Val) (n : Nat) (yss : List (List B.El)) (hn : ∀ ys ∈ yss, ys.length = n)
    (zs : List (List B.El)) :
    foldDen ((Tm.ran (Tm.closedNil (.arr B))).den ρ) ((Tm.transStep (Tm.transE B)).den ρ) yss zs ↔
      TransCols yss zs := by
  refine ⟨Tm.transCols_of_fold ρ n yss hn zs, fun h => ?_⟩
  obtain ⟨ws, hws⟩ := Tm.transFold_exists ρ yss
  rwa [(Tm.transCols_of_fold ρ n yss hn ws hws).unique h] at hws

/-- **`transLax`** as the program elaborates it, `S` the variable `0`: `moves P(F(S)) trans ⊑ moves trans F(P(S))`; on
    the range of `moves` the rows have one length, so `trans` is the columns (`Tm.transFold_iff`). -/
theorem Tm.transLax_den {A B : Obj} {os os' : List Obj} {k₁ k₂ k₃ : Nat} {c₁ c₂ c₃ : Lean.Name}
    {cv₁ cv₂ cv₃ : Option Lean.Name} {os₁ os₂ os₃ : List Obj} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ (((((Tm.upCall A os).join .id).join (Tm.downCall A os)).lam.comp
          (Tm.pCall k₁ c₁ cv₁ os₁ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)))).comp
        (Tm.transCall k₂ c₂ cv₂ os₂ B)))
      (Tm.den ρ (((((Tm.upCall A os').join .id).join (Tm.downCall A os')).lam.comp (Tm.transCall k₃ c₃ cv₃ os₃ A)).comp
        ((Tm.prim mapRow : Tm (.arr (.arr A)) (.arr (.arr B))).arg (Tm.pBody (Tm.var 0 : Tm A B) (Tm.var 0))))) := by
  refine Core.Rel.le_iff.2 fun x zs h => ?_
  simp only [Tm.den] at h ⊢
  obtain ⟨yss, ⟨xss, hm, hP⟩, hz⟩ := h
  have hlx := Tm.moves_length (B := A) (os := os) ρ hm
  have hmv : Tm.den ρ (((Tm.upCall A os').join .id).join (Tm.downCall A os')) =
      Tm.den ρ (((Tm.upCall A os).join .id).join (Tm.downCall A os)) :=
    funext fun a => funext fun b => propext ((Tm.rotMoves_den ρ a b).trans (Tm.rotMoves_den ρ a b).symm)
  have hm' : Tm.den ρ ((((Tm.upCall A os').join .id).join (Tm.downCall A os')).lam) x xss := by
    show lamDen _ x xss; rw [hmv]; exact hm
  rw [Tm.pCall_den] at hP
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow] at hP
  rw [Tm.transCall_den] at hz
  obtain ⟨hP1, hP2⟩ := (pDen_iff _ _ _).1 hP
  have hly : ∀ ys ∈ yss, ys.length = x.length := fun ys hys => by
    obtain ⟨xs, hxs, hr⟩ := hP1 ys hys
    rw [((mapDen_iff _ _ _).1 hr).1]; exact hlx xs hxs
  obtain ⟨hlen, hcol⟩ := (Tm.transFold_iff ρ _ yss hly zs).1 hz
  obtain ⟨ws, hws⟩ := Tm.transFold_exists ρ xss
  obtain ⟨hlenX, hcolX⟩ := (Tm.transFold_iff ρ _ xss hlx ws).1 hws
  refine ⟨ws, ⟨xss, hm', by rw [Tm.transCall_den]; exact hws⟩, ?_⟩
  simp only [Tm.argDen, Prim.den_mapRow, Tm.pBody_den _ _ _ rfl]
  refine (mapDen_iff _ _ _).2 ?_
  have hne : xss ≠ [] ↔ yss ≠ [] :=
    ⟨fun h => let ⟨xs, hxs⟩ := List.exists_mem_of_ne_nil xss h; let ⟨ys, hys, _⟩ := hP2 xs hxs; List.ne_nil_of_mem hys,
     fun h => let ⟨ys, hys⟩ := List.exists_mem_of_ne_nil yss h; let ⟨xs, hxs, _⟩ := hP1 ys hys; List.ne_nil_of_mem hxs⟩
  have hiff : ∀ t, (xss ≠ [] ∧ ∀ xs ∈ xss, t < xs.length) ↔ (yss ≠ [] ∧ ∀ ys ∈ yss, t < ys.length) := fun t => by
    rw [hne]; exact and_congr_right fun h => by
      obtain ⟨ys, hys⟩ := List.exists_mem_of_ne_nil yss h
      obtain ⟨xs, hxs, -⟩ := hP1 ys hys
      exact ⟨fun hx ys' hys' => by rw [hly ys' hys', ← hlx xs hxs]; exact hx xs hxs,
        fun hy xs' hxs' => by rw [hlx xs' hxs', ← hly ys hys]; exact hy ys hys⟩
  have hlenEq : zs.length = ws.length := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_of_not_lt fun hlt => ?_)
    · exact absurd ((hlenX _).2 ((hiff _).2 ((hlen _).1 hlt))) (Nat.lt_irrefl _)
    · exact absurd ((hlen _).2 ((hiff _).1 ((hlenX _).1 hlt))) (Nat.lt_irrefl _)
  refine ⟨hlenEq, fun t ht ht' => ⟨fun c hc => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨ys, hys, hyt⟩ := ((hcol t ht').2 c).1 hc
    obtain ⟨xs, hxs, hr⟩ := hP1 ys hys
    obtain ⟨hl, hrel⟩ := (mapDen_iff _ _ _).1 hr
    obtain ⟨hty, hyc⟩ := List.getElem?_eq_some_iff.1 hyt
    refine ⟨xs[t]'(by omega), ((hcolX t ht).2 _).2 ⟨xs, hxs, List.getElem?_eq_getElem _⟩, ?_⟩
    have := hrel t (by omega) hty
    rw [hyc] at this
    exact this
  · obtain ⟨xs, hxs, hxt⟩ := ((hcolX t ht).2 a).1 ha
    obtain ⟨ys, hys, hr⟩ := hP2 xs hxs
    obtain ⟨hl, hrel⟩ := (mapDen_iff _ _ _).1 hr
    obtain ⟨htx, hxa⟩ := List.getElem?_eq_some_iff.1 hxt
    refine ⟨ys[t]'(by omega), ((hcol t ht').2 _).2 ⟨ys, hys, List.getElem?_eq_getElem _⟩, ?_⟩
    have := hrel t htx (by omega)
    rw [hxa] at this
    exact this

/-- **`transSet`** as the program elaborates it: `moves P(𝟙) trans = moves trans`. Two arrays with one member set give
    one `trans`, since on the range of `moves` its value is the columns (`Tm.transFold_iff`), which read the rows only
    through `∈` (`TransCols.congr`); off that range a row of length 0 between longer ones resets the columns. -/
theorem Tm.transSet_den {B : Obj} {os os' : List Obj} {k₁ k₂ k₃ : Nat} {c₁ c₂ c₃ : Lean.Name}
    {cv₁ cv₂ cv₃ : Option Lean.Name} {os₁ os₂ os₃ : List Obj} (ρ : Val) :
    Tm.den ρ (((((Tm.upCall B os).join .id).join (Tm.downCall B os)).lam.comp
        (Tm.pCall k₁ c₁ cv₁ os₁ (Tm.id : Tm (.arr B) (.arr B)))).comp (Tm.transCall k₂ c₂ cv₂ os₂ B)) =
      Tm.den ρ ((((Tm.upCall B os').join .id).join (Tm.downCall B os')).lam.comp (Tm.transCall k₃ c₃ cv₃ os₃ B)) := by
  funext x zs
  simp only [Tm.den]
  rw [Tm.transCall_den, Tm.transCall_den, Tm.pCall_den]
  refine propext ⟨fun ⟨yss, ⟨xss, hm, hP⟩, hz⟩ => ⟨xss, hm, ?_⟩, fun ⟨xss, hm, hz⟩ => ⟨xss, ⟨xss, hm, ?_⟩, hz⟩⟩
  · have hlx := Tm.moves_length (B := B) (os := os) ρ hm
    obtain ⟨hP1, hP2⟩ := (pDen_iff _ _ _).1 hP
    have hmem : ∀ ys, ys ∈ xss ↔ ys ∈ yss := fun ys =>
      ⟨fun h => let ⟨c, hc, e⟩ := hP2 ys h; (show c = ys from e.symm) ▸ hc,
       fun h => let ⟨a, ha, e⟩ := hP1 ys h; (show a = ys from e) ▸ ha⟩
    have hly : ∀ ys ∈ yss, ys.length = x.length := fun ys hys => hlx ys ((hmem ys).2 hys)
    exact (Tm.transFold_iff ρ _ xss hlx zs).2
      ((TransCols.congr hmem zs).2 ((Tm.transFold_iff ρ _ yss hly zs).1 hz))
  · exact (pDen_iff _ _ _).2 ⟨fun c hc => ⟨c, hc, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩

/-- `L⁺(R, S) = R + (R×S)` on `L⁺(A, X) = A + A×X`, as the program elaborates the two-place relator. -/
abbrev Tm.lpMap {A A' B B' : Obj} (R : Tm A A') (S : Tm B B') : Tm (.sum A (.prod A B)) (.sum A' (.prod A' B')) :=
  .join (.comp (.conv .inl) (.comp R .inl)) (.comp (.conv .inr) (.comp (.pair (.comp .outl R) (.comp .outr S)) .inr))

/-- `L⁺(𝟙,S) = 𝟙 + (𝟙×S)`. -/
abbrev Tm.neMap {A B C : Obj} (S : Tm B C) : Tm (.sum A (.prod A B)) (.sum A (.prod A C)) :=
  Tm.lpMap (Tm.id : Tm A A) S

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

/-! ### The relator laws (AOP §5.1) of the program's `N(S) ≜ L(S)` and `P(S)`, as the program elaborates each row

`N` reads its parameter once, so its use is the expansion, the list map at the argument (rule L); `P` reads it twice,
so `P(X)` is `.arg (.call [k] …) X`, its inlined use the body at `X`; `𝟙` is `P`'s identity only on canonical values
(`setify`'s image): `pCanon`, `pEntire`, `pClass` (architecture §7). -/

theorem Tm.nComp_den (ρ : Val) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr C)).arg ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C))) =
    Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp
      ((Tm.prim mapRow : Tm (.arr B) (.arr C)).arg (Tm.var 1 : Tm B C))) :=
  (Tm.Fcomp_den ρ).symm

theorem Tm.nMono_den (ρ : Val) (h : Core.Rel.le (Tm.den ρ (Tm.var 0 : Tm A B)) (Tm.den ρ (Tm.var 1 : Tm A B))) :
    Core.Rel.le (Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)))
      (Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 1 : Tm A B))) := by
  rw [Tm.fmap_den, Tm.fmap_den]; exact mapDen_mono h

theorem Tm.nConv_den (ρ : Val) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr B) (.arr A)).arg (Tm.var 0 : Tm A B).conv) =
    Tm.den ρ (Tm.id.comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))).conv :=
  (Tm.fmap_recip_den ρ).symm

theorem Tm.nId_den (ρ : Val) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr A)).arg (Tm.id : Tm A A)) =
    Tm.den ρ (Tm.id : Tm (.arr A) (.arr A)) :=
  Tm.fmap_id_den ρ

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

/-! ### GEN-LAX: the laws of `gen`'s components (B&dM p.180), as the program elaborates each row

`L⁺(R,S)` is `Tm.lpMap`; `union`, `cp`, `E(al)` are each `Λ(φ)`, so their laxity is `Tm.lamLax_den`, `Λ(ψ)` total because
its image lies in a list (`Tm.lamDom_of_bound`). -/

theorem Tm.lpMap_inl (ρ : Val) {A A' B B' : Obj} (R : Tm A A') (S : Tm B B') (a : A.El)
    (z : (Obj.sum A' (.prod A' B')).El) : (Tm.lpMap R S).den ρ (Sum.inl a) z ↔ ∃ a', R.den ρ a a' ∧ z = Sum.inl a' := by
  simp only [Tm.lpMap, Tm.den, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr,
    Core.Rel.graph, Core.Rel.rpair]
  simp [eq_comm]

theorem Tm.lpMap_inr (ρ : Val) {A A' B B' : Obj} (R : Tm A A') (S : Tm B B') (a : A.El) (b : B.El)
    (z : (Obj.sum A' (.prod A' B')).El) :
    (Tm.lpMap R S).den ρ (Sum.inr (a, b)) z ↔ ∃ a' b', R.den ρ a a' ∧ S.den ρ b b' ∧ z = Sum.inr (a', b') := by
  simp only [Tm.lpMap, Tm.den, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr,
    Core.Rel.graph, Core.Rel.rpair]
  simp [eq_comm]
  constructor
  · rintro ⟨a', b', ⟨h1, h2⟩, rfl⟩; exact ⟨a', h1, b', h2, rfl⟩
  · rintro ⟨a', h1, b', h2, rfl⟩; exact ⟨a', b', ⟨h1, h2⟩, rfl⟩

/-- `L⁺` is a functor in both places: `L⁺(R,S) L⁺(T,U) = L⁺(R T, S U)`. -/
theorem Tm.lpComp_den {A A' A'' B B' B'' : Obj} {R : Tm A A'} {S : Tm B B'} {T : Tm A' A''}
    {U : Tm B' B''} (ρ : Val) : ((Tm.lpMap R S).comp (Tm.lpMap T U)).den ρ = (Tm.lpMap (R.comp T) (S.comp U)).den ρ := by
  funext x z
  apply propext
  rw [Tm.den_comp_eq, Core.Rel.comp_apply]
  rcases x with a | ⟨a, b⟩
  · rw [Tm.lpMap_inl]
    simp only [Tm.den_comp_eq, Core.Rel.comp_apply]
    constructor
    · rintro ⟨_, hy, hz⟩
      obtain ⟨a', h1, rfl⟩ := (Tm.lpMap_inl ρ R S a _).1 hy
      obtain ⟨a'', h3, rfl⟩ := (Tm.lpMap_inl ρ T U a' z).1 hz
      exact ⟨a'', ⟨a', h1, h3⟩, rfl⟩
    · rintro ⟨a'', ⟨a', h1, h3⟩, rfl⟩
      exact ⟨_, (Tm.lpMap_inl ρ R S a _).2 ⟨a', h1, rfl⟩, (Tm.lpMap_inl ρ T U a' _).2 ⟨a'', h3, rfl⟩⟩
  · rw [Tm.lpMap_inr]
    simp only [Tm.den_comp_eq, Core.Rel.comp_apply]
    constructor
    · rintro ⟨_, hy, hz⟩
      obtain ⟨a', b', h1, h2, rfl⟩ := (Tm.lpMap_inr ρ R S a b _).1 hy
      obtain ⟨a'', b'', h3, h4, rfl⟩ := (Tm.lpMap_inr ρ T U a' b' z).1 hz
      exact ⟨a'', b'', ⟨a', h1, h3⟩, ⟨b', h2, h4⟩, rfl⟩
    · rintro ⟨a'', b'', ⟨a', h1, h3⟩, ⟨b', h2, h4⟩, rfl⟩
      exact ⟨_, (Tm.lpMap_inr ρ R S a b _).2 ⟨a', b', h1, h2, rfl⟩,
        (Tm.lpMap_inr ρ T U a' b' _).2 ⟨a'', b'', h3, h4, rfl⟩⟩

/-- `lpComp` with `𝟙` in the first place on the right, `L⁺(R,S) L⁺(𝟙,U) = L⁺(R, S U)`: a calc cites it where a
    bare `𝟙` argument leaves the citation's object open. -/
theorem Tm.lpCompR_den {A A' B B' B'' : Obj} {R : Tm A A'} {S : Tm B B'} {U : Tm B' B''} (ρ : Val) :
    ((Tm.lpMap R S).comp (Tm.lpMap (Tm.id : Tm A' A') U)).den ρ = (Tm.lpMap R (S.comp U)).den ρ := by
  rw [Tm.lpComp_den]
  funext x z
  apply propext
  have hR : (R.comp Tm.id).den ρ = R.den ρ := by rw [Tm.den_comp_eq]; exact Core.Rel.comp_id _
  rcases x with a | ⟨a, b⟩
  · rw [Tm.lpMap_inl, Tm.lpMap_inl, hR]
  · rw [Tm.lpMap_inr, Tm.lpMap_inr, hR]

/-- `lpComp` with `𝟙` in the first place on the left, `L⁺(𝟙,U) L⁺(R,S) = L⁺(R, U S)`. -/
theorem Tm.lpCompL_den {A A' B B' B'' : Obj} {R : Tm A A'} {S : Tm B' B''} {U : Tm B B'} (ρ : Val) :
    ((Tm.lpMap (Tm.id : Tm A A) U).comp (Tm.lpMap R S)).den ρ = (Tm.lpMap R (U.comp S)).den ρ := by
  rw [Tm.lpComp_den]
  funext x z
  apply propext
  have hR : (Tm.id.comp R).den ρ = R.den ρ := by rw [Tm.den_comp_eq]; exact Core.Rel.id_comp _
  rcases x with a | ⟨a, b⟩
  · rw [Tm.lpMap_inl, Tm.lpMap_inl, hR]
  · rw [Tm.lpMap_inr, Tm.lpMap_inr, hR]

theorem Tm.mapRow_den (ρ : Val) {A B : Obj} (R : Tm A B) :
    ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg R).den ρ = mapDen (R.den ρ) := by
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow]

/-- `dom(Λ(ψ)) = 𝟙` where every `ψ`-image of `x` is in the list `f x`. -/
theorem Tm.lamDom_of_bound (ρ : Val) {C D : Obj} (ψ : Tm C D) (f : C.El → List D.El)
    (hf : ∀ x b, ψ.den ρ x b → b ∈ f x) : (Tm.dom (.lam ψ)).den ρ = (Tm.id (A := C)).den ρ := by
  rw [Tm.dom_den]
  funext xs ys
  refine propext ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨zs, hz⟩ := lamDen_total _ xs (f xs) (hf xs) (fun b d _ _ => Obj.key_inj _ b d)
  exact ⟨zs, hz, (show ys = xs from h.symm) ▸ hz⟩

/-- `L⁺(𝟙,𝟙) = 𝟙`, so `dom(L⁺(𝟙,𝟙)) X` (how a call's converse operand reads an `L⁺` argument) is `X`. -/
theorem Tm.domLpId_den (ρ : Val) {A B C : Obj} (X : Tm (.sum A (.prod A B)) C) :
    ((Tm.dom (Tm.lpMap (Tm.id : Tm A A) (Tm.id : Tm B B))).comp X).den ρ = X.den ρ := by
  have hid : (Tm.lpMap (Tm.id : Tm A A) (Tm.id : Tm B B)).den ρ = Core.Rel.id _ := by
    funext x z
    apply propext
    rcases x with a | ⟨a, b⟩
    · rw [Tm.lpMap_inl]; simp [Tm.den, Core.Rel.id, eq_comm]
    · rw [Tm.lpMap_inr]; simp [Tm.den, Core.Rel.id, eq_comm]
  rw [Tm.den_comp_eq, Tm.dom_den, hid]
  funext x z
  apply propext
  constructor
  · rintro ⟨b, ⟨rfl, -⟩, h⟩; exact h
  · intro h; exact ⟨x, ⟨rfl, x, rfl, rfl⟩, h⟩

/-- **`zipFLax`** at both places: `L⁺(N(R),N(S)) zipF ⊑ zipF N(L⁺(R,S))`; `zip` pairs positions, `N` keeps lengths. -/
theorem Tm.zipFLax2_den {A A' B B' : Obj} {R : Tm A A'} {S : Tm B B'} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ ((Tm.lpMap ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)
        ((Tm.prim mapRow : Tm (.arr B) (.arr B')).arg S)).comp (Tm.zipFOf A' B')))
      (Tm.den ρ ((Tm.zipFOf A B).comp
        ((Tm.prim mapRow : Tm (.arr (.sum A (.prod A B))) (.arr (.sum A' (.prod A' B')))).arg (Tm.lpMap R S)))) := by
  have hz : ∀ {X Y : Obj} (x : (Obj.sum (.arr X) (.prod (.arr X) (.arr Y))).El) zs, (Tm.zipFOf X Y).den ρ x zs ↔
      zs = (match x with | .inl xs => xs.map Sum.inl | .inr (xs, ys) => (xs.zip ys).map Sum.inr) := by
    intro X Y x zs
    rcases x with xs | ⟨xs, ys⟩ <;>
      simp [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_zip, Core.Rel.comp, Core.Rel.union, Core.Rel.recip,
        Core.Rel.inl, Core.Rel.inr, Core.Rel.graph] <;> exact mapDen_graph _ _ _
  refine Core.Rel.le_iff.2 fun x zs h => ?_
  rw [Tm.den_comp_eq, Core.Rel.comp_apply] at h ⊢
  obtain ⟨y, hy, hzs⟩ := h
  rw [hz] at hzs
  subst hzs
  rcases x with xs | ⟨xs, ys⟩
  · obtain ⟨_, h1, rfl⟩ := (Tm.lpMap_inl ρ _ _ xs y).1 hy
    rw [Tm.mapRow_den, mapDen_all2] at h1
    refine ⟨xs.map Sum.inl, (hz _ _).2 rfl, ?_⟩
    first | rw [Tm.mapRow_den, mapDen_all2] | rw [mapDen_all2]
    clear hy
    induction h1 with
    | nil => exact .nil
    | cons hab _ ih => exact .cons ((Tm.lpMap_inl ρ _ _ _ _).2 ⟨_, hab, rfl⟩) ih
  · obtain ⟨xs', ys', h1, h2, rfl⟩ := (Tm.lpMap_inr ρ _ _ xs ys y).1 hy
    rw [Tm.mapRow_den, mapDen_all2] at h1 h2
    refine ⟨(xs.zip ys).map Sum.inr, (hz _ _).2 rfl, ?_⟩
    first | rw [Tm.mapRow_den, mapDen_all2] | rw [mapDen_all2]
    clear hy
    induction h1 generalizing ys ys' with
    | nil => exact .nil
    | cons hab _ ih =>
      cases h2 with
      | nil => exact .nil
      | cons hcd h2 => exact .cons ((Tm.lpMap_inr ρ _ _ _ _ _).2 ⟨_, _, hab, hcd, rfl⟩) (ih _ _ h2)

/-- **`unionLax`**: `P(P(S)) union ⊑ union P(S)`, `union = Λ(∋ ∋)`: `Tm.lamLax_den` at `G = P(P(S))`, `φ = ψ = ∋ ∋`. -/
theorem Tm.unionLax_den {A B : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} {S : Tm A B}
    (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ ((Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm (.arr A) (.arr B)) (.var k))) (Tm.pBody S S)).comp
        (Tm.lam (Tm.mem.comp Tm.mem) : Tm (.arr (.arr B)) (.arr B))))
      (Tm.den ρ ((Tm.lam (Tm.mem.comp Tm.mem) : Tm (.arr (.arr A)) (.arr A)).comp (Tm.pBody S S))) := by
  have hG : (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm (.arr A) (.arr B)) (.var k))) (Tm.pBody S S)).den ρ =
      pDen (pDen (S.den ρ)) := by
    rw [Tm.pCallAt_den ρ _ (fun _ => rfl), Tm.pBody_den _ _ _ rfl]
  have hm : ∀ {X : Obj} (xss : Obj.El (.arr (.arr X))) a, (Tm.mem.comp Tm.mem : Tm (.arr (.arr X)) X).den ρ xss a ↔
      ∃ xs ∈ xss, a ∈ xs := fun xss a => by simp [Tm.den, Core.Rel.comp, memDen]
  refine Tm.lamLax_den ρ (Tm.lamDom_of_bound ρ _ List.flatten fun xss a h => by
      obtain ⟨xs, hxs, ha⟩ := (hm xss a).1 h; exact List.mem_flatten.2 ⟨xs, hxs, ha⟩)
    (Core.Rel.le_iff.2 fun xss c h => ?_) (Core.Rel.le_iff.2 fun yss a h => ?_)
  · rw [Tm.den_comp_eq, Core.Rel.comp_apply] at h ⊢
    obtain ⟨yss, hP, hc⟩ := h
    rw [hG, pDen_iff] at hP
    obtain ⟨ys, hys, hc⟩ := (hm yss c).1 hc
    obtain ⟨xs, hxs, hp⟩ := hP.1 ys hys
    obtain ⟨b, hb, hs⟩ := ((pDen_iff _ _ _).1 hp).1 c hc
    exact ⟨b, (hm xss b).2 ⟨xs, hxs, hb⟩, hs⟩
  · rw [Tm.den_comp_eq, Core.Rel.comp_apply] at h ⊢
    obtain ⟨xss, hP, ha⟩ := h
    simp only [Tm.den, Core.Rel.recip] at hP
    rw [← Tm.den, hG, pDen_iff] at hP
    obtain ⟨xs, hxs, ha⟩ := (hm xss a).1 ha
    obtain ⟨ys, hys, hp⟩ := hP.2 xs hxs
    obtain ⟨c, hc, hs⟩ := ((pDen_iff _ _ _).1 hp).2 a ha
    exact ⟨c, (hm yss c).2 ⟨ys, hys, hc⟩, hs⟩

/-- **`cpLax`**: `L⁺(R,P(S)) cp ⊑ cp P(L⁺(R,S))`, `cp = Λ(L⁺(𝟙,∋))`: `Tm.lamLax_den` at `G = L⁺(R,P(S))`. -/
theorem Tm.cpLax_den {A A' B B' : Obj} {k : Nat} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj}
    {R : Tm A A'} {S : Tm B B'} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ ((Tm.lpMap R (Tm.pBody S S)).comp (Tm.lam (Tm.lpMap (Tm.id : Tm A' A') (Tm.mem : Tm (.arr B') B')))))
      (Tm.den ρ ((Tm.lam (Tm.lpMap (Tm.id : Tm A A) (Tm.mem : Tm (.arr B) B))).comp
        (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm (.sum A (.prod A B)) (.sum A' (.prod A' B')))
          ((Tm.dom (Tm.lpMap (Tm.id : Tm A A) (Tm.id : Tm B B))).comp (.var k)))) (Tm.lpMap R S)))) := by
  have hP : (Tm.arg (.call [k] c cv os (Tm.pBody (.var k : Tm (.sum A (.prod A B)) (.sum A' (.prod A' B')))
      ((Tm.dom (Tm.lpMap (Tm.id : Tm A A) (Tm.id : Tm B B))).comp (.var k)))) (Tm.lpMap R S)).den ρ =
      (Tm.pBody (Tm.lpMap R S) (Tm.lpMap R S)).den ρ := by
    rw [Tm.pCallAt_den ρ _ (fun ρ => Tm.domLpId_den ρ _), Tm.pBody_den _ _ _ rfl]
  rw [Tm.den_comp_eq ρ (Tm.lam _), hP, ← Tm.den_comp_eq]
  have hS : (Tm.pBody S S).den ρ = pDen (S.den ρ) := Tm.pBody_den _ _ _ rfl
  have hid : ∀ {X : Obj} (a b : X.El), (Tm.id : Tm X X).den ρ a b ↔ b = a := fun a b => by
    simp [Tm.den, Core.Rel.id, eq_comm]
  have hmem : ∀ {X : Obj} (xs : Obj.El (.arr X)) b, (Tm.mem : Tm (.arr X) X).den ρ xs b ↔ b ∈ xs := fun xs b => by
    simp [Tm.den, memDen]
  refine Tm.lamLax_den ρ (Tm.lamDom_of_bound ρ _
      (fun x => match x with | .inl a => [.inl a] | .inr (a, xs) => xs.map fun b => .inr (a, b)) fun x z h => ?_)
    (Core.Rel.le_iff.2 fun x z h => ?_) (Core.Rel.le_iff.2 fun y w h => ?_)
  · rcases x with a | ⟨a, xs⟩
    · obtain ⟨_, ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a z).1 h
      rw [(hid _ _).1 ha]; simp
    · obtain ⟨_, b, ha, hb, rfl⟩ := (Tm.lpMap_inr ρ _ _ a xs z).1 h
      rw [(hid _ _).1 ha]; exact List.mem_map.2 ⟨b, (hmem _ _).1 hb, rfl⟩
  · rw [Tm.den_comp_eq, Core.Rel.comp_apply] at h ⊢
    obtain ⟨y, hy, hz⟩ := h
    rcases x with a | ⟨a, xs⟩
    · obtain ⟨a', ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a y).1 hy
      obtain ⟨a'', h1, rfl⟩ := (Tm.lpMap_inl ρ _ _ a' z).1 hz
      rw [(hid _ _).1 h1]
      exact ⟨.inl a, (Tm.lpMap_inl ρ _ _ a _).2 ⟨a, (hid _ _).2 rfl, rfl⟩, (Tm.lpMap_inl ρ _ _ a _).2 ⟨a', ha, rfl⟩⟩
    · obtain ⟨a', ys, ha, hys, rfl⟩ := (Tm.lpMap_inr ρ _ _ a xs y).1 hy
      obtain ⟨a'', c', h1, hc, rfl⟩ := (Tm.lpMap_inr ρ _ _ a' ys z).1 hz
      rw [(hid _ _).1 h1]
      rw [hS, pDen_iff] at hys
      obtain ⟨b, hb, hs⟩ := hys.1 c' ((hmem _ _).1 hc)
      exact ⟨.inr (a, b), (Tm.lpMap_inr ρ _ _ a xs _).2 ⟨a, b, (hid _ _).2 rfl, (hmem _ _).2 hb, rfl⟩,
        (Tm.lpMap_inr ρ _ _ a b _).2 ⟨a', c', ha, hs, rfl⟩⟩
  · rw [Tm.den_comp_eq, Core.Rel.comp_apply] at h ⊢
    obtain ⟨x, hx, hw⟩ := h
    replace hx : (Tm.lpMap R (Tm.pBody S S)).den ρ x y := hx
    rcases x with a | ⟨a, xs⟩
    · obtain ⟨a', ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a y).1 hx
      obtain ⟨a'', h1, rfl⟩ := (Tm.lpMap_inl ρ _ _ a w).1 hw
      rw [(hid _ _).1 h1]
      exact ⟨.inl a', (Tm.lpMap_inl ρ _ _ a' _).2 ⟨a', (hid _ _).2 rfl, rfl⟩,
        show (Tm.lpMap R S).den ρ _ _ from (Tm.lpMap_inl ρ _ _ a _).2 ⟨a', ha, rfl⟩⟩
    · obtain ⟨a', ys, ha, hys, rfl⟩ := (Tm.lpMap_inr ρ _ _ a xs y).1 hx
      obtain ⟨a'', b, h1, hb, rfl⟩ := (Tm.lpMap_inr ρ _ _ a xs w).1 hw
      rw [(hid _ _).1 h1]
      rw [hS, pDen_iff] at hys
      obtain ⟨c', hc, hs⟩ := hys.2 b ((hmem _ _).1 hb)
      exact ⟨.inr (a', c'), (Tm.lpMap_inr ρ _ _ a' ys _).2 ⟨a', c', (hid _ _).2 rfl, (hmem _ _).2 hc, rfl⟩,
        show (Tm.lpMap R S).den ρ _ _ from (Tm.lpMap_inr ρ _ _ a b _).2 ⟨a', c', ha, hs, rfl⟩⟩

/-- `α` is natural for every relation `R`, both ways round: `L⁺(R,N(R)) α ⊑ α N(R)` and `L⁺(R,N(R))° α ⊑ α N(R)°`
    pointwise, since `N(R)` keeps the length that `α`'s `ne` tests. -/
theorem Tm.alNat_pt (ρ : Val) {A A' : Obj} {os os' : List Obj} (R : Tm A A') {x y w}
    (hx : (Tm.lpMap R ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)).den ρ x y) (hw : (alTm A os).den ρ x w) :
    ∃ z, (alTm A' os').den ρ y z ∧ mapDen (R.den ρ) w z := by
  rcases x with a | ⟨a, m⟩
  · obtain ⟨a', ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a y).1 hx
    obtain rfl := (alTm_inl ρ a w).1 hw
    exact ⟨[a'], (alTm_inl ρ a' _).2 rfl, (mapDen_all2 _ _ _).2 (.cons ha .nil)⟩
  · obtain ⟨a', m', ha, hm, rfl⟩ := (Tm.lpMap_inr ρ _ _ a m y).1 hx
    obtain ⟨rfl, hpos⟩ := (alTm_inr ρ a m w).1 hw
    rw [Tm.mapRow_den] at hm
    have hl := ((mapDen_iff _ _ _).1 hm).1
    exact ⟨a' :: m', (alTm_inr ρ a' m' _).2 ⟨rfl, hl ▸ hpos⟩,
      (mapDen_all2 _ _ _).2 (.cons ha ((mapDen_all2 _ _ _).1 hm))⟩

theorem Tm.alNat_pt' (ρ : Val) {A A' : Obj} {os os' : List Obj} (R : Tm A A') {x y z}
    (hx : (Tm.lpMap R ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)).den ρ x y) (hz : (alTm A' os').den ρ y z) :
    ∃ w, (alTm A os).den ρ x w ∧ mapDen (R.den ρ) w z := by
  rcases x with a | ⟨a, m⟩
  · obtain ⟨a', ha, rfl⟩ := (Tm.lpMap_inl ρ _ _ a y).1 hx
    obtain rfl := (alTm_inl ρ a' z).1 hz
    exact ⟨[a], (alTm_inl ρ a _).2 rfl, (mapDen_all2 _ _ _).2 (.cons ha .nil)⟩
  · obtain ⟨a', m', ha, hm, rfl⟩ := (Tm.lpMap_inr ρ _ _ a m y).1 hx
    obtain ⟨rfl, hpos⟩ := (alTm_inr ρ a' m' z).1 hz
    rw [Tm.mapRow_den] at hm
    have hl := ((mapDen_iff _ _ _).1 hm).1
    exact ⟨a :: m, (alTm_inr ρ a m _).2 ⟨rfl, hl ▸ hpos⟩,
      (mapDen_all2 _ _ _).2 (.cons ha ((mapDen_all2 _ _ _).1 hm))⟩

/-- **`eAl`**: `P(L⁺(R,N(R))) E(α) ⊑ E(α) P(N(R))`, `E(α) = Λ(∋ α)`: `Tm.lamLax_den` at `G = P(L⁺(R,N(R)))`, its two
    premises `α`'s naturality both ways (`Tm.alNat_pt`, `Tm.alNat_pt'`). -/
theorem Tm.eAl_den {A A' : Obj} {k k' : Nat} {c c' : Lean.Name} {cv cv' : Option Lean.Name}
    {os os' os₁ os₂ : List Obj} {R : Tm A A'} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ ((Tm.arg (.call [k] c cv os (Tm.pBody
          (.var k : Tm (.sum A (.prod A (.arr A))) (.sum A' (.prod A' (.arr A'))))
          ((Tm.dom (Tm.lpMap (Tm.id : Tm A A) (Tm.id : Tm (.arr A) (.arr A)))).comp (.var k))))
          (Tm.lpMap R ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R))).comp
        (Tm.lam (Tm.mem.comp (alTm A' os₁)))))
      (Tm.den ρ ((Tm.lam (Tm.mem.comp (alTm A os₂))).comp
        (Tm.pCall k' c' cv' os' ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)))) := by
  have hG : (Tm.arg (.call [k] c cv os (Tm.pBody
      (.var k : Tm (.sum A (.prod A (.arr A))) (.sum A' (.prod A' (.arr A'))))
      ((Tm.dom (Tm.lpMap (Tm.id : Tm A A) (Tm.id : Tm (.arr A) (.arr A)))).comp (.var k))))
      (Tm.lpMap R ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R))).den ρ =
      pDen ((Tm.lpMap R ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)).den ρ) :=
    Tm.pCallAt_den ρ _ (fun ρ => Tm.domLpId_den ρ _) _
  have hP : (Tm.pCall k' c' cv' os' ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)).den ρ =
      (Tm.pBody ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R) ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)).den ρ := by
    rw [Tm.pCall_den, Tm.pBody_den _ _ _ rfl]
  rw [Tm.den_comp_eq ρ (Tm.lam _), hP, ← Tm.den_comp_eq]
  have hma : ∀ {X : Obj} {o : List Obj} (xs : Obj.El (.arr (Obj.sum X (.prod X (.arr X))))) b,
      (Tm.mem.comp (alTm X o)).den ρ xs b ↔ ∃ x ∈ xs, (alTm X o).den ρ x b := fun xs b => by
    rw [Tm.den_comp_eq, Core.Rel.comp_apply]; simp [Tm.den, memDen]
  refine Tm.lamLax_den ρ (Tm.lamDom_of_bound ρ _
      (List.map fun x => match x with | .inl a => [a] | .inr (a, m) => a :: m) fun xs b h => ?_)
    (Core.Rel.le_iff.2 fun xs z h => ?_) (Core.Rel.le_iff.2 fun ys w h => ?_)
  · obtain ⟨x, hx, hb⟩ := (hma xs b).1 h
    refine List.mem_map.2 ⟨x, hx, ?_⟩
    rcases x with a | ⟨a, m⟩
    · exact ((alTm_inl ρ a b).1 hb).symm
    · exact ((alTm_inr ρ a m b).1 hb).1.symm
  · rw [Tm.den_comp_eq, Core.Rel.comp_apply] at h ⊢
    obtain ⟨ys, hP, hz⟩ := h
    rw [hG, pDen_iff] at hP
    obtain ⟨y, hy, hz⟩ := (hma ys z).1 hz
    obtain ⟨x, hx, hxy⟩ := hP.1 y hy
    obtain ⟨w, hw, hwz⟩ := Tm.alNat_pt' ρ R hxy hz
    exact ⟨w, (hma xs w).2 ⟨x, hx, hw⟩, by rw [Tm.mapRow_den]; exact hwz⟩
  · rw [Tm.den_comp_eq, Core.Rel.comp_apply] at h ⊢
    obtain ⟨xs, hP, hw⟩ := h
    replace hP : pDen ((Tm.lpMap R ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)).den ρ) xs ys := by rw [← hG]; exact hP
    rw [pDen_iff] at hP
    obtain ⟨x, hx, hw⟩ := (hma xs w).1 hw
    obtain ⟨y, hy, hxy⟩ := hP.2 x hx
    obtain ⟨z, hz, hwz⟩ := Tm.alNat_pt ρ R hxy hw
    exact ⟨z, (hma ys z).2 ⟨y, hy, hz⟩, show ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R).den ρ w z by rw [Tm.mapRow_den]; exact hwz⟩

/-- `(R×N(R)) (𝟙×ne) cons = (𝟙×ne) cons N(R)`: `cons` is natural and `N(R)` keeps a list non-empty. -/
theorem Tm.consNe_den {A A' : Obj} {os os' : List Obj} {R : Tm A A'} (ρ : Val) :
    Tm.den ρ ((((Tm.outl.comp R).pair (Tm.outr.comp ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R))).comp
      ((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.neCall A' os')))).comp
        (Tm.prim (rowOf "cons") : Tm (.prod A' (.arr A')) (.arr A'))) =
    Tm.den ρ ((((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.neCall A os))).comp
        (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A))).comp ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)) := by
  have e : ∀ {X : Obj} {o : List Obj} (p : Obj.El (.prod X (.arr X))) z,
      (((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.neCall X o))).comp
        (Tm.prim (rowOf "cons") : Tm (.prod X (.arr X)) (.arr X))).den ρ p z ↔ z = p.1 :: p.2 ∧ 0 < p.2.length := by
    intro X o p z
    have := alTm_inr ρ (os := o) p.1 p.2 z
    simpa [alTm, Tm.den, Core.Rel.union, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.graph] using this
  rw [Tm.den_comp_eq ρ (Tm.comp _ _) (Tm.prim (rowOf "cons")), Tm.den_comp_eq ρ _ ((Tm.outl.comp Tm.id).pair _),
    Core.Rel.comp_assoc, ← Tm.den_comp_eq ρ ((Tm.outl.comp Tm.id).pair _) (Tm.prim (rowOf "cons"))]
  funext p z
  apply propext
  rw [Tm.den_comp_eq ρ _ ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R)]
  simp only [Core.Rel.comp_apply]
  obtain ⟨a, m⟩ := p
  have hpair : ∀ q, ((Tm.outl.comp R).pair (Tm.outr.comp ((Tm.prim mapRow : Tm (.arr A) (.arr A')).arg R))).den ρ (a, m) q ↔
      R.den ρ a q.1 ∧ mapDen (R.den ρ) m q.2 := fun q => by
    rw [← Tm.mapRow_den]; simp [Tm.den, Core.Rel.rpair, Core.Rel.comp, Core.Rel.graph]
  simp only [hpair, e, Tm.mapRow_den]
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

end Rel.Lang
