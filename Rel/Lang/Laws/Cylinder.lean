import Rel.Lang.Laws.EstUnion
import Rel.Lang.Laws.Relator
import Rel.Lang.PreludeConcat
import Rel.Lang.PreludeDfn
import Rel.Lang.PreludeLoop
import Rel.Lang.PreludeEnds
import Rel.Lang.Laws.LamTotal
import Rel.Lang.PreludePositions
import Rel.Lang.PreludeMerge

/-! The two laws of B&dM §7.4 (pp.182-183) on the `Vec` model, over any element type and any pair test `TQ`:

* `estConcat_den`: a cheapest of each of the lists and then a cheapest of those is a cheapest of the lists laid end to
  end, `TQ` transitive (`F(est(S)) est(S) ⊑ concat est(S)`);
* `cons713_den`: the new element in front of every candidate and then a cheapest of them is beaten by a cheapest first
  and the element in front of that one, `TQ` monotone for `cons` (`(𝟙×est(R)) cons ⊑ cp F(cons) est(R)`);
* `alpha713_den`: the same on both summands of the non-empty list's shape `NE(A,X) = A + A×X`
  (`NE(𝟙,est(R)) α ⊑ cp E(α) est(R)`). -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

variable {B : Obj}

/-- **`estConcat`**: with `TQ` transitive, a member `m` of each list `xss[t]` that no other member beats, then a member
    `b` of those `m` that no other beats, is a member of `xss.flatten` that no other beats. -/
theorem estConcat_den (TQ : Core.Rel (Obj.El (.prod B B)) (Obj.El (.prod B B)))
    (htr : ∀ b c d, TQ (b, c) (b, c) → TQ (c, d) (c, d) → TQ (b, d) (b, d)) :
    mapDen (estDen TQ) ≫ estDen TQ ⊑ graph (fun xss : List (List B.El) => xss.flatten) ≫ estDen TQ := by
  refine Core.Rel.le_iff.2 ?_
  rintro xss b ⟨ys, hmap, hb⟩
  obtain ⟨hl, hT⟩ := (mapDen_iff _ xss ys).1 hmap
  obtain ⟨hby, hbmax⟩ := (estDen_iff' TQ ys b).1 hb
  refine ⟨xss.flatten, rfl, (estDen_iff' _ _ _).2 ⟨?_, fun c hc hcb => ?_⟩⟩
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hby
    exact List.mem_flatten.2 ⟨xss[t]'(by omega), List.getElem_mem _, ((estDen_iff' _ _ _).1 (hT t (by omega) ht)).1⟩
  · obtain ⟨xs, hxs, hcx⟩ := List.mem_flatten.1 hc
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hxs
    obtain ⟨hm, hmax⟩ := (estDen_iff' _ _ _).1 (hT s hs (by omega))
    have hmy : ys[s]'(by omega) ∈ ys := List.getElem_mem _
    by_cases hcm : c = ys[s]'(by omega)
    · exact hcm ▸ hbmax _ hmy (hcm ▸ hcb)
    · by_cases hmb : ys[s]'(by omega) = b
      · exact hmb ▸ hmax c hcx hcm
      · exact htr _ _ _ (hbmax _ hmy hmb) (hmax c hcx hcm)

/-- **`estConcat`** as the program elaborates it, `S` the variable `0` transitive: `F(est(S)) est(S) ⊑ concat est(S)`. -/
theorem Tm.estConcat_den {B : Obj} (ρ : Val)
    (h : Core.Rel.le (Tm.den ρ ((Tm.var 0 : Tm B B).comp (Tm.var 0))) (Tm.den ρ (Tm.var 0 : Tm B B))) :
    Core.Rel.le
      (Tm.den ρ ((((Tm.prim mapRow : Tm (.arr (.arr B)) (.arr B)).arg (Tm.est (pairTest (Tm.var 0 : Tm B B)))).comp
        (Tm.est (pairTest (Tm.var 0 : Tm B B))))))
      (Tm.den ρ (((Tm.prim (rowOf "concat") : Tm (.arr (.arr B)) (.arr B)).comp (Tm.est (pairTest (Tm.var 0 : Tm B B)))))) := by
  have htr : ∀ b c d, (pairTest (Tm.var 0 : Tm B B)).den ρ (b, c) (b, c) →
      (pairTest (Tm.var 0 : Tm B B)).den ρ (c, d) (c, d) → (pairTest (Tm.var 0 : Tm B B)).den ρ (b, d) (b, d) :=
    fun b c d h1 h2 => (Tm.pairTest_den ρ _ b d).2 (Core.Rel.le_iff.1 h b d
      ⟨c, (Tm.pairTest_den ρ _ b c).1 h1, (Tm.pairTest_den ρ _ c d).1 h2⟩)
  have key := Rel.Lang.estConcat_den ((pairTest (Tm.var 0 : Tm B B)).den ρ) htr
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Tm.est_den, Prim.den_concat]
  refine Core.Rel.le_iff.2 fun xss b hxb => ?_
  obtain ⟨c, hc, hb⟩ := Core.Rel.le_iff.1 key xss b hxb
  subst hc
  exact ⟨_, rfl, hb⟩

/-- A list keyed element by element is told apart by its key where each element's key `k` is. -/
theorem listKey_inj {β : Type} (k : β → List Nat) (hp : ∀ x y r s, k x ++ r = k y ++ s → k x = k y)
    (hk : ∀ x y, k x = k y → x = y) : ∀ xs ys : List β,
    xs.foldr (fun x t => 1 :: k x ++ t) [0] = ys.foldr (fun x t => 1 :: k x ++ t) [0] → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.foldr_cons, List.cons_append, List.cons.injEq, true_and] at h
    have e := hp x y _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [hk x y e, listKey_inj k hp hk xs ys h]

mutual
/-- **Keys tell the elements of every object apart** (a `general` atom has one element), so `Λ` has an array wherever
    the image is finite (`lamDen_total`). -/
theorem Obj.key_inj : (A : Obj) → (x y : A.El) → A.key x = A.key y → x = y
  | .atom t, x, y, h => by
    cases t
    case general => cases x; cases y; rfl
    all_goals simp only [Obj.key] at h
    case u1 => simpa using atomKey_inj (t := .u1) (a := .u1 x) (b := .u1 y) rfl rfl (by decide) h
    case u8 => simpa using atomKey_inj (t := .u8) (a := .u8 x) (b := .u8 y) rfl rfl (by decide) h
    case char => simpa using atomKey_inj (t := .char) (a := .char x) (b := .char y) rfl rfl (by decide) h
    case i8 => simpa using atomKey_inj (t := .i8) (a := .i8 x) (b := .i8 y) rfl rfl (by decide) h
    case i16 => simpa using atomKey_inj (t := .i16) (a := .i16 x) (b := .i16 y) rfl rfl (by decide) h
    case i32 => simpa using atomKey_inj (t := .i32) (a := .i32 x) (b := .i32 y) rfl rfl (by decide) h
    case date => simpa using atomKey_inj (t := .date) (a := .date x) (b := .date y) rfl rfl (by decide) h
    case i64 => simpa using atomKey_inj (t := .i64) (a := .i64 x) (b := .i64 y) rfl rfl (by decide) h
    case datetime => simpa using atomKey_inj (t := .datetime) (a := .datetime x) (b := .datetime y) rfl rfl (by decide) h
    case f32 => simpa using atomKey_inj (t := .f32) (a := .f32 x) (b := .f32 y) rfl rfl (by decide) h
    case f64 => simpa using atomKey_inj (t := .f64) (a := .f64 x) (b := .f64 y) rfl rfl (by decide) h
    case sym => simpa using atomKey_inj (t := .sym) (a := .sym x) (b := .sym y) rfl rfl (by decide) h
  | .prod a b, (x, y), (x', y'), h => by
    simp only [Obj.key] at h
    have e := Obj.key_prefix a x x' _ _ h
    rw [e, List.append_cancel_left_eq] at h
    rw [Obj.key_inj a x x' e, Obj.key_inj b y y' h]
  | .arr b, xs, ys, h => listKey_inj b.key (fun x y r s h => Obj.key_prefix b x y r s h)
      (fun x y h => Obj.key_inj b x y h) xs ys h
  | .sum a b, .inl x, .inl x', h => by
    simp only [Obj.key, List.cons.injEq, true_and] at h
    rw [Obj.key_inj a x x' h]
  | .sum a b, .inr y, .inr y', h => by
    simp only [Obj.key, List.cons.injEq, true_and] at h
    rw [Obj.key_inj b y y' h]
  | .sum _ _, .inl _, .inr _, h => by simp [Obj.key] at h
  | .sum _ _, .inr _, .inl _, h => by simp [Obj.key] at h
  | .one, (), (), _ => rfl
  | .fix F, x, y, h => Subtype.ext (listKey_inj F.shKey (fun x y r s h => Lang.PF.shKey_prefix F x y r s h)
      (fun x y h => PF.shKey_inj F x y h) x.1 y.1 h)
  | .set b, x, y, h => Subtype.ext (listKey_inj b.key (fun x y r s h => Obj.key_prefix b x y r s h)
      (fun x y h => Obj.key_inj b x y h) x.1 y.1 h)
/-- The keys of the shape rows of `F` tell them apart, `Obj.key_inj` of `F(1)`. -/
theorem PF.shKey_inj : {b : Bool} → (F : Lang.PF Obj b) → (x y : F.Sh.1) → F.shKey x = F.shKey y → x = y
  | _, .one, _, _, _ => rfl
  | _, .X _, _, _, _ => rfl
  | _, .const A, x, y, h => Obj.key_inj A x y h
  | _, .prod f g _, x, x', h => by
    simp only [Lang.PF.shKey] at h
    have e := Lang.PF.shKey_prefix f _ _ _ _ h
    rw [e, List.append_cancel_left_eq] at h
    exact Prod.ext (PF.shKey_inj f _ _ e) (PF.shKey_inj g _ _ h)
  | _, .sum f g _, x, y, h => by
    revert h
    match (x : Sum f.Sh.1 g.Sh.1), (y : Sum f.Sh.1 g.Sh.1) with
    | .inl x, .inl y => simp only [Lang.PF.shKey, List.cons.injEq, true_and]
                        exact fun h => congrArg Sum.inl (PF.shKey_inj f x y h)
    | .inr x, .inr y => simp only [Lang.PF.shKey, List.cons.injEq, true_and]
                        exact fun h => congrArg Sum.inr (PF.shKey_inj g x y h)
    | .inl _, .inr _ => simp [Lang.PF.shKey]
    | .inr _, .inl _ => simp [Lang.PF.shKey]
end

/-- `cp : α×[β] ⟶ [α×β] ≜ Λ(𝟙×∋)`, B&dM p.126 `cp(F) ≜ Λ(F(𝟙,∋))` at `F(A,X) = A×X`, as the program elaborates it. -/
def cpTm (E X : Obj) : Tm (.prod E (.arr X)) (.arr (.prod E X)) :=
  Tm.lam ((Tm.outl.comp Tm.id).pair (Tm.outr.comp Tm.mem))

/-- `cp(a, xs)` is the ascending list of the pairs `(a, x)`, `x` in `xs`. -/
theorem cp_iff (ρ : Val) {E X : Obj} (a : E.El) (xs : List X.El) (ys : List (Obj.prod E X).El) :
    (cpTm E X).den ρ (a, xs) ys ↔ ys.Pairwise (Obj.prod E X).lt ∧ ∀ p, p ∈ ys ↔ p.1 = a ∧ p.2 ∈ xs := by
  simp only [cpTm, Tm.den, lamDen_iff]
  refine and_congr_right fun _ => forall_congr' fun ⟨b, x⟩ => iff_congr Iff.rfl ?_
  simp only [Tm.den, Core.Rel.rpair, Core.Rel.comp, Core.Rel.graph, Core.Rel.id, memDen]
  exact ⟨fun ⟨⟨_, rfl, h⟩, ⟨_, rfl, hx⟩⟩ => ⟨h.symm, hx⟩, fun ⟨h, hx⟩ => ⟨⟨_, rfl, h.symm⟩, ⟨_, rfl, hx⟩⟩⟩

/-- `cp(a, xs)` exists: `Obj.key` tells the pairs `(a, x)` apart. -/
theorem cp_den (ρ : Val) {E X : Obj} (a : E.El) (xs : List X.El) :
    ∃ ys, (cpTm E X).den ρ (a, xs) ys ∧ ∀ p : (Obj.prod E X).El, p ∈ ys ↔ p.1 = a ∧ p.2 ∈ xs := by
  let T : Core.Rel (Obj.El (.prod E (.arr X))) (Obj.El (.prod E X)) := fun q p => p.1 = q.1 ∧ p.2 ∈ q.2
  obtain ⟨ys, hys⟩ := lamDen_total T (a, xs) (xs.map (a, ·)) (fun p ⟨h1, h2⟩ =>
      List.mem_map.2 ⟨p.2, h2, Prod.ext h1.symm rfl⟩)
    fun (p q : (Obj.prod E X).El) hp hq e => by
      obtain ⟨b, x⟩ := p
      obtain ⟨c, y⟩ := q
      obtain ⟨h1, -⟩ := hp
      obtain ⟨h2, -⟩ := hq
      dsimp only at h1 h2
      subst h1 h2
      simp only [Obj.key] at e
      rw [Obj.key_inj X x y (List.append_cancel_left e)]
  obtain ⟨hpw, hm⟩ := (lamDen_iff _ _ _).1 hys
  exact ⟨ys, (cp_iff ρ a xs ys).2 ⟨hpw, hm⟩, hm⟩

/-- **`cons713`** as the program elaborates it, `R` monotone for `cons`: the new element in front of the cheapest of the
    candidates is beaten by the cheapest of the candidates with the element in front of each. -/
theorem Tm.cons713_den {E : Obj} {R : Tm (.arr E) (.arr E)} (ρ : Val)
    (hmono : Core.Rel.le
      (Tm.den ρ ((Tm.outl.comp Tm.id).pair (Tm.outr.comp R) : Tm (.prod E (.arr E)) (.prod E (.arr E))))
      (Tm.den ρ (((Tm.prim (rowOf "cons") : Tm (.prod E (.arr E)) (.arr E)).comp R).comp
        (Tm.prim (rowOf "uncons") : Tm (.arr E) (.prod E (.arr E)))))) :
    Core.Rel.le
      (Tm.den ρ (((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.est (pairTest R)))).comp
        (Tm.prim (rowOf "cons") : Tm (.prod E (.arr E)) (.arr E)) : Tm (.prod E (.arr (.arr E))) (.arr E)))
      (Tm.den ρ (((cpTm E (.arr E)).comp ((Tm.prim mapRow : Tm (.arr (.prod E (.arr E))) (.arr (.arr E))).arg
        (Tm.prim (rowOf "cons") : Tm (.prod E (.arr E)) (.arr E)))).comp (Tm.est (pairTest R)))) := by
  refine Core.Rel.le_iff.2 fun ⟨a, xss⟩ c hc => ?_
  simp only [Tm.den, Tm.argDen, Tm.est_den, Prim.den_cons, Prim.den_mapRow, Core.Rel.comp, Core.Rel.rpair,
    Core.Rel.graph] at hc ⊢
  have hmo : ∀ (a : E.El) (m x : E.arr.El), R.den ρ m x → R.den ρ (a :: m) (a :: x) := by
    intro a m x h
    have h' := Core.Rel.le_iff.1 hmono (a, m) (a, x) (by
      simp only [Tm.den, Core.Rel.rpair, Core.Rel.comp, Core.Rel.graph, Core.Rel.id]
      exact ⟨⟨a, rfl, rfl⟩, m, rfl, h⟩)
    simp only [Tm.den, Prim.den_cons, Prim.den_uncons, Core.Rel.comp, Core.Rel.graph, Core.Rel.recip] at h'
    obtain ⟨_, ⟨_, rfl, hR⟩, rfl⟩ := h'
    exact hR
  obtain ⟨⟨a', m⟩, ⟨⟨b1, h1, h2⟩, ⟨b2, h3, hm⟩⟩, rfl⟩ := hc
  have ha : a = a' := h1.symm.trans h2
  subst ha
  obtain ⟨hmx, hmax⟩ := (estDen_iff' _ _ _).1 (h3 ▸ hm : estDen _ xss m)
  obtain ⟨ys, hys, hm⟩ := cp_den ρ a xss
  refine ⟨ys.map fun p => p.1 :: p.2, ⟨ys, hys, (mapDen_iff _ _ _).2 ⟨by simp, fun t ht ht' => by simp⟩⟩,
    (estDen_iff' _ _ _).2 ⟨List.mem_map.2 ⟨(a, m), (hm _).2 ⟨rfl, hmx⟩, rfl⟩, ?_⟩⟩
  intro d hd hne
  obtain ⟨⟨a', x⟩, hp, rfl⟩ := List.mem_map.1 hd
  obtain ⟨ha', hx⟩ := (hm _).1 hp
  dsimp only at ha' hx
  subst a'
  exact (Tm.pairTest_den ρ R _ _).2 (hmo a m x ((Tm.pairTest_den ρ R _ _).1
    (hmax x hx fun e => hne (e ▸ rfl))))

/-- The prelude's `ne`, `dom(at(0))`, as a call. -/
def Tm.neCall (B : Obj) (os : List Obj := [B]) : Tm (.arr B) (.arr B) :=
  .call [] `Rel.Programs.prelude.ne (some `Rel.Programs.prelude.ne.conv) os (Tm.dom (Tm.headAt (B := B)))

/-- `ne` is the coreflexive of the non-empty lists. -/
theorem Tm.neCall_den {B : Obj} {os : List Obj} (ρ : Val) (xs ys : B.arr.El) :
    (Tm.neCall B os).den ρ xs ys ↔ ys = xs ∧ 0 < xs.length := by
  change (Tm.dom (Tm.headAt (B := B))).den (Val.args [] []) xs ys ↔ _
  rw [Tm.dom_den]
  simp only [Core.Rel.inter, Core.Rel.id, Core.Rel.comp, Core.Rel.recip, Tm.headAt_den]
  constructor
  · rintro ⟨rfl, b, ⟨h, _⟩, _⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, _, ⟨h, rfl⟩, h, rfl⟩

/-- `NE(𝟙, S)`, the sum relator of the non-empty list's shape `A + A×X` with the head kept (B&dM `NE1(S)`), as the
    program elaborates it. -/
def ne1Tm {A X Y : Obj} (S : Tm X Y) : Tm (.sum A (.prod A X)) (.sum A (.prod A Y)) :=
  (Tm.inl.conv.comp (Tm.id.comp Tm.inl)).join
    (Tm.inr.conv.comp (((Tm.outl.comp Tm.id).pair (Tm.outr.comp S)).comp Tm.inr))

/-- `ne` at its converse's name, as `al°` elaborates it. -/
def Tm.neConvCall (B : Obj) (os : List Obj := [B]) : Tm (.arr B) (.arr B) :=
  .call [] `Rel.Programs.prelude.ne.conv (some `Rel.Programs.prelude.ne) os (Tm.dom (Tm.headAt (B := B)))

/-- `α = [τ, (𝟙×ne) cons] : A + A×[A] ⟶ [A]`, the constructor of the non-empty list `fix(NE(A))`. -/
def alTm (A : Obj) (os : List Obj) : Tm (.sum A (.prod A (.arr A))) (.arr A) :=
  (Tm.inl.conv.comp (Tm.prim (rowOf "τ") : Tm A (.arr A))).join
    (Tm.inr.conv.comp (((Tm.outl.comp Tm.id).pair (Tm.outr.comp (Tm.neCall A os))).comp
      (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A))))

/-- `α°` as the program elaborates it: `[τ°, cons° (𝟙×ne)]`. -/
def alConvTm (A : Obj) (os : List Obj) : Tm (.arr A) (.sum A (.prod A (.arr A))) :=
  ((Tm.prim (rowOf "τ") : Tm A (.arr A)).conv.comp Tm.inl).join
    (((Tm.prim (rowOf "uncons") : Tm (.arr A) (.prod A (.arr A))).comp
      ((Tm.outl.comp (Tm.id.comp Tm.id)).pair (Tm.outr.comp ((Tm.neConvCall A os).comp Tm.id)))).comp Tm.inr)

theorem Tm.neConvCall_den {B : Obj} {os : List Obj} (ρ : Val) (xs ys : B.arr.El) :
    (Tm.neConvCall B os).den ρ xs ys ↔ ys = xs ∧ 0 < xs.length := Tm.neCall_den (os := os) ρ xs ys

theorem ne1Tm_inl (ρ : Val) {A X Y : Obj} (S : Tm X Y) (a : A.El) (z : (Obj.sum A (.prod A Y)).El) :
    (ne1Tm S).den ρ (Sum.inl a) z ↔ z = Sum.inl a := by
  simp only [ne1Tm, Tm.den, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
    Core.Rel.rpair, Core.Rel.id]
  simp [eq_comm]

theorem ne1Tm_inr (ρ : Val) {A X Y : Obj} (S : Tm X Y) (a : A.El) (x : X.El) (z : (Obj.sum A (.prod A Y)).El) :
    (ne1Tm S).den ρ (Sum.inr (a, x)) z ↔ ∃ y, z = Sum.inr (a, y) ∧ S.den ρ x y := by
  simp only [ne1Tm, Tm.den, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
    Core.Rel.rpair, Core.Rel.id]
  simp [eq_comm]
  constructor
  · rintro ⟨_, b, ⟨rfl, h⟩, rfl⟩; exact ⟨b, rfl, h⟩
  · rintro ⟨y, rfl, h⟩; exact ⟨a, y, ⟨rfl, h⟩, rfl⟩

theorem alTm_inl (ρ : Val) {A : Obj} {os : List Obj} (a : A.El) (y : List A.El) :
    (alTm A os).den ρ (Sum.inl a) y ↔ y = [a] := by
  simp only [alTm, Tm.den, Prim.den_tau, Prim.den_cons, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl,
    Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair, Core.Rel.id]
  simp [eq_comm]

theorem alTm_inr (ρ : Val) {A : Obj} {os : List Obj} (a : A.El) (m y : List A.El) :
    (alTm A os).den ρ (Sum.inr (a, m)) y ↔ y = a :: m ∧ 0 < m.length := by
  simp only [alTm, Tm.den, Prim.den_tau, Prim.den_cons, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl,
    Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair, Core.Rel.id]
  simp [Tm.neCall_den, eq_comm]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl, h⟩, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨a, m, ⟨rfl, rfl, h⟩, rfl⟩

theorem alConvTm_iff (ρ : Val) {A : Obj} {os : List Obj} (y : List A.El) (x : (Obj.sum A (.prod A (.arr A))).El) :
    (alConvTm A os).den ρ y x ↔ (alTm A os).den ρ x y := by
  rcases x with a | ⟨a, m⟩
  · rw [alTm_inl]
    simp only [alConvTm, Tm.den, Prim.den_tau, Prim.den_uncons, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl,
      Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair, Core.Rel.id]
    simp [eq_comm]
  · rw [alTm_inr]
    simp only [alConvTm, Tm.den, Prim.den_tau, Prim.den_uncons, Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl,
      Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair, Core.Rel.id]
    simp [Tm.neConvCall_den, eq_comm]
    constructor
    · rintro ⟨_, _, rfl, rfl, rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨a, m, rfl, rfl, rfl, h⟩

/-- **`alpha713`** (B&dM 7.13 on `NE`): `R` monotone for `α` (`NE(𝟙,R) ⊑ α R α°`, which forces `R` to relate only
    non-empty lists), then the cheapest of the candidates under `NE(𝟙,est(R))` is beaten by the cheapest of the
    candidates `cp` makes, each through `α`. The `A+A×X` summand's `inl` is `est` of a singleton, its `inr` follows
    `cons713_den`'s argument with `ne`. -/
theorem Tm.alpha713_den {A : Obj} {os : List Obj} {R : Tm (.arr A) (.arr A)} (ρ : Val)
    (hmono : Core.Rel.le (Tm.den ρ (ne1Tm R)) (Tm.den ρ (((alTm A os).comp R).comp (alConvTm A os)))) :
    Core.Rel.le (Tm.den ρ ((ne1Tm (Tm.est (pairTest R))).comp (alTm A os)))
      (Tm.den ρ (((Tm.lam (ne1Tm Tm.mem)).comp (Tm.lam (Tm.mem.comp (alTm A os)))).comp (Tm.est (pairTest R)))) := by
  have hmo : ∀ (a : A.El) (m x : List A.El), R.den ρ m x → R.den ρ (a :: m) (a :: x) := by
    intro a m x h
    have h' := Core.Rel.le_iff.1 hmono (Sum.inr (a, m)) (Sum.inr (a, x)) ((ne1Tm_inr ρ R a m _).2 ⟨x, rfl, h⟩)
    simp only [Tm.den, Core.Rel.comp] at h'
    obtain ⟨p, ⟨q, hq, hR⟩, hc⟩ := h'
    rw [alConvTm_iff] at hc
    obtain ⟨rfl, -⟩ := (alTm_inr ρ a m q).1 hq
    obtain ⟨rfl, -⟩ := (alTm_inr ρ a x p).1 hc
    exact hR
  refine Core.Rel.le_iff.2 fun x c hc => ?_
  simp only [Tm.den, Core.Rel.comp] at hc ⊢
  obtain ⟨z, hz, hal⟩ := hc
  rcases x with a | ⟨a, xss⟩
  · obtain rfl := (ne1Tm_inl ρ _ a z).1 hz
    obtain rfl := (alTm_inl ρ a c).1 hal
    refine ⟨[[a]], ⟨[Sum.inl a], (lamDen_iff _ _ _).2 ⟨by simp, fun b => ?_⟩, (lamDen_iff _ _ _).2 ⟨by simp, fun b => ?_⟩⟩, ?_⟩
    · rw [ne1Tm_inl]; simp
    · simp only [Core.Rel.comp, memDen, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨Sum.inl a, rfl, (alTm_inl ρ a _).2 rfl⟩
      · rintro ⟨_, rfl, h⟩; exact (alTm_inl ρ a _).1 h
    · rw [Tm.est_den]
      exact (estDen_iff' _ _ _).2 ⟨by simp, fun d hd hne => absurd (List.mem_singleton.1 hd) hne⟩
  · obtain ⟨m, rfl, hm⟩ := (ne1Tm_inr ρ _ a xss z).1 hz
    obtain ⟨rfl, hpos⟩ := (alTm_inr ρ a m c).1 hal
    rw [Tm.est_den] at hm
    obtain ⟨hmx, hmax⟩ := (estDen_iff' _ _ _).1 hm
    obtain ⟨ys, hys⟩ := lamDen_total ((ne1Tm (Tm.mem : Tm (.arr (.arr A)) (.arr A))).den ρ) (Sum.inr (a, xss))
      (xss.map fun x => Sum.inr (a, x))
      (fun b hb => by
        obtain ⟨y, rfl, hy⟩ := (ne1Tm_inr ρ _ a xss b).1 hb
        exact List.mem_map.2 ⟨y, hy, rfl⟩)
      (fun b c _ _ e => Obj.key_inj _ b c e)
    obtain ⟨hpw, hysm⟩ := (lamDen_iff _ _ _).1 hys
    obtain ⟨ws, hws⟩ := lamDen_total ((Tm.mem.comp (alTm A os) : Tm (.arr (Obj.sum A (.prod A (.arr A)))) (.arr A)).den ρ) ys
      (xss.map (a :: ·))
      (fun b hb => by
        obtain ⟨z, hz, hb⟩ := hb
        obtain ⟨y, rfl, hy⟩ := (ne1Tm_inr ρ _ a xss z).1 ((hysm z).1 hz)
        obtain ⟨rfl, -⟩ := (alTm_inr ρ a y b).1 hb
        exact List.mem_map.2 ⟨y, hy, rfl⟩)
      (fun b c _ _ e => Obj.key_inj _ b c e)
    obtain ⟨-, hwsm⟩ := (lamDen_iff _ _ _).1 hws
    refine ⟨ws, ⟨ys, hys, hws⟩, ?_⟩
    rw [Tm.est_den]
    refine (estDen_iff' _ _ _).2 ⟨(hwsm _).2 ⟨Sum.inr (a, m), (hysm _).2 ((ne1Tm_inr ρ _ a xss _).2 ⟨m, rfl, hmx⟩),
      (alTm_inr ρ a m _).2 ⟨rfl, hpos⟩⟩, fun d hd hne => ?_⟩
    obtain ⟨z, hz, hd⟩ := (hwsm d).1 hd
    obtain ⟨y, rfl, hy⟩ := (ne1Tm_inr ρ _ a xss z).1 ((hysm z).1 hz)
    obtain ⟨rfl, -⟩ := (alTm_inr ρ a y d).1 hd
    exact (Tm.pairTest_den ρ R _ _).2 (hmo a m y ((Tm.pairTest_den ρ R _ _).1
      (hmax y hy fun e => hne (e ▸ rfl))))

/-- `F` is a functor on `mapDen`: `F(T) F(U) = F(T U)`. -/
theorem mapDen_comp {A B C : Obj} (T : Core.Rel (Obj.El A) (Obj.El B)) (U : Core.Rel (Obj.El B) (Obj.El C)) :
    mapDen T ≫ mapDen U = mapDen (T ≫ U) := by
  rw [mapDen_eq_listRelator, mapDen_eq_listRelator, mapDen_eq_listRelator]; exact listRelator.map_comp T U

/-- `F(T) F(U) = F(T U)` as the program elaborates it. -/
theorem Tm.Fcomp_den {A B C : Obj} (ρ : Val) :
    Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp
      ((Tm.prim mapRow : Tm (.arr B) (.arr C)).arg (Tm.var 1 : Tm B C))) =
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr C)).arg ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C))) := by
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow]; exact mapDen_comp _ _

/-- `(𝟙×T)(𝟙×U) = (𝟙×(T U))` as the program elaborates it. -/
theorem Tm.prodComp_den {E A B C : Obj} (ρ : Val) :
    Tm.den ρ (((Tm.outl.comp Tm.id : Tm (.prod E A) E).pair (Tm.outr.comp (Tm.var 0 : Tm A B))).comp
      ((Tm.outl.comp Tm.id : Tm (.prod E B) E).pair (Tm.outr.comp (Tm.var 1 : Tm B C)))) =
    Tm.den ρ ((Tm.outl.comp Tm.id : Tm (.prod E A) E).pair (Tm.outr.comp ((Tm.var 0 : Tm A B).comp (Tm.var 1 : Tm B C)))) := by
  funext p q; apply propext
  obtain ⟨e, a⟩ := p; obtain ⟨e', c⟩ := q
  simp only [Tm.den, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id]
  constructor
  · rintro ⟨⟨e1, b⟩, ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, hb⟩⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, hc⟩⟩
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, _, hb, hc⟩⟩
  · rintro ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, b, hb, hc⟩⟩
    exact ⟨⟨_, b⟩, ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, hb⟩⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, hc⟩⟩

theorem Prim.den_zip {A B : Obj} :
    Prim.den (rowOf "zip") (.prod (.arr A) (.arr B)) (.arr (.prod A B)) [] =
      Core.Rel.graph fun p : List A.El × List B.El => p.1.zip p.2 := by
  have hs : (rowOf "zip").sig = ([], .prod (.list (.var {} "A")) (.list (.var {} "B")),
      .list (.prod (.var {} "A") (.var {} "B"))) := rfl
  have ho : (rowOf "zip").objs (.prod (.arr A) (.arr B)) (.arr (.prod A B)) [] = some [A, B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "zip").sym) =
      some ⟨RowCode.zip, fun _ _ => Core.Rel.graph fun p => p.1.zip p.2⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; rw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `take({(∗,-1)}) at(0)` is `last`: `Tm.cutLit_takeLast` then `Tm.headAt_den`. -/
theorem Tm.cutLit_lastAt (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (k : Nat)
    (xs : Obj.El (.arr B)) (a : Obj.El B) :
    Tm.den ρ (.comp (B := .arr B) (Tm.cutLit B c cv os k .outl .outr
      ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
        "000000000000008001000000000000000a0000000000000000"]) Tm.headAt) xs a ↔ ∃ ys, xs = ys ++ [a] := by
  simp only [Tm.den, Core.Rel.comp, Tm.cutLit_takeLast, Tm.headAt_den]
  constructor
  · rintro ⟨_, ⟨bs, b, rfl, rfl⟩, -, rfl⟩; exact ⟨bs, rfl⟩
  · rintro ⟨bs, rfl⟩; exact ⟨[a], ⟨bs, a, rfl, rfl⟩, by simp, rfl⟩

/-- `moves` of the cylinder program as it elaborates (`moves(x) = (up(x), x, down(x))`, `up = ⟨drop(1), at(0) τ⟩cat`,
    `down = ⟨take(-1) at(0) τ, drop(-1)⟩cat`, `moves ≜ ⟦up, 𝟙, down⟧ = ⟨up, ⟨𝟙, down τ⟩cons⟩cons`): `take`/`drop` are
    `Tm.cutLit` calls of the prelude at the object instantiation `os`, `at(0)` is `Tm.headAt`. -/
def Tm.upCall (B : Obj) (os : List Obj) : Tm (.arr B) (.arr B) :=
  Tm.call [] `Rel.Programs.listFix.up (some `Rel.Programs.listFix.up.conv) os
    (.comp (B := .prod (.arr B) (.arr B))
    (.pair (Tm.cutLit B `Rel.Programs.prelude.drop (some `Rel.Programs.prelude.drop.conv) os 1 .outr .outl
        ["0100000000000000010000000000000000000000000000000100000000000000",
          "000000000000008001000000000000000a0000000000000000"])
      (.comp (B := B) Tm.headAt (.prim (rowOf "τ")))) (.prim (rowOf "cat")))

def Tm.downCall (B : Obj) (os : List Obj) : Tm (.arr B) (.arr B) :=
  Tm.call [] `Rel.Programs.listFix.down (some `Rel.Programs.listFix.down.conv) os
    (.comp (B := .prod (.arr B) (.arr B))
    (.pair (.comp (B := B) (.comp (B := .arr B)
        (Tm.cutLit B `Rel.Programs.prelude.take (some `Rel.Programs.prelude.take.conv) os 1 .outl .outr
          ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
            "000000000000008001000000000000000a0000000000000000"]) Tm.headAt) (.prim (rowOf "τ")))
      (Tm.cutLit B `Rel.Programs.prelude.drop (some `Rel.Programs.prelude.drop.conv) os 1 .outr .outl
        ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
          "000000000000008001000000000000000a0000000000000000"])) (.prim (rowOf "cat")))

theorem Tm.upCall_den (ρ : Val) {B : Obj} {os : List Obj} (xs ys : Obj.El (.arr B)) :
    (Tm.upCall B os).den ρ xs ys ↔ ∃ a as, xs = a :: as ∧ ys = as ++ [a] := by
  simp only [Tm.upCall, Tm.den, Core.Rel.comp, Core.Rel.rpair, Prim.den_tau, Prim.den_cat, Tm.cutLit_dropOne,
    Tm.headAt_den]
  constructor
  · rintro ⟨q, ⟨⟨a, hxa⟩, c', ⟨h, hc'⟩, hq2⟩, hy⟩
    refine ⟨a, q.1, hxa, ?_⟩
    rw [hy, hq2]; subst hxa; simpa using hc'
  · rintro ⟨a, as, rfl, rfl⟩
    exact ⟨(as, [a]), ⟨⟨a, rfl⟩, a, ⟨by simp, by simp⟩, rfl⟩, rfl⟩

theorem Tm.downCall_den (ρ : Val) {B : Obj} {os : List Obj} (xs ys : Obj.El (.arr B)) :
    (Tm.downCall B os).den ρ xs ys ↔ ∃ bs c, xs = bs ++ [c] ∧ ys = c :: bs := by
  simp only [Tm.downCall, ↓Tm.cutLit_lastAt, Tm.den, Core.Rel.comp, Core.Rel.rpair, Prim.den_tau, Prim.den_cat,
    Tm.cutLit_dropLast]
  constructor
  · rintro ⟨s, ⟨⟨e, ⟨zs, hzs⟩, hs1⟩, ⟨f, hf⟩⟩, hy⟩
    obtain ⟨-, he⟩ := List.append_inj' (hzs.symm.trans hf) (by simp)
    obtain rfl : e = f := List.singleton_inj.1 he
    exact ⟨s.2, e, hf, by rw [hy, hs1]; rfl⟩
  · rintro ⟨bs, c, rfl, rfl⟩
    exact ⟨([c], bs), ⟨⟨c, ⟨bs, rfl⟩, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩

def Tm.movesCall (B : Obj) (os : List Obj) : Tm (.arr B) (.arr (.arr B)) :=
  .comp (B := .prod (.arr B) (.arr (.arr B)))
    (.pair (Tm.upCall B os)
      (.comp (B := .prod (.arr B) (.arr (.arr B)))
        (.pair .id (.comp (B := .arr B) (Tm.downCall B os) (.prim (rowOf "τ"))))
        (.prim (rowOf "cons"))))
    (.prim (rowOf "cons"))

theorem Tm.movesCall_den (ρ : Val) {B : Obj} {os : List Obj} (xs : Obj.El (.arr B)) (zs : Obj.El (.arr (.arr B))) :
    (Tm.movesCall B os).den ρ xs zs ↔
      ∃ a as bs c, xs = a :: as ∧ xs = bs ++ [c] ∧ zs = [as ++ [a], xs, c :: bs] := by
  simp only [Tm.movesCall, Tm.upCall, Tm.downCall, ↓Tm.cutLit_lastAt, Tm.den, Core.Rel.comp, Core.Rel.rpair, Core.Rel.id, Prim.den_tau,
    Prim.den_cat, Prim.den_cons, Tm.cutLit_dropOne, Tm.headAt_den, Tm.cutLit_dropLast]
  constructor
  · rintro ⟨p, ⟨⟨q, ⟨⟨a, hxa⟩, c', ⟨h, hc'⟩, hq2⟩, hpq⟩,
      ⟨r, ⟨hr1, d, ⟨s, ⟨⟨e, ⟨ys, hys⟩, hs1⟩, ⟨f, hf⟩⟩, hd⟩, hr2⟩, hpr⟩⟩, hz⟩
    have hc : c' = a := by subst hxa; simpa using hc'
    obtain ⟨-, he⟩ := List.append_inj' (hys.symm.trans hf) (by simp)
    have he' : e = f := List.singleton_inj.1 he
    refine ⟨a, q.1, s.2, f, hxa, hf, ?_⟩
    rw [hz, hpq, hpr, hr1, hr2, hd, hs1, hq2, hc]
    simp [he']
  · rintro ⟨a, as, bs, c, h1, h2, rfl⟩
    exact ⟨(as ++ [a], [xs, c :: bs]), ⟨⟨(as, [a]), ⟨⟨a, h1⟩, a, ⟨by simp [h1], by simp [h1]⟩, rfl⟩, rfl⟩,
      ⟨(xs, [c :: bs]), ⟨rfl, c :: bs, ⟨([c], bs), ⟨⟨c, ⟨bs, h2⟩, rfl⟩, ⟨c, h2⟩⟩, rfl⟩, rfl⟩, rfl⟩⟩, rfl⟩

theorem All2.append {α β : Type} {R : α → β → Prop} {l₁ l₁' l₂ l₂'} (h1 : All2 R l₁ l₁') (h2 : All2 R l₂ l₂') :
    All2 R (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => exact .cons h ih

theorem All2.snoc_right {α β : Type} {R : α → β → Prop} :
    ∀ {bs : List β} {xs : List α} {c : β}, All2 R xs (bs ++ [c]) → ∃ ys d, xs = ys ++ [d] ∧ All2 R ys bs ∧ R d c := by
  intro bs
  induction bs with
  | nil => intro xs c h; cases h with | cons hr ht => cases ht; exact ⟨[], _, rfl, .nil, hr⟩
  | cons b bs ih =>
    intro xs c h
    cases h with | cons hr ht => obtain ⟨ys, d, rfl, h1, h2⟩ := ih ht; exact ⟨_ :: ys, d, rfl, .cons hr h1, h2⟩

/-- `F(S) moves ⊑ moves F(F(S))` as the program elaborates it, `S` the variable `0`, the calls of `moves` at the object
    instantiations `os` (of `S`'s target) and `os'` (of its source). -/
theorem Tm.movesLax_den {A B : Obj} {os os' : List Obj} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B)).comp (Tm.movesCall B os)))
      (Tm.den ρ ((Tm.movesCall A os').comp ((Tm.prim mapRow : Tm (.arr (.arr A)) (.arr (.arr B))).arg
        ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg (Tm.var 0 : Tm A B))))) := by
  refine Core.Rel.le_iff.2 fun xs zs h => ?_
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Core.Rel.comp] at h ⊢
  obtain ⟨ys, hxy, hm⟩ := h
  obtain ⟨a', as', bs', c', hy1, hy2, rfl⟩ := (Tm.movesCall_den ρ _ _).1 hm
  subst hy1
  rw [mapDen_all2] at hxy
  obtain ⟨bs, c, hxs, hb, hSc⟩ := All2.snoc_right (hy2 ▸ hxy)
  cases hxy with
  | cons hSa hSas =>
    refine ⟨[_ ++ [_], _ :: _, c :: bs], (Tm.movesCall_den ρ _ _).2 ⟨_, _, bs, c, rfl, hxs, rfl⟩, ?_⟩
    rw [mapDen_all2]
    exact .cons ((mapDen_all2 _ _ _).2 (All2.append hSas (.cons hSa .nil)))
      (.cons ((mapDen_all2 _ _ _).2 (.cons hSa hSas)) (.cons ((mapDen_all2 _ _ _).2 (.cons hSc hb)) .nil))

/-- `F` of a function `f` maps it over the list. -/
theorem mapDen_graph {A B : Obj} (f : A.El → B.El) (m : List A.El) (w : List B.El) :
    mapDen (fun p ys => ys = f p : Core.Rel (Obj.El A) (Obj.El B)) m w ↔ w = m.map f := by
  rw [mapDen_iff]
  constructor
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simp [hl]) fun t h1 h2 => ?_
    rw [List.getElem_map]; exact h t (by simpa using h2) h1
  · rintro rfl; exact ⟨by simp, fun t ht ht' => by simp⟩

/-- `ran(⟨⟩ nil)` at `[V]`: the base `[nil, S]` of a fold over `[nil, cons]` as the program elaborates it. -/
abbrev ranNil (V : Obj) : Tm (.arr V) (.arr V) :=
  (Tm.prim ranRow : Tm (.arr V) (.arr V)).arg (((Tm.uni (Gen.oneV false (USize.ofNat 1)).fst : Tm .one .one).comp
    (Tm.prim nilRow : Tm .one (.arr V))))

end Rel.Lang

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- `τ ⊑ τ τ est(S)`: `est(S)` of a one-element list is its element. -/
theorem Tm.tauEstPt_den {A : Obj} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ (Tm.prim (rowOf "τ") : Tm A A.arr))
      (Tm.den ρ (((Tm.prim (rowOf "τ") : Tm A A.arr).comp (Tm.prim (rowOf "τ") : Tm A.arr A.arr.arr)).comp
        (Tm.est (pairTest (Tm.var 0 : Tm A.arr A.arr))))) := by
  refine Core.Rel.le_iff.2 fun x ys h => ?_
  simp only [Tm.den, Core.Rel.comp, Tm.est_den, Prim.den_tau, Core.Rel.graph] at h ⊢
  subst h
  refine ⟨[[x]], ⟨[x], rfl, rfl⟩, (estDen_iff _ _ _).2 ⟨by simp, ?_⟩⟩
  rintro ⟨c, hc, hne, -⟩
  simp at hc
  exact hne (by simp [hc])

end Rel.Lang

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- **`Λ` is lax natural for the Egli-Milner relator**: `G φ ⊑ ψ S` and `G° ψ ⊑ φ S°` give `G Λ(φ) ⊑ Λ(ψ) P(S)`, with
    `P(S) = (∋ S)/∋ ∩ ((∋ S°)/∋)°` (B&dM §7.4). `movesLax` has `φ`, `ψ` the one `up ∪ 𝟙 ∪ down` at `G`'s two objects.
    `Λ(ψ)` must exist at every point: where it does not, the left side can hold and the right cannot. -/
theorem lamDen_lax {A B C D : Obj} (G : Core.Rel (Obj.El C) (Obj.El A)) (φ : Core.Rel (Obj.El A) (Obj.El B))
    (ψ : Core.Rel (Obj.El C) (Obj.El D)) (S : Core.Rel (Obj.El D) (Obj.El B)) (hψ : ∀ c, ∃ ys, lamDen ψ c ys)
    (h1 : Core.Rel.le (Core.Rel.comp G φ) (Core.Rel.comp ψ S))
    (h2 : Core.Rel.le (Core.Rel.comp (Core.Rel.recip G) ψ) (Core.Rel.comp φ (Core.Rel.recip S))) :
    Core.Rel.le (Core.Rel.comp G (lamDen φ))
      (Core.Rel.comp (lamDen ψ)
        (Core.Rel.inter
          (rdivDen (Core.Rel.comp (Core.Rel.id _) (Core.Rel.comp memDen S)) (Core.Rel.comp (Core.Rel.id _) memDen)
            (Core.Rel.id _) (Core.Rel.id _))
          (Core.Rel.recip (rdivDen (Core.Rel.comp (Core.Rel.id _) (Core.Rel.comp memDen (Core.Rel.recip S)))
            (Core.Rel.comp (Core.Rel.id _) memDen) (Core.Rel.id _) (Core.Rel.id _))))) := by
  refine Core.Rel.le_iff.2 fun a zs ⟨a', hG, hl⟩ => ?_
  obtain ⟨ys, hy⟩ := hψ a
  obtain ⟨-, hm⟩ := (lamDen_iff _ _ _).1 hy
  obtain ⟨-, hm'⟩ := (lamDen_iff _ _ _).1 hl
  refine ⟨ys, hy, rdivDen_iff.2 ⟨fun c hc => ?_, .inr ⟨⟨ys, rfl⟩, zs, rfl⟩⟩, rdivDen_iff.2 ⟨fun b hb => ?_, .inr ⟨⟨zs, rfl⟩, ys, rfl⟩⟩⟩
  · obtain ⟨x, hx, hS⟩ := Core.Rel.le_iff.1 h1 a c ⟨a', hG, ((hm' c).1 (by obtain ⟨_, rfl, hc'⟩ := hc; exact hc'))⟩
    exact ⟨ys, rfl, x, (hm x).2 hx, hS⟩
  · obtain ⟨_, rfl, hb'⟩ := hb
    obtain ⟨z, hz, hS⟩ := Core.Rel.le_iff.1 h2 a' b ⟨a, hG, (hm b).1 hb'⟩
    exact ⟨zs, rfl, z, (hm' z).2 hz, hS⟩

/-- `lamDen_lax` as the program elaborates it (`P(S)` with the universes `𝟙`), `Λ(ψ)` defined at every point. -/
theorem Tm.lamLax_den {A B C D : Obj} {G : Tm C A} {φ : Tm A B} {ψ : Tm C D} {S : Tm D B} (ρ : Val)
    (h : (Tm.dom (.lam ψ)).den ρ = (Tm.id (A := C)).den ρ)
    (h1 : Core.Rel.le (Tm.den ρ (G.comp φ)) (Tm.den ρ (ψ.comp S)))
    (h2 : Core.Rel.le (Tm.den ρ (G.conv.comp ψ)) (Tm.den ρ (φ.comp S.conv))) :
    Core.Rel.le (Tm.den ρ (G.comp φ.lam))
      (Tm.den ρ (ψ.lam.comp
        (((Tm.id.comp (Tm.mem.comp S)).rdiv (Tm.id.comp Tm.mem) Tm.id Tm.id).meet
          ((Tm.id.comp (Tm.mem.comp S.conv)).rdiv (Tm.id.comp Tm.mem) Tm.id Tm.id).conv))) :=
  lamDen_lax _ _ _ _ (Tm.entire_of_dom h) h1 h2

end Rel.Lang
