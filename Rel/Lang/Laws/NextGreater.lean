module public import Rel.Programs.Prelude.Lean

public import Rel.Lang.Laws.LamTotal public import Rel.Lang.Laws.AopA7_7_TakeWhile public meta import Rel.Lang.Laws.AopA7_7_TakeWhile public meta import Rel.Programs.Prelude.Lean  public meta import Rel.Lang.Laws.LamTotal @[expose] public section

/-! # The next greater element: the least larger later one, by the monotone stack over `asc`

LeetCode 975's jump (`Rel/Programs/OddEvenJump.lean`): from `i` the `j > i` with `c j ≥ c i` of least `(c j, j)`.
Its derivation: the candidates are the later indices of larger key (`OddEvenJump.candLex`); the two-step least (least value, then least index) is the least key `⟨c, 𝟙⟩` (`estLex`); `iasc`
numbers the keys in order (`ascTransport`), so the jump is the least later rank whose index is larger; that is the
next greater element of `iasc`, which the monotone stack computes (`MonoStack.nxtSpec`, a calc over `stackNil`, `stackCons` and `nextInLink`; B&dM ch. 8 thinning: the stack is
the set of records seen from the right, `V(p) = {p} ∪ {q ∈ V(p+1) | s q > s p}`). Each reads list cells or a set's
members, which no relation law of `Rel.Prog` names, so each is proved pointwise. -/

namespace Rel.Prog
open Rel.Prelude

/-- the key `i ↦ (c i, i)` in its lexicographic order (`OddEvenJump.keyLt`), spelled out: this module cannot
    import the program that names it -/
local notation:max "keyLt " c:max => (c ≫ (· < ·) ≫ c° ⊔ (c ≫ c° ⊓ (· < ·)))

/-- `Λ(R) est(Q)` where `Λ(R)` has an array at `a`: an `R`-image `Q`-below or equal to every other -/
theorem lamEst_iff_of {X B : Obj} (R : X ⟶ B) (Q : B ⟶ B) {a : X.El} (hR : ∃ ys, Rel.Lang.lamDen R a ys) (b : B.El) :
    (Λ R ≫ est Q) a b ↔ R a b ∧ ∀ b', R a b' → (Q ⊔ 𝟙) b b' := by
  have hl : Λ R ≫ est Q = Rel.Lang.lamDen R ≫ («∋» ⊓ ((Q ⊔ 𝟙) / «∋»)°) := by
    rw [estSet, Row.est_cor, ← Relation.comp_assoc, Λ_elems]
  rw [hl]
  obtain ⟨ys, hys⟩ := hR
  have hm := ((Rel.Lang.lamDen_iff R a ys).1 hys).2
  simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Core.Rel.rdiv_apply, «∋», Rel.Lang.memDen]
  constructor
  · rintro ⟨zs, hz, hb, hq⟩
    obtain rfl := Rel.Lang.lamDen_unique R hys hz
    exact ⟨(hm b).1 hb, fun b' h => hq b' ((hm b').2 h)⟩
  · rintro ⟨hb, hq⟩
    exact ⟨ys, hys, (hm b).2 hb, fun b' h => hq b' ((hm b').1 h)⟩

/-- `lamEst_iff_of` at a flat object, where `Λ(R)` has an array at every point -/
theorem lamEst_iff {X B : Obj} (hB : B.flat = true) (R : X ⟶ B) (Q : B ⟶ B) (a : X.El) (b : B.El) :
    (Λ R ≫ est Q) a b ↔ R a b ∧ ∀ b', R a b' → (Q ⊔ 𝟙) b b' := lamEst_iff_of R Q (Rel.Lang.lamDen_of_flat hB R a) b

/-- `Λ(R) est(Q)` reads `Q` only between two images of one point: where `R°R ∩ Q = R°R ∩ Q'`, `est(Q)` and
    `est(Q')` pick alike (B&dM §7.1: the order may be changed off the pairs a choice compares) -/
@[rel law] theorem lamEstSwap {X B : Obj} (R : X ⟶ B) (Q Q' : B ⟶ B) (h : R° ≫ R ⊓ Q = R° ≫ R ⊓ Q') :
    Λ R ≫ est Q = Λ R ≫ est Q' := by
  have hl : ∀ Q : B ⟶ B, Λ R ≫ est Q = Rel.Lang.lamDen R ≫ («∋» ⊓ ((Q ⊔ 𝟙) / «∋»)°) := fun Q => by
    rw [estSet, Row.est_cor, ← Relation.comp_assoc, Λ_elems]
  rw [hl, hl]
  funext a b
  refine propext (exists_congr fun ys => and_congr_right fun hys => ?_)
  have hm := ((Rel.Lang.lamDen_iff R a ys).1 hys).2
  simp only [Pi.inf_apply, inf_Prop_eq, flip, Core.Rel.rdiv_apply, «∋», Rel.Lang.memDen]
  refine and_congr_right fun hb => forall_congr' fun c => imp_congr_right fun hc => ?_
  have e := congrFun (congrFun h b) c
  simp only [Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip] at e
  have hp : ∃ y, R y b ∧ R y c := Exists.intro a (And.intro ((hm b).1 hb) ((hm c).1 hc))
  simp only [Pi.sup_apply, sup_Prop_eq]
  exact or_congr_left (Iff.intro (fun q => ((Iff.of_eq e).1 (And.intro hp q)).2) (fun q => ((Iff.of_eq e).2 (And.intro hp q)).2))

/-- `Λ(R) est(Q)` at a point reads only `R`'s image of it -/
theorem lamEst_congr {X X' B : Obj} (R : X ⟶ B) (R' : X' ⟶ B) (Q : B ⟶ B) {a : X.El} {a' : X'.El}
    (h : ∀ b, R a b ↔ R' a' b) (w : B.El) : (Λ R ≫ est Q) a w ↔ (Λ R' ≫ est Q) a' w := by
  have hl : ∀ {Y : Obj} (T : Y ⟶ B), Λ T ≫ est Q = Rel.Lang.lamDen T ≫ («∋» ⊓ ((Q ⊔ 𝟙) / «∋»)°) := fun T => by
    rw [estSet, Row.est_cor, ← Relation.comp_assoc, Λ_elems]
  rw [hl, hl]
  simp only [Relation.Comp, Rel.Lang.lamDen_iff, h]

/-- `Λ` over a two-branch join on the partition `C ∪ (𝟙 - C) = 𝟙` takes `est` into each branch (B&dM §7.1: a choice
    by cases is the choice of each case) -/
@[rel law] theorem lamCaseEst {X B : Obj} (C : X ⟶ X) (hC : C ≤ 𝟙) (Y Z : X ⟶ B) (Q : B ⟶ B) :
    Λ (C ≫ Y ⊔ (𝟙 - C) ≫ Z) ≫ est Q = C ≫ Λ Y ≫ est Q ⊔ (𝟙 - C) ≫ Λ Z ≫ est Q := by
  funext a w
  have hc : ∀ x, C a x → a = x := fun x h => hC a x h
  by_cases ha : C a a
  · have e : ∀ b, (C ≫ Y ⊔ (𝟙 - C) ≫ Z) a b ↔ Y a b := fun b => Iff.intro
      (fun h => h.elim (fun ⟨x, hx, hy⟩ => (hc x hx) ▸ hy) fun ⟨x, hx, _⟩ => (hx.2 ((hx.1 : a = x) ▸ ha)).elim)
      fun h => Or.inl (Exists.intro a (And.intro ha h))
    refine propext ((lamEst_congr _ Y Q e w).trans (Iff.intro (fun h => Or.inl (Exists.intro a (And.intro ha h)))
      fun h => h.elim (fun ⟨x, hx, hy⟩ => (hc x hx) ▸ hy) fun ⟨x, hx, _⟩ => (hx.2 ((hx.1 : a = x) ▸ ha)).elim))
  · have e : ∀ b, (C ≫ Y ⊔ (𝟙 - C) ≫ Z) a b ↔ Z a b := fun b => Iff.intro
      (fun h => h.elim (fun ⟨x, hx, _⟩ => (ha ((hc x hx) ▸ hx)).elim) fun ⟨x, hx, hz⟩ => (hx.1 : a = x) ▸ hz)
      fun h => Or.inr (Exists.intro a (And.intro (And.intro rfl ha) h))
    refine propext ((lamEst_congr _ Z Q e w).trans (Iff.intro (fun h => Or.inr (Exists.intro a (And.intro (And.intro rfl ha) h)))
      fun h => h.elim (fun ⟨x, hx, _⟩ => (ha ((hc x hx) ▸ hx)).elim) fun ⟨x, hx, hz⟩ => (hx.1 : a = x) ▸ hz))

/-- On a coreflexive `J`, `est(Q)` over `G` is `est(Q)` over a part `H` of `G` that `Q`-dominates it, `Q ∪ 𝟙` a
    partial order (B&dM §7.1: a choice may skip the candidates another one beats) -/
@[rel law] theorem lamEstDominate {X B : Obj} (J : X ⟶ X) (G H : X ⟶ B) (Q : B ⟶ B) (hJ : J ≤ 𝟙)
    (hG : ∀ a, ∃ ys, Rel.Lang.lamDen G a ys) (hH : ∀ a, ∃ ys, Rel.Lang.lamDen H a ys)
    (hHG : J ≫ H ≤ J ≫ G) (hGH : J ≫ G ≤ J ≫ H ≫ (Q ⊔ 𝟙))
    (htr : (Q ⊔ 𝟙) ≫ (Q ⊔ 𝟙) ≤ Q ⊔ 𝟙) (hanti : (Q ⊔ 𝟙) ⊓ (Q ⊔ 𝟙)° ≤ 𝟙) :
    J ≫ Λ G ≫ est Q = J ≫ Λ H ≫ est Q := by
  have tr : ∀ x y z, (Q ⊔ 𝟙) x y → (Q ⊔ 𝟙) y z → (Q ⊔ 𝟙) x z := fun x y z h1 h2 => htr x z ⟨y, h1, h2⟩
  have anti : ∀ x y, (Q ⊔ 𝟙) x y → (Q ⊔ 𝟙) y x → x = y := fun x y h1 h2 => hanti x y (And.intro h1 h2)
  have side : ∀ a, J a a → (∀ b, H a b → G a b) ∧ ∀ b, G a b → ∃ c, H a c ∧ (Q ⊔ 𝟙) c b := fun a hx =>
    And.intro (fun b hb => by
        obtain ⟨y, hy, hg⟩ := hHG a b ⟨a, hx, hb⟩
        exact (hJ a y hy : a = y) ▸ hg)
      fun b hb => by
        obtain ⟨y, hy, c, hc, hq⟩ := hGH a b ⟨a, hx, hb⟩
        exact (hJ a y hy : a = y) ▸ Exists.intro c (And.intro hc hq)
  funext a w
  refine propext (exists_congr fun x => Iff.intro (fun hh => And.intro hh.1 ?_) (fun hh => And.intro hh.1 ?_))
  · obtain ⟨hx, h⟩ := hh
    obtain rfl : a = x := hJ a x hx
    obtain ⟨hHG', hGH'⟩ := side a hx
    obtain ⟨hw, hmin⟩ := (lamEst_iff_of G Q (hG a) w).1 h
    obtain ⟨c, hc, hcw⟩ := hGH' w hw
    have e : w = c := anti w c (hmin c (hHG' c hc)) hcw
    exact (lamEst_iff_of H Q (hH a) w).2 (And.intro (e ▸ hc) fun b hb => hmin b (hHG' b hb))
  · obtain ⟨hx, h⟩ := hh
    obtain rfl : a = x := hJ a x hx
    obtain ⟨hHG', hGH'⟩ := side a hx
    obtain ⟨hw, hmin⟩ := (lamEst_iff_of H Q (hH a) w).1 h
    refine (lamEst_iff_of G Q (hG a) w).2 (And.intro (hHG' w hw) fun b hb => ?_)
    obtain ⟨c, hc, hcb⟩ := hGH' b hb
    exact tr w c b (hmin c hc) hcb

/-- `Λ` after a map: `Λ(f R) = f Λ(R)` for `f` simple and entire (B&dM §4.6, `Λ` is natural in its source) -/
@[rel law] theorem lamFun {X Y B : Obj} (f : X ⟶ Y) (R : Y ⟶ B) (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) :
    Λ (f ≫ R) = f ≫ Λ R := by
  have hf : ∀ a, ∃ y, f a y := fun a => by
    have := congrFun (congrFun he a) a
    simp only [dom, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip] at this
    obtain ⟨y, h, -⟩ := ((Iff.of_eq this).2 trivial).2
    exact Exists.intro y h
  have hu : ∀ a y y', f a y → f a y' → y = y' := fun a y y' h h' => hs y y' (Exists.intro a (And.intro h h'))
  funext a s
  simp only [Λ, Relation.Comp]
  refine propext (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨ys, hys, hs'⟩ := h
    obtain ⟨y, hy⟩ := hf a
    refine Exists.intro y (And.intro hy (Exists.intro ys (And.intro ?_ hs')))
    obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ a ys).1 hys
    refine (Rel.Lang.lamDen_iff R y ys).2 (And.intro hp fun b => (hm b).trans ?_)
    exact Iff.intro (fun h => by obtain ⟨y', hy', hb⟩ := h; exact hu a y y' hy hy' ▸ hb) (fun hb => Exists.intro y (And.intro hy hb))
  · obtain ⟨y, hy, ys, hys, hs'⟩ := h
    refine Exists.intro ys (And.intro ?_ hs')
    obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff R y ys).1 hys
    refine (Rel.Lang.lamDen_iff _ a ys).2 (And.intro hp fun b => (hm b).trans ?_)
    exact Iff.intro (fun hb => Exists.intro y (And.intro hy hb)) (fun h => by obtain ⟨y', hy', hb⟩ := h; exact hu a y' y hy' hy ▸ hb)

/-- the extreme of a singleton is its member: `Λ(f) est(Q) = f` for `f` simple and entire -/
@[rel law] theorem lamFunEst {X B : Obj} (f : X ⟶ B) (Q : B ⟶ B) (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) :
    Λ f ≫ est Q = f := by
  funext a b
  have hu : ∀ y y', f a y → f a y' → y = y' := fun y y' h h' => hs y y' (Exists.intro a (And.intro h h'))
  have hf : ∃ y, f a y := by
    have := congrFun (congrFun he a) a
    simp only [dom, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip] at this
    obtain ⟨y, h, -⟩ := ((Iff.of_eq this).2 trivial).2
    exact Exists.intro y h
  obtain ⟨y, hy⟩ := hf
  have harr : ∃ ys, Rel.Lang.lamDen f a ys :=
    Rel.Lang.lamDen_total f a [y] (fun b hb => List.mem_singleton.2 (hu b y hb hy)) (fun b c hb hc _ => hu b c hb hc)
  rw [lamEst_iff_of f Q harr]
  refine propext (Iff.intro (fun h => h.1) (fun h => And.intro h fun b' h' => ?_))
  exact Or.inr (hu b b' h h')

/-- a relation keeps its targets in the range of itself followed by a reflexive `P`: `X ran(X P) = X` -/
@[rel law] theorem compRanComp {X Y : Obj} (R : X ⟶ Y) (P : Y ⟶ Y) (hP : 𝟙 ≤ P) : R ≫ ran (R ≫ P) = R := by
  funext a b
  simp only [ran, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
  refine propext (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨c, hc, rfl, -⟩ := h; exact hc
  · exact Exists.intro b (And.intro h (And.intro rfl (Exists.intro a (And.intro (Exists.intro b (And.intro h (hP b b rfl))) (Exists.intro b (And.intro h (hP b b rfl)))))))

/-- one step of `succ N` within `range 0 m` adds one to the integer -/
theorem succ_toInt {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {u w : Int64} (h : succ N u w) :
    w.toInt = u.toInt + 1 := by
  obtain ⟨u', hu, v, hs, hw⟩ := h
  have h1 := hN _ _ hu
  have h2 := hN _ _ hw
  simp only [range, Core.Rel.corefl] at h1 h2
  obtain ⟨rfl, h1a, -⟩ := h1
  obtain ⟨rfl, h2a, -⟩ := h2
  simp only [Lang.succOn, Core.Rel.graph] at hs
  subst hs
  have hn : ¬ (u = Alg.nul ∨ (1 : Int64) = Alg.nul) := by
    rintro (h | h)
    · rw [h] at h1a; exact absurd h1a (by decide)
    · exact absurd h (by decide)
  simp only [Kernel.Ew.intStep, Kernel.Ew.add] at h2a ⊢
  simp [hn] at h2a ⊢
  have hl := Int64.toInt_lt u
  simp only [Int.bmod] at h2a ⊢
  split_ifs at h2a ⊢ <;> omega

/-- `length N` within `range 0 m` is the length -/
theorem length_toInt {A : Obj} {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {xs : List A.El} {w : Int64}
    (h : (length N : A.L ⟶ Obj.long) xs w) : w.toInt = xs.length := by
  simp only [length, foldL] at h
  rw [Rel.Lang.foldDen_iff] at h
  obtain ⟨ys, hy, ⟨a, h0⟩, hs, rfl⟩ := h
  have h0' : (ys[0]'(by omega)).toInt = 0 := by
    simp only [ran, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq] at h0
    obtain ⟨-, b, -, hb⟩ := h0
    simp [Singleton.singleton, lit] at hb
    rw [hb]; rfl
  have key : ∀ t (ht : t ≤ xs.length), (ys[t]'(by omega)).toInt = t := by
    intro t
    induction t with
    | zero => intro _; exact h0'
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hsucc⟩ := hs t (by omega)
      simp only [π₁, Core.Rel.graph] at hp
      rw [succ_toInt hN hsucc, hp, ih (by omega)]
      push_cast; rfl
  exact key _ le_rfl

/-- the order of `Obj.long × Obj.long` is lexicographic -/
theorem pairLt (v v' i i' : Int64) : (Obj.prod .long .long).lt (v, i) (v', i') ↔ v < v' ∨ v = v' ∧ i < i' := by
  rw [Obj.lt_prod]
  simp only [Obj.lt_atom]
  have hk : Obj.long.key v = Obj.long.key v' ↔ v = v' := ⟨Obj.key_inj Obj.long v v', fun h => h ▸ rfl⟩
  rw [hk]

/-- `keyLt` at a simple `c` compares the values, then the indices -/
theorem keyLt_iff {c : Obj.long ⟶ Obj.long} (hc : c° ≫ c ≤ 𝟙) {j j' v v' : Int64} (hv : c j v) (hv' : c j' v') :
    keyLt c j j' ↔ v < v' ∨ v = v' ∧ j < j' := by
  have hs : ∀ j x y, c j x → c j y → x = y := fun j x y h h' => hc x y ⟨j, h, h'⟩
  simp only [Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
  constructor
  · rintro (⟨x, hx, y, hxy, hy⟩ | ⟨⟨x, hx, hy⟩, hj⟩)
    · exact .inl (hs _ _ _ hv hx ▸ hs _ _ _ hv' hy ▸ hxy)
    · exact .inr ⟨(hs _ _ _ hv hx).trans (hs _ _ _ hv' hy).symm, hj⟩
  · rintro (h | ⟨rfl, hj⟩)
    · exact .inl ⟨v, hv, v', h, hv'⟩
    · exact .inr ⟨⟨v, hv, hv'⟩, hj⟩

/-- the indices `iasc N c` counts below `i`: those of a smaller key `(c j, j)` in `Obj.lt` -/
theorem iasc_count {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {c : Obj.long ⟶ Obj.long}
    (hc : c° ≫ c ≤ 𝟙) {r i : Int64} (h : iasc N c r i) : ∃ v, c i v ∧ ∃ xs : List Int64,
      (∀ j, j ∈ xs ↔ ∃ b, c j b ∧ (Obj.prod .long .long).lt (b, j) (v, i)) ∧ xs.Nodup ∧ r.toInt = xs.length := by
  obtain ⟨i1, hd, S, hS, xs, hxs, hlen⟩ := h
  have e : i = i1 := hd.1
  subst e
  obtain ⟨v, hv⟩ : ∃ v, c i v := by simpa [dom, Relation.Comp, flip] using hd
  have hl := (congrFun (congrFun (Λ_elems (⟨c, 𝟙⟩ ≫ («<» 𝟙)° ≫ ⟨c, 𝟙⟩°)) i) xs).mp ⟨S, hS, hxs⟩
  obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hl
  have hlt_atom : ∀ (a b : Int64), Obj.long.lt a b ↔ a < b := fun a b => by simp only [Obj.long, Obj.lt_atom]
  refine ⟨v, hv, xs, fun j => ?_, hp.imp fun {x y} h => by rw [hlt_atom] at h; exact ne_of_lt h, length_toInt hN hlen⟩
  rw [hm j, ltConvId]
  constructor
  · rintro ⟨⟨a, i'⟩, ⟨hca, rfl⟩, ⟨b, j'⟩, hlt, hcb, hj⟩
    cases hj
    obtain rfl := hc _ _ ⟨i, hca, hv⟩
    exact ⟨b, hcb, hlt⟩
  · rintro ⟨b, hb, hlt⟩
    exact ⟨(v, i), ⟨hv, rfl⟩, (b, j), hlt, hb, rfl⟩

/-- `iasc N c` numbers the indices in key order -/
theorem iasc_lt {N : Obj.long ⟶ Obj.long} {m : Int} (hN : N ≤ range 0 m) {c : Obj.long ⟶ Obj.long} (hc : c° ≫ c ≤ 𝟙)
    {r r' i i' : Int64} (h : iasc N c r i) (h' : iasc N c r' i') : r < r' ↔ keyLt c i i' := by
  classical
  obtain ⟨v, hv, xs, hm, hn, hr⟩ := iasc_count hN hc h
  obtain ⟨v', hv', xs', hm', hn', hr'⟩ := iasc_count hN hc h'
  have hs : ∀ j x y, c j x → c j y → x = y := fun j x y h h' => hc x y ⟨j, h, h'⟩
  -- a smaller key counts a strict subset: its own index too
  have hlt : ∀ {xs xs' : List Int64} {v v' i i' : Int64}, c i v →
      (∀ j, j ∈ xs ↔ ∃ b, c j b ∧ (Obj.prod .long .long).lt (b, j) (v, i)) → xs.Nodup →
      (∀ j, j ∈ xs' ↔ ∃ b, c j b ∧ (Obj.prod .long .long).lt (b, j) (v', i')) → xs'.Nodup →
      (Obj.prod .long .long).lt (v, i) (v', i') → xs.length < xs'.length := by
    intro xs xs' v v' i i' hv hm hn hm' hn' hk
    rw [← List.toFinset_card_of_nodup hn, ← List.toFinset_card_of_nodup hn']
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, List.mem_toFinset.2 ((hm' i).2 ⟨v, hv, hk⟩), fun hi => ?_⟩
      obtain ⟨b, hb, hbk⟩ := (hm i).1 (List.mem_toFinset.1 hi)
      obtain rfl := hs _ _ _ hb hv
      exact Obj.lt_irrefl _ _ hbk
    · intro j hj
      obtain ⟨b, hb, hbk⟩ := (hm j).1 (List.mem_toFinset.1 hj)
      exact List.mem_toFinset.2 ((hm' j).2 ⟨b, hb, List.lt_trans hbk hk⟩)
  rw [keyLt_iff hc hv hv', ← pairLt v v' i i']
  rcases Obj.lt_trichotomy (Obj.prod .long .long) (v, i) (v', i') with hk | hk | hk
  · have := hlt hv hm hn hm' hn' hk
    exact ⟨fun _ => hk, fun _ => Int64.lt_iff_toInt_lt.2 (by omega)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Obj.key_inj _ _ _ hk)
    have e : xs.length = xs'.length := by
      rw [← List.toFinset_card_of_nodup hn, ← List.toFinset_card_of_nodup hn']
      congr 1; ext j; simp only [List.mem_toFinset, hm, hm']
    exact ⟨fun h => absurd (Int64.lt_iff_toInt_lt.1 h) (by omega), fun h => absurd h (Obj.lt_irrefl _ _)⟩
  · have := hlt hv' hm' hn' hm hn hk
    exact ⟨fun h => absurd (Int64.lt_iff_toInt_lt.1 h) (by omega),
      fun h => absurd (List.lt_trans h hk) (Obj.lt_irrefl _ _)⟩

/-- B&dM's lexical minimum: among `R`'s images of least value under `c`, the `Q`-least is the least in the
    lexical order (value by `P`, then `Q`), for a simple `c` defined on `R`'s images and an asymmetric `P`;
    stated at `Obj.long` because `lamEst_iff` needs a flat object -/
@[rel law] theorem lamEstLex (c : Obj.long ⟶ Obj.long) (hc : c° ≫ c ≤ 𝟙) (P Q R : Obj.long ⟶ Obj.long)
    (hP : P ⊓ P° ≤ ⊥) (hR : R ≤ (⊤ : Obj.long ⟶ Obj.long) ≫ c°) :
    Λ (R ⊓ (Λ (R ≫ c) ≫ est P) ≫ c°) ≫ est Q = Λ R ≫ est (c ≫ P ≫ c° ⊔ (c ≫ c° ⊓ Q)) := by
  have hf : Obj.long.flat = true := rfl
  have hs : ∀ j x y, c j x → c j y → x = y := fun j x y h h' => hc x y ⟨j, h, h'⟩
  have hasym : ∀ x y, P x y → P y x → False := fun x y h h' => hP x y ⟨h, h'⟩
  have hdom : ∀ {a j}, R a j → ∃ v, c j v := fun h => by
    obtain ⟨_, -, hv⟩ := hR _ _ h
    exact ⟨_, hv⟩
  have hk : ∀ j j' v v', c j v → c j' v' → ((c ≫ P ≫ c° ⊔ (c ≫ c° ⊓ Q)) j j' ↔ P v v' ∨ v = v' ∧ Q j j') := by
    intro j j' v v' hv hv'
    simp only [Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
    constructor
    · rintro (⟨x, hx, y, hxy, hy⟩ | ⟨⟨x, hx, hy⟩, hj⟩)
      · exact .inl (hs _ _ _ hv hx ▸ hs _ _ _ hv' hy ▸ hxy)
      · exact .inr ⟨(hs _ _ _ hv hx).trans (hs _ _ _ hv' hy).symm, hj⟩
    · rintro (h | ⟨rfl, hj⟩)
      · exact .inl ⟨v, hv, v', h, hv'⟩
      · exact .inr ⟨⟨v, hv, hv'⟩, hj⟩
  generalize c ≫ P ≫ c° ⊔ (c ≫ c° ⊓ Q) = K at hk ⊢
  ext i j
  have hR' : ∀ j, (R ⊓ (Λ (R ≫ c) ≫ est P) ≫ c°) i j ↔
      R i j ∧ ∃ v, c j v ∧ ∀ j' v', R i j' → c j' v' → P v v' ∨ v = v' := by
    intro j
    show R i j ∧ (∃ v, (Λ (R ≫ c) ≫ est P) i v ∧ c j v) ↔ _
    simp only [lamEst_iff hf]
    simp only [Relation.Comp, Pi.sup_apply, sup_Prop_eq]
    constructor
    · rintro ⟨hj, v, ⟨-, hmin⟩, hv⟩
      exact ⟨hj, v, hv, fun j' v' h1 h2 => hmin v' ⟨j', h1, h2⟩⟩
    · rintro ⟨hj, v, hv, hmin⟩
      exact ⟨hj, v, ⟨⟨j, hj, hv⟩, fun v' ⟨j', h1, h2⟩ => hmin j' v' h1 h2⟩, hv⟩
  rw [lamEst_iff hf, lamEst_iff hf]
  simp only [hR', Pi.sup_apply, sup_Prop_eq]
  constructor
  · rintro ⟨⟨hj, v, hv, hmin⟩, hl⟩
    refine ⟨hj, fun j' hj' => ?_⟩
    obtain ⟨v', hv'⟩ := hdom hj'
    rcases hmin j' v' hj' hv' with h | h
    · exact .inl ((hk j j' v v' hv hv').2 (.inl h))
    · subst h
      rcases hl j' ⟨hj', v, hv', hmin⟩ with h | h
      · exact .inl ((hk j j' v v hv hv').2 (.inr ⟨rfl, h⟩))
      · exact .inr h
  · rintro ⟨hj, hl⟩
    obtain ⟨v, hv⟩ := hdom hj
    have hmin : ∀ j' v', R i j' → c j' v' → P v v' ∨ v = v' := by
      intro j' v' h1 h2
      rcases hl j' h1 with hk' | rfl
      · rcases (hk j j' v v' hv h2).1 hk' with h | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
      · exact .inr (hs _ _ _ hv h2)
    refine ⟨⟨hj, v, hv, hmin⟩, ?_⟩
    rintro j' ⟨hj', v', hv', hmin'⟩
    rcases hl j' hj' with hk' | h
    · rcases (hk j j' v v' hv hv').1 hk' with h | ⟨-, h⟩
      · rcases hmin' j v hj hv with h' | h'
        · exact (hasym _ _ h h').elim
        · exact (hasym _ _ h (h' ▸ h)).elim
      · exact .inl h
    · exact .inr h

/-- `iasc` is simple -/
@[rel law] theorem iascSimple (N : Obj.long ⟶ Obj.long) (m : Int) (hN : N ≤ range 0 m) (c : Obj.long ⟶ Obj.long)
    (hc : c° ≫ c ≤ 𝟙) : (iasc N c)° ≫ iasc N c ≤ 𝟙 := by
  rintro i i' ⟨r, h, h'⟩
  obtain ⟨v, hv, -⟩ := iasc_count hN hc h
  obtain ⟨v', hv', -⟩ := iasc_count hN hc h'
  have e1 := (iasc_lt hN hc h h').not.1 (lt_irrefl r)
  have e2 := (iasc_lt hN hc h' h).not.1 (lt_irrefl r)
  rw [keyLt_iff hc hv hv'] at e1
  rw [keyLt_iff hc hv' hv] at e2
  show i = i'
  rcases lt_trichotomy v v' with h1 | rfl | h1
  · exact absurd (.inl h1) e1
  · rcases lt_trichotomy i i' with h2 | h2 | h2
    · exact absurd (.inr ⟨rfl, h2⟩) e1
    · exact h2
    · exact absurd (.inr ⟨rfl, h2⟩) e2
  · exact absurd (.inl h1) e2

/-- `iasc` is injective -/
@[rel law] theorem iascInj (N : Obj.long ⟶ Obj.long) (m : Int) (hN : N ≤ range 0 m) (c : Obj.long ⟶ Obj.long)
    (hc : c° ≫ c ≤ 𝟙) :
    iasc N c ≫ (iasc N c)° ≤ 𝟙 := by
  rintro r r' ⟨i, h, h'⟩
  obtain ⟨v, hv, -⟩ := iasc_count hN hc h
  have hirr : ¬ keyLt c i i := by
    rw [keyLt_iff hc hv hv]
    rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h
  have e1 := (iasc_lt hN hc h h').not.2 hirr
  have e2 := (iasc_lt hN hc h' h).not.2 hirr
  show r = r'
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · exact absurd h1 e1
  · exact h1
  · exact absurd h1 e2

/-- `iasc` numbers the keys in order: conjugated by `iasc`, the order of ranks is the order of keys -/
@[rel law] theorem iascKey (N : Obj.long ⟶ Obj.long) (m : Int) (hN : N ≤ range 0 m) (c : Obj.long ⟶ Obj.long)
    (hc : c° ≫ c ≤ 𝟙) (hr : ran (iasc N c) = dom c) : (iasc N c)° ≫ (· < ·) ≫ iasc N c = keyLt c := by
  have hkd : ∀ {i j}, keyLt c i j → (∃ v, c i v) ∧ ∃ v, c j v := by
    rintro i j (⟨x, hx, y, -, hy⟩ | ⟨⟨x, hx, hy⟩, -⟩)
    · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · exact ⟨⟨x, hx⟩, ⟨x, hy⟩⟩
  have hrank : ∀ {i v}, c i v → ∃ r, iasc N c r i := by
    intro i v hv
    have h1 : dom c i i := ⟨rfl, v, hv, hv⟩
    rw [← hr] at h1
    obtain ⟨-, r, h2, -⟩ := h1
    exact ⟨r, h2⟩
  ext i j
  show (∃ r, iasc N c r i ∧ ∃ r', r < r' ∧ iasc N c r' j) ↔ keyLt c i j
  constructor
  · rintro ⟨r, hri, r', hrr, hrj⟩
    exact (iasc_lt hN hc hri hrj).1 hrr
  · intro hk
    obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hkd hk
    obtain ⟨r, hri⟩ := hrank hv
    obtain ⟨r', hrj⟩ := hrank hv'
    exact ⟨r, hri, r', (iasc_lt hN hc hri hrj).2 hk, hrj⟩

/-- the least under a conjugated order is carried by a simple injective `g`: `Λ(P ∩ g Q g°) est(g Q' g°) =
    g Λ(Q ∩ g° P g) est(Q') g°`; stated at `Obj.long` because `lamEst_iff` needs a flat object -/
@[rel law] theorem lamEstConj (g : Obj.long ⟶ Obj.long) (hs : g° ≫ g ≤ 𝟙) (hi : g ≫ g° ≤ 𝟙)
    (P Q Q' : Obj.long ⟶ Obj.long) :
    Λ (P ⊓ g ≫ Q ≫ g°) ≫ est (g ≫ Q' ≫ g°) = g ≫ Λ (Q ⊓ g° ≫ P ≫ g) ≫ est Q' ≫ g° := by
  have hf : Obj.long.flat = true := rfl
  have fs : ∀ {a r r'}, g a r → g a r' → r = r' := fun h h' => hs _ _ ⟨_, h, h'⟩
  have fi : ∀ {a a' r}, g a r → g a' r → a = a' := fun h h' => hi _ _ ⟨_, h, h'⟩
  ext a b
  rw [lamEst_iff hf, show (g ≫ Λ (Q ⊓ g° ≫ P ≫ g) ≫ est Q' ≫ g°) = g ≫ (Λ (Q ⊓ g° ≫ P ≫ g) ≫ est Q') ≫ g° by
    simp only [Relation.comp_assoc]]
  show _ ↔ ∃ r, g a r ∧ ∃ m, (Λ (Q ⊓ g° ≫ P ≫ g) ≫ est Q') r m ∧ g b m
  simp only [lamEst_iff hf]
  simp only [Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq, Pi.sup_apply, sup_Prop_eq]
  constructor
  · rintro ⟨⟨hP, ra, hra, rb, hQ, hrb⟩, hmin⟩
    refine ⟨ra, hra, rb, ⟨⟨hQ, a, hra, b, hP, hrb⟩, ?_⟩, hrb⟩
    rintro m' ⟨hQ', a', ha', b', hP', hb'⟩
    obtain rfl := fi hra ha'
    rcases hmin b' ⟨hP', ra, hra, m', hQ', hb'⟩ with ⟨x, hx, y, hy, hy'⟩ | rfl
    · obtain rfl := fs hx hrb
      obtain rfl := fs hy' hb'
      exact .inl hy
    · exact .inr (fs hrb hb')
  · rintro ⟨r, hra, m, ⟨⟨hQ, a', ha', b1, hP, hb1⟩, hmin⟩, hbm⟩
    obtain rfl := fi hra ha'
    obtain rfl := fi hb1 hbm
    refine ⟨⟨hP, r, hra, m, hQ, hbm⟩, fun b' ⟨hP', ra, hra', rb, hQ', hrb⟩ => ?_⟩
    obtain rfl := fs hra hra'
    rcases hmin rb ⟨hQ', a, hra, b', hP', hrb⟩ with h | rfl
    · exact .inl ⟨m, hbm, rb, h, hrb⟩
    · exact .inr (fi hbm hrb)

section Stack
variable {α : Type*} (R : α → α → Prop)

/-- the records of a list, the stack's contents: the elements in \`R\` from every earlier one -/
private def IsRec : List α → α → Prop
  | [], _ => False
  | y :: ys, v => v = y ∨ (IsRec ys v ∧ R y v)

/-- \`b\` is the first element of the list in \`R\` from \`x\` -/
private def FirstGt : List α → α → α → Prop
  | [], _, _ => False
  | y :: ys, x, b => (y = b ∧ R x y) ∨ (¬ R x y ∧ FirstGt ys x b)

/-- \`b\` is the first later element in \`R\` from \`a\` -/
private def NextGt : List α → α → α → Prop
  | [], _, _ => False
  | y :: ys, a, b => (a = y ∧ FirstGt R ys y b) ∨ NextGt ys a b

variable {R}

/-- the first element in \`R\` from \`x\` is the \`R\`-least record in \`R\` from \`x\`, so the stack holds it: an antisymmetric
    \`R\` where \`R(z,t)\` gives \`R(z,y)\` or \`R(y,t)\` -/
private theorem firstGt_iff (hA : ∀ a b, R a b → R b a → a = b) (hH : ∀ z t y, R z t → R z y ∨ R y t)
    (ys : List α) (x b : α) :
    FirstGt R ys x b ↔ (IsRec R ys b ∧ R x b) ∧ ∀ v, IsRec R ys v → R x v → R b v ∨ b = v := by
  induction ys with
  | nil => simp [FirstGt, IsRec]
  | cons y ys ih =>
    simp only [FirstGt, IsRec, ih]
    by_cases h : R x y
    · constructor
      · rintro (⟨e, -⟩ | ⟨h', -⟩)
        · subst e
          exact ⟨⟨.inl rfl, h⟩, fun v hv _ => hv.elim (fun e => .inr e.symm) (fun hv => .inl hv.2)⟩
        · exact absurd h h'
      · rintro ⟨⟨hb, -⟩, hl⟩
        rcases hl y (.inl rfl) h with h1 | h1
        · rcases hb with e | ⟨-, h2⟩
          · exact .inl ⟨e.symm, h⟩
          · exact .inl ⟨hA _ _ h2 h1, h⟩
        · exact .inl ⟨h1.symm, h⟩
    · constructor
      · rintro (⟨-, h'⟩ | ⟨-, ⟨hr, hb⟩, hl⟩)
        · exact absurd h' h
        · exact ⟨⟨.inr ⟨hr, (hH x b y hb).resolve_left h⟩, hb⟩,
            fun v hv hxv => hv.elim (fun e => absurd (e ▸ hxv) h) (fun hv => hl v hv.1 hxv)⟩
      · rintro ⟨⟨hb' | ⟨hr, -⟩, hb⟩, hl⟩
        · exact absurd (hb' ▸ hb) h
        · exact .inr ⟨h, ⟨hr, hb⟩, fun v hv hxv => hl v (.inr ⟨hv, (hH x v y hxv).resolve_left h⟩) hxv⟩

private theorem firstGt_get (ys : List α) (x b : α) :
    FirstGt R ys x b ↔ ∃ q, ∃ hq : q < ys.length, ys[q] = b ∧ R x b ∧ ∀ t (ht : t < q), ¬ R x (ys[t]'(ht.trans hq)) := by
  induction ys with
  | nil => simp [FirstGt]
  | cons y ys ih =>
    simp only [FirstGt, ih]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨h, q, hq, rfl, hb, ht⟩)
      · exact ⟨0, by simp, rfl, h, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
      · refine ⟨q + 1, by simp; omega, rfl, hb, fun t ht' => ?_⟩
        cases t with
        | zero => exact h
        | succ t => exact ht t (by omega)
    · rintro ⟨q, hq, rfl, hb, ht⟩
      cases q with
      | zero => exact .inl ⟨rfl, hb⟩
      | succ q => exact .inr ⟨ht 0 (by omega), q, by simp at hq; omega, rfl, hb, fun t h => ht (t + 1) (by omega)⟩

private theorem nextGt_get (xs : List α) (a b : α) :
    NextGt R xs a b ↔ ∃ p q, ∃ hq : q < xs.length, ∃ hpq : p < q, xs[p]'(hpq.trans hq) = a ∧ xs[q] = b ∧ R a b ∧
      ∀ t (_ : p < t) (h2 : t < q), ¬ R a (xs[t]'(h2.trans hq)) := by
  induction xs with
  | nil => simp [NextGt]
  | cons y ys ih =>
    simp only [NextGt, firstGt_get, ih]
    constructor
    · rintro (⟨rfl, q, hq, rfl, hb, ht⟩ | ⟨p, q, hq, hpq, rfl, rfl, hab, ht⟩)
      · refine ⟨0, q + 1, by simp; omega, by omega, rfl, rfl, hb, fun t h1 h2 => ?_⟩
        cases t with
        | zero => omega
        | succ t => exact ht t (by omega)
      · exact ⟨p + 1, q + 1, by simp; omega, by omega, rfl, rfl, hab, fun t h1 h2 => by
          cases t with
          | zero => omega
          | succ t => exact ht t (by omega) (by omega)⟩
    · rintro ⟨p, q, hq, hpq, rfl, rfl, hab, ht⟩
      cases q with
      | zero => omega
      | succ q =>
        cases p with
        | zero => exact .inl ⟨rfl, q, by simp at hq; omega, rfl, hab, fun t h => ht (t + 1) (by omega) (by omega)⟩
        | succ p => exact .inr ⟨p, q, by simp at hq; omega, by omega, rfl, rfl, hab, fun t h1 h2 => ht (t + 1) (by omega) (by omega)⟩

/-- `b` is the first later element in `R` from `a`: `a` heads a suffix whose rest has `b` first in `R` from `a` -/
private theorem nextGt_suffix (xs : List α) (a b : α) :
    NextGt R xs a b ↔ ∃ ys, a :: ys <:+ xs ∧ FirstGt R ys a b := by
  induction xs with
  | nil => simp [NextGt]
  | cons y ys ih =>
    simp only [NextGt, ih, List.suffix_cons_iff, List.cons.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨zs, hz, h⟩)
      · exact ⟨ys, .inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨zs, .inr hz, h⟩
    · rintro ⟨zs, ⟨rfl, rfl⟩ | hz, h⟩
      · exact .inl ⟨rfl, h⟩
      · exact .inr ⟨zs, hz, h⟩

end Stack

-- `MonoStack`'s answer spec and stack set, spelled out: this module cannot import the program that names them
local notation:max "candB " R:max => (π₂ ≫ suffix ⊓ π₁ ≫ R ≫ («at» 0)° : Obj.long × Obj.long.L ⟶ Obj.long.L)
local notation:max "firstInB " R:max =>
  ((candB R ⊓ (suffix / candB R)°) ≫ «at» 0 : Obj.long × Obj.long.L ⟶ Obj.long)
set_option quotPrecheck false in
local notation:max "nextInB " R:max => (suffix ≫ cons° ≫ ⟨π₁, firstInB R⟩ : Obj.long.L ⟶ Obj.long × Obj.long)
local notation:max "recsB " R:max => (⦇Λ ⊥, Λ (π₁ ⊔ π₂ ≫ elems ≫ ∋ ⊓ π₁ ≫ R)⦈ʳ : Obj.long.L ⟶ Obj.long.P)

private theorem cand_iff (R : Obj.long ⟶ Obj.long) (x : Int64) (ys zs : List Int64) :
    candB R (x, ys) zs ↔ zs <:+ ys ∧ ∃ h, R x h ∧ zs[0]? = some h := by
  show _ ∧ _ ↔ _
  simp only [Relation.Comp, flip, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph,
    exists_eq_left, suffix_iff, «at»]

/-- the head of the longest suffix headed by an element in `R` from `x` is the first such element -/
private theorem firstIn_iff (R : Obj.long ⟶ Obj.long) (x : Int64) (ys : List Int64) (b : Int64) :
    firstInB R (x, ys) b ↔ FirstGt R ys x b := by
  have key : firstInB R (x, ys) b ↔
      ∃ zs, (candB R (x, ys) zs ∧ ∀ c, candB R (x, ys) c → c <:+ zs) ∧ zs[0]? = some b := by
    show (∃ zs, (_ ∧ _) ∧ _) ↔ _
    simp only [flip, Core.Rel.rdiv_apply, suffix_iff, «at»]
  rw [key.trans (exists_congr fun zs => and_congr_left' (and_congr (cand_iff R x ys zs)
    (forall_congr' fun c => imp_congr_left (cand_iff R x ys c))))]
  clear key
  induction ys with
  | nil =>
    simp only [List.suffix_nil, FirstGt, iff_false]
    rintro ⟨zs, ⟨⟨rfl, -⟩, -⟩, h⟩
    simp at h
  | cons y ys ih =>
    simp only [FirstGt, List.suffix_cons_iff]
    by_cases h : R x y
    · constructor
      · rintro ⟨zs, ⟨⟨hz, -⟩, hl⟩, hb⟩
        have hy : y :: ys <:+ zs := hl _ (And.intro (.inl rfl) (Exists.intro y (And.intro h rfl)))
        rcases hz with rfl | hz
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          exact .inl ⟨hb, h⟩
        · exact absurd (hy.length_le.trans hz.length_le) (by simp)
      · rintro (⟨rfl, -⟩ | ⟨h', -⟩)
        · refine Exists.intro (y :: ys) (And.intro (And.intro (And.intro (.inl rfl)
            (Exists.intro y (And.intro h rfl))) fun c hc => ?_) rfl)
          rcases hc.1 with rfl | hc
          · exact List.suffix_refl _
          · exact hc.trans (List.suffix_cons y ys)
        · exact absurd h h'
    · have e : ∀ c : List Int64, ((c = y :: ys ∨ c <:+ ys) ∧ ∃ t, R x t ∧ c[0]? = some t) ↔
          (c <:+ ys ∧ ∃ t, R x t ∧ c[0]? = some t) := by
        intro c
        constructor
        · rintro ⟨hc, t, hr, ht⟩
          refine And.intro (hc.resolve_left fun e => h ?_) (Exists.intro t (And.intro hr ht))
          subst e
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
          subst ht
          exact hr
        · rintro ⟨hc, hC⟩
          exact And.intro (.inr hc) hC
      simp only [e, h, and_false, not_false_eq_true, true_and, false_or]
      exact ih

/-- the pairs of `nextIn` are the next greater elements -/
private theorem nextIn_iff (R : Obj.long ⟶ Obj.long) (xs : List Int64) (a b : Int64) :
    nextInB R xs (a, b) ↔ NextGt R xs a b := by
  rw [nextGt_suffix]
  show (∃ zs, suffix (A := Obj.long) xs zs ∧ ∃ p, cons p zs ∧
    ((π₁ : Obj.long × Obj.long.L ⟶ Obj.long) p a ∧ firstInB R p b)) ↔ _
  constructor
  · rintro ⟨zs, hz, ⟨a', ys⟩, hc, ha, hf⟩
    simp only [cons, π₁, Core.Rel.π₁, Core.Rel.graph] at hc ha
    subst hc ha
    exact Exists.intro ys (And.intro ((suffix_iff _ _).1 hz) ((firstIn_iff R a ys b).1 hf))
  · rintro ⟨ys, hs, hf⟩
    exact Exists.intro (a :: ys) (And.intro ((suffix_iff _ _).2 hs)
      (Exists.intro (a, ys) (And.intro rfl (And.intro rfl ((firstIn_iff R a ys b).2 hf)))))

/-- the members of `recs` are the records -/
private theorem recs_mem {R : Obj.long ⟶ Obj.long} :
    ∀ (xs : List Int64) (V : (Obj.set Obj.long).El), recsB R xs V → ∀ v, v ∈ Obj.elems V ↔ IsRec R xs v := by
  intro xs
  induction xs with
  | nil =>
    intro V h
    unfold foldR at h
    rw [Rel.Lang.foldrDen_empty] at h
    simp only [ran, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq] at h
    obtain ⟨_, _, _, _, hV⟩ := h
    have hV' := (Rel.Lang.lamSet_iff _ _ _).1 hV
    intro v
    rw [Obj.mem_elems, hV']
    simp [IsRec]
  | cons x xs ih =>
    intro V h
    unfold foldR at h
    rw [Rel.Lang.foldrDen_cons] at h
    obtain ⟨V0, h0, h1⟩ := h
    have ihV := ih V0 (by unfold foldR; exact h0)
    have hA'' := (Rel.Lang.lamSet_iff _ _ _).1 h1
    intro v
    rw [Obj.mem_elems, hA'']
    simp only [IsRec, ← ihV, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, π₁, π₂, Core.Rel.π₁,
      Core.Rel.π₂, Core.Rel.graph, elems, Rel.Lang.memDen, exists_eq_left, «∋»]

/-- the nil equation of the stack fold (B&dM §3.2): on `[]` no records and no pairs -/
@[rel law] theorem stackNil (R : Obj.long ⟶ Obj.long) :
    (Λ (⊥ : Obj.one ⟶ Obj.long) ≫ elems) ≫ ⟨recsB R, Λ (nextInB R)⟩ = ⟨Λ ⊥, Λ ⊥⟩ := by
  have hn : ∀ l, (Λ (⊥ : Obj.one ⟶ Obj.long) ≫ elems) () l ↔ l = [] := fun l => by
    rw [Λ_elems, Rel.Lang.lamDen_iff]
    constructor
    · rintro ⟨-, h⟩
      exact List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)
    · rintro rfl
      exact And.intro List.Pairwise.nil fun b => by simp
  have hr := foldRNil (Λ (⊥ : Obj.one ⟶ Obj.long))
    (Λ (π₁ ⊔ π₂ ≫ elems ≫ ∋ ⊓ π₁ ≫ R) : Obj.long × Obj.long.P ⟶ Obj.long.P)
  funext u w
  obtain ⟨V, S⟩ := w
  cases u
  apply propext
  have hrV := Iff.of_eq (congrFun (congrFun hr ()) V)
  show (∃ l, (Λ (⊥ : Obj.one ⟶ Obj.long) ≫ elems) () l ∧ (recsB R l V ∧ Λ (nextInB R) l S)) ↔ (_ ∧ _)
  rw [← hrV]
  show _ ↔ (∃ l, (Λ (⊥ : Obj.one ⟶ Obj.long) ≫ elems) () l ∧ recsB R l V) ∧ _
  simp only [hn, exists_eq_left]
  refine and_congr_right fun _ => ((Rel.Lang.lamSet_iff _ _ _).trans (forall_congr' fun p => ?_)).trans
    (Rel.Lang.lamSet_iff _ _ _).symm
  obtain ⟨a, b⟩ := p
  rw [nextIn_iff]
  show _ ↔ (_ ↔ False)
  simp [NextGt]

/-- the cons equation of the stack fold: `x` pops the tops not in `R` from it, the kept top is its next greater
    element, and it is pushed; for an antisymmetric `R` where `R(z,t)` gives `R(z,y)` or `R(y,t)` -/
@[rel law] theorem stackCons {R : Obj.long ⟶ Obj.long} (hA : R ⊓ R° ≤ 𝟙) (hH : ⟨R, ⊤⟩ ≤ ⟨⊤, R⟩ ⊔ ⊤ ≫ ⟨𝟙, R°⟩) :
    cons ≫ ⟨recsB R, Λ (nextInB R)⟩ = (𝟙 × ⟨recsB R, Λ (nextInB R)⟩) ≫
      ⟨Λ (π₁ ⊔ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ R)),
        Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ R) ≫ est R⟩)⟩ := by
  have hA' : ∀ a b, R a b → R b a → a = b := fun a b h h' => hA a b ⟨h, h'⟩
  have hH' : ∀ z t y, R z t → R z y ∨ R y t := fun z t y h => by
    rcases hH z (t, y) ⟨h, trivial⟩ with ⟨-, h'⟩ | ⟨t', -, ⟨e, h'⟩⟩
    · exact .inl h'
    · subst e; exact .inr h'
  funext w u
  obtain ⟨x, xs⟩ := w
  obtain ⟨V, S⟩ := u
  apply propext
  -- the pushed set: `x` and the kept records
  have hV : ∀ V0 S0 V, (Λ (π₁ ⊔ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ R)) :
      Obj.long × (Obj.long.P × (Obj.long × Obj.long).P) ⟶ Obj.long.P) (x, V0, S0) V ↔
      (Λ (π₁ ⊔ π₂ ≫ elems ≫ ∋ ⊓ π₁ ≫ R) : Obj.long × Obj.long.P ⟶ Obj.long.P) (x, V0) V := by
    intro V0 S0 V
    refine (Rel.Lang.lamSet_iff _ _ _).trans (Iff.trans (forall_congr' fun v => iff_congr Iff.rfl ?_)
      (Rel.Lang.lamSet_iff _ _ _).symm)
    show (_ ∨ (_ ∧ _)) ↔ (_ ∨ (_ ∧ _))
    simp only [Relation.Comp, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, exists_eq_left]
  -- the recorded pairs: the old ones and `x` with the `R`-least kept record, its first in `R` (`firstGt_iff`)
  have hS : ∀ V0 S0 S, recsB R xs V0 → Λ (nextInB R) xs S0 →
      ((Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ R) ≫ est R⟩) :
        Obj.long × (Obj.long.P × (Obj.long × Obj.long).P) ⟶ (Obj.long × Obj.long).P) (x, V0, S0) S ↔
        Λ (nextInB R) (x :: xs) S) := by
    intro V0 S0 S h0 hS0
    have ihV := recs_mem xs V0 h0
    have hS0' := (Rel.Lang.lamSet_iff _ _ _).1 hS0
    have ihS : ∀ a b, (a, b) ∈ Obj.elems S0 ↔ NextGt R xs a b := fun a b =>
      (Obj.mem_elems _ _).trans ((hS0' (a, b)).trans (nextIn_iff R xs a b))
    refine (Rel.Lang.lamSet_iff _ _ _).trans (Iff.trans (forall_congr' fun p => iff_congr Iff.rfl ?_)
      (Rel.Lang.lamSet_iff _ _ _).symm)
    obtain ⟨a, c⟩ := p
    rw [nextIn_iff]
    show (_ ∨ _) ↔ _
    simp only [pair, Core.Rel.rpair]
    simp only [lamEst_iff (show Obj.long.flat = true from rfl)]
    simp only [NextGt, firstGt_iff hA' hH', ← ihV, ← ihS, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq,
      Relation.Comp, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, elems, Rel.Lang.memDen, exists_eq_left, «∋»]
    simp only [Rel.Lang.listMem]
    constructor
    · rintro (h | ⟨rfl, hc, hl⟩)
      · exact .inr h
      · exact .inl ⟨rfl, hc, fun v hv hxv => hl v ⟨hv, hxv⟩⟩
    · rintro (⟨rfl, hc, hl⟩ | h)
      · exact .inr ⟨rfl, hc, fun v h => hl v h.1 h.2⟩
      · exact .inl h
  constructor
  · rintro ⟨l, hc, hr, hn⟩
    simp only [cons, Core.Rel.graph] at hc
    subst hc
    unfold foldR at hr
    rw [Rel.Lang.foldrDen_cons] at hr
    obtain ⟨V0, h0, h1⟩ := hr
    have h0' : recsB R xs V0 := by unfold foldR; exact h0
    have hd : dom (Λ (nextInB R)) xs xs := by rw [lamFlatEntire rfl]
    obtain ⟨-, S0, hS0, -⟩ := hd
    exact Exists.intro (x, V0, S0) (And.intro (And.intro rfl (And.intro h0' hS0))
      (And.intro ((hV V0 S0 V).2 h1) ((hS V0 S0 S h0' hS0).2 hn)))
  · rintro ⟨⟨x', V0, S0⟩, ⟨hx, h0, hS0⟩, h1, h2⟩
    obtain rfl : x = x' := hx
    refine Exists.intro (x :: xs) (And.intro rfl (And.intro ?_ ((hS V0 S0 S h0 hS0).1 h2)))
    unfold foldR at h0 ⊢
    rw [Rel.Lang.foldrDen_cons]
    exact Exists.intro V0 (And.intro h0 ((hV V0 S0 V).1 h1))

/-- the first later rank whose element is in `R` from its own, carried to elements by a simple `s`, is the next greater
    element of the list of `s` in rank order -/
@[rel law] theorem nextInLink (R s : Obj.long ⟶ Obj.long) (hs : s° ≫ s ≤ 𝟙) :
    s° ≫ Λ ((· < ·) ⊓ s ≫ R ≫ s°) ≫ est (· < ·) ≫ s =
      ⟨(⊤ : Obj.long ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ nextInB R) := by
  have hf : Obj.long.flat = true := rfl
  have fs : ∀ {r i i'}, s r i → s r i' → i = i' := fun h h' => hs _ _ ⟨_, h, h'⟩
  have hN : nextInB R = fun xs p => NextGt R xs p.1 p.2 :=
    funext fun xs => funext fun p => propext (nextIn_iff R xs p.1 p.2)
  rw [hN]
  ext i j
  have link : ∀ (rs xs : List Int64), rs.Pairwise (· < ·) → (∀ r, r ∈ rs ↔ ∃ v, s r v) → Rel.Lang.mapDen s rs xs →
      (NextGt R xs i j ↔ ∃ r, s r i ∧ ∃ r', ((r < r' ∧ ∃ b, s r b ∧ ∃ b_1, R b b_1 ∧ s r' b_1) ∧
        ∀ b', (r < b' ∧ ∃ b, s r b ∧ ∃ b_1, R b b_1 ∧ s b' b_1) → r' < b' ∨ r' = b') ∧ s r' j) := by
    intro rs xs hp hm hx
    obtain ⟨hlen, hxs⟩ := (Rel.Lang.mapDen_iff _ _ _).1 hx
    have hlt : ∀ a b (ha : a < rs.length) (hb : b < rs.length), a < b → rs[a] < rs[b] :=
      fun a b ha hb h => List.pairwise_iff_getElem.1 hp a b ha hb h
    have hlt' : ∀ a b (ha : a < rs.length) (hb : b < rs.length), rs[a] < rs[b] → a < b := fun a b ha hb h => by
      by_contra h'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h') with h'' | rfl
      · exact lt_asymm h (hlt b a hb ha h'')
      · exact lt_irrefl _ h
    have hval : ∀ t (ht : t < rs.length), s rs[t] (xs[t]'(hlen ▸ ht)) := fun t ht => hxs t ht _
    have hidx : ∀ r v, s r v → ∃ t, ∃ ht : t < rs.length, rs[t] = r ∧ xs[t]'(hlen ▸ ht) = v := fun r v h => by
      obtain ⟨t, ht, e⟩ := List.getElem_of_mem ((hm r).2 ⟨v, h⟩)
      exact ⟨t, ht, e, fs (e ▸ hval t ht) h⟩
    rw [nextGt_get]
    constructor
    · rintro ⟨p, q, hq, hpq, rfl, rfl, hij, ht⟩
      have hq' : q < rs.length := hlen ▸ hq
      have hp' : p < rs.length := hpq.trans hq'
      refine ⟨rs[p], hval p hp', rs[q], ⟨⟨hlt p q hp' hq' hpq, _, hval p hp', _, hij, hval q hq'⟩, fun b' hb' => ?_⟩, hval q hq'⟩
      obtain ⟨hrb, b, hb, b1, hbb, hb1⟩ := hb'
      obtain ⟨t, htl, rfl, rfl⟩ := hidx b' b1 hb1
      have e := fs hb (hval p hp')
      subst e
      have hpt := hlt' p t hp' htl hrb
      rcases lt_trichotomy t q with h | rfl | h
      · exact absurd hbb (ht t hpt h)
      · exact .inr rfl
      · exact .inl (hlt q t hq' htl h)
    · rintro ⟨r, hri, r', ⟨⟨hrr, b, hb, b1, hbb, hb1⟩, hmin⟩, hrj⟩
      obtain ⟨p, hp', rfl, rfl⟩ := hidx r i hri
      obtain ⟨q, hq', rfl, rfl⟩ := hidx r' j hrj
      have e1 := fs hb (hval p hp')
      have e2 := fs hb1 (hval q hq')
      subst e1 e2
      refine ⟨p, q, hlen ▸ hq', hlt' p q hp' hq' hrr, rfl, rfl, hbb, fun t h1 h2 => ?_⟩
      have htl : t < rs.length := h2.trans hq'
      intro hc
      rcases hmin rs[t] ⟨hlt p t hp' htl h1, _, hval p hp', _, hc, hval t htl⟩ with h | h
      · exact absurd (hlt' q t hq' htl h) (Nat.lt_asymm h2)
      · exact absurd h (ne_of_gt (hlt t q htl hq' h2))
  rw [show s° ≫ Λ ((· < ·) ⊓ s ≫ R ≫ s°) ≫ est (· < ·) ≫ s = s° ≫ (Λ ((· < ·) ⊓ s ≫ R ≫ s°) ≫ est (· < ·)) ≫ s by
    simp only [Relation.comp_assoc]]
  show (∃ r, s r i ∧ ∃ r', (Λ ((· < ·) ⊓ s ≫ R ≫ s°) ≫ est (· < ·)) r r' ∧ s r' j) ↔ _
  simp only [lamEst_iff hf]
  simp only [flat, cor, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq, Pi.sup_apply, sup_Prop_eq, pair, Core.Rel.rpair, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, dom, exists_eq_left]
  have hdm : ∀ r, (⊤ ≫ (𝟙 ⊓ s ≫ s°) : Obj.one ⟶ Obj.long) () r ↔ ∃ v, s r v := fun r => by
    simp only [Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq]
    constructor
    · rintro ⟨_, -, -, v, -, h⟩
      exact ⟨v, h⟩
    · rintro ⟨v, h⟩
      exact ⟨r, trivial, rfl, v, h, h⟩
  have hLm : ∀ rs xs, L s rs xs ↔ Rel.Lang.mapDen s rs xs := fun rs xs => by rw [Rel.Lang.mapDen_eq_listRelator]; rfl
  constructor
  · intro hl
    obtain ⟨rs, hrs⟩ := Rel.Lang.lamDen_of_flat hf (⊤ ≫ (𝟙 ⊓ s ≫ s°) : Obj.one ⟶ Obj.long) ()
    obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hrs
    have hm' : ∀ r, r ∈ rs ↔ ∃ v, s r v := fun r => (hm r).trans (hdm r)
    have hp' : rs.Pairwise (· < ·) := hp.imp fun h => by simpa only [Obj.long, Obj.lt_atom] using h
    classical
    let xs := rs.attach.map fun r => Classical.choose ((hm' r.1).1 r.2)
    have hx : Rel.Lang.mapDen s rs xs := (Rel.Lang.mapDen_iff _ _ _).2 ⟨by simp [xs], fun t ht ht' => by
      simp only [xs, List.getElem_map, List.getElem_attach]
      exact Classical.choose_spec ((hm' rs[t]).1 (List.getElem_mem ht))⟩
    have hmem := (link rs xs hp' hm' hx).2 hl
    refine ⟨((), i), ⟨trivial, rfl⟩, ((i, j), i), ⟨⟨(), trivial, Obj.setOf Obj.long rs hp, ?_, rs, ?_, xs, (hLm _ _).2 hx, hmem⟩, rfl⟩, ⟨_, ⟨rfl, i, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩⟩
    · exact (Rel.Lang.lamSet_iff _ _ _).2 fun b => by rw [← Obj.mem_elems, Obj.elems_setOf]; exact hm b
    · exact (Obj.elems_setOf Obj.long rs hp).symm
  · intro hr
    obtain ⟨⟨u, i0⟩, ⟨-, hi0⟩, ⟨⟨a, c⟩, i1⟩, ⟨⟨u', -, S, hS, rs, hel, xs, hL, hmem⟩, hi1⟩, b', ⟨hb', b2, ⟨e2, e3⟩, -, -⟩, hj⟩ := hr
    subst hb'
    obtain rfl : a = i := e2.symm.trans (e3.trans (hi1.trans hi0.symm))
    obtain rfl : c = j := hj.symm
    have hSm := (Rel.Lang.lamSet_iff _ _ _).1 hS
    have hm' : ∀ r, r ∈ rs ↔ ∃ v, s r v := fun r => by
      rw [hel, Obj.mem_elems, hSm]
      exact hdm r
    have hp' : rs.Pairwise (· < ·) := by
      rw [hel]
      exact (Obj.set_sorted S).imp fun h => by simpa only [Obj.long, Obj.lt_atom] using h
    exact (link rs xs hp' hm' ((hLm _ _).1 hL)).1 hmem

end Rel.Prog
