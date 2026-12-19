module public import Rel.Programs.Prelude.Lean
public import Rel.Lang.Laws.AopA7_7_TakeWhile
public import Rel.Lang.Laws.LamTotal public meta import Rel.Programs.Prelude.Lean public meta import Rel.Lang.Laws.AopA7_7_TakeWhile public meta import Rel.Lang.Laws.LamTotal @[expose] public section

/-! # The next greater element: the least larger later one, by the monotone stack over `asc`

LeetCode 975's jump (`Rel/Programs/OddEvenJump.lean`): from `i` the `j > i` with `c j ≥ c i` of least `(c j, j)`.
Its derivation: the two-step least (least value, then least index) is the least key `⟨c, 𝟙⟩` (`estLex`); `iasc`
numbers the keys in order (`ascTransport`), so the jump is the least later rank whose index is larger; that is the
next greater element of `iasc`, which the monotone stack computes (`stackNext`, B&dM ch. 8 thinning: the stack is
the set of records seen from the right, `V(p) = {p} ∪ {q ∈ V(p+1) | s q > s p}`). Each reads list cells or a set's
members, which no relation law of `Rel.Prog` names, so each is proved pointwise. -/

namespace Rel.Prog
open Rel.Prelude

/-- the key `i ↦ (c i, i)` in its lexicographic order: a smaller value, or the same value and a smaller index -/
@[rel law] def keyLt (c : Obj.long ⟶ Obj.long) : Obj.long ⟶ Obj.long := c ≫ (· < ·) ≫ c° ⊔ (c ≫ c° ⊓ (· < ·))

/-- a later index with a value at least as large is a later index with a larger key -/
@[rel law] theorem candLex (c : Obj.long ⟶ Obj.long) : c ≫ (· ≤ ·) ≫ c° ⊓ (· < ·) = (· < ·) ⊓ keyLt c := by
  ext i j
  simp only [keyLt, Relation.Comp, flip, Pi.inf_apply, Pi.sup_apply, inf_Prop_eq, sup_Prop_eq]
  constructor
  · rintro ⟨⟨x, hx, y, hxy, hy⟩, hij⟩
    exact ⟨hij, (lt_or_eq_of_le hxy).elim (fun h => .inl ⟨x, hx, y, h, hy⟩) fun h => .inr ⟨⟨x, hx, h ▸ hy⟩, hij⟩⟩
  · rintro ⟨hij, ⟨x, hx, y, hxy, hy⟩ | ⟨⟨x, hx, hy⟩, -⟩⟩
    · exact ⟨⟨x, hx, y, le_of_lt hxy, hy⟩, hij⟩
    · exact ⟨⟨x, hx, x, le_rfl, hy⟩, hij⟩

/-- `Λ(R) est(Q)` at a flat object: an `R`-image `Q`-below or equal to every other -/
theorem lamEst_iff {X B : Obj} (hB : B.flat = true) (R : X ⟶ B) (Q : B ⟶ B) (a : X.El) (b : B.El) :
    (Λ R ≫ est Q) a b ↔ R a b ∧ ∀ b', R a b' → (Q ⊔ 𝟙) b b' := by
  have hl : Λ R ≫ est Q = Rel.Lang.lamDen R ≫ («∋» ⊓ ((Q ⊔ 𝟙) / «∋»)°) := by
    rw [estSet, Row.est_cor, ← Relation.comp_assoc, Λ_elems]
  rw [hl]
  obtain ⟨ys, hys⟩ := Rel.Lang.lamDen_of_flat hB R a
  have hm := ((Rel.Lang.lamDen_iff R a ys).1 hys).2
  simp only [Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Core.Rel.rdiv_apply, «∋», Rel.Lang.memDen]
  constructor
  · rintro ⟨zs, hz, hb, hq⟩
    obtain rfl := Rel.Lang.lamDen_unique R hys hz
    exact ⟨(hm b).1 hb, fun b' h => hq b' ((hm b').2 h)⟩
  · rintro ⟨hb, hq⟩
    exact ⟨ys, hys, (hm b).2 hb, fun b' h => hq b' ((hm b').1 h)⟩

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
  simp only [keyLt, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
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

/-- B&dM's lexical minimum: among the later indices, the least index of least value is the least key -/
@[rel law] theorem estLex (c : Obj.long ⟶ Obj.long) (hc : c° ≫ c ≤ 𝟙) :
    Λ (((· < ·) ⊓ keyLt c) ⊓ (Λ (((· < ·) ⊓ keyLt c) ≫ c) ≫ est (· < ·)) ≫ c°) ≫ est (· < ·) =
      Λ ((· < ·) ⊓ keyLt c) ≫ est (keyLt c) := by
  have hf : Obj.long.flat = true := rfl
  have hs : ∀ j x y, c j x → c j y → x = y := fun j x y h h' => hc x y ⟨j, h, h'⟩
  ext i j
  have hdom : ∀ j, ((· < ·) ⊓ keyLt c) i j → ∃ v, c j v := by
    rintro j ⟨-, ⟨x, -, y, -, h⟩ | ⟨⟨x, -, h⟩, -⟩⟩ <;> exact ⟨_, h⟩
  have hk : ∀ j j' v v', c j v → c j' v' → (keyLt c j j' ↔ v < v' ∨ v = v' ∧ j < j') := by
    intro j j' v v' hv hv'
    simp only [keyLt, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
    constructor
    · rintro (⟨x, hx, y, hxy, hy⟩ | ⟨⟨x, hx, hy⟩, hj⟩)
      · exact .inl (hs _ _ _ hv hx ▸ hs _ _ _ hv' hy ▸ hxy)
      · exact .inr ⟨(hs _ _ _ hv hx).trans (hs _ _ _ hv' hy).symm, hj⟩
    · rintro (h | ⟨rfl, hj⟩)
      · exact .inl ⟨v, hv, v', h, hv'⟩
      · exact .inr ⟨⟨v, hv, hv'⟩, hj⟩
  generalize (· < ·) ⊓ keyLt c = R at hdom ⊢
  have hR' : ∀ j, (R ⊓ (Λ (R ≫ c) ≫ est (· < ·)) ≫ c°) i j ↔
      R i j ∧ ∃ v, c j v ∧ ∀ j' v', R i j' → c j' v' → v < v' ∨ v = v' := by
    intro j
    show R i j ∧ (∃ v, (Λ (R ≫ c) ≫ est (· < ·)) i v ∧ c j v) ↔ _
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
    obtain ⟨v', hv'⟩ := hdom j' hj'
    rcases hmin j' v' hj' hv' with h | h
    · exact .inl ((hk j j' v v' hv hv').2 (.inl h))
    · subst h
      rcases hl j' ⟨hj', v, hv', hmin⟩ with h | h
      · exact .inl ((hk j j' v v hv hv').2 (.inr ⟨rfl, h⟩))
      · exact .inr h
  · rintro ⟨hj, hl⟩
    obtain ⟨v, hv⟩ := hdom j hj
    have hmin : ∀ j' v', R i j' → c j' v' → v < v' ∨ v = v' := by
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
        · exact absurd (h.trans h') (lt_irrefl _)
        · exact absurd (h'.symm ▸ h) (lt_irrefl _)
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

/-- `iasc` numbers the keys in order: the least later key is the least later rank -/
@[rel law] theorem ascTransport (N : Obj.long ⟶ Obj.long) (m : Int) (hN : N ≤ range 0 m) (c : Obj.long ⟶ Obj.long)
    (hc : c° ≫ c ≤ 𝟙) (hr : ran (iasc N c) = dom c) :
    Λ ((· < ·) ⊓ keyLt c) ≫ est (keyLt c) =
      (iasc N c)° ≫ Λ ((· < ·) ⊓ iasc N c ≫ (· < ·) ≫ (iasc N c)°) ≫ est (· < ·) ≫ iasc N c := by
  have hf : Obj.long.flat = true := rfl
  have hl := fun {r r' : Int64} {i i' : Int64} (h : iasc N c r i) (h' : iasc N c r' i') => iasc_lt hN hc h h'
  have hsim := iascSimple N m hN c hc
  have hinj := iascInj N m hN c hc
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
  have hirr : ∀ {i}, ¬ keyLt c i i := by
    intro i h
    obtain ⟨⟨v, hv⟩, -⟩ := hkd h
    rcases (keyLt_iff hc hv hv).1 h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  ext i j
  rw [lamEst_iff hf]
  rw [show ((iasc N c)° ≫ Λ ((· < ·) ⊓ iasc N c ≫ (· < ·) ≫ (iasc N c)°) ≫ est (· < ·) ≫ iasc N c) =
    (iasc N c)° ≫ (Λ ((· < ·) ⊓ iasc N c ≫ (· < ·) ≫ (iasc N c)°) ≫ est (· < ·)) ≫ iasc N c by
      simp only [Relation.comp_assoc]]
  show _ ↔ ∃ r, iasc N c r i ∧ ∃ r', (Λ ((· < ·) ⊓ iasc N c ≫ (· < ·) ≫ (iasc N c)°) ≫ est (· < ·)) r r' ∧ iasc N c r' j
  simp only [lamEst_iff hf]
  simp only [Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq, Pi.sup_apply, sup_Prop_eq]
  have fs : ∀ {r i i'}, iasc N c r i → iasc N c r i' → i = i' := fun h h' => hsim _ _ ⟨_, h, h'⟩
  have fi : ∀ {r r' i}, iasc N c r i → iasc N c r' i → r = r' := fun h h' => hinj _ _ ⟨_, h, h'⟩
  constructor
  · rintro ⟨⟨hij, hk⟩, hmin⟩
    obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hkd hk
    obtain ⟨r, hri⟩ := hrank hv
    obtain ⟨r', hrj⟩ := hrank hv'
    refine ⟨r, hri, r', ⟨⟨(hl hri hrj).2 hk, i, hri, j, hij, hrj⟩, ?_⟩, hrj⟩
    rintro b' ⟨hrb, b, hb, b1, hbb, hb1⟩
    cases fs hb hri
    rcases hmin b1 ⟨hbb, (hl hri hb1).1 hrb⟩ with h | rfl
    · exact .inl ((hl hrj hb1).2 h)
    · exact .inr (fi hrj hb1)
  · rintro ⟨r, hri, r', ⟨⟨hrr, b, hb, b1, hbb, hb1⟩, hmin⟩, hrj⟩
    cases fs hb hri
    cases fs hb1 hrj
    refine ⟨⟨hbb, (hl hri hrj).1 hrr⟩, fun b' hb' => ?_⟩
    obtain ⟨hib, hkb⟩ := hb'
    obtain ⟨-, ⟨v, hv⟩⟩ := hkd hkb
    obtain ⟨rb, hrb⟩ := hrank hv
    rcases hmin rb ⟨(hl hri hrb).2 hkb, _, hri, b', hib, hrb⟩ with h | rfl
    · exact .inl ((hl hrj hrb).1 h)
    · exact .inr (fs hrj hrb)

section Stack
variable {α : Type*} [LinearOrder α]

/-- the records of a list, the stack's contents: the elements above every earlier one -/
private def IsRec : List α → α → Prop
  | [], _ => False
  | y :: ys, v => v = y ∨ (IsRec ys v ∧ y < v)

/-- `b` is the first element of the list above `x` -/
private def FirstGt : List α → α → α → Prop
  | [], _, _ => False
  | y :: ys, x, b => (y = b ∧ x < y) ∨ (y ≤ x ∧ FirstGt ys x b)

/-- `b` is the first later element above `a` -/
private def NextGt : List α → α → α → Prop
  | [], _, _ => False
  | y :: ys, a, b => (a = y ∧ FirstGt ys y b) ∨ NextGt ys a b

/-- the first element above `x` is the least record above `x`, so the stack holds it -/
private theorem firstGt_iff (ys : List α) (x b : α) :
    FirstGt ys x b ↔ (IsRec ys b ∧ x < b) ∧ ∀ v, IsRec ys v → x < v → b ≤ v := by
  induction ys with
  | nil => simp [FirstGt, IsRec]
  | cons y ys ih =>
    simp only [FirstGt, IsRec, ih]
    rcases lt_or_ge x y with h | h
    · constructor
      · rintro (⟨rfl, -⟩ | ⟨h', -⟩)
        · refine ⟨⟨.inl rfl, h⟩, fun v hv _ => ?_⟩
          rcases hv with rfl | ⟨-, hv⟩
          · exact le_rfl
          · exact hv.le
        · exact absurd h (not_lt.2 h')
      · rintro ⟨⟨rfl | ⟨-, hb⟩, -⟩, hl⟩
        · exact .inl ⟨rfl, h⟩
        · exact absurd (hl y (.inl rfl) h) (not_le.2 hb)
    · constructor
      · rintro (⟨rfl, h'⟩ | ⟨-, ⟨hr, hb⟩, hl⟩)
        · exact absurd h (not_le.2 h')
        · exact ⟨⟨.inr ⟨hr, lt_of_le_of_lt h hb⟩, hb⟩, fun v hv hxv => hv.elim (fun e => absurd (e ▸ hxv) (not_lt.2 h)) (fun hv => hl v hv.1 hxv)⟩
      · rintro ⟨⟨rfl | ⟨hr, -⟩, hb⟩, hl⟩
        · exact absurd hb (not_lt.2 h)
        · exact .inr ⟨h, ⟨hr, hb⟩, fun v hv hxv => hl v (.inr ⟨hv, lt_of_le_of_lt h hxv⟩) hxv⟩

private theorem firstGt_get (ys : List α) (x b : α) :
    FirstGt ys x b ↔ ∃ q, ∃ hq : q < ys.length, ys[q] = b ∧ x < b ∧ ∀ t (ht : t < q), ys[t]'(ht.trans hq) ≤ x := by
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
    NextGt xs a b ↔ ∃ p q, ∃ hq : q < xs.length, ∃ hpq : p < q, xs[p]'(hpq.trans hq) = a ∧ xs[q] = b ∧ a < b ∧
      ∀ t (_ : p < t) (h2 : t < q), xs[t]'(h2.trans hq) ≤ a := by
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

/-- the stack fold holds the records of the list and, for each element, the first later one above it -/
private theorem stackFold : ∀ (xs : List Int64) (V : (Obj.set Obj.long).El) (R : (Obj.set (Obj.prod .long .long)).El),
    (⦇⟨Λ ⊥, Λ ⊥⟩, ⟨Λ (π₁ ⊔ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·))),
      Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·)) ≫ est (· ≤ ·)⟩)⟩⦈ʳ :
        Obj.long.L ⟶ Obj.long.P × (Obj.long × Obj.long).P) xs (V, R) →
    (∀ v, v ∈ Obj.elems V ↔ IsRec xs v) ∧ ∀ a b, (a, b) ∈ Obj.elems R ↔ NextGt xs a b := by
  intro xs
  induction xs with
  | nil =>
    intro V R h
    unfold foldR at h
    rw [Rel.Lang.foldrDen_empty] at h
    simp only [ran, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq, pair, Core.Rel.rpair] at h
    obtain ⟨-, -, b, -, hV, hR⟩ := h
    have hV' := (Rel.Lang.lamSet_iff _ _ _).1 hV
    have hR' := (Rel.Lang.lamSet_iff _ _ _).1 hR
    refine ⟨fun v => ?_, fun a c => ?_⟩
    · rw [Obj.mem_elems, hV']; simp [IsRec]
    · rw [Obj.mem_elems, hR']; simp [NextGt]
  | cons x xs ih =>
    intro V R h
    unfold foldR at h
    rw [Rel.Lang.foldrDen_cons] at h
    obtain ⟨⟨V0, R0⟩, h0, h1⟩ := h
    obtain ⟨ihV, ihR⟩ := ih V0 R0 (by unfold foldR; exact h0)
    obtain ⟨hA, hB⟩ := h1
    have hA' := (Rel.Lang.lamSet_iff _ _ _).1 hA
    have hB' := (Rel.Lang.lamSet_iff _ _ _).1 hB
    refine ⟨fun v => ?_, fun a c => ?_⟩
    · rw [Obj.mem_elems, hA']
      simp only [IsRec, ← ihV, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, elems, Rel.Lang.memDen, exists_eq_left, «∋»]
    · rw [Obj.mem_elems, hB']
      simp only [Pi.sup_apply, sup_Prop_eq, pair, Core.Rel.rpair]
      simp only [lamEst_iff (show Obj.long.flat = true from rfl)]
      simp only [NextGt, firstGt_iff, ← ihV, ← ihR, Pi.sup_apply, sup_Prop_eq, Pi.inf_apply, inf_Prop_eq, Relation.Comp, π₁, π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, elems, Rel.Lang.memDen, exists_eq_left, «∋»]
      simp only [Rel.Lang.listMem]
      constructor
      · rintro (h | ⟨rfl, hc, hl⟩)
        · exact .inr h
        · exact .inl ⟨rfl, hc, fun v hv hxv => (hl v ⟨hv, hxv⟩).elim id le_of_eq⟩
      · rintro (⟨rfl, hc, hl⟩ | h)
        · exact .inr ⟨rfl, hc, fun v h => .inl (hl v h.1 h.2)⟩
        · exact .inl h

/-- the stack fold has a value on every list -/
private theorem stackTotal (xs : List Int64) : ∃ V R, (⦇⟨Λ ⊥, Λ ⊥⟩, ⟨Λ (π₁ ⊔ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·))),
      Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·)) ≫ est (· ≤ ·)⟩)⟩⦈ʳ :
        Obj.long.L ⟶ Obj.long.P × (Obj.long × Obj.long).P) xs (V, R) := by
  have hΛ : ∀ {X Y : Obj}, Y.flat = true → ∀ (T : X ⟶ Y) a, ∃ s, Λ T a s := by
    intro X Y hY T a
    obtain ⟨ys, hy⟩ := Rel.Lang.lamDen_of_flat hY T a
    obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hy
    refine ⟨Obj.setOf Y ys hp, (Rel.Lang.lamSet_iff _ _ _).2 fun b => ?_⟩
    rw [← Obj.mem_elems, Obj.elems_setOf]
    exact hm b
  induction xs with
  | nil =>
    obtain ⟨V, hV⟩ := hΛ rfl (⊥ : Obj.one ⟶ Obj.long) ()
    obtain ⟨R, hR⟩ := hΛ rfl (⊥ : Obj.one ⟶ Obj.long × Obj.long) ()
    refine ⟨V, R, ?_⟩
    unfold foldR
    rw [Rel.Lang.foldrDen_empty]
    simp only [ran, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq, pair, Core.Rel.rpair]
    exact ⟨_, rfl, (), ⟨hV, hR⟩, hV, hR⟩
  | cons x xs ih =>
    obtain ⟨V0, R0, h0⟩ := ih
    obtain ⟨V, hV⟩ := hΛ rfl (π₁ ⊔ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·)) : Obj.long × (Obj.long.P × (Obj.long × Obj.long).P) ⟶ Obj.long) (x, V0, R0)
    obtain ⟨R, hR⟩ := hΛ rfl (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·)) ≫ est (· ≤ ·)⟩ :
      Obj.long × (Obj.long.P × (Obj.long × Obj.long).P) ⟶ Obj.long × Obj.long) (x, V0, R0)
    refine ⟨V, R, ?_⟩
    unfold foldR at h0 ⊢
    rw [Rel.Lang.foldrDen_cons]
    exact ⟨(V0, R0), h0, hV, hR⟩

end Stack

/-- the monotone stack: for a simple injective `s`, the first later element above each is the least later
    rank whose element is above it -/
@[rel law] theorem stackNext (s : Obj.long ⟶ Obj.long) (hs : s° ≫ s ≤ 𝟙) (hi : s ≫ s° ≤ 𝟙) :
    s° ≫ Λ ((· < ·) ⊓ s ≫ (· < ·) ≫ s°) ≫ est (· < ·) ≫ s =
      ⟨(⊤ : Obj.long ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫
        ⦇⟨Λ ⊥, Λ ⊥⟩, ⟨Λ (π₁ ⊔ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·))),
          Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ (π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·)) ≫ est (· ≤ ·)⟩)⟩⦈ʳ ≫
        π₂ ≫ elems ≫ ∋) := by
  have hf : Obj.long.flat = true := rfl
  have fs : ∀ {r i i'}, s r i → s r i' → i = i' := fun h h' => hs _ _ ⟨_, h, h'⟩
  have fi : ∀ {r r' i}, s r i → s r' i → r = r' := fun h h' => hi _ _ ⟨_, h, h'⟩
  ext i j
  -- the first later rank above: the next greater element of the list of `s` in rank order
  have link : ∀ (rs xs : List Int64), rs.Pairwise (· < ·) → (∀ r, r ∈ rs ↔ ∃ v, s r v) → Rel.Lang.mapDen s rs xs →
      (NextGt xs i j ↔ ∃ r, s r i ∧ ∃ r', ((r < r' ∧ ∃ b, s r b ∧ ∃ b_1, b < b_1 ∧ s r' b_1) ∧
        ∀ b', (r < b' ∧ ∃ b, s r b ∧ ∃ b_1, b < b_1 ∧ s b' b_1) → r' < b' ∨ r' = b') ∧ s r' j) := by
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
      · exact absurd hbb (not_lt.2 (ht t hpt h))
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
      by_contra hc
      rcases hmin rs[t] ⟨hlt p t hp' htl h1, _, hval p hp', _, not_le.1 hc, hval t htl⟩ with h | h
      · exact absurd (hlt' q t hq' htl h) (Nat.lt_asymm h2)
      · exact absurd h (ne_of_gt (hlt t q htl hq' h2))
  rw [show s° ≫ Λ ((· < ·) ⊓ s ≫ (· < ·) ≫ s°) ≫ est (· < ·) ≫ s = s° ≫ (Λ ((· < ·) ⊓ s ≫ (· < ·) ≫ s°) ≫ est (· < ·)) ≫ s by
    simp only [Relation.comp_assoc]]
  show (∃ r, s r i ∧ ∃ r', (Λ ((· < ·) ⊓ s ≫ (· < ·) ≫ s°) ≫ est (· < ·)) r r' ∧ s r' j) ↔ _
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
    obtain ⟨V, R, hVR⟩ := stackTotal xs
    have hmem := ((stackFold xs V R hVR).2 i j).2 ((link rs xs hp' hm' hx).2 hl)
    refine ⟨((), i), ⟨trivial, rfl⟩, ((i, j), i), ⟨⟨(), trivial, Obj.setOf Obj.long rs hp, ?_, rs, ?_, xs, (hLm _ _).2 hx, (V, R), hVR, Obj.elems R, rfl, hmem⟩, rfl⟩, ⟨_, ⟨rfl, i, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩⟩
    · exact (Rel.Lang.lamSet_iff _ _ _).2 fun b => by rw [← Obj.mem_elems, Obj.elems_setOf]; exact hm b
    · exact (Obj.elems_setOf Obj.long rs hp).symm
  · intro hr
    obtain ⟨⟨u, i0⟩, ⟨-, hi0⟩, ⟨⟨a, c⟩, i1⟩, ⟨⟨u', -, S, hS, rs, hel, xs, hL, ⟨V, R⟩, hVR, l, hl, hmem⟩, hi1⟩, b', ⟨hb', b2, ⟨e2, e3⟩, -, -⟩, hj⟩ := hr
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
    have hn := ((stackFold xs V R hVR).2 a c).1 (by rw [← hl]; exact hmem)
    exact (link rs xs hp' hm' ((hLm _ _).1 hL)).1 hn

end Rel.Prog
