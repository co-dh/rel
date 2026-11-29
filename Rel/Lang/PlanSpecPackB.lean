module

public import Rel.Lang.PlanSpecPackArr

@[expose] public section

/-! # `packB` builds `ValsB.pack` (E9c-x)

The induction on the object `A` of `PackIHo o k A`: the atom, one, fix (vacuous: `ColsOf (.fix _) = False`) and product
cases here; `packB` of a list of columns is the head's, then the tail's (`packB_cons`, `packB_append`). -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel Rel.Verify

theorem packB_nil (o : Bool) (k n : Nat) : packB o k n [] = pure [] := by unfold packB; rfl

/-- `packB` of a cons: the head's, then the tail's (`attach` is only the termination proof). -/
theorem packB_cons (o : Bool) (k n : Nat) (c : Col) (cs : Cols) :
    packB o k n (c :: cs) = (do let c' ← packB o k n [c]; let cs' ← packB o k n cs; pure (c' ++ cs')) := by
  rw [packB.eq_1 o k n (c :: cs), packB.eq_1 o k n [c], packB.eq_1 o k n cs]
  simp only [List.attach_cons, List.mapM_cons, List.attach_nil, List.mapM_nil, List.map_nil, List.mapM_map,
    Function.comp_def, bind_assoc, pure_bind, List.cons_append, List.nil_append]
  congr 1
  · cases c <;> rfl
  · funext x
    congr 1
    congr 1
    funext ⟨c0, hc0⟩
    cases c0 <;> rfl

theorem packB_append (o : Bool) (k n : Nat) (c1 c2 : Cols) :
    packB o k n (c1 ++ c2) = (do let a ← packB o k n c1; let b ← packB o k n c2; pure (a ++ b)) := by
  induction c1 with
  | nil => simp [packB_nil]
  | cons c c1 ih =>
    rw [List.cons_append, packB_cons, ih, packB_cons o k n c c1]
    simp only [bind_assoc, pure_bind, List.append_assoc]

theorem packB_sum (o : Bool) (k n : Nat) (p : String) (tag : Nat) (x y : Cols) :
    packB o k n [.sum p tag x y] =
      (do let x' ← packB true k n x; let y' ← packB true k n y; pure [.sum p tag x' y']) := by
  rw [packB.eq_1 o k n [.sum p tag x y]]
  simp only [List.attach_cons, List.attach_nil, List.mapM_cons, bind_assoc, pure_bind]
  rfl

theorem omapM_append {α β : Type} {f : α → Option β} :
    ∀ {l1 l2 : List α} {vs : List β}, (l1 ++ l2).mapM f = some vs →
      ∃ v1 v2, l1.mapM f = some v1 ∧ l2.mapM f = some v2 ∧ vs = v1 ++ v2
  | [], l2, vs, h => ⟨[], vs, rfl, h, rfl⟩
  | a :: l1, l2, vs, h => by
    rw [List.cons_append, omapM_cons] at h
    obtain ⟨v, ws, hv, hw, rfl⟩ := h
    obtain ⟨v1, v2, e1, e2, rfl⟩ := omapM_append hw
    exact ⟨v :: v1, v2, omapM_cons.mpr ⟨_, _, hv, e1, rfl⟩, e2, rfl⟩

theorem omapM_append_mk {α β : Type} {f : α → Option β} {l1 l2 : List α} {v1 v2 : List β}
    (h1 : l1.mapM f = some v1) (h2 : l2.mapM f = some v2) : (l1 ++ l2).mapM f = some (v1 ++ v2) := by
  simp [List.mapM_append, h1, h2]

theorem packB_atom (o : Bool) (k : Nat) (t : QAtomicType) : PackIHo o k (.atom t) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  obtain ⟨p, e, rfl⟩ := hA
  have hy : x = y := Except.ok.inj hp
  subst hy
  rw [packB_atoms o k n _ (by simp)]
  simp only [pure_bind]
  exact hkk fg rs _ ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => h) rfl hx

theorem packB_one (o : Bool) (k : Nat) : PackIHo o k .one := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  obtain rfl : cs = [] := hA
  rw [packB_nil]
  simp only [pure_bind]
  exact hkk fg rs [] ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => h) rfl rfl

theorem packB_fix (o : Bool) (k : Nat) (F) : PackIHo o k (.fix F) := by
  intro nv x y P cs fg rs n kk out hA
  exact hA.elim

/-- A band sum is one `Opt` column: `ValsB.pack` leaves it alone and `packB` leaves its atom column alone. The general
sum is not here: its summands are `o = true` cells whose `WFOn` holds on the owned rows only (`sumWFOf`), not the
`fun _ => True` that `PackIHo` takes. -/
theorem packB_sum_band {o : Bool} {k : Nat} {a b : Obj} {t : QAtomicType} (h : Obj.band a b = some t) :
    PackIHo o k (.sum a b) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  simp only [ColsOf, h] at hA
  obtain ⟨p, e, rfl⟩ := hA
  have hy : x = y := by
    rcases hv : ValsB.view x with ⟨h', xo⟩ | ⟨h', tg, xa, xb⟩
    · simp only [ValsB.pack, hv] at hp; exact Except.ok.inj hp
    · exact absurd (h'.symm.trans h) (by simp)
  subst hy
  rw [packB_atoms o k n _ (by simp)]
  simp only [pure_bind]
  exact hkk fg rs _ ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => h) rfl hx

/-- A general sum: `packB` recurses on both summands at `o = true`, where `WFOn` holds on the rows of the side whose tag
is that summand's (`sumWFOf`), the mask `P ∧ tag = false` resp. `P ∧ tag = true`. -/
theorem packB_sum_gen {o : Bool} {k : Nat} {a b : Obj} (h : Obj.band a b = none) (ihA : PackIHo true k a)
    (ihB : PackIHo true k b) : PackIHo o k (.sum a b) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  simp only [ColsOf, h] at hA
  obtain ⟨p, tag, cx, cy, rfl, hA1, hA2⟩ := hA
  rcases hv : ValsB.view x with ⟨h', xo⟩ | ⟨h', tg, xa, xb⟩
  · exact absurd (h'.symm.trans h) (by simp)
  have hxe : x.regVals = Reg.put tg.enc :: (xa.regVals ++ xb.regVals) := by simp only [ValsB.regVals, hv]
  simp only [ValsB.pack, hv] at hp
  rcases h1 : ValsB.pack k xa with e | ya
  · rw [h1] at hp; cases hp
  rcases h2 : ValsB.pack k xb with e' | yb
  · rw [h1, h2] at hp; cases hp
  rw [h1, h2] at hp
  have hy := Except.ok.inj hp
  subst hy
  have hye : (ValsB.ofGen (o := o) h tg ya yb).regVals = Reg.put tg.enc :: (ya.regVals ++ yb.regVals) := by
    simp only [ValsB.regVals, ValsB.view_ofGen]
  simp only [ValsB.WFOn, hv, sumWFOf] at hW
  obtain ⟨-, hWa, hWb⟩ := hW
  simp only [Cols.regs, Col.regs, List.append_nil, List.cons_append, List.nil_append, hxe] at hx
  obtain ⟨ht, hx⟩ := mapM_get_cons hx
  obtain ⟨v1, v2, e1, e2, hv12⟩ := omapM_append hx
  obtain ⟨rfl, rfl⟩ := List.append_inj hv12 ((hA1.regs_length xa).symm.trans (omapM_length e1))
  rw [packB_sum]
  simp only [bind_assoc, pure_bind]
  refine ihA hA1 e1 hn (fun h => nomatch h) hWa h1 hfo ?_
  intro fg2 R cs1' ⟨a, ha⟩ hge ho hE hs hr
  refine ihB hA2 (mapM_extends hE e2) (hE hn) (fun h => nomatch h) hWb h2 ho ?_
  intro fg3 R3 cs2' ⟨b, hb⟩ hge3 ho3 hE3 hs3 hr3
  refine hkk fg3 R3 [.sum p tag cs1' cs2'] ⟨a ++ b, by rw [hb, ha, Array.append_assoc]⟩ (hge.trans hge3) ho3
    (fun h => hE3 (hE h)) ?_ ?_
  · simp only [Cols.shape_eq_map, List.map_cons, List.map_nil, Col.shape] at hs hs3 ⊢
    rw [hs, hs3]
  · rw [hye]
    simp only [Cols.regs, Col.regs, List.append_nil, List.cons_append, List.nil_append]
    exact omapM_cons.mpr ⟨_, _, hE3 (hE ht), omapM_append_mk (mapM_extends hE3 hr) hr3, rfl⟩

theorem packB_prod{o : Bool} {k : Nat} {A B : Obj} (ihA : PackIHo o k A) (ihB : PackIHo o k B) :
    PackIHo o k (.prod A B) := by
  intro nv x y P cs fg rs n kk out hA hx hn hP hW hp hfo hkk
  obtain ⟨c1, c2, rfl, hA1, hA2⟩ := hA
  obtain ⟨x1, x2⟩ := x
  obtain ⟨hW1, hW2⟩ := hW
  have key : ∃ y1 y2, ValsB.pack k x1 = .ok y1 ∧ ValsB.pack k x2 = .ok y2 ∧ y = (y1, y2) := by
    simp only [ValsB.pack] at hp
    rcases h1 : ValsB.pack k x1 with e | a
    · rw [h1] at hp; cases hp
    rcases h2 : ValsB.pack k x2 with e' | b
    · rw [h1, h2] at hp; cases hp
    · rw [h1, h2] at hp
      exact ⟨a, b, rfl, rfl, (Except.ok.inj hp).symm⟩
  obtain ⟨y1, y2, hp1, hp2, rfl⟩ := key
  simp only [Cols.regs_append, ValsB.regVals] at hx
  obtain ⟨v1, v2, e1, e2, hv⟩ := omapM_append hx
  obtain ⟨rfl, rfl⟩ := List.append_inj hv ((hA1.regs_length x1).symm.trans (omapM_length e1))
  rw [packB_append]
  simp only [bind_assoc, pure_bind]
  refine ihA hA1 e1 hn hP hW1 hp1 hfo ?_
  intro fg2 R cs1' ⟨a, ha⟩ hge ho hE hs hr
  refine ihB hA2 (mapM_extends hE e2) (hE hn) hP hW2 hp2 ho ?_
  intro fg3 R3 cs2' ⟨b, hb⟩ hge3 ho3 hE3 hs3 hr3
  refine hkk fg3 R3 (cs1' ++ cs2') ⟨a ++ b, by rw [hb, ha, Array.append_assoc]⟩ (hge.trans hge3) ho3
    (fun h => hE3 (hE h)) ?_ ?_
  · simp only [Cols.shape_eq_map, List.map_append] at hs hs3 ⊢
    rw [hs, hs3]
  · simp only [Cols.regs_append, ValsB.regVals]
    exact omapM_append_mk (mapM_extends hE3 hr) hr3

/-- **`packB` builds `ValsB.pack`** at every object and ownership, on the rows `P` the side is well-formed on (`Obj` is
nested, so the recursion is structural, not `induction`). -/
theorem packB_builds {k : Nat} (hk : k.toUSize.toNat = k) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    ∀ (A : Obj) (o : Bool), PackIHo o k A
  | .atom t, o => packB_atom o k t
  | .one, o => packB_one o k
  | .fix F, o => packB_fix o k F
  | .prod A B, o => packB_prod (packB_builds hk h63 A o) (packB_builds hk h63 B o)
  | .arr B, false => packArr_builds_false hk h63 (packB_builds hk h63 B false)
  | .arr B, true => packArr_builds_true hk h63 (packB_builds hk h63 B false)
  | .sum a b, o => by
    cases hb : Obj.band a b with
    | some t => exact packB_sum_band hb
    | none => exact packB_sum_gen hb (packB_builds hk h63 a true) (packB_builds hk h63 b true)

end Rel.Lang.Plan
