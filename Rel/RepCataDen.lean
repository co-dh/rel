module

public import Rel.RepCataStep
public import Rel.Lang.Laws.Lambek

@[expose] public section

/-! The level-by-level fold of `Tab.cataRounds` (`cataRel (levelStepDen S L H)`) is the fold `⟦hylo(α°, h)⟧` on the trees the
levels describe (FIXF-11b). -/

namespace Rel.Lang
open scoped Rel.Core.Rel

theorem All2.length_eq {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem All2.append' {α β : Type} {R : α → β → Prop} {l₁ l₁' l₂ l₂'} (h1 : All2 R l₁ l₁') (h2 : All2 R l₂ l₂') :
    All2 R (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

/-- `All2 R` of an append splits along it when the left parts have one length. -/
theorem All2.append_inj {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {l₁' l₂' : List β}, l₁.length = l₁'.length → All2 R (l₁ ++ l₂) (l₁' ++ l₂') →
      All2 R l₁ l₁' ∧ All2 R l₂ l₂'
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | _ :: _, _, _ :: _, _, hl, .cons h1 h2 =>
    let ⟨a, b⟩ := All2.append_inj (Nat.succ.inj hl) h2; ⟨.cons h1 a, b⟩

/-- **`F(R)` is shape equality and `R` on the places**: `x` and `y` are `F(R)`-related when their shape rows agree and the
`X` places are `R`-related one by one. -/
theorem PF.mapDen_split : {b : Bool} → (F : PF Obj b) → {X Y : Type} → (R : Core.Rel X Y) → (x : F.El X) → (y : F.El Y) →
    (F.mapDen R x y ↔ (F.split x).1 = (F.split y).1 ∧ All2 R (F.split x).2 (F.split y).2)
  | _, .one, _, _, _, _, _ => ⟨fun _ => ⟨rfl, .nil⟩, fun _ => rfl⟩
  | _, .const _, _, _, _, _, _ => ⟨fun h => ⟨h, .nil⟩, fun h => h.1⟩
  | _, .X _, _, _, _, _, _ => ⟨fun h => ⟨rfl, .cons h .nil⟩, fun ⟨_, h⟩ => by cases h with | cons h _ => exact h⟩
  | _, .sum f g _, _, _, R, x, y => by
    cases x with
    | inl a =>
      cases y with
      | inl c =>
        refine (Core.Rel.sumMap_inl_inl).trans ((f.mapDen_split R a c).trans ?_)
        simp only [PF.split, Sum.inl.injEq]
      | inr d =>
        exact iff_of_false Core.Rel.sumMap_inl_inr (fun h => nomatch h.1)
    | inr b =>
      cases y with
      | inl c =>
        exact iff_of_false Core.Rel.sumMap_inr_inl (fun h => nomatch h.1)
      | inr d =>
        refine (Core.Rel.sumMap_inr_inr).trans ((g.mapDen_split R b d).trans ?_)
        simp only [PF.split, Sum.inr.injEq]
  | _, .prod f g _, _, _, R, x, y => by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hs, hl⟩ => ?_⟩
    · obtain ⟨e1, l1⟩ := (f.mapDen_split R a c).1 h1
      obtain ⟨e2, l2⟩ := (g.mapDen_split R b d).1 h2
      exact ⟨by simp only [PF.split, e1, e2], All2.append' l1 l2⟩
    · simp only [PF.split, Prod.mk.injEq] at hs hl
      have hlen : (f.split a).2.length = (f.split c).2.length := by
        rw [f.split_len, f.split_len, hs.1]
      obtain ⟨hl1, hl2⟩ := All2.append_inj hlen hl
      exact ⟨(f.mapDen_split R a c).2 ⟨hs.1, hl1⟩, (g.mapDen_split R b d).2 ⟨hs.2, hl2⟩⟩

/-- `F(R)` at `join s ts` relates it to the `join s ds` whose places `ds` are `R`-related to `ts`. -/
theorem PF.mapDen_join {b : Bool} (F : PF Obj b) {X Y : Type} (R : Core.Rel X Y) (s : F.Sh.1) (ts : List X)
    (h : ts.length = F.Sh.2 s) (y : F.El Y) :
    F.mapDen R (F.join s ts h) y ↔ ∃ ds, ∃ hd : ds.length = F.Sh.2 s, y = F.join s ds hd ∧ All2 R ts ds := by
  rw [F.mapDen_split, F.split_join]
  constructor
  · rintro ⟨hs, hl⟩
    dsimp only at hs hl
    subst hs
    exact ⟨_, F.split_len y, (F.join_split y).symm, hl⟩
  · rintro ⟨ds, hd, rfl, hl⟩
    rw [F.split_join]
    exact ⟨rfl, hl⟩

theorem All2.of_get {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length →
      (∀ j (h : j < l.length) (h' : j < l'.length), R l[j] l'[j]) → All2 R l l'
  | [], [], _, _ => .nil
  | a :: l, b :: l', hl, h =>
    .cons (h 0 (by simp) (by simp))
      (All2.of_get (Nat.succ.inj hl) fun j hj hj' => h (j + 1) (by simpa using hj) (by simpa using hj'))
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

theorem All2.get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    ∀ j (hj : j < l.length) (hj' : j < l'.length), R l[j] l'[j] := by
  induction h with
  | nil => intro j hj; simp at hj
  | cons r _ ih =>
    intro j hj hj'
    cases j with
    | zero => exact r
    | succ j => exact ih j (by simpa using hj) (by simpa using hj')

/-- The fold `⦇H⦈ = μY. α° F(Y) H` over `fix F`, read as `Tm.cataUP_den` reads the program's `hylo` (`PF.cataUP_core`). -/
def foldRel {F : PF Obj true} {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) : Core.Rel (Obj.fix F).El B.El :=
  Core.Rel.mu (hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => H (F.toEl y) b))

/-- The fold equation `α X = F(X) H` of `foldRel`, at the tree `α s`. -/
theorem foldRel_alpha {F : PF Obj true} {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) (s : F.El (Obj.fix F).El)
    (w : B.El) : foldRel H (F.alpha s) w ↔ ∃ y, F.mapDen (foldRel H) s y ∧ H (F.toEl y) w := by
  have e := congrFun (congrFun (hyloStep_mu F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => H (F.toEl y) b))
    (F.alpha s)) w
  refine (Iff.of_eq e).symm.trans ⟨fun ⟨s', hs', y, hm, hh⟩ => ?_, fun ⟨y, hm, hh⟩ => ⟨s, rfl, y, hm, hh⟩⟩
  obtain rfl := F.alpha_injective (show F.alpha s' = F.alpha s from (show F.alpha s = F.alpha s' from hs').symm)
  exact ⟨y, hm, hh⟩

end Rel.Lang
