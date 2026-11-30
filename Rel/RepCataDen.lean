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

namespace Rel
open Rel.Lang Rel.Kernel Rel.Verify Enc Rel.Rep

/-- The first sorted row of level `l`; `L.T` past the last level. -/
def Levels.start (L : Levels) (l : Nat) : Nat :=
  match L.bounds l with
  | .ok (a, _, _) => a.toNat
  | .error _ => L.T.toNat

/-- The payload row of sorted node `q` and its side word, as `levelStepDen` reads them. -/
abbrev Levels.ri (L : Levels) (q : Nat) : Nat := ((raw .i64 L.T L.row)[q]?.getD 0).toNat
abbrev Levels.so (L : Levels) (q : Nat) : Nat := ((raw .i64 L.T L.s)[q]?.getD 0).toNat

theorem Levels.bounds_ok {L : Levels} {l : Nat} {a c a' : USize} (h : L.bounds l = .ok (a, c, a')) :
    l < L.nlev ∧ a = ((Enc.raw .i64 L.nlev.toUSize L.first).getD l 0).toUSize ∧
    a' = if l + 1 < L.nlev then ((Enc.raw .i64 L.nlev.toUSize L.first).getD (l + 1) 0).toUSize else L.T := by
  unfold Levels.bounds at h
  by_cases hl : L.nlev ≤ l
  · rw [if_pos hl] at h; cases h
  · rw [if_neg hl] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    generalize (if l + 1 < L.nlev then ((raw QAtomicType.i64 L.nlev.toUSize L.first).getD (l + 1) 0).toUSize else L.T) = x
      at h ⊢
    split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨by omega, rfl, rfl⟩

theorem Levels.bounds_err {L : Levels} {l : Nat} (h : L.nlev ≤ l) : ∃ e, L.bounds l = .error e := by
  unfold Levels.bounds
  rw [if_pos h]
  exact ⟨_, rfl⟩

/-- Level `l + 1` starts where level `l` ends. -/
theorem Levels.start_succ {L : Levels} {l : Nat} {a c a' : USize}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hb : L.bounds l = .ok (a, c, a')) : L.start (l + 1) = a'.toNat := by
  obtain ⟨hl, -, e'⟩ := Levels.bounds_ok hb
  by_cases h : l + 1 < L.nlev
  · obtain ⟨a2, c2, a2', hb2, -⟩ := hlev (l + 1) h
    obtain ⟨-, e2, -⟩ := Levels.bounds_ok hb2
    simp only [Levels.start, hb2]
    rw [e2, e', if_pos h]
  · obtain ⟨e, he⟩ := Levels.bounds_err (L := L) (l := l + 1) (by omega)
    simp only [Levels.start, he]
    rw [e', if_neg h]

/-- **The trees the levels describe**: `T q` is the tree of sorted node `q`; the node `a + q` of level `l` (`a`, `a'` the starts
of levels `l`, `l + 1`) with payload row `i` and `n = F.Sh.2 (row S i)` children has them at the keys `a' + so (a + q) + j`
(`levels_children`), so `T (a + q) = α (join (row S i) (T of the children))`. -/
def LevelTrees {F : PF Obj true} {m : USize} (S : PF.Cols false F m) (L : Levels) (T : Nat → (Obj.fix F).El) : Prop :=
  ∀ l a c a', L.bounds l = .ok (a, c, a') → ∀ q < c.toNat, ∀ i : Fin m.toNat, L.ri (a.toNat + q) = i.1 →
    (∀ j < F.Sh.2 (PF.row S i), a'.toNat + L.so (a.toNat + q) + j < L.T.toNat) ∧
    ∀ (ts : List (Obj.fix F).El) (hts : ts.length = F.Sh.2 (PF.row S i)),
      (∀ j (hj : j < ts.length), ts[j] = T (a'.toNat + L.so (a.toNat + q) + j)) →
      T (a.toNat + q) = F.alpha (F.join (PF.row S i) ts hts)

/-- The fold on the trees of the nodes `s ≤ k < N`, keyed by `keyN k`. -/
def foldFrom {F : PF Obj true} {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) (T : Nat → (Obj.fix F).El) (N s : Nat) :
    Core.Rel (Obj.atom .i64).El B.El :=
  fun key w => ∃ k, s ≤ k ∧ k < N ∧ key = keyN k ∧ foldRel H (T k) w

theorem exists_children {X : Type} (n : Nat) (f : Nat → X) :
    ∃ ts : List X, ∃ _ : ts.length = n, ∀ j (hj : j < ts.length), ts[j] = f j :=
  ⟨List.ofFn fun j : Fin n => f j, by simp, fun j hj => by simp⟩

/-- **One round is the fold on the nodes from level `l`**: `levelStepDen` of level `l` takes the fold on the nodes from level
`l + 1` to the fold on the nodes from level `l`. -/
theorem levelStepDen_fold {F : PF Obj true} {m : USize} {B : Obj} {S : PF.Cols false F m} {L : Levels}
    {H : Core.Rel (F.app fun _ => B).El B.El} {T : Nat → (Obj.fix F).El} (hT : LevelTrees S L T)
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hri : ∀ q < L.T.toNat, L.ri q < m.toNat) (hN : L.T.toNat < 2 ^ 64) {l : Nat} (hl : l < L.nlev) :
    levelStepDen S L H l (foldFrom H T L.T.toNat (L.start (l + 1))) = foldFrom H T L.T.toNat (L.start l) := by
  obtain ⟨a, c, a', hb, hbd, hT'⟩ := hlev l hl
  have e1 : L.start l = a.toNat := by simp [Levels.start, hb]
  rw [e1, Levels.start_succ hlev hb]
  simp only [levelStepDen, hb]
  funext key w
  refine propext ⟨?_, ?_⟩
  · rintro (⟨k, hk1, hk2, rfl, hf⟩ | ⟨q, hq, i, hi, rfl, cs, hc, hcs, hH⟩)
    · exact ⟨k, by omega, hk2, rfl, hf⟩
    · obtain ⟨hch, hTq⟩ := hT l a c a' hb q hq i hi
      obtain ⟨ts, hts, hts'⟩ := exists_children (F.Sh.2 (PF.row S i)) fun j => T (a'.toNat + L.so (a.toNat + q) + j)
      refine ⟨a.toNat + q, by omega, by omega, rfl, ?_⟩
      rw [hTq ts hts hts', foldRel_alpha]
      refine ⟨_, (PF.mapDen_join F _ _ _ _ _).2 ⟨cs, hc, rfl, All2.of_get (by omega) fun j hj hj' => ?_⟩, hH⟩
      obtain ⟨k', -, hk2, hk, hf⟩ := hcs j hj'
      have hk : keyN (a'.toNat + L.so (a.toNat + q) + j) = keyN k' := hk
      have := keyN_inj (by have := hch j (by omega); omega) (by omega) hk
      rw [hts' j hj, this]
      exact hf
  · rintro ⟨k, hk1, hk2, rfl, hf⟩
    by_cases hk : a'.toNat ≤ k
    · exact Or.inl ⟨k, hk, hk2, rfl, hf⟩
    · obtain ⟨q, rfl⟩ : ∃ q, k = a.toNat + q := ⟨k - a.toNat, by omega⟩
      have hq : q < c.toNat := by omega
      obtain ⟨hch, hTq⟩ := hT l a c a' hb q hq ⟨L.ri (a.toNat + q), hri _ hk2⟩ rfl
      obtain ⟨ts, hts, hts'⟩ := exists_children (F.Sh.2 (PF.row S ⟨L.ri (a.toNat + q), hri _ hk2⟩))
        fun j => T (a'.toNat + L.so (a.toNat + q) + j)
      rw [hTq ts hts hts', foldRel_alpha] at hf
      obtain ⟨y, hm, hh⟩ := hf
      obtain ⟨ds, hd, rfl, hall⟩ := (PF.mapDen_join F _ _ _ _ _).1 hm
      refine Or.inr ⟨q, hq, ⟨L.ri (a.toNat + q), hri _ hk2⟩, rfl, rfl, ds, hd, fun j hj => ?_, hh⟩
      have hj' : j < ts.length := by omega
      refine ⟨a'.toNat + L.so (a.toNat + q) + j, by omega, hch j (by omega), rfl, ?_⟩
      have := hall.get j hj' hj
      rwa [hts' j hj'] at this

/-- **The level-by-level fold is the fold `⦇H⦈ = ⟦hylo(α°, h)⟧` on the trees the levels describe**: from the empty start
`Tab.cataRounds` runs from, the `L.nlev` rounds `cataRel (levelStepDen S L H)` relate the key `keyN k` of every sorted node
`k < L.T` to `w` exactly when `foldRel H (T k) w`, `T k` the tree of node `k` (`LevelTrees`). Facts about `L` left as
hypotheses: `hlev` (each level has bounds `a + c = a' ≤ T`), `hri` (payload rows are `< m`), `h0` (level 0 starts at row 0,
so the levels cover every node: they are contiguous, `Levels.start_succ`, and end at `T`), `hT` (`LevelTrees`). -/
theorem cataRel_levels_fold {F : PF Obj true} {m : USize} {B : Obj} {S : PF.Cols false F m} {L : Levels}
    {H : Core.Rel (F.app fun _ => B).El B.El} {T : Nat → (Obj.fix F).El} (hT : LevelTrees S L T)
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hri : ∀ q < L.T.toNat, L.ri q < m.toNat) (h0 : L.start 0 = 0) :
    cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) = fun key w => ∃ k < L.T.toNat, key = keyN k ∧ foldRel H (T k) w := by
  have hN : L.T.toNat < 2 ^ 64 := by
    have := L.T.toNat_lt_size
    have hU : USize.size ≤ 2 ^ 64 := by rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]
    omega
  have chain : ∀ n ≤ L.nlev, cataRel (levelStepDen S L H) n (foldFrom H T L.T.toNat (L.start n)) =
      foldFrom H T L.T.toNat (L.start 0) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [cataRel]
      rw [levelStepDen_fold hT hlev hri hN (by omega)]
      exact ih (by omega)
  have := chain L.nlev (Nat.le_refl _)
  obtain ⟨e, he⟩ := Levels.bounds_err (L := L) (l := L.nlev) (Nat.le_refl _)
  have hs : L.start L.nlev = L.T.toNat := by simp [Levels.start, he]
  have z : foldFrom H T L.T.toNat L.T.toNat = fun _ _ => False :=
    funext fun _ => funext fun _ => propext ⟨fun ⟨_, h1, h2, _⟩ => absurd h2 (by omega), False.elim⟩
  rw [hs, z, h0] at this
  rw [this]
  funext key w
  exact propext ⟨fun ⟨k, _, h2, h3, h4⟩ => ⟨k, h2, h3, h4⟩, fun ⟨k, h2, h3, h4⟩ => ⟨k, Nat.zero_le _, h2, h3, h4⟩⟩

/-! ## The trees the levels describe, built from the levels (FIXF-11c)

`T k` is read off `L` alone: node `k` sits in one level block, its children are at `L.ck k j`, and its rows are its payload row
followed by the rows of its children's trees. -/

/-- Sorted row `k` lies in the block `[a, a + c)` of some level. -/
def Levels.InBlk (L : Levels) (k : Nat) : Prop :=
  ∃ (l : Nat) (a c a' : USize), L.bounds l = .ok (a, c, a') ∧ ∃ q < c.toNat, k = a.toNat + q

theorem Levels.bounds_add {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    {l : Nat} {a c a' : USize} (hb : L.bounds l = .ok (a, c, a')) : a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat := by
  obtain ⟨a₀, c₀, a₀', hb₀, h⟩ := hlev l (Levels.bounds_ok hb).1
  rw [hb] at hb₀
  obtain ⟨rfl, rfl, rfl⟩ : a = a₀ ∧ c = c₀ ∧ a' = a₀' := by simpa using hb₀
  exact h

theorem Levels.start_eq {L : Levels} {l : Nat} {a c a' : USize} (hb : L.bounds l = .ok (a, c, a')) : L.start l = a.toNat := by
  simp [Levels.start, hb]

theorem Levels.InBlk.lt {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    {k : Nat} (h : L.InBlk k) : k < L.T.toNat := by
  obtain ⟨l, a, c, a', hb, q, hq, rfl⟩ := h
  have := Levels.bounds_add hlev hb
  omega

theorem Levels.start_mono {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat) :
    ∀ l₂ l₁, l₁ ≤ l₂ → l₂ ≤ L.nlev → L.start l₁ ≤ L.start l₂ := by
  intro l₂
  induction l₂ with
  | zero =>
    intro l₁ h _
    obtain rfl : l₁ = 0 := by omega
    exact Nat.le_refl _
  | succ n ih =>
    intro l₁ h1 h2
    by_cases he : l₁ = n + 1
    · subst he; exact Nat.le_refl _
    · refine Nat.le_trans (ih l₁ (by omega) (by omega)) ?_
      obtain ⟨a, c, a', hb, hbd, -⟩ := hlev n (by omega)
      rw [Levels.start_succ hlev hb, Levels.start_eq hb]
      omega

/-- Level blocks are disjoint: a row in the blocks of levels `l₁ < l₂` lies past the first and before the end of it. -/
theorem Levels.blk_lt {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    {l₁ l₂ : Nat} {a₁ c₁ a₁' a₂ c₂ a₂' : USize} (h1 : L.bounds l₁ = .ok (a₁, c₁, a₁'))
    (h2 : L.bounds l₂ = .ok (a₂, c₂, a₂')) (hl : l₁ < l₂) : a₁.toNat + c₁.toNat ≤ a₂.toNat := by
  have hm := Levels.start_mono hlev l₂ (l₁ + 1) hl (Nat.le_of_lt (Levels.bounds_ok h2).1)
  rw [Levels.start_succ hlev h1, Levels.start_eq h2] at hm
  have := Levels.bounds_add hlev h1
  omega

theorem Levels.blk_unique {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    {l₁ l₂ : Nat} {a₁ c₁ a₁' a₂ c₂ a₂' : USize} (h1 : L.bounds l₁ = .ok (a₁, c₁, a₁'))
    (h2 : L.bounds l₂ = .ok (a₂, c₂, a₂')) {k : Nat} (hk1 : a₁.toNat ≤ k ∧ k < a₁.toNat + c₁.toNat)
    (hk2 : a₂.toNat ≤ k ∧ k < a₂.toNat + c₂.toNat) : l₁ = l₂ := by
  rcases Nat.lt_trichotomy l₁ l₂ with hl | hl | hl
  · have := Levels.blk_lt hlev h1 h2 hl; omega
  · exact hl
  · have := Levels.blk_lt hlev h2 h1 hl; omega

open Classical in
/-- The level of sorted row `k` (`0` outside every block). -/
noncomputable def Levels.lvl (L : Levels) (k : Nat) : Nat := if h : L.InBlk k then h.choose else 0

theorem Levels.lvl_eq {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    {l : Nat} {a c a' : USize} (hb : L.bounds l = .ok (a, c, a')) {q : Nat} (hq : q < c.toNat) :
    L.lvl (a.toNat + q) = l := by
  have h : L.InBlk (a.toNat + q) := ⟨l, a, c, a', hb, q, hq, rfl⟩
  unfold Levels.lvl
  rw [dif_pos h]
  obtain ⟨a₂, c₂, a₂', h2, q₂, hq₂, e⟩ := h.choose_spec
  exact Levels.blk_unique hlev h2 hb (k := a.toNat + q) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- The sorted key of the `j`-th child of sorted row `k`: the next level's start, the side word of `k`, and `j`. -/
noncomputable def Levels.ck (L : Levels) (k j : Nat) : Nat := L.start (L.lvl k + 1) + L.so k + j

theorem Levels.ck_eq {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    {l : Nat} {a c a' : USize} (hb : L.bounds l = .ok (a, c, a')) {q : Nat} (hq : q < c.toNat) (j : Nat) :
    L.ck (a.toNat + q) j = a'.toNat + L.so (a.toNat + q) + j := by
  rw [Levels.ck, Levels.lvl_eq hlev hb hq, Levels.start_succ hlev hb]

/-- The rows of the tree of sorted row `k` with `f` levels of fuel: its payload row, then the rows of its children's trees. -/
noncomputable def treeRows {F : PF Obj true} {m : USize} (S : PF.Cols false F m) (L : Levels) : Nat → Nat → List F.Sh.1
  | 0, _ => []
  | f + 1, k =>
    if h : L.ri k < m.toNat then
      PF.row S ⟨L.ri k, h⟩ :: ((List.range (F.Sh.2 (PF.row S ⟨L.ri k, h⟩))).map fun j => treeRows S L f (L.ck k j)).flatten
    else []

section Trees
variable {F : PF Obj true} {m : USize} {S : PF.Cols false F m} {L : Levels}

/-- The children of a node in a block lie in the next level's block, past the node. -/
theorem child_blk
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hch : ∀ l (a c a' : USize), L.bounds l = .ok (a, c, a') → ∀ q < c.toNat, ∀ i : Fin m.toNat, L.ri (a.toNat + q) = i.1 →
      ∀ j < F.Sh.2 (PF.row S i), ∃ a2 c2 a2' : USize, L.bounds (l + 1) = .ok (a2, c2, a2') ∧ a2.toNat = a'.toNat ∧
        L.so (a.toNat + q) + j < c2.toNat)
    {k : Nat} (hk : L.InBlk k) (h : L.ri k < m.toNat) {j : Nat} (hj : j < F.Sh.2 (PF.row S ⟨L.ri k, h⟩)) :
    L.InBlk (L.ck k j) ∧ k < L.ck k j := by
  obtain ⟨l, a, c, a', hb, q, hq, rfl⟩ := hk
  obtain ⟨hbd, -⟩ := Levels.bounds_add hlev hb
  obtain ⟨a2, c2, a2', hb2, ha2, hs⟩ := hch l a c a' hb q hq ⟨L.ri (a.toNat + q), h⟩ rfl j hj
  rw [Levels.ck_eq hlev hb hq]
  exact ⟨⟨l + 1, a2, c2, a2', hb2, L.so (a.toNat + q) + j, hs, by omega⟩, by omega⟩

theorem treeRows_fuel
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hch : ∀ l (a c a' : USize), L.bounds l = .ok (a, c, a') → ∀ q < c.toNat, ∀ i : Fin m.toNat, L.ri (a.toNat + q) = i.1 →
      ∀ j < F.Sh.2 (PF.row S i), ∃ a2 c2 a2' : USize, L.bounds (l + 1) = .ok (a2, c2, a2') ∧ a2.toNat = a'.toNat ∧
        L.so (a.toNat + q) + j < c2.toNat) :
    ∀ f f' k, L.InBlk k → L.T.toNat - k ≤ f → L.T.toNat - k ≤ f' → treeRows S L f k = treeRows S L f' k := by
  intro f
  induction f with
  | zero => intro f' k hk h1 _; have := hk.lt hlev; omega
  | succ f ih =>
    intro f' k hk h1 h2
    cases f' with
    | zero => have := hk.lt hlev; omega
    | succ f' =>
      have hkT := hk.lt hlev
      by_cases h : L.ri k < m.toNat
      · simp only [treeRows, dif_pos h]
        refine congrArg _ (congrArg _ (List.map_congr_left fun j hj => ?_))
        obtain ⟨hc, hlt⟩ := child_blk hlev hch hk h (List.mem_range.1 hj)
        exact ih f' _ hc (by omega) (by omega)
      · simp only [treeRows, dif_neg h]

theorem treeRows_ok
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hri : ∀ q < L.T.toNat, L.ri q < m.toNat)
    (hch : ∀ l (a c a' : USize), L.bounds l = .ok (a, c, a') → ∀ q < c.toNat, ∀ i : Fin m.toNat, L.ri (a.toNat + q) = i.1 →
      ∀ j < F.Sh.2 (PF.row S i), ∃ a2 c2 a2' : USize, L.bounds (l + 1) = .ok (a2, c2, a2') ∧ a2.toNat = a'.toNat ∧
        L.so (a.toNat + q) + j < c2.toNat) :
    ∀ f k, L.InBlk k → L.T.toNat - k ≤ f → TreeOK F.Sh.2 (treeRows S L f k) := by
  intro f
  induction f with
  | zero => intro k hk h1; have := hk.lt hlev; omega
  | succ f ih =>
    intro k hk h1
    have hkT := hk.lt hlev
    have h := hri k hkT
    simp only [treeRows, dif_pos h]
    have e := treeNeed_flatten F.Sh.2 ((List.range (F.Sh.2 (PF.row S ⟨L.ri k, h⟩))).map fun j => treeRows S L f (L.ck k j))
      (fun l hl => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
        obtain ⟨hc, hlt⟩ := child_blk hlev hch hk h (List.mem_range.1 hj)
        exact ih _ hc (by omega))
    rw [List.length_map, List.length_range] at e
    show treeNeed F.Sh.2 (0 + F.Sh.2 (PF.row S ⟨L.ri k, h⟩)) _ = some 0
    simpa using e

open Classical in
/-- `T k` for a row in a block is the tree `treeRows` describes; off the blocks an arbitrary tree. -/
noncomputable def treeAt (hne : Nonempty (Obj.fix F).El)
    (hok : ∀ k, L.InBlk k → TreeOK F.Sh.2 (treeRows S L L.T.toNat k)) (k : Nat) : (Obj.fix F).El :=
  if h : L.InBlk k then ⟨treeRows S L L.T.toNat k, hok k h⟩ else Classical.choice hne

/-- **The levels describe trees** (`LevelTrees`): from the per-level bounds, the payload rows and the children keys, `treeAt`
is a tree map for every sorted row, built from the levels alone. -/
theorem levelTrees_exists
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hri : ∀ q < L.T.toNat, L.ri q < m.toNat)
    (hch : ∀ l (a c a' : USize), L.bounds l = .ok (a, c, a') → ∀ q < c.toNat, ∀ i : Fin m.toNat, L.ri (a.toNat + q) = i.1 →
      ∀ j < F.Sh.2 (PF.row S i), ∃ a2 c2 a2' : USize, L.bounds (l + 1) = .ok (a2, c2, a2') ∧ a2.toNat = a'.toNat ∧
        L.so (a.toNat + q) + j < c2.toNat)
    (hne : Nonempty (Obj.fix F).El) : ∃ T, LevelTrees S L T := by
  have hok : ∀ k, L.InBlk k → TreeOK F.Sh.2 (treeRows S L L.T.toNat k) := fun k hk =>
    treeRows_ok hlev hri hch _ k hk (by omega)
  refine ⟨treeAt hne hok, ?_⟩
  intro l a c a' hb q hq i hi
  obtain ⟨hbd, -⟩ := Levels.bounds_add hlev hb
  have hk : L.InBlk (a.toNat + q) := ⟨l, a, c, a', hb, q, hq, rfl⟩
  have hkT := hk.lt hlev
  have hm : L.ri (a.toNat + q) < m.toNat := hri _ hkT
  have hfi : (⟨L.ri (a.toNat + q), hm⟩ : Fin m.toNat) = i := Fin.ext hi
  refine ⟨fun j hj => ?_, fun ts hts hts' => ?_⟩
  · obtain ⟨a2, c2, a2', hb2, ha2, hs⟩ := hch l a c a' hb q hq i hi j hj
    have := Levels.bounds_add hlev hb2
    omega
  · apply Subtype.ext
    have hv : ∀ k, L.InBlk k → (treeAt hne hok k).1 = treeRows S L L.T.toNat k := fun k hk => by simp [treeAt, hk]
    rw [hv _ hk]
    obtain ⟨f, hf⟩ : ∃ f, L.T.toNat = f + 1 := ⟨L.T.toNat - 1, by omega⟩
    show _ = (F.split (F.join (PF.row S i) ts hts)).1 :: ((F.split (F.join (PF.row S i) ts hts)).2.map (·.1)).flatten
    rw [F.split_join]
    rw [hf]
    simp only [treeRows, dif_pos hm, hfi]
    refine congrArg _ (congrArg _ ?_)
    apply List.ext_getElem
    · simp [hts]
    · intro j h1 h2
      have hj : j < F.Sh.2 (PF.row S i) := by simpa using h1
      have hj' : j < F.Sh.2 (PF.row S ⟨L.ri (a.toNat + q), hm⟩) := by rw [hfi]; exact hj
      obtain ⟨hc, hlt⟩ := child_blk hlev hch hk hm hj'
      rw [Levels.ck_eq hlev hb hq j] at hc hlt
      simp only [List.getElem_map, List.getElem_range]
      rw [Levels.ck_eq hlev hb hq j, hts' j (by simpa using h2), hv _ hc]
      exact treeRows_fuel hlev hch f L.T.toNat _ hc (by omega) (by omega)

end Trees

end Rel
