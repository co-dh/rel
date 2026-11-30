module

public import Rel.RepCataStep
public import Rel.RepForestShape
public import Rel.RepTree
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
  Core.Rel.mu (hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (Core.Rel.comp (Core.Rel.graph F.toEl) H))

/-- The pointwise form of the step relation of `foldRel`. -/
theorem foldRel_iff {F : PF Obj true} {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) :
    foldRel H = Core.Rel.mu (hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => H (F.toEl y) b)) := by
  have : Core.Rel.comp (Core.Rel.graph F.toEl) H = fun y b => H (F.toEl y) b :=
    Core.Rel.ext fun y b => by
      constructor
      · rintro ⟨_, h, hH⟩; exact h ▸ hH
      · intro hH; exact ⟨_, rfl, hH⟩
  rw [foldRel, this]

/-- The fold equation `α X = F(X) H` of `foldRel`, at the tree `α s`. -/
theorem foldRel_alpha {F : PF Obj true} {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) (s : F.El (Obj.fix F).El)
    (w : B.El) : foldRel H (F.alpha s) w ↔ ∃ y, F.mapDen (foldRel H) s y ∧ H (F.toEl y) w := by
  have e := congrFun (congrFun (hyloStep_mu F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => H (F.toEl y) b))
    (F.alpha s)) w
  rw [← foldRel_iff] at e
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
  Core.Rel.comp (Core.Rel.recip (Core.Rel.graph keyN)) (Core.Rel.comp (Core.Rel.corefl (Nat.le s))
    (Core.Rel.comp (Core.Rel.corefl (GT.gt N)) (Core.Rel.comp (Core.Rel.graph T) (foldRel H))))

/-- The pointwise form of `foldFrom`. -/
theorem foldFrom_iff {F : PF Obj true} {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) (T : Nat → (Obj.fix F).El)
    (N s : Nat) (key : (Obj.atom .i64).El) (w : B.El) :
    foldFrom H T N s key w ↔ ∃ k, s ≤ k ∧ k < N ∧ key = keyN k ∧ foldRel H (T k) w := by
  constructor
  · rintro ⟨k, hk, k', ⟨rfl, hs⟩, k'', ⟨rfl, hN⟩, t, rfl, hf⟩
    exact ⟨k, hs, hN, hk, hf⟩
  · rintro ⟨k, hs, hN, hk, hf⟩
    exact ⟨k, hk, k, ⟨rfl, hs⟩, k, ⟨rfl, hN⟩, T k, rfl, hf⟩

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
  simp only [cataStepDen, foldFrom_iff]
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
    funext fun _ => funext fun _ => propext ⟨fun h => by
      obtain ⟨_, h1, h2, _⟩ := (foldFrom_iff ..).1 h
      omega, False.elim⟩
  rw [hs, z, h0] at this
  rw [this]
  funext key w
  rw [foldFrom_iff]
  exact propext ⟨fun ⟨k, _, h2, h3, h4⟩ => ⟨k, h2, h3, h4⟩, fun ⟨k, h2, h3, h4⟩ => ⟨k, Nat.zero_le _, h2, h3, h4⟩⟩

-- 11d

/-- **The program's `hylo` of the cata shape is `foldRel`** (FIXF-11d): `⟦hylo(α° ≫ F(X) ≫ h)⟧ = foldRel (h ∘ toEl)`, the
body read by `Tm.cataBody_den` and the `mu` of `Tm.cataUP_den`. -/
theorem hylo_den_foldRel {F : PF Obj true} {B : Obj} {h : Tm (F.app fun _ => B) B} {j : Nat} {what : String}
    (hj : h.fv.contains j = false) (ρ : Val) :
    (Tm.hylo j what (.comp (.comp (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl))
      (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h)).den ρ =
    foldRel (F := F) (fun y b => h.den ρ y b) := by
  show Core.Rel.mu (fun Y => _) = _
  simp only [Tm.cataBody_den hj ρ]
  rw [foldRel_iff]

/-- A table with no rows represents `⊥`: the empty start table of the cata run (`emptyI`) holds no pair. -/
theorem rep_empty {k v : Obj} (T : Tab k v) (h : T.n = 0) : Rep.rep T = fun _ _ => False := by
  funext x y
  refine propext ⟨fun ⟨i, _⟩ => ?_, False.elim⟩
  have := i.2
  simp [h] at this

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

/-- **What `levelTrees_exists` and `cataRel_levels_fold` need of `L`, from the `levels_wf` hypotheses**: level 0 starts at row
0; each level has bounds `a + c = a' ≤ T`; the payload rows are in range; the `j`-th child of node `a + q` (`j` below its
arity `F.Sh.2` of the payload row `i`) is the row `so (a + q) + j` of level `l + 1`'s block (`levels_children_keys`; the arity
of the sorted node is read from `L.m`, `levels_arity`). -/
theorem Tab.levels_trees_data {F : PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : PF.Cols false F m} {L : Levels} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hL : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    L.start 0 = 0 ∧
    (∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat) ∧
    (∀ q < L.T.toNat, L.ri q < m.toNat) ∧
    (∀ l (a c a' : USize), L.bounds l = .ok (a, c, a') → ∀ q < c.toNat, ∀ i : Fin m.toNat, L.ri (a.toNat + q) = i.1 →
      ∀ j < F.Sh.2 (PF.row S i), ∃ a2 c2 a2' : USize, L.bounds (l + 1) = .ok (a2, c2, a2') ∧ a2.toNat = a'.toNat ∧
        L.so (a.toNat + q) + j < c2.toNat) := by
  have hxf := levels_forest hSN hEN hxs hm63 hwf
  have hxl := levels_xs_lt hSN hEN hxs hm63 hwf hs
  have har := levels_arity hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨g, Fs, hg, hT, hlev', hmono, hnl, hfw, hFs, hcov, hrow⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨g2, Fs2, hg2, hnl2, hkeys⟩ := Tab.levels_children_keys hSN hEN hxs hn63 hm63 hwf hs hL
  have hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧
      a'.toNat ≤ L.T.toNat := by
    intro l hl
    rw [hnl] at hl
    obtain ⟨a, c, a', hb, ha, ha', hc⟩ := Levels.bounds_eq hT hnl hfw hmono hFs l hl
    have h1 := (hFs l hl).1
    have h2 : Fs[l] ≤ (Fs ++ [xs.length]).getD (l + 1) 0 ∧ (Fs ++ [xs.length]).getD (l + 1) 0 ≤ xs.length := by
      by_cases h' : l + 1 < Fs.length
      · have e : (Fs ++ [xs.length]).getD (l + 1) 0 = Fs[l + 1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h', List.getElem?_eq_getElem h']
        rw [e]
        have h3 := (hFs (l + 1) h').1
        refine ⟨Nat.not_lt.1 fun hlt => ?_, by omega⟩
        have := hmono _ _ (Nat.le_of_lt hlt) (hFs l hl).1
        have e1 := (hFs (l + 1) h').2.1
        have e2 := (hFs l hl).2.1
        omega
      · have e : (Fs ++ [xs.length]).getD (l + 1) 0 = xs.length := by
          simp [List.getD_eq_getElem?_getD, show l + 1 = Fs.length by omega]
        omega
    exact ⟨a, c, a', hb, by omega, by omega⟩
  refine ⟨?_, hlev, fun q hq => ?_, fun l a c a' hb q hq i hi j hj => ?_⟩
  · by_cases hn0 : L.nlev = 0
    · obtain ⟨e, he⟩ := Levels.bounds_err (L := L) (l := 0) (by omega)
      have : xs.length = 0 := Decidable.byContradiction fun hne => by
        have := hcov 0 (by omega)
        omega
      simp only [Levels.start, he]
      omega
    · have h0l : 0 < Fs.length := by omega
      obtain ⟨a, c, a', hb, ha, -⟩ := Levels.bounds_eq hT hnl hfw hmono hFs 0 h0l
      rw [Levels.start_eq hb, ha]
      refine Decidable.byContradiction fun hne => ?_
      have h1 := (hFs 0 h0l).1
      have h2 := (hFs 0 h0l).2.1
      have h3 := (hFs 0 h0l).2.2 0 (by omega)
      have h4 := hmono 0 Fs[0] (Nat.zero_le _) h1
      omega
  · obtain ⟨i, hi, -⟩ := har q hq
    show ((raw .i64 L.T L.row)[q]?.getD 0).toNat < _
    rw [hi]
    exact i.2
  · obtain ⟨hl, -, -⟩ := Levels.bounds_ok hb
    have hlF : l < Fs2.length := by omega
    obtain ⟨a0, c0, a0', hb0, ha0, hc0, ha0', hall⟩ := hkeys l hlF
    rw [hb] at hb0
    obtain ⟨rfl, rfl, rfl⟩ : a = a0 ∧ c = c0 ∧ a' = a0' := by simpa using hb0
    have hq' : q < (levelOf xs l).length := by omega
    have hlF' : l < Fs.length := by omega
    obtain ⟨-, hB2, -, -⟩ := levels_block_children hxf hlev' hmono hcov hFs hlF'
    obtain ⟨a1, c1, a1', hb1, ha1, -⟩ := Levels.bounds_eq hT hnl hfw hmono hFs l hlF'
    rw [hb] at hb1
    obtain ⟨rfl, -, -⟩ : a = a1 ∧ c = c1 ∧ a' = a1' := by simpa using hb1
    have hg : g.getD (a.toNat + q) 0 = (levelOf xs l).getD q 0 := by rw [ha1]; exact (hB2 q hq').2.2
    obtain ⟨hbd, hbT⟩ := Levels.bounds_add hlev hb
    have hqT : a.toNat + q < L.T.toNat := by omega
    obtain ⟨i', hi', hm', h63⟩ := har (a.toNat + q) hqT
    obtain rfl : i' = i := Fin.ext (hi'.symm.trans hi)
    obtain ⟨-, -, hm2, -⟩ := hrow (a.toNat + q) (by omega)
    rw [hg, hm'] at hm2
    have hj' : j < (xs.getD ((levelOf xs l).getD q 0) (0, 0)).2 := by
      have := congrArg UInt64.toNat hm2
      simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at this
      omega
    obtain ⟨a2, c2, a2', hb2, ha2, hs2, -⟩ := (hall q hq' j hj').2
    exact ⟨a2, c2, a2', hb2, ha2, hs2⟩

/-- With a nonempty last start (`T > 0`) and level 0 at row 0, some row lies in a block. -/
theorem Levels.exists_blk {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (h0 : L.start 0 = 0) (hT : 0 < L.T.toNat) : ∃ k, L.InBlk k := by
  have key : ∀ l ≤ L.nlev, L.start l = 0 ∨ ∃ k, L.InBlk k := by
    intro l
    induction l with
    | zero => intro _; exact Or.inl h0
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | h
      · obtain ⟨a, c, a', hb, hbd, -⟩ := hlev n (by omega)
        rw [Levels.start_eq hb] at h
        rw [Levels.start_succ hlev hb]
        by_cases hc : c.toNat = 0
        · exact Or.inl (by omega)
        · exact Or.inr ⟨0, n, a, c, a', hb, 0, by omega, by omega⟩
      · exact Or.inr h
  rcases key L.nlev (Nat.le_refl _) with h | h
  · obtain ⟨e, he⟩ := Levels.bounds_err (L := L) (l := L.nlev) (Nat.le_refl _)
    simp only [Levels.start, he] at h
    omega
  · exact h

/-- No node (`T = 0`): no round writes a pair. -/
theorem cataRel_empty {F : PF Obj true} {m : USize} {B : Obj} {S : PF.Cols false F m} {L : Levels}
    {H : Core.Rel (F.app fun _ => B).El B.El}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hT : L.T.toNat = 0) : cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) = fun _ _ => False := by
  have : ∀ n ≤ L.nlev, ∀ X, cataRel (levelStepDen S L H) n X = X := by
    intro n
    induction n with
    | zero => intro _ X; rfl
    | succ n ih =>
      intro hn X
      simp only [cataRel]
      rw [ih (by omega)]
      obtain ⟨a, c, a', hb, hbd, hT'⟩ := hlev n (by omega)
      simp only [levelStepDen, hb]
      funext k w
      exact propext ⟨fun h => h.elim id fun ⟨q, hq, _⟩ => absurd hq (by omega), Or.inl⟩
  exact this _ (Nat.le_refl _) _

/-- **The level-by-level fold on the trees the cell's levels describe**, from the `levels_wf` hypotheses alone: for every tree
map `T` of the levels (`LevelTrees`; one exists when `T > 0`, and `treeAt` is it), `L.nlev` rounds from the empty start are the
fold `foldRel H` on the tree `T k` of every sorted node `k < L.T`, keyed `keyN k`; with no node they are empty. -/
theorem Tab.cataRel_levels_trees {F : PF Obj true} {n m : USize} {B : Obj} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : PF.Cols false F m} {L : Levels} {H : Core.Rel (F.app fun _ => B).El B.El} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hL : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    (∀ T : Nat → (Obj.fix F).El, LevelTrees S L T →
      cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) = fun key w => ∃ k < L.T.toNat, key = keyN k ∧ foldRel H (T k) w) ∧
    (0 < L.T.toNat → ∃ T : Nat → (Obj.fix F).El, LevelTrees S L T) ∧
    (L.T.toNat = 0 → cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) = fun _ _ => False) := by
  obtain ⟨h0, hlev, hri, hch⟩ := Tab.levels_trees_data hSN hEN hxs hn63 hm63 hwf hs hL
  refine ⟨fun T hT => cataRel_levels_fold hT hlev hri h0, fun hpos => ?_, fun hT => cataRel_empty hlev hT⟩
  obtain ⟨k, hk⟩ := Levels.exists_blk hlev h0 hpos
  have hne : Nonempty (Obj.fix F).El :=
    ⟨⟨treeRows S L L.T.toNat k, treeRows_ok hlev hri hch _ k hk (by have := hk.lt hlev; omega)⟩⟩
  exact levelTrees_exists hlev hri hch hne

/-! ## Uniqueness of the tree map (FIXF-11e) -/

/-- With level 0 at row 0 the blocks cover every sorted row below `T`. -/
theorem Levels.cover {L : Levels}
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (h0 : L.start 0 = 0) {k : Nat} (hk : k < L.T.toNat) : L.InBlk k := by
  have key : ∀ n ≤ L.nlev, ∀ k < L.start n, L.InBlk k := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro hn k hk
      obtain ⟨a, c, a', hb, hbd, -⟩ := hlev n (by omega)
      rw [Levels.start_succ hlev hb] at hk
      by_cases hka : k < a.toNat
      · exact ih (by omega) k (by rw [Levels.start_eq hb]; exact hka)
      · exact ⟨n, a, c, a', hb, k - a.toNat, by omega, by omega⟩
  obtain ⟨e, he⟩ := Levels.bounds_err (L := L) (l := L.nlev) (Nat.le_refl _)
  have hs : L.start L.nlev = L.T.toNat := by simp [Levels.start, he]
  exact key L.nlev (Nat.le_refl _) k (by omega)

/-- **The tree map of the levels is unique**: two `LevelTrees` agree on every sorted row (a node's tree is `α` of its row and
its children's trees, and the children lie later in the block order, so downward induction on `T - k`). -/
theorem LevelTrees.unique {F : PF Obj true} {m : USize} {S : PF.Cols false F m} {L : Levels} {T T' : Nat → (Obj.fix F).El}
    (hT : LevelTrees S L T) (hT' : LevelTrees S L T')
    (hlev : ∀ l < L.nlev, ∃ a c a' : USize, L.bounds l = .ok (a, c, a') ∧ a.toNat + c.toNat = a'.toNat ∧ a'.toNat ≤ L.T.toNat)
    (hri : ∀ q < L.T.toNat, L.ri q < m.toNat) (h0 : L.start 0 = 0) :
    ∀ k < L.T.toNat, T k = T' k := by
  have key : ∀ N k, L.T.toNat - k ≤ N → k < L.T.toNat → T k = T' k := by
    intro N
    induction N with
    | zero => intro k h1 h2; omega
    | succ N ih =>
      intro k h1 h2
      obtain ⟨l, a, c, a', hb, q, hq, rfl⟩ := Levels.cover hlev h0 h2
      obtain ⟨hbd, -⟩ := Levels.bounds_add hlev hb
      obtain ⟨hch, hTq⟩ := hT l a c a' hb q hq ⟨L.ri (a.toNat + q), hri _ h2⟩ rfl
      obtain ⟨-, hTq'⟩ := hT' l a c a' hb q hq ⟨L.ri (a.toNat + q), hri _ h2⟩ rfl
      obtain ⟨ts, hts, hts'⟩ := exists_children (F.Sh.2 (PF.row S ⟨L.ri (a.toNat + q), hri _ h2⟩))
        fun j => T (a'.toNat + L.so (a.toNat + q) + j)
      rw [hTq ts hts hts', hTq' ts hts fun j hj => (hts' j hj).trans (ih _ (by have := hch j (by omega); omega)
        (hch j (by omega)))]
  exact fun k hk => key _ k (Nat.le_refl _) hk

/-! ## The level trees are the cell slices (FIXF-11h) -/

/-- The cells of a `fix F` side that passes `treeCheck`: bounds, and each cell one tree in `rowSlice` form. -/
theorem cells_treeOK {F : PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m}
    {SN EN : Nat → Nat} (hSN : SN = cellWord lo) (hEN : EN = cellWord up) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True) :
    (∀ i < n.toNat, EN i ≤ (PF.rowsImpl S).size ∨ EN i = SN i) ∧
    ∀ i < n.toNat, TreeOK F.Sh.2 (rowSlice (PF.rowsImpl S).toList (SN i) (EN i - SN i)) := by
  have hb := cell_bounds hSN hEN hm63 hwf
  have hE : ∀ i, EN i < 2 ^ 63 := fun i => by have := hb i; omega
  have hbd := hwf.2.2.1
  have hse : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64 := by
    intro i hi
    subst hSN hEN
    have : 0 ≤ (lo.get ⟨i, hi⟩).toInt ∧ (lo.get ⟨i, hi⟩).toInt ≤ (up.get ⟨i, hi⟩).toInt ∧
        (up.get ⟨i, hi⟩).toInt ≤ (m.toNat : Int) := hbd ⟨i, hi⟩ trivial
    exact ⟨cellWord_hse lo hi (by omega), cellWord_hse up hi (by omega)⟩
  have hsz : (PF.rowsImpl S).size = m.toNat := by rw [PF.rowsImpl_eq]; exact Array.size_ofFn
  refine ⟨fun i hi => by have := (hb i).2.2; omega, fun i hi => ?_⟩
  have := hwf.2.2.2.2.1 ⟨i, hi⟩ trivial
  rw [sliceRows_eq, cellLo_eq lo hi (hb i).2.1 (hse i hi).1, cellLo_eq up hi (hE i) (hse i hi).2] at this
  rw [PF.rowsImpl_eq]; exact this

/-- The first block of `L` is level `0` from row `0`, and sorted node `q` of it is entry `q` of `levelOf xs 0` under `g`. -/
def Lvl0 (L : Levels) (xs : List (Nat × Nat)) (g : List Nat) : Prop :=
  ∀ a c a' : USize, L.bounds 0 = .ok (a, c, a') →
    a.toNat = 0 ∧ c.toNat = (levelOf xs 0).length ∧ ∀ q < c.toNat, g.getD q 0 = (levelOf xs 0).getD q 0

section Slice
variable {F : PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {S : PF.Cols false F m} {L : Levels}
  {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
  (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
  (hxs : xs = cellForest F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
  (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
  (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
  (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
  (hL : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L)
include hSN hEN hxs hn63 hm63 hwf hs hL

/-- **Sorted node `k` is forest node `g k`** (one `g` from `levels_wf`, read g-free off the blocks): `g k` is in range, its
payload row is `L.ri k`, its depth is the level of `k`, and the `j`-th child key `a' + so + j` of a node (`j` below its
arity) is the forest node `(kids (g k))[j]` (`levels_block_children` + `kids_getElem?`). -/
theorem Tab.levels_node_facts : ∃ g : List Nat, (∀ k < L.T.toNat, g.getD k 0 < xs.length) ∧
    (∀ v < xs.length, ∃ k < L.T.toNat, g.getD k 0 = v) ∧
    (∀ k < L.T.toNat, L.ri k = cellRow n.toNat SN (fun i => EN i - SN i) (g.getD k 0)) ∧
    (∀ k < L.T.toNat, (xs.getD (g.getD k 0) (0, 0)).1 = L.lvl k) ∧
    (∀ l (a c a' : USize), L.bounds l = .ok (a, c, a') → ∀ q < c.toNat, ∀ j < (xs.getD (g.getD (a.toNat + q) 0) (0, 0)).2,
      a'.toNat + L.so (a.toNat + q) + j < L.T.toNat ∧
      (kids xs (g.getD (a.toNat + q) 0))[j]? = some (g.getD (a'.toNat + L.so (a.toNat + q) + j) 0)) ∧ Lvl0 L xs g := by
  have hxf := levels_forest hSN hEN hxs hm63 hwf
  have hxl := levels_xs_lt hSN hEN hxs hm63 hwf hs
  obtain ⟨hbc, -⟩ := cells_treeOK hSN hEN hm63 hwf
  have hsz : (PF.rowsImpl S).size = m.toNat := by rw [PF.rowsImpl_eq]; exact Array.size_ofFn
  obtain ⟨h0, hlev, hri, -⟩ := Tab.levels_trees_data hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨g, Fs, hg, hT, hlev', hmono, hnl, hfw, hFs, hcov, hrow⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs hL
  have hxlen : xs.length = ((List.range n.toNat).map fun i => EN i - SN i).sum := by
    rw [hxs, cellForest_length _ _ _ _ _ _ hbc, cellNodes_length]
  have hget : ∀ l, l < Fs.length → (Fs ++ [xs.length]).getD (l + 1) 0 = Fs.getD (l + 1) xs.length := by
    intro l' h'
    by_cases h2 : l' + 1 < Fs.length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]; rfl
    · simp [List.getD_eq_getElem?_getD, show l' + 1 = Fs.length by omega]
  have hnode : ∀ l (a c a' : USize), L.bounds l = .ok (a, c, a') → ∃ hlF : l < Fs.length, a.toNat = Fs[l] ∧
      a'.toNat = Fs[l] + (levelOf xs l).length ∧ c.toNat = (levelOf xs l).length ∧
      ∀ q < c.toNat, g.getD (a.toNat + q) 0 = (levelOf xs l).getD q 0 ∧
        (xs.getD (g.getD (a.toNat + q) 0) (0, 0)).1 = l := by
    intro l a c a' hb
    obtain ⟨hl, -, -⟩ := Levels.bounds_ok hb
    have hlF : l < Fs.length := by omega
    obtain ⟨hB1, hB2, -, -⟩ := levels_block_children hxf hlev' hmono hcov hFs hlF
    obtain ⟨a1, c1, a1', hb1, ha1, ha1', hc1⟩ := Levels.bounds_eq hT hnl hfw hmono hFs l hlF
    rw [hb] at hb1
    obtain ⟨rfl, rfl, rfl⟩ : a = a1 ∧ c = c1 ∧ a' = a1' := by simpa using hb1
    have hF1 : a'.toNat = Fs[l] + (levelOf xs l).length := by rw [ha1', hget l hlF]; exact hB1
    have hc' : c.toNat = (levelOf xs l).length := by rw [hc1, hget l hlF, hB1]; omega
    refine ⟨hlF, ha1, hF1, hc', fun q hq => ?_⟩
    have := hB2 q (by omega)
    rw [ha1]
    exact ⟨this.2.2, this.2.1⟩
  have hgl : ∀ k < L.T.toNat, g.getD k 0 < xs.length := by
    intro k hk
    have hk' : k < g.length := by have := hg.length_eq; simp at this; omega
    have := hg.mem_iff.1 (List.getElem_mem hk')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    simpa using this
  have hsur : ∀ v < xs.length, ∃ k < L.T.toNat, g.getD k 0 = v := by
    intro v hv
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem (hg.mem_iff.2 (List.mem_range.2 hv))
    have hl := hg.length_eq
    simp only [List.length_range] at hl
    refine ⟨k, by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simpa using hkv
  have h00 : Lvl0 L xs g := by
    intro a c a' hb
    obtain ⟨hlF, ha, -, hc, hq'⟩ := hnode 0 a c a' hb
    obtain ⟨hF1, hF2, hF3⟩ := hFs 0 hlF
    have h0le := hmono 0 Fs[0] (Nat.zero_le _) hF1
    have ha0 : a.toNat = 0 := by
      rw [ha]
      refine Nat.eq_zero_of_not_pos fun hp => hF3 0 hp ?_
      omega
    refine ⟨ha0, hc, fun q hq => ?_⟩
    have := (hq' q hq).1
    rwa [ha0, Nat.zero_add] at this
  refine ⟨g, hgl, hsur, fun k hk => ?_, fun k hk => ?_, fun l a c a' hb q hq j hj => ?_, h00⟩
  · obtain ⟨-, hr, -⟩ := hrow k (by omega)
    obtain ⟨i, u, hi, hu, -, hP⟩ := cellRow_spec n.toNat SN (fun i => EN i - SN i) (v := g.getD k 0) (by rw [← hxlen]; exact hgl k hk)
    have hlt : cellRow n.toNat SN (fun i => EN i - SN i) (g.getD k 0) < 2 ^ 63 := by
      have := hbc i hi; omega
    have hr' : (raw .i64 L.T L.row)[k]?.getD 0 = (cellRow n.toNat SN (fun i => EN i - SN i) (g.getD k 0)).toUInt64 := hr
    show ((raw .i64 L.T L.row)[k]?.getD 0).toNat = _
    rw [hr']
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · obtain ⟨l, a, c, a', hb, q, hq, rfl⟩ := Levels.cover hlev h0 hk
    obtain ⟨hlF, ha, ha', hc, hq'⟩ := hnode l a c a' hb
    rw [Levels.lvl_eq hlev hb hq]
    exact (hq' q hq).2
  · obtain ⟨hlF, ha, ha', hc, hq'⟩ := hnode l a c a' hb
    obtain ⟨hgv, hdep⟩ := hq' q hq
    have hq1 : q < (levelOf xs l).length := by omega
    obtain ⟨hB1, hB2, hB3, hB4⟩ := levels_block_children hxf hlev' hmono hcov hFs hlF
    rw [hgv] at hj ⊢
    obtain ⟨i, hi, hpar⟩ := hB4 q hq1 j hj
    obtain ⟨-, -, -, hj1, -, hsv⟩ := hrow (Fs[l] + q) (hB2 q hq1).1
    have e : (xs.getD (g.getD (Fs[l] + q) 0) (0, 0)).1 = l := (hB2 q hq1).2.1
    simp only [e, Nat.add_sub_cancel_left] at hsv
    have hSj : ((List.range q).map fun p => (xs.getD (g.getD (Fs[l] + p) 0) (0, 0)).2).sum + j <
        (levelOf xs (l + 1)).length := (List.getElem?_eq_some_iff.1 hi).1
    have hlen : (levelOf xs (l + 1)).length ≤ xs.length := by
      simp only [levelOf]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    have hsn : L.so (a.toNat + q) = ((List.range q).map fun p => (xs.getD (g.getD (Fs[l] + p) 0) (0, 0)).2).sum := by
      rw [ha]
      show ((raw .i64 L.T L.s)[Fs[l] + q]?.getD 0).toNat = _
      rw [hsv]
      have : UInt64.size = 2 ^ 64 := rfl
      exact UInt64.toNat_ofNat_of_lt' (by omega)
    have hmem : i ∈ levelOf xs (l + 1) := List.mem_of_getElem? hi
    rw [hlev' (l + 1), List.mem_map] at hmem
    obtain ⟨q', hq', hqi⟩ := hmem
    have hl1 : l + 1 < Fs.length := by
      have := hcov q' (List.mem_range.1 (List.mem_filter.1 hq').1)
      have h3 := (beq_iff_eq.1 (List.mem_filter.1 hq').2)
      omega
    obtain ⟨a2, c2, a2', hb2⟩ : ∃ a2 c2 a2' : USize, L.bounds (l + 1) = .ok (a2, c2, a2') := by
      obtain ⟨a2, c2, a2', hb2, -⟩ := Levels.bounds_eq hT hnl hfw hmono hFs (l + 1) hl1
      exact ⟨a2, c2, a2', hb2⟩
    obtain ⟨hl1', ha2', hF2, hc2', hq2⟩ := hnode (l + 1) a2 c2 a2' hb2
    obtain ⟨hbd2, hbT2⟩ := Levels.bounds_add hlev hb2
    have hFg : Fs.getD (l + 1) xs.length = Fs[l + 1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1]
    have ha2a : a2.toNat = a'.toNat := by rw [ha2', ha', ← hB1, hFg]
    have hkey : a'.toNat + L.so (a.toNat + q) + j = a2.toNat + (((List.range q).map fun p =>
        (xs.getD (g.getD (Fs[l] + p) 0) (0, 0)).2).sum + j) := by rw [hsn, ha2a]; omega
    refine ⟨by rw [hkey]; omega, ?_⟩
    have hgi : (levelOf xs (l + 1)).getD (((List.range q).map fun p => (xs.getD (g.getD (Fs[l] + p) 0) (0, 0)).2).sum + j) 0
        = i := by rw [List.getD_eq_getElem?_getD, hi]; rfl
    rw [hkey, (hq2 _ (by omega)).1, hgi]
    have hp : (levelOf xs l)[q]? = some ((levelOf xs l).getD q 0) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq1]
    have hdp : dp xs ((levelOf xs l).getD q 0) = l := by have := hdep; rw [hgv] at this; exact this
    rw [kids_getElem? hxf (by rw [hdp]; exact hp) hj, hdp, take_sum_range _ _ q (by omega)]
    rw [show ((List.range q).map fun p => (xs.getD ((levelOf xs l).getD p 0) (0, 0)).2).sum =
      ((List.range q).map fun p => (xs.getD (g.getD (Fs[l] + p) 0) (0, 0)).2).sum from
      congrArg List.sum (List.map_congr_left fun p hp' => by rw [(hB2 p (by have := List.mem_range.1 hp'; omega)).2.2])]
    exact hi

/-- **The level trees are the cell slices** (`LevelTrees.unique` + the `TreeOK` slices of `forest_slices`): every tree map `T`
of the levels sends sorted node `k` to the preorder slice at its payload row `L.ri k` of the forest node `v` it is, `v` of
depth `L.lvl k`, and the slice has the depth-run extent `size xs v`. The node `v = g k` is read off one `g` that hits every forest node
(FIXF-11j: so a caller can ask for the `k` of a given `v`). -/
theorem Tab.levels_slice_trees (T : Nat → (Obj.fix F).El) (hT : LevelTrees S L T) :
    ∃ g : List Nat, (∀ v < xs.length, ∃ k < L.T.toNat, g.getD k 0 = v) ∧ Lvl0 L xs g ∧
    ∀ k < L.T.toNat, g.getD k 0 < xs.length ∧ L.ri k = cellRow n.toNat SN (fun i => EN i - SN i) (g.getD k 0) ∧
      (T k).1 = rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs (g.getD k 0)) ∧
      (xs.getD (g.getD k 0) (0, 0)).1 = L.lvl k := by
  obtain ⟨g, hgl, hsur, hgr, hgd, hgc, h00⟩ := Tab.levels_node_facts hSN hEN hxs hn63 hm63 hwf hs hL
  have hxf := levels_forest hSN hEN hxs hm63 hwf
  obtain ⟨hb, ht⟩ := cells_treeOK hSN hEN hm63 hwf
  have hfs := forest_slices F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN hxs hxf hb ht
  obtain ⟨h0, hlev, hri, -⟩ := Tab.levels_trees_data hSN hEN hxs hn63 hm63 hwf hs hL
  have hG : ∀ (i : Nat) (hi : i < m.toNat), (PF.rowsImpl S).toList[i]? = some (PF.row S ⟨i, hi⟩) := by
    intro i hi; rw [PF.rowsImpl_eq]; simp [hi]
  have hokk : ∀ k < L.T.toNat, TreeOK F.Sh.2 (rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs (g.getD k 0))) := by
    intro k hk
    obtain ⟨r, -, -, hok, -⟩ := hfs (g.getD k 0) (hgl k hk)
    rw [hgr k hk]; exact hok
  obtain ⟨T', hT'v⟩ : ∃ T' : Nat → (Obj.fix F).El, ∀ k < L.T.toNat,
      (T' k).1 = rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs (g.getD k 0)) :=
    ⟨fun k => if h : k < L.T.toNat then ⟨_, hokk k h⟩ else T 0, fun k hk => by simp [dif_pos hk]⟩
  have hT' : LevelTrees S L T' := by
    intro l a c a' hb' q hq i hi
    obtain ⟨hbd, hbT⟩ := Levels.bounds_add hlev hb'
    have hk : a.toNat + q < L.T.toNat := by omega
    obtain ⟨r, hr, hkl, -, hsl⟩ := hfs (g.getD (a.toNat + q) 0) (hgl _ hk)
    rw [← hgr _ hk, hi, hG i.1 i.2] at hr
    have hrr : PF.row S i = r := Option.some.inj hr
    have hari : F.Sh.2 (PF.row S i) = (xs.getD (g.getD (a.toNat + q) 0) (0, 0)).2 := by
      rw [hrr, ← hkl]; exact (kids_length hxf (hgl _ hk)).symm.symm ▸ (kids_length hxf (hgl _ hk))
    refine ⟨fun j hj => (hgc l a c a' hb' q hq j (hari ▸ hj)).1, fun ts hts hts' => ?_⟩
    apply Subtype.ext
    show _ = (F.split (F.join (PF.row S i) ts hts)).1 :: ((F.split (F.join (PF.row S i) ts hts)).2.map (·.1)).flatten
    rw [F.split_join, hT'v _ hk, hgr _ hk, hsl, hrr]
    refine congrArg _ (congrArg _ ?_)
    symm
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, hts, hrr]; exact hkl.symm
    · intro j h1 h2
      have hj : j < F.Sh.2 (PF.row S i) := by simpa [hts] using h1
      obtain ⟨hlt, hkid⟩ := hgc l a c a' hb' q hq j (hari ▸ hj)
      have e : (kids xs (g.getD (a.toNat + q) 0))[j]'(by simpa using h2) = g.getD (a'.toNat + L.so (a.toNat + q) + j) 0 := by
        have := hkid
        rw [List.getElem?_eq_getElem (by simpa using h2)] at this
        exact Option.some.inj this
      simp only [List.getElem_map]
      rw [hts' j (by simpa using h1), hT'v _ hlt, hgr _ hlt, e]
  refine ⟨g, hsur, h00, fun k hk => ⟨hgl k hk, hgr k hk, ?_, ?_⟩⟩
  · rw [LevelTrees.unique hT hT' hlev hri h0 k hk, hT'v k hk]
  · rw [← hgd k hk]

/-- **The level-by-level fold is `foldRel H` of the cell slice** (FIXF-11i; `cataRel_levels_fold` + `levels_slice_trees`): for every
sorted node `k < T`, the forest node `v = g k` it is (`g` hits every forest node, FIXF-11j) has depth `L.lvl k` and the preorder slice
at its payload row `L.ri k` of length `size xs v`, which is a `TreeOK` tree, and the `L.nlev` rounds relate `keyN k` to `w` exactly
when `foldRel H` of that slice does. No `T` in the statement. -/
theorem Tab.cataRel_levels_cells {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) :
    ∃ g : List Nat, (∀ v < xs.length, ∃ k < L.T.toNat, g.getD k 0 = v) ∧ Lvl0 L xs g ∧
    ∀ k < L.T.toNat, g.getD k 0 < xs.length ∧ L.ri k = cellRow n.toNat SN (fun i => EN i - SN i) (g.getD k 0) ∧
      (xs.getD (g.getD k 0) (0, 0)).1 = L.lvl k ∧
      ∃ hok : TreeOK F.Sh.2 (rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs (g.getD k 0))),
        ∀ w, cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN k) w ↔
          foldRel H ⟨rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs (g.getD k 0)), hok⟩ w := by
  obtain ⟨h0, hlev, hri, hch⟩ := Tab.levels_trees_data hSN hEN hxs hn63 hm63 hwf hs hL
  have hN : L.T.toNat < 2 ^ 64 := by
    have := L.T.toNat_lt_size
    have hU : USize.size ≤ 2 ^ 64 := by rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]
    omega
  by_cases hT0 : L.T.toNat = 0
  · obtain ⟨g, -, hsur, -, -, -, h00⟩ := Tab.levels_node_facts hSN hEN hxs hn63 hm63 hwf hs hL
    exact ⟨g, hsur, h00, fun k hk => absurd hk (by omega)⟩
  obtain ⟨T, hT⟩ := (Tab.cataRel_levels_trees (H := H) hSN hEN hxs hn63 hm63 hwf hs hL).2.1 (by omega)
  obtain ⟨g, hsur, h00, hg⟩ := Tab.levels_slice_trees hSN hEN hxs hn63 hm63 hwf hs hL T hT
  refine ⟨g, hsur, h00, fun k hk => ?_⟩
  obtain ⟨hv, hr, he, hd⟩ := hg k hk
  refine ⟨hv, hr, hd, ?_⟩
  generalize g.getD k 0 = v at he ⊢
  have hok : TreeOK F.Sh.2 (rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs v)) := he ▸ (T k).2
  refine ⟨hok, fun w => ?_⟩
  have hTk : T k = ⟨rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs v), hok⟩ := Subtype.ext he
  rw [cataRel_levels_fold hT hlev hri h0]
  refine ⟨fun ⟨k', hk', hkk, hf⟩ => ?_, fun hf => ⟨k, hk, rfl, hTk ▸ hf⟩⟩
  rw [← keyN_inj (by omega) (by omega) hkk, hTk] at hf
  exact hf

/-- **The level fold on a cell's root is the fold of the cell** (FIXF-11j): for every nonempty cell `i` there is a sorted node `k` of
level `0` whose payload row is `SN i`, whose forest node `v` has `size xs v = EN i - SN i` (`cell_root`), and the level rounds
relate `keyN k` to `w` exactly when `foldRel H` of the cell's `TreeOK` slice does. -/
theorem Tab.cataRel_cells {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) :
    ∀ i < n.toNat, SN i < EN i → ∃ k < L.T.toNat, L.lvl k = 0 ∧ L.ri k = SN i ∧
      (∃ v < xs.length, L.ri k = cellRow n.toNat SN (fun i => EN i - SN i) v ∧ size xs v = EN i - SN i) ∧
      ∃ hok : TreeOK F.Sh.2 (rowSlice (PF.rowsImpl S).toList (SN i) (EN i - SN i)),
        ∀ w, cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN k) w ↔
          foldRel H ⟨rowSlice (PF.rowsImpl S).toList (SN i) (EN i - SN i), hok⟩ w := by
  intro i hi hu
  obtain ⟨g, hsur, -, hg⟩ := Tab.cataRel_levels_cells hSN hEN hxs hn63 hm63 hwf hs hL H
  obtain ⟨hb, ht⟩ := cells_treeOK hSN hEN hm63 hwf
  have hxf := levels_forest hSN hEN hxs hm63 hwf
  obtain ⟨v, hv, -, hcr, hdp, hsz⟩ := cell_root F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
    n.toNat SN EN hxs hxf hb ht hi hu
  obtain ⟨k, hk, hkv⟩ := hsur v hv
  obtain ⟨hgl, hr, hd, hok, hiff⟩ := hg k hk
  rw [hkv] at hr hd
  have e1 : L.ri k = SN i := hr.trans hcr
  have e2 : size xs (g.getD k 0) = EN i - SN i := by rw [hkv]; exact hsz
  have e3 : rowSlice (PF.rowsImpl S).toList (L.ri k) (size xs (g.getD k 0)) =
      rowSlice (PF.rowsImpl S).toList (SN i) (EN i - SN i) := by rw [e2, e1]
  refine ⟨k, hk, ?_, e1, ⟨v, hv, hr, hsz⟩, (by rw [← e3]; exact hok), fun w => (hiff w).trans ?_⟩
  · have : dp xs v = 0 := hdp
    exact hd.symm.trans this
  · exact Iff.of_eq (congrArg (fun x => foldRel H x w) (Subtype.ext e3))

/-- **The level fold on sorted node `i` is the fold of cell `i`** (FIXF-10d, the join of `rootOf`): when level 0 has `n` nodes
(`c0 = n`), every cell is nonempty (`levelOf_zero_cells`: level 0 lists the nonempty cells' roots), so sorted node `i < n` is
the root of cell `i` (`g i = Σ_{<i} width`, `Lvl0`), its payload row is `SN i`, and its rounds read `foldRel H` of the cell slice. -/
theorem Tab.cataRel_roots {B : Obj} (H : Core.Rel (F.app fun _ => B).El B.El) {a c a' : USize}
    (hb0 : L.bounds 0 = .ok (a, c, a')) (hc0 : c.toNat = n.toNat) :
    (∀ i < n.toNat, SN i < EN i) ∧ ∀ i < n.toNat, i < L.T.toNat ∧ L.ri i = SN i ∧
      ∃ hok : TreeOK F.Sh.2 (rowSlice (PF.rowsImpl S).toList (SN i) (EN i - SN i)),
        ∀ w, cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN i) w ↔
          foldRel H ⟨rowSlice (PF.rowsImpl S).toList (SN i) (EN i - SN i), hok⟩ w := by
  obtain ⟨g, -, h00, hg⟩ := Tab.cataRel_levels_cells hSN hEN hxs hn63 hm63 hwf hs hL H
  obtain ⟨-, hlev, -, -⟩ := Tab.levels_trees_data hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨hb, ht⟩ := cells_treeOK hSN hEN hm63 hwf
  have hxf := levels_forest hSN hEN hxs hm63 hwf
  have hlz := levelOf_zero_cells F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN
    hxs hxf hb ht
  obtain ⟨ha0, hcl, hgq⟩ := h00 a c a' hb0
  have hne : ∀ i < n.toNat, SN i < EN i := by
    intro i hi
    rw [hlz, List.length_map] at hcl
    have := List.length_filter_eq_length_iff.1 (by rw [← hcl, hc0, List.length_range]) i (List.mem_range.2 hi)
    simpa using this
  refine ⟨hne, fun i hi => ?_⟩
  have hfil : ((List.range n.toNat).filter fun i => SN i < EN i) = List.range n.toNat :=
    List.filter_eq_self.2 fun i hi => decide_eq_true (hne i (List.mem_range.1 hi))
  have hgi : g.getD i 0 = ((List.range i).map fun j => EN j - SN j).sum := by
    rw [hgq i (by omega), hlz, hfil]
    simp [List.getD_eq_getElem?_getD, hi]
  obtain ⟨hbd, hbT⟩ := Levels.bounds_add hlev hb0
  have hiT : i < L.T.toNat := by omega
  obtain ⟨hgl, hr, hd, hok, hiff⟩ := hg i hiT
  obtain ⟨v, hv, hvs, hcr, hdp, hsz⟩ := cell_root F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
    n.toNat SN EN hxs hxf hb ht hi (hne i hi)
  have hgv : g.getD i 0 = v := hgi.trans hvs.symm
  have e1 : L.ri i = SN i := by rw [hr, hgv]; exact hcr
  have e2 : size xs (g.getD i 0) = EN i - SN i := by rw [hgv]; exact hsz
  have e3 : rowSlice (PF.rowsImpl S).toList (L.ri i) (size xs (g.getD i 0)) =
      rowSlice (PF.rowsImpl S).toList (SN i) (EN i - SN i) := by rw [e2, e1]
  exact ⟨hiT, e1, by rw [← e3]; exact hok, fun w => (hiff w).trans (Iff.of_eq (congrArg (fun x => foldRel H x w) (Subtype.ext e3)))⟩

end Slice

end Rel
