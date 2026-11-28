import Rel.Lang.Laws.Relator

/-! # `α : F(fix F) ⟶ fix F` and Lambek's lemma (architecture §8.4 step 6, P1 = U)

An element of `fix F` is the preorder rows of one tree (`Obj.El`, `TreeOK`). `α` of `x : F(fix F)` is the root row of
`x` followed by the rows of its subtrees; `PF.split` reads a `F(X)` as its shape row and the list of its `X` places,
`PF.join` is the converse. That `α` is injective and surjective (Lambek) is `treeNeed_prefix` (the rows of a tree
are a prefix of no other tree) and `treeNeed_split` (rows that clear `k` owed trees are `k` trees). -/

namespace Rel.Lang
open Tab

/-- `x : G(X)` as its shape row and the values at its `X` places, in preorder. -/
def PF.split : {b : Bool} → (G : PF Obj b) → {X : Type} → G.El X → G.Sh.1 × List X
  | _, .one, _, _ => ((), [])
  | _, .const _, _, x => (x, [])
  | _, .X, _, x => ((), [x])
  | _, .sum f g _, _, x => match x with
    | .inl a => ((Sum.inl (f.split a).1 : Sum _ _), (f.split a).2)
    | .inr b => ((Sum.inr (g.split b).1 : Sum _ _), (g.split b).2)
  | _, .prod f g _, _, x => match x with
    | (a, b) => (((f.split a).1, (g.split b).1), (f.split a).2 ++ (g.split b).2)

/-- The converse of `PF.split`: the element of `G(X)` of shape `s` whose `X` places hold `ts`. -/
def PF.join : {b : Bool} → (G : PF Obj b) → {X : Type} → (s : G.Sh.1) → (ts : List X) → ts.length = G.Sh.2 s →
    G.El X
  | _, .one, _, _, _, _ => ()
  | _, .const _, _, s, _, _ => s
  | _, .X, _, _, [t], _ => t
  | _, .X, _, _, [], h => absurd h (by simp [PF.Sh])
  | _, .X, _, _, _ :: _ :: _, h => absurd h (by simp [PF.Sh])
  | _, .sum f g _, _, s, ts, h => match s with
    | .inl s => Sum.inl (f.join s ts h)
    | .inr s => Sum.inr (g.join s ts h)
  | _, .prod f g _, _, s, ts, h => match s with
    | (s, s') =>
    (f.join s (ts.take (f.Sh.2 s)) (by simp [PF.Sh] at h; simp; omega),
     g.join s' (ts.drop (f.Sh.2 s)) (by simp [PF.Sh] at h; simp; omega))

theorem PF.split_len : {b : Bool} → (G : PF Obj b) → {X : Type} → (x : G.El X) →
    (G.split x).2.length = G.Sh.2 (G.split x).1
  | _, .one, _, _ => rfl
  | _, .const _, _, _ => rfl
  | _, .X, _, _ => rfl
  | _, .sum f g _, _, x => match x with
    | .inl a => f.split_len a
    | .inr b => g.split_len b
  | _, .prod f g _, _, x => match x with
    | (a, b) => by
      simp only [PF.split, List.length_append, PF.Sh]; rw [f.split_len a, g.split_len b]

theorem PF.split_join : {b : Bool} → (G : PF Obj b) → {X : Type} → (s : G.Sh.1) → (ts : List X) →
    (h : ts.length = G.Sh.2 s) → G.split (G.join s ts h) = (s, ts)
  | _, .one, _, _, ts, h => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.1 h
    rfl
  | _, .const _, _, _, ts, h => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.1 h
    rfl
  | _, .X, _, _, [t], _ => rfl
  | _, .X, _, _, [], h => absurd h (by simp [PF.Sh])
  | _, .X, _, _, _ :: _ :: _, h => absurd h (by simp [PF.Sh])
  | _, .sum f g _, _, s, ts, h => match s with
    | .inl s => by
      have := f.split_join s ts h; simp only [PF.join, PF.split, this]
    | .inr s => by
      have := g.split_join s ts h; simp only [PF.join, PF.split, this]
  | _, .prod f g _, _, s, ts, h => match s with
    | (s, s') => by
      have h' : ts.length = f.Sh.2 s + g.Sh.2 s' := h
      have h1 : (ts.take (f.Sh.2 s)).length = f.Sh.2 s := by simp; omega
      have h2 : (ts.drop (f.Sh.2 s)).length = g.Sh.2 s' := by simp; omega
      simp only [PF.join, PF.split, f.split_join s _ h1, g.split_join s' _ h2, List.take_append_drop]
  
theorem PF.join_split : {b : Bool} → (G : PF Obj b) → {X : Type} → (x : G.El X) →
    G.join (G.split x).1 (G.split x).2 (G.split_len x) = x
  | _, .one, _, _ => rfl
  | _, .const _, _, _ => rfl
  | _, .X, _, _ => rfl
  | _, .sum f g _, _, x => match x with
    | .inl a => by simp only [PF.split, PF.join, f.join_split a]
    | .inr b => by simp only [PF.split, PF.join, g.join_split b]
  | _, .prod f g _, _, x => match x with
    | (a, b) => by
      have h1 := f.split_len a; have h2 := g.split_len b
      simp only [PF.split, PF.join, List.take_left' h1, List.drop_left' h1, f.join_split a, g.join_split b]

/-- `α`: the root row of `x : F(fix F)` followed by the rows of its subtrees, one tree. -/
def PF.alpha (F : PF Obj true) (x : F.El (Obj.fix F).El) : (Obj.fix F).El :=
  ⟨(F.split x).1 :: ((F.split x).2.map (·.1)).flatten, by
    have e := treeNeed_flatten F.Sh.2 ((F.split x).2.map (·.1)) fun l hl => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hl; exact t.2
    rw [List.length_map, F.split_len x] at e
    show treeNeed F.Sh.2 (0 + F.Sh.2 (F.split x).1) _ = some 0
    simpa using e⟩

/-- `⟦α⟧`: `F(fix F)` is `F.El (fix F).El` read through `PF.toEl`. -/
def PF.alphaDen (F : PF Obj true) : Core.Rel (Obj.El (F.app (.fix F))) (Obj.El (.fix F)) :=
  fun u t => ∃ x : F.El (Obj.fix F).El, F.toEl x = u ∧ F.alpha x = t

/-- Subtrees with the same rows, owing the same number, are the same trees. -/
theorem trees_eq (F : PF Obj true) : ∀ ts ts' : List (Obj.fix F).El, ts.length = ts'.length →
    (ts.map (·.1)).flatten = (ts'.map (·.1)).flatten → ts = ts'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: ts, a' :: ts', h, e => by
    simp only [List.map_cons, List.flatten_cons] at e
    have ha : a.1 = a'.1 := treeNeed_prefix F.Sh.2 a.1 a'.1 _ _ 1 e a.2 a'.2
    rw [ha] at e
    have := trees_eq F ts ts' (by simpa using h) (List.append_cancel_left e)
    rw [Subtype.ext ha, this]

/-- Lambek, injective half: `α` loses no `F(fix F)`. -/
theorem PF.alpha_injective (F : PF Obj true) : Function.Injective F.alpha := by
  intro x y hxy
  have hl := congrArg Subtype.val hxy
  simp only [PF.alpha, List.cons.injEq] at hl
  obtain ⟨hs, hf⟩ := hl
  have hts := trees_eq F _ _ (by rw [F.split_len x, F.split_len y, hs]) hf
  have key : ∀ p q : F.Sh.1 × List (Obj.fix F).El, ∀ (hp : p.2.length = F.Sh.2 p.1) (hq : q.2.length = F.Sh.2 q.1),
      p = q → F.join p.1 p.2 hp = F.join q.1 q.2 hq := by rintro p q hp hq rfl; rfl
  rw [← F.join_split x, ← F.join_split y]
  exact key _ _ _ _ (Prod.ext hs hts)

/-- Lambek, surjective half: every tree is `α` of its root row and its immediate subtrees. -/
theorem PF.alpha_surjective (F : PF Obj true) : Function.Surjective F.alpha := by
  rintro ⟨l, hl⟩
  cases l with
  | nil => simp [TreeOK, treeNeed] at hl
  | cons s l =>
    have hl' : treeNeed F.Sh.2 (F.Sh.2 s) l = some 0 := by simpa [TreeOK, treeNeed] using hl
    obtain ⟨ts', hlen, rfl, hok⟩ := treeNeed_split F.Sh.2 l _ hl'
    let ts : List (Obj.fix F).El := ts'.attach.map fun t => ⟨t.1, hok t.1 t.2⟩
    have hts : ts.map (·.1) = ts' := by simp [ts, List.map_map, Function.comp_def]
    have hlen' : ts.length = F.Sh.2 s := by simp [ts, hlen]
    refine ⟨F.join s ts hlen', Subtype.ext ?_⟩
    simp only [PF.alpha, F.split_join s ts hlen', hts]

/-- Lambek's lemma for `fix F`: `α : F(fix F) → fix F` is a bijection. -/
theorem PF.alpha_bijective (F : PF Obj true) : Function.Injective F.alpha ∧ Function.Surjective F.alpha :=
  ⟨F.alpha_injective, F.alpha_surjective⟩

end Rel.Lang
