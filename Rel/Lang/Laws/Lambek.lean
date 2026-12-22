module


public import Rel.Lang.Laws.Relator

@[expose] public section

/-! # `α : F(fix F) ⟶ fix F` and Lambek's lemma (architecture §8.4 step 6, P1 = U)

An element of `fix F` is the preorder rows of one tree (`Obj.El`, `TreeOK`). `α` of `x : F(fix F)` is the root row of
`x` followed by the rows of its subtrees; `PF.split` reads a `F(X)` as its shape row and the list of its `X` places,
`PF.join` is the converse. That `α` is injective and surjective (Lambek) is `treeNeed_prefix` (the rows of a tree
are a prefix of no other tree) and `treeNeed_split` (rows that clear `k` owed trees are `k` trees). -/

namespace Rel.Lang
open Tab
open Rel.Core (hyloStep)

/-- The converse of `PF.split`: the element of `G(X)` of shape `s` whose `X` places hold `ts`. -/
def PF.join : {b : Bool} → (G : PF Obj b) → {X : Type} → (s : G.Sh.1) → (ts : List X) → ts.length = G.Sh.2 s →
    G.El X
  | _, .one, _, _, _, _ => ()
  | _, .const _, _, s, _, _ => s
  | _, .X _, _, _, [t], _ => t
  | _, .X _, _, _, [], h => absurd h (by simp [PF.Sh])
  | _, .X _, _, _, _ :: _ :: _, h => absurd h (by simp [PF.Sh])
  | _, .sum f g _, _, s, ts, h => match s with
    | .inl s => Sum.inl (f.join s ts h)
    | .inr s => Sum.inr (g.join s ts h)
  | _, .prod f g _, _, s, ts, h => match s with
    | (s, s') =>
    (f.join s (ts.take (f.Sh.2 s)) (by simp [PF.Sh] at h; simp; omega),
     g.join s' (ts.drop (f.Sh.2 s)) (by simp [PF.Sh] at h; simp; omega))

theorem PF.split_join : {b : Bool} → (G : PF Obj b) → {X : Type} → (s : G.Sh.1) → (ts : List X) →
    (h : ts.length = G.Sh.2 s) → G.split (G.join s ts h) = (s, ts)
  | _, .one, _, _, ts, h => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.1 h
    rfl
  | _, .const _, _, _, ts, h => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.1 h
    rfl
  | _, .X _, _, _, [t], _ => rfl
  | _, .X _, _, _, [], h => absurd h (by simp [PF.Sh])
  | _, .X _, _, _, _ :: _ :: _, h => absurd h (by simp [PF.Sh])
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
  | _, .X _, _, _ => rfl
  | _, .sum f g _, _, x => match x with
    -- v4.33's simp leaves `x = x` whose sides differ in `relator.F` vs `El` at their implicit types: `rfl` closes it
    | .inl a => by simp only [PF.split, PF.join, f.join_split a]; rfl
    | .inr b => by simp only [PF.split, PF.join, g.join_split b]; rfl
  | _, .prod f g _, _, x => match x with
    | (a, b) => by
      have h1 := f.split_len a; have h2 := g.split_len b
      simp only [PF.split, PF.join, List.take_left' h1, List.drop_left' h1, f.join_split a, g.join_split b]; rfl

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

/-! ### The unique fold over `fix F` (B&dM 2.10) -/

section Cata
open scoped Rel.Core.Rel

/-- `toEl` loses nothing: with `toEl_surj`, `F.El A.El` and `F(A)` are the same elements read two ways. -/
theorem PF.toEl_injective : {b : Bool} → (F : PF Obj b) → {A : Obj} → Function.Injective (F.toEl (A := A))
  | _, .one, _ => fun _ _ h => h
  | _, .const _, _ => fun _ _ h => h
  | _, .X _, _ => fun _ _ h => h
  | _, .sum F G _, _ => fun x y h => by
    rcases x with a | a <;> rcases y with c | c <;> simp only [PF.toEl] at h
    · exact congrArg Sum.inl (F.toEl_injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (G.toEl_injective (Sum.inr.inj h))
  | _, .prod F G _, _ => fun x y h => by
    obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
    simp only [PF.toEl] at h
    rw [F.toEl_injective (congrArg Prod.fst h), G.toEl_injective (congrArg Prod.snd h)]

/-- `F(A)` (an object) and `F.El A.El` are one type, which a concrete `F` reduces both to. -/
theorem PF.el_eq : {b : Bool} → (F : PF Obj b) → {A : Obj} → Obj.El (F.app fun _ => A) = F.El A.El
  | _, .one, _ => rfl
  | _, .const _, _ => rfl
  | _, .X _, _ => rfl
  | _, .sum F G _, _ => show Sum _ _ = Sum _ _ from congrArg₂ Sum F.el_eq G.el_eq
  | _, .prod F G _, _ => show Prod _ _ = Prod _ _ from congrArg₂ Prod F.el_eq G.el_eq

/-- `toEl` is the identity read across `el_eq`: so `α`'s relation `alphaDen` is the graph of the initial algebra's `α`
    at a concrete `F` (`alphaDen_initial`). -/
theorem PF.toEl_heq : {b : Bool} → (F : PF Obj b) → {A : Obj} → (x : F.El A.El) → HEq (F.toEl x) x
  | _, .one, _, _ => HEq.rfl
  | _, .const _, _, _ => HEq.rfl
  | _, .X _, _, _ => HEq.rfl
  | _, .sum F G _, A, x => match x with
    | .inl a => by
      show HEq (Sum.inl (F.toEl a) : Sum (Obj.El (F.app fun _ => A)) (Obj.El (G.app fun _ => A))) (Sum.inl a : Sum (F.El A.El) (G.El A.El))
      have h := F.toEl_heq a
      revert h; generalize F.toEl a = u; revert u; rw [F.el_eq, G.el_eq]; intro u h; cases h; rfl
    | .inr a => by
      show HEq (Sum.inr (G.toEl a) : Sum (Obj.El (F.app fun _ => A)) (Obj.El (G.app fun _ => A))) (Sum.inr a : Sum (F.El A.El) (G.El A.El))
      have h := G.toEl_heq a
      revert h; generalize G.toEl a = u; revert u; rw [F.el_eq, G.el_eq]; intro u h; cases h; rfl
  | _, .prod F G _, A, x => match x with
    | (a, c) => by
      show HEq ((F.toEl a, G.toEl c) : Prod (Obj.El (F.app fun _ => A)) (Obj.El (G.app fun _ => A))) ((a, c) : Prod (F.El A.El) (G.El A.El))
      have h := F.toEl_heq a; have h' := G.toEl_heq c
      revert h h'; generalize F.toEl a = u; generalize G.toEl c = v; revert u v; rw [F.el_eq, G.el_eq]
      intro u v h h'; cases h; cases h'; rfl

/-- `⟦F(R)⟧ = F(⟦R⟧)` as relations, read across `el_eq`: at a concrete `F` both casts are `rfl` and the right side is
    `F.relator.map ⟦R⟧` as a fold's body writes it (reify's `PF.map`). -/
theorem PF.map_den_cast {b : Bool} (F : PF Obj b) {A B : Obj} (R : Tm A B) (ρ : Val)
    (eA : Obj.El (F.app fun _ => A) = F.El A.El) (eB : Obj.El (F.app fun _ => B) = F.El B.El) :
    (PF.map PF.tmAlg F fun _ => R).den ρ = fun u v => F.mapDen (R.den ρ) (cast eA u) (cast eB v) := by
  funext u v
  obtain ⟨x, rfl⟩ := F.toEl_surj u
  obtain ⟨y, rfl⟩ := F.toEl_surj v
  rw [(cast_eq_iff_heq).2 (F.toEl_heq x), (cast_eq_iff_heq).2 (F.toEl_heq y)]
  exact propext (F.map_den R ρ x y)

/-- A place `x` of `s` (`s ∋ᶠ x`) is one of the values `split` lists. -/
theorem PF.mem_split : {b : Bool} → (G : PF Obj b) → {X : Type} → (s : G.El X) → (x : X) → G.mem X s x →
    x ∈ (G.split s).2
  | _, .one, _, _, _, h => False.elim h
  | _, .const _, _, _, _, h => False.elim h
  | _, .X _, _, s, _, h => show _ ∈ [s] from h ▸ List.mem_singleton_self s
  | _, .sum f g _, _, s, x, h => match s with
    | .inl a => f.mem_split a x (junc_inl.1 h)
    | .inr b => g.mem_split b x (junc_inr.1 h)
  | _, .prod f g _, _, s, x, h => match s with
    | (a, b) => by
      rcases h with ⟨y, hy, h⟩ | ⟨y, hy, h⟩
      · exact List.mem_append_left _ (f.mem_split a x ((show y = a from hy) ▸ h))
      · exact List.mem_append_right _ (g.mem_split b x ((show y = b from hy) ▸ h))

/-- `α° ∋ᶠ` is well-founded: a place of `s` is a subtree of `α s`, whose rows are fewer. -/
theorem PF.alpha_wf (F : PF Obj true) (t : (Obj.fix F).El) :
    Acc (fun x a => ∃ s, (Core.Rel.graph F.alpha)° a s ∧ F.mem _ s x) t := by
  induction h : t.1.length using Nat.strongRecOn generalizing t with
  | _ n ih =>
    refine Acc.intro t fun x ⟨s, hs, hx⟩ => ih _ ?_ x rfl
    have hs : t = F.alpha s := hs
    have hm := List.Sublist.length_le (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := (·.1))
      (F.mem_split s x hx)))
    rw [← h, hs]
    simp only [PF.alpha, List.length_cons] at hm ⊢
    omega

/-- `fix F` is the initial `F`-algebra (B&dM 6.1): `α` is a bijection (Lambek) and `α° ∋ᶠ` is well-founded. -/
def PF.initial (F : PF Obj true) : Core.InitialAlgebra F.relator.toMonoRelator (Obj.fix F).El :=
  .ofWf F.alpha (Core.Rel.graph_comp_recip_of_injective F.alpha_injective)
    (Core.Rel.recip_comp_graph_of_surjective F.alpha_surjective) F.membership F.alpha_wf

/-- `⟦α⟧` is the graph of the initial algebra's `α` read across `e : F(fix F) = F.El (fix F)`; at a concrete `F`, `e`
    is `rfl` and the right side is `graph (PF.initial F).alpha` as a program writes it (reify's `Tm.alpha`). -/
theorem PF.alphaDen_initial (F : PF Obj true) (e : Obj.El (F.app fun _ => .fix F) = F.El (Obj.fix F).El) :
    F.alphaDen = Core.Rel.graph fun u => (PF.initial F).alpha (cast e u) := by
  funext u t
  refine propext ⟨fun ⟨s, hs, ht⟩ => ?_, fun h => ⟨cast e u, ?_, h⟩⟩
  · have hs : u = F.toEl s := hs
    have : s = cast e u := ((cast_eq_iff_heq).2 (hs ▸ F.toEl_heq s)).symm
    show t = F.alpha (cast e u)
    exact this ▸ ht
  · exact eq_of_heq ((cast_heq e u).symm.trans (F.toEl_heq _).symm)

/-- The body of `⦇h⦈` is one unfolding `hyloStep` with `Y` for the variable `j`. -/
theorem Tm.cataBody_den {F : PF Obj true} {B : Obj} {h : Tm (F.app fun _ => B) B} {j : Nat}
    (hj : h.fv.contains j = false) (ρ : Val) (Y : _root_.Rel (Obj.fix F).El B.El) :
    (Tm.comp (.comp (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl))
      (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h).den (ρ.bind j Y) =
    hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => h.den ρ (F.toEl y) b) Y := by
  have mapIff : ∀ (R : Tm (.fix F) B) (ρ' : Val) (s : F.El (Obj.fix F).El) v,
      (PF.map PF.tmAlg F fun _ => R).den ρ' (F.toEl s) v ↔ ∃ y, v = F.toEl y ∧ F.mapDen (R.den ρ') s y :=
    fun R ρ' s v => ⟨fun hv => let ⟨y, hy⟩ := F.toEl_surj v; ⟨y, hy.symm, (F.map_den R ρ' s y).1 (hy ▸ hv)⟩,
      fun ⟨y, hy, hm⟩ => hy ▸ (F.map_den R ρ' s y).2 hm⟩
  have hh : h.den (ρ.bind j Y) = h.den ρ := (h.den_congr _ _ _ (Tm.callAll_true _) (fun _ _ _ _ _ _ => by rfl) fun i hi => Val.bind_ne fun e => by
    subst e; simp [hi] at hj).1
  have hv : (Tm.var j : Tm (.fix F) B).den (ρ.bind j Y) = Y := Val.bind_apply ρ j Y rfl rfl
  funext t b
  refine propext ⟨fun ⟨v, ⟨u, ⟨s, hs, ht⟩, hu⟩, hb⟩ => ?_, fun ⟨s, hs, y, hm, hb⟩ => ?_⟩
  · have hs : u = F.toEl s := hs
    subst hs
    obtain ⟨y, rfl, hm⟩ := (mapIff _ _ s v).1 hu
    rw [hv] at hm
    exact ⟨s, ht, y, hm, (congrFun (congrFun hh _) b).mp hb⟩
  · rw [← hv] at hm
    exact ⟨F.toEl y, ⟨F.toEl s, ⟨s, rfl, hs⟩, (mapIff _ _ s _).2 ⟨y, rfl, hm⟩⟩, (congrFun (congrFun hh _) b).mpr hb⟩

/-- **B&dM 2.10, the unique fold over `fix F`**: `α X = F(X) h` has the one solution `⦇h⦈ = μY. α° F(Y) h`, read as
    the program elaborates both (`F(−)` the term `PF.map`, the fold `hylo j` with `j` not free in `h`): `PF.initial`'s
    `fold_up` for the relation, `cataBody_den` for the body. -/
theorem Tm.cataUP_den {F : PF Obj true} {B : Obj} {X : Tm (.fix F) B} {h : Tm (F.app fun _ => B) B} {j : Nat}
    {what : String} (hj : h.fv.contains j = false := by decide) (ρ : Val)
    (hX : (Tm.comp (Tm.alpha (A := F.app fun _ => .fix F) F rfl) X).den ρ =
      (Tm.comp (PF.map PF.tmAlg F fun _ => X) h).den ρ) :
    X.den ρ = (Tm.hylo j what (.comp (.comp (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl))
      (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h)).den ρ := by
  have mapIff : ∀ (R : Tm (.fix F) B) (ρ' : Val) (s : F.El (Obj.fix F).El) v,
      (PF.map PF.tmAlg F fun _ => R).den ρ' (F.toEl s) v ↔ ∃ y, v = F.toEl y ∧ F.mapDen (R.den ρ') s y :=
    fun R ρ' s v => ⟨fun hv => let ⟨y, hy⟩ := F.toEl_surj v; ⟨y, hy.symm, (F.map_den R ρ' s y).1 (hy ▸ hv)⟩,
      fun ⟨y, hy, hm⟩ => hy ▸ (F.map_den R ρ' s y).2 hm⟩
  have hX' : ∀ s b, X.den ρ (F.alpha s) b ↔ ∃ y, F.mapDen (X.den ρ) s y ∧ h.den ρ (F.toEl y) b := fun s b => by
    refine ⟨fun hx => ?_, fun ⟨y, hm, hh⟩ => ?_⟩
    · have hr : (Tm.comp (PF.map PF.tmAlg F fun _ => X) h).den ρ (F.toEl s) b :=
        hX ▸ ⟨F.alpha s, ⟨s, rfl, rfl⟩, hx⟩
      obtain ⟨v, hv, hh⟩ := hr
      obtain ⟨y, rfl, hm⟩ := (mapIff X ρ s v).1 hv
      exact ⟨y, hm, hh⟩
    · have hr : (Tm.comp (Tm.alpha (A := F.app fun _ => .fix F) F rfl) X).den ρ (F.toEl s) b :=
        hX ▸ ⟨F.toEl y, (mapIff X ρ s _).2 ⟨y, rfl, hm⟩, hh⟩
      obtain ⟨u, ⟨s', hs', hu⟩, hx⟩ := hr
      obtain rfl := F.toEl_injective hs'
      exact hu ▸ hx
  have hX'' : Core.Rel.graph F.alpha ≫ X.den ρ = F.relator.map (X.den ρ) ≫ fun y b => h.den ρ (F.toEl y) b :=
    funext fun s => funext fun b => propext ⟨fun ⟨_, hs, hx⟩ => (hX' s b).1 ((hs : _ = F.alpha s) ▸ hx),
      fun hy => ⟨_, rfl, (hX' s b).2 hy⟩⟩
  refine ((PF.initial F).fold_unique _ hX'').trans ?_
  show _ = Core.Rel.mu fun Y => _
  simp only [Tm.cataBody_den hj ρ]
  rfl

end Cata

end Rel.Lang
