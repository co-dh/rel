module

public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeLoop
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `cat : [α]×[α] ⟶ [α] ≜ ⟨π₂ inr, π₁ r F(inl)⟩ cons ⦇[nil, ((𝟙×inr°) π₂) ∪ ((𝟙×inl°) s)]⦈ where s ≜ ⟨π₂,π₁⟩cons,
    r ≜ ⦇[nil, s]⦈` (`Programs/Prelude.lean`) means the row `cat`'s `rowDens` term `xs ++ ys` (B10b): `s` is `cons` on
    (acc, x), so `r` reverses; the fold of the tagged list `inr ys :: F(inl)(r xs)` restarts its accumulator at `ys`
    and conses the `inl`s on, giving `xs ++ ys`. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- The left fold of `cons` on (acc, x), from `a` over `l`, is `l.reverse ++ a`. -/
theorem loopDen_cons {B : Obj} (T : _root_.Rel (Obj.El (.prod (.arr B) B)) (Obj.El (.arr B)))
    (hT : ∀ acc y w, T (acc, y) w ↔ w = y :: acc) (a l : List B.El) (c : List B.El) :
    loopDen T (a, l) c ↔ c = l.reverse ++ a := by
  rw [loopDen_iff]
  have tk : ∀ t (h : t < l.length), l.take (t + 1) = l.take t ++ [l[t]] := fun t h => by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  have key : ∀ g : Nat → List B.El, g 0 = a → (∀ t (ht : t < l.length), T (g t, l[t]'ht) (g (t + 1))) →
      ∀ t, t ≤ l.length → g t = (l.take t).reverse ++ a := by
    intro g h0 hg t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      have := (hT _ _ _).1 (hg t (by omega))
      rw [this, ih (by omega), tk t (by omega)]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  constructor
  · rintro ⟨g, h0, hg, rfl⟩
    rw [key g h0 hg _ (Nat.le_refl _)]; simp
  · rintro rfl
    refine ⟨fun t => (l.take t).reverse ++ a, by simp, fun t ht => (hT _ _ _).2 ?_, by simp⟩
    dsimp only
    rw [tk t ht]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

/-- `cat` at `[B]×[B] ⟶ [B]`: the prelude body `prelude.cat.body` as the term the elaborator builds (`s` the variable 1,
    `r` the variable 2): the fold of `cons` over the tagged list `inr ys :: F(inl)(r xs)`. -/
def Tm.catDef (B : Obj) : Tm (.prod (.arr B) (.arr B)) (.arr B) :=
  .arg (.call [1] `s none []
    (.arg (.arg (.call [2, 1] `r none []
        (.comp (.comp (.pair (.comp .outr .inr)
            (.comp (.comp .outl (.var 2 : Tm (.arr B) (.arr B))) ((.prim mapRow : Tm (.arr B) (.arr (.sum B (.arr B)))).arg (.inl : Tm B (.sum B (.arr B))))))
            (.prim (rowOf "cons") : Tm (.prod (.sum B (.arr B)) (.arr (.sum B (.arr B)))) (.arr (.sum B (.arr B)))))
          (.fold (.nil : Tm (.arr B) (.arr B))
            (.join (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inr))) .outr)
              (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inl))) (.var 1 : Tm (.prod (.arr B) B) (.arr B)))))))
      (.fold (.nil : Tm (.arr B) (.arr B)) (.var 1 : Tm (.prod (.arr B) B) (.arr B))))
      (.var 1 : Tm (.prod (.arr B) B) (.arr B))))
    (.comp (.pair .outr .outl) (.prim (rowOf "cons")) : Tm (.prod (.arr B) B) (.arr B))

/-- **The definition of `cat` means the row**: `zs` is `xs ++ ys`. -/
theorem Tm.catDef_row (ρ : Val) {B : Obj} (p : (Obj.prod (.arr B) (.arr B)).El) (zs : (Obj.arr B).El) :
    (Tm.catDef B).den ρ p zs ↔ Prim.den (rowOf "cat") (.prod (.arr B) (.arr B)) (.arr B) [] p zs := by
  rw [Prim.den_cat]
  obtain ⟨xs, ys⟩ := p
  simp only [Tm.catDef, Tm.den, Tm.argDen, Val.args, Val.bind, Val.empty, Nat.reduceEqDiff, reduceIte, and_self,
    ↓reduceDIte, Tm.nil, Prim.den_nilRow, Prim.den_cons, Prim.den_mapRow]
  have hr : ∀ (l w : List B.El), foldDen (E := B) (V := .arr B) nilDen
      (Core.Rel.rpair (Core.Rel.graph Prod.snd) (Core.Rel.graph Prod.fst) ∘r fun (p : B.El × List B.El) (ys : List B.El) =>
        ys = p.fst :: p.snd) l w ↔ w = l.reverse := fun l w => by
    refine (foldDen_foldl (E := B) (V := .arr B) (f := fun acc x => x :: acc) (fun a x w => ?_) l [] w).trans ?_
    · exact ⟨fun ⟨b, ⟨h1, h2⟩, h⟩ => by rw [h, h1, h2], fun h => ⟨(x, a), ⟨rfl, rfl⟩, h⟩⟩
    · have : ∀ (l acc : List B.El), l.foldl (fun acc x => x :: acc) acc = l.reverse ++ acc := fun l => by
        induction l with
        | nil => simp
        | cons x l ih => intro acc; simp [ih]
      simp [this]
  have hm : ∀ (l : List B.El) (w : List (B.El ⊕ List B.El)), mapDen (A := B) (B := .sum B (.arr B)) Core.Rel.inl l w ↔
      w = l.map Sum.inl := by
    intro l; induction l with
    | nil => intro w; rw [mapDen_all2]; exact ⟨(fun h => by cases h; rfl), fun h => h ▸ .nil⟩
    | cons x l ih =>
      intro w; rw [mapDen_all2]
      refine ⟨fun h => ?_, fun h => h ▸ .cons rfl ((mapDen_all2 _ _ _).1 ((ih _).2 rfl))⟩
      cases h with
      | cons h1 h2 => rw [List.map_cons, h1, (ih _).1 ((mapDen_all2 _ _ _).2 h2)]
  let g : List B.El → (B.El ⊕ List B.El) → List B.El := fun a e => Sum.elim (fun x => x :: a) (fun y => y) e
  have hs : ∀ (q : List (B.El ⊕ List B.El)) (w : List B.El), foldDen (E := .sum B (.arr B)) (V := .arr B) nilDen
      (Core.Rel.rpair (Core.Rel.graph (Prod.fst : (Obj.prod (.arr B) (.sum B (.arr B))).El → _) ∘r 𝟙 _)
          (Core.Rel.graph Prod.snd ∘r Core.Rel.inr°) ∘r Core.Rel.graph Prod.snd ⊔
        Core.Rel.rpair (Core.Rel.graph (Prod.fst : (Obj.prod (.arr B) (.sum B (.arr B))).El → _) ∘r 𝟙 _)
          (Core.Rel.graph Prod.snd ∘r Core.Rel.inl°) ∘r Core.Rel.rpair (Core.Rel.graph Prod.snd) (Core.Rel.graph Prod.fst) ∘r
            fun (p : B.El × List B.El) (ys : List B.El) => ys = p.fst :: p.snd) q w ↔ w = q.foldl g [] :=
    fun q w => foldDen_foldl (E := .sum B (.arr B)) (V := .arr B) (f := g) (fun a e w => by
      rcases e with x | y
      · simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, flip, Function.flip_def, g]
      · simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, flip, Function.flip_def, g]
        ) q [] w
  have hg : ∀ (l a : List B.El), (l.map (Sum.inl : B.El → B.El ⊕ List B.El)).foldl g a = l.reverse ++ a := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; simp [ih, g]
  have hinr : ∀ (a : List B.El) (b : B.El ⊕ List B.El), (Core.Rel.inr : _root_.Rel (List B.El) (B.El ⊕ List B.El)) a b ↔
      b = Sum.inr a := fun _ _ => Iff.rfl
  simp only [Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph, hinr, hr, hm, hs]
  have hf : ∀ l : List B.El, List.foldl g [] (Sum.inr ys :: List.map Sum.inl l) = l.reverse ++ ys := fun l => by
    rw [List.foldl_cons]; exact hg l ys
  constructor
  · rintro ⟨b, ⟨⟨f, s⟩, ⟨⟨_, rfl, h1⟩, ⟨_, ⟨_, rfl, h3⟩, h2⟩⟩, rfl⟩, rfl⟩
    subst h3
    rw [h1, h2, hf, List.reverse_reverse]
  · rintro rfl
    exact ⟨_, ⟨(Sum.inr ys, List.map Sum.inl xs.reverse), ⟨⟨_, rfl, rfl⟩, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩⟩, rfl⟩,
      by rw [hf, List.reverse_reverse]⟩

/-- **`cat`'s text means the row** (Q3 = G): the body the prelude elaborates, `prelude.cat.body`, at any objects `σ`
    (`Tm.instObj`), means `cat` there. -/
@[rel_unfold Rel.Programs.prelude.cat]
theorem Tm.catDef_den {B : Obj} :
    Prim.den (rowOf "cat") (.prod B.arr B.arr) B.arr [] =
      (rel_body% (Rel.Programs.prelude.cat.body.instObj [.general] [B])).den Val.empty := by
  apply Eq.symm
  apply Core.Rel.ext
  intro x y
  exact tie [.general] [B] Val.empty rfl x y
where
  tie (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
      {t' : Tm (Obj.prod (Obj.arr ((Obj.atom .general).inst ph σ)) (Obj.arr ((Obj.atom .general).inst ph σ)))
        (Obj.arr ((Obj.atom .general).inst ph σ))}
      (ht : Rel.Programs.prelude.cat.body.instObj ph σ = .ok t') (p zs) :
      t'.den ρ p zs ↔ Prim.den (rowOf "cat") (.prod (.arr ((Obj.atom .general).inst ph σ)) (.arr ((Obj.atom .general).inst ph σ)))
        (.arr ((Obj.atom .general).inst ph σ)) [] p zs := by
    obtain rfl := Except.ok.inj ht
    rw [← Tm.catDef_row ρ p zs]
    have hu : ∀ {C : Obj} (h : Tm Obj.one Obj.one = Tm (Obj.inst ph σ Obj.one) (Obj.inst ph σ Obj.one)) ρ
        (t : Tm (Obj.inst ph σ Obj.one) C),
        Tm.den ρ (.comp (cast h (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) t) = Tm.den ρ t :=
      fun h ρ t => Tm.uni_cast_comp_den _ (by simp) rfl h ρ t
    have hd : Obj.inst ph σ ((Obj.atom .general).arr.prod (Obj.atom .general)) =
        (Obj.inst ph σ (Obj.atom .general).arr).prod (Obj.inst ph σ (Obj.atom .general)) := rfl
    have ha : Obj.inst ph σ (Obj.atom .general).arr = (Obj.inst ph σ (Obj.atom .general)).arr := rfl
    simp only [↓hu, hd, ha, Tm.catDef, Tm.den, Tm.argDen, Val.args, Val.bind, Val.empty, Nat.reduceEqDiff,
      reduceIte, and_self, ↓reduceDIte, Tm.nil, Prim.den_nilRow]
    have key : ∀ (E : Obj) S, foldDen (E := E) (Prim.den (rowOf "ran") (Obj.inst ph σ (Obj.atom .general).arr)
        (Obj.inst ph σ (Obj.atom .general).arr) [⟨Obj.inst ph σ Obj.one, ⟨Obj.inst ph σ (Obj.atom .general).arr,
          Prim.den (rowOf "nil") (Obj.inst ph σ Obj.one) (Obj.inst ph σ (Obj.atom .general).arr) []⟩⟩]) S =
        foldDen (E := E) (V := Obj.inst ph σ (Obj.atom .general).arr) nilDen S := by
      intro E S; funext xs w; apply propext
      rw [foldDen_start, foldDen_start (Te := nilDen)]
      refine exists_congr fun v => and_congr_left' ?_
      have hn : Prim.den nilRow (Obj.inst ph σ Obj.one) (Obj.inst ph σ (Obj.atom .general).arr) [] = nilDen :=
        Prim.den_nilRow (B := Obj.inst ph σ (Obj.atom .general))
      rw [show rowOf "ran" = ranRow from rfl, Prim.den_ranRow, show rowOf "nil" = nilRow from rfl, hn]
      simp [flip, Function.flip_def, nilDen]
      constructor
      · rintro ⟨b, h⟩; exact ⟨[], h⟩
      · rintro ⟨a, h⟩; exact ⟨(), h⟩
    erw [key, key]
    exact Iff.rfl

end Rel.Lang
