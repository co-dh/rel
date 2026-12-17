module

public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeLoop
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `cat : [α]×[α] ⟶ [α] ≜ ⦇𝟙, cons⦈ʳₚ` (`Programs/Prelude/Source.lean`) means the row `cat`'s `rowDens` term `xs ++ ys`
    (B10b): `⦇e, S⦈ʳₚ` is the prelude's `foldRP`, a left fold of the tagged list `inr p :: F(inl)(r xs)` (`r` reverses)
    that starts at `e(p)` on `inr p` and steps by `S` on the `inl`s (`foldDen_tagged`); at `e = 𝟙`, `S = cons` it
    conses the reversed `xs` onto `ys`, giving `xs ++ ys`. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- A left fold of predicates on `B` reads its start through its members: the fold from `Q` is the fold from some
    `b` with `Q b`. -/
theorem foldl_pred_start {A B : Type} (S : _root_.Rel (A × B) B) :
    ∀ (l : List A) (Q : B → Prop) (c : B), l.foldl (fun (Q : B → Prop) x c => ∃ b, Q b ∧ S (x, b) c) Q c ↔
      ∃ b, Q b ∧ l.foldl (fun (Q : B → Prop) x c => ∃ b, Q b ∧ S (x, b) c) (Eq b) c
  | [], Q, c => ⟨fun h => ⟨c, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  | x :: l, Q, c => by
    simp only [List.foldl_cons]
    rw [foldl_pred_start S l]
    constructor
    · rintro ⟨b', ⟨b, hb, hs⟩, h⟩
      exact ⟨b, hb, (foldl_pred_start S l _ c).2 ⟨b', ⟨b, rfl, hs⟩, h⟩⟩
    · rintro ⟨b, hb, h⟩
      obtain ⟨b', ⟨_, rfl, hs⟩, h⟩ := (foldl_pred_start S l _ c).1 h
      exact ⟨b', ⟨b, hb, hs⟩, h⟩

/-- `⦇e, S⦈ʳₚ`'s text (`prelude.foldRP`) past its `inr p`: the left fold over the `inl`s from `inr b` keeps its
    accumulator under `inr`, `S` on `(x, acc)` per element. -/
theorem foldDen_inl {A P B : Obj} {TS : _root_.Rel (Obj.El (.prod (.sum .one B) (.sum A P))) (Obj.El (.sum .one B))}
    {S : _root_.Rel (Obj.El (.prod A B)) (Obj.El B)}
    (hS : ∀ (b : B.El) (x : A.El) w, TS (Sum.inr b, Sum.inl x) w ↔ ∃ c, S (x, b) c ∧ w = Sum.inr c) :
    ∀ (l : List A.El) (b : B.El) (w : Obj.El (.sum .one B)),
      foldDen (fun _ v => v = Sum.inr b) TS (l.map Sum.inl) w ↔
        ∃ c, w = Sum.inr c ∧ l.foldl (fun (Q : B.El → Prop) x c => ∃ b, Q b ∧ S (x, b) c) (Eq b) c
  | [], b, w => (foldDen_nil TS _ w).trans ⟨fun h => ⟨b, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  | x :: l, b, w => by
    erw [foldDen_cons]
    simp only [List.foldl_cons]
    constructor
    · rintro ⟨_, v, ⟨_, rfl⟩, hs, h⟩
      obtain ⟨c, hc, rfl⟩ := (hS b x v).1 hs
      obtain ⟨d, rfl, hd⟩ := (foldDen_inl hS l c w).1 h
      exact ⟨d, rfl, (foldl_pred_start S l _ d).2 ⟨c, ⟨b, rfl, hc⟩, hd⟩⟩
    · rintro ⟨d, rfl, h⟩
      obtain ⟨c, ⟨_, rfl, hc⟩, hd⟩ := (foldl_pred_start S l _ d).1 h
      exact ⟨_, Sum.inr c, ⟨Sum.inr b, rfl⟩, (hS b x _).2 ⟨c, hc, rfl⟩, (foldDen_inl hS l c _).2 ⟨d, rfl, hd⟩⟩

/-- `⦇e, S⦈ʳₚ`'s text (`prelude.foldRP`): the left fold from the start `inl ∗` over `inr p` and then the `inl`s
    restarts at `inr b` for each `b` with `e p b`, then steps by `S`. -/
theorem foldDen_tagged {A P B : Obj} {Te : _root_.Rel (Obj.El (.sum .one B)) (Obj.El (.sum .one B))}
    {TS : _root_.Rel (Obj.El (.prod (.sum .one B) (.sum A P))) (Obj.El (.sum .one B))}
    {e : _root_.Rel P.El B.El} {S : _root_.Rel (Obj.El (.prod A B)) (Obj.El B)}
    (he : ∀ v, (∃ a, Te a v) ↔ v = Sum.inl ())
    (hR : ∀ a (p : P.El) w, TS (a, Sum.inr p) w ↔ ∃ b, e p b ∧ w = Sum.inr b)
    (hS : ∀ (b : B.El) (x : A.El) w, TS (Sum.inr b, Sum.inl x) w ↔ ∃ c, S (x, b) c ∧ w = Sum.inr c)
    (p : P.El) (l : List A.El) (w : Obj.El (.sum .one B)) :
    foldDen Te TS (Sum.inr p :: l.map Sum.inl) w ↔
      ∃ c, w = Sum.inr c ∧ l.foldl (fun (Q : B.El → Prop) x c => ∃ b, Q b ∧ S (x, b) c) (e p) c := by
  rw [foldDen_start]
  simp only [he, exists_eq_left]
  erw [foldDen_cons]
  constructor
  · rintro ⟨_, v, ⟨_, rfl⟩, hs, h⟩
    obtain ⟨b, hb, rfl⟩ := (hR _ p v).1 hs
    obtain ⟨c, rfl, hc⟩ := (foldDen_inl hS l b w).1 h
    exact ⟨c, rfl, (foldl_pred_start S l _ c).2 ⟨b, hb, hc⟩⟩
  · rintro ⟨c, rfl, h⟩
    obtain ⟨b, hb, hc⟩ := (foldl_pred_start S l _ c).1 h
    exact ⟨_, Sum.inr b, ⟨Sum.inl (), rfl⟩, (hR _ p _).2 ⟨b, hb, rfl⟩, (foldDen_inl hS l b _).2 ⟨c, rfl, hc⟩⟩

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
    have hu : ∀ {C : Obj} (h : Tm Obj.one Obj.one = Tm (Obj.inst ph σ Obj.one) (Obj.inst ph σ Obj.one)) ρ
        (t : Tm (Obj.inst ph σ Obj.one) C),
        Tm.den ρ (.comp (cast h (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) t) = Tm.den ρ t :=
      fun h ρ t => Tm.uni_cast_comp_den _ (by simp) rfl h ρ t
    have ha : Obj.inst ph σ (Obj.atom .general).arr = (Obj.inst ph σ (Obj.atom .general)).arr := rfl
    rw [Prim.den_cat]
    simp only [↓hu, ha, Tm.den, Tm.argDen, Val.args, Val.bind, Val.empty, Nat.reduceEqDiff,
      reduceIte, and_self, ↓reduceDIte]
    erw [Prim.den_cons, Prim.den_cons, Prim.den_mapRow]
    obtain ⟨xs, ys⟩ := p
    simp only [Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph]
    have hinr : ∀ {α β : Type} (a : β) (b : α ⊕ β), (Core.Rel.inr : _root_.Rel β (α ⊕ β)) a b ↔ b = Sum.inr a :=
      fun _ _ => Iff.rfl
    have hr : ∀ {E : Obj} {Te : _root_.Rel (Obj.El (.arr E)) (Obj.El (.arr E))}, (∀ v, (∃ a, Te a v) ↔ v = []) →
        ∀ l w, foldDen (E := E) (V := .arr E) Te
          (Core.Rel.rpair (Core.Rel.graph Prod.snd) (Core.Rel.graph Prod.fst) ≫ fun (p : E.El × List E.El) ys =>
            ys = p.1 :: p.2) l w ↔ w = l.reverse := fun {E} {Te} he l w => by
      rw [foldDen_start]; simp only [he, exists_eq_left]
      refine (foldDen_foldl (f := fun acc x => x :: acc) (fun a x w => ?_) l [] w).trans ?_
      · exact ⟨fun ⟨b, ⟨h1, h2⟩, h⟩ => by rw [h, h1, h2], fun h => ⟨(x, a), ⟨rfl, rfl⟩, h⟩⟩
      · have : ∀ (l acc : List E.El), l.foldl (fun acc x => x :: acc) acc = l.reverse ++ acc := fun l => by
          induction l with
          | nil => simp
          | cons x l ih => intro acc; simp [ih]
        simp [this]
    have hm : ∀ {A C : Obj} (l : List A.El) (w : List (A.El ⊕ C.El)),
        mapDen (A := A) (B := .sum A C) Core.Rel.inl l w ↔ w = l.map Sum.inl := by
      intro A C l; induction l with
      | nil => intro w; rw [mapDen_all2]; exact ⟨(fun h => by cases h; rfl), fun h => h ▸ .nil⟩
      | cons x l ih =>
        intro w; rw [mapDen_all2]
        refine ⟨fun h => ?_, fun h => h ▸ .cons rfl ((mapDen_all2 _ _ _).1 ((ih _).2 rfl))⟩
        cases h with
        | cons h1 h2 => rw [List.map_cons, h1, (ih _).1 ((mapDen_all2 _ _ _).2 h2)]
    have hc : ∀ {E : Obj} (l : List E.El) (b c : List E.El),
        l.foldl (fun (Q : List E.El → Prop) x c => ∃ b, Q b ∧ (fun (p : E.El × List E.El) ys => ys = p.1 :: p.2) (x, b) c)
          (Eq b) c ↔ c = l.reverse ++ b := by
      intro E l; induction l with
      | nil => intro b c; simp [eq_comm]
      | cons x l ih =>
        intro b c
        rw [List.foldl_cons]
        refine (foldl_pred_start (fun (p : E.El × List E.El) ys => ys = p.1 :: p.2) l _ c).trans ?_
        simp only [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ⟨fun ⟨_, ⟨_, rfl, rfl⟩, h⟩ => h, fun h => ⟨_, ⟨b, rfl, rfl⟩, h⟩⟩
    have hran : ∀ {A B : Obj} (T : _root_.Rel A.El B.El) v, (∃ a, Prim.den (rowOf "ran") B B [⟨A, B, T⟩] a v) ↔
        ∃ a, T a v := fun T v => by
      rw [show rowOf "ran" = ranRow from rfl, Prim.den_ranRow]
      simp [Function.flip_def]
    have he1 : ∀ v, (∃ a, Prim.den (rowOf "ran") (Obj.inst ph σ (Obj.atom .general).arr)
        (Obj.inst ph σ (Obj.atom .general).arr) [⟨Obj.inst ph σ Obj.one, ⟨Obj.inst ph σ (Obj.atom .general).arr,
          Prim.den (rowOf "nil") (Obj.inst ph σ Obj.one) (Obj.inst ph σ (Obj.atom .general).arr) []⟩⟩] a v) ↔ v = [] :=
      fun v => by
        rw [hran, show rowOf "nil" = nilRow from rfl]
        erw [Prim.den_nilRow]
        simp [nilDen, Core.Rel.graph]
        exact fun _ => ⟨()⟩
    have he2 : ∀ v, (∃ a, Prim.den (rowOf "ran") (Obj.inst ph σ (Obj.one.sum (Obj.atom .general).arr))
        (Obj.inst ph σ (Obj.one.sum (Obj.atom .general).arr)) [⟨Obj.inst ph σ Obj.one,
          ⟨Obj.inst ph σ (Obj.one.sum (Obj.atom .general).arr), Core.Rel.inl⟩⟩] a v) ↔ v = Sum.inl () :=
      fun v => by rw [hran]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
    constructor
    · rintro ⟨w, ⟨_, ⟨⟨t, ts⟩, ⟨⟨_, rfl, hin⟩, rv, ⟨_, rfl, hrev⟩, hmap⟩, rfl⟩, hf⟩, hz⟩
      obtain rfl := (hinr _ _).1 hin
      obtain rfl := (hr he1 _ _).1 hrev
      obtain rfl := (hm _ _).1 hmap
      obtain ⟨c, rfl, h⟩ := Iff.mp (foldDen_tagged (e := Eq) (S := fun (p : (Obj.inst ph σ (Obj.atom .general)).El × List (Obj.inst ph σ (Obj.atom .general)).El) ys =>
          ys = p.1 :: p.2) he2
        (fun a p w => by
          simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, Function.flip_def]
          exact ⟨fun ⟨_, ⟨_, h⟩, hw⟩ => hw.trans (congrArg Sum.inr (Sum.inr.inj h)), fun h => ⟨(a, p), ⟨rfl, rfl⟩, h⟩⟩)
        (fun b x w => by
          simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, Function.flip_def]
          exact ⟨fun ⟨_, ⟨_, ⟨h1, h2⟩, h3, h4⟩, hw⟩ => by rw [hw, h3, h4, Sum.inl.inj h2, Sum.inr.inj h1],
            fun h => ⟨(x, b), ⟨(b, x), ⟨rfl, rfl⟩, rfl, rfl⟩, h⟩⟩) _ _ w) hf
      obtain rfl := Sum.inr_injective ((hinr _ _).1 hz)
      simpa using (hc _ _ _).1 h
    · rintro rfl
      exact ⟨Sum.inr (xs ++ ys), ⟨Sum.inr ys :: xs.reverse.map Sum.inl, ⟨(Sum.inr ys, xs.reverse.map Sum.inl),
        ⟨⟨ys, rfl, rfl⟩, xs.reverse, ⟨xs, rfl, (hr he1 _ _).2 rfl⟩, (hm _ _).2 rfl⟩, rfl⟩,
        Iff.mpr (foldDen_tagged (e := Eq) (S := fun (p : (Obj.inst ph σ (Obj.atom .general)).El × List (Obj.inst ph σ (Obj.atom .general)).El) ys =>
          ys = p.1 :: p.2) he2
        (fun a p w => by
          simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, Function.flip_def]
          exact ⟨fun ⟨_, ⟨_, h⟩, hw⟩ => hw.trans (congrArg Sum.inr (Sum.inr.inj h)), fun h => ⟨(a, p), ⟨rfl, rfl⟩, h⟩⟩)
        (fun b x w => by
          simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.inl, Core.Rel.inr, Function.flip_def]
          exact ⟨fun ⟨_, ⟨_, ⟨h1, h2⟩, h3, h4⟩, hw⟩ => by rw [hw, h3, h4, Sum.inl.inj h2, Sum.inr.inj h1],
            fun h => ⟨(x, b), ⟨(b, x), ⟨rfl, rfl⟩, rfl, rfl⟩, h⟩⟩) _ _ _) ⟨xs ++ ys, rfl, (hc _ _ _).2 (by simp)⟩⟩, rfl⟩

end Rel.Lang
