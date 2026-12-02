import Rel.Lang.Laws.AopA5_5
import Rel.Lang.Laws.AopA10_4_Tex
import Rel.Lang.Laws.MssShape
import Rel.Lang.Laws.Cylinder
import Rel.Lang.Laws.AopA5_5_TypeFunctor
import Rel.Lang.PreludeRows

/-! # List as the initial algebra of `1 + E × X`: the right fold's laws (`doc/list-as-fix.zh.typ` §4, LF-2)

`α ⦇h⦈ʳ = G(𝟙,⦇h⦈ʳ) h` at `α = [nil, cons]`, read through its two components, then fusion, the type functor and the
product law the `consNat` calc cites. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- `nil ⦇[e,S]⦈ʳ = e`, at the term the program elaborates: `nil` behind the universe `uni(1)` of its source, which
    `Tm.uni_one_comp` drops. -/
theorem Tm.foldrNil_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} (ρ : Val) :
    (Tm.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)
      (Tm.comp (Tm.nil : Tm .one (.arr E)) (Tm.foldr (Tm.ran e) S))).den ρ = e.den ρ := by
  rw [Tm.uni_one_comp]
  funext u w
  apply propext
  simp only [Tm.nil, Tm.den, Prim.den_nilRow, Core.Rel.comp, Core.Rel.graph, nilDen]
  constructor
  · rintro ⟨xs, rfl, h⟩
    obtain ⟨a, ha⟩ := (foldrDen_empty _ _ w).1 h
    obtain ⟨rfl, m, hm⟩ := (Tm.ran_den' ρ e a w).1 ha
    exact hm
  · intro h
    exact ⟨[], rfl, (foldrDen_empty _ _ w).2 ⟨w, (Tm.ran_den' ρ e w w).2 ⟨rfl, u, h⟩⟩⟩

/-- `cons ⦇[e,S]⦈ʳ = (𝟙×⦇[e,S]⦈ʳ) S`. -/
theorem Tm.foldrCons_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} (ρ : Val) :
    (Tm.comp (Tm.prim (rowOf "cons") : Tm (.prod E (.arr E)) (.arr E)) (Tm.foldr (Tm.ran e) S)).den ρ =
      (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr (Tm.foldr (Tm.ran e) S))) S).den ρ := by
  funext p w
  apply propext
  obtain ⟨x, xs⟩ := p
  simp only [Tm.den, Prim.den_cons, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id]
  constructor
  · rintro ⟨_, rfl, h⟩
    obtain ⟨u, hu, hS⟩ := (foldrDen_cons _ _ _ _ w).1 h
    exact ⟨(x, u), ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, hu⟩⟩, hS⟩
  · rintro ⟨_, ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, hu⟩⟩, hS⟩
    exact ⟨_, rfl, (foldrDen_cons _ _ _ _ w).2 ⟨_, hu, hS⟩⟩

/-- Fusion for the right fold: `⦇[e,S]⦈ʳ T = ⦇[e',S']⦈ʳ` when `e T = e'` and `S T = (𝟙×T) S'`. -/
theorem Tm.foldr_fusion_den {E V W : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} {e' : Tm .one W}
    {S' : Tm (.prod E W) W} {T : Tm V W} (ρ : Val) (he : (Tm.comp e T).den ρ = e'.den ρ)
    (hS : (Tm.comp S T).den ρ = (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr T)) S').den ρ) :
    (Tm.comp (Tm.foldr (Tm.ran e) S) T).den ρ = (Tm.foldr (Tm.ran e') S').den ρ := by
  have he' : e.den ρ ≫ T.den ρ = e'.den ρ := he
  have hS' : S.den ρ ≫ T.den ρ = rprodMap (𝟙 _) (T.den ρ) ≫ S'.den ρ := by
    have h : S.den ρ ≫ T.den ρ = (Tm.pair (.comp .outl .id) (.comp .outr T)).den ρ ≫ S'.den ρ := hS
    rw [pairComp_den] at h; exact h
  show foldrDen ((Tm.ran e).den ρ) (S.den ρ) ≫ T.den ρ = foldrDen ((Tm.ran e').den ρ) (S'.den ρ)
  rw [foldr_eq_hylo, foldr_eq_hylo]
  refine hyloFusion (foldrF E).relator (foldrC E) _ _ (T.den ρ) ?_ (foldrF E).mem
    (fun R S s h t => (foldrF E).mapDen_local R S s h t) (foldrWf E)
  refine Core.Rel.ext fun s w => ?_
  rcases s with u | ⟨x, v⟩
  · constructor
    · rintro ⟨v, hv, hT⟩
      obtain ⟨v', -, rfl, b1, hb1, -⟩ := junc_inl.1 hv
      obtain ⟨rfl, m, hm⟩ := (Tm.ran_den' ρ e b1 _).1 hb1
      have := (Iff.of_eq (congrFun (congrFun he' m) w)).1 ⟨_, hm, hT⟩
      exact ⟨.inl u, Core.Rel.sumMap_inl_inl.2 rfl, junc_inl.2 ⟨w, trivial, rfl, w, (Tm.ran_den' ρ e' w w).2 ⟨rfl, m, this⟩, trivial⟩⟩
    · rintro ⟨t, ht, hh⟩
      rcases t with u' | ⟨x', v'⟩
      · obtain ⟨w', -, rfl, b1, hb1, -⟩ := junc_inl.1 hh
        obtain ⟨rfl, m, hm⟩ := (Tm.ran_den' ρ e' b1 _).1 hb1
        obtain ⟨v, hv, hvT⟩ := (Iff.of_eq (congrFun (congrFun he' m) b1)).2 hm
        exact ⟨v, junc_inl.2 ⟨v, trivial, rfl, v, (Tm.ran_den' ρ e v v).2 ⟨rfl, m, hv⟩, trivial⟩, hvT⟩
      · exact (Core.Rel.sumMap_inl_inr ht).elim
  · constructor
    · rintro ⟨v', hv, hT⟩
      obtain ⟨q, hq, hh'⟩ := (Iff.of_eq (congrFun (congrFun hS' (x, v)) w)).1 ⟨v', junc_inr.1 hv, hT⟩
      exact ⟨.inr q, Core.Rel.sumMap_inr_inr.2 hq, junc_inr.2 hh'⟩
    · rintro ⟨t, ht, hh⟩
      rcases t with u' | q
      · exact (Core.Rel.sumMap_inr_inl ht).elim
      · have hq := (Core.Rel.sumMap_inr_inr (R := 𝟙 Unit) (S := rprodMap (𝟙 E.El) (T.den ρ))).1 ht
        obtain ⟨v1, hv1, hT1⟩ := (Iff.of_eq (congrFun (congrFun hS' (x, v)) w)).2 ⟨q, hq, junc_inr.1 hh⟩
        exact ⟨v1, junc_inr.2 hv1, hT1⟩

/-- `F(S) = ⦇[nil, (S×𝟙)cons]⦈ʳ`: the row `mapRow` is the type functor of the list; the seed `nil` behind `uni(1)`, as
    the program elaborates it. -/
theorem Tm.typeFunctor_den {A B : Obj} {S : Tm A B} (ρ : Val) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S) =
      Tm.den ρ (Tm.foldr (Tm.ran (Tm.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.nil : Tm .one (.arr B))))
        (Tm.comp (Tm.pair (.comp .outl S) (.comp .outr .id)) (Tm.prim (rowOf "cons")))) := by
  have hstep : (Tm.comp (Tm.pair (.comp .outl S) (.comp .outr .id)) (Tm.prim (rowOf "cons") : Tm (.prod B (.arr B)) (.arr B))).den ρ =
      Core.Rel.rprodMap (S.den ρ) (𝟙 _) ≫ graph fun p : Obj.El (.prod B (.arr B)) => p.1 :: p.2 := by
    have hc : (Tm.prim (rowOf "cons") : Tm (.prod B (.arr B)) (.arr B)).den ρ = graph fun p : Obj.El (.prod B (.arr B)) => p.1 :: p.2 := by
      show Prim.den (rowOf "cons") _ _ [] = _
      rw [Prim.den_cons]; funext p q; refine propext ?_
      simp only [Core.Rel.graph]
    rw [Tm.den, pairComp_den, hc]; rfl
  have hL : Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S) = mapDen (S.den ρ) := by
    simp only [Tm.den, Tm.argDen, Prim.den_mapRow]
  rw [hL]
  change mapDen (S.den ρ) = foldrDen _ _
  rw [hstep]
  refine funext fun xs => funext fun w => propext ?_
  unfold mapDen
  refine (foldrDen_congr_inv (I := fun _ => True) (J := fun _ => True) _ _ _ _ ?_ (fun _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => Iff.rfl) xs (fun _ _ => trivial) w)
  intro u
  rw [Tm.ran_seed_iff]
  show (∃ a, graph (fun _ => ([] : List B.El)) a u) ↔
    ∃ t, (Tm.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.nil : Tm .one (.arr B))).den ρ t u
  rw [Tm.uni_one_comp]
  simp only [Tm.nil, Tm.den, Prim.den_nilRow, nilDen]
  exact ⟨fun ⟨_, h⟩ => ⟨(), h⟩, fun ⟨_, h⟩ => ⟨u, h⟩⟩

/-- `(𝟙×B)(A×𝟙) = A×B`, the right side behind the guard `dom A × dom B` the program elaborates. -/
theorem Tm.prodCross_den {P P' Q Q' : Obj} {A : Tm P P'} {B : Tm Q Q'} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr B)) (Tm.pair (.comp .outl A) (.comp .outr .id))) =
      Tm.den ρ (Tm.comp ((Tm.dom A).prodUni (Tm.dom B)) (A.prod B)) := by
  erw [Tm.prodUni_dom_comp_den rfl rfl rfl]
  change _ = (A.prod B).den ρ
  rw [Tm.prod_den]
  change (Tm.pair (.comp .outl .id) (.comp .outr B)).den ρ ≫ (Tm.pair (.comp .outl A) (.comp .outr .id)).den ρ = _
  rw [pairComp_den, pairComp_den, Core.Rel.rprodMap_comp]
  simp only [Tm.den, Core.Rel.id_comp, Core.Rel.comp_id]

/-- `(A×𝟙)(𝟙×B) = A×B`, `Tm.prodCross_den` in the other order. -/
theorem Tm.prodCrossR_den {P P' Q Q' : Obj} {A : Tm P P'} {B : Tm Q Q'} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.pair (.comp .outl A) (.comp .outr .id)) (Tm.pair (.comp .outl .id) (.comp .outr B))) =
      Tm.den ρ (Tm.comp ((Tm.dom A).prodUni (Tm.dom B)) (A.prod B)) := by
  erw [Tm.prodUni_dom_comp_den rfl rfl rfl]
  change _ = (A.prod B).den ρ
  rw [Tm.prod_den]
  change (Tm.pair (.comp .outl A) (.comp .outr .id)).den ρ ≫ (Tm.pair (.comp .outl .id) (.comp .outr B)).den ρ = _
  rw [pairComp_den, pairComp_den, Core.Rel.rprodMap_comp]
  simp only [Tm.den, Core.Rel.id_comp, Core.Rel.comp_id]

/-! ### LF-3b: `zip`, `τ` and `fold1` (§3, §5) -/

/-- `(F(S)×F(T)) zip ⊑ zip F(S×T)`: `zip` truncates to the shorter list and `F` keeps the length, so `S` and `T` move
    along; `S×T` behind the guard `dom S × dom T` the program elaborates. -/
theorem Tm.zipLax2_den {A B C D : Obj} {S : Tm A B} {T : Tm C D} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ (((Tm.pair (.comp .outl ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))
          (.comp .outr ((Tm.prim mapRow : Tm (.arr C) (.arr D)).arg T))) : Tm (.prod (.arr A) (.arr C)) (.prod (.arr B) (.arr D))).comp
        (Tm.prim (rowOf "zip") : Tm (.prod (.arr B) (.arr D)) (.arr (.prod B D)))))
      (Tm.den ρ ((Tm.prim (rowOf "zip") : Tm (.prod (.arr A) (.arr C)) (.arr (.prod A C))).comp
        ((Tm.prim mapRow : Tm (.arr (.prod A C)) (.arr (.prod B D))).arg
          (Tm.comp ((Tm.dom S).prodUni (Tm.dom T)) (S.prod T))))) := by
  refine Core.Rel.le_iff.2 fun ⟨xs, ys⟩ zs h => ?_
  simp only [Tm.prodUni, Tm.dom, Tm.ran, Tm.prod]
  simp only [↓Tm.prodUni_dom_comp_den rfl rfl rfl, Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_zip, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph,
    Core.Rel.id] at h ⊢
  obtain ⟨⟨a, b⟩, ⟨⟨_, rfl, hxs⟩, ⟨_, rfl, hys⟩⟩, rfl⟩ := h
  obtain ⟨hl1, hS⟩ := (mapDen_iff _ _ _).1 hxs
  obtain ⟨hl2, hT⟩ := (mapDen_iff _ _ _).1 hys
  refine ⟨_, rfl, (mapDen_iff _ _ _).2 ⟨by simp [hl1, hl2], fun t ht ht' => ?_⟩⟩
  obtain ⟨h1, h2⟩ := Nat.lt_min.1 (List.length_zip ▸ ht)
  simp only [List.getElem_zip]
  exact ⟨⟨_, rfl, hS t h1 (by omega)⟩, ⟨_, rfl, hT t h2 (by omega)⟩⟩

/-- `(𝟙×F(T)) zip ⊑ zip F(𝟙×T)` as the program elaborates it: `Tm.zipLax2_den` at `S = 𝟙`, `F(𝟙) = 𝟙`. -/
theorem Tm.zipLax_den {A B C : Obj} (ρ : Val) :
    Core.Rel.le
      (Tm.den ρ (((Tm.outl.comp Tm.id : Tm (.prod (.arr A) (.arr B)) (.arr A)).pair
        (Tm.outr.comp ((Tm.prim mapRow : Tm (.arr B) (.arr C)).arg (Tm.var 0 : Tm B C)))).comp
        (Tm.prim (rowOf "zip") : Tm (.prod (.arr A) (.arr C)) (.arr (.prod A C)))))
      (Tm.den ρ ((Tm.prim (rowOf "zip") : Tm (.prod (.arr A) (.arr B)) (.arr (.prod A B))).comp
        ((Tm.prim mapRow : Tm (.arr (.prod A B)) (.arr (.prod A C))).arg
          ((Tm.outl.comp Tm.id : Tm (.prod A B) A).pair (Tm.outr.comp (Tm.var 0 : Tm B C)))))) := by
  have h := Tm.zipLax2_den (S := (Tm.id : Tm A A)) (T := (Tm.var 0 : Tm B C)) ρ
  simp only [Tm.prodUni, Tm.dom, Tm.ran, Tm.prod] at h ⊢
  simp only [↓Tm.prodUni_dom_comp_den rfl rfl rfl, Tm.den, Tm.argDen, Prim.den_mapRow] at h ⊢
  rw [mapDen_id A] at h
  exact h

/-- `τ F(S) = S τ` for any relation `S`: the singleton list of an `S`-image is the `F(S)`-image of the singleton. -/
theorem Tm.tauNat_den {A B : Obj} {S : Tm A B} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.prim (rowOf "τ") : Tm A (.arr A)) ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S)) =
      Tm.den ρ (Tm.comp S (Tm.prim (rowOf "τ") : Tm B (.arr B))) := by
  funext a ys
  apply propext
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_tau, Core.Rel.comp]
  constructor
  · rintro ⟨_, rfl, h⟩
    obtain ⟨hl, hS⟩ := (mapDen_iff _ _ _).1 h
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hl)
    exact ⟨b, hS 0 (by simp) (by simp), rfl⟩
  · rintro ⟨b, hS, rfl⟩
    exact ⟨_, rfl, (mapDen_iff _ _ _).2 ⟨rfl, fun t ht ht' => by simpa using hS⟩⟩

/-- The step of `fold1(w,S)` as the prelude writes it: `((𝟙×inl°) π₁ w ∪ (𝟙×inr°) S) inr`, on `α × (1+β)`. -/
def Tm.fold1Step {A B : Obj} (w : Tm A B) (S : Tm (.prod A B) B) : Tm (.prod A (.sum .one B)) (.sum .one B) :=
  .comp (.join (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inl))) (.comp .outl w))
    (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inr))) S)) .inr

/-- `fold1(w,S) = ⦇[inl, step]⦈ʳ inr°`: the fold into `1+β`, `inl` for the empty list. -/
def Tm.fold1Of {A B : Obj} (w : Tm A B) (S : Tm (.prod A B) B) : Tm (.arr A) B :=
  .comp (.foldr (Tm.ran (Tm.inl : Tm .one (.sum .one B))) (Tm.fold1Step w S)) (.conv .inr)

/-- `fold1(w,S)` as a program elaborates it: the call of the prelude `fold1` (constant `c` at objects `os`) given `w`
    and `S`, its body `fold1Of` at the variables 2, 3, the seed behind `uni(1)` and `w`'s branch bracketed `(P π₁) w`. -/
def Tm.fold1Call {A B : Obj} (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) (w : Tm A B)
    (S : Tm (.prod A B) B) : Tm (.arr A) B :=
  .arg (.arg (.call [2, 3] c cv os
    (.comp (.foldr (Tm.ran (.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.inl : Tm .one (.sum .one B))))
      (.comp (.join (.comp (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inl))) .outl) (.var 2 : Tm A B))
        (.comp (.pair (.comp .outl .id) (.comp .outr (.conv .inr))) (.var 3 : Tm (.prod A B) B))) .inr))
      (.conv .inr))) w) S

/-- The bridge: the elaborated call means `fold1Of`, so a law proved at `fold1Of` holds at every call. -/
theorem Tm.fold1Call_den {A B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj} (ρ : Val) (w : Tm A B)
    (S : Tm (.prod A B) B) : (Tm.fold1Call c cv os w S).den ρ = (Tm.fold1Of w S).den ρ := by
  simp only [Tm.fold1Call, Tm.fold1Of, Tm.fold1Step, Tm.ran, Tm.den, Tm.argDen, Val.args, ↓Tm.uni_one_comp,
    Core.Rel.comp_assoc]
  simp [Val.bind_apply, Val.bind_ne]

/-- `(f×𝟙)` commutes into the step: `(f×𝟙) step(w,S) = step(f w, (f×𝟙) S)`. -/
theorem Tm.fold1Step_map {C A B : Obj} (ρ : Val) (f : Tm C A) (w : Tm A B) (S : Tm (.prod A B) B) :
    Tm.den ρ (Tm.comp (Tm.pair (.comp .outl f) (.comp .outr .id)) (Tm.fold1Step w S)) =
      Tm.den ρ (Tm.fold1Step (Tm.comp f w) (Tm.comp (Tm.pair (.comp .outl f) (.comp .outr .id)) S)) := by
  funext ⟨c, s⟩ v
  apply propext
  simp only [Tm.fold1Step, Tm.den, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id, Core.Rel.union,
    Core.Rel.recip]
  rcases s with u | b0 <;> rcases v with v0 | v1 <;> simp [Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Prod.exists]
  case inl.inr =>
    constructor
    · rintro ⟨a, b, ⟨hf, rfl⟩, ⟨a1, ⟨rfl, x, hx⟩, hw⟩ | ⟨a1, b1, ⟨rfl, hb⟩, _⟩⟩
      · exact ⟨_, hf, hw⟩
      · cases hb
    · rintro ⟨b, hf, hw⟩
      exact ⟨b, _, ⟨hf, rfl⟩, Or.inl ⟨b, ⟨rfl, u, rfl⟩, hw⟩⟩
  case inr.inr =>
    constructor
    · rintro ⟨a, b, ⟨hf, rfl⟩, ⟨a1, ⟨rfl, x, hx⟩, hw⟩ | ⟨a1, b1, ⟨rfl, hb⟩, hS⟩⟩
      · cases hx
      · obtain rfl := Sum.inr.inj hb
        exact ⟨c, _, ⟨rfl, rfl⟩, a, _, ⟨hf, rfl⟩, hS⟩
    · rintro ⟨a, b, ⟨rfl, rfl⟩, a1, b1, ⟨hf, rfl⟩, hS⟩
      exact ⟨a1, Sum.inr _, ⟨hf, rfl⟩, Or.inr ⟨a1, _, ⟨rfl, rfl⟩, hS⟩⟩

/-- `F(f) fold1(w, S) = fold1(f w, (f×𝟙) S)`: `F(f)` is the fold `⦇[nil, (f×𝟙)cons]⦈ʳ` (`typeFunctor`), fused into
    `fold1`'s fold (`foldr_fusion`), `cons ⦇⦈ʳ = (𝟙×⦇⦈ʳ) step` (`foldrCons`) and `step_map` carrying `f×𝟙` through. -/
theorem Tm.fold1Fmap_den {C A B : Obj} {n n' : Lean.Name} {nv nv' : Option Lean.Name} {os os' : List Obj}
    {f : Tm C A} {w : Tm A B} {S : Tm (.prod A B) B} (ρ : Val) :
    Tm.den ρ (Tm.comp ((Tm.prim mapRow : Tm (.arr C) (.arr A)).arg f) (Tm.fold1Call n nv os w S)) =
      Tm.den ρ (Tm.fold1Call n' nv' os' (Tm.comp f w) (Tm.comp (Tm.pair (.comp .outl f) (.comp .outr .id)) S)) := by
  change Tm.den ρ _ ≫ (Tm.fold1Call n nv os w S).den ρ = _
  rw [Tm.fold1Call_den, Tm.fold1Call_den]
  have key : Tm.den ρ (Tm.comp ((Tm.prim mapRow : Tm (.arr C) (.arr A)).arg f)
        (Tm.foldr (Tm.ran (Tm.inl : Tm .one (.sum .one B))) (Tm.fold1Step w S))) =
      Tm.den ρ (Tm.foldr (Tm.ran (Tm.inl : Tm .one (.sum .one B)))
        (Tm.fold1Step (Tm.comp f w) (Tm.comp (Tm.pair (.comp .outl f) (.comp .outr .id)) S))) := by
    have h1 := Tm.typeFunctor_den (S := f) ρ
    change Tm.den ρ _ ≫ Tm.den ρ _ = _
    rw [h1]
    refine Tm.foldr_fusion_den (e := Tm.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.nil : Tm .one (.arr A)))
      (e' := (Tm.inl : Tm .one (.sum .one B)))
      (S := Tm.comp (Tm.pair (.comp .outl f) (.comp .outr .id)) (Tm.prim (rowOf "cons")))
      (T := Tm.foldr (Tm.ran (Tm.inl : Tm .one (.sum .one B))) (Tm.fold1Step w S)) ρ
      ((Core.Rel.comp_assoc _ _ _).trans
        (Tm.foldrNil_den (E := A) (e := (Tm.inl : Tm .one (.sum .one B))) (S := Tm.fold1Step w S) ρ)) ?_
    have hc := Tm.foldrCons_den (E := A) (e := (Tm.inl : Tm .one (.sum .one B))) (S := Tm.fold1Step w S) ρ
    have hm := Tm.fold1Step_map ρ f w S
    change (Tm.den ρ _ ≫ Tm.den ρ _) ≫ Tm.den ρ _ = Tm.den ρ _ ≫ Tm.den ρ _
    rw [Core.Rel.comp_assoc]
    change _ ≫ Tm.den ρ _ = _ at hc
    rw [hc, ← hm]
    show Tm.den ρ _ ≫ (Tm.den ρ _ ≫ Tm.den ρ _) = Tm.den ρ _ ≫ (Tm.den ρ _ ≫ Tm.den ρ _)
    rw [pairComp_den, pairComp_den, pairComp_den, pairComp_den, ← Core.Rel.comp_assoc, ← Core.Rel.comp_assoc]
    congr 1
    rw [Core.Rel.rprodMap_comp, Core.Rel.rprodMap_comp]
    simp only [Tm.den, Core.Rel.id_comp, Core.Rel.comp_id]
  change Tm.den ρ _ ≫ (Tm.den ρ _ ≫ Tm.den ρ _) = Tm.den ρ _ ≫ Tm.den ρ _
  rw [← Core.Rel.comp_assoc]
  exact congrArg (· ≫ _) key

/-- `fold1(w, S) ⊑ fold1(w', S') T` when `w ⊑ w' T` and `(𝟙×T) S ⊑ S' T`: `tex_fusion` along `inl° inl ∪ inr° T inr`,
    the sum functor `1+T`, which meets `inr°` as `(1+T) inr° = inr° T`. -/
theorem Tm.fold1Lax_den {A B B' : Obj} {n n' : Lean.Name} {nv nv' : Option Lean.Name} {os os' : List Obj}
    {w : Tm A B} {S : Tm (.prod A B) B} {w' : Tm A B'}
    {S' : Tm (.prod A B') B'} {T : Tm B' B} (ρ : Val)
    (hw : (Tm.den ρ w) ⊑ (Tm.comp w' T).den ρ)
    (hS : (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr T)) S).den ρ ⊑ (Tm.comp S' T).den ρ) :
    (Tm.fold1Call n nv os w S).den ρ ⊑ (Tm.comp (Tm.fold1Call n' nv' os' w' S') T).den ρ := by
  change (Tm.fold1Call n nv os w S).den ρ ⊑ (Tm.fold1Call n' nv' os' w' S').den ρ ≫ T.den ρ
  rw [Tm.fold1Call_den, Tm.fold1Call_den]
  have hx := Tm.tex_fusion_den (e := (Tm.inl : Tm .one (.sum .one B))) (S := Tm.fold1Step w S)
    (e' := (Tm.inl : Tm .one (.sum .one B'))) (S' := Tm.fold1Step w' S')
    (R := Tm.join (.comp (.conv .inl) (.comp .id .inl)) (.comp (.conv .inr) (.comp T .inr))) ρ ?_ ?_
  · refine Core.Rel.le_iff.2 fun xs b h => ?_
    obtain ⟨v, hv, hb⟩ := h
    obtain ⟨v', hv', hR⟩ := Core.Rel.le_iff.1 hx xs v hv
    rcases v with u | v1
    · simp [Tm.den, Core.Rel.recip, Core.Rel.inr, Core.Rel.graph] at hb
    rcases v' with u' | c
    · simp [Tm.den, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph] at hR
    · simp [Tm.den, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph] at hR hb
      subst hb
      simp only [Tm.fold1Of, Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inr]
      exact ⟨c, ⟨_, hv', rfl⟩, hR⟩
  · refine Core.Rel.le_iff.2 fun u x h => ?_
    simp at h
    subst h
    simp [Tm.den, Core.Rel.inl, Core.Rel.recip, Core.Rel.graph]
    exact Or.inl ⟨u, u, rfl⟩
  · refine Core.Rel.le_iff.2 fun ⟨d, c⟩ v h => ?_
    simp only [Tm.fold1Step, Tm.den, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id, Core.Rel.union,
      Core.Rel.recip] at h ⊢
    rcases c with u0 | c0 <;> simp [Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Prod.exists] at h ⊢
    · obtain ⟨a, b, ⟨rfl, u1, rfl⟩, b1, hcase, rfl⟩ := h
      rcases hcase with ⟨a1, ⟨rfl, b2, hb⟩, hw0⟩ | ⟨a1, b2, ⟨rfl, hb⟩, _⟩
      · obtain ⟨b', hw', hT⟩ := Core.Rel.le_iff.1 hw a b1 hw0
        exact ⟨Sum.inr b', ⟨b', hw', rfl⟩, Or.inr ⟨b', rfl, b1, hT, rfl⟩⟩
      · cases hb
    · obtain ⟨a, b, ⟨rfl, b0, hT0, rfl⟩, b1, hcase, rfl⟩ := h
      rcases hcase with ⟨a1, ⟨rfl, b2, hb⟩, _⟩ | ⟨a1, b2, ⟨rfl, hb⟩, hS0⟩
      · cases hb
      · obtain rfl := Sum.inr.inj hb
        have hp : (Tm.pair (.comp .outl .id) (.comp .outr T) : Tm (A.prod B') (A.prod B)).den ρ (a, c0) (a, b0) := by
          simp only [Tm.den, Core.Rel.rpair, Core.Rel.comp, Core.Rel.graph, Core.Rel.id]
          exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, hT0⟩⟩
        obtain ⟨v1, hS', hT1⟩ := Core.Rel.le_iff.1 hS (a, c0) b1 ⟨(a, b0), hp, hS0⟩
        exact ⟨Sum.inr v1, ⟨v1, ⟨a, c0, ⟨rfl, rfl⟩, hS'⟩, rfl⟩, Or.inr ⟨v1, rfl, b1, hT1, rfl⟩⟩

/-- `fold1Lax_den` with its two premises read as the one `NE(𝟙,T) [w,S] ⊑ [w',S'] T` (`NE(𝟙,T) = 𝟙+(𝟙×T)`,
    `NE(A,X) = A + A×X`): its `inl` and `inr` components are `w ⊑ w' T` and `(𝟙×T) S ⊑ S' T`. -/
theorem Tm.nonEmptyLax_den {A B B' : Obj} {n n' : Lean.Name} {nv nv' : Option Lean.Name} {os os' : List Obj}
    {w : Tm A B} {S : Tm (.prod A B) B} {w' : Tm A B'} {S' : Tm (.prod A B') B'} {T : Tm B' B} (ρ : Val)
    (h : (Tm.comp (Tm.join (.comp (.conv .inl) (.comp .id .inl))
          (.comp (.conv .inr) (.comp (Tm.pair (.comp .outl .id) (.comp .outr T)) .inr)))
        (Tm.join (.comp (.conv .inl) w) (.comp (.conv .inr) S))).den ρ ⊑
      (Tm.comp (Tm.join (.comp (.conv .inl) w') (.comp (.conv .inr) S')) T).den ρ) :
    (Tm.fold1Call n nv os w S).den ρ ⊑ (Tm.comp (Tm.fold1Call n' nv' os' w' S') T).den ρ := by
  refine Tm.fold1Lax_den ρ ?_ ?_
  · refine Core.Rel.le_iff.2 fun a b hab => ?_
    obtain ⟨x, hx, hT⟩ := Core.Rel.le_iff.1 h (Sum.inl a) b
      ⟨Sum.inl a, by simp [Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Core.Rel.id],
        by simp [Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, hab]⟩
    simp [Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph] at hx ⊢
    exact ⟨x, hx, hT⟩
  · refine Core.Rel.le_iff.2 fun ⟨a, c⟩ b hab => ?_
    simp only [Tm.den, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id] at hab
    obtain ⟨⟨a1, b1⟩, ⟨⟨_, ha, ha1⟩, ⟨_, hc, hT0⟩⟩, hS0⟩ := hab
    obtain ⟨x, hx, hT⟩ := Core.Rel.le_iff.1 h (Sum.inr (a, c)) b
      ⟨Sum.inr (a1, b1), by
        simp [Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Core.Rel.rpair,
          Core.Rel.id]
        subst ha hc; exact ⟨ha1, hT0⟩,
        by simp [Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, hS0]⟩
    simp [Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph] at hx ⊢
    exact ⟨x, hx, hT⟩

/-! ### LF-4c: `fold1` is the unique solution of its equation, and lives on the non-empty lists -/

/-- The step of `fold1` at `(a, u)`: `inl` (the empty tail) meets `w`, `inr c` meets `S`, and the result is `inr`. -/
theorem Tm.fold1Step_iff {A B : Obj} (ρ : Val) (w : Tm A B) (S : Tm (.prod A B) B) (a : A.El)
    (u v : (Obj.sum .one B).El) :
    (Tm.fold1Step w S).den ρ (a, u) v ↔ ∃ b, v = Sum.inr b ∧
      ((∃ x, u = Sum.inl x) ∧ w.den ρ a b ∨ ∃ c, u = Sum.inr c ∧ S.den ρ (a, c) b) := by
  simp only [Tm.fold1Step, Tm.den, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id, Core.Rel.union,
    Core.Rel.recip]
  simp [Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Prod.exists]
  constructor
  · rintro ⟨b, (⟨a1, ⟨rfl, hx⟩, hw⟩ | ⟨a1, c, ⟨rfl, rfl⟩, hS⟩), rfl⟩
    · exact ⟨b, rfl, Or.inl ⟨hx, hw⟩⟩
    · exact ⟨b, rfl, Or.inr ⟨c, rfl, hS⟩⟩
  · rintro ⟨b, rfl, ⟨hx, hw⟩ | ⟨c, rfl, hS⟩⟩
    · exact ⟨b, Or.inl ⟨a, ⟨rfl, hx⟩, hw⟩, rfl⟩
    · exact ⟨b, Or.inr ⟨a, c, ⟨rfl, rfl⟩, hS⟩, rfl⟩

/-- The fold into `1 + B` reaches `inl` exactly on the empty list. -/
theorem Tm.fold1F_inl {A B : Obj} (ρ : Val) (w : Tm A B) (S : Tm (.prod A B) B) (ys : List A.El) (x : Unit) :
    foldrDen (Tm.den ρ (Tm.ran (Tm.inl : Tm .one (.sum .one B)))) (Tm.den ρ (Tm.fold1Step w S)) ys (Sum.inl x) ↔
      ys = [] := by
  cases ys with
  | nil =>
    exact ⟨fun _ => rfl, fun _ => (foldrDen_empty _ _ _).2 ⟨_, (Tm.ran_den' ρ _ _ _).2 ⟨rfl, x, rfl⟩⟩⟩
  | cons a ys =>
    refine ⟨fun h => ?_, fun h => nomatch h⟩
    obtain ⟨u, -, hs⟩ := (foldrDen_cons _ _ _ _ _).1 h
    obtain ⟨b, hb, -⟩ := (Tm.fold1Step_iff ρ w S a u _).1 hs
    cases hb

/-- `fold1(w,S)` has no image on `[]`. -/
theorem Tm.fold1Of_nil {A B : Obj} (ρ : Val) (w : Tm A B) (S : Tm (.prod A B) B) (b : B.El) :
    ¬ (Tm.fold1Of w S).den ρ [] b := by
  simp only [Tm.fold1Of, Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inr, Core.Rel.graph]
  rintro ⟨v, hv, rfl⟩
  obtain ⟨a, ha⟩ := (foldrDen_empty _ _ _).1 hv
  obtain ⟨rfl, m, hm⟩ := (Tm.ran_den' ρ _ a _).1 ha
  simp [Tm.den, Core.Rel.inl, Core.Rel.graph] at hm

/-- `fold1(w,S)` on `a :: ys`: `ys` empty and `w a`, or a `fold1` of `ys` and `S` of `(a, c)`. -/
theorem Tm.fold1Of_cons {A B : Obj} (ρ : Val) (w : Tm A B) (S : Tm (.prod A B) B) (a : A.El) (ys : List A.El) (b : B.El) :
    (Tm.fold1Of w S).den ρ (a :: ys) b ↔
      (ys = [] ∧ w.den ρ a b) ∨ ∃ c, (Tm.fold1Of w S).den ρ ys c ∧ S.den ρ (a, c) b := by
  simp only [Tm.fold1Of, Tm.den, Core.Rel.comp, Core.Rel.recip, Core.Rel.inr, Core.Rel.graph]
  constructor
  · rintro ⟨_, hF, rfl⟩
    obtain ⟨u, hu, hs⟩ := (foldrDen_cons _ _ _ _ _).1 hF
    obtain ⟨b', hb', (⟨⟨x, rfl⟩, hw⟩ | ⟨c, rfl, hS⟩)⟩ := (Tm.fold1Step_iff ρ w S a u _).1 hs
    · obtain rfl := Sum.inr.inj hb'
      exact Or.inl ⟨(Tm.fold1F_inl ρ w S ys x).1 hu, hw⟩
    · obtain rfl := Sum.inr.inj hb'
      exact Or.inr ⟨c, ⟨_, hu, rfl⟩, hS⟩
  · rintro (⟨rfl, hw⟩ | ⟨c, ⟨_, hc, rfl⟩, hS⟩)
    · exact ⟨_, (foldrDen_cons _ _ _ _ _).2 ⟨Sum.inl (), (Tm.fold1F_inl ρ w S [] ()).2 rfl,
        (Tm.fold1Step_iff ρ w S a _ _).2 ⟨b, rfl, Or.inl ⟨⟨(), rfl⟩, hw⟩⟩⟩, rfl⟩
    · exact ⟨_, (foldrDen_cons _ _ _ _ _).2 ⟨Sum.inr c, hc,
        (Tm.fold1Step_iff ρ w S a _ _).2 ⟨b, rfl, Or.inr ⟨c, rfl, hS⟩⟩⟩, rfl⟩

/-- `nonEmpty fold1(w,S) = fold1(w,S)`: `fold1` has no image on `[]`. -/
theorem Tm.fold1NonEmpty_den {A B : Obj} {osN : List Obj} {n : Lean.Name} {nv : Option Lean.Name} {os : List Obj}
    {w : Tm A B} {S : Tm (.prod A B) B} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.nonEmptyCall A osN) (Tm.fold1Call n nv os w S)) = Tm.den ρ (Tm.fold1Call n nv os w S) := by
  change Tm.den ρ _ ≫ (Tm.fold1Call n nv os w S).den ρ = _
  rw [Tm.fold1Call_den]
  funext xs b
  apply propext
  change (∃ ys, (Tm.nonEmptyCall A osN).den ρ xs ys ∧ _) ↔ _
  constructor
  · rintro ⟨ys, hn, h⟩
    obtain ⟨rfl, -⟩ := (Tm.nonEmptyCall_den ρ _ _).1 hn
    exact h
  · intro h
    cases xs with
    | nil => exact absurd h (Tm.fold1Of_nil ρ w S b)
    | cons a ys => exact ⟨_, (Tm.nonEmptyCall_den ρ _ _).2 ⟨rfl, by simp⟩, h⟩

/-- `τ fold1(w,S) = w`: the singleton `[a]` has no tail to recurse on. -/
theorem Tm.fold1Tau_den {A B : Obj} {n : Lean.Name} {nv : Option Lean.Name} {os : List Obj} {w : Tm A B}
    {S : Tm (.prod A B) B} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.prim (rowOf "τ") : Tm A (.arr A)) (Tm.fold1Call n nv os w S)) = Tm.den ρ w := by
  change Tm.den ρ _ ≫ (Tm.fold1Call n nv os w S).den ρ = _
  rw [Tm.fold1Call_den]
  have ht : Tm.den ρ (Tm.prim (rowOf "τ") : Tm A (.arr A)) = fun a Y => Y = [a] := Prim.den_tau
  change Tm.den ρ (Tm.prim (rowOf "τ") : Tm A (.arr A)) ≫ _ = _
  rw [ht]
  funext a b
  apply propext
  constructor
  · rintro ⟨_, rfl, h⟩
    rcases (Tm.fold1Of_cons ρ w S a [] b).1 h with ⟨-, hw⟩ | ⟨c, hc, -⟩
    · exact hw
    · exact absurd hc (Tm.fold1Of_nil ρ w S c)
  · intro hw
    exact ⟨[a], rfl, (Tm.fold1Of_cons ρ w S a [] b).2 (Or.inl ⟨rfl, hw⟩)⟩

/-- `(𝟙×nonEmpty) cons fold1(w,S) = (𝟙×fold1(w,S)) S`: the tail's `fold1` already forces it non-empty. -/
theorem Tm.fold1Cons_den {A B : Obj} {osN : List Obj} {n : Lean.Name} {nv : Option Lean.Name} {os : List Obj}
    {w : Tm A B} {S : Tm (.prod A B) B} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr (Tm.nonEmptyCall A osN)))
      (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A))) (Tm.fold1Call n nv os w S)) =
    Tm.den ρ (Tm.comp (Tm.pair (.comp .outl .id) (.comp .outr (Tm.fold1Call n nv os w S))) S) := by
  change Tm.den ρ _ ≫ (Tm.fold1Call n nv os w S).den ρ =
    rpair (Tm.den ρ (.comp .outl .id)) (Tm.den ρ .outr ≫ (Tm.fold1Call n nv os w S).den ρ) ≫ Tm.den ρ S
  rw [Tm.fold1Call_den]
  funext p b
  apply propext
  obtain ⟨a, ys⟩ := p
  have hc : Tm.den ρ (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A)) =
      graph fun p : Obj.El (.prod A (.arr A)) => p.1 :: p.2 := by
    show Prim.den (rowOf "cons") _ _ [] = _
    rw [Prim.den_cons]; funext p q; refine propext ?_
    simp only [Core.Rel.graph]
  change ((Tm.den ρ (Tm.pair (.comp .outl .id) (.comp .outr (Tm.nonEmptyCall A osN))) ≫
    Tm.den ρ (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A))) ≫ Tm.den ρ (Tm.fold1Of w S)) (a, ys) b ↔
    (Tm.den ρ (Tm.pair (.comp .outl .id) (.comp .outr (Tm.fold1Of w S))) ≫ Tm.den ρ S) (a, ys) b
  rw [hc]
  simp only [Tm.den, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.id]
  constructor
  · rintro ⟨z, ⟨q, ⟨⟨x, hx, h1⟩, ⟨y, hy, hne⟩⟩, hz⟩, hF⟩
    obtain ⟨hq, hlen⟩ := (Tm.nonEmptyCall_den ρ _ _).1 hne
    subst hz
    rcases (Tm.fold1Of_cons ρ w S q.1 q.2 b).1 hF with ⟨h0, -⟩ | ⟨c, hc, hS⟩
    · rw [← hq, h0] at hlen
      exact absurd hlen (by simp)
    · exact ⟨(q.1, c), ⟨⟨x, hx, h1⟩, ⟨q.2, hq.trans hy, hc⟩⟩, hS⟩
  · rintro ⟨⟨p1, p2⟩, ⟨⟨x, hx, h1⟩, ⟨y, hy, hF⟩⟩, hS⟩
    have hx' : p1 = a := h1.symm.trans hx
    subst hx'; subst hy
    exact ⟨_, ⟨(p1, y), ⟨⟨p1, rfl, rfl⟩, ⟨y, rfl, (Tm.nonEmptyCall_den ρ _ _).2 ⟨rfl, by
      cases y with
      | nil => exact absurd hF (Tm.fold1Of_nil ρ w S _)
      | cons _ _ => simp⟩⟩⟩, rfl⟩,
      (Tm.fold1Of_cons ρ w S p1 y b).2 (Or.inr ⟨p2, hF, hS⟩)⟩

/-- `fold1(w,S)` is the one solution of `X = τ° w ∪ cons° (𝟙×X) S` (the form of `Tm.foldrUP_den`): by induction on the list. -/
theorem Tm.fold1UP_den {A B : Obj} {n : Lean.Name} {nv : Option Lean.Name} {os : List Obj} {w : Tm A B}
    {S : Tm (.prod A B) B} {X : Tm (.arr A) B}
    (ρ : Val)
    (h : X.den ρ = (Tm.join (.comp (.conv (.comp .id (Tm.prim (rowOf "τ") : Tm A (.arr A)))) w)
      (.comp (.comp (.prim (rowOf "uncons")) (.pair (.comp .outl .id) (.comp .outr X))) S)).den ρ) :
    X.den ρ = (Tm.fold1Call n nv os w S).den ρ := by
  rw [Tm.fold1Call_den]
  have hp : ∀ xs b, X.den ρ xs b ↔ (∃ a, xs = [a] ∧ w.den ρ a b) ∨
      ∃ a ys c, xs = a :: ys ∧ X.den ρ ys c ∧ S.den ρ (a, c) b := by
    intro xs b
    refine (Iff.of_eq (congrFun (congrFun h xs) b)).trans ?_
    simp only [Tm.den, Core.Rel.union, Core.Rel.comp, Core.Rel.recip, Core.Rel.id, Prim.den_tau, Prim.den_uncons,
      Core.Rel.rpair, Core.Rel.graph]
    constructor
    · rintro (⟨b1, ⟨b', h1, hxs⟩, hw⟩ | ⟨⟨a, c⟩, ⟨q, hxs, ⟨_, rfl, h1⟩, ⟨_, rfl, hX⟩⟩, hS⟩)
      · subst h1
        exact Or.inl ⟨b1, hxs, hw⟩
      · exact Or.inr ⟨a, q.2, c, by rw [hxs]; exact congrArg (· :: q.2) h1, hX, hS⟩
    · rintro (⟨a, hxs, hw⟩ | ⟨a, ys, c, hxs, hX, hS⟩)
      · exact Or.inl ⟨a, ⟨a, rfl, hxs⟩, hw⟩
      · exact Or.inr ⟨(a, c), ⟨(a, ys), hxs, ⟨a, rfl, rfl⟩, ⟨ys, rfl, hX⟩⟩, hS⟩
  have key : ∀ xs b, X.den ρ xs b ↔ (Tm.fold1Of w S).den ρ xs b := by
    intro xs
    induction xs with
    | nil =>
      intro b
      refine ⟨fun hx => ?_, fun hF => absurd hF (Tm.fold1Of_nil ρ w S b)⟩
      rcases (hp [] b).1 hx with ⟨a, ha, -⟩ | ⟨a, ys, c, ha, -⟩ <;> cases ha
    | cons a ys ih =>
      intro b
      rw [hp, Tm.fold1Of_cons]
      constructor
      · rintro (⟨a', hxs, hw⟩ | ⟨a', ys', c, hxs, hX, hS⟩)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
          exact Or.inl ⟨rfl, hw⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
          exact Or.inr ⟨c, (ih c).1 hX, hS⟩
      · rintro (⟨rfl, hw⟩ | ⟨c, hF, hS⟩)
        · exact Or.inl ⟨a, rfl, hw⟩
        · exact Or.inr ⟨a, ys, c, rfl, (ih c).2 hF, hS⟩
  exact funext fun xs => funext fun b => propext (key xs b)

/-- `All2 R` of an append splits along it. -/
theorem All2.split_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {w : List β}, All2 R (l₁ ++ l₂) w → ∃ w₁ w₂, w = w₁ ++ w₂ ∧ All2 R l₁ w₁ ∧ All2 R l₂ w₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ w h; exact ⟨[], w, rfl, .nil, by simpa using h⟩
  | cons x l ih =>
    intro l₂ w h
    cases h with
    | cons h1 h2 =>
      obtain ⟨w₁, w₂, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: w₁, w₂, rfl, .cons h1 h3, h4⟩

/-- `(F(S)×F(S)) cat = cat F(S)`: `cat` is natural. -/
theorem Tm.catNat_den {A B : Obj} {S : Tm A B} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.pair (.comp .outl ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))
        (.comp .outr ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))) (Tm.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))) =
      Tm.den ρ (Tm.comp (Tm.prim (rowOf "cat") : Tm (.prod (.arr A) (.arr A)) (.arr A)) ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S)) := by
  funext p w
  apply propext
  obtain ⟨xs, ys⟩ := p
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_cat, Core.Rel.comp, Core.Rel.rpair, Core.Rel.graph]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩, rfl⟩
    exact ⟨_, rfl, (mapDen_all2 _ _ _).2 (All2.append ((mapDen_all2 _ _ _).1 h1) ((mapDen_all2 _ _ _).1 h2))⟩
  · rintro ⟨_, rfl, h⟩
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := All2.split_append ((mapDen_all2 _ _ _).1 h)
    exact ⟨(w₁, w₂), ⟨⟨_, rfl, (mapDen_all2 _ _ _).2 h1⟩, ⟨_, rfl, (mapDen_all2 _ _ _).2 h2⟩⟩, rfl⟩

/-- `concat = ⦇[nil, cat]⦈`: the row `concat` is the left fold of the row `cat` from the seed `ran(nil)` the prelude
    elaborates (a coreflexive on `[]`); `foldDen` asks only that the seed have a source, so it agrees with `nil`. -/
theorem Tm.concatFold_den {B : Obj} (ρ : Val) :
    Tm.den ρ (Tm.fold (Tm.ran (Tm.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.nil : Tm .one (.arr B))))
      (Tm.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))) =
      Tm.den ρ (Tm.prim (rowOf "concat") : Tm (.arr (.arr B)) (.arr B)) := by
  funext xss ys
  apply propext
  refine Iff.trans ?_ (Tm.concatDef_row ρ xss ys)
  simp only [Tm.concatDef, Tm.den]
  rw [foldDen_iff, foldDen_iff]
  refine exists_congr fun l => exists_congr fun hl => and_congr_left' ?_
  simp only [Tm.ran_den', Tm.nil, Tm.den, Prim.den_nilRow, nilDen, Core.Rel.graph]
  simp [Core.Rel.comp, Core.Rel.recip, Core.Rel.graph]
  exact fun _ => ⟨⟨0, by simp⟩, trivial⟩

/-! ### The pieces of `listFix.up` and `down` under the list map: each moves positions only, so `F(S)` passes it -/

private theorem Tm.mapAll2 {A B : Obj} {S : Tm A B} (ρ : Val) (xs ys) :
    Tm.den ρ ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S) xs ys ↔ All2 (S.den ρ) xs ys := by
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow]; exact mapDen_all2 _ xs ys

/-- `X 𝟙 = 𝟙 X`. -/
theorem Tm.idComm_den {A B : Obj} {X : Tm A B} (ρ : Val) : Tm.den ρ (X.comp .id) = Tm.den ρ (Tm.id.comp X) := by
  simp only [Tm.den, Core.Rel.comp_id, Core.Rel.id_comp]

/-- `F(S) at(0) ⊑ at(0) S`. -/
theorem Tm.headLax_den {A B : Obj} {S : Tm A B} (ρ : Val) :
    Core.Rel.le (Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S).comp Tm.headAt))
      (Tm.den ρ ((Tm.headAt : Tm (.arr A) A).comp S)) := by
  refine Core.Rel.le_iff.2 fun xs b ⟨ys, hxy, hb⟩ => ?_
  obtain ⟨hl, rfl⟩ := (Tm.headAt_den ρ ys b).1 hb
  cases (Tm.mapAll2 ρ xs ys).1 hxy with
  | nil => simp at hl
  | cons hab _ => exact ⟨_, (Tm.headAt_den ρ _ _).2 ⟨by simp, rfl⟩, by simpa using hab⟩

/-- `F(S) drop(1) ⊑ drop(1) F(S)`. -/
theorem Tm.dropOneLax_den {A B : Obj} {S : Tm A B} {c c' : Lean.Name} {cv cv' : Option Lean.Name}
    {os os' : List Obj} {k k' : Nat} (ρ : Val) :
    Core.Rel.le (Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S).comp
        (Tm.cutLit B c cv os k .outr .outl ["0100000000000000010000000000000000000000000000000100000000000000",
          "000000000000008001000000000000000a0000000000000000"])))
      (Tm.den ρ ((Tm.cutLit A c' cv' os' k' .outr .outl ["0100000000000000010000000000000000000000000000000100000000000000",
          "000000000000008001000000000000000a0000000000000000"]).comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))) := by
  refine Core.Rel.le_iff.2 fun xs zs ⟨ys, hxy, hz⟩ => ?_
  obtain ⟨a, rfl⟩ := (Tm.cutLit_dropOne ρ k ys zs).1 hz
  cases (Tm.mapAll2 ρ xs _).1 hxy with
  | cons _ h => exact ⟨_, (Tm.cutLit_dropOne ρ k' _ _).2 ⟨_, rfl⟩, (Tm.mapAll2 ρ _ _).2 h⟩

/-- `F(S) drop(-1) ⊑ drop(-1) F(S)`. -/
theorem Tm.dropLastLax_den {A B : Obj} {S : Tm A B} {c c' : Lean.Name} {cv cv' : Option Lean.Name}
    {os os' : List Obj} {k k' : Nat} (ρ : Val) :
    Core.Rel.le (Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S).comp
        (Tm.cutLit B c cv os k .outr .outl ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
          "000000000000008001000000000000000a0000000000000000"])))
      (Tm.den ρ ((Tm.cutLit A c' cv' os' k' .outr .outl ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
          "000000000000008001000000000000000a0000000000000000"]).comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))) := by
  refine Core.Rel.le_iff.2 fun xs zs ⟨ys, hxy, hz⟩ => ?_
  obtain ⟨a, rfl⟩ := (Tm.cutLit_dropLast ρ k ys zs).1 hz
  obtain ⟨ws, d, rfl, h, -⟩ := All2.snoc_right ((Tm.mapAll2 ρ xs _).1 hxy)
  exact ⟨ws, (Tm.cutLit_dropLast ρ k' _ _).2 ⟨d, rfl⟩, (Tm.mapAll2 ρ _ _).2 h⟩

/-- `F(S) take(-1) ⊑ take(-1) F(S)`. -/
theorem Tm.takeLastLax_den {A B : Obj} {S : Tm A B} {c c' : Lean.Name} {cv cv' : Option Lean.Name}
    {os os' : List Obj} {k k' : Nat} (ρ : Val) :
    Core.Rel.le (Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S).comp
        (Tm.cutLit B c cv os k .outl .outr ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
          "000000000000008001000000000000000a0000000000000000"])))
      (Tm.den ρ ((Tm.cutLit A c' cv' os' k' .outl .outr ["ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff",
          "000000000000008001000000000000000a0000000000000000"]).comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))) := by
  refine Core.Rel.le_iff.2 fun xs zs ⟨ys, hxy, hz⟩ => ?_
  obtain ⟨bs, a, rfl, rfl⟩ := (Tm.cutLit_takeLast ρ k ys zs).1 hz
  obtain ⟨ws, d, rfl, -, h⟩ := All2.snoc_right ((Tm.mapAll2 ρ xs _).1 hxy)
  exact ⟨[d], (Tm.cutLit_takeLast ρ k' _ _).2 ⟨ws, d, rfl, rfl⟩, (Tm.mapAll2 ρ _ _).2 (.cons h .nil)⟩

/-- `⟨X F(S), Y F(S)⟩ cat = ⟨X, Y⟩ cat F(S)`: `catNat` after a fork. -/
theorem Tm.catFork_den {A B C : Obj} {X Y : Tm C (.arr A)} {S : Tm A B} (ρ : Val) :
    Tm.den ρ (Tm.comp (Tm.pair (X.comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))
        (Y.comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S))) (Tm.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))) =
      Tm.den ρ (((Tm.pair X Y).comp (Tm.prim (rowOf "cat") : Tm (.prod (.arr A) (.arr A)) (.arr A))).comp
        ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg S)) := by
  funext x w
  apply propext
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, Prim.den_cat, Core.Rel.comp, Core.Rel.rpair]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨xs, hx, h1⟩, ⟨ys, hy, h2⟩⟩, rfl⟩
    exact ⟨_, ⟨(xs, ys), ⟨hx, hy⟩, rfl⟩,
      (mapDen_all2 _ _ _).2 (All2.append ((mapDen_all2 _ _ _).1 h1) ((mapDen_all2 _ _ _).1 h2))⟩
  · rintro ⟨_, ⟨⟨xs, ys⟩, ⟨hx, hy⟩, rfl⟩, h⟩
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := All2.split_append ((mapDen_all2 _ _ _).1 h)
    exact ⟨(w₁, w₂), ⟨⟨xs, hx, (mapDen_all2 _ _ _).2 h1⟩, ⟨ys, hy, (mapDen_all2 _ _ _).2 h2⟩⟩, rfl⟩

/-! ### The non-empty list `L⁺(A)`: the laws of its rows `toList`, `toNonEmpty`, `α` that `listFix`'s calcs cite -/

/-- `toList° = toNonEmpty`: the two rows are one relation read both ways. -/
theorem toListConv_den {A : Obj} (ρ : Val) :
    (Tm.conv (Tm.comp .id (.prim toListRow : Tm (.nonEmpty A) (.arr A)))).den ρ =
      (Tm.prim toNonEmptyRow : Tm (.arr A) (.nonEmpty A)).den ρ := by
  simp only [Tm.den, Prim.den_toListRow, Prim.den_toNonEmptyRow, Core.Rel.id_comp]

theorem toNonEmptyConv_den {A : Obj} (ρ : Val) :
    (Tm.conv (Tm.comp .id (.prim toNonEmptyRow : Tm (.arr A) (.nonEmpty A)))).den ρ =
      (Tm.prim toListRow : Tm (.nonEmpty A) (.arr A)).den ρ := by
  simp only [Tm.den, Prim.den_toListRow, Prim.den_toNonEmptyRow, Core.Rel.id_comp, Core.Rel.recip_recip]

/-- `L(R) nonEmpty = nonEmpty L(R)`: `L(R)` keeps the length. -/
theorem Tm.fmapNonEmpty_den {A B : Obj} {os os' : List Obj} {R : Tm A B} (ρ : Val) :
    Tm.den ρ (((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg R).comp (Tm.nonEmptyCall B os)) =
      Tm.den ρ ((Tm.nonEmptyCall A os').comp ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg R)) := by
  have hl : ∀ xs zs, ((Tm.prim mapRow : Tm (.arr A) (.arr B)).arg R).den ρ xs zs → zs.length = xs.length :=
    fun xs zs hm => by
      simp only [Tm.den, Tm.argDen, Prim.den_mapRow] at hm
      exact ((mapDen_iff _ _ _).1 hm).1
  rw [Tm.den_comp_eq, Tm.den_comp_eq]
  funext xs ys
  apply propext
  simp only [Core.Rel.comp, Tm.nonEmptyCall_den]
  constructor
  · rintro ⟨zs, hm, hyz, hz⟩
    subst hyz
    exact ⟨xs, ⟨rfl, by rw [← hl _ _ hm]; exact hz⟩, hm⟩
  · rintro ⟨m, ⟨hmx, hx⟩, hm⟩
    subst hmx
    exact ⟨ys, hm, rfl, by rw [hl _ _ hm]; exact hx⟩

/-- `α` is injective: its two cases give lists of different lengths, and each case is read back off its list. -/
theorem alphaNonEmptyEl_inj {A : Obj} {x x' : (Obj.sum A (.prod A (.nonEmpty A))).El}
    (h : alphaNonEmptyEl x = alphaNonEmptyEl x') : x = x' := by
  have h := congrArg Subtype.val h
  rcases x with a | ⟨a, ⟨t, ht⟩⟩ <;> rcases x' with a' | ⟨a', ⟨t', ht'⟩⟩ <;>
    simp only [alphaNonEmptyEl] at h
  · cases h; rfl
  · cases h; exact absurd rfl ht'
  · cases h; exact absurd rfl ht
  · cases h; rfl

/-- `α` is onto: a non-empty list is a singleton or a head in front of a non-empty tail. -/
theorem alphaNonEmptyEl_onto {A : Obj} (y : (Obj.nonEmpty A).El) :
    ∃ x : (Obj.sum A (.prod A (.nonEmpty A))).El, y = alphaNonEmptyEl x := by
  obtain ⟨l, hl⟩ := y
  match l, hl with
  | [a], _ => exact ⟨.inl a, rfl⟩
  | a :: b :: t, _ => exact ⟨.inr (a, ⟨b :: t, List.cons_ne_nil _ _⟩), rfl⟩

/-- Lambek, one way: `α° α = 𝟙`, `α` onto. -/
theorem alConvAl_den {A : Obj} (ρ : Val) :
    (Tm.comp (.prim alphaNonEmptyConv : Tm (.nonEmpty A) (.sum A (.prod A (.nonEmpty A))))
      (.prim alphaNonEmpty : Tm (.sum A (.prod A (.nonEmpty A))) (.nonEmpty A))).den ρ = (Tm.id).den ρ := by
  simp only [Tm.den, Prim.den_alphaNonEmpty, Prim.den_alphaNonEmptyConv]
  funext y y'
  apply propext
  simp only [Core.Rel.comp, Core.Rel.recip, Core.Rel.graph, Core.Rel.id]
  constructor
  · rintro ⟨x, h1, h2⟩; exact h1.trans h2.symm
  · rintro rfl
    obtain ⟨x, hx⟩ := alphaNonEmptyEl_onto y
    exact ⟨x, hx, hx⟩

/-- Lambek, the other way: `α α° = 𝟙`, `α` injective. -/
theorem alAlConv_den {A : Obj} (ρ : Val) :
    (Tm.comp (.prim alphaNonEmpty : Tm (.sum A (.prod A (.nonEmpty A))) (.nonEmpty A))
      (.prim alphaNonEmptyConv : Tm (.nonEmpty A) (.sum A (.prod A (.nonEmpty A))))).den ρ = (Tm.id).den ρ := by
  simp only [Tm.den, Prim.den_alphaNonEmpty, Prim.den_alphaNonEmptyConv]
  funext x x'
  apply propext
  simp only [Core.Rel.comp, Core.Rel.recip, Core.Rel.graph, Core.Rel.id]
  constructor
  · rintro ⟨y, h1, h2⟩; exact alphaNonEmptyEl_inj (h1.symm.trans h2)
  · rintro rfl; exact ⟨_, rfl, rfl⟩

/-- The bridge: `α toList = [τ, (𝟙×toList) cons]`, `α` read on the arrays. -/
theorem alBridge_den {A : Obj} (ρ : Val) :
    (Tm.comp (.prim alphaNonEmpty : Tm (.sum A (.prod A (.nonEmpty A))) (.nonEmpty A))
      (.prim toListRow : Tm (.nonEmpty A) (.arr A))).den ρ =
    (Tm.join (.comp (.conv .inl) (Tm.prim (rowOf "τ") : Tm A (.arr A)))
      (.comp (.conv .inr) (.comp (Tm.pair (.comp .outl .id) (.comp .outr (.prim toListRow : Tm (.nonEmpty A) (.arr A))))
        (Tm.prim (rowOf "cons") : Tm (.prod A (.arr A)) (.arr A))))).den ρ := by
  simp only [Tm.den, Prim.den_alphaNonEmpty, Prim.den_toListRow, Prim.den_tau, Prim.den_cons]
  funext x ys
  apply propext
  rcases x with a | ⟨a, t⟩
  · simp [Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
      Core.Rel.rpair, Core.Rel.id, alphaNonEmptyEl, eq_comm]
  · simp [Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
      Core.Rel.rpair, Core.Rel.id, alphaNonEmptyEl, eq_comm]
    exact ⟨fun h => ⟨a, t.val, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => by subst h1 h2; exact h⟩

/-- `α X = Y ⟹ X = α° Y`, by `α° α = 𝟙`. -/
theorem alSolve_den {A B : Obj} {X : Tm (.nonEmpty A) B} {Y : Tm (.sum A (.prod A (.nonEmpty A))) B} (ρ : Val)
    (h : (Tm.comp (.prim alphaNonEmpty : Tm (.sum A (.prod A (.nonEmpty A))) (.nonEmpty A)) X).den ρ = Y.den ρ) :
    X.den ρ = (Tm.comp (.prim alphaNonEmptyConv : Tm (.nonEmpty A) (.sum A (.prod A (.nonEmpty A)))) Y).den ρ := by
  rw [Tm.den_comp_eq, ← h, Tm.den_comp_eq, ← Core.Rel.comp_assoc, ← Tm.den_comp_eq, alConvAl_den]
  simp only [Tm.den, Core.Rel.id_comp]

/-- `toNonEmpty α° Y` split by the two cases of `α`: the singleton `τ°`, or `cons°` with the tail non-empty. -/
theorem alSplit_den {A B : Obj} {Y : Tm (.sum A (.prod A (.nonEmpty A))) B} (ρ : Val) :
    (Tm.comp (Tm.comp (.prim toNonEmptyRow : Tm (.arr A) (.nonEmpty A))
      (.prim alphaNonEmptyConv : Tm (.nonEmpty A) (.sum A (.prod A (.nonEmpty A))))) Y).den ρ =
    (Tm.join (Tm.comp (.conv (.comp .id (Tm.prim (rowOf "τ") : Tm A (.arr A)))) (.comp .inl Y))
      (Tm.comp (.prim (rowOf "uncons") : Tm (.arr A) (.prod A (.arr A)))
        (.comp (Tm.pair (.comp .outl .id) (.comp .outr (.prim toNonEmptyRow : Tm (.arr A) (.nonEmpty A))))
          (.comp .inr Y)))).den ρ := by
  simp only [Tm.den, Prim.den_toNonEmptyRow, Prim.den_alphaNonEmptyConv, Prim.den_tau, Prim.den_uncons]
  funext xs b
  apply propext
  simp only [Core.Rel.comp, Core.Rel.union, Core.Rel.recip, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph,
    Core.Rel.rpair, Core.Rel.id]
  constructor
  · rintro ⟨x, ⟨y, hxs, hy⟩, hY⟩
    subst hy; subst hxs
    rcases x with a | ⟨a, t⟩
    · exact Or.inl ⟨a, ⟨a, rfl, rfl⟩, _, rfl, hY⟩
    · exact Or.inr ⟨(a, t.val), rfl, (a, t), ⟨⟨a, rfl, rfl⟩, ⟨t.val, rfl, rfl⟩⟩, _, rfl, hY⟩
  · rintro (⟨a1, ⟨a, h1, hxs⟩, x, hx, hY⟩ | ⟨⟨p1, p2⟩, hxs, ⟨q1, q2⟩, ⟨⟨c, h1, h2⟩, ⟨d, h3, h4⟩⟩, x, hx, hY⟩)
    · subst hx; subst h1
      refine ⟨_, ⟨_, ?_, rfl⟩, hY⟩
      exact hxs
    · subst hx
      refine ⟨_, ⟨_, ?_, rfl⟩, hY⟩
      have e1 : p1 = q1 := h1.symm.trans h2
      have e2 : p2 = q2.val := h3.symm.trans h4
      subst e1; rw [hxs, e2]; rfl

end Rel.Lang
