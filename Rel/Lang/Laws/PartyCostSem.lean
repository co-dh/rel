module

public import Rel.Core.Initial
public import Rel.Lang.Laws.Relator
public import Rel.Lang.Laws.Eunion
public import Rel.Lang.PreludeRows
public import Rel.Lang.Laws.Ysum
public import Rel.Lang.Laws.ListDen

@[expose] public section

/-! # The company party's forest fold read pointwise (B&dM §7.3), below both preludes

The den-bridge facts of `Rel/Programs/PartyCalc.lean`: the forest hylomorphism `hylo(⟨𝟙, K⟩, S)`, the fold
`⟨include, exclude⟩`, the pair of best costs `tally` and `cMax_sem`. They import no prelude, so a `rel_module` may
cite them; `Rel/Lang/Laws/PartyCost.lean` reads the old `Tm` terms as them. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc
open Rel.Core (hyloStep hyloInd)

/-! ### The forest hylomorphism `hylo(⟨𝟙, K⟩, S)` read pointwise -/

section Forest
variable {A V : Obj}

/-- One step of `hylo(⟨𝟙, K⟩, S)`: `⟨𝟙, K⟩ (𝟙 × F(X)) S`, `e` to `v` through the children of `e` and their values. -/
def forestStep (K : _root_.Rel A.El (Obj.El (.arr A))) (S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El)
    (X : _root_.Rel A.El V.El) : _root_.Rel A.El V.El :=
  rpair (𝟙 _) K ≫ rprodMap (𝟙 _) (mapDen X) ≫ S

theorem forestStep_iff (K : _root_.Rel A.El (Obj.El (.arr A))) (S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El)
    (X : _root_.Rel A.El V.El) (e : A.El) (v : V.El) :
    forestStep K S X e v ↔ ∃ ks vs, K e ks ∧ mapDen X ks vs ∧ S (e, vs) v := by
  simp only [forestStep, Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.rprodMap, Prod.exists]
  constructor
  · rintro ⟨a, ks, ⟨rfl, hk⟩, b, vs, ⟨rfl, hm⟩, hs⟩; exact ⟨ks, vs, hk, hm, hs⟩
  · rintro ⟨ks, vs, hk, hm, hs⟩; exact ⟨e, ks, ⟨rfl, hk⟩, e, vs, ⟨rfl, hm⟩, hs⟩

theorem forestStep_mono (K : _root_.Rel A.El (Obj.El (.arr A))) (S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El) :
    Monotone (forestStep K S) := fun _ _ h => fun _ _ hx => by
  obtain ⟨ks, vs, hk, hm, hs⟩ := (forestStep_iff _ _ _ _ _).1 hx
  exact (forestStep_iff _ _ _ _ _).2 ⟨ks, vs, hk, (mapDen_all2 _ _ _).2 (Core.listRelator.map_mono h _ _ ((mapDen_all2 _ _ _).1 hm)), hs⟩

theorem forest_unfold (K : _root_.Rel A.El (Obj.El (.arr A))) (S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El)
    (e : A.El) (v : V.El) :
    mu (forestStep K S) e v ↔ ∃ ks vs, K e ks ∧ mapDen (mu (forestStep K S)) ks vs ∧ S (e, vs) v := by
  rw [← forestStep_iff, mu_fix (forestStep_mono K S)]

/-- The monotone relator `E × T(X)` of the forest step: `A` times lists. -/
abbrev forestM (A : Obj) : Core.MonoRelator :=
  (Core.BiRelator.prod.comp (Core.Relator.const A.El) Core.listRelator).toMonoRelator

/-- `forestStep K S` is `hyloStep` at `E × T(X)` with `c = ⟨𝟙, K⟩` and `h = S`. -/
theorem forestStep_eq (K : _root_.Rel A.El (Obj.El (.arr A))) (S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El) :
    forestStep K S = hyloStep (forestM A) (rpair (𝟙 _) K) S := by
  funext X; unfold forestStep hyloStep; rw [mapDen_eq_listRelator X]; rfl

/-- Induction over the derivation of a least fixed point value: `P` holds at `e` once it holds at its children. It is
    `hyloInd` at `E × T(X)`. -/
theorem forest_ind (K : _root_.Rel A.El (Obj.El (.arr A))) (S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El)
    (P : A.El → V.El → Prop)
    (h : ∀ e ks vs v, K e ks → mapDen (fun a b => mu (forestStep K S) a b ∧ P a b) ks vs → S (e, vs) v → P e v)
    (e : A.El) (v : V.El) (hv : mu (forestStep K S) e v) : P e v := by
  rw [forestStep_eq] at hv
  refine hyloInd (forestM A) (rpair (𝟙 _) K) S P ?_ e v hv
  rintro a b ⟨⟨_, ks⟩, ⟨rfl, hk⟩, ⟨_, vs⟩, ⟨rfl, hm⟩, hh⟩
  rw [← forestStep_eq, ← mapDen_eq_listRelator] at hm
  exact h a ks vs b hk hm hh

/-- The fold cut to `U` at each node is below the uncut one. -/
theorem forest_cut_le (K : _root_.Rel A.El (Obj.El (.arr A))) (S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El)
    (U : A.El → Prop) : mu (forestStep (corefl U ≫ K) S) ≤ mu (forestStep K S) :=
  Core.Rel.mu_mono fun X e v hx => by
    obtain ⟨ks, vs, ⟨_, ⟨rfl, -⟩, hk⟩, hm, hs⟩ := (forestStep_iff _ _ _ _ _).1 hx
    exact (forestStep_iff _ _ _ _ _).2 ⟨ks, vs, hk, hm, hs⟩

/-- Where the fold cut to `U` has a value it has every value of the uncut one: a value's derivation reaches every node
    below, so all of them are in `U` (`K` simple). -/
theorem forest_cut {K : _root_.Rel A.El (Obj.El (.arr A))} {S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El}
    {U : A.El → Prop} (hK : ∀ e ks ks', K e ks → K e ks' → ks = ks') {e : A.El} {w v : V.El}
    (hw : mu (forestStep (corefl U ≫ K) S) e w) (hv : mu (forestStep K S) e v) :
    mu (forestStep (corefl U ≫ K) S) e v := by
  refine forest_ind K S (fun e v => ∀ w, mu (forestStep (corefl U ≫ K) S) e w → mu (forestStep (corefl U ≫ K) S) e v)
    (fun e ks vs v hk hm hs w hw => ?_) e v hv w hw
  obtain ⟨ks', ws, ⟨_, ⟨rfl, hU⟩, hk'⟩, hm', -⟩ := (forest_unfold _ S e w).1 hw
  obtain rfl := hK _ _ _ hk hk'
  have key : ∀ (ks : List A.El) vs ws, List.Forall₂ (fun a b => mu (forestStep K S) a b ∧
      ∀ w, mu (forestStep (corefl U ≫ K) S) a w → mu (forestStep (corefl U ≫ K) S) a b) ks vs →
      List.Forall₂ (mu (forestStep (corefl U ≫ K) S)) ks ws → List.Forall₂ (mu (forestStep (corefl U ≫ K) S)) ks vs := by
    intro ks vs ws h1
    induction h1 generalizing ws with
    | nil => intro _; exact .nil
    | cons h _ ih => intro h2; cases h2 with | cons h2a h2b => exact .cons (h.2 _ h2a) (ih _ h2b)
  exact (forest_unfold _ S e v).2 ⟨ks, vs, ⟨e, ⟨rfl, hU⟩, hk⟩,
    (mapDen_all2 _ _ _).2 (key ks vs ws ((mapDen_all2 _ _ _).1 hm) ((mapDen_all2 _ _ _).1 hm')), hs⟩

end Forest

theorem mapDen_nil_nil {A B : Obj} (T : _root_.Rel A.El B.El) : mapDen T [] [] := (mapDen_iff _ _ _).2 ⟨rfl, nofun⟩

theorem mapDen_nil_iff {A B : Obj} (T : _root_.Rel A.El B.El) (ys : List B.El) : mapDen T [] ys ↔ ys = [] :=
  ⟨fun h => List.length_eq_zero_iff.1 ((mapDen_iff _ _ _).1 h).1, fun h => h ▸ mapDen_nil_nil T⟩

/-- `F(T)` at a cons: the heads related by `T`, the tails by `F(T)`. -/
theorem mapDen_cons_iff {A B : Obj} (T : _root_.Rel A.El B.El) (x : A.El) (xs : List A.El) (zs : List B.El) :
    mapDen T (x :: xs) zs ↔ ∃ y ys, zs = y :: ys ∧ T x y ∧ mapDen T xs ys := by
  constructor
  · intro h
    obtain ⟨hl, h⟩ := (mapDen_iff _ _ _).1 h
    match zs, hl, h with
    | y :: ys, hl, h =>
      refine ⟨y, ys, rfl, h 0 (by simp) (by simp), (mapDen_iff _ _ _).2 ⟨by simpa using hl, fun t h1 h2 => ?_⟩⟩
      exact h (t + 1) (by simp; omega) (by simp; omega)
  · rintro ⟨y, ys, rfl, h0, h⟩
    obtain ⟨hl, h⟩ := (mapDen_iff _ _ _).1 h
    refine (mapDen_iff _ _ _).2 ⟨by simp [hl], fun t h1 h2 => ?_⟩
    cases t with
    | zero => exact h0
    | succ t => exact h t (by simp at h1; omega) (by simp at h2; omega)

theorem mapDen_choice {A B : Obj} {T : _root_.Rel A.El B.El} : ∀ {xs : List A.El}, (∀ x ∈ xs, ∃ y, T x y) →
    ∃ ys, mapDen T xs ys
  | [], _ => ⟨[], mapDen_nil_nil T⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := mapDen_choice (xs := xs) fun z hz => h z (by simp [hz])
    exact ⟨y :: ys, (mapDen_cons_iff _ _ _ _).2 ⟨y, ys, rfl, hy, hys⟩⟩

theorem mapDen_mem {A B : Obj} {T : _root_.Rel A.El B.El} : ∀ {xs : List A.El} {ys : List B.El}, mapDen T xs ys →
    ∀ y ∈ ys, ∃ x ∈ xs, T x y
  | [], ys, h => by rw [(mapDen_nil_iff _ _).1 h]; simp
  | x :: xs, _, h => by
    obtain ⟨y, ys, rfl, h0, h⟩ := (mapDen_cons_iff _ _ _ _).1 h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨x, by simp, h0⟩
    · obtain ⟨w, hw, hw'⟩ := mapDen_mem h z hz; exact ⟨w, by simp [hw], hw'⟩

theorem mapDen_mem_left {A B : Obj} {T : _root_.Rel A.El B.El} : ∀ {xs : List A.El} {ys : List B.El}, mapDen T xs ys →
    ∀ x ∈ xs, ∃ y, T x y
  | [], _, _ => by simp
  | x :: xs, _, h => by
    obtain ⟨y, ys, rfl, h0, h⟩ := (mapDen_cons_iff _ _ _ _).1 h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, h0⟩
    · exact mapDen_mem_left h z hz

theorem mapDen_corefl (P : Int64 → Prop) : ∀ (xs ys : List Int64),
    mapDen (A := .long) (B := .long) (fun a b => a = b ∧ P a) xs ys ↔ ys = xs ∧ ∀ x ∈ xs, P x
  | [], ys => by rw [mapDen_nil_iff]; simp
  | x :: xs, ys => by
    rw [mapDen_cons_iff, List.forall_mem_cons]
    constructor
    · rintro ⟨y, ys, rfl, ⟨rfl, hp⟩, h⟩; obtain ⟨rfl, h⟩ := (mapDen_corefl P xs ys).1 h; exact ⟨rfl, hp, h⟩
    · rintro ⟨rfl, hp, h⟩; exact ⟨x, xs, rfl, ⟨rfl, hp⟩, (mapDen_corefl P xs xs).2 ⟨rfl, h⟩⟩

theorem mapDen_imp {A B : Obj} {T T' : _root_.Rel A.El B.El} : ∀ {xs : List A.El} {ys : List B.El}, mapDen T xs ys →
    (∀ x ∈ xs, ∀ y, T x y → T' x y) → mapDen T' xs ys
  | [], ys, h, _ => by rw [(mapDen_nil_iff _ _).1 h]; exact mapDen_nil_nil _
  | x :: xs, _, h, hT => by
    obtain ⟨y, ys, rfl, h0, h⟩ := (mapDen_cons_iff _ _ _ _).1 h
    exact (mapDen_cons_iff _ _ _ _).2 ⟨y, ys, rfl, hT x (by simp) y h0, mapDen_imp h fun z hz => hT z (by simp [hz])⟩

theorem intStep_greater (a b : Int64) :
    Rel.Kernel.Ew.intStep Rel.Kernel.Ew.greater Alg.nul a b = if b < a then a else b := by
  unfold Rel.Kernel.Ew.intStep; rfl

/-- Where `K` sends a node of `U` to nodes of `U` only, the fold cut to `U` at each node agrees with the uncut one at
    the nodes of `U`: a derivation from a node of `U` never leaves `U`. -/
theorem forest_cut_iff {A V : Obj} {K : _root_.Rel A.El (Obj.El (.arr A))} {S : _root_.Rel (Obj.El (.prod A (.arr V))) V.El}
    {U : A.El → Prop} (hKU : ∀ e ks, U e → K e ks → ∀ k ∈ ks, U k) {e : A.El} (he : U e) (v : V.El) :
    mu (forestStep (corefl U ≫ K) S) e v ↔ mu (forestStep K S) e v := by
  refine ⟨forest_cut_le K S U e v, fun h => ?_⟩
  refine forest_ind K S (fun e v => U e → mu (forestStep (corefl U ≫ K) S) e v)
    (fun e ks vs v hk hm hs he => ?_) e v h he
  exact (forest_unfold _ S e v).2
    ⟨ks, vs, ⟨e, ⟨rfl, he⟩, hk⟩, mapDen_imp hm fun k hk' _ h => h.2 (hKU e ks he hk k hk'), hs⟩

/-! ### The party semantics: costs, the fold `⟨include, exclude⟩` and the pair of best costs `tally` -/

section Party
variable (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop)

/-- `p` costs `z`: its ratings `ys` (`F(r)`), each in `N`, sum to `z`. -/
def CostI (p : List Int64) (z : Int) : Prop :=
  ∃ ys, mapDen (A := .long) (B := .long) r p ys ∧ (∀ y ∈ ys, uN y) ∧ ysum ys = z

theorem costI_nil (z : Int) : CostI r uN [] z ↔ z = 0 := by
  constructor
  · rintro ⟨ys, h, -, rfl⟩; rw [(mapDen_nil_iff _ _).1 h]; rfl
  · rintro rfl; exact ⟨[], mapDen_nil_nil _, by simp, rfl⟩

theorem costI_cons (e : Int64) (p : List Int64) (z : Int) :
    CostI r uN (e :: p) z ↔ ∃ y z', r e y ∧ uN y ∧ CostI r uN p z' ∧ z = y.toInt + z' := by
  constructor
  · rintro ⟨_, h, hu, rfl⟩
    obtain ⟨y, ys, rfl, h0, h⟩ := (mapDen_cons_iff _ _ _ _).1 h
    exact ⟨y, ysum ys, h0, hu y (by simp), ⟨ys, h, fun x hx => hu x (by simp [hx]), rfl⟩, ysum_cons _ _⟩
  · rintro ⟨y, _, h0, hy, ⟨ys, h, hu, rfl⟩, rfl⟩
    exact ⟨y :: ys, (mapDen_cons_iff _ _ _ _).2 ⟨y, ys, rfl, h0, h⟩,
      fun x hx => (List.mem_cons.1 hx).elim (· ▸ hy) (hu x), ysum_cons _ _⟩

theorem costI_append (p q : List Int64) (z : Int) :
    CostI r uN (p ++ q) z ↔ ∃ z1 z2, CostI r uN p z1 ∧ CostI r uN q z2 ∧ z = z1 + z2 := by
  induction p generalizing z with
  | nil =>
    simp only [List.nil_append, costI_nil]
    exact ⟨fun h => ⟨0, z, rfl, h, by omega⟩, fun ⟨_, _, h1, h2, h3⟩ => by subst h1; rw [h3]; simpa using h2⟩
  | cons e p ih =>
    rw [List.cons_append, costI_cons]
    constructor
    · rintro ⟨y, z', h0, hy, hp, rfl⟩
      obtain ⟨z1, z2, h1, h2, rfl⟩ := (ih z').1 hp
      exact ⟨y.toInt + z1, z2, (costI_cons r uN e p _).2 ⟨y, z1, h0, hy, h1, rfl⟩, h2, by omega⟩
    · rintro ⟨_, z2, h1, h2, rfl⟩
      obtain ⟨y, z1, h0, hy, h1', rfl⟩ := (costI_cons r uN e p _).1 h1
      exact ⟨y, z1 + z2, h0, hy, (ih _).2 ⟨z1, z2, h1', h2, rfl⟩, by omega⟩

theorem costI_fun (hr : ∀ e y y', r e y → r e y' → y = y') :
    ∀ {p : List Int64} {z z' : Int}, CostI r uN p z → CostI r uN p z' → z = z'
  | [], _, _, h, h' => by rw [(costI_nil r uN _).1 h, (costI_nil r uN _).1 h']
  | e :: p, _, _, h, h' => by
    obtain ⟨y, z, h0, -, hp, rfl⟩ := (costI_cons r uN e p _).1 h
    obtain ⟨y', z', h0', -, hp', rfl⟩ := (costI_cons r uN e p _).1 h'
    rw [hr _ _ _ h0 h0', costI_fun hr hp hp']

theorem costI_nonneg (hnn : ∀ x, uN x → 0 ≤ x.toInt) {p : List Int64} {z : Int} (h : CostI r uN p z) : 0 ≤ z := by
  obtain ⟨ys, -, hu, rfl⟩ := h; exact ysum_nonneg fun y hy => hnn y (hu y hy)

/-- `choose = π₁ ∪ π₂` on a pair of parties. -/
def CH : _root_.Rel (Obj.El (.prod (.arr .long) (.arr .long))) (Obj.El (.arr .long)) := graph Prod.fst ⊔ graph Prod.snd

/-- `⟨(𝟙 × F(π₂) concat) cons, π₂ F(C) concat⟩`: include, and exclude through the choice `C` of each child's pair. -/
def SX (C : _root_.Rel (Obj.El (.prod (.arr .long) (.arr .long))) (Obj.El (.arr .long))) :
    _root_.Rel (Obj.El (.prod .long (.arr (.prod (.arr .long) (.arr .long))))) (Obj.El (.prod (.arr .long) (.arr .long))) :=
  rpair (rprodMap (𝟙 Int64) (graph (List.map Prod.snd) ≫ graph List.flatten) ≫ graph (Function.uncurry List.cons))
    (graph Prod.snd ≫ mapDen (A := .prod (.arr .long) (.arr .long)) (B := .arr .long) C ≫ graph List.flatten)

theorem SX_iff (C : _root_.Rel (Obj.El (.prod (.arr .long) (.arr .long))) (Obj.El (.arr .long)))
    (q : Obj.El (.prod .long (.arr (.prod (.arr .long) (.arr .long))))) (w : Obj.El (.prod (.arr .long) (.arr .long))) :
    SX C q w ↔ w.1 = q.1 :: (q.2.map Prod.snd).flatten ∧ ∃ qs, mapDen C q.2 qs ∧ w.2 = qs.flatten := by
  simp [SX, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph]

/-- `S = ⟨include, exclude⟩`, exclude choosing by `choose`. -/
abbrev SF := SX CH

/-- `F(U) sum U` at the integers: a list to the word of `N` its integer sum is. -/
def sumN : _root_.Rel (List Int64) Int64 := graph ysum ≫ (graph Int64.toInt)° ≫ corefl uN

theorem sumN_iff (ys : List Int64) (s : Int64) : sumN uN ys s ↔ uN s ∧ s.toInt = ysum ys := by
  simp only [sumN, Core.Rel.comp_apply, Core.Rel.recip_apply, Core.Rel.graph, Core.Rel.corefl]
  constructor
  · rintro ⟨_, rfl, _, h, rfl, hs⟩; exact ⟨hs, h.symm⟩
  · rintro ⟨hs, h⟩; exact ⟨_, rfl, s, h.symm, rfl, hs⟩

/-- The binary `max` on `N`, guarded: `(N × N) max`. -/
def MX : _root_.Rel (Obj.El (.prod .long .long)) (Obj.El .long) :=
  rprodMap (corefl uN) (corefl uN) ≫ graph fun v : Int64 × Int64 => if v.2 < v.1 then v.1 else v.2

theorem MX_iff (v : Obj.El (.prod .long .long)) (m : Int64) :
    MX uN v m ↔ uN v.1 ∧ uN v.2 ∧ m = if v.2 < v.1 then v.1 else v.2 := by
  obtain ⟨a, b⟩ := v
  simp only [MX, Core.Rel.comp_apply, Core.Rel.rprodMap, Core.Rel.corefl, Core.Rel.graph, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨rfl, ha⟩, rfl, hb⟩, rfl⟩; exact ⟨ha, hb, rfl⟩
  · rintro ⟨ha, hb, rfl⟩; exact ⟨a, b, ⟨⟨rfl, ha⟩, rfl, hb⟩, rfl⟩

/-- `tally(r) = ⟨⟨π₁ r N, π₂ F(π₂) F(N) sum N⟩ + , π₂ F(max) sum N⟩`, its sums integers (`sumDen_nn`), `+` the sum
    of the two-element list. -/
def ST : _root_.Rel (Obj.El (.prod .long (.arr (.prod .long .long)))) (Obj.El (.prod .long .long)) :=
  rpair (rpair (graph Prod.fst ≫ r ≫ corefl uN)
      (graph Prod.snd ≫ mapDen (A := .prod .long .long) (B := .long) (graph Prod.snd) ≫
        mapDen (A := .long) (B := .long) (corefl uN) ≫ sumN uN) ≫
      graph (fun v : Int64 × Int64 => [v.1, v.2]) ≫ sumN uN)
    (graph Prod.snd ≫ mapDen (MX uN) ≫ sumN uN)

theorem ST_iff (q : Obj.El (.prod .long (.arr (.prod .long .long)))) (w : Obj.El (.prod .long .long)) :
    ST r uN q w ↔ (∃ y s, r q.1 y ∧ uN y ∧ (∀ x ∈ q.2, uN x.2) ∧ uN s ∧ s.toInt = ysum (q.2.map Prod.snd) ∧ uN w.1 ∧
      w.1.toInt = y.toInt + s.toInt) ∧ ∃ ms, mapDen (MX uN) q.2 ms ∧ uN w.2 ∧ w.2.toInt = ysum ms := by
  have hg : ∀ (m : List (Int64 × Int64)) w, mapDen (A := .prod .long .long) (B := .long) (graph Prod.snd) m w ↔
    w = m.map Prod.snd := mapDen_graph (A := .prod .long .long) (B := .long) Prod.snd
  simp only [ST, Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph, Prod.exists, sumN_iff, hg]
  constructor
  · rintro ⟨⟨y, s, ⟨⟨_, rfl, y', hy, rfl, hyu⟩, _, rfl, _, rfl, ys, hys, hsu, hs⟩, _, rfl, hw1u, hw1⟩, _, rfl, ms, hms, hw2⟩
    obtain ⟨rfl, hall⟩ := (mapDen_corefl uN _ _).1 hys
    exact ⟨⟨_, s, hy, hyu, fun x hx => hall _ (List.mem_map_of_mem hx), hsu, hs, hw1u, by rw [hw1]; simp [ysum]⟩,
      ms, hms, hw2⟩
  · rintro ⟨⟨y, s, hy, hyu, hall, hsu, hs, hw1u, hw1⟩, ms, hms, hw2⟩
    refine ⟨⟨y, s, ⟨⟨_, rfl, y, hy, rfl, hyu⟩, _, rfl, _, rfl, _, (mapDen_corefl uN _ _).2 ⟨rfl, ?_⟩, hsu, hs⟩, _, rfl, hw1u,
      by rw [hw1]; simp [ysum]⟩, _, rfl, ms, hms, hw2⟩
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact hall x hx

variable (K : _root_.Rel (Obj.El .long) (Obj.El (.arr .long)))

/-- The claim the induction on `c` carries: both components are in `N`, bound the costs of every fold pair, and are
    attained by one fold pair. -/
def PA (e : Int64) (w : Obj.El (.prod .long .long)) : Prop :=
  uN w.1 ∧ uN w.2 ∧ (∀ p, mu (forestStep K SF) e p →
      (∀ z, CostI r uN p.1 z → z ≤ w.1.toInt) ∧ (∀ z, CostI r uN p.2 z → z ≤ w.2.toInt)) ∧
    ∃ p, mu (forestStep K SF) e p ∧ CostI r uN p.1 w.1.toInt ∧ CostI r uN p.2 w.2.toInt

theorem inc_bound : ∀ {ks : List Int64} {vs : List (Obj.El (.prod .long .long))}
    {ps : List (Obj.El (.prod (.arr .long) (.arr .long)))} {z : Int},
    mapDen (A := .long) (B := .prod .long .long) (fun k v => PA r uN K k v) ks vs → mapDen (mu (forestStep K SF)) ks ps →
    CostI r uN (ps.map Prod.snd).flatten z → z ≤ ysum (vs.map Prod.snd)
  | [], vs, ps, z, hv, hp, hz => by
    rw [(mapDen_nil_iff _ _).1 hv, (mapDen_nil_iff _ _).1 hp] at *
    simp [(costI_nil r uN _).1 hz, ysum]
  | k :: ks, _, _, z, hv, hp, hz => by
    obtain ⟨v, vs, rfl, hv0, hv⟩ := (mapDen_cons_iff _ _ _ _).1 hv
    obtain ⟨p, ps, rfl, hp0, hp⟩ := (mapDen_cons_iff _ _ _ _).1 hp
    simp only [List.map_cons, List.flatten_cons] at hz ⊢
    obtain ⟨z1, z2, h1, h2, rfl⟩ := (costI_append r uN _ _ _).1 hz
    rw [ysum_cons]
    have := (hv0.2.2.1 p hp0).2 z1 h1
    have := inc_bound hv hp h2
    omega

theorem exc_bound : ∀ {ks : List Int64} {vs : List (Obj.El (.prod .long .long))}
    {ps : List (Obj.El (.prod (.arr .long) (.arr .long)))} {qs : List (Obj.El (.arr .long))} {ms : List Int64} {z : Int},
    mapDen (A := .long) (B := .prod .long .long) (fun k v => PA r uN K k v) ks vs → mapDen (mu (forestStep K SF)) ks ps → mapDen CH ps qs →
    mapDen (MX uN) vs ms → CostI r uN qs.flatten z → z ≤ ysum ms
  | [], vs, ps, qs, ms, z, hv, hp, hq, hm, hz => by
    rw [(mapDen_nil_iff _ _).1 hv] at hm; rw [(mapDen_nil_iff _ _).1 hp] at hq
    rw [(mapDen_nil_iff _ _).1 hq] at hz; rw [(mapDen_nil_iff _ _).1 hm]
    simp [(costI_nil r uN _).1 hz, ysum]
  | k :: ks, _, _, _, _, z, hv, hp, hq, hm, hz => by
    obtain ⟨v, vs, rfl, hv0, hv⟩ := (mapDen_cons_iff _ _ _ _).1 hv
    obtain ⟨p, ps, rfl, hp0, hp⟩ := (mapDen_cons_iff _ _ _ _).1 hp
    obtain ⟨q, qs, rfl, hq0, hq⟩ := (mapDen_cons_iff _ _ _ _).1 hq
    obtain ⟨m, ms, rfl, hm0, hm⟩ := (mapDen_cons_iff _ _ _ _).1 hm
    simp only [List.flatten_cons] at hz
    obtain ⟨z1, z2, h1, h2, rfl⟩ := (costI_append r uN _ _ _).1 hz
    rw [ysum_cons]
    have := exc_bound hv hp hq hm h2
    obtain ⟨-, -, rfl⟩ := (MX_iff uN _ _).1 hm0
    have hb := hv0.2.2.1 p hp0
    have hle : z1 ≤ (if v.2 < v.1 then v.1 else v.2).toInt := by
      rcases hq0 with rfl | rfl
      · have := hb.1 z1 h1
        by_cases h : v.2 < v.1
        · rw [if_pos h]; omega
        · rw [if_neg h]; have := Int64.le_iff_toInt_le.1 (Int64.not_lt.1 h); omega
      · have := hb.2 z1 h1
        by_cases h : v.2 < v.1
        · rw [if_pos h]; have := Int64.lt_iff_toInt_lt.1 h; omega
        · rw [if_neg h]; omega
    omega

theorem attain : ∀ {ks : List Int64} {vs : List (Obj.El (.prod .long .long))} {ms : List Int64},
    mapDen (A := .long) (B := .prod .long .long) (fun k v => PA r uN K k v) ks vs → mapDen (MX uN) vs ms →
    ∃ ps qs, mapDen (mu (forestStep K SF)) ks ps ∧ mapDen CH ps qs ∧
      CostI r uN (ps.map Prod.snd).flatten (ysum (vs.map Prod.snd)) ∧ CostI r uN qs.flatten (ysum ms)
  | [], vs, ms, hv, hm => by
    rw [(mapDen_nil_iff _ _).1 hv] at hm ⊢; rw [(mapDen_nil_iff _ _).1 hm]
    exact ⟨[], [], mapDen_nil_nil _, mapDen_nil_nil _, (costI_nil r uN _).2 rfl, (costI_nil r uN _).2 rfl⟩
  | k :: ks, _, _, hv, hm => by
    obtain ⟨v, vs, rfl, hv0, hv⟩ := (mapDen_cons_iff _ _ _ _).1 hv
    obtain ⟨m, ms, rfl, hm0, hm⟩ := (mapDen_cons_iff _ _ _ _).1 hm
    obtain ⟨ps, qs, hp, hq, h1, h2⟩ := attain hv hm
    obtain ⟨p, hp0, hc1, hc2⟩ := hv0.2.2.2
    obtain ⟨-, -, rfl⟩ := (MX_iff uN _ _).1 hm0
    refine ⟨p :: ps, (if v.2 < v.1 then p.1 else p.2) :: qs, (mapDen_cons_iff _ _ _ _).2 ⟨p, ps, rfl, hp0, hp⟩,
      (mapDen_cons_iff _ _ _ _).2 ⟨_, qs, rfl, by split <;> simp [CH, Core.Rel.graph], hq⟩, ?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, ysum_cons]
      exact (costI_append r uN _ _ _).2 ⟨_, _, hc2, h1, rfl⟩
    · simp only [List.flatten_cons, ysum_cons]
      refine (costI_append r uN _ _ _).2 ⟨_, _, ?_, h2, rfl⟩
      split
      · exact hc1
      · exact hc2

section Laws
variable {r uN K}
variable (hK : ∀ e ks ks', K e ks → K e ks' → ks = ks') (hr : ∀ e y y', r e y → r e y' → y = y')

include hK hr in
/-- Induction on `c`: every value of `c` is the pair of best costs (`PA`). -/
theorem tally_best : ∀ e w, mu (forestStep K (ST r uN)) e w → PA r uN K e w := by
  apply forest_ind
  intro e ks vs w hk hv hS
  have hv' : mapDen (A := .long) (B := .prod .long .long) (fun k v => PA r uN K k v) ks vs :=
    (mapDen_all2 _ _ _).2 (Core.listRelator.map_mono (fun _ _ h => h.2) _ _ ((mapDen_all2 _ _ _).1 hv))
  obtain ⟨⟨y, s, hy, hyu, -, -, hs, hw1u, hw1⟩, ms, hm, hw2u, hw2⟩ := (ST_iff r uN _ _).1 hS
  refine ⟨hw1u, hw2u, fun p hp => ?_, ?_⟩
  · obtain ⟨ks', ps, hk', hps, hS'⟩ := (forest_unfold K SF e p).1 hp; obtain ⟨h1, qs, hq, h2⟩ := (SX_iff _ _ _).1 hS'
    obtain rfl := hK _ _ _ hk hk'
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [h1] at hz
      obtain ⟨y', z', hy', -, hz', rfl⟩ := (costI_cons r uN _ _ _).1 hz
      obtain rfl := hr _ _ _ hy hy'
      have := inc_bound r uN K hv' hps hz'
      simp only at hs; omega
    · rw [h2] at hz
      have := exc_bound r uN K hv' hps hq hm hz
      omega
  · obtain ⟨ps, qs, hps, hq, h1, h2⟩ := attain r uN K hv' hm
    refine ⟨(e :: (ps.map Prod.snd).flatten, qs.flatten),
      (forest_unfold K SF e _).2 ⟨ks, ps, hk, hps, (SX_iff _ _ _).2 ⟨rfl, qs, hq, rfl⟩⟩, ?_, ?_⟩
    · exact (costI_cons r uN _ _ _).2 ⟨y, _, hy, hyu, h1, by simp only at hs; omega⟩
    · rw [hw2]; exact h2

variable {uE : Int64 → Prop} (hKE : ∀ e ks, uE e → K e ks → ∀ k ∈ ks, uE k)
  (hP : ∀ e p q, uE e → mu (forestStep K SF) e p → CH p q → ∃ n, uN n ∧ CostI r uN q n.toInt)

include hK hr hKE hP in
/-- Induction on the fold: where a party is, `c` has a value, every guarded sum of it being some party's cost. -/
theorem tally_total : ∀ e p, mu (forestStep K SF) e p → uE e → ∃ w, mu (forestStep K (ST r uN)) e w := by
  apply forest_ind (P := fun e _ => uE e → ∃ w, mu (forestStep K (ST r uN)) e w)
  intro e ks ps _ hk hps _ he
  obtain ⟨vs, hvs⟩ := mapDen_choice (A := .long) (B := .prod .long .long) (T := mu (forestStep K (ST r uN)))
    (xs := ks) fun k hk' => (mapDen_mem_left hps k hk').elim fun _ h => h.2 (hKE e ks he hk k hk')
  have hv' : mapDen (A := .long) (B := .prod .long .long) (fun k v => PA r uN K k v) ks vs :=
    (mapDen_all2 _ _ _).2 (Core.listRelator.map_mono (fun k v h => tally_best hK hr k v h) _ _ ((mapDen_all2 _ _ _).1 hvs))
  have hvu : ∀ v ∈ vs, uN v.1 ∧ uN v.2 := fun v hv => by
    obtain ⟨k, -, hk⟩ := mapDen_mem hv' v hv; exact ⟨hk.1, hk.2.1⟩
  obtain ⟨ms, hms⟩ := mapDen_choice (A := .prod .long .long) (B := .long) (T := MX uN) (xs := vs)
    fun v hv => ⟨_, (MX_iff uN _ _).2 ⟨(hvu v hv).1, (hvu v hv).2, rfl⟩⟩
  obtain ⟨ps', qs', hps', hq', h1, h2⟩ := attain r uN K hv' hms
  have hf1 : mu (forestStep K SF) e (e :: (ps'.map Prod.snd).flatten, qs'.flatten) :=
    (forest_unfold K SF e _).2 ⟨ks, ps', hk, hps', (SX_iff _ _ _).2 ⟨rfl, qs', hq', rfl⟩⟩
  have hsnd : mapDen CH ps' (ps'.map Prod.snd) :=
    (mapDen_all2 _ _ _).2 (Core.listRelator.map_mono (R := fun p ys => ys = Prod.snd p) (fun _ _ h => .inr h) _ _
      ((mapDen_all2 _ _ _).1 ((mapDen_graph (A := .prod (.arr .long) (.arr .long)) (B := .arr .long) Prod.snd _ _).2 rfl)))
  have hf2 : mu (forestStep K SF) e (e :: (ps'.map Prod.snd).flatten, (ps'.map Prod.snd).flatten) :=
    (forest_unfold K SF e _).2 ⟨ks, ps', hk, hps', (SX_iff _ _ _).2 ⟨rfl, _, hsnd, rfl⟩⟩
  obtain ⟨n1, hn1u, hn1⟩ := hP _ _ _ he hf1 (.inl rfl)
  obtain ⟨n0, hn0u, hn0⟩ := hP _ _ _ he hf2 (.inr rfl)
  obtain ⟨n2, hn2u, hn2⟩ := hP _ _ _ he hf1 (.inr rfl)
  obtain ⟨y, z', hy, hyu, hz', hn1e⟩ := (costI_cons r uN _ _ _).1 hn1
  have e0 := costI_fun r uN hr hn0 h1
  have e1 := costI_fun r uN hr hz' h1
  have e2 := costI_fun r uN hr hn2 h2
  exact ⟨(n1, n2), (forest_unfold K (ST r uN) e _).2 ⟨ks, vs, hk, hvs, (ST_iff r uN _ _).2
    ⟨⟨y, n0, hy, hyu, fun x hx => (hvu x hx).2, hn0u, e0, hn1u, show n1.toInt = y.toInt + n0.toInt by omega⟩, ms, hms, hn2u, e2⟩⟩⟩

/-- `p` costs the word `n` of `N`. -/
def Cost (r : _root_.Rel (Obj.El .long) (Obj.El .long)) (uN : Int64 → Prop) (p : List Int64) (n : Int64) : Prop :=
  uN n ∧ CostI r uN p n.toInt

include hK hr hKE hP in
/-- **`c max = best cost`**, pointwise: the best pair's larger component is the cost of a party no other party
    outweighs, given the list `Lp` of `e`'s parties. -/
theorem cMax_sem (e : Int64) (he : uE e) (n : Int64) (Lp : List (List Int64))
    (hL : ∀ q, q ∈ Lp ↔ ∃ p, mu (forestStep K SF) e p ∧ CH p q) :
    (∃ w, mu (forestStep K (ST r uN)) e w ∧ MX uN w n) ↔
      ∃ p, p ∈ Lp ∧ (∀ q ∈ Lp, q = p ∨ ∃ a b, Cost r uN p a ∧ Cost r uN q b ∧ b ≤ a) ∧ Cost r uN p n := by
  constructor
  · rintro ⟨w, hw, hmx⟩; obtain ⟨hw1u, hw2u, rfl⟩ := (MX_iff uN _ _).1 hmx
    obtain ⟨-, -, hb, p, hp, hc1, hc2⟩ := tally_best hK hr e w hw
    have hn : uN (if w.2 < w.1 then w.1 else w.2) := by split <;> assumption
    have hc : CostI r uN (if w.2 < w.1 then p.1 else p.2) (if w.2 < w.1 then w.1 else w.2).toInt := by
      split <;> assumption
    refine ⟨_, (hL _).2 ⟨p, hp, by split <;> simp [CH, Core.Rel.graph]⟩, fun q hq => .inr ?_, hn, hc⟩
    obtain ⟨p', hp', hch⟩ := (hL q).1 hq
    obtain ⟨b, hbu, hbc⟩ := hP _ _ _ he hp' hch
    refine ⟨_, b, ⟨hn, hc⟩, ⟨hbu, hbc⟩, Int64.le_iff_toInt_le.2 ?_⟩
    have h1 := (hb p' hp').1; have h2 := (hb p' hp').2
    have hlt := @Int64.lt_iff_toInt_lt w.2 w.1
    rcases hch with rfl | rfl
    · have := h1 _ hbc; split <;> rename_i h
      · omega
      · have : ¬ w.2.toInt < w.1.toInt := fun h' => h (hlt.2 h')
        omega
    · have := h2 _ hbc; split <;> rename_i h
      · have := hlt.1 h; omega
      · omega
  · rintro ⟨p, hp, hmax, hnu, hpc⟩
    obtain ⟨p0, hp0, hch0⟩ := (hL p).1 hp
    obtain ⟨w, hw⟩ := tally_total hK hr hKE hP e p0 hp0 he
    obtain ⟨hw1u, hw2u, hb, ps, hps, hc1, hc2⟩ := tally_best hK hr e w hw
    have hle : ∀ (q : List Int64) (v : Int64), uN v → CostI r uN q v.toInt → CH ps q → v.toInt ≤ n.toInt := by
      intro q v hv hq hch
      rcases hmax q ((hL q).2 ⟨ps, hps, hch⟩) with rfl | ⟨a, b, ⟨-, ha⟩, ⟨-, hb'⟩, hab⟩
      · exact Int.le_of_eq (costI_fun r uN hr hq hpc)
      · rw [costI_fun r uN hr hq hb', costI_fun r uN hr hpc ha]; exact Int64.le_iff_toInt_le.1 hab
    have l1 := hle _ _ hw1u hc1 (.inl rfl)
    have l2 := hle _ _ hw2u hc2 (.inr rfl)
    have hlt := @Int64.lt_iff_toInt_lt w.2 w.1
    refine ⟨w, hw, (MX_iff uN _ _).2 ⟨hw1u, hw2u, Int64.toInt_inj.1 ?_⟩⟩
    rcases hch0 with rfl | rfl
    · have := (hb p0 hp0).1 _ hpc; split <;> rename_i h
      · omega
      · have : ¬ w.2.toInt < w.1.toInt := fun h' => h (hlt.2 h')
        omega
    · have := (hb p0 hp0).2 _ hpc; split <;> rename_i h
      · have := hlt.1 h; omega
      · omega

end Laws

end Party

end Rel.Lang
