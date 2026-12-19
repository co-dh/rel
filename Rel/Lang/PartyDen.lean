module

public import Rel.Programs.PartyCalc
public import Rel.Lang.PreludeLeanDen
public import Rel.Lang.Laws.PartyGuestsSem
public meta import Rel.Programs.PartyCalc
public meta import Rel.Lang.PreludeLeanDen
public meta import Rel.Lang.Laws.PartyGuestsSem

@[expose] public section

/-! # The den bridge of `Rel/Programs/PartyCalc.lean`: its rows read as the pointwise facts of `PartyGuestsSem`

Pointwise only here: `fold` is the forest fold `Lang.forestStep` cut to `E.U` at each node, `under` is `UnderR`,
`subseq` the sublists, `𝟙 − dom(∋ ∩ (∋ B))` the independent lists, `setify` `Λ(∋)`. -/

namespace Rel.Programs.companyParty
open Rel Rel.Prog Rel.Prelude
open Rel.Lang (forestStep SF CH UnderR SimpleR IndepL lamDen memDen mapDen)

/-- The employees `0…11`: `E.U` is their coreflexive. -/
def inE (e : Int64) : Prop := 0 ≤ e.toInt ∧ e.toInt ≤ 11

theorem EU_eq : E.U = Core.Rel.corefl inE := rfl

/-- `ran(nil)` holds the empty list only. -/
theorem ranNilIff {B : Obj} (v : B.L.El) : (∃ a, (ran (nil : Obj.one ⟶ B.L)) a v) ↔ v = [] := by
  constructor
  · rintro ⟨a, -, u, -, h⟩; exact (nilIff u v).1 h
  · intro h; exact ⟨v, rfl, (), (nilIff _ _).2 h, (nilIff _ _).2 h⟩

/-- `concat` flattens. -/
theorem concatIff {B : Obj} (xss : B.L.L.El) (ys : B.L.El) : (concat : B.L.L ⟶ B.L) xss ys ↔ ys = xss.flatten := by
  obtain ⟨yss, rfl⟩ : ∃ yss, xss = yss.reverse := ⟨xss.reverse, xss.reverse_reverse.symm⟩
  induction yss generalizing ys with
  | nil =>
    show Lang.foldDen _ _ [] ys ↔ _
    rw [Lang.foldDen_empty, ranNilIff]; rfl
  | cons zs yss ih =>
    rw [List.reverse_cons]
    show Lang.foldDen _ _ (yss.reverse ++ [zs]) ys ↔ _
    rw [Lang.foldDen_snoc, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    constructor
    · rintro ⟨u, hu, hc⟩
      rw [(catRP_iff _ _ _).1 hc, (ih u).1 hu]
    · rintro rfl
      exact ⟨_, (ih _).2 rfl, (catRP_iff _ _ _).2 rfl⟩

/-- `subseq` relates a list to its sublists. -/
theorem subseqIff {B : Obj} (xs ys : B.L.El) : (subseq : B.L ⟶ B.L) xs ys ↔ ys.Sublist xs :=
  Lang.foldDen_sublist ranNilIff (fun u x v => by
    simp only [Pi.sup_apply, sup_Prop_eq, snocIff, Prog.π₁, Core.Rel.π₁, Core.Rel.graph]) xs ys

theorem LIff {A B : Obj} (S : A ⟶ B) (xs : A.L.El) (ys : B.L.El) : L S xs ys ↔ mapDen S xs ys := by
  rw [L, ← Lang.mapDen_eq_listRelator]

/-- The step `⟨include, π₂ F(C) concat⟩` is `Lang.SX C`: `S` and `⟨include, exclude₁(r)⟩` are its instances. -/
theorem stepEq (C : E.L × E.L ⟶ E.L) : (pair incl (π₂ ≫ L C ≫ concat) : E × (E.L × E.L).L ⟶ E.L × E.L) = Lang.SX C := by
  refine Core.Rel.ext fun q w => ?_
  rw [Lang.SX_iff]
  have hg : ∀ (m : List (Obj.El (.prod (.arr .long) (.arr .long)))) (w : List (Obj.El (.arr .long))),
      mapDen (A := .prod (.arr .long) (.arr .long)) (B := .arr .long) (Core.Rel.graph Prod.snd) m w ↔
        w = m.map Prod.snd := Lang.mapDen_graph (A := .prod (.arr .long) (.arr .long)) (B := .arr .long) Prod.snd
  simp only [incl, pair, prod, Prog.π₂, Core.Rel.π₂, Core.Rel.rpair,
    Core.Rel.rprodMap, Relation.Comp, cons, Core.Rel.graph, LIff, concatIff, hg]
  constructor
  · intro h; aesop
  · rintro ⟨h1, qs, hq, h2⟩; aesop

/-- The fold's step `S = ⟨include, exclude⟩` is `Lang.SF`. -/
theorem S_eq : (S : E × (E.L × E.L).L ⟶ E.L × E.L) = SF := stepEq choose

/-- The program's forest hylo at any step `T`: unfold by `⟨𝟙, kids(B)⟩` cut to `E.U`, fold by `T`, is the forest fold of
    `T` whose children are cut to `E.U`. `fold`, `gfold` and `c` are its instances. -/
theorem hyloEq {V : Obj} (B : E ⟶ E) (T : E × V.L ⟶ V) :
    Core.Rel.mu (fun X : E ⟶ V => E.U ≫ pair 𝟙 (kids B) ≫ prod 𝟙 (L X) ≫ T) =
      Core.Rel.mu (forestStep (Core.Rel.corefl inE ≫ lamDen B°) T) := by
  have hk : kids B = lamDen B° := Λ_elems _
  congr 1; funext X; rw [hk]
  refine Core.Rel.ext fun e w => ?_
  rw [Lang.forestStep_iff]
  simp only [EU_eq, pair, prod, Relation.Comp, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.corefl,
    LIff, Prod.exists]
  constructor
  · rintro ⟨_, ⟨rfl, he⟩, a, ks, ⟨rfl, hk⟩, b, vs, ⟨rfl, hm⟩, hs⟩
    exact ⟨ks, vs, ⟨e, ⟨rfl, he⟩, hk⟩, hm, hs⟩
  · rintro ⟨ks, vs, ⟨_, ⟨rfl, he⟩, hk⟩, hm, hs⟩
    exact ⟨e, ⟨rfl, he⟩, e, ks, ⟨rfl, hk⟩, e, vs, ⟨rfl, hm⟩, hs⟩

/-- `fold(B)` is the forest fold of `Lang.SF` whose children are cut to `E.U`. -/
theorem foldEq (B : E ⟶ E) : fold B = Core.Rel.mu (forestStep (Core.Rel.corefl inE ≫ lamDen B°) SF) := by
  rw [← S_eq]; exact hyloEq B S

/-- `kids(B)` is simple: one ascending list of children per employee. -/
theorem kidsSimple (B : E ⟶ E) : ∀ e ks ks', lamDen B° e ks → lamDen B° e ks' → ks = ks' :=
  fun _ _ _ h h' => Lang.lamDen_unique _ h h'

/-- At an employee of `E.U` with a party, `fold(B)` is the uncut forest fold: its value's derivation keeps every
    employee below in `E.U` (`forest_cut`). -/
theorem foldCut (B : E ⟶ E) (hd : E.U ≤ dom (party B)) {e : Int64} (he : inE e) (w : (E.L × E.L).El) :
    fold B e w ↔ Core.Rel.mu (forestStep (lamDen B°) SF) e w := by
  obtain ⟨-, p, ⟨w0, hw0, -⟩, -⟩ := hd e e (And.intro rfl he)
  rw [foldEq] at hw0 ⊢
  exact ⟨fun h => Lang.forest_cut_le (A := .long) (V := .prod (.arr .long) (.arr .long)) (lamDen B°) SF inE e w h, Lang.forest_cut (kidsSimple B) hw0⟩

/-- `party(B)` without the cut to `E.U` at each node: the forest fold of `S` over every employee, then `choose`. -/
def uncutParty (B : E ⟶ E) : E ⟶ E.L := Core.Rel.mu (forestStep (lamDen B°) SF) ≫ CH

/-- `party(B)` on `E.U`, each employee there having a party, is `uncutParty(B)`. -/
@[rel law] theorem partyCut (B : E ⟶ E) (hd : E.U ≤ dom (party B)) : E.U ≫ party B = E.U ≫ uncutParty B := by
  refine Core.Rel.ext fun a p => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨rfl, he⟩, w, hw, hc⟩; exact ⟨a, And.intro rfl he, w, (foldCut B hd he w).1 hw, hc⟩
  · rintro ⟨_, ⟨rfl, he⟩, w, hw, hc⟩; exact ⟨a, And.intro rfl he, w, (foldCut B hd he w).2 hw, hc⟩

/-- `𝟙 − dom(∋ ∩ (∋ B))` holds at the lists with no member the boss of another. -/
theorem indepIff (B : E ⟶ E) (c b : E.L.El) : (𝟙 - dom (∋ ⊓ ∋ ≫ B) : E.L ⟶ E.L) c b ↔ c = b ∧ IndepL B c := by
  constructor
  · rintro ⟨rfl, h⟩
    exact And.intro rfl fun x hx z hz hb => h (And.intro rfl ⟨x, And.intro hx ⟨z, hz, hb⟩, And.intro hx ⟨z, hz, hb⟩⟩)
  · rintro ⟨rfl, h⟩
    exact And.intro rfl fun ⟨_, x, ⟨hx, z, hz, hb⟩, _⟩ => h x hx z hz hb

/-- `setify = Λ(∋)` reads a set back as its ascending list. -/
theorem setifyIff {B : Obj} (p : B.L.El) (s : B.P.El) : (setify : B.L ⟶ B.P) p s ↔ lamDen memDen p (Obj.elems s) :=
  ⟨fun ⟨_, h, e⟩ => (show _ = Obj.elems s from e) ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- **The parties of an employee of `E.U`, as sets, are the independent sets under him** (`partySet_sem`), the fold
    read as the uncut forest fold. Premises: `B°B ≤ 𝟙` and `E.U ≤ dom(party(B))`. -/
@[rel law] theorem partySetForest (B : E ⟶ E) (hs : B° ≫ B ≤ 𝟙) (hd : E.U ≤ dom (party B)) :
    E.U ≫ uncutParty B ≫ setify =
      E.U ≫ Λ (under B) ≫ elems ≫ subseq ≫ (𝟙 - dom (∋ ⊓ ∋ ≫ B)) ≫ setify := by
  have hS : SimpleR B := fun y x z hx hz => hs x z ⟨y, hx, hz⟩
  have hu : Λ (under B) ≫ elems = lamDen (UnderR B) := by rw [Λ_elems]; rfl
  refine Core.Rel.ext fun a s => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨rfl, he⟩, p, ⟨w, hw, hp⟩, hs'⟩
    have hF : ∃ w, Core.Rel.mu (forestStep (lamDen B°) SF) a w := ⟨w, hw⟩
    obtain ⟨L, hL, c, hc, hi, hy⟩ :=
      (Lang.partySet_sem hS a hF (Obj.elems s)).1 ⟨p, ⟨w, hw, hp⟩, (setifyIff (B := E) p s).1 hs'⟩
    refine ⟨a, And.intro rfl he, ?_⟩
    rw [← Relation.comp_assoc, hu]
    exact ⟨L, hL, c, (subseqIff (B := E) L c).2 hc, c, (indepIff B c c).2 (And.intro rfl hi), (setifyIff (B := E) c s).2 hy⟩
  · rintro ⟨_, ⟨rfl, he⟩, h⟩
    rw [← Relation.comp_assoc, hu] at h
    obtain ⟨L, hL, c, hc, b, hb, hy⟩ := h
    obtain ⟨rfl, hi⟩ := (indepIff B c b).1 hb
    obtain ⟨w0, hw0⟩ : ∃ w, fold B a w := by
      obtain ⟨-, p, ⟨w0, hw0, -⟩, -⟩ := hd a a (And.intro rfl he); exact ⟨w0, hw0⟩
    have hF : ∃ w, Core.Rel.mu (forestStep (lamDen B°) SF) a w := ⟨w0, (foldCut B hd he w0).1 hw0⟩
    obtain ⟨p, ⟨w, hw, hp⟩, hy'⟩ :=
      (Lang.partySet_sem hS a hF (Obj.elems s)).2 ⟨L, hL, c, (subseqIff (B := E) L c).1 hc, hi, (setifyIff (B := E) c s).1 hy⟩
    exact ⟨a, And.intro rfl he, p, ⟨w, hw, hp⟩, (setifyIff (B := E) p s).2 hy'⟩

/-! ### The costs at `N`: `cost`, `tally`, `max`, `est(R(r)°)` read as `Lang.Cost`, `Lang.ST`, `Lang.MX`, `Lang.estR` -/

/-- The ratings `0…40`: `N.U` is their coreflexive. -/
def inN (n : Int64) : Prop := 0 ≤ n.toInt ∧ n.toInt ≤ 40

theorem inN_ne_nul {n : Int64} (h : inN n) : n ≠ Alg.nul := by
  rintro rfl; have := h.1; have : Alg.nul.toInt = -2 ^ 63 := by decide
  omega

theorem leqIff (a b : Int64) : (leq N.U : N ⟶ N) a b ↔ inN a ∧ inN b ∧ a ≤ b := by
  unfold leq N.U
  simp only [rel_den, rel_hom, Lang.ordRelDen, Bool.false_eq_true, ↓reduceIte]
  rw [Lang.leqDen_iff]
  simp [Core.Rel.corefl, Lang.leAt, inN]

/-- `F(N) sum N`: words of `N` whose integer sum is a word of `N`. -/
theorem sumIff (ys : List Int64) (s : Int64) :
    (L N.U ≫ sum ≫ N.U : N.L ⟶ N) ys s ↔ (∀ y ∈ ys, inN y) ∧ inN s ∧ s.toInt = Lang.ysum ys := by
  have hs : ∀ zs t, (sum : N.L ⟶ N) zs t ↔ Lang.sumDen .i64 zs t := fun zs t => by rw [← sumAt_long]; exact Iff.rfl
  constructor
  · rintro ⟨zs, hz, t, ht, rfl, hn⟩
    obtain ⟨rfl, hall⟩ := (Lang.mapDen_corefl inN _ _).1 ((LIff _ _ _).1 hz)
    exact ⟨hall, hn, ((Lang.sumDen_nn (fun y hy => (hall y hy).1) _).1 ((hs _ _).1 ht)).2⟩
  · rintro ⟨hall, hn, he⟩
    have := hn.2
    exact ⟨ys, (LIff _ _ _).2 ((Lang.mapDen_corefl inN _ _).2 ⟨rfl, hall⟩), s,
      (hs _ _).2 ((Lang.sumDen_nn (fun y hy => (hall y hy).1) s).2 ⟨by omega, he⟩), rfl, hn⟩

/-- `cost(r)` is `Lang.Cost`: the ratings, each in `N`, sum to a word of `N`. -/
@[rel law] theorem costEq (r : E ⟶ N) : cost r = Lang.Cost r inN := by
  refine Core.Rel.ext fun p n => ?_
  show (∃ ys, L r p ys ∧ (L N.U ≫ sum ≫ N.U : N.L ⟶ N) ys n) ↔ _
  constructor
  · rintro ⟨ys, hm, hs⟩
    obtain ⟨hall, hn, he⟩ := (sumIff ys n).1 hs
    exact ⟨hn, ys, (LIff _ _ _).1 hm, hall, he.symm⟩
  · rintro ⟨hn, ys, hm, hall, he⟩; exact ⟨ys, (LIff _ _ _).2 hm, (sumIff ys n).2 ⟨hall, hn, he.symm⟩⟩

theorem plusIff (a b w : Int64) :
    ((N.U × N.U) ≫ plus ≫ N.U : N × N ⟶ N) (a, b) w ↔ inN a ∧ inN b ∧ inN w ∧ w.toInt = a.toInt + b.toInt := by
  have hs : ∀ v u, (plus : N × N ⟶ N) v u ↔ Lang.stepDen Kernel.Ew.add v u := fun _ _ => Iff.rfl
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨rfl, ha⟩, rfl, hb⟩, u, hu, rfl, hw⟩
    obtain ⟨-, -, h1, h2, rfl⟩ := (Lang.stepDen_add_iff _ _ _).1 ((hs _ _).1 hu)
    have := ha.1; have := ha.2; have := hb.1; have := hb.2
    exact ⟨ha, hb, hw, by rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]⟩
  · rintro ⟨ha, hb, hw, he⟩
    have := ha.1; have := ha.2; have := hb.1; have := hb.2
    have h : a + b = w := by rw [← Int64.toInt_inj, Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega), he]
    exact ⟨(a, b), ⟨⟨rfl, ha⟩, rfl, hb⟩, w, (hs _ _).2 ((Lang.stepDen_add_iff _ _ _).2
      ⟨inN_ne_nul ha, inN_ne_nul hb, by omega, by omega, h.symm⟩), rfl, hw⟩

/-- `(N × N) max N` is `Lang.MX`: the larger of two words of `N`. -/
@[rel law] theorem maxEq : ((N.U × N.U) ≫ Row.max ≫ N.U : N × N ⟶ N) = Lang.MX inN := by
  have hs : ∀ v u, (Row.max : N × N ⟶ N) v u ↔ Lang.stepDen Kernel.Ew.greater v u := fun _ _ => Iff.rfl
  refine Core.Rel.ext fun v m => ?_
  obtain ⟨a, b⟩ := v
  rw [Lang.MX_iff]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨rfl, ha⟩, rfl, hb⟩, u, hu, rfl, -⟩
    exact ⟨ha, hb, ((Lang.stepDen_iff _ _ _).1 ((hs _ _).1 hu)).1.trans (Lang.intStep_greater a b)⟩
  · rintro ⟨ha, hb, rfl⟩
    have hi : inN (if b < a then a else b) := by split <;> assumption
    refine ⟨(a, b), ⟨⟨rfl, ha⟩, rfl, hb⟩, _, (hs _ _).2 ((Lang.stepDen_iff _ _ _).2
      ⟨(Lang.intStep_greater a b).symm, inN_ne_nul hi, ?_⟩), rfl, hi⟩
    simp only [show (Kernel.Ew.greater == Kernel.Ew.add) = false by decide, show (Kernel.Ew.greater == Kernel.Ew.sub) = false by decide,
      show (Kernel.Ew.greater == Kernel.Ew.mul) = false by decide, Bool.false_eq_true, ↓reduceIte]

theorem sndSumIff (q : (E × (N × N).L).El) (s : Int64) :
    (π₂ ≫ L π₂ ≫ L N.U ≫ sum ≫ N.U : E × (N × N).L ⟶ N) q s ↔
      (∀ x ∈ q.2, inN x.2) ∧ inN s ∧ s.toInt = Lang.ysum (q.2.map Prod.snd) := by
  have hg : ∀ (m : List (Obj.El (.prod .long .long))) (w : List Int64),
      mapDen (A := .prod .long .long) (B := .long) (Core.Rel.graph Prod.snd) m w ↔ w = m.map Prod.snd :=
    Lang.mapDen_graph (A := .prod .long .long) (B := .long) Prod.snd
  constructor
  · rintro ⟨_, rfl, ms, hm, hs⟩
    obtain rfl := (hg _ _).1 ((LIff _ _ _).1 hm)
    obtain ⟨hall, hn, he⟩ := (sumIff _ _).1 hs
    exact ⟨fun x hx => hall _ (List.mem_map_of_mem hx), hn, he⟩
  · rintro ⟨hall, hn, he⟩
    refine ⟨q.2, rfl, _, (LIff _ _ _).2 ((hg _ _).2 rfl), (sumIff _ _).2 ⟨?_, hn, he⟩⟩
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hall x hx

theorem incIff (r : E ⟶ N) (q : (E × (N × N).L).El) (w : Int64) :
    (pair (π₁ ≫ r) (π₂ ≫ L π₂ ≫ L N.U ≫ sum ≫ N.U) ≫ (N.U × N.U) ≫ plus ≫ N.U : E × (N × N).L ⟶ N) q w ↔
      ∃ y s, r q.1 y ∧ inN y ∧ (∀ x ∈ q.2, inN x.2) ∧ inN s ∧ s.toInt = Lang.ysum (q.2.map Prod.snd) ∧ inN w ∧
        w.toInt = y.toInt + s.toInt := by
  constructor
  · rintro ⟨⟨y, s⟩, ⟨⟨_, rfl, hy⟩, hs⟩, hp⟩
    obtain ⟨hyu, hsu, hw, he⟩ := (plusIff y s w).1 hp
    obtain ⟨hall, -, hse⟩ := (sndSumIff q s).1 hs
    exact ⟨y, s, hy, hyu, hall, hsu, hse, hw, he⟩
  · rintro ⟨y, s, hy, hyu, hall, hsu, hse, hw, he⟩
    exact ⟨(y, s), ⟨⟨_, rfl, hy⟩, (sndSumIff q s).2 ⟨hall, hsu, hse⟩⟩, (plusIff y s w).2 ⟨hyu, hsu, hw, he⟩⟩

theorem maxSumIff (q : (E × (N × N).L).El) (s : Int64) :
    (π₂ ≫ L (Lang.MX inN) ≫ L N.U ≫ sum ≫ N.U : E × (N × N).L ⟶ N) q s ↔
      ∃ ms, mapDen (Lang.MX inN) q.2 ms ∧ inN s ∧ s.toInt = Lang.ysum ms := by
  constructor
  · rintro ⟨_, rfl, ms, hm, hs⟩
    obtain ⟨-, hn, he⟩ := (sumIff _ _).1 hs
    exact ⟨ms, (LIff _ _ _).1 hm, hn, he⟩
  · rintro ⟨ms, hm, hn, he⟩
    refine ⟨q.2, rfl, ms, (LIff _ _ _).2 hm, (sumIff _ _).2 ⟨fun m hm' => ?_, hn, he⟩⟩
    obtain ⟨x, -, hx⟩ := Lang.mapDen_mem hm m hm'
    obtain ⟨ha, hb, rfl⟩ := (Lang.MX_iff _ _ _).1 hx
    split <;> assumption

/-- `tally(r)` is `Lang.ST`. -/
theorem tallyEq (r : E ⟶ N) : tally r = Lang.ST r inN := by
  unfold tally; rw [maxEq]
  exact Core.Rel.ext fun q w => (and_congr (incIff r q w.1) (maxSumIff q w.2)).trans (Lang.ST_iff r inN q w).symm

/-- A child of an employee of `E.U` is in `E.U` (`B ⊑ E.U B`). -/
theorem kidsIn (B : E ⟶ E) (hb : B ≤ E.U ≫ B) (e : Int64) (ks : List Int64) (_ : inE e) (hk : lamDen B° e ks)
    (k : Int64) (hk' : k ∈ ks) : inE k := by
  obtain ⟨_, ⟨rfl, h⟩, -⟩ := hb k e ((((Lang.lamDen_iff _ _ _).1 hk).2 k).1 hk'); exact h

/-- At an employee of `E.U`, `fold(B)` is the uncut forest fold (`B ⊑ E.U B`). -/
theorem foldIn (B : E ⟶ E) (hb : B ≤ E.U ≫ B) {e : Int64} (he : inE e) (w : (E.L × E.L).El) :
    fold B e w ↔ Core.Rel.mu (forestStep (lamDen B°) SF) e w := by
  rw [foldEq]; exact Lang.forest_cut_iff (kidsIn B hb) he w

/-- `r°r ⊑ 𝟙`: `r` is simple. -/
theorem rSimple (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (e y y' : Int64) (h : r e y) (h' : r e y') : y = y' :=
  hr y y' ⟨e, h, h'⟩

/-- `E.U party(B) ⊑ party(B) dom(cost(r))`: every party of an employee of `E.U` costs a word of `N`. -/
theorem partyCostP (B : E ⟶ E) (r : E ⟶ N) (hb : B ≤ E.U ≫ B) (hc : E.U ≫ party B ≤ party B ≫ dom (cost r))
    (e : Int64) (p : (E.L × E.L).El) (q : E.L.El) (he : inE e) (hp : Core.Rel.mu (forestStep (lamDen B°) SF) e p)
    (hq : CH p q) : ∃ n, inN n ∧ Lang.CostI r inN q n.toInt := by
  obtain ⟨q', -, rfl, n, hn, -⟩ := hc e q ⟨e, ⟨rfl, he⟩, p, (foldIn B hb he p).2 hp, hq⟩
  rw [costEq] at hn; exact ⟨n, hn.1, hn.2⟩

/-- `E.U ⊑ dom(Λ(party(B)))`: an employee of `E.U` has the list of his parties, each from an uncut fold pair. -/
theorem partyList (B : E ⟶ E) (hb : B ≤ E.U ≫ B) (hl : E.U ≤ dom (Λ (party B))) {a : Int64} (he : inE a) :
    ∃ Lp, lamDen (party B) a Lp ∧ ∀ q, q ∈ Lp ↔ ∃ p, Core.Rel.mu (forestStep (lamDen B°) SF) a p ∧ CH p q := by
  obtain ⟨-, s, ⟨Lp, hLp, -⟩, -⟩ := hl a a ⟨rfl, he⟩
  refine ⟨Lp, hLp, fun q => (((Lang.lamDen_iff _ _ _).1 hLp).2 q).trans ?_⟩
  exact ⟨fun ⟨w, hw, hq⟩ => ⟨w, (foldIn B hb he w).1 hw, hq⟩, fun ⟨w, hw, hq⟩ => ⟨w, (foldIn B hb he w).2 hw, hq⟩⟩

/-- `Λ(X) est(R(r)°)` is `lamDen(X) Lang.estR`: a member of the list of `X`-images no other one outweighs. -/
@[rel law] theorem lamEst {A : Obj} (X : A ⟶ E.L) (r : E ⟶ N) : Λ X ≫ est (R r)° = lamDen X ≫ Lang.estR r inN := by
  have hQ : ∀ c d, ((R r)° : E.L ⟶ E.L) c d ↔ ∃ a b, Lang.Cost r inN c a ∧ Lang.Cost r inN d b ∧ b ≤ a := by
    intro c d
    show (∃ b, cost r d b ∧ ∃ a, (leq N.U : N ⟶ N) b a ∧ cost r c a) ↔ _
    simp only [costEq, leqIff]
    constructor
    · rintro ⟨b, hb, a, ⟨-, -, hab⟩, ha⟩; exact ⟨a, b, ha, hb, hab⟩
    · rintro ⟨a, b, ha, hb, hab⟩; exact ⟨b, hb, a, ⟨hb.1, ha.1, hab⟩, ha⟩
  refine Core.Rel.ext fun x c => ⟨?_, ?_⟩
  · rintro ⟨s, ⟨l, hl, hs⟩, ⟨_, rfl, hm⟩, hall⟩
    obtain rfl : l = Obj.elems s := hs
    refine ⟨_, hl, (Lang.estR_iff _ c).2 ⟨hm, fun d hd => ?_⟩⟩
    rcases hall d ⟨_, rfl, hd⟩ with h | h
    · exact Or.inr ((hQ c d).1 h)
    · exact Or.inl h.symm
  · rintro ⟨l, hl, hE⟩
    obtain ⟨hm, hmax⟩ := (Lang.estR_iff l c).1 hE
    have hl' : (Λ X ≫ elems) x l := by rw [Λ_elems]; exact hl
    obtain ⟨s, hs, rfl⟩ := hl'
    refine ⟨s, hs, ⟨_, rfl, hm⟩, fun d ⟨_, e, hd⟩ => ?_⟩
    obtain rfl : _ = Obj.elems s := e
    rcases hmax d hd with h | h
    · exact Or.inr h.symm
    · exact Or.inl ((hQ c d).2 h)

/-- `c(B, r)` without the cut to `E.U` at each node, its step read as `Lang.ST`. -/
def uncutC (B : E ⟶ E) (r : E ⟶ N) : E ⟶ N × N := Core.Rel.mu (forestStep (lamDen B°) (Lang.ST r inN))

/-- On `E.U` the program's forest hylo at step `T` is the uncut forest fold (`B ⊑ E.U B`: the recursion stays in
    `E.U`). -/
theorem hyloCut {V : Obj} (B : E ⟶ E) (T : E × V.L ⟶ V) (hb : B ≤ E.U ≫ B) :
    E.U ≫ Core.Rel.mu (fun X : E ⟶ V => E.U ≫ pair 𝟙 (kids B) ≫ prod 𝟙 (L X) ≫ T) =
      E.U ≫ Core.Rel.mu (forestStep (lamDen B°) T) := by
  refine Core.Rel.ext fun a w => ⟨?_, ?_⟩ <;> rintro ⟨_, ⟨rfl, he⟩, h⟩ <;> refine ⟨a, ⟨rfl, he⟩, ?_⟩
  · rw [hyloEq] at h; exact (Lang.forest_cut_iff (kidsIn B hb) he w).1 h
  · rw [hyloEq]; exact (Lang.forest_cut_iff (kidsIn B hb) he w).2 h

/-- On `E.U` `c(B, r)` is `uncutC`. -/
@[rel law] theorem cCut (B : E ⟶ E) (r : E ⟶ N) (hb : B ≤ E.U ≫ B) : E.U ≫ c B r = E.U ≫ uncutC B r := by
  unfold uncutC; rw [← tallyEq]; exact hyloCut B (tally r) hb

/-- **The larger best cost is the cost of a best party** (`Lang.cMax_sem`), on `E.U`. Premises: `r` simple, `B ⊑ E.U B`,
    `E.U ⊑ dom(Λ(party(B)))`, `E.U party(B) ⊑ party(B) dom(cost(r))`. -/
@[rel law] theorem uncutMax (B : E ⟶ E) (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (hb : B ≤ E.U ≫ B)
    (hl : E.U ≤ dom (Λ (party B))) (hc : E.U ≫ party B ≤ party B ≫ dom (cost r)) :
    E.U ≫ uncutC B r ≫ Lang.MX inN = E.U ≫ lamDen (party B) ≫ Lang.estR r inN ≫ Lang.Cost r inN := by
  refine Core.Rel.ext fun a n => ⟨?_, ?_⟩ <;> rintro ⟨_, ⟨rfl, he⟩, h⟩ <;> refine ⟨a, ⟨rfl, he⟩, ?_⟩ <;>
    obtain ⟨Lp, hLp, hL⟩ := partyList B hb hl he <;>
    have key := Lang.cMax_sem (kidsSimple B) (rSimple r hr) (kidsIn B hb) (partyCostP B r hb hc) a he n Lp hL
  · obtain ⟨p, hp, hmax, hcost⟩ := key.1 h
    exact ⟨Lp, hLp, p, (Lang.estR_iff Lp p).2 ⟨hp, hmax⟩, hcost⟩
  · obtain ⟨Lp', hLp', p, hE, hcost⟩ := h
    obtain rfl := Lang.lamDen_unique _ hLp hLp'
    obtain ⟨hp, hmax⟩ := (Lang.estR_iff Lp p).1 hE
    exact key.2 ⟨p, hp, hmax, hcost⟩

/-! ### The greedy fold: `gfold(B, r)` read as the forest fold of `Lang.SG` -/

/-- `⟨include, exclude₁(r)⟩` is `Lang.SG`: exclude keeps the better part `Λ(choose) est(R(r)°)` of each child's pair. -/
theorem gStepEq (r : E ⟶ N) : (pair incl (exclude₁ r) : E × (E.L × E.L).L ⟶ E.L × E.L) = Lang.SG r inN :=
  (stepEq _).trans (congrArg Lang.SX (lamEst choose r))

/-- `gfold(B, r)` without the cut to `E.U` at each node, its step read as `Lang.SG`. -/
def uncutG (B : E ⟶ E) (r : E ⟶ N) : E ⟶ E.L × E.L := Core.Rel.mu (forestStep (lamDen B°) (Lang.SG r inN))

/-- On `E.U` `gfold(B, r)` is `uncutG`. -/
@[rel law] theorem gfoldCut (B : E ⟶ E) (r : E ⟶ N) (hb : B ≤ E.U ≫ B) : E.U ≫ gfold B r = E.U ≫ uncutG B r := by
  unfold uncutG; rw [← gStepEq]; exact hyloCut B _ hb

/-- **The better part of the greedy pair is a best party** (`Lang.gfoldBest_sem`), on `E.U`. Premises as `uncutMax`. -/
@[rel law] theorem uncutGreedy (B : E ⟶ E) (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (hb : B ≤ E.U ≫ B)
    (hl : E.U ≤ dom (Λ (party B))) (hc : E.U ≫ party B ≤ party B ≫ dom (cost r)) :
    E.U ≫ uncutG B r ≫ lamDen choose ≫ Lang.estR r inN ≤ E.U ≫ lamDen (party B) ≫ Lang.estR r inN := by
  rintro a p ⟨_, ⟨rfl, he⟩, g, hg, hp⟩
  obtain ⟨Lp, hLp, hL⟩ := partyList B hb hl he
  exact ⟨a, ⟨rfl, he⟩, Lp, hLp, Lang.gfoldBest_sem (hr := rSimple r hr) (hKE := kidsIn B hb)
    (hP := partyCostP B r hb hc) a he g hg p hp Lp hL⟩

/-! ### The guests: `win` and `guests` read as the `W` and `G` of `Lang.guestsBest_sem` -/

/-- `win(B, r)` holds at `x`: the include cost of `x` is at least its exclude cost. -/
def inW (B : E ⟶ E) (r : E ⟶ N) (x : Int64) : Prop := win B r x x

theorem winIff (B : E ⟶ E) (r : E ⟶ N) (x y : Int64) : win B r x y ↔ x = y ∧ inW B r x := by
  constructor
  · rintro ⟨h, s⟩; subst h; exact ⟨rfl, rfl, s⟩
  · rintro ⟨rfl, s⟩; exact s

/-- On `E.U` `c(B, r)` reads `uncutC`. -/
theorem cIff (B : E ⟶ E) (r : E ⟶ N) (hb : B ≤ E.U ≫ B) {x : Int64} (he : inE x) (w : (N × N).El) :
    c B r x w ↔ uncutC B r x w := by
  have h := congrFun (congrFun (cCut B r hb) x) w
  constructor
  · intro hc
    obtain ⟨_, ⟨rfl, -⟩, h'⟩ := cast h (show (E.U ≫ c B r) x w from ⟨x, ⟨rfl, he⟩, hc⟩)
    exact h'
  · intro hc
    obtain ⟨_, ⟨rfl, -⟩, h'⟩ := cast h.symm (show (E.U ≫ uncutC B r) x w from ⟨x, ⟨rfl, he⟩, hc⟩)
    exact h'

/-- At an employee of `E.U`, `win` holds iff the include cost is the larger (`r` simple, so `c` has one value). -/
theorem winCB (B : E ⟶ E) (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (hb : B ≤ E.U ≫ B) {x : Int64} (he : inE x)
    (w : (N × N).El) (hw : uncutC B r x w) : inW B r x ↔ w.2 ≤ w.1 := by
  have hf : ∀ w', c B r x w' → w' = w := fun w' h => Lang.tally_fun (rSimple r hr) ((cIff B r hb he w').1 h) hw
  have hc : c B r x w := (cIff B r hb he w).2 hw
  obtain ⟨hu1, hu2, -⟩ := Lang.tally_best (kidsSimple B) (rSimple r hr) x w hw
  constructor
  · rintro ⟨-, n, ⟨⟨w1, h1, a, ha, hle⟩, w2, h2, hn⟩, -⟩
    cases ha; cases hn; obtain rfl := hf w1 h1; obtain rfl := hf w2 h2; exact ((leqIff _ _).1 hle).2.2
  · intro hle
    refine ⟨rfl, w.2, ?_, ?_⟩ <;> exact ⟨⟨w, hc, w.1, rfl, (leqIff _ _).2 ⟨hu2, hu1, hle⟩⟩, w, hc, rfl⟩

/-- A step of `guests`: from a winner to his grandchildren, from a loser to his children. -/
theorem stepIff (B : E ⟶ E) (r : E ⟶ N) (x m : Int64) :
    (win B r ≫ B° ≫ B° ⊔ (𝟙 - win B r) ≫ B° : E ⟶ E) x m ↔
      (inW B r x ∧ ∃ k, B k x ∧ B m k) ∨ (¬ inW B r x ∧ B m x) := by
  constructor
  · rintro (⟨z, hz, k, hk, hm⟩ | ⟨z, ⟨rfl, hn⟩, hm⟩)
    · obtain ⟨rfl, hw⟩ := (winIff B r x z).1 hz; exact .inl ⟨hw, k, hk, hm⟩
    · exact .inr ⟨fun hw => hn ((winIff B r x x).2 ⟨rfl, hw⟩), hm⟩
  · rintro (⟨hw, k, hk, hm⟩ | ⟨hn, hm⟩)
    · exact .inl ⟨x, (winIff B r x x).2 ⟨rfl, hw⟩, k, hk, hm⟩
    · exact .inr ⟨x, ⟨rfl, fun h => hn ((winIff B r x x).1 h).2⟩, hm⟩

/-- `guests(B, r)` unfolded once: a winner brings himself and his grandchildren's guests, a loser his children's. -/
theorem guestsIff (B : E ⟶ E) (r : E ⟶ N) (x y : Int64) : guests B r x y ↔
    (inW B r x ∧ (y = x ∨ ∃ k, B k x ∧ ∃ g, B g k ∧ guests B r g y)) ∨ (¬ inW B r x ∧ ∃ k, B k x ∧ guests B r k y) := by
  have hg : ∀ x y, guests B r x y ↔
      Lang.UnderR (win B r ≫ B° ≫ B° ⊔ (𝟙 - win B r) ≫ B° : E ⟶ E)° x y ∧ inW B r y := fun x y => by
    constructor
    · rintro ⟨z, hz, hw⟩; obtain ⟨rfl, hw⟩ := (winIff B r z y).1 hw; exact ⟨hz, hw⟩
    · rintro ⟨hz, hw⟩; exact ⟨y, hz, (winIff B r y y).2 ⟨rfl, hw⟩⟩
  rw [hg x y, Lang.under_iff]
  by_cases hw : inW B r x
  · constructor
    · rintro ⟨rfl | ⟨m, hs, hu⟩, hwy⟩
      · exact .inl ⟨hw, .inl rfl⟩
      · rcases (stepIff B r x m).1 hs with ⟨-, k, hk, hm⟩ | ⟨hn, -⟩
        · exact .inl ⟨hw, .inr ⟨k, hk, m, hm, (hg m y).2 ⟨hu, hwy⟩⟩⟩
        · exact absurd hw hn
    · rintro (⟨-, rfl | ⟨k, hk, g, hg', hu⟩⟩ | ⟨hn, -⟩)
      · exact ⟨.inl rfl, hw⟩
      · obtain ⟨hu, hwy⟩ := (hg g y).1 hu
        exact ⟨.inr ⟨g, (stepIff B r x g).2 (.inl ⟨hw, k, hk, hg'⟩), hu⟩, hwy⟩
      · exact absurd hw hn
  · constructor
    · rintro ⟨rfl | ⟨m, hs, hu⟩, hwy⟩
      · exact absurd hwy hw
      · rcases (stepIff B r x m).1 hs with ⟨hw', -⟩ | ⟨-, hm⟩
        · exact absurd hw' hw
        · exact .inr ⟨hw, m, hm, (hg m y).2 ⟨hu, hwy⟩⟩
    · rintro (⟨hw', -⟩ | ⟨-, m, hm, hu⟩)
      · exact absurd hw' hw
      · obtain ⟨hu, hwy⟩ := (hg m y).1 hu
        exact ⟨.inr ⟨m, (stepIff B r x m).2 (.inr ⟨hw, hm⟩), hu⟩, hwy⟩

/-- **The guests of an employee form, as a set, a best party** (`Lang.guestsBest_sem`), on `E.U`. Premises as
    `uncutMax` and `E.U ⊑ dom(party(B))` (each employee has a fold value, so `c` has one). -/
@[rel law] theorem guestsLaw (B : E ⟶ E) (r : E ⟶ N) (hr : r° ≫ r ≤ 𝟙) (hb : B ≤ E.U ≫ B)
    (hd : E.U ≤ dom (party B)) (hl : E.U ≤ dom (Λ (party B))) (hc : E.U ≫ party B ≤ party B ≫ dom (cost r)) :
    E.U ≫ Λ (guests B r) ≤ E.U ≫ lamDen (party B) ≫ Lang.estR r inN ≫ (setify : E.L ⟶ E.P) := by
  rintro a s ⟨_, ⟨rfl, he⟩, l, hl', hs⟩
  obtain rfl : l = Obj.elems s := hs
  obtain ⟨Lp, hLp, hL⟩ := partyList B hb hl he
  obtain ⟨-, q0, ⟨p0, hp0, -⟩, -⟩ := hd a a ⟨rfl, he⟩
  obtain ⟨q, hq, hqL, hbest⟩ := Lang.guestsBest_sem (G := guests B r) (W := inW B r) (hG := guestsIff B r)
    (hKE := kidsIn B hb) (hW := fun x w hx hw => winCB B r hr hb hx w hw) (hr := rSimple r hr)
    (hP := partyCostP B r hb hc) a he p0 ((foldIn B hb he p0).1 hp0) Lp hL
  obtain ⟨pw, hmem⟩ := (Lang.lamDen_iff _ _ _).1 hl'
  exact ⟨a, ⟨rfl, he⟩, Lp, hLp, q, (Lang.estR_iff Lp q).2 ⟨hqL, hbest⟩,
    (setifyIff (B := E) q s).2 ((Lang.lamDen_iff _ _ _).2 ⟨pw, fun b => (hmem b).trans (hq b).symm⟩)⟩

end Rel.Programs.companyParty
