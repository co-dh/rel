import Rel.Programs.PartyCalc
import Rel.Lang.PreludeLeanDen
import Rel.Lang.Laws.PartyGuestsSem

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

/-- The fold's step `S = ⟨include, exclude⟩` is `Lang.SF`. -/
theorem S_eq : (S : E × (E.L × E.L).L ⟶ E.L × E.L) = SF := by
  refine Core.Rel.ext fun q w => ?_
  show _ ↔ Lang.SX CH q w
  rw [Lang.SX_iff]
  have hg : ∀ (m : List (Obj.El (.prod (.arr .long) (.arr .long)))) (w : List (Obj.El (.arr .long))),
      mapDen (A := .prod (.arr .long) (.arr .long)) (B := .arr .long) (Core.Rel.graph Prod.snd) m w ↔
        w = m.map Prod.snd := Lang.mapDen_graph (A := .prod (.arr .long) (.arr .long)) (B := .arr .long) Prod.snd
  simp only [S, incl, exclude, choose, pair, prod, Prog.π₁, Prog.π₂, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.rpair,
    Core.Rel.rprodMap, Relation.Comp, cons, Core.Rel.graph, LIff, concatIff, hg, CH]
  constructor
  · intro h; aesop
  · rintro ⟨h1, qs, hq, h2⟩; aesop

/-- `fold(B)` is the forest fold of `Lang.SF` whose children are cut to `E.U`. -/
theorem foldEq (B : E ⟶ E) : fold B = Core.Rel.mu (forestStep (Core.Rel.corefl inE ≫ lamDen B°) SF) := by
  have hk : kids B = lamDen B° := Λ_elems _
  unfold fold; congr 1; funext X; rw [S_eq, hk]
  refine Core.Rel.ext fun e w => ?_
  rw [Lang.forestStep_iff]
  simp only [EU_eq, pair, prod, Relation.Comp, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.corefl,
    LIff, Prod.exists]
  constructor
  · rintro ⟨_, ⟨rfl, he⟩, a, ks, ⟨rfl, hk⟩, b, vs, ⟨rfl, hm⟩, hs⟩
    exact ⟨ks, vs, ⟨e, ⟨rfl, he⟩, hk⟩, hm, hs⟩
  · rintro ⟨ks, vs, ⟨_, ⟨rfl, he⟩, hk⟩, hm, hs⟩
    exact ⟨e, ⟨rfl, he⟩, e, ks, ⟨rfl, hk⟩, e, vs, ⟨rfl, hm⟩, hs⟩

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

end Rel.Programs.companyParty
