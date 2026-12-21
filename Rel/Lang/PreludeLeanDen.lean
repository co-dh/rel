module public import Rel.Programs.Prelude.Lean
public import Rel.Lang.DfnLaw
public import Rel.Lang.Laws.PermConv
public import Rel.Lang.LoopMerge
public import Mathlib.Data.List.Permutation public meta import Rel.Programs.Prelude.Lean public meta import Rel.Lang.DfnLaw public meta import Rel.Lang.Laws.PermConv public meta import Rel.Lang.LoopMerge public meta import Mathlib.Data.List.Permutation @[expose] public section

/-! The meanings of the rows a Lean-prelude definition runs as (`Prim.isDef`), stated as that definition, in the
    simp set `rel_den`: a program's `den` then meets the definition where its run term holds the row. Not in the
    prelude module itself, whose declarations are Rel only (`progLinter`). Also the pointwise laws of a prelude word
    that a calc cites (`tails` is simple, and its unfold on a non-empty list). -/

namespace Rel.Prelude
open Rel Rel.Prog

variable {A : Obj}

/-- `perm = bagify bagify°`: the arrays `perm` relates are those with one bag (`permDen_iff`, `bagify_perm`); the
    bridge by which a `perm` step of B&dM §6.6 is a law of the surjective map `bagify`. -/
@[rel law] theorem permBag : (perm : A.L ⟶ A.L) = bagify ≫ bagify° := by
  unfold perm snoc cat
  rw [Prog.snocRow, Prog.catRow]
  unfold nil
  rw [Prog.nilGraph]
  simp only [rel_den, rel_hom]
  refine Eq.trans ?_ ((Core.Rel.ext fun xs ys => Lang.permDen_iff xs ys).trans Lang.bagify_perm.symm)
  refine Core.Rel.ext fun xs ys => ?_
  unfold Lang.permDen
  rw [Lang.foldDen_iff, Lang.foldDen_iff]
  simp [Lang.nilDen, Core.Rel.graph, Function.flip_def]

/-- A count `w` names the length of `a` exactly when `a` is shorter than `2^63` and `w` is its word: the row `length`. -/
theorem lengthWord_iff (a : List A.El) (w : Int64) : ((a.length : Nat) : Int) = w.toInt ↔ (Row.length : A.L ⟶ Obj.long) a w := by
  simp only [Row.length, Lang.lengthDen, Relation.Comp, Core.Rel.corefl, Core.Rel.graph, Function.comp, GT.gt]
  constructor
  · intro h
    have := Int64.toInt_lt w
    refine ⟨a, ⟨rfl, by omega⟩, ?_⟩
    apply Int64.toInt_inj.1; rw [Int64.toInt_ofNat_of_lt (by omega)]; exact h.symm
  · rintro ⟨_, ⟨rfl, h⟩, rfl⟩; rw [Int64.toInt_ofNat_of_lt h]

/-- `length` is simple: a list has one length -/
@[rel law] theorem lengthSimple : (Row.length : A.L ⟶ Obj.long)° ≫ Row.length ≤ 𝟙 := by
  rintro w w' ⟨a, h, h'⟩
  have := (lengthWord_iff a w).2 h; have := (lengthWord_iff a w').2 h'
  exact Int64.toInt_inj.1 (by omega)

/-- a length is a word not below `0`: `length ⊑ length range(0, 2^63 - 1)` -/
@[rel law] theorem lengthRange : (Row.length : A.L ⟶ Obj.long) ≤ Row.length ≫ range 0 9223372036854775807 := by
  intro a w h
  have := (lengthWord_iff a w).2 h; have := Int64.toInt_lt w
  exact ⟨w, h, rfl, by omega, by omega⟩

/-- mapping an entire relation preserves list length: `L(f) length = length` -/
@[rel law] theorem mapLength {B : Obj} {f : A ⟶ B} (hf : dom f = 𝟙) :
    L f ≫ Row.length = Row.length := by
  have hEx : ∀ xs : List A.El, ∃ ys : List B.El, List.Forall₂ f xs ys := by
    intro xs; induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons x xs ih =>
      have hx : dom f x x := by rw [hf]
      obtain ⟨-, y, hy, -⟩ := hx
      obtain ⟨ys, hys⟩ := ih
      exact ⟨y :: ys, .cons hy hys⟩
  funext xs w; apply propext; constructor
  · rintro ⟨ys, hL, hw⟩
    exact (lengthWord_iff _ _).1 (by rw [List.Forall₂.length_eq hL]; exact (lengthWord_iff _ _).2 hw)
  · intro hw
    obtain ⟨ys, hys⟩ := hEx xs
    exact ⟨ys, hys, (lengthWord_iff _ _).1 (by rw [← List.Forall₂.length_eq hys]; exact (lengthWord_iff _ _).2 hw)⟩

/-- mapping a total function commutes with `dom length`: `dom(length) L(f) = L(f) dom(length)` -/
@[rel law] theorem mapDomLength {B : Obj} {f : A ⟶ B} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) :
    dom Row.length ≫ L f = L f ≫ dom Row.length :=
  have hLs : (L f)° ≫ L f ≤ 𝟙 :=
    calc (L f)° ≫ L f = L f° ≫ L f := by rel_step [L] (Core.listRelator.map_recip f)
      _ = L (f° ≫ f) := by rel_step [L] (Core.listRelator.map_comp f° f)
      _ ≤ L 𝟙 := by rel_step [L] (Core.listRelator.map_mono hs)
      _ = 𝟙 := by rel_step [L] (Core.listRelator.map_id B.El)
  calc dom Row.length ≫ L f = dom (L f ≫ Row.length) ≫ L f := by rel_step [] (mapLength he)
    _ = L f ≫ dom Row.length := (simpleDomComp Row.length hLs).symm

/-- `split(n) = cat° (sized(n) × 𝟙)`: the row `splitAt` at the count `n` names is the specification's cut. -/
theorem split_eq (n : Obj.one ⟶ Obj.long) : (split n : A.L ⟶ A.L × A.L) = cat° ≫ (sized n × 𝟙) := by
  refine Core.Rel.ext fun xs q => ?_
  simp [split, sized, Row.splitAt, Lang.splitOn, Lang.cutDen, Relation.Comp, pair, Core.Rel.rpair, dom, flip, cat,
    Core.Rel.rprodMap, Pi.inf_apply, inf_Prop_eq, ← lengthWord_iff]
  obtain ⟨a, b⟩ := q
  constructor
  · rintro ⟨w, ⟨u, hu⟩, rfl, hl⟩
    have hL := (lengthWord_iff _ w).1 hl
    exact ⟨a, b, (Prog.catRP_iff a b _).2 rfl, ⟨rfl, u, ⟨w, hL, hu⟩, w, hL, hu⟩, rfl⟩
  · rintro ⟨a', b', hc, ⟨rfl, u, ⟨w, hL, hu⟩, -⟩, rfl⟩
    exact ⟨w, ⟨u, hu⟩, (Prog.catRP_iff _ _ _).1 hc, (lengthWord_iff _ w).2 hL⟩

/-- `rsplit(n) = cat° (𝟙 × sized(n))`: the row `rsplitAt`. -/
theorem rsplit_eq (n : Obj.one ⟶ Obj.long) : (rsplit n : A.L ⟶ A.L × A.L) = cat° ≫ (𝟙 × sized n) := by
  refine Core.Rel.ext fun xs q => ?_
  simp [rsplit, sized, Row.rsplitAt, Lang.splitOn, Lang.cutDen, Relation.Comp, pair, Core.Rel.rpair, dom, flip, cat,
    Core.Rel.rprodMap, Pi.inf_apply, inf_Prop_eq, ← lengthWord_iff]
  obtain ⟨a, b⟩ := q
  constructor
  · rintro ⟨w, ⟨u, hu⟩, rfl, hl⟩
    have hL := (lengthWord_iff _ w).1 hl
    exact ⟨a, b, (Prog.catRP_iff a b _).2 rfl, rfl, rfl, u, ⟨w, hL, hu⟩, w, hL, hu⟩
  · rintro ⟨a', b', hc, rfl, rfl, u, ⟨w, hL, hu⟩, -⟩
    exact ⟨w, ⟨u, hu⟩, (Prog.catRP_iff _ _ _).1 hc, (lengthWord_iff _ w).2 hL⟩

/-- `nil ∋ = ⊥`: the empty list has no member; `nil = Λ ⊥ elems`, then `Λ R (elems ∋) = R` where `Λ ⊥` is entire (`⊥`
    is simple). -/
@[rel law] theorem nilMem {X : Obj} : (nil : X ⟶ A.L) ≫ «∋» = ⊥ :=
  calc (nil : X ⟶ A.L) ≫ «∋» = Λ ⊥ ≫ (elems ≫ «∋») := Relation.comp_assoc ..
    _ = ⊥ := lamEps ⊥ (lamSimpleEntire fun _ _ ⟨_, _, h⟩ => False.elim h)

/-- `𝟙 ≤ perm`: every array is a permutation of itself, as the map `bagify` is entire. -/
@[rel law] theorem idLePerm : 𝟙 ≤ (perm : A.L ⟶ A.L) :=
  calc 𝟙 ≤ bagify ≫ bagify° := Rel.Lang.bagify_entire
    _ = perm := permBag.symm

/-- `nil` is entire: `Λ ⊥` is entire (`⊥` is simple), and so is `elems`. -/
@[rel law] theorem nilEntire {X : Obj} : dom (nil : X ⟶ A.L) = 𝟙 :=
  calc dom (nil : X ⟶ A.L) = dom (Λ (⊥ : X ⟶ A)) := Core.Allegory.dom_comp_entire (C := Core.RelObj) (Λ ⊥) elemsEntire
    _ = 𝟙 := lamSimpleEntire fun _ _ ⟨_, _, h⟩ => False.elim h

/-- `nil` is simple: `Λ ⊥` and `elems` are. -/
@[rel law] theorem nilSimple {X : Obj} : (nil : X ⟶ A.L)° ≫ nil ≤ 𝟙 :=
  calc (nil : X ⟶ A.L)° ≫ nil = elems° ≫ ((Λ (⊥ : X ⟶ A))° ≫ Λ ⊥) ≫ elems := by rel_step [nil] rfl
    _ ≤ elems° ≫ 𝟙 ≫ elems := by rel_step [] (lamSimple (⊥ : X ⟶ A))
    _ ≤ 𝟙 := by rel_step [] (elemsSimple (A := A))

/-- `nil ⊑ Q / ∋`: the empty array's members, none (`nilMem`), are all `Q`-images (`galois_rdiv`). -/
@[rel law] theorem nilRdivMem {X : Obj} (Q : X ⟶ A) : (nil : X ⟶ A.L) ≤ Q / «∋» :=
  (Core.Rel.galois_rdiv «∋»).le_u
    (calc (nil : X ⟶ A.L) ≫ «∋» = ⊥ := nilMem
      _ ≤ Q := bot_le)

/-- `⟨𝟙, nil⟩ cor(Q / ∋)` is entire: an element and the empty array are a pair of `Q / ∋` (`nilRdivMem`). -/
@[rel law] theorem pairNilCorEntire {X : Obj} (Q : X ⟶ A) : dom (⟨𝟙, nil⟩ ≫ cor (Q / «∋») : X ⟶ X × A.L) = 𝟙 :=
  calc dom (⟨𝟙, nil⟩ ≫ cor (Q / «∋») : X ⟶ X × A.L)
      = dom ((⟨𝟙, nil⟩ : X ⟶ X × A.L) ≫ (π₁ ≫ (Q / «∋») ⊓ π₂)) :=
        Core.Allegory.dom_comp_dom (C := Core.RelObj) (⟨𝟙, nil⟩ : X ⟶ X × A.L) (π₁ ≫ (Q / «∋») ⊓ π₂)
    _ = dom ((⟨𝟙, nil⟩ : X ⟶ X × A.L) ≫ π₁ ≫ (Q / «∋») ⊓ (⟨𝟙, nil⟩ : X ⟶ X × A.L) ≫ π₂) := by
        rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (Core.Rel.rpair_simple (R := (𝟙 : X ⟶ X)) (le_of_eq (by rel_step [] (Relation.comp_eq (r := (𝟙 : X ⟶ X)°)))) nilSimple)
          (π₁ ≫ (Q / «∋») : X × A.L ⟶ A.L) π₂)
    _ = dom ((dom (nil : X ⟶ A.L) ≫ 𝟙) ≫ (Q / «∋») ⊓ (⟨𝟙, nil⟩ : X ⟶ X × A.L) ≫ π₂) := by
        rel_step [] (pairOutl (𝟙 : X ⟶ X) (nil : X ⟶ A.L))
    _ = dom ((𝟙 ≫ 𝟙) ≫ (Q / «∋») ⊓ (⟨𝟙, nil⟩ : X ⟶ X × A.L) ≫ π₂) := by rel_step [] (nilEntire (A := A) (X := X))
    _ = dom (Q / «∋» ⊓ dom (𝟙 : X ⟶ X) ≫ nil) := by rel_step [] (pairOutr (𝟙 : X ⟶ X) (nil : X ⟶ A.L))
    _ = dom (Q / «∋» ⊓ nil) := by rel_step [] (domId (A := X))
    _ = dom (nil : X ⟶ A.L) := by rel_step [] (inf_eq_right.2 (nilRdivMem Q))
    _ = 𝟙 := nilEntire

/-- `τ = Λ 𝟙 elems`, the one-element array, is entire: `Λ 𝟙` is (`lamIdEntire`) and `elems` is. -/
@[rel law] theorem tauEntire : dom (Λ (𝟙 : A ⟶ A) ≫ elems) = 𝟙 :=
  calc dom (Λ (𝟙 : A ⟶ A) ≫ elems) = dom (Λ (𝟙 : A ⟶ A)) :=
        Core.Allegory.dom_comp_entire (C := Core.RelObj) (Λ 𝟙) elemsEntire
    _ = 𝟙 := lamIdEntire

/-- `base = ⟨⟨nil, 𝟙⟩, nil⟩`, `a ↦ ([], a, [])`, is simple: each component is. -/
@[rel law] theorem baseSimple : (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L)° ≫ (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≤ 𝟙 :=
  Core.Rel.rpair_simple (Core.Rel.rpair_simple nilSimple (le_of_eq (by rel_step [] (Relation.comp_eq (r := (𝟙 : A ⟶ A)°)))))
    nilSimple

/-- `base` meets the left conjunct of `check'` everywhere: `[]` has no member, so `(a, []) ∈ cor(Q / ∋)`. -/
@[rel law] theorem baseCorFst (Q : A ⟶ A) : dom ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (Q / «∋»)) = 𝟙 :=
  have hs : (⟨nil, 𝟙⟩ : A ⟶ A.L × A)° ≫ (⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≤ 𝟙 :=
    Core.Rel.rpair_simple nilSimple (le_of_eq (by rel_step [] (Relation.comp_eq (r := (𝟙 : A ⟶ A)°))))
  le_antisymm (domLeId _)
    (calc 𝟙 = dom ((⟨𝟙, nil⟩ : A ⟶ A × A.L) ≫ cor (Q / «∋»)) := (pairNilCorEntire Q).symm
      _ = dom (⟨dom (nil : A ⟶ A.L), nil⟩ ≫ cor (Q / «∋»)) := by rel_step [] (nilEntire (A := A) (X := A))
      _ = dom (⟨dom (nil : A ⟶ A.L), dom (𝟙 : A ⟶ A) ≫ nil⟩ ≫ cor (Q / «∋»)) := by rel_step [] (domId (A := A))
      _ = dom (⟨(⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ π₂, dom (𝟙 : A ⟶ A) ≫ nil⟩ ≫ cor (Q / «∋»)) := by
          rel_step [] (pairOutr (nil : A ⟶ A.L) (𝟙 : A ⟶ A))
      _ = dom (⟨(⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ π₂, (⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ π₁⟩ ≫ cor (Q / «∋»)) := by rel_step [] (pairOutl (nil : A ⟶ A.L) (𝟙 : A ⟶ A))
      _ ≤ dom (((⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ ⟨π₂, π₁⟩) ≫ cor (Q / «∋»)) := by rel_step [] (mapCompPairGe (π₂ : A.L × A ⟶ A) π₁ hs)
      _ = dom ((dom (nil : A ⟶ A.L) ≫ (⟨nil, 𝟙⟩ : A ⟶ A.L × A)) ≫ ⟨π₂, π₁⟩ ≫ cor (Q / «∋»)) := by rel_step [] (nilEntire (A := A) (X := A))
      _ = dom ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (Q / «∋»)) := by rel_step [] (pairOutl (⟨nil, 𝟙⟩ : A ⟶ A.L × A) (nil : A ⟶ A.L)))

/-- `base` meets the right conjunct of `check'` everywhere: `(a, []) ∈ cor(Q / ∋)`. -/
@[rel law] theorem baseCorSnd (Q : A ⟶ A) : dom ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ ⟨π₁ ≫ π₂, π₂⟩ ≫ cor (Q / «∋»)) = 𝟙 :=
  have hn : dom (⟨nil, 𝟙⟩ : A ⟶ A.L × A) = 𝟙 := by
    rw [pair, Core.Rel.rpair_eq_pair]; exact Core.Allegory.pair_entire (C := Core.RelObj) Core.Rel.isProduct nilEntire domId
  le_antisymm (domLeId _)
    (calc 𝟙 = dom ((⟨𝟙, nil⟩ : A ⟶ A × A.L) ≫ cor (Q / «∋»)) := (pairNilCorEntire Q).symm
      _ = dom (⟨dom (nil : A ⟶ A.L), nil⟩ ≫ cor (Q / «∋»)) := by rel_step [] (nilEntire (A := A) (X := A))
      _ = dom (⟨(⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ π₂, nil⟩ ≫ cor (Q / «∋»)) := by rel_step [] (pairOutr (nil : A ⟶ A.L) (𝟙 : A ⟶ A))
      _ = dom (⟨(dom (nil : A ⟶ A.L) ≫ (⟨nil, 𝟙⟩ : A ⟶ A.L × A)) ≫ π₂, nil⟩ ≫ cor (Q / «∋»)) := by rel_step [] (nilEntire (A := A) (X := A))
      _ = dom (⟨((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ π₁) ≫ π₂, nil⟩ ≫ cor (Q / «∋»)) := by rel_step [] (pairOutl (⟨nil, 𝟙⟩ : A ⟶ A.L × A) (nil : A ⟶ A.L))
      _ = dom (⟨((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ π₁) ≫ π₂, dom (⟨nil, 𝟙⟩ : A ⟶ A.L × A) ≫ nil⟩ ≫ cor (Q / «∋»)) := by rel_step [] hn
      _ = dom (⟨(⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ π₁ ≫ π₂, (⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ π₂⟩ ≫ cor (Q / «∋»)) := by rel_step [] (pairOutr (⟨nil, 𝟙⟩ : A ⟶ A.L × A) (nil : A ⟶ A.L))
      _ ≤ dom ((⟨⟨nil, 𝟙⟩, nil⟩ : A ⟶ (A.L × A) × A.L) ≫ ⟨π₁ ≫ π₂, π₂⟩ ≫ cor (Q / «∋»)) := by
          rel_step [] (mapCompPairGe (π₁ ≫ π₂ : (A.L × A) × A.L ⟶ A) π₂ baseSimple))


/-- `[] ⧺ ys = ys`: `nil` is a left unit of `cat` (`catRP_iff`). -/
@[rel law] theorem catNilL {X : Obj} (R : X ⟶ A.L) : ⟨nil, R⟩ ≫ cat = R := by
  refine Core.Rel.ext fun x zs => ?_
  simp only [cat, pair, Core.Rel.comp_apply, Core.Rel.rpair]
  refine ⟨fun ⟨p, hp, hc⟩ => ?_, fun h => ⟨([], zs), ⟨(lamBotElems_iff x []).2 rfl, h⟩, (catRP_iff _ _ _).2 rfl⟩⟩
  rw [(catRP_iff p.1 p.2 zs).1 hc, (lamBotElems_iff x p.1).1 hp.1, List.nil_append]
  exact hp.2

/-- `xs ⧺ [] = xs`: `nil` is a right unit of `cat` (`catRP_iff`). -/
@[rel law] theorem catNilR {X : Obj} (R : X ⟶ A.L) : ⟨R, nil⟩ ≫ cat = R := by
  refine Core.Rel.ext fun x zs => ?_
  simp only [cat, pair, Core.Rel.comp_apply, Core.Rel.rpair]
  refine ⟨fun ⟨p, hp, hc⟩ => ?_,
    fun h => ⟨(zs, []), ⟨h, (lamBotElems_iff x []).2 rfl⟩, (catRP_iff _ _ _).2 (List.append_nil zs).symm⟩⟩
  rw [(catRP_iff p.1 p.2 zs).1 hc, (lamBotElems_iff x p.2).1 hp.2, List.append_nil]
  exact hp.1

/-- `(a :: s) ⧺ t = a :: (s ⧺ t)`: `cat` is the right fold of `cons` (`catRP_iff`). -/
@[rel law] theorem consCat {X : Obj} (R : X ⟶ A) (S T : X ⟶ A.L) : ⟨⟨R, S⟩ ≫ cons, T⟩ ≫ cat = ⟨R, ⟨S, T⟩ ≫ cat⟩ ≫ cons := by
  refine Core.Rel.ext fun x zs => ?_
  simp only [cat, pair, cons, Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph]
  constructor
  · rintro ⟨⟨l, t⟩, ⟨⟨⟨a, s⟩, ⟨ha, hs⟩, hl⟩, ht⟩, hc⟩
    replace hc := (catRP_iff _ _ _).1 hc
    refine ⟨(a, s ++ t), ⟨ha, (s, t), ⟨hs, ht⟩, (catRP_iff _ _ _).2 rfl⟩, ?_⟩
    simp_all
  · rintro ⟨⟨a, l⟩, ⟨ha, ⟨s, t⟩, ⟨hs, ht⟩, hl⟩, hz⟩
    replace hl := (catRP_iff _ _ _).1 hl
    refine ⟨(a :: s, t), ⟨⟨(a, s), ⟨ha, hs⟩, rfl⟩, ht⟩, (catRP_iff _ _ _).2 ?_⟩
    simp_all

/-- `r ⧺ (a :: t)` is a permutation of `a :: (r ⧺ t)` (`List.perm_middle`): B&dM p.155, split-step's second case puts
    `a` in front of `y`. -/
@[rel law] theorem catConsPerm {X : Obj} (R : X ⟶ A.L) (S : X ⟶ A) (T : X ⟶ A.L) :
    ⟨R, ⟨S, T⟩ ≫ cons⟩ ≫ cat ≤ ⟨S, ⟨R, T⟩ ≫ cat⟩ ≫ cons ≫ perm := by
  rw [permBag, show (bagify : A.L ⟶ A.Bag) ≫ bagify° = List.Perm from Rel.Lang.bagify_perm]
  intro x zs h
  simp only [cat, pair, cons, Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph] at h ⊢
  obtain ⟨⟨r, l⟩, ⟨hr, ⟨a, t⟩, ⟨ha, ht⟩, hl⟩, hc⟩ := h
  replace hc := (catRP_iff _ _ _).1 hc
  refine ⟨(a, r ++ t), ⟨ha, (r, t), ⟨hr, ht⟩, (catRP_iff _ _ _).2 rfl⟩, a :: (r ++ t), rfl, ?_⟩
  simp only at hl hc
  rw [hc, hl]
  exact List.perm_middle.symm

/-- `perm ∋ = ∋`: a permutation has the members of the array (B&dM p.155 `b inlist x ⟺ b inlist perm(x)`, companion
    (6.6.3e) p.43). `⊒` is `𝟙 ⊑ perm`; `⊑` by fold induction: `perm ⊑ ∋ / ∋` (`galois_rdiv`) as `∋ / ∋` is a prefixed
    point of `perm`'s body (`foldLe`): `nil ∋ = ⊥`, and `add` keeps the members (`catMem`, `snocMem`, `cat` simple). -/
@[rel law] theorem permMem : (perm : A.L ⟶ A.L) ≫ «∋» = «∋» :=
  le_antisymm ((Core.Rel.galois_rdiv «∋»).l_le (foldLe ((Core.Rel.galois_rdiv «∋»).le_u
    (calc ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ nil ⊔ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat) ≫ «∋»
      _ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ nil ≫ «∋» ⊔ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat ≫ «∋» := by
          rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) ((Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ (nil : Obj.one ⟶ A.L)) (Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat) («∋» : A.L ⟶ A))
      _ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ ⊥ ⊔ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat ≫ «∋» := by
          rel_step [] (nilMem (A := A) (X := Obj.one))
      _ = ⊥ ⊔ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat ≫ «∋» := by
          rel_step [] (Core.DistributiveAllegory.comp_bot (C := Core.RelObj) (Z := .of A.El) (Λ (⊥ : Obj.one ⟶ A) ≫ elems)°)
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat ≫ «∋» := by
          rel_step [] (bot_sup_eq (Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ cat ≫ («∋» : A.L ⟶ A)))
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ (π₁ ≫ «∋» ⊔ π₂ ≫ «∋») := by
          rel_step [cat] (catMem (C := A))
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ (⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ π₁ ≫ «∋» ⊔ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ π₂ ≫ «∋») := by
          rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ : (A.L × A.L) × A ⟶ A.L × A.L) (π₁ ≫ «∋») (π₂ ≫ «∋»))
      _ ≤ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ((⟨π₁ ≫ π₁, π₂⟩ ≫ snoc) ≫ «∋» ⊔ ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ π₂ ≫ «∋») := by
          rel_step [] (pairFstLe (⟨π₁ ≫ π₁, π₂⟩ ≫ snoc : (A.L × A.L) × A ⟶ A.L) (π₁ ≫ π₂))
      _ ≤ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ((⟨π₁ ≫ π₁, π₂⟩ ≫ snoc) ≫ «∋» ⊔ (π₁ ≫ π₂) ≫ «∋») := by
          rel_step [] (pairSndLe (⟨π₁ ≫ π₁, π₂⟩ ≫ snoc : (A.L × A.L) × A ⟶ A.L) (π₁ ≫ π₂))
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ (⟨π₁ ≫ π₁, π₂⟩ ≫ (π₁ ≫ «∋» ⊔ π₂) ⊔ π₁ ≫ π₂ ≫ «∋») := by
          rel_step [snoc, cat] (snocMem (A := A))
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ((⟨π₁ ≫ π₁, π₂⟩ ≫ π₁ ≫ «∋» ⊔ ⟨π₁ ≫ π₁, π₂⟩ ≫ π₂) ⊔ π₁ ≫ π₂ ≫ «∋») := by
          rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (⟨π₁ ≫ π₁, π₂⟩ : (A.L × A.L) × A ⟶ A.L × A) (π₁ ≫ «∋») π₂)
      _ ≤ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ (((π₁ ≫ π₁) ≫ «∋» ⊔ ⟨π₁ ≫ π₁, π₂⟩ ≫ π₂) ⊔ π₁ ≫ π₂ ≫ «∋») := by
          rel_step [] (pairFstLe (π₁ ≫ π₁ : (A.L × A.L) × A ⟶ A.L) π₂)
      _ ≤ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ((π₁ ≫ π₁ ≫ «∋» ⊔ π₂) ⊔ π₁ ≫ π₂ ≫ «∋») := by
          rel_step [] (pairSndLe (π₁ ≫ π₁ : (A.L × A.L) × A ⟶ A.L) π₂)
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ ((π₁ ≫ π₁ ≫ «∋» ⊔ π₁ ≫ π₂ ≫ «∋») ⊔ π₂) := by
          rel_step [] (sup_right_comm (π₁ ≫ π₁ ≫ «∋» : (A.L × A.L) × A ⟶ A) π₂ (π₁ ≫ π₂ ≫ «∋»))
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ (π₁ ≫ (π₁ ≫ «∋» ⊔ π₂ ≫ «∋») ⊔ π₂) := by
          rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (π₁ : (A.L × A.L) × A ⟶ A.L × A.L) (π₁ ≫ «∋») (π₂ ≫ «∋»)).symm
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (cat° × (𝟙 : A ⟶ A)) ≫ (π₁ ≫ cat ≫ «∋» ⊔ π₂) := by
          rel_step [cat] (catMem (C := A)).symm
      _ = Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ ((cat° × (𝟙 : A ⟶ A)) ≫ π₁ ≫ cat ≫ «∋» ⊔ (cat° × (𝟙 : A ⟶ A)) ≫ π₂) := by
          rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (cat° × (𝟙 : A ⟶ A)) (π₁ ≫ cat ≫ «∋») π₂)
      _ ≤ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (π₁ ≫ cat° ≫ cat ≫ «∋» ⊔ (cat° × (𝟙 : A ⟶ A)) ≫ π₂) := by
          rel_step [] (prodCompFst (cat° : A.L ⟶ A.L × A.L) (𝟙 : A ⟶ A))
      _ ≤ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (π₁ ≫ cat° ≫ cat ≫ «∋» ⊔ π₂ ≫ 𝟙) := by
          rel_step [] (prodCompSnd (cat° : A.L ⟶ A.L × A.L) (𝟙 : A ⟶ A))
      _ ≤ Row.snoc° ≫ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ (π₁ ≫ «∋» ⊔ π₂) := by
          rel_step [cat] (catSimple (C := A))
      _ = Row.snoc° ≫ ((((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ π₁ ≫ «∋» ⊔ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ π₂) := by
          rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) (π₁ ≫ «∋») π₂)
      _ ≤ Row.snoc° ≫ (π₁ ≫ ((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) ≫ «∋» ⊔ (((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) × (𝟙 : A ⟶ A)) ≫ π₂) := by
          rel_step [] (prodCompFst ((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) (𝟙 : A ⟶ A))
      _ ≤ Row.snoc° ≫ (π₁ ≫ ((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) ≫ «∋» ⊔ π₂ ≫ 𝟙) := by
          rel_step [] (prodCompSnd ((«∋» : A.L ⟶ A) / («∋» : A.L ⟶ A)) (𝟙 : A ⟶ A))
      _ ≤ Row.snoc° ≫ (π₁ ≫ «∋» ⊔ π₂) := by
          rel_step [] ((Core.Rel.galois_rdiv («∋» : A.L ⟶ A)).l_u_le «∋»)
      _ = Row.snoc° ≫ snoc ≫ «∋» := by
          rel_step [snoc, cat] (snocMem (A := A)).symm
      _ = Row.snoc° ≫ Row.snoc ≫ «∋» := by
          rel_step [snoc, cat] (snocRow (A := A))
      _ ≤ «∋» := by
          rel_step [] ((Core.Rel.graph_map _).2 : (Row.snoc : A.L × A ⟶ A.L)° ≫ Row.snoc ≤ 𝟙)))))
    (calc «∋» = 𝟙 ≫ «∋» := by rel_step [] (Relation.eq_comp (r := («∋» : A.L ⟶ A))).symm
      _ ≤ perm ≫ «∋» := by rel_step [] (idLePerm (A := A)))

/-- `(𝟙 × perm) cons ⊑ cons perm`: permuting the tail permutes the whole list (B&dM p.155, split-step's `perm` through
    `cons`); through `perm = bagify bagify°`, bagging `a :: xs` reads only the bag of `xs` (`consBagify`). -/
@[rel law] theorem consPerm : ((𝟙 : A ⟶ A) × perm) ≫ cons ≤ cons ≫ perm :=
  calc ((𝟙 : A ⟶ A) × perm) ≫ cons = ((𝟙 : A ⟶ A) × (bagify ≫ bagify°)) ≫ cons := by rel_step [] (permBag (A := A))
    _ = ((𝟙 : A ⟶ A) × bagify) ≫ ((𝟙 : A ⟶ A) × bagify°) ≫ cons := by
        rel_step [] (prodComp (𝟙 : A ⟶ A) 𝟙 (bagify : A.L ⟶ A.Bag) bagify°)
    _ ≤ ((𝟙 : A ⟶ A) × bagify) ≫ ((𝟙 : A ⟶ A) × bagify°) ≫ cons ≫ bagify ≫ bagify° := by
        rel_step [] (Rel.Lang.bagify_entire (B := A))
    _ = cons ≫ bagify ≫ bagify° := by rel_step [] (consBagify (A := A))
    _ = cons ≫ perm := by rel_step [] (permBag (A := A))

/-- `perm° = perm`: `perm = bagify bagify°` is its own converse. -/
@[rel law] theorem permRecip : (perm : A.L ⟶ A.L)° = perm :=
  calc (perm : A.L ⟶ A.L)° = (bagify ≫ bagify°)° := congrArg flip permBag
    _ = bagify ≫ bagify° := Relation.flip_comp
    _ = perm := permBag.symm

/-- `perm perm = perm`: a permutation of a permutation is one; `perm = bagify bagify°` and `bagify° bagify = 𝟙`
    (B&dM p.155, split-step's second case). -/
@[rel law] theorem permTrans : (perm : A.L ⟶ A.L) ≫ perm = perm :=
  calc (perm : A.L ⟶ A.L) ≫ perm = bagify ≫ (bagify° ≫ bagify) ≫ bagify° := by rel_step [] (permBag (A := A))
    _ = bagify ≫ bagify° := by rel_step [] (bagifyRecipComp (A := A))
    _ = perm := by rel_step [] (permBag (A := A))

/-- `cor C (𝟙 × T) ⊑ (𝟙 × T) cor C'` when `C T ⊑ C'`: moving `T` over the second component keeps the pairs of `C`
    (companion (6.6.3e) p.43, B&dM p.155 `check'_perm`, one `cor` at a time); the domain law, `(𝟙 × T)°` into the meet,
    then the modular law at `π₂`, `T°`, `π₁ C`. -/
@[rel law] theorem corProdComm {B B' : Obj} {C : A ⟶ B} {C' : A ⟶ B'} {T : B ⟶ B'} (h : C ≫ T ≤ C') : cor C ≫ (𝟙 × T) ≤ (𝟙 × T) ≫ cor C' :=
  calc cor C ≫ (𝟙 × T) ≤ (𝟙 × T) ≫ dom ((𝟙 × T)° ≫ (π₁ ≫ C ⊓ π₂)) := Core.Allegory.dom_comp_le_comp_dom (C := Core.RelObj) _ _
    _ = (𝟙 × T) ≫ dom ((𝟙 × T°) ≫ (π₁ ≫ C ⊓ π₂)) := by rel_step [] (prodRecip (𝟙 : A ⟶ A) T)
    _ ≤ (𝟙 × T) ≫ dom ((𝟙 × T°) ≫ π₁ ≫ C ⊓ (𝟙 × T°) ≫ π₂) := by rel_step [] (Core.Allegory.comp_inf_le (C := Core.RelObj) (𝟙 × T°) (π₁ ≫ C) π₂)
    _ ≤ (𝟙 × T) ≫ dom (π₁ ≫ C ⊓ (𝟙 × T°) ≫ π₂) := by rel_step [] (prodCompFst (𝟙 : A ⟶ A) T°)
    _ ≤ (𝟙 × T) ≫ dom (π₁ ≫ C ⊓ π₂ ≫ T°) := by rel_step [] (prodCompSnd (𝟙 : A ⟶ A) T°)
    _ ≤ (𝟙 × T) ≫ dom ((π₂ ⊓ (π₁ ≫ C) ≫ T) ≫ T°) := by
        rel_step [] ((inf_comm (π₁ ≫ C) (π₂ ≫ T°)).le.trans (Core.Rel.modular π₂ T° (π₁ ≫ C)))
    _ ≤ (𝟙 × T) ≫ dom ((π₁ ≫ C' ⊓ π₂) ≫ T°) := by
        rel_step [] ((inf_le_inf_left π₂ (Core.Rel.comp_mono (le_refl π₁) h)).trans (inf_comm π₂ (π₁ ≫ C')).le)
    _ ≤ (𝟙 × T) ≫ cor C' := Core.Rel.comp_mono le_rfl (Core.Allegory.dom_comp_le (C := Core.RelObj) _ _)

/-- `⟨Q, Q / ∋⟩ cons ⊑ Q / ∋`: if `b Q a` and `b` is `Q`-related to every member of `x`, it is to every member of `a :: x`
    (B&dM p.155, split-step's `check'`); `cons ∋ = π₁ ∪ π₂ ∋` (`consMem`), then the division's counit (`galois_rdiv`). -/
@[rel law] theorem consRdiv {B : Obj} (Q : B ⟶ A) : ⟨Q, Q / «∋»⟩ ≫ (cons : A × A.L ⟶ A.L) ≤ Q / «∋» :=
  (Core.Rel.galois_rdiv «∋»).le_u
    (calc (⟨Q, Q / «∋»⟩ ≫ (cons : A × A.L ⟶ A.L)) ≫ «∋» = ⟨Q, Q / «∋»⟩ ≫ (π₁ ⊔ π₂ ≫ «∋») := by rel_step [] (consMem (A := A))
      _ = ⟨Q, Q / «∋»⟩ ≫ π₁ ⊔ ⟨Q, Q / «∋»⟩ ≫ π₂ ≫ «∋» := by
          rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (⟨Q, Q / «∋»⟩ : B ⟶ A × A.L) π₁ (π₂ ≫ «∋»))
      _ ≤ Q ⊔ ⟨Q, Q / «∋»⟩ ≫ π₂ ≫ «∋» := by rel_step [] (pairFstLe Q (Q / «∋»))
      _ ≤ Q ⊔ (Q / «∋») ≫ «∋» := by rel_step [] (pairSndLe Q (Q / «∋»))
      _ ≤ Q ⊔ Q := by rel_step [] ((Core.Rel.galois_rdiv («∋» : A.L ⟶ A)).l_u_le Q)
      _ = Q := sup_idem Q)

/-- `(snoc × 𝟙) cat`, `(x, b, y) ↦ x ⧺ [b] ⧺ y` (B&dM p.154 `join`), is entire: `cat`, `τ` and `snoc` are. -/
@[rel law] theorem snocCatEntire : dom ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L) = 𝟙 :=
  calc dom ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L) = dom (snoc × 𝟙 : (A.L × A) × A.L ⟶ A.L × A.L) :=
        Core.Allegory.dom_comp_entire (C := Core.RelObj) _ catEntire
    _ = 𝟙 := prodEntire ((Core.Allegory.dom_comp_entire (C := Core.RelObj) (𝟙 × (Λ 𝟙 ≫ elems) : A.L × A ⟶ A.L × A.L)
        catEntire).trans (prodEntire domId tauEntire)) domId

/-- `(snoc × 𝟙) cat` is simple: `cat`, `τ` and `snoc` are. -/
@[rel law] theorem snocCatSimple : ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° ≫ ((snoc × 𝟙) ≫ cat) ≤ 𝟙 :=
  have hτ : (Λ (𝟙 : A ⟶ A) ≫ elems)° ≫ (Λ (𝟙 : A ⟶ A) ≫ elems) ≤ 𝟙 :=
    calc (Λ (𝟙 : A ⟶ A) ≫ elems)° ≫ (Λ (𝟙 : A ⟶ A) ≫ elems) = elems° ≫ ((Λ (𝟙 : A ⟶ A))° ≫ Λ 𝟙) ≫ elems := by rel_step [] rfl
      _ ≤ elems° ≫ 𝟙 ≫ elems := by rel_step [] (lamSimple (𝟙 : A ⟶ A))
      _ ≤ 𝟙 := by rel_step [] (elemsSimple (A := A))
  have hL : (𝟙 : A.L ⟶ A.L)° ≫ 𝟙 ≤ 𝟙 := by rel_step [] (le_refl (𝟙 : A.L ⟶ A.L))
  have hs : (snoc : A.L × A ⟶ A.L)° ≫ snoc ≤ 𝟙 :=
    calc (snoc : A.L × A ⟶ A.L)° ≫ snoc = cat° ≫ ((𝟙 × (Λ (𝟙 : A ⟶ A) ≫ elems))° ≫ (𝟙 × (Λ (𝟙 : A ⟶ A) ≫ elems))) ≫ cat := by rel_step [snoc] rfl
      _ ≤ cat° ≫ 𝟙 ≫ cat := by rel_step [] (prodSimple hL hτ)
      _ ≤ 𝟙 := by rel_step [cat] (catSimple (C := A))
  calc ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° ≫ ((snoc × 𝟙) ≫ cat) = cat° ≫ ((snoc × 𝟙)° ≫ (snoc × 𝟙)) ≫ cat := by rel_step [] rfl
    _ ≤ cat° ≫ 𝟙 ≫ cat := by rel_step [] (prodSimple hs hL)
    _ ≤ 𝟙 := by rel_step [cat] (catSimple (C := A))

/-- `(a :: x) ⧺ [b] ⧺ y = a :: (x ⧺ [b] ⧺ y)`: B&dM p.155, split-step's first case; `consCat` twice. -/
@[rel law] theorem consSnocCat {X : Obj} (R : X ⟶ A) (S : X ⟶ A.L) (B : X ⟶ A) (Y : X ⟶ A.L) :
    ⟨⟨⟨R, S⟩ ≫ cons, B⟩, Y⟩ ≫ (snoc × 𝟙) ≫ cat = ⟨R, ⟨⟨S, B⟩, Y⟩ ≫ (snoc × 𝟙) ≫ cat⟩ ≫ cons :=
  calc ⟨⟨⟨R, S⟩ ≫ cons, B⟩, Y⟩ ≫ (snoc × 𝟙) ≫ cat = ⟨⟨⟨R, S⟩ ≫ cons, B⟩ ≫ snoc, Y ≫ 𝟙⟩ ≫ cat := by
        rel_step [] (Core.Rel.rpair_rprodMap ⟨⟨R, S⟩ ≫ cons, B⟩ Y snoc (𝟙 : A.L ⟶ A.L))
    _ = ⟨⟨⟨R, S⟩ ≫ cons ≫ 𝟙, B ≫ Λ (𝟙 : A ⟶ A) ≫ elems⟩ ≫ cat, Y ≫ 𝟙⟩ ≫ cat := by rel_step [snoc] (Core.Rel.rpair_rprodMap (⟨R, S⟩ ≫ cons) B (𝟙 : A.L ⟶ A.L) (Λ (𝟙 : A ⟶ A) ≫ elems))
    _ = ⟨⟨R, ⟨S, B ≫ Λ (𝟙 : A ⟶ A) ≫ elems⟩ ≫ cat⟩ ≫ cons, Y⟩ ≫ cat := by rel_step [] (consCat R S (B ≫ Λ (𝟙 : A ⟶ A) ≫ elems))
    _ = ⟨R, ⟨⟨S, B ≫ Λ (𝟙 : A ⟶ A) ≫ elems⟩ ≫ cat, Y⟩ ≫ cat⟩ ≫ cons := by rel_step [] (consCat R (⟨S, B ≫ Λ (𝟙 : A ⟶ A) ≫ elems⟩ ≫ cat) Y)
    _ = ⟨R, ⟨⟨S ≫ 𝟙, B ≫ Λ (𝟙 : A ⟶ A) ≫ elems⟩ ≫ cat, Y ≫ 𝟙⟩ ≫ cat⟩ ≫ cons := by rel_step [] rfl
    _ = ⟨R, ⟨⟨S, B⟩ ≫ snoc, Y ≫ 𝟙⟩ ≫ cat⟩ ≫ cons := by rel_step [snoc] (Core.Rel.rpair_rprodMap S B (𝟙 : A.L ⟶ A.L) (Λ (𝟙 : A ⟶ A) ≫ elems))
    _ = ⟨R, ⟨⟨S, B⟩, Y⟩ ≫ (snoc × 𝟙) ≫ cat⟩ ≫ cons := by rel_step [] (Core.Rel.rpair_rprodMap ⟨S, B⟩ Y snoc (𝟙 : A.L ⟶ A.L))

/-- `x ⧺ [b] ⧺ (a :: y)` is a permutation of `a :: (x ⧺ [b] ⧺ y)`: B&dM p.155, split-step's second case; `catConsPerm`. -/
@[rel law] theorem snocCatCons {X : Obj} (R : X ⟶ A) (S : X ⟶ A.L) (B : X ⟶ A) (Y : X ⟶ A.L) :
    ⟨⟨S, B⟩, ⟨R, Y⟩ ≫ cons⟩ ≫ (snoc × 𝟙) ≫ cat ≤ ⟨R, ⟨⟨S, B⟩, Y⟩ ≫ (snoc × 𝟙) ≫ cat⟩ ≫ cons ≫ perm :=
  calc ⟨⟨S, B⟩, ⟨R, Y⟩ ≫ cons⟩ ≫ (snoc × 𝟙) ≫ cat = ⟨⟨S, B⟩ ≫ snoc, ⟨R, Y⟩ ≫ cons ≫ 𝟙⟩ ≫ cat := by
        rel_step [] (Core.Rel.rpair_rprodMap ⟨S, B⟩ (⟨R, Y⟩ ≫ cons) snoc (𝟙 : A.L ⟶ A.L))
    _ ≤ ⟨R, ⟨⟨S, B⟩ ≫ snoc, Y⟩ ≫ cat⟩ ≫ cons ≫ perm := by rel_step [] (catConsPerm (⟨S, B⟩ ≫ snoc) R Y)
    _ = ⟨R, ⟨⟨S, B⟩ ≫ snoc, Y ≫ 𝟙⟩ ≫ cat⟩ ≫ cons ≫ perm := by rel_step [] rfl
    _ = ⟨R, ⟨⟨S, B⟩, Y⟩ ≫ (snoc × 𝟙) ≫ cat⟩ ≫ cons ≫ perm := by rel_step [] (Core.Rel.rpair_rprodMap ⟨S, B⟩ Y snoc (𝟙 : A.L ⟶ A.L))

/-- B&dM p.155 `split_step`, the first case (companion (6.6.3i) p.45): if `b Q₁ a` and `check'` holds on `(x, b, y)`, it holds on
    `(a :: x, b, y)`; `cons ∋ = π₁ ∪ π₂ ∋` (`consMem`). With `Q₁ = R°`, `Q₂ = R` the conjuncts are `check'(R)`'s. -/
@[rel law] theorem consCheckFst (Q₁ Q₂ : A ⟶ A) :
    ((𝟙 : A ⟶ A) × (dom ((π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ ⟨π₂, π₁⟩ ≫ cor (Q₁ / «∋»)) ⊓ dom (⟨(π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ π₂, π₂⟩ ≫ cor (Q₂ / «∋»)))) ≫ dom ((⟨π₂ ≫ π₁ ≫ π₂, π₁⟩ : A × (A.L × A) × A.L ⟶ A × A) ≫ cor Q₁) ≫ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≤ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ (dom ((π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ ⟨π₂, π₁⟩ ≫ cor (Q₁ / «∋»)) ⊓ dom (⟨(π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ π₂, π₂⟩ ≫ cor (Q₂ / «∋»))) := by
  have hm : ∀ (a : A.El) (x : A.L.El) c, («∋» : A.L ⟶ A) (a :: x) c ↔ c = a ∨ («∋» : A.L ⟶ A) x c := fun a x c => by
    have := congrArg (fun r => r (a, x) c) (consMem (A := A))
    refine Iff.symm ?_
    simpa [cons, π₁, π₂, Core.Rel.graph, Core.Rel.comp_apply, Core.Rel.union_apply] using this.symm
  rintro ⟨a, ⟨x, b⟩, y⟩ q ⟨p', ⟨⟨a', t'⟩, ⟨h1, h2⟩, hp'⟩, p'', hg, hv⟩
  simp only [cor, pair, cons, π₁, π₂, Rel.Prog.dom, Core.Rel.rpair, Core.Rel.graph, Core.Rel.comp_apply, Core.Rel.inter_apply,
    Core.Rel.recip_apply, Core.Rel.rdiv_apply] at *
  simp at *
  obtain ⟨rfl, hQ, -, -⟩ := hg
  rcases p' with ⟨a, t⟩
  obtain rfl := h1
  dsimp only at *
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hv
  refine ⟨⟨⟨hq1, hq2⟩, hq3⟩, fun c hc => ?_, fun c hc => ?_⟩
  · rw [hq1, hm] at hc
    rw [hq2]
    rcases hc with rfl | hc
    · exact hQ
    · exact h2.1 c hc
  · rw [hq3] at hc
    rw [hq2]
    exact hp'.2.1 c hc

/-- B&dM p.155 `split_step`, the second case (companion (6.6.3i) p.45): if `b Q₂ a` and `check'` holds on `(x, b, y)`, it holds
    on `(x, b, a :: y)`; `cons ∋ = π₁ ∪ π₂ ∋` (`consMem`). -/
@[rel law] theorem consCheckSnd (Q₁ Q₂ : A ⟶ A) :
    ((𝟙 : A ⟶ A) × (dom ((π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ ⟨π₂, π₁⟩ ≫ cor (Q₁ / «∋»)) ⊓ dom (⟨(π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ π₂, π₂⟩ ≫ cor (Q₂ / «∋»)))) ≫ dom ((⟨π₂ ≫ π₁ ≫ π₂, π₁⟩ : A × (A.L × A) × A.L ⟶ A × A) ≫ cor Q₂) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≤ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ (dom ((π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ ⟨π₂, π₁⟩ ≫ cor (Q₁ / «∋»)) ⊓ dom (⟨(π₁ : (A.L × A) × A.L ⟶ A.L × A) ≫ π₂, π₂⟩ ≫ cor (Q₂ / «∋»))) := by
  have hm : ∀ (a : A.El) (x : A.L.El) c, («∋» : A.L ⟶ A) (a :: x) c ↔ c = a ∨ («∋» : A.L ⟶ A) x c := fun a x c => by
    have := congrArg (fun r => r (a, x) c) (consMem (A := A))
    refine Iff.symm ?_
    simpa [cons, π₁, π₂, Core.Rel.graph, Core.Rel.comp_apply, Core.Rel.union_apply] using this.symm
  rintro ⟨a, ⟨x, b⟩, y⟩ q ⟨p', ⟨⟨a', t'⟩, ⟨h1, h2⟩, hp'⟩, p'', hg, hv⟩
  simp only [cor, pair, cons, π₁, π₂, Rel.Prog.dom, Core.Rel.rpair, Core.Rel.graph, Core.Rel.comp_apply, Core.Rel.inter_apply,
    Core.Rel.recip_apply, Core.Rel.rdiv_apply] at *
  simp at *
  obtain ⟨rfl, hQ, -, -⟩ := hg
  rcases p' with ⟨a, t⟩
  obtain rfl := h1
  dsimp only at *
  obtain ⟨⟨hx, hb⟩, hq2⟩ := hv
  refine ⟨⟨⟨hx, hb⟩, hq2⟩, fun c hc => ?_, fun c hc => ?_⟩
  · rw [hx] at hc
    rw [hb]
    exact h2.1 c hc
  · rw [hq2, hm] at hc
    rw [hb]
    rcases hc with rfl | hc
    · exact hQ
    · exact hp'.2.1 c hc

/-- `⟨⟨π₂ π₁ π₁, π₂ π₁ π₂⟩, π₂ π₂⟩ = π₂`: rebuilding the second component from its parts (`pairFstSnd` twice, `π₂`, `π₁`
    simple). -/
@[rel law] theorem sndPairEta {B C D : Obj} : (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × ((B × C) × D) ⟶ (B × C) × D) = π₂ :=
  calc (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × ((B × C) × D) ⟶ (B × C) × D) = ⟨π₂ ≫ ⟨π₁ ≫ π₁, π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ := by
        rel_step [] (Core.Rel.simple_comp_rpair (outrSimple (A := A) (B := (B × C) × D)) (π₁ ≫ π₁ : (B × C) × D ⟶ B) (π₁ ≫ π₂ : (B × C) × D ⟶ C))
    _ = π₂ ≫ ⟨⟨π₁ ≫ π₁, π₁ ≫ π₂⟩, π₂⟩ := by
        rel_step [] (Core.Rel.simple_comp_rpair (outrSimple (A := A) (B := (B × C) × D)) (⟨π₁ ≫ π₁, π₁ ≫ π₂⟩ : (B × C) × D ⟶ B × C) (π₂ : (B × C) × D ⟶ D))
    _ = π₂ ≫ ⟨π₁ ≫ ⟨π₁, π₂⟩, π₂⟩ := by
        rel_step [] (Core.Rel.simple_comp_rpair (outlSimple (A := B × C) (B := D)) (π₁ : B × C ⟶ B) (π₂ : B × C ⟶ C))
    _ = π₂ ≫ ⟨π₁, π₂⟩ := by rel_step [] (pairFstSnd (A := B) (B := C))
    _ = π₂ := by rel_step [] (pairFstSnd (A := B × C) (B := D))

/-- `(𝟙 × join°) v₁ ⊑ cons join°` with `join = (snoc × 𝟙) cat` and `v₁ (a, x, b, y) = (a :: x, b, y)`: B&dM p.155, split-step's first
    case; `join` is entire and simple, and `(a :: x) ⧺ [b] ⧺ y = a :: (x ⧺ [b] ⧺ y)` (`consSnocCat`). -/
@[rel law] theorem consJoinRecip : ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≤ cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° :=
  calc ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≤ ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ (⟨⟨⟨π₁, π₂ ≫ π₁ ≫ π₁⟩ ≫ cons, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L) ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (idLeOfEntire (snocCatEntire (A := A)))
    _ = ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ⟨π₁, ⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)⟩ ≫ cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (consSnocCat (π₁ : A × (A.L × A) × A.L ⟶ A) (π₂ ≫ π₁ ≫ π₁) (π₂ ≫ π₁ ≫ π₂) (π₂ ≫ π₂))
    _ = ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ⟨π₁, π₂ ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)⟩ ≫ cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (sndPairEta (A := A) (B := A.L) (C := A) (D := A.L))
    _ = ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ⟨π₁, π₂⟩ ≫ ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)) ≫ cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (Core.Rel.rpair_rprodMap (π₁ : A × (A.L × A) × A.L ⟶ A) π₂ (𝟙 : A ⟶ A) ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L))
    _ = ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)) ≫ cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (pairFstSnd (A := A) (B := (A.L × A) × A.L))
    _ = ((𝟙 : A ⟶ A) × (((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L))) ≫ cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (prodComp (𝟙 : A ⟶ A) (𝟙 : A ⟶ A) (((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L))
    _ ≤ ((𝟙 : A ⟶ A) × (𝟙 : A.L ⟶ A.L)) ≫ cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (snocCatSimple (A := A))
    _ = cons ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (prodId (A := A) (B := A.L))

/-- `(𝟙 × join°) v₂ ⊑ cons perm join°` with `v₂ (a, x, b, y) = (x, b, a :: y)`: B&dM p.155, split-step's second case;
    `x ⧺ [b] ⧺ (a :: y)` is a permutation of `a :: (x ⧺ [b] ⧺ y)` (`snocCatCons`). -/
@[rel law] theorem consJoinRecipPerm : ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≤ cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° :=
  calc ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≤ ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ (⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, ⟨π₁, π₂ ≫ π₂⟩ ≫ cons⟩ : A × (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L) ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (idLeOfEntire (snocCatEntire (A := A)))
    _ ≤ ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ⟨π₁, ⟨⟨π₂ ≫ π₁ ≫ π₁, π₂ ≫ π₁ ≫ π₂⟩, π₂ ≫ π₂⟩ ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)⟩ ≫ cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (snocCatCons (π₁ : A × (A.L × A) × A.L ⟶ A) (π₂ ≫ π₁ ≫ π₁) (π₂ ≫ π₁ ≫ π₂) (π₂ ≫ π₂))
    _ = ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ⟨π₁, π₂ ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)⟩ ≫ cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (sndPairEta (A := A) (B := A.L) (C := A) (D := A.L))
    _ = ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ⟨π₁, π₂⟩ ≫ ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)) ≫ cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (Core.Rel.rpair_rprodMap (π₁ : A × (A.L × A) × A.L ⟶ A) π₂ (𝟙 : A ⟶ A) ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L))
    _ = ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ≫ ((𝟙 : A ⟶ A) × ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)) ≫ cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (pairFstSnd (A := A) (B := (A.L × A) × A.L))
    _ = ((𝟙 : A ⟶ A) × (((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L))) ≫ cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by
        rel_step [] (prodComp (𝟙 : A ⟶ A) (𝟙 : A ⟶ A) (((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)°) ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L))
    _ ≤ ((𝟙 : A ⟶ A) × (𝟙 : A.L ⟶ A.L)) ≫ cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (snocCatSimple (A := A))
    _ = cons ≫ perm ≫ ((snoc × 𝟙) ≫ cat : (A.L × A) × A.L ⟶ A.L)° := by rel_step [] (prodId (A := A) (B := A.L))

/-- `(𝟙 × perm) cor (Q / ∋) ⊑ cor (Q / ∋) (𝟙 × perm)`: `corProdComm` read backwards, as `perm° = perm`, `cor` is
    coreflexive and `(Q / ∋) perm ⊑ Q / ∋` by `perm ∋ = ∋`. -/
@[rel law] theorem corPerm {B : Obj} (Q : B ⟶ A) : ((𝟙 : B ⟶ B) × perm) ≫ cor (Q / ∋) ≤ cor (Q / ∋) ≫ ((𝟙 : B ⟶ B) × perm) :=
  calc ((𝟙 : B ⟶ B) × perm) ≫ cor (Q / ∋) = ((𝟙 : B ⟶ B) × perm°) ≫ cor (Q / ∋) := by rel_step [] (permRecip (A := A))
    _ = ((𝟙 : B ⟶ B) × perm)° ≫ cor (Q / ∋) := by rel_step [] (prodRecip (𝟙 : B ⟶ B) (perm : A.L ⟶ A.L))
    _ = (cor (Q / ∋) ≫ ((𝟙 : B ⟶ B) × perm))° := by
        rel_step [] (Core.Allegory.corefl_recip (C := Core.RelObj) (domLeId _) : (cor (Q / ∋))° = cor (Q / ∋))
    _ ≤ (((𝟙 : B ⟶ B) × perm) ≫ cor (Q / ∋))° := by
        rel_step [] (corProdComm (C := Q / ∋) (T := perm) (Core.DivisionAllegory.rdiv_comp_le (C := Core.RelObj) permMem.le))
    _ = cor (Q / ∋) ≫ ((𝟙 : B ⟶ B) × perm)° := by
        rel_step [] (Core.Allegory.corefl_recip (C := Core.RelObj) (domLeId _) : (cor (Q / ∋))° = cor (Q / ∋))
    _ = cor (Q / ∋) ≫ ((𝟙 : B ⟶ B) × perm°) := by rel_step [] (prodRecip (𝟙 : B ⟶ B) (perm : A.L ⟶ A.L))
    _ = cor (Q / ∋) ≫ ((𝟙 : B ⟶ B) × perm) := by rel_step [] (permRecip (A := A))

/-- `((perm × 𝟙) × perm)° = (perm × 𝟙) × perm`: `perm° = perm` in each part. -/
@[rel law] theorem permTripleRecip : (((perm × 𝟙) × perm : (A.L × A) × A.L ⟶ (A.L × A) × A.L))° = ((perm × 𝟙) × perm) :=
  calc (((perm × 𝟙) × perm : (A.L × A) × A.L ⟶ (A.L × A) × A.L))° = ((perm × 𝟙)° × perm°) := by
        rel_step [] (prodRecip (perm × 𝟙 : A.L × A ⟶ A.L × A) (perm : A.L ⟶ A.L))
    _ = ((perm° × 𝟙°) × perm°) := by rel_step [] (prodRecip (perm : A.L ⟶ A.L) (𝟙 : A ⟶ A))
    _ = ((perm × 𝟙) × perm) := by rel_step [] (permRecip (A := A))

/-- Companion (6.6.3e) p.43 (B&dM p.155 `check'_perm`), the `x` conjunct: permuting the parts moves through `π₁ ⟨π₂, π₁⟩ cor (R° / ∋)` into
    `(𝟙 × perm)`; `π` naturality, `⟨X, Y⟩ (R × S) = ⟨X R, Y S⟩`, then `corPerm`. -/
@[rel law] theorem permCorFst (R : A ⟶ A) : ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ (π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ≤ (π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ≫ (𝟙 × perm) :=
  calc ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ (π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ≤ π₁ ≫ (perm° × 𝟙°) ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋) := by
        rel_step [] (prodCompFst (perm° × 𝟙° : A.L × A ⟶ A.L × A) (perm° : A.L ⟶ A.L))
    _ ≤ π₁ ≫ ⟨(perm° × 𝟙°) ≫ π₂, (perm° × 𝟙°) ≫ π₁⟩ ≫ cor (R° / ∋) := by
        rel_step [] (compPairLe (perm° × 𝟙° : A.L × A ⟶ A.L × A) π₂ π₁)
    _ ≤ π₁ ≫ ⟨π₂ ≫ 𝟙°, (perm° × 𝟙°) ≫ π₁⟩ ≫ cor (R° / ∋) := by rel_step [] (prodCompSnd (perm° : A.L ⟶ A.L) (𝟙 : A ⟶ A)°)
    _ ≤ π₁ ≫ ⟨π₂ ≫ 𝟙°, π₁ ≫ perm°⟩ ≫ cor (R° / ∋) := by rel_step [] (prodCompFst (perm° : A.L ⟶ A.L) (𝟙 : A ⟶ A)°)
    _ = π₁ ≫ ⟨π₂, π₁⟩ ≫ (𝟙° × perm°) ≫ cor (R° / ∋) := by rel_step [] (Core.Rel.rpair_rprodMap π₂ π₁ (𝟙 : A ⟶ A)° (perm° : A.L ⟶ A.L))
    _ = π₁ ≫ ⟨π₂, π₁⟩ ≫ (𝟙 × perm) ≫ cor (R° / ∋) := by rel_step [] (permRecip (A := A))
    _ ≤ (π₁ ≫ ⟨π₂, π₁⟩ ≫ cor (R° / ∋)) ≫ (𝟙 × perm) := by rel_step [] (corPerm (R° : A ⟶ A))

/-- Companion (6.6.3e) p.43 (B&dM p.155 `check'_perm`), the `y` conjunct: as `permCorFst` on `⟨π₁ π₂, π₂⟩ cor (R / ∋)`. -/
@[rel law] theorem permCorSnd (R : A ⟶ A) : ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ (⟨π₁ ≫ π₂, π₂⟩ ≫ cor (R / ∋)) ≤ (⟨π₁ ≫ π₂, π₂⟩ ≫ cor (R / ∋)) ≫ (𝟙 × perm) :=
  calc ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ (⟨π₁ ≫ π₂, π₂⟩ ≫ cor (R / ∋)) ≤ ⟨((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ π₁ ≫ π₂, ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ π₂⟩ ≫ cor (R / ∋) := by
        rel_step [] (compPairLe ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) (π₁ ≫ π₂) π₂)
    _ ≤ ⟨π₁ ≫ (perm° × 𝟙°) ≫ π₂, ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ π₂⟩ ≫ cor (R / ∋) := by
        rel_step [] (prodCompFst (perm° × 𝟙° : A.L × A ⟶ A.L × A) (perm° : A.L ⟶ A.L))
    _ ≤ ⟨π₁ ≫ π₂ ≫ 𝟙°, ((perm° × 𝟙°) × perm° : (A.L × A) × A.L ⟶ (A.L × A) × A.L) ≫ π₂⟩ ≫ cor (R / ∋) := by rel_step [] (prodCompSnd (perm° : A.L ⟶ A.L) (𝟙 : A ⟶ A)°)
    _ ≤ ⟨π₁ ≫ π₂ ≫ 𝟙°, π₂ ≫ perm°⟩ ≫ cor (R / ∋) := by
        rel_step [] (prodCompSnd (perm° × 𝟙° : A.L × A ⟶ A.L × A) (perm° : A.L ⟶ A.L))
    _ = ⟨π₁ ≫ π₂, π₂⟩ ≫ (𝟙° × perm°) ≫ cor (R / ∋) := by
        rel_step [] (Core.Rel.rpair_rprodMap (π₁ ≫ π₂ : (A.L × A) × A.L ⟶ A) π₂ (𝟙 : A ⟶ A)° (perm° : A.L ⟶ A.L))
    _ = ⟨π₁ ≫ π₂, π₂⟩ ≫ (𝟙 × perm) ≫ cor (R / ∋) := by rel_step [] (permRecip (A := A))
    _ ≤ (⟨π₁ ≫ π₂, π₂⟩ ≫ cor (R / ∋)) ≫ (𝟙 × perm) := by rel_step [] (corPerm (R : A ⟶ A))

/-- **The fold `filter p` is the row `filter`**: both keep, in order, the elements in `p`'s domain. -/
theorem filter_row (p : A ⟶ A) : (filter p : A.L ⟶ A.L) = Row.filter p := by
  unfold filter snoc cat nil
  rw [Prog.snocRow, Prog.nilGraph]
  simp only [rel_den, rel_hom]
  funext xs ys; apply propext
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    rw [Lang.foldDen_empty]
    simp [Core.Rel.graph, flip]
  | append_singleton xs x ih =>
    rw [Lang.foldDen_snoc]; simp only [ih]
    by_cases h : Lang.inDom p x
    · simp [Core.Rel.graph, flip, h, List.filter_append, Lang.inDom]
    · simp only [Lang.inDom, not_exists] at h
      simp [Core.Rel.graph, flip, h, List.filter_append, Lang.inDom, eq_comm]

/-- `catMaybes` at `long` is `catDen`: `plus` beside `0` is defined off the null alone. -/
theorem catMaybes_long : (catMaybes : Obj.long.L ⟶ Obj.long.L) = Lang.catDen .i64 := by
  rw [Lang.catDen_plus]; unfold catMaybes nonNull; rw [filter_row]; simp only [rel_den, rel_hom]
  congr; funext _; congr; funext x; refine decide_eq_decide.2 ?_
  constructor
  · rintro ⟨b, -, c, ⟨⟨u, v⟩, ⟨rfl, _, _, hv⟩, hs⟩, -⟩; cases hv; exact ⟨c, (_, (0 : Int64)), ⟨rfl, rfl⟩, hs⟩
  · rintro ⟨c, ⟨a, b⟩, ⟨ha, hb⟩, hs⟩
    obtain rfl : x = a := ha; simp only [Core.Rel.graph] at hb; subst hb
    exact ⟨x, rfl, c, ⟨(x, (0 : Int64)), ⟨rfl, (), trivial, rfl⟩, hs⟩, ⟨(x, (0 : Int64)), ⟨rfl, (), trivial, rfl⟩, hs⟩⟩

/-- The row `sum` at `long` is the fold `sum`: a call to `sum` runs as the row, so its `den` meets `sumAt`. -/
@[rel_den] theorem sumAt_long : Lang.sumAt Obj.long = sum := by
  rw [Lang.sumAt, Lang.sumDen_fold (by decide), ← catMaybes_long]; unfold sum; congr 1; simp only [rel_den, rel_hom]
  funext xs w; apply propext; rw [Lang.foldDen_start, Lang.foldDen_start]
  refine exists_congr fun v => and_congr_left' ?_
  simp [Singleton.singleton, lit]; rfl

/-- The row `τ` then `setify` is `τ` (`Λ 𝟙`): a call to `τ` runs as the row, so its `den` meets the row's singleton.
    Stated at `τ`'s body, which the `den` simp unfolds. -/
theorem tau_den : Relation.Comp (Core.Rel.graph fun a : A.El => ([a] : (Obj.arr A).El))
    (Relation.Comp (Lang.lamDen (Lang.memDen (A := A))) (flip Lang.elemsDen)) = Relation.Comp (Lang.lamDen (@Eq A.El)) (flip Lang.elemsDen) := by
  funext a s; apply propext
  constructor
  · rintro ⟨_, h1, h⟩; cases h1
    exact (Lang.lamSet_iff _ _ _).2 fun b => ((Lang.lamSet_iff _ _ _).1 h b).trans (List.mem_singleton.trans eq_comm)
  · intro h
    exact ⟨[a], rfl, (Lang.lamSet_iff _ _ _).2 fun b => ((Lang.lamSet_iff _ _ _).1 h b).trans (List.mem_singleton.trans eq_comm).symm⟩

/-- `tau_den` as a simproc: its `graph` binder type `Obj.El ?A` does not unify with the reduced
`List …` simp meets, so `A` is read off `memDen` instead. -/
simproc [rel_den] tauDen (Relation.Comp _ _) :=
  fun e => do
    let_expr Relation.Comp _ _ _ g r := e | return .continue
    unless g.isAppOf ``Core.Rel.graph do return .continue
    let_expr Relation.Comp _ _ _ l _ := r | return .continue
    let_expr Lang.lamDen _ _ m := l | return .continue
    let_expr Lang.memDen A := m | return .continue
    let pf ← Lean.Meta.mkAppOptM ``tau_den #[A]
    let some (_, lhs, rhs) := (← Lean.Meta.inferType pf).eq? | return .continue
    unless ← Lean.Meta.isDefEq lhs e do return .continue
    return .visit { expr := rhs, proof? := pf }

/-- `cons tail = π₂`: the tail of `x :: xs` is `xs`. -/
@[rel law] theorem consTail : (cons : A × A.L ⟶ A.L) ≫ tail = π₂ := by
  funext p b
  apply propext
  show (∃ l, (cons : A × A.L ⟶ A.L) p l ∧ (tail : A.L ⟶ A.L) l b) ↔ (π₂ : A × A.L ⟶ A.L) p b
  simp only [tail]
  simp [cons, π₂, Core.Rel.graph, eq_comm]
  rintro rfl h
  exact (h ⟨rfl, p, rfl, rfl⟩).elim

/-- `tails` is simple: one list of suffixes per list. A fold of a simple seed and a simple step is simple
    (`foldRSimple`); the seed `nil τ elems` and the step `⟨⟨π₁, π₂ at(0)⟩ cons, π₂⟩ cons` compose simple arrows. -/
@[rel law] theorem tailsSimple : (tails : A.L ⟶ A.L.L)° ≫ tails ≤ 𝟙 :=
  have hAt : (π₂ ≫ «at» 0 : A × A.L.L ⟶ A.L)° ≫ (π₂ ≫ «at» 0) ≤ 𝟙 :=
    calc (π₂ ≫ «at» 0 : A × A.L.L ⟶ A.L)° ≫ (π₂ ≫ «at» 0) ≤ («at» 0)° ≫ «at» 0 := by
          rel_step [] (Core.Rel.comp_mono (le_refl («at» 0 : A.L.L ⟶ A.L)°) (Core.Rel.comp_mono (outrSimple (A := A) (B := A.L.L)) (le_refl («at» 0 : A.L.L ⟶ A.L))))
      _ ≤ 𝟙 := atSimple 0
  have hHead : (⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons : A × A.L.L ⟶ A.L)° ≫ (⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons) ≤ 𝟙 :=
    calc (⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons : A × A.L.L ⟶ A.L)° ≫ (⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons) ≤ cons° ≫ cons := by
          rel_step [] (Core.Rel.comp_mono (le_refl (cons : A × A.L ⟶ A.L)°) (Core.Rel.comp_mono (Core.Rel.rpair_simple
            Core.Rel.isProduct.f_simple hAt)
            (le_refl (cons : A × A.L ⟶ A.L))))
      _ ≤ 𝟙 := (Core.Rel.graph_map _).2
  foldRSimple _ _
    (calc (nil ≫ Λ 𝟙 ≫ elems : Obj.one ⟶ A.L.L)° ≫ (nil ≫ Λ 𝟙 ≫ elems) ≤ (elems ≫ Λ 𝟙 ≫ elems)° ≫ (elems ≫ Λ 𝟙 ≫ elems) := by
              rel_step [nil] (Core.Rel.comp_mono (le_refl (elems ≫ Λ 𝟙 ≫ elems : A.P ⟶ A.L.L)°) (Core.Rel.comp_mono (lamSimple (⊥ : Obj.one ⟶ A)) (le_refl (elems ≫ Λ 𝟙 ≫ elems : A.P ⟶ A.L.L))))
          _ ≤ (Λ 𝟙 ≫ elems)° ≫ (Λ 𝟙 ≫ elems) := by
              rel_step [] (Core.Rel.comp_mono (le_refl (Λ 𝟙 ≫ elems : A.L ⟶ A.L.L)°) (Core.Rel.comp_mono (elemsSimple (A := A)) (le_refl (Λ 𝟙 ≫ elems : A.L ⟶ A.L.L))))
          _ ≤ elems° ≫ elems := by
              rel_step [] (Core.Rel.comp_mono (le_refl (elems : A.L.P ⟶ A.L.L)°) (Core.Rel.comp_mono (lamSimple (𝟙 : A.L ⟶ A.L)) (le_refl (elems : A.L.P ⟶ A.L.L))))
          _ ≤ 𝟙 := elemsSimple)
    (calc (⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons : A × A.L.L ⟶ A.L.L)° ≫ (⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons) ≤ cons° ≫ cons := by
              rel_step [] (Core.Rel.comp_mono (le_refl (cons : A.L × A.L.L ⟶ A.L.L)°) (Core.Rel.comp_mono
                (Core.Rel.rpair_simple hHead (outrSimple (A := A) (B := A.L.L))) (le_refl (cons : A.L × A.L.L ⟶ A.L.L))))
          _ ≤ 𝟙 := (Core.Rel.graph_map _).2)

/-- `tails at(0) = 𝟙`: the first suffix is the list itself; `tails at(0)` meets the universal property of the fold of
    the list constructors (`foldrUP`), which is `𝟙` (`foldRId`). -/
@[rel law] theorem tailsHead : (tails : A.L ⟶ A.L.L) ≫ «at» 0 = 𝟙 :=
  ((foldrUP (Λ (⊥ : Obj.one ⟶ A) ≫ elems) cons ((tails : A.L ⟶ A.L.L) ≫ «at» 0)).2 ⟨
    calc (Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ (tails : A.L ⟶ A.L.L) ≫ «at» 0 = (nil ≫ Λ 𝟙 ≫ elems) ≫ «at» 0 := by
          rel_step [tails] (foldRNil (nil ≫ Λ (𝟙 : A.L ⟶ A.L) ≫ elems : Obj.one ⟶ A.L.L) (⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons))
      _ = nil ≫ 𝟙 := by rel_step [] (wrapAt (A := A.L))
      _ = Λ (⊥ : Obj.one ⟶ A) ≫ elems := by rel_step [nil] (Relation.comp_eq (r := (nil : Obj.one ⟶ A.L))),
    calc (cons : A × A.L ⟶ A.L) ≫ (tails : A.L ⟶ A.L.L) ≫ «at» 0 = (𝟙 × tails) ≫ (⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons) ≫ «at» 0 := by
          rel_step [tails] (foldRCons (nil ≫ Λ (𝟙 : A.L ⟶ A.L) ≫ elems : Obj.one ⟶ A.L.L) (⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons))
      _ = (𝟙 × tails) ≫ ⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ π₁ := by rel_step [] (consAt (A := A.L))
      _ = (𝟙 × tails) ≫ dom π₂ ≫ ⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons := by
          rel_step [] (pairOutl (⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons : A × A.L.L ⟶ A.L) π₂)
      _ = (𝟙 × tails) ≫ ⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons := by rel_step [] (outrEntire (A := A) (B := A.L.L))
      _ = (𝟙 × tails) ≫ (𝟙 × «at» 0) ≫ cons := by rel_step [] (Core.Rel.rpair_fst_eq_rprodMap (α := A.El) («at» 0 : A.L.L ⟶ A.L))
      _ = (𝟙 × tails ≫ «at» 0) ≫ cons := by rel_step [] (Core.BiRelator.prod.map_comp (𝟙 : A ⟶ A) 𝟙 (tails : A.L ⟶ A.L.L) («at» 0)).symm⟩).trans foldRId

/-- B&dM p.127 (`row-rec`'s first reason): on a non-empty list, `tails = ⟨𝟙, tail tails⟩ cons`; a non-empty list is
    `cons° cons`, `tails` after `cons` is its step (`foldRCons`), whose head is the list (`tailsHead`). -/
@[rel law] theorem tailsUnfold : (dom («at» 0) ≫ tails : A.L ⟶ A.L.L) = dom («at» 0) ≫ ⟨𝟙, tail ≫ tails⟩ ≫ cons :=
  calc (dom («at» 0) ≫ tails : A.L ⟶ A.L.L) = (cons° ≫ cons) ≫ tails := by rel_step [] (consRecipCons (A := A)).symm
    _ = cons° ≫ (𝟙 × tails) ≫ ⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons := by
        rel_step [tails] (foldRCons (nil ≫ Λ (𝟙 : A.L ⟶ A.L) ≫ elems : Obj.one ⟶ A.L.L) (⟨⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, π₂⟩ ≫ cons))
    _ = cons° ≫ ⟨(𝟙 × tails) ≫ ⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons, (𝟙 × tails) ≫ π₂⟩ ≫ cons := by
        rel_step [] (Core.Rel.simple_comp_rpair (X := (𝟙 × tails : A × A.L ⟶ A × A.L.L)) (prodSimple (le_of_eq (by rel_step [] (Relation.comp_eq (r := (𝟙 : A ⟶ A)°)))) tailsSimple) (⟨π₁, π₂ ≫ «at» 0⟩ ≫ cons : A × A.L.L ⟶ A.L) π₂)
    _ = cons° ≫ ⟨(𝟙 × tails) ≫ (𝟙 × «at» 0) ≫ cons, (𝟙 × tails) ≫ π₂⟩ ≫ cons := by
        rel_step [] (Core.Rel.rpair_fst_eq_rprodMap (α := A.El) («at» 0 : A.L.L ⟶ A.L))
    _ = cons° ≫ ⟨(𝟙 × tails ≫ «at» 0) ≫ cons, (𝟙 × tails) ≫ π₂⟩ ≫ cons := by
        rel_step [] (Core.BiRelator.prod.map_comp (𝟙 : A ⟶ A) 𝟙 (tails : A.L ⟶ A.L.L) («at» 0)).symm
    _ = cons° ≫ ⟨(𝟙 × 𝟙) ≫ cons, (𝟙 × tails) ≫ π₂⟩ ≫ cons := by rel_step [] (tailsHead (A := A))
    _ = cons° ≫ ⟨cons, (𝟙 × tails) ≫ π₂⟩ ≫ cons := by rel_step [] (Core.BiRelator.prod.map_id A.El A.L.El)
    _ = cons° ≫ ⟨cons, π₂ ≫ tails⟩ ≫ cons := by rel_step [] (prodCompSndEntire (tails : A.L ⟶ A.L.L) (domId (A := A)))
    _ = cons° ≫ ⟨cons, cons ≫ tail ≫ tails⟩ ≫ cons := by rel_step [] (consTail (A := A)).symm
    _ = cons° ≫ ⟨cons ≫ 𝟙, cons ≫ tail ≫ tails⟩ ≫ cons := by rel_step [] (Relation.comp_eq (r := (cons : A × A.L ⟶ A.L))).symm
    _ = cons° ≫ cons ≫ ⟨𝟙, tail ≫ tails⟩ ≫ cons := by
        rel_step [] (Core.Rel.simple_comp_rpair (X := (cons : A × A.L ⟶ A.L)) (Core.Rel.graph_map _).2 (𝟙 : A.L ⟶ A.L) (tail ≫ tails : A.L ⟶ A.L.L)).symm
    _ = dom («at» 0) ≫ ⟨𝟙, tail ≫ tails⟩ ≫ cons := by rel_step [] (consRecipCons (A := A))

/-- **filter-le-spec** (knap_laws_step2, companion (8.4.2a) step 6, p.96): the prelude `filter p` of a coreflexive `p`
    refines the specification word `Sorting.spec.filter p` (the sublist of the `p`-elements), so Theorem 8.2's laws
    (8.9) hold of it; the spec is a prefixed point of the fold's step (`mu_le`). -/
theorem filterSpec {p : A ⟶ A} (hp : p ≤ 𝟙) : (filter p : A.L ⟶ A.L) ≤ Core.Sorting.spec.filter p := by
  unfold filter snoc cat nil
  rw [Prog.snocRow, Prog.nilGraph]
  simp only [rel_den, rel_hom]
  show Lang.foldDen _ _ ≤ _
  rw [Lang.foldDen_eq_fold]
  refine Core.Rel.mu_le ?_
  rintro l m ⟨s, hs, t, ht, hm⟩
  rcases s with ⟨⟩ | ⟨(xs : List A.El), (a : A.El)⟩ <;> rcases t with ⟨⟩ | ⟨(ys : List A.El), (b : A.El)⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at ht
  · have hs : l = [] := hs
    subst hs
    simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip] at hm
    obtain rfl | ⟨_, hq, _⟩ := hm
    · exact ⟨List.Sublist.slnil, fun x => by simp⟩
    · exact (Sum.inl_ne_inr hq).elim
  · exact (Sum.not_liftRel_inl_inr ht).elim
  · exact (Sum.not_liftRel_inr_inl ht).elim
  · obtain ⟨hX, hab⟩ := Sum.liftRel_inr_inr.1 ht
    have hab : b = a := hab.symm
    subst hab
    have hX : ys.Sublist xs ∧ ∀ x, x ∈ ys ↔ x ∈ xs ∧ p x x := hX
    have hs : l = xs ++ [b] := hs
    subst hs
    simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip] at hm
    obtain ⟨q, hq, h⟩ := hm
    obtain rfl : q = (ys, b) := (Sum.inr_injective hq).symm
    have hpa : ∀ {c}, p b c → p b b := fun hc => (hp _ _ hc).symm ▸ hc
    rcases h with ⟨r, ⟨rfl, ⟨_, rfl, c, hc, _⟩⟩, rfl⟩ | ⟨r, ⟨rfl, hn⟩, rfl⟩
    · refine ⟨hX.1.append (List.Sublist.refl _), fun x => ?_⟩
      simp only [List.mem_append, List.mem_singleton, hX.2 x]
      constructor
      · rintro (h | rfl)
        exacts [⟨Or.inl h.1, h.2⟩, ⟨Or.inr rfl, hpa hc⟩]
      · rintro ⟨h | rfl, hx⟩
        exacts [Or.inl ⟨h, hx⟩, Or.inr rfl]
    · refine ⟨hX.1.trans (List.sublist_append_left _ _), fun x => ?_⟩
      simp only [List.mem_append, List.mem_singleton, hX.2 x]
      constructor
      · rintro ⟨h, hx⟩
        exact ⟨Or.inl h, hx⟩
      · rintro ⟨h | rfl, hx⟩
        exacts [⟨h, hx⟩, absurd ⟨_, rfl, _, hx, _, hx, rfl⟩ hn]


/-- `sum` at `long` is the fold of `stepDen add` from `0` over the values, the null skipped (owner decision O); none
    past a wrap. -/
theorem sum_long_iff (l : List Int64) (t : Int64) :
    (sum : Obj.long.L ⟶ Obj.long) l t ↔ Lang.foldDen (E := Obj.long) (V := Obj.long) (fun _ b => b = 0)
      (Lang.stepDen Kernel.Ew.add) (l.filter (· ≠ Alg.nul)) t := by
  rw [← sumAt_long]; exact Lang.sumDen_long_iff l t

/-- The sum of words not below `0`, as integers, is not below `0`. -/
theorem toInt_sum_nonneg : ∀ {l : List Int64}, (∀ x ∈ l, 0 ≤ x.toInt) → 0 ≤ (l.map Int64.toInt).sum
  | [], _ => by decide
  | y :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h y (List.mem_cons_self ..)
    have := toInt_sum_nonneg fun z hz => h z (List.mem_cons_of_mem y hz)
    omega

/-- On words not below `0` the fold of `stepDen add` is the exact sum, defined while that stays below `2^63`. -/
theorem foldSum_iff {l : List Int64} (hl : ∀ x ∈ l, 0 ≤ x.toInt) (t : Int64) :
    Lang.foldDen (E := Obj.long) (V := Obj.long) (fun _ b => b = 0) (Lang.stepDen Kernel.Ew.add) l t ↔
      (l.map Int64.toInt).sum < 2 ^ 63 ∧ t.toInt = (l.map Int64.toInt).sum := by
  induction l using List.reverseRecOn generalizing t with
  | nil =>
    rw [Lang.foldDen_nil]
    simp only [List.map_nil, List.sum_nil]
    constructor
    · rintro rfl; exact ⟨by decide, rfl⟩
    · rintro ⟨-, h⟩; exact Int64.toInt_inj.1 (by rw [h]; rfl)
  | append_singleton l x ih =>
    have hx : 0 ≤ x.toInt := hl x (List.mem_append_right _ (List.mem_singleton_self x))
    have ih := fun u => ih (fun y hy => hl y (List.mem_append_left _ hy)) u
    have h0 := toInt_sum_nonneg fun y hy => hl y (List.mem_append_left _ hy)
    have hnul : ∀ y : Int64, 0 ≤ y.toInt → y ≠ Alg.nul := fun y hy e => by subst e; revert hy; decide
    rw [Lang.foldDen_snoc]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    constructor
    · rintro ⟨u, hu, hs⟩
      obtain ⟨-, -, h1, h2, rfl⟩ := (Lang.stepDen_add_iff _ _ _).1 hs
      obtain ⟨-, hu⟩ := (ih u).1 hu
      refine ⟨by omega, ?_⟩
      rw [Int64.toInt_add]; simp only [Int.bmod]; split <;> omega
    · rintro ⟨hlt, ht⟩
      have hu : (Int64.ofInt (l.map Int64.toInt).sum).toInt = (l.map Int64.toInt).sum := by
        rw [Int64.toInt_ofInt]; simp only [Int.bmod, Int64.size]; split <;> omega
      refine ⟨_, (ih _).2 ⟨by omega, hu⟩, (Lang.stepDen_add_iff _ _ _).2
        ⟨hnul _ (by omega), hnul _ hx, by omega, by omega, Int64.toInt_inj.1 ?_⟩⟩
      rw [Int64.toInt_add, hu, ht]; simp only [Int.bmod]; split <;> omega

section Loop
variable {I B X U : Obj}

/-- **foldI reads as its row**: the prelude's `foldI e S`, written with `⦇ ⦈`, `⊓` and `ran`, means `foldIDen e S`;
    the seed `⊤ ran⟨𝟙, e π₂⟩` met with `𝟙` is the coreflexive `ran⟨𝟙, e π₂⟩` the row starts from. -/
theorem foldIRow (e : I ⟶ B × B) (S : (I × B) × A ⟶ I × B) : (foldI e S : I × A.L ⟶ B) = Row.foldI e S := by
  have hc {Y : Obj} {Z : Type} [Inhabited Z] (C : _root_.Rel Y.El Y.El) (h : C ≤ 𝟙) :
      𝟙 ⊓ C° ≫ (⊤ : _root_.Rel Z Y.El)° ≫ ⊤ ≫ C = C :=
    le_antisymm (fun a b ⟨e, m, h1, _, _, _, _, h2⟩ => by
        cases e; obtain rfl := h _ _ h1; exact h1)
      fun a b hab => by obtain rfl := h _ _ hab; exact ⟨rfl, a, hab, default, trivial, a, trivial, hab⟩
  unfold foldI
  simp only [rel_den, rel_hom]
  rw [hc _ inf_le_left]
  rfl
/-- **loop reads as its row** (`loopDen`): `loop T = foldI ⟨𝟙, 𝟙⟩ ⟨π₁ π₁, ⟨π₁ π₂, π₂⟩ T⟩` (`foldIRow`), whose start and
    step are `loopDen`'s written as maps. -/
theorem loopRow (T : X × U ⟶ X) : (loop T : X × U.L ⟶ X) = Row.loop T := by
  unfold loop
  rw [foldIRow]
  simp only [rel_den, rel_hom]
  unfold Lang.loopDen
  congr 1
  · funext x y; apply propext; simp [Core.Rel.rpair, Core.Rel.graph, Prod.ext_iff, eq_comm]
  · congr 1
    · funext x y; apply propext; simp [Core.Rel.graph, Relation.Comp]
    · funext x y; apply propext; simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.rprodMap, Relation.Comp]
open Classical in
/-- **merge reads as its row**: the prelude's clocked `loop` (`loopRow`) steps by `mstep` at `Q`'s test, so it ends at
    `List.merge` (`loopDen_merge`), the row `merge(cor Q)`. -/
theorem mergeRow (Q : A ⟶ A) : (merge Q : A.L × A.L ⟶ A.L) = Row.merge (cor Q) := by
  have outer : ∀ (T : ((A.L × A.L) × A.L) × A ⟶ (A.L × A.L) × A.L) (le : A.El → A.El → Bool),
      (∀ s e w, T (s, e) w ↔ (s.1.1 ≠ [] ∨ s.1.2 ≠ []) ∧ w = Lang.mstep le s) → ∀ p ys,
      ((⟨⟨𝟙, nil⟩, cat⟩ ≫ Row.loop T ≫ π₂ : A.L × A.L ⟶ A.L) p ys ↔ ys = List.merge p.1 p.2 le) := by
    intro T le hT p ys
    obtain ⟨x, y⟩ := p
    have hl := Lang.loopDen_merge le T hT x y
    have hn : ∀ (q : (A.L × A.L).El) l, (nil : A.L × A.L ⟶ A.L) q l ↔ l = [] := fun q l => by
      simp only [nil, rel_den, rel_hom]; rw [Lang.lamDen_iff]
      exact ⟨fun h => List.eq_nil_iff_forall_not_mem.2 fun c hc => (h.2 c).1 hc, fun e => e ▸ And.intro List.Pairwise.nil fun c => by simp⟩
    have hcat : ∀ l, (cat : A.L × A.L ⟶ A.L) (x, y) l ↔ l = x ++ y := fun l => by
      exact Prog.catRP_iff x y l
    constructor
    · rintro ⟨⟨⟨s1, n⟩, cl⟩, ⟨⟨rfl, hn'⟩, hc⟩, c, hlc, rfl⟩
      obtain rfl := (hn _ _).1 hn'
      obtain rfl := (hcat _).1 hc
      exact congrArg Prod.snd ((hl c).1 hlc)
    · rintro rfl
      exact ⟨(((x, y), []), x ++ y), by simp [pair, Core.Rel.rpair, hn, hcat],
        _, (hl _).2 rfl, rfl⟩
  unfold merge
  dsimp only
  rw [loopRow]
  refine Core.Rel.ext fun p ys => (outer _ (fun a b => decide (Q a b)) fun s e w => ?_) p ys |>.trans ?_
  · have hd : ∀ (xs : A.L.El) b, («at» 0 : A.L ⟶ A) xs b ↔ xs.head? = some b := fun xs b => by
      cases xs <;> simp [rel_den, rel_hom]
    have hs : ∀ p l, (snoc : A.L × A ⟶ A.L) p l ↔ l = p.1 ++ [p.2] := fun p l => by
      unfold snoc cat; rw [Prog.snocRow]; simp [Row.snoc, Core.Rel.graph]
    obtain ⟨⟨xs, zs⟩, acc⟩ := s
    simp only [rel_den, rel_hom]
    simp only [Relation.Comp, Pi.sup_apply, sup_Prop_eq, Core.Rel.diff_apply, Pi.inf_apply, inf_Prop_eq, Core.Rel.graph,
      Core.Rel.rpair, Core.Rel.rprodMap, Function.flip_def, hd, hs]
    obtain ⟨⟨w1, w2⟩, w3⟩ := w
    rcases xs with _ | ⟨a, xs⟩ <;> rcases zs with _ | ⟨b, zs⟩
    · simp [Lang.mstep]
    · simp [Lang.mstep, eq_comm]
    · simp [Lang.mstep, eq_comm]
    · by_cases h : Q a b <;> simp [Lang.mstep, h, eq_comm]
      constructor
      · rintro ⟨_, _, h', rfl⟩
        rcases h' with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩ <;> subst_vars <;> exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨acc, a, Or.inl ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h, rfl⟩, rfl⟩
  · simp [Row.merge, Core.Rel.graph, cor, rel_den, rel_hom]

/-- `List.merge` reads its comparison only at an element of each list. -/
theorem mergeCongr {α : Type} {le le' : α → α → Bool} : ∀ (x y : List α), (∀ a ∈ x, ∀ b ∈ y, le a b = le' a b) →
    x.merge y le = x.merge y le'
  | [], y, _ => by simp
  | a :: x, [], _ => by simp
  | a :: x, b :: y, h => by
    rw [List.cons_merge_cons, List.cons_merge_cons, h a (List.mem_cons_self ..) b (List.mem_cons_self ..)]
    cases le' a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mergeCongr (a :: x) y fun c hc d hd => h c hc d (List.mem_cons_of_mem _ hd)]
    · simp only [↓reduceIte]
      rw [mergeCongr x (b :: y) fun c hc d hd => h c (List.mem_cons_of_mem _ hc) d hd]

/-- **merge-le-spec** on the arrays whose elements meet `P` (companion (8.10), B&dM p.91): where `Q` is `Q'` on
    `P`-elements, the prelude `merge Q` refines `Sorting.spec.merge Q'` for a transitive connected `Q'`; the program is
    `List.merge` by `Q` (`mergeRow`), which reads `Q` only at elements of the two arrays (`mergeCongr`). -/
theorem mergeSpecOn {Q Q' : A ⟶ A} (P : A.El → Prop) (hQ : Q' ≫ Q' ≤ Q') (hc : ⊤ ≤ Q' ⊔ Q'°)
    (hPQ : ∀ a b, P a → P b → (Q a b ↔ Q' a b)) (x y : A.L.El) (m : A.L.El) (hx : ∀ a ∈ x, P a) (hy : ∀ a ∈ y, P a)
    (h : (merge Q : A.L × A.L ⟶ A.L) (x, y) m) : Core.Sorting.spec.merge Q' (x, y) m := by
  classical
  rw [mergeRow] at h
  have hq : ∀ a b, cor Q (a, b) (a, b) ↔ Q a b := fun a b => by
    simp only [cor, rel_den, rel_hom, Relation.Comp, Pi.inf_apply, inf_Prop_eq, Core.Rel.graph, flip]
    constructor
    · rintro ⟨-, _, ⟨⟨_, rfl, h⟩, rfl⟩, -⟩
      exact h
    · intro h
      exact ⟨trivial, b, ⟨⟨a, rfl, h⟩, rfl⟩, ⟨a, rfl, h⟩, rfl⟩
  obtain rfl := h
  dsimp only
  rw [mergeCongr (le' := fun a b => decide (Q' a b)) x y fun a ha b hb =>
    decide_eq_decide.2 ((hq a b).trans (hPQ a b (hx a ha) (hy b hb)))]
  refine And.intro (List.merge_perm_append _) fun h1 h2 => ?_
  have hs := List.pairwise_merge (le := fun a b => decide (Q' a b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hQ _ _ ⟨b, hab, hbc⟩)
    (fun a b => by simpa using hc a b trivial) x y
    (h1.imp fun h => by simpa using h) (h2.imp fun h => by simpa using h)
  exact hs.imp fun h => by simpa using h

/-- **merge-le-spec** (companion (8.10), B&dM p.91): the prelude `merge Q` refines `Sorting.spec.merge Q` (a
    permutation of the two arrays, ordered when they are) for a transitive connected `Q`, so (8.10) holds of it:
    `mergeSpecOn` at every element. -/
theorem mergeSpec {Q : A ⟶ A} (hQ : Q ≫ Q ≤ Q) (hc : ⊤ ≤ Q ⊔ Q°) :
    (merge Q : A.L × A.L ⟶ A.L) ≤ Core.Sorting.spec.merge Q := fun p m h =>
  mergeSpecOn (fun _ => True) hQ hc (fun _ _ _ _ => Iff.rfl) p.1 p.2 m (fun _ _ => trivial) (fun _ _ => trivial) h

/-- **thinL-le-spec** on the arrays whose elements meet `P` (companion (8.6), B&dM p.91): where `Q` implies `Q'` on
    `P`-elements, the prelude `thinL Q` refines `Sorting.spec.thinL Q'` (a sublist covering every element) for a
    preorder `Q'`; the spec is a prefixed point of the right fold's step: `x Q b` puts `x` for the head `b` (what `b`
    covered `x` covers, `Q'` transitive), `b Q x` drops `x`. -/
theorem thinLSpecOn {Q Q' : A ⟶ A} (P : A.El → Prop) (hQ1 : 𝟙 ≤ Q') (hQ : Q' ≫ Q' ≤ Q')
    (hPQ : ∀ a b, P a → P b → Q a b → Q' a b) :
    (thinL Q : A.L ⟶ A.L) ≤ fun l m => (∀ a ∈ l, P a) → Core.Sorting.spec.thinL Q' l m := by
  have hd : ∀ (xs : A.L.El) b, («at» 0 : A.L ⟶ A) xs b ↔ xs.head? = some b := fun xs b => by
    cases xs <;> simp [rel_den, rel_hom]
  unfold thinL nil
  rw [Prog.nilGraph]
  simp only [rel_den, rel_hom]
  show Lang.foldrDen _ _ ≤ _
  refine Core.Rel.mu_le ?_
  rintro l m (⟨_, ⟨rfl, hl⟩, h⟩ | ⟨⟨x, xs⟩, hp, ⟨x', ys⟩, ⟨rfl, hX⟩, hS⟩)
  · intro _
    simp [Relation.Comp, Core.Rel.graph, flip] at h
    obtain rfl : [] = l := hl
    subst h
    exact ⟨List.Sublist.slnil, by simp⟩
  · intro hP
    obtain rfl : l = x :: xs := hp
    have hX : ys.Sublist xs ∧ ∀ z ∈ xs, ∃ y ∈ ys, Q' y z := hX fun c hc => hP c (List.mem_cons_of_mem x hc)
    have hx : Q' x x := hQ1 x x rfl
    have hPb : ∀ {b}, b ∈ ys → P b := fun hb => hP _ (List.mem_cons_of_mem x (hX.1.subset hb))
    rcases ys with _ | ⟨b, bs⟩
    · simp [Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph, Core.Rel.diff_apply, hd, flip] at hS
      subst hS
      refine ⟨(List.nil_sublist xs).cons_cons x, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨z, List.mem_singleton_self z, hx⟩
      · obtain ⟨y, hy, -⟩ := hX.2 z hz
        exact absurd hy List.not_mem_nil
    · simp [Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph, Core.Rel.diff_apply, hd, flip] at hS
      have hPx := hP x (List.mem_cons_self ..)
      have hPb' := hPb (List.mem_cons_self ..)
      rcases hS with (⟨hxb, rfl⟩ | ⟨rfl, hbx, -⟩) | ⟨-, rfl⟩
      · refine ⟨(List.sublist_of_cons_sublist hX.1).cons_cons x, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨z, List.mem_cons_self .., hx⟩
        · obtain ⟨y, hy, hyz⟩ := hX.2 z hz
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨x, List.mem_cons_self .., hQ _ _ ⟨y, hPQ _ _ hPx hPb' hxb, hyz⟩⟩
          · exact ⟨y, List.mem_cons_of_mem x hy, hyz⟩
      · refine ⟨hX.1.cons x, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨b, List.mem_cons_self .., hPQ _ _ hPb' hPx hbx⟩
        · exact hX.2 z hz
      · refine ⟨hX.1.cons_cons x, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨z, List.mem_cons_self .., hx⟩
        · obtain ⟨y, hy, hyz⟩ := hX.2 z hz
          exact ⟨y, List.mem_cons_of_mem x hy, hyz⟩

/-- **thinL-le-spec** (companion (8.6), B&dM p.91): the prelude `thinL Q` refines `Sorting.spec.thinL Q` for a preorder
    `Q`, so (8.6) holds of it: `thinLSpecOn` at every element. -/
theorem thinLSpec {Q : A ⟶ A} (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) : (thinL Q : A.L ⟶ A.L) ≤ Core.Sorting.spec.thinL Q :=
  fun l m h => thinLSpecOn (fun _ => True) hQ1 hQ (fun _ _ _ _ h => h) l m h fun _ _ => trivial

end Loop

open Core.PowerAllegory in
/-- **Theorem 8.2** (companion 08-thinning p.92, B&dM p.205) in program words, at any initial algebra `I` with a
    `cpL` (`C`), on the inputs of an `α°`-closed invariant `E` (`𝟙` for the book's statement): a fold `P = ⦇h⦈` whose
    step thins the merged candidate arrays, then `setify est(R)`, refines `Λ(Sp) est(R)` for `Sp = ⦇s⦈` when `s` is the
    book's `f₁p₁ ∪ f₂p₂` (`hS`) and `h` is below its specification step
    `cpL ⟨list f₁ filter p₁, list f₂ filter p₂⟩ merge(≼) thinL(Q)` on what `E` reaches (`hh`). It is
    `Core.InitialAlgebra.thinningList` at `Sorting.spec`, read through `hP`, `hSp` (the program fold as `I.fold`:
    `Lang.foldDen_eq_fold` on snoc arrays, `Prog.foldInitial` on non-empty ones), `lamEst` at `∋` (`setify est(R)` is
    `spec.minL R`) and at `Sp`. -/
@[rel law] theorem thinningFold {X A : Obj} {F : Core.Relator} (I : Core.InitialAlgebra F.toMonoRelator X.El)
    (C : Core.ListCp F Core.Sorting.spec) (D : Core.BinThin F A.El) (E : X ⟶ X) (P : X ⟶ A.L) (Sp : X ⟶ A)
    (h : _root_.Rel (F.F A.L.El) A.L.El) (s : _root_.Rel (F.F A.El) A.El) (hP : P = I.fold h) (hSp : Sp = I.fold s)
    (hS : s = Core.Rel.graph D.f₁ ≫ D.p₁ ⊔ Core.Rel.graph D.f₂ ≫ D.p₂)
    (hE : E ≫ (Core.Rel.graph I.alpha)° ≤ E ≫ (Core.Rel.graph I.alpha)° ≫ F.map E)
    (hh : E ≫ (Core.Rel.graph I.alpha)° ≫ F.map (I.fold (C.cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph D.f₁) ≫
        Core.Sorting.spec.filter D.p₁) (Core.listRelator.map (Core.Rel.graph D.f₂) ≫ Core.Sorting.spec.filter D.p₂) ≫
        Core.Sorting.spec.merge D.le ≫ Core.Sorting.spec.thinL D.Q)) ≫ h ≤
      (Core.Rel.graph I.alpha)° ≫ F.map (I.fold (C.cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph D.f₁) ≫
        Core.Sorting.spec.filter D.p₁) (Core.listRelator.map (Core.Rel.graph D.f₂) ≫ Core.Sorting.spec.filter D.p₂) ≫
        Core.Sorting.spec.merge D.le ≫ Core.Sorting.spec.thinL D.Q)) ≫
      C.cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph D.f₁) ≫ Core.Sorting.spec.filter D.p₁)
        (Core.listRelator.map (Core.Rel.graph D.f₂) ≫ Core.Sorting.spec.filter D.p₂) ≫
      Core.Sorting.spec.merge D.le ≫ Core.Sorting.spec.thinL D.Q)
    (hd : dom (Λ Sp) = 𝟙) :
    (E ≫ P ≫ setify ≫ est D.R : X ⟶ A) ≤ Λ Sp ≫ est D.R := by
  have hmin : (setify ≫ est D.R : A.L ⟶ A) = Core.Sorting.spec.minL D.R := by
    unfold setify est
    rw [lamEst _ _ lamListMemDom]
    funext l a
    apply propext
    constructor
    · rintro ⟨s, rfl, h⟩
      exact h
    · exact fun h => ⟨_, rfl, h⟩
  calc (E ≫ P ≫ setify ≫ est D.R : X ⟶ A)
      = E ≫ I.fold h ≫ Core.Sorting.spec.minL D.R := by rw [hmin, hP]
    _ ≤ _ := Core.InitialAlgebra.thinningList Core.Sorting.spec C I D E h hE hh
    _ = lam (C := Core.RelObj) (X := .of X.El) (Y := .of A.El) Sp ≫ Core.PowerAllegory.est (C := Core.RelObj) D.R := by
        rw [hSp, hS]
    _ = Λ Sp ≫ est D.R := (lamEst _ _ hd).symm

/-- `dom(Λ(bagify°)) = 𝟙` (B&dM p.256): the arrays of a bag are among the permutations of one of them. -/
@[rel law] theorem lamBagifyRecipDom : dom (Λ (bagify : A.L ⟶ A.Bag)°) = 𝟙 :=
  lamBoundEntire fun m => ⟨(Quot.out m : List A.El).permutations, fun _ hl => List.mem_permutations.2
    (Multiset.coe_eq_coe.1 (hl.symm.trans (Quot.out_eq m).symm))⟩

/-- `dom(Λ([nil bagify, snag]°)) = 𝟙` (B&dM p.256): a bag `m` is empty or `snag (m - a, a)` for one of its members `a`. -/
@[rel law] theorem lamSnagRecipDom : dom (Λ ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag)°) = 𝟙 := by
  refine lamBoundEntire fun m => ⟨Sum.inl () :: (Quot.out m : List A.El).map
    fun a => Sum.inr ((m : Multiset A.El).erase a, a), ?_⟩
  rintro (u | ⟨m', a⟩) hx
  · exact List.mem_cons_self
  · have hs := congrFun (congrFun (Lang.snag_den (B := A)) (m', a)) m
    have h : a ::ₘ m' = m := by
      unfold snag snoc cat at hx
      rw [snocRow] at hx
      rcases hx with ⟨_, hx1, -⟩ | ⟨⟨m'', a'⟩, hx1, hx2⟩
      · cases hx1
      · cases hx1
        obtain ⟨p, h1, l, h2, h3⟩ := hx2
        exact (cast hs ⟨l, ⟨p, h1, h2⟩, h3⟩).symm
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, ?_, by rw [← h, Multiset.erase_cons_head]⟩)
    have : a ∈ (m : Multiset A.El) := h ▸ Multiset.mem_cons_self a m'
    rw [← Quot.out_eq m] at this
    exact this

/-- `nil` relates anything to the empty array. -/
theorem nilIff {B C : Obj} (q : B.El) (l : C.L.El) : (nil : B ⟶ C.L) q l ↔ l = [] := by
  simp only [nil, rel_den, rel_hom]; exact Iff.rfl
/-- `snoc` appends the item. -/
theorem snocIff {B : Obj} (p : (B.L × B).El) (l : B.L.El) : (snoc : B.L × B ⟶ B.L) p l ↔ l = p.1 ++ [p.2] := by
  unfold snoc cat; rw [Prog.snocRow]; simp [Row.snoc, Core.Rel.graph]

/-- `cpl(xs, b) = [(x, b) ∣ x ← xs]`, the loop read as a map. -/
theorem cplRow {B : Obj} (xss : A.L.El) (a : B.El) (l : (A × B).L.El) :
    (cpl : A.L × B ⟶ (A × B).L) (xss, a) l ↔ l = xss.map (·, a) := by
  have hT : ∀ (s : ((A × B).L × B).El) (ps : A.El) w,
      (⟨⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩⟩ ≫ snoc, π₁ ≫ π₂⟩ : ((A × B).L × B) × A ⟶ (A × B).L × B) (s, ps) w ↔
        w = (s.1 ++ [(ps, s.2)], s.2) := fun s ps w => by
    simp [pair, π₁, π₂, Core.Rel.rpair, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, Relation.Comp, snocIff, Prod.ext_iff]
  have hf : ∀ (acc : (A × B).L.El) (zs : A.L.El),
      zs.foldl (fun s ps => (s.1 ++ [(ps, s.2)], s.2)) (acc, a) = (acc ++ zs.map (·, a), a) := by
    intro acc zs
    induction zs generalizing acc with
    | nil => simp
    | cons z zs ih => simp [List.foldl, ih]
  unfold cpl
  rw [loopRow]
  constructor
  · rintro ⟨⟨⟨acc0, a0⟩, ys⟩, hseed, w, hloop, hw⟩
    simp [pair, π₁, π₂, Core.Rel.rpair, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, nilIff] at hseed hw
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hseed
    have hl := (Lang.loopDen_foldl hT _ _ _).1 hloop
    rw [hf] at hl
    subst hl
    simpa using hw
  · rintro rfl
    refine ⟨(([], a), xss), ?_, _, (Lang.loopDen_foldl hT _ _ _).2 rfl, ?_⟩
    · simp [pair, π₁, π₂, Core.Rel.rpair, Core.Rel.π₁, Core.Rel.π₂, Core.Rel.graph, nilIff]
    · rw [hf]; simp [π₁, Core.Rel.π₁, Core.Rel.graph]

/-- `cpl` is simple -/
@[rel law] theorem cplSimple {B : Obj} : (cpl : A.L × B ⟶ (A × B).L)° ≫ cpl ≤ 𝟙 := by
  rintro l l' ⟨⟨xs, b⟩, h, h'⟩; change cpl (xs, b) l at h; rw [cplRow] at h h'; exact h.trans h'.symm

/-- B&dM Ex 8.19: `cpF` is `listPlusCp`'s `cpL`, `inl a ↦ [inl a]`, `inr (a, xs) ↦ [inr (a, x) ∣ x ← xs]` -/
theorem cpFRow {X : Obj} : (cpF : Obj.F A X.L ⟶ (Obj.F A X).L) = (Lang.listPlusCp A).cpL := by
  funext x l
  apply propext
  rcases x with a | ⟨a, xs⟩ <;>
    simp [cpF, junc, Core.Rel.junc, Relation.Comp, inl, inr, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Lang.listPlusCp,
      pair, π₁, π₂, Core.Rel.rpair, Core.Rel.π₁, Core.Rel.π₂, L, flip]
  · have h := congrFun (congrFun (Prog.tauRow (A := Obj.F A X)) (Sum.inl a)) l
    simp only [Relation.Comp, Core.Rel.graph] at h
    rw [h]; exact Iff.rfl
  · simp only [fun b => cplRow (B := A) xs a b, exists_eq_left]
    simp only [Core.listRelator, Relation.Comp, Core.Rel.rpair, Core.Rel.graph]
    show _ ↔ l = xs.map fun x => Sum.inr (a, x)
    induction xs generalizing l with
    | nil => cases l <;> simp
    | cons x xs ih => cases l <;> simp [ih, Relation.Comp, Core.Rel.rpair, Core.Rel.graph]

/-- `cpl` keeps the length of its list: `cpl length = π₁ length` -/
@[rel law] theorem cplLen {B : Obj} : (cpl : A.L × B ⟶ (A × B).L) ≫ Row.length = π₁ ≫ Row.length := by
  funext p w; obtain ⟨xs, b⟩ := p; apply propext; constructor
  · rintro ⟨l, hl, hw⟩; rw [cplRow] at hl; subst hl
    exact ⟨xs, rfl, (lengthWord_iff _ _).1 (by rw [← (lengthWord_iff _ _).2 hw]; simp)⟩
  · rintro ⟨ys, hys, hw⟩
    simp only [π₁, Core.Rel.π₁, Core.Rel.graph] at hys; subst hys
    exact ⟨_, (cplRow _ _ _).2 rfl, (lengthWord_iff _ _).1 (by rw [← (lengthWord_iff _ _).2 hw]; simp)⟩

/-- `cpl` keeps where the length is a word: `(dom length × 𝟙) cpl = cpl dom length` -/
@[rel law] theorem cplLength {B : Obj} : (dom Row.length × 𝟙 : A.L × B ⟶ A.L × B) ≫ cpl = cpl ≫ dom Row.length := by
  funext p l; obtain ⟨xs, b⟩ := p; apply propext; constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨rfl, w, hw, -⟩, rfl⟩, hl⟩; rw [cplRow] at hl; subst hl
    have h : (Row.length : (A × B).L ⟶ Obj.long) (xs.map (·, b)) w :=
      (lengthWord_iff _ _).1 (by rw [← (lengthWord_iff _ _).2 hw]; simp)
    exact ⟨_, (cplRow _ _ _).2 rfl, rfl, w, h, h⟩
  · rintro ⟨_, hl, rfl, w, hw, -⟩; rw [cplRow] at hl; subst hl
    have h : (Row.length : A.L ⟶ Obj.long) xs w := (lengthWord_iff _ _).1 (by rw [← (lengthWord_iff _ _).2 hw]; simp)
    exact ⟨(xs, b), ⟨⟨rfl, w, h, h⟩, rfl⟩, (cplRow _ _ _).2 rfl⟩

/-- `cpl` is natural in its list and, at a map, in its constant: `(L R × f) cpl = cpl L(R × f)` -/
@[rel law] theorem cplNat {A' B B' : Obj} (R : A ⟶ A') {f : B ⟶ B'} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) :
    (L R × f) ≫ cpl = cpl ≫ L (R × f) := by
  funext p l'; obtain ⟨xs, b⟩ := p; apply propext; constructor
  · rintro ⟨⟨ys, c⟩, ⟨hr, hf⟩, hc⟩
    rw [cplRow] at hc; subst hc
    refine ⟨xs.map (·, b), (cplRow _ _ _).2 rfl, ?_⟩
    change List.Forall₂ R xs ys at hr; change List.Forall₂ (R × f) (xs.map (·, b)) (ys.map (·, c))
    induction hr with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨h, hf⟩ (ih hf)
  · rintro ⟨l, hl, hm⟩
    rw [cplRow] at hl; subst hl
    have hb : dom f b b := by rw [he]
    obtain ⟨-, c, hc, -⟩ := hb
    have aux : ∀ (xs : A.L.El) (l' : (A' × B').L.El), List.Forall₂ (R × f) (xs.map (·, b)) l' →
        ∃ ys, List.Forall₂ R xs ys ∧ l' = ys.map (·, c) := by
      intro xs; induction xs with
      | nil => intro l' h; cases h; exact ⟨[], .nil, rfl⟩
      | cons x xs ih =>
        intro l' h; cases h with
        | cons hq hrest =>
          obtain ⟨ys, hys, rfl⟩ := ih _ hrest
          obtain ⟨hr, hf⟩ := hq
          obtain rfl := hs _ _ ⟨b, hf, hc⟩
          exact ⟨_ :: ys, .cons hr hys, rfl⟩
    obtain ⟨ys, hys, rfl⟩ := aux xs l' hm
    exact ⟨(ys, c), ⟨hys, hc⟩, (cplRow _ _ _).2 rfl⟩

/-- mapping an entire relation on the left factor preserves `π₁ ≫ Row.length` -/
@[rel law] theorem mapFstLength {B C : Obj} {f : A ⟶ B} (he : dom f = 𝟙) :
    (L f × (𝟙 : C ⟶ C)) ≫ π₁ ≫ Row.length = π₁ ≫ Row.length :=
  calc (L f × (𝟙 : C ⟶ C)) ≫ π₁ ≫ Row.length = π₁ ≫ L f ≫ Row.length := by rel_step [] (prodCompFstEntire (L f) (domId (A := C)))
    _ = π₁ ≫ Row.length := by rel_step [] (mapLength he)

/-- mapping a map on the left factor commutes with `dom Row.length × 𝟙` -/
@[rel law] theorem mapDomFstLength {B C : Obj} {f : A ⟶ B} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) :
    (dom Row.length × (𝟙 : C ⟶ C)) ≫ (L f × 𝟙) = (L f × 𝟙) ≫ (dom Row.length × 𝟙) :=
  calc (dom Row.length × (𝟙 : C ⟶ C)) ≫ (L f × 𝟙) = ((dom Row.length ≫ L f) × (𝟙 ≫ 𝟙)) := by rel_step [] (prodComp (dom (Row.length (A := A))) (L f) (𝟙 : C ⟶ C) 𝟙)
    _ = ((L f ≫ dom Row.length) × 𝟙) := by rel_step [] (mapDomLength hs he)
    _ = (L f × 𝟙) ≫ (dom Row.length × 𝟙) := by rel_step [] (prodComp (L f) (dom (Row.length (A := B))) (𝟙 : C ⟶ C) 𝟙)

/-- mapping a map across `cpl` pushes it inside an elementwise domain test -/
@[rel law] theorem domMapCplDom {B C D : Obj} {f : A ⟶ B} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) (R : B × C ⟶ D) :
    dom ((L f × (𝟙 : C ⟶ C)) ≫ cpl ≫ L (dom R)) = dom (cpl ≫ L (dom ((f × 𝟙) ≫ R))) :=
  calc dom ((L f × (𝟙 : C ⟶ C)) ≫ cpl ≫ L (dom R))
      = dom (cpl ≫ L (f × 𝟙) ≫ L (dom R)) := by rel_step [] (cplNat f (by rel_step [] rfl) (domId (A := C)))
    _ = dom (cpl ≫ L ((f × 𝟙) ≫ dom R)) := by rel_step [] (Core.listRelator.map_comp (prod f (𝟙 : C ⟶ C)) (dom R))
    _ = dom (cpl ≫ L (dom ((f × 𝟙) ≫ R) ≫ (f × 𝟙))) := by rel_step [] (simpleDomComp R (prodSimple (S := (𝟙 : C ⟶ C)) hs (by rel_step [] rfl)))
    _ = dom (cpl ≫ L (dom ((f × 𝟙) ≫ R)) ≫ L (f × 𝟙)) := by rel_step [] (Core.listRelator.map_comp (dom ((f × (𝟙 : C ⟶ C)) ≫ R)) (prod f (𝟙 : C ⟶ C)))
    _ = dom (cpl ≫ L (dom ((f × 𝟙) ≫ R))) := by
        rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_entire (C := Core.RelObj) (cpl ≫ L (dom ((f × (𝟙 : C ⟶ C)) ≫ R))) (mapEntire (prodEntire he (domId (A := C)))))

/-- mapping a map across `cpl` pushes it into a 0/1 match branch on `π₁ ⊓ π₂` -/
@[rel law] theorem cplMapBranch {B D E : Obj} {f : A ⟶ B} (hs : f° ≫ f ≤ 𝟙) (he : dom f = 𝟙) (e₁ e₀ : Obj.one ⟶ D) (S : D.L ⟶ E) :
    (L f × (𝟙 : B ⟶ B)) ≫ cpl ≫ L (dom (π₁ ⊓ π₂) ≫ (⊤ : B × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ e₀) ≫ S =
      cpl ≫ L (dom (π₁ ≫ f ⊓ π₂) ≫ (⊤ : A × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (π₁ ≫ f ⊓ π₂)) ≫ ⊤ ≫ e₀) ≫ S :=
  calc (L f × (𝟙 : B ⟶ B)) ≫ cpl ≫ L (dom (π₁ ⊓ π₂) ≫ (⊤ : B × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ e₀) ≫ S
      = cpl ≫ L (f × 𝟙) ≫ L (dom (π₁ ⊓ π₂) ≫ (⊤ : B × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ e₀) ≫ S := by
        rel_step [] (cplNat f (by rel_step [] rfl) (domId (A := B)))
    _ = cpl ≫ L ((f × 𝟙) ≫ (dom (π₁ ⊓ π₂) ≫ (⊤ : B × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ e₀)) ≫ S := by
        rel_step [] (Core.listRelator.map_comp (prod f (𝟙 : B ⟶ B)) (dom (π₁ ⊓ π₂) ≫ (⊤ : B × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ e₀))
    _ = cpl ≫ L (dom ((f × 𝟙) ≫ (π₁ ⊓ π₂)) ≫ (⊤ : A × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom ((f × 𝟙) ≫ (π₁ ⊓ π₂))) ≫ ⊤ ≫ e₀) ≫ S := by
        rel_step [] (mapBranch (prodSimple (S := (𝟙 : B ⟶ B)) hs (by rel_step [] rfl)) (prodEntire he (domId (A := B))) (π₁ ⊓ π₂) e₁ e₀)
    _ = cpl ≫ L (dom (π₁ ≫ f ⊓ π₂) ≫ (⊤ : A × B ⟶ Obj.one) ≫ e₁ ⊔ (𝟙 - dom (π₁ ≫ f ⊓ π₂)) ≫ ⊤ ≫ e₀) ≫ S := by
        rel_step [] (prodFstInfSnd hs he (𝟙 : B ⟶ B))


/-- `minus` on words not below `0`: the integer difference, which neither wraps nor meets the null -/
theorem minusIff (x c m : Int64) (hx : 0 ≤ x.toInt) (hc : 0 ≤ c.toInt) :
    (minus : Obj.long × Obj.long ⟶ Obj.long) (x, c) m ↔ m.toInt = x.toInt - c.toInt := by
  show Lang.stepDen Kernel.Ew.sub (x, c) m ↔ _
  have hx2 := Int64.toInt_lt x; have hc2 := Int64.toInt_lt c
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  have hne : ∀ y : Int64, 0 ≤ y.toInt → y ≠ Alg.nul := fun y hy e => by subst e; revert hy; decide
  have hs : (x - c).toInt = x.toInt - c.toInt := by rw [Int64.toInt_sub]; simp only [Int.bmod]; split <;> omega
  rw [Lang.stepDen_iff]; simp only [Rel.Verify.Ew.intStep_sub]
  rw [ite_eq_right (not_or.2 ⟨hne x hx, hne c hc⟩)]
  simp only [show (Kernel.Ew.sub == Kernel.Ew.add) = false from rfl, show (Kernel.Ew.sub == Kernel.Ew.sub) = true from rfl,
    ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨rfl, -, -⟩; exact hs
  · intro h
    obtain rfl : m = x - c := Int64.toInt_inj.1 (by rw [h, hs])
    refine ⟨rfl, fun e => ?_, fun _ => ?_, fun _ => ?_⟩
    · have := congrArg Int64.toInt e; rw [hs, hnul] at this; omega
    · rw [Int64.le_iff_toInt_le, hs]; omega
    · rw [Int64.le_iff_toInt_le]; exact hc

/-- the least of `f` less an `R`-image is `f` less the greatest `R`-image, on words in `[0, 2^63)` and a simple `f` -/
@[rel law] theorem lamMinusEst {X : Obj} (f R : X ⟶ Obj.long) (hf : f° ≫ f ≤ 𝟙) (hfr : f ≤ f ≫ range 0 9223372036854775807)
    (hR : R ≤ R ≫ range 0 9223372036854775807) :
    Λ (⟨f, R⟩ ≫ minus) ≫ ((elems ≫ «∋») ⊓ (((· ≤ ·) ⊔ 𝟙) / (elems ≫ «∋»))°) =
      ⟨f, Λ R ≫ ((elems ≫ «∋») ⊓ (((· ≥ ·) ⊔ 𝟙) / (elems ≫ «∋»))°)⟩ ≫ minus := by
  have pos : ∀ {T : X ⟶ Obj.long}, T ≤ T ≫ range 0 9223372036854775807 → ∀ {a y}, T a y → 0 ≤ y.toInt :=
    fun h _ _ hy => by obtain ⟨_, -, rfl, h0, -⟩ := h _ _ hy; exact h0
  funext a m; apply propext
  rw [lamEstIff]
  constructor
  · rintro ⟨⟨⟨x, c⟩, ⟨hx, hc⟩, hm⟩, hmin⟩
    obtain ⟨M, hM, hmax⟩ := longGreatest R a ⟨c, hc⟩
    have hxp : 0 ≤ x.toInt := pos hfr hx; have hMp := pos hR hM
    obtain ⟨m', hm'⟩ : ∃ m', m'.toInt = x.toInt - M.toInt := ⟨Int64.ofInt (x.toInt - M.toInt), by
      have := Int64.toInt_lt x; have := Int64.toInt_lt M
      rw [Int64.toInt_ofInt]; simp only [Int.bmod, Int64.size]; split <;> omega⟩
    have h1 := hmin m' ⟨(x, M), ⟨hx, hM⟩, (minusIff x M m' hxp hMp).2 hm'⟩
    have hm := (minusIff x c m (pos hfr hx) (pos hR hc)).1 hm
    have hcM := Int64.le_iff_toInt_le.1 (hmax c hc)
    have h1 : m.toInt ≤ m'.toInt := by
      rcases h1 with h1 | rfl; exacts [Int64.le_iff_toInt_le.1 h1, le_refl _]
    refine ⟨(x, M), ⟨hx, (lamEstIff R _ a M).2 ⟨hM, fun c' hc' => Or.inl (hmax c' hc')⟩⟩, (minusIff x M m hxp hMp).2 (by omega)⟩
  · rintro ⟨⟨x, M⟩, ⟨hx, hM'⟩, hm⟩
    obtain ⟨hM, hmax⟩ := (lamEstIff R _ a M).1 hM'
    have hxp : 0 ≤ x.toInt := pos hfr hx; have hMp := pos hR hM
    refine ⟨⟨(x, M), ⟨hx, hM⟩, hm⟩, fun m' hm'' => Or.inl (Int64.le_iff_toInt_le.2 ?_)⟩
    obtain ⟨⟨x', c'⟩, ⟨hx', hc'⟩, hm'⟩ := hm''
    obtain rfl := hf _ _ ⟨a, hx, hx'⟩
    have hcM : c'.toInt ≤ M.toInt := by
      rcases hmax c' hc' with h | rfl; exacts [Int64.le_iff_toInt_le.1 h, le_refl _]
    rw [(minusIff x M m hxp hMp).1 hm, (minusIff x c' m' hxp (pos hR hc')).1 hm']; omega

/-- `⦇⊤, π₁ ⊓ π₂ S⦈` pointwise: the values every member has as an `S`-image -/
private theorem foldAllIff {B : Obj} (S : A ⟶ B) (xs : A.L.El) (v : B.El) :
    (⦇⊤, π₁ ⊓ π₂ ≫ S⦈ : A.L ⟶ B) xs v ↔ ∀ x ∈ xs, S x v := by
  induction xs using List.reverseRecOn generalizing v with
  | nil =>
    show Lang.foldDen _ _ [] v ↔ _
    rw [Lang.foldDen_empty]
    exact ⟨fun _ x hx => absurd hx List.not_mem_nil, fun _ => ⟨v, rfl, (), trivial, trivial⟩⟩
  | append_singleton xs x ih =>
    show Lang.foldDen _ _ (xs ++ [x]) v ↔ _
    rw [Lang.foldDen_snoc]
    constructor
    · rintro ⟨u, hu, rfl, _, rfl, hS⟩ y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact (ih _).1 hu y hy
      · rw [List.mem_singleton.1 hy]; exact hS
    · intro h
      exact ⟨v, (ih v).2 fun y hy => h y (List.mem_append_left _ hy), rfl, _, rfl,
        h x (List.mem_append_right _ (List.mem_singleton_self x))⟩

/-- q's `(inter/)` as a fold of sets, `inl` before the first member: the values in its set are the `F`-images of a
    member that every member has, `⦇inl, Λ(π₂ F ⊓ π₁ [⊤, elems ∋]) inr⦈ inr° elems ∋ = ∋ F ⊓ ⦇⊤, π₁ ⊓ π₂ F⦈` -/
@[rel law] theorem interMem {D : Obj} (F : D ⟶ Obj.long) :
    (⦇inl, Λ (π₂ ≫ F ⊓ π₁ ≫ [⊤, elems ≫ «∋»]) ≫ inr⦈ : D.L ⟶ Obj.one + Obj.long.P) ≫ inr° ≫ elems ≫ «∋» =
      «∋» ≫ F ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ F⦈ := by
  have hH : ∀ s v, ([⊤, elems ≫ «∋»] : Obj.one + Obj.long.P ⟶ Obj.long) s v ↔ ∀ S, s = Sum.inr S → (elems ≫ «∋») S v := by
    rintro (u | S) v <;> simp [junc, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip, Relation.Comp]
  have hΛ : ∀ {X : Obj} (R : X ⟶ Obj.long) p S, Λ R p S ↔ ∀ v, (elems ≫ «∋») S v ↔ R p v := fun R p S =>
    (Rel.Lang.lamSet_iff R p S).trans (forall_congr' fun v => by rw [← Rel.Lang.elemsDen_memDen]; rfl)
  have hR : ∀ t x v, (π₂ ≫ F ⊓ π₁ ≫ [⊤, elems ≫ «∋»] : (Obj.one + Obj.long.P) × D ⟶ Obj.long) (t, x) v ↔
      F x v ∧ [⊤, elems ≫ «∋»] t v :=
    fun _ _ _ => by
      constructor
      · rintro ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩
  have hHr : ∀ S v, ([⊤, elems ≫ «∋»] : Obj.one + Obj.long.P ⟶ Obj.long) (Sum.inr S) v ↔ (elems ≫ «∋») S v :=
    fun S v => (hH _ v).trans ⟨fun h => h S rfl, fun h S' e => by cases e; exact h⟩
  have hG : ∀ xs : List D.El, (∃ s, (⦇inl, Λ (π₂ ≫ F ⊓ π₁ ≫ [⊤, elems ≫ «∋»]) ≫ inr⦈ : D.L ⟶ Obj.one + Obj.long.P) xs s) ∧
      ∀ s, (⦇inl, Λ (π₂ ≫ F ⊓ π₁ ≫ [⊤, elems ≫ «∋»]) ≫ inr⦈ : D.L ⟶ Obj.one + Obj.long.P) xs s ↔
        (xs = [] ↔ ∃ u, s = Sum.inl u) ∧ ∀ v, [⊤, elems ≫ «∋»] s v ↔ ∀ x ∈ xs, F x v := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil =>
      refine ⟨⟨Sum.inl (), by show Lang.foldDen _ _ [] _; rw [Lang.foldDen_empty]; exact ⟨_, rfl, (), rfl, rfl⟩⟩, fun s => ?_⟩
      show Lang.foldDen _ _ [] s ↔ _
      rw [Lang.foldDen_empty]
      constructor
      · rintro ⟨_, rfl, u, rfl, -⟩
        exact ⟨⟨fun _ => ⟨u, rfl⟩, fun _ => rfl⟩, fun v => ⟨fun _ x hx => absurd hx List.not_mem_nil, fun _ => (hH _ v).2 fun _ h => nomatch h⟩⟩
      · rintro ⟨h, -⟩
        obtain ⟨u, rfl⟩ := h.1 rfl
        exact ⟨_, rfl, u, rfl, rfl⟩
    | append_singleton xs x ih =>
      obtain ⟨⟨t, ht⟩, ih⟩ := ih
      have hP : ∀ t', (⦇inl, Λ (π₂ ≫ F ⊓ π₁ ≫ [⊤, elems ≫ «∋»]) ≫ inr⦈ : D.L ⟶ Obj.one + Obj.long.P) xs t' → ∀ S,
          Λ (π₂ ≫ F ⊓ π₁ ≫ [⊤, elems ≫ «∋»]) (t', x) S ↔ ∀ v, (elems ≫ «∋») S v ↔ ∀ y ∈ xs ++ [x], F y v := by
        intro t' ht' S
        rw [hΛ]
        refine forall_congr' fun v => iff_congr Iff.rfl ?_
        rw [hR, ((ih t').1 ht').2 v]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩ y (hy | rfl); exacts [h2 y hy, h1]
        · intro h; exact ⟨h x (Or.inr rfl), fun y hy => h y (Or.inl hy)⟩
      have hd : dom (Λ (π₂ ≫ F ⊓ π₁ ≫ [⊤, elems ≫ «∋»])) (t, x) (t, x) := by rw [lamLongEntire]
      obtain ⟨-, S0, hS0, -⟩ := hd
      refine ⟨⟨Sum.inr S0, by show Lang.foldDen _ _ (xs ++ [x]) _; rw [Lang.foldDen_snoc]; exact ⟨t, ht, S0, hS0, rfl⟩⟩, fun s => ?_⟩
      show Lang.foldDen _ _ (xs ++ [x]) s ↔ _
      rw [Lang.foldDen_snoc]
      constructor
      · rintro ⟨t', ht', S, hS, rfl⟩
        refine ⟨⟨fun h => absurd h (by simp), ?_⟩, fun v => ?_⟩
        · rintro ⟨_, h⟩; cases h
        · rw [hHr]; exact (hP t' ht' S).1 hS v
      · rintro ⟨h1, h2⟩
        rcases s with u | S
        · exact absurd (h1.2 ⟨u, rfl⟩) (by simp)
        · exact ⟨t, ht, S, (hP t ht S).2 fun v => (hHr S v).symm.trans (h2 v), rfl⟩
  have hmem : ∀ (xs : List D.El) x, («∋» : D.L ⟶ D) xs x ↔ x ∈ xs := fun xs x => by simp [«∋»]
  funext xs v; apply propext; constructor
  · rintro ⟨s, hs, S, rfl, hS⟩
    obtain ⟨⟨h1, -⟩, h2⟩ := ((hG xs).2 _).1 hs
    have hall := (h2 v).1 ((hHr S v).2 hS)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs fun e => nomatch (h1 e).choose_spec
    exact ⟨⟨x, (hmem _ _).2 hx, hall x hx⟩, (foldAllIff F xs v).2 hall⟩
  · rintro ⟨⟨x, hx, hF⟩, hall⟩
    obtain ⟨⟨s, hs⟩, hG'⟩ := hG xs
    obtain ⟨⟨-, h1⟩, h2⟩ := (hG' s).1 hs
    rcases s with u | S
    · exact absurd (h1 ⟨u, rfl⟩) (List.ne_nil_of_mem ((hmem _ _).1 hx))
    · exact ⟨_, hs, S, rfl, (hHr S v).1 ((h2 v).2 ((foldAllIff F xs v).1 hall))⟩

/-- a value every member's `S`-image is the left fold that keeps it: `⟨𝟙, R⟩ dom(cpl L(dom(π₁ S ⊓ π₂))) = ⟨𝟙, R ⊓ ⦇⊤, π₁ ⊓ π₂ S⦈⟩` -/
@[rel law] theorem pairIdFoldAll {B : Obj} (R : A.L ⟶ B) (S : A ⟶ B) :
    ⟨𝟙, R⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ S ⊓ π₂))) = ⟨𝟙, R ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ S⦈⟩ := by
  have hl : ∀ (xs : A.L.El) (v : B.El) (l : (A × B).L.El),
      List.Forall₂ (dom (π₁ ≫ S ⊓ π₂)) (xs.map (·, v)) l ↔ l = xs.map (·, v) ∧ ∀ x ∈ xs, S x v := by
    intro xs v
    induction xs with
    | nil => intro l; constructor; rintro ⟨⟩; exact ⟨rfl, by simp⟩; rintro ⟨rfl, -⟩; exact .nil
    | cons x xs ih =>
      intro l; constructor
      · rintro (_ | ⟨⟨rfl, w, ⟨⟨_, rfl, hS⟩, rfl⟩, -⟩, hr⟩)
        obtain ⟨rfl, hall⟩ := (ih _).1 hr
        exact ⟨rfl, List.forall_mem_cons.2 ⟨hS, hall⟩⟩
      · rintro ⟨rfl, hall⟩
        obtain ⟨hx, hxs⟩ := List.forall_mem_cons.1 hall
        exact .cons ⟨rfl, v, ⟨⟨_, rfl, hx⟩, rfl⟩, ⟨⟨_, rfl, hx⟩, rfl⟩⟩ ((ih _).2 ⟨rfl, hxs⟩)
  funext xs p; obtain ⟨ys, v⟩ := p; apply propext; constructor
  · rintro ⟨⟨_, w⟩, ⟨rfl, hR⟩, he, z, ⟨l, hc, hL⟩, -⟩
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    rw [cplRow] at hc; subst hc
    exact ⟨rfl, hR, (foldAllIff S _ _).2 ((hl _ _ _).1 hL).2⟩
  · rintro ⟨rfl, hR, hF⟩
    have h := (hl xs v _).2 ⟨rfl, (foldAllIff S _ _).1 hF⟩
    exact ⟨(xs, v), ⟨rfl, hR⟩, rfl, _, ⟨_, (cplRow _ _ _).2 rfl, h⟩, ⟨_, (cplRow _ _ _).2 rfl, h⟩⟩

/-- a list related member by member to `f`'s values where `P` holds is the map of `f` over a list all `P` -/
private theorem forall₂Graph {α β : Type} {G : α → β → Prop} {P : α → Prop} {f : α → β}
    (h : ∀ x k, G x k ↔ P x ∧ k = f x) : ∀ xs ks, List.Forall₂ G xs ks ↔ (∀ x ∈ xs, P x) ∧ ks = xs.map f := by
  intro xs; induction xs with
  | nil => intro ks; constructor; rintro ⟨⟩; exact ⟨by simp, rfl⟩; rintro ⟨-, rfl⟩; exact .nil
  | cons x xs ih =>
    intro ks; constructor
    · rintro (_ | ⟨hx, hr⟩)
      obtain ⟨hp, rfl⟩ := (h _ _).1 hx; obtain ⟨hall, rfl⟩ := (ih _).1 hr
      exact ⟨List.forall_mem_cons.2 ⟨hp, hall⟩, rfl⟩
    · rintro ⟨hall, rfl⟩
      obtain ⟨hp, hall⟩ := List.forall_mem_cons.1 hall
      exact .cons ((h _ _).2 ⟨hp, rfl⟩) ((ih _).2 ⟨hall, rfl⟩)

/-- the sum of a 0/1 per member is the count of the members that hold, defined while that is a word -/
private theorem sumIte {α : Type} (p : α → Bool) (xs : List α) (c : Int64) :
    (sum : Obj.long.L ⟶ Obj.long) (xs.map fun x => if p x then 1 else 0) c ↔
      (xs.countP p : Int) < 2 ^ 63 ∧ c.toInt = xs.countP p := by
  have hs : ∀ ys : List α, ((ys.map fun x => if p x then (1 : Int64) else 0).map Int64.toInt).sum = ys.countP p := by
    intro ys; induction ys with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.countP_cons]
      cases p x <;> simp; omega
  have hnn : ∀ y ∈ xs.map (fun x => if p x then (1 : Int64) else 0), 0 ≤ y.toInt := by
    intro y hy; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; split <;> decide
  have hf : (xs.map fun x => if p x then (1 : Int64) else 0).filter (· ≠ Alg.nul) =
      xs.map fun x => if p x then (1 : Int64) else 0 :=
    List.filter_eq_self.2 fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; split <;> decide
  rw [sum_long_iff, hf, foldSum_iff hnn, hs]

private theorem domIff {X Y : Obj} (T : X ⟶ Y) (x y : X.El) : dom T x y ↔ x = y ∧ ∃ w, T x w :=
  ⟨fun ⟨h, w, h1, _⟩ => ⟨h, w, h1⟩, fun ⟨h, w, h1⟩ => ⟨h, w, h1, h ▸ h1⟩⟩

private theorem complDomIff {X Y : Obj} (T : X ⟶ Y) (x y : X.El) : (𝟙 - dom T) x y ↔ x = y ∧ ¬ ∃ w, T x w := by
  show 𝟙 x y ∧ ¬ dom T x y ↔ _
  constructor
  · rintro ⟨h, hn⟩; exact ⟨h, fun hw => hn ((domIff T x y).2 ⟨h, hw⟩)⟩
  · rintro ⟨h, hn⟩; exact ⟨h, fun hd => hn ((domIff T x y).1 hd).2⟩

private theorem litIff (n : Int64) (b : Obj.one.El) (k : Int64) : ({((), n)} : Obj.one ⟶ Obj.long) b k ↔ k = n :=
  ⟨fun h => by cases h; rfl, by rintro rfl; rfl⟩

open Classical in
/-- the 1-on-`T`, 0-off-`T` test of a member -/
private theorem oneZeroIff {X Y : Obj} (T : X ⟶ Y) (x : X.El) (k : Int64) :
    (dom T ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) x k ↔
      True ∧ k = if decide (∃ y, T x y) then 1 else 0 := by
  classical
  constructor
  · rintro (⟨_, hd, _, -, hs⟩ | ⟨_, hc, _, -, hs⟩)
    · obtain ⟨rfl, ht⟩ := (domIff T _ _).1 hd; rw [(litIff _ _ _).1 hs]; simp [ht]
    · obtain ⟨rfl, ht⟩ := (complDomIff T _ _).1 hc; rw [(litIff _ _ _).1 hs]; simp [ht]
  · rintro ⟨-, rfl⟩
    by_cases ht : ∃ y, T x y
    · exact Or.inl ⟨x, (domIff T _ _).2 ⟨rfl, ht⟩, (), trivial, (litIff _ _ _).2 (by simp [ht])⟩
    · exact Or.inr ⟨x, (complDomIff T _ _).2 ⟨rfl, ht⟩, (), trivial, (litIff _ _ _).2 (by simp [ht])⟩

/-- the 1-or-0 test of `T` per member and the 0-off-`T`, 1-on-`U` choice: their sums add to the length -/
@[rel law] theorem countCompl {X Y Z : Obj} (T : X ⟶ Y) (U : X ⟶ Z) :
    dom Row.length ≫ L (dom T ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ dom U ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long)) ≫ sum =
      dom (L (dom T ⊔ dom U)) ≫ ⟨Row.length, L (dom T ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum⟩ ≫ minus := by
  classical
  have hdom := @domIff X; have hcompl := complDomIff T; have hk := litIff
  have hG1 : ∀ x k, (dom T ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ dom U ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long)) x k ↔
      ((∃ y, T x y) ∨ (∃ z, U x z)) ∧ k = if !decide (∃ y, T x y) then 1 else 0 := by
    intro x k; constructor
    · rintro (⟨_, hd, _, -, hs⟩ | ⟨_, hc, _, hd, _, -, hs⟩)
      · obtain ⟨rfl, ht⟩ := (hdom T _ _).1 hd; rw [(hk _ _ _).1 hs]; simp [ht]
      · obtain ⟨rfl, ht⟩ := (hcompl _ _).1 hc; obtain ⟨rfl, hu⟩ := (hdom U _ _).1 hd; rw [(hk _ _ _).1 hs]; simp [ht, hu]
    · rintro ⟨htu, rfl⟩
      by_cases ht : ∃ y, T x y
      · exact Or.inl ⟨x, (hdom T _ _).2 ⟨rfl, ht⟩, (), trivial, (hk _ _ _).2 (by simp [ht])⟩
      · exact Or.inr ⟨x, (hcompl _ _).2 ⟨rfl, ht⟩, x, (hdom U _ _).2 ⟨rfl, htu.resolve_left ht⟩, (), trivial, (hk _ _ _).2 (by simp [ht])⟩
  have hG2 := oneZeroIff T
  have hC : ∀ x y, (dom T ⊔ dom U) x y ↔ ((∃ y, T x y) ∨ (∃ z, U x z)) ∧ y = id x := by
    intro x y; constructor
    · rintro (h | h)
      · obtain ⟨rfl, ht⟩ := (hdom T _ _).1 h; exact ⟨Or.inl ht, rfl⟩
      · obtain ⟨rfl, hu⟩ := (hdom U _ _).1 h; exact ⟨Or.inr hu, rfl⟩
    · rintro ⟨h | h, rfl⟩
      exacts [Or.inl ((hdom T _ _).2 ⟨rfl, h⟩), Or.inr ((hdom U _ _).2 ⟨rfl, h⟩)]
  have hlen : ∀ xs : List X.El, xs.length = xs.countP (fun x => decide (∃ y, T x y)) + xs.countP (fun x => !decide (∃ y, T x y)) := fun xs => by
    rw [List.length_eq_countP_add_countP (fun x => decide (∃ y, T x y))]
    congr 1
  have hle : ∀ xs : List X.El, xs.countP (fun x => decide (∃ y, T x y)) ≤ xs.length := fun xs => List.countP_le_length
  funext xs m; apply propext; constructor
  · rintro ⟨_, ⟨rfl, w, hw, -⟩, ks, hks, hs⟩
    obtain ⟨hall, rfl⟩ := (forall₂Graph hG1 _ _).1 hks
    obtain ⟨-, hm⟩ := (sumIte _ _ _).1 hs
    have hn := (lengthWord_iff _ _).2 hw
    have hw2 := Int64.toInt_lt w
    have h1 := hlen xs; have h2 := hle xs
    have hc : ((Int64.ofInt (xs.countP (fun x => decide (∃ y, T x y)))).toInt : Int) = xs.countP (fun x => decide (∃ y, T x y)) := by
      rw [Int64.toInt_ofInt]; simp only [Int.bmod, Int64.size]; split <;> omega
    have hL := (forall₂Graph hC xs xs).2 ⟨hall, by simp⟩
    refine ⟨xs, ⟨rfl, xs, hL, hL⟩, (w, Int64.ofInt (xs.countP (fun x => decide (∃ y, T x y)))), ⟨hw, _, (forall₂Graph hG2 _ _).2 ⟨fun _ _ => trivial, rfl⟩,
      (sumIte _ _ _).2 ⟨by omega, hc⟩⟩, (minusIff _ _ _ (by omega) (by omega)).2 (by omega)⟩
  · rintro ⟨_, ⟨rfl, ys, hL, -⟩, ⟨w, c⟩, ⟨hw, ks, hks, hs⟩, hm⟩
    dsimp only at hw hs hm
    obtain ⟨hall, -⟩ := (forall₂Graph hC _ _).1 hL
    obtain ⟨-, rfl⟩ := (forall₂Graph hG2 _ _).1 hks
    obtain ⟨-, hc⟩ := (sumIte _ _ _).1 hs
    have hn := (lengthWord_iff _ _).2 hw
    have hw2 := Int64.toInt_lt w
    have h1 := hlen xs; have h2 := hle xs
    have hm := (minusIff _ _ _ (by omega) (by omega)).1 hm
    exact ⟨xs, ⟨rfl, w, hw, hw⟩, _, (forall₂Graph hG1 _ _).2 ⟨hall, rfl⟩, (sumIte _ _ _).2 ⟨by omega, by omega⟩⟩

/-- the count of the members `T` holds on lies in `[0, 2^63)` -/
@[rel law] theorem countRange {X Y : Obj} (T : X ⟶ Y) :
    L (dom T ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum ≤
      L (dom T ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum ≫ range 0 9223372036854775807 := by
  classical
  rintro xs m ⟨ks, hks, hs⟩
  obtain ⟨-, rfl⟩ := (forall₂Graph (oneZeroIff T) _ _).1 hks
  obtain ⟨-, hm⟩ := (sumIte _ _ _).1 hs
  have := Int64.toInt_lt m
  exact ⟨_, hks, m, hs, rfl, by omega, by omega⟩

open Classical in
/-- two values that are a face of every pair give each other's counts: `π₁`'s at one is `π₂`'s at the other -/
@[rel law] theorem foldAllCount {A : Obj} (R : (A × A).L ⟶ A) :
    (⟨𝟙, R ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ (π₁ ⊔ π₂)⦈⟩ : (A × A).L ⟶ (A × A).L × A)° ≫ ⟨𝟙, R ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ (π₁ ⊔ π₂)⦈⟩ ≫ ((L (π₁ : A × A ⟶ A) × 𝟙) ≫ cpl ≫ L (dom (π₁ ⊓ π₂ : A × A ⟶ A) ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom (π₁ ⊓ π₂ : A × A ⟶ A)) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum ⊔ (L (π₂ : A × A ⟶ A) × 𝟙) ≫ cpl ≫ L (dom (π₁ ⊓ π₂ : A × A ⟶ A) ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom (π₁ ⊓ π₂ : A × A ⟶ A)) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum) ≤
      (L (π₁ : A × A ⟶ A) × 𝟙) ≫ cpl ≫ L (dom (π₁ ⊓ π₂ : A × A ⟶ A) ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom (π₁ ⊓ π₂ : A × A ⟶ A)) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum ⊔ (L (π₂ : A × A ⟶ A) × 𝟙) ≫ cpl ≫ L (dom (π₁ ⊓ π₂ : A × A ⟶ A) ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom (π₁ ⊓ π₂ : A × A ⟶ A)) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum := by
  classical
  have hH := oneZeroIff (π₁ ⊓ π₂ : A × A ⟶ A)
  have h1 : ∀ (p : (A × A).El) y, (π₁ : A × A ⟶ A) p y ↔ y = p.1 := fun p y => by
    simp [π₁, Core.Rel.π₁, Core.Rel.graph]
  have h2 : ∀ (p : (A × A).El) y, (π₂ : A × A ⟶ A) p y ↔ y = p.2 := fun p y => by
    simp [π₂, Core.Rel.π₂, Core.Rel.graph]
  have hT : ∀ a b : A.El, (∃ y, (π₁ ⊓ π₂ : A × A ⟶ A) (a, b) y) ↔ a = b := fun a b => by
    constructor
    · rintro ⟨y, ha, hb⟩; exact ((h1 _ _).1 ha).symm.trans ((h2 _ _).1 hb)
    · intro h; exact ⟨a, (h1 _ _).2 rfl, (h2 _ _).2 h⟩
  have hK : ∀ (f : A × A ⟶ A) (g : (A × A).El → A.El), (∀ p y, f p y ↔ y = g p) → ∀ xs v n,
      ((L f × 𝟙) ≫ cpl ≫ L (dom (π₁ ⊓ π₂ : A × A ⟶ A) ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom (π₁ ⊓ π₂ : A × A ⟶ A)) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum) (xs, v) n ↔
        (sum : Obj.long.L ⟶ Obj.long) (xs.map fun p => if decide (g p = v) then 1 else 0) n := by
    intro f g hf xs v n
    have hf' : ∀ p y, f p y ↔ True ∧ y = g p := fun p y => (hf p y).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    have hl : (xs.map fun p => if decide (g p = v) then (1 : Int64) else 0) =
        ((xs.map g).map (·, v)).map fun x => if decide (∃ y, (π₁ ⊓ π₂ : A × A ⟶ A) x y) then 1 else 0 := by
      simp only [List.map_map]; exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, hT]
    rw [hl]; constructor
    · rintro ⟨⟨ys, v'⟩, ⟨hL, rfl⟩, zs, hc, ks, hks, hs⟩
      obtain ⟨-, rfl⟩ := (forall₂Graph hf' _ _).1 hL
      obtain rfl := (cplRow _ _ _).1 hc
      obtain ⟨-, rfl⟩ := (forall₂Graph hH _ _).1 hks
      exact hs
    · intro hs
      exact ⟨(xs.map g, v), ⟨(forall₂Graph hf' _ _).2 ⟨fun _ _ => trivial, rfl⟩, rfl⟩, _, (cplRow _ _ _).2 rfl, _,
        (forall₂Graph hH _ _).2 ⟨fun _ _ => trivial, rfl⟩, hs⟩
  rintro ⟨xs, v⟩ m ⟨ys, ⟨rfl, hV⟩, ⟨xs', w⟩, ⟨rfl, hW⟩, hC⟩
  by_cases hvw : v = w
  · subst hvw; exact hC
  have hv := (foldAllIff (π₁ ⊔ π₂ : A × A ⟶ A) _ _).1 hV.2
  have hw := (foldAllIff (π₁ ⊔ π₂ : A × A ⟶ A) _ _).1 hW.2
  have hs : ∀ p ∈ ys, (p.1 = w ↔ p.2 = v) ∧ (p.2 = w ↔ p.1 = v) := fun p hp => by
    have a := hv p hp; have b := hw p hp
    dsimp only at a b
    rcases a with a | a <;> rcases b with b | b <;> simp only [h1, h2] at a b <;> grind
  rcases hC with hC | hC
  · have e : ys.map (fun p => if decide (p.1 = w) then (1 : Int64) else 0) = ys.map (fun p => if decide (p.2 = v) then 1 else 0) :=
      List.map_congr_left fun p hp => by simp only [(hs p hp).1]
    exact Or.inr ((hK π₂ Prod.snd h2 _ _ _).2 (e ▸ (hK π₁ Prod.fst h1 _ _ _).1 hC))
  · have e : ys.map (fun p => if decide (p.2 = w) then (1 : Int64) else 0) = ys.map (fun p => if decide (p.1 = v) then 1 else 0) :=
      List.map_congr_left fun p hp => by simp only [(hs p hp).2]
    exact Or.inl ((hK π₁ Prod.fst h1 _ _ _).2 (e ▸ (hK π₂ Prod.snd h2 _ _ _).1 hC))

/-- a 0/1 count over the pairs of a list with a word length is defined -/
@[rel law] theorem countCplDom {B Y : Obj} (T : A × B ⟶ Y) :
    dom (π₁ ≫ Row.length : A.L × B ⟶ Obj.long) ≫ dom (cpl ≫ L (dom T ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum) = dom (π₁ ≫ Row.length : A.L × B ⟶ Obj.long) := by
  classical
  funext p q; obtain ⟨xs, b⟩ := p; apply propext; constructor
  · rintro ⟨_, h, h2⟩; obtain rfl := h2.1; exact h
  · rintro ⟨rfl, w, ⟨y, hy, hw⟩, -⟩
    obtain rfl : xs = y := (show y = xs from hy).symm
    have hn := (lengthWord_iff _ _).2 hw
    have hw2 := Int64.toInt_lt w
    have hle : (xs.map (·, b)).countP (fun x => decide (∃ y, T x y)) ≤ (xs.map (·, b)).length := List.countP_le_length
    rw [List.length_map] at hle
    have hd : ∃ n, (cpl ≫ L (dom T ≫ ⊤ ≫ ({((), 1)} : Obj.one ⟶ Obj.long) ⊔ (𝟙 - dom T) ≫ ⊤ ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ sum : A.L × B ⟶ Obj.long) (xs, b) n :=
      ⟨Int64.ofInt ((xs.map (·, b)).countP (fun x => decide (∃ y, T x y))), _, (cplRow _ _ _).2 rfl, _,
        (forall₂Graph (oneZeroIff T) _ _).2 ⟨fun _ _ => trivial, rfl⟩, (sumIte _ _ _).2 ⟨by omega, by
          rw [Int64.toInt_ofInt]; simp only [Int.bmod, Int64.size]; split <;> omega⟩⟩
    obtain ⟨n, hn'⟩ := hd
    exact ⟨_, ⟨rfl, w, ⟨_, rfl, hw⟩, ⟨_, rfl, hw⟩⟩, rfl, n, hn', hn'⟩

/-- `f` less the greatest `R`-image is defined where `f` and `R` are, on words in `[0, 2^63)` -/
@[rel law] theorem lamMinusEstDom {X : Obj} (f R : X ⟶ Obj.long) (hfr : f ≤ f ≫ range 0 9223372036854775807)
    (hR : R ≤ R ≫ range 0 9223372036854775807) :
    dom (⟨f, Λ R ≫ ((elems ≫ «∋») ⊓ (((· ≥ ·) ⊔ 𝟙) / (elems ≫ «∋»))°)⟩ ≫ minus) = dom f ≫ dom R := by
  have pos : ∀ {T : X ⟶ Obj.long}, T ≤ T ≫ range 0 9223372036854775807 → ∀ {a y}, T a y → 0 ≤ y.toInt :=
    fun h _ _ hy => by obtain ⟨_, -, rfl, h0, -⟩ := h _ _ hy; exact h0
  funext a a'; apply propext; constructor
  · rintro ⟨rfl, m, ⟨⟨x, M⟩, ⟨hx, hM⟩, -⟩, -⟩
    obtain ⟨hM, -⟩ := (lamEstIff R _ a M).1 hM
    exact ⟨a, ⟨rfl, x, hx, hx⟩, rfl, M, hM, hM⟩
  · rintro ⟨_, ⟨rfl, x, hx, -⟩, rfl, c, hc, -⟩
    obtain ⟨M, hM, hmax⟩ := longGreatest R a ⟨c, hc⟩
    have hxp : 0 ≤ x.toInt := pos hfr hx; have hMp := pos hR hM
    obtain ⟨m', hm'⟩ : ∃ m', m'.toInt = x.toInt - M.toInt := ⟨Int64.ofInt (x.toInt - M.toInt), by
      have := Int64.toInt_lt x; have := Int64.toInt_lt M
      rw [Int64.toInt_ofInt]; simp only [Int.bmod, Int64.size]; split <;> omega⟩
    have hE := (lamEstIff R (· ≥ ·) a M).2 ⟨hM, fun c' hc' => Or.inl (hmax c' hc')⟩
    have hm := (minusIff x M m' hxp hMp).2 hm'
    exact ⟨rfl, m', ⟨(x, M), ⟨hx, hE⟩, hm⟩, ⟨(x, M), ⟨hx, hE⟩, hm⟩⟩

/-- `max` on words: the larger of two, unless both are the null, where it has no value (`stepDen` meets no null) -/
theorem maxIff (a b m : Int64) :
    (Row.max : Obj.long × Obj.long ⟶ Obj.long) (a, b) m ↔ m = (if b < a then a else b) ∧ m ≠ Alg.nul := by
  show Lang.stepDen Kernel.Ew.greater (a, b) m ↔ _
  have hg : Kernel.Ew.intStep Kernel.Ew.greater Alg.nul a b = if b < a then a else b := by
    unfold Kernel.Ew.intStep; rfl
  rw [Lang.stepDen_iff, hg]
  simp only [show (Kernel.Ew.greater == Kernel.Ew.add) = false by decide,
    show (Kernel.Ew.greater == Kernel.Ew.sub) = false by decide,
    show (Kernel.Ew.greater == Kernel.Ew.mul) = false by decide, Bool.false_eq_true, ↓reduceIte, and_true]

/-- `≤` on the words of `lo…hi`: both in the range, the first not above the second -/
theorem leqRangeIff (lo hi : Int) (a b : Int64) :
    (leq (range lo hi) : Obj.long ⟶ Obj.long) a b ↔
      (lo ≤ a.toInt ∧ a.toInt ≤ hi) ∧ (lo ≤ b.toInt ∧ b.toInt ≤ hi) ∧ a.toInt ≤ b.toInt := by
  show Lang.leqDen QAtomicType.i64 _ a b ↔ _
  rw [Lang.leqDen_iff]
  simp [range, Core.Rel.corefl, Lang.leAt, Int64.le_iff_toInt_le]

/-- `≥` is reflexive on `lo…hi` -/
@[rel law] theorem rangeGe (lo hi : Int) : (range lo hi : Obj.long ⟶ Obj.long) ≤ (leq (range lo hi))° := by
  rintro a b ⟨rfl, h⟩; exact (leqRangeIff _ _ _ _).2 ⟨h, h, le_refl _⟩

/-- `≤` on `lo…hi` is transitive -/
@[rel law] theorem leqTrans (lo hi : Int) :
    (leq (range lo hi) ≫ leq (range lo hi) : Obj.long ⟶ Obj.long) ≤ leq (range lo hi) := by
  rintro a c ⟨b, h1, h2⟩
  rw [leqRangeIff] at h1 h2 ⊢; exact ⟨h1.1, h2.2.1, le_trans h1.2.2 h2.2.2⟩

/-- `max` commutes -/
@[rel law] theorem maxComm : (⟨π₂, π₁⟩ ≫ Row.max : Obj.long × Obj.long ⟶ Obj.long) = Row.max := by
  refine Core.Rel.ext fun v m => ?_
  obtain ⟨a, b⟩ := v
  have e : (if a < b then b else a) = (if b < a then a else b) := by
    rw [← Int64.toInt_inj]; split_ifs <;> simp only [Int64.lt_iff_toInt_lt] at * <;> omega
  simp only [Relation.Comp, pair, Core.Rel.rpair, π₁, π₂, Core.Rel.graph, Prod.exists, and_assoc, exists_and_left,
    exists_eq_left]
  rw [maxIff, maxIff, e]

/-- `max` absorbs its second argument: `max(b, max(a, b)) = max(a, b)` -/
@[rel law] theorem maxAbsorb : (⟨π₂, Row.max⟩ ≫ Row.max : Obj.long × Obj.long ⟶ Obj.long) = Row.max := by
  refine Core.Rel.ext fun v m => ?_
  obtain ⟨a, b⟩ := v
  simp only [Relation.Comp, pair, Core.Rel.rpair, π₂, Core.Rel.graph, Prod.exists, and_assoc, exists_and_left,
    exists_eq_left]
  constructor
  · rintro ⟨x, hx, hm⟩
    obtain ⟨rfl, -⟩ := (maxIff _ _ _).1 hx; obtain ⟨rfl, hm⟩ := (maxIff _ _ _).1 hm
    exact (maxIff _ _ _).2 ⟨by rw [← Int64.toInt_inj]; split_ifs <;> simp only [Int64.lt_iff_toInt_lt] at * <;> omega, hm⟩
  · intro h
    obtain ⟨rfl, hm⟩ := (maxIff _ _ _).1 h
    exact ⟨_, h, (maxIff _ _ _).2 ⟨by rw [← Int64.toInt_inj]; split_ifs <;> simp only [Int64.lt_iff_toInt_lt] at * <;> omega, hm⟩⟩

/-- `max` of a simple `f` with itself is `f`, on `lo…hi`, a range without the null -/
@[rel law] theorem maxIdem {X : Obj} (f : X ⟶ Obj.long) (lo hi : Int) (hlo : -9223372036854775808 < lo)
    (hf : f° ≫ f ≤ 𝟙) (hn : f ≤ f ≫ range lo hi) : (⟨f, f⟩ ≫ Row.max : X ⟶ Obj.long) = f := by
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  refine Core.Rel.ext fun x m => ?_
  simp only [Relation.Comp, pair, Core.Rel.rpair, Prod.exists, and_assoc, exists_and_left]
  constructor
  · rintro ⟨a, ha, y, hy, hm⟩
    obtain rfl : a = y := hf a y ⟨x, ha, hy⟩
    obtain ⟨rfl, -⟩ := (maxIff _ _ _).1 hm
    simpa using ha
  · intro hm
    obtain ⟨v, hv, e, hb⟩ := hn x m hm
    subst e
    refine ⟨_, hv, _, hv, (maxIff _ _ _).2 ⟨by simp, fun e => ?_⟩⟩
    have := congrArg Int64.toInt e; rw [hnul] at this; have := hb.1; omega

/-- `max` is monotone under `≤` on `lo…hi`, a range without the null -/
@[rel law] theorem maxMono (lo hi : Int) (hlo : -9223372036854775808 < lo) :
    ((leq (range lo hi) × leq (range lo hi)) ≫ Row.max : Obj.long × Obj.long ⟶ Obj.long) ≤
      Row.max ≫ leq (range lo hi) := by
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  rintro ⟨a, b⟩ m h
  simp only [Relation.Comp, Core.Rel.rprodMap, prod, Prod.exists, and_assoc, exists_and_left] at h
  obtain ⟨a', ha, b', hb, hm⟩ := h
  rw [leqRangeIff] at ha hb; rw [maxIff] at hm; obtain ⟨rfl, -⟩ := hm
  refine ⟨if b < a then a else b, (maxIff _ _ _).2 ⟨rfl, fun e => ?_⟩, (leqRangeIff _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
  · have := congrArg Int64.toInt e; rw [hnul] at this; revert this; split_ifs <;> simp only [Int64.lt_iff_toInt_lt] at * <;> omega
  all_goals split_ifs <;> simp only [Int64.lt_iff_toInt_lt] at * <;> omega

/-- `max` is monotone under `≥` in its first argument, the second in `lo…hi`, a range without the null -/
@[rel law] theorem maxMonoGe (lo hi : Int) (hlo : -9223372036854775808 < lo) :
    (((leq (range lo hi))° × range lo hi) ≫ Row.max : Obj.long × Obj.long ⟶ Obj.long) ≤
      Row.max ≫ (leq (range lo hi))° := by
  have hnul : Alg.nul.toInt = -2 ^ 63 := by decide
  rintro ⟨a, b⟩ m h
  simp only [Relation.Comp, Core.Rel.rprodMap, prod, Prod.exists, and_assoc, exists_and_left, flip] at h
  obtain ⟨a', ha, b', ⟨rfl, hb⟩, hm⟩ := h
  rw [leqRangeIff] at ha; rw [maxIff] at hm; obtain ⟨rfl, -⟩ := hm
  refine ⟨if b < a then a else b, (maxIff _ _ _).2 ⟨rfl, fun e => ?_⟩, (leqRangeIff _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
  · have := congrArg Int64.toInt e; rw [hnul] at this; revert this; split_ifs <;> simp only [Int64.lt_iff_toInt_lt] at * <;> omega
  all_goals split_ifs <;> simp only [Int64.lt_iff_toInt_lt] at * <;> omega

end Rel.Prelude
