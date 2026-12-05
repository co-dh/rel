module

public import Rel.Run.Table
public import Rel.RepCols
import all Init.System.ST
import all Init.System.IO

/-! The `IO` monad's operations (`EST.pure`, `EST.throw`, `IO.ofExcept`) have no exposed body, so a `module` file
unfolds them only through `import all` of their modules. -/

@[expose] public section

namespace Rel.Lang.Table
open Rel

/-- A run of `ofRun` that returns `t` is `ofRunE` returning `t`. -/
theorem ofRun_ok {A B : Obj} {x : String} {r : Rel.Rel A B} {t : Tab A B} {s s' : Void IO.RealWorld}
    (h : ofRun x r s = .ok t s') : ofRunE x r = .ok t := by
  unfold ofRun IO.ofExcept at h
  cases e : ofRunE x r with
  | error m => rw [e] at h; simp [throw, throwThe, MonadExceptOf.throw, EST.throw] at h
  | ok u => rw [e] at h; simp [pure, EST.pure] at h; rw [h.1]

/-- A run of `ofRun` that returns `t` is `r.runE {}` returning `t`. -/
theorem ofRun_runE {A B : Obj} {x : String} {r : Rel.Rel A B} {t : Tab A B} {s s' : Void IO.RealWorld}
    (h : ofRun x r s = .ok t s') : r.runE {} = .ok t := by
  have := ofRun_ok h
  unfold ofRunE at this
  cases e : r.runE {} with
  | error m => rw [e] at this; cases this
  | ok u => rw [e] at this; cases this; rfl

/-- An `IO` bind that returns ran both its parts. -/
theorem io_bind_ok {α β : Type} {x : IO α} {f : α → IO β} {s s' : Void IO.RealWorld} {b : β}
    (h : (x >>= f) s = .ok b s') : ∃ a s1, x s = .ok a s1 ∧ f a s1 = .ok b s' := by
  change EST.bind x f s = _ at h; unfold EST.bind at h
  split at h
  · rename_i a s1 e; exact ⟨a, s1, e, h⟩
  · cases h

theorem io_pure_ok {α : Type} {a b : α} {s s' : Void IO.RealWorld} (h : (pure a : IO α) s = .ok b s') : a = b := by
  simp only [pure, EST.pure] at h; cases h; rfl

theorem io_throw_ne {α : Type} {e : IO.Error} {b : α} {s s' : Void IO.RealWorld}
    (h : (throw e : IO α) s = .ok b s') : False := by
  simp [throw, throwThe, MonadExceptOf.throw, EST.throw] at h

/-- `same` returns its column cast along the equality of the counts it checked. -/
theorem same_ok {F : USize → Type} {fx fy : String} {n : USize} {y : (m : USize) × F m} {z : F n}
    {s s' : Void IO.RealWorld} (h : same fx n fy y s = .ok z s') : ∃ hh : y.1 = n, z = hh ▸ y.2 := by
  unfold same at h
  split at h
  · rename_i hh; exact ⟨hh, (io_pure_ok h).symm⟩
  · exact (io_throw_ne h).elim

/-- `rowsOk` that returned found no row to refuse. -/
theorem rowsOk_ok {k : Nat} {f : (i : Nat) → i < k → Option String} {u : PUnit} {s s' : Void IO.RealWorld}
    (h : rowsOk k f s = .ok u s') : ∀ i (hi : i < k), f i hi = none := by
  unfold rowsOk at h
  obtain ⟨r, s1, h1, -⟩ := io_bind_ok h
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at h1
  have key : ∀ (l : List Nat) (hl : ∀ a ∈ l, a < k) {s s' : Void IO.RealWorld} {u : PUnit},
      (forIn' l PUnit.unit (fun a ha _ => do
        if let some m := f a (hl a ha) then throw (IO.userError m)
        pure (ForInStep.yield PUnit.unit)) : IO PUnit) s = .ok u s' → ∀ a (ha : a ∈ l), f a (hl a ha) = none := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ a ha; cases ha
    | cons b l ih =>
      intro hl s s' u h a ha
      rw [List.forIn'_cons] at h
      obtain ⟨r, s1, h1, h⟩ := io_bind_ok h
      cases hf : f b (hl b (List.mem_cons_self ..)) with
      | some m =>
        simp only [hf] at h1
        obtain ⟨r', s2, h2, -⟩ := io_bind_ok h1
        exact (io_throw_ne h2).elim
      | none =>
        cases List.mem_cons.1 ha with
        | inl e => subst e; exact hf
        | inr hm =>
          simp only [hf] at h1
          have hr := io_pure_ok h1
          subst hr
          exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) h a hm
  intro i hi
  exact key _ (fun a ha => (Std.Legacy.Range.mem_of_mem_range' (r := [0:k]) ha).2.1) h1 i
    (List.mem_range'_1.2 ⟨Nat.zero_le _, by simpa [Std.Legacy.Range.size] using hi⟩)


/-- A leaf column has a real type: `Opt .general` has no well-formed payload (`Enc.WF`). -/
theorem Opt.ne_general {t : QAtomicType} {n : USize} (x : Opt t n) : t ≠ .general := by
  rintro rfl; have hw := x.wf
  cases hc : x.enc <;> (rw [hc] at hw; simp only [Enc.WF] at hw) <;> exact absurd hw.1 (by decide)

/-- `Opt.get` is the null where the block says so: the test `leafFill` makes, `Opt.isNulWith` at the column's starts. -/
theorem Opt.get_none_iff {t : QAtomicType} {n : USize} (x : Opt t n) (i : Fin n.toNat) :
    x.get i = none ↔ x.isNulWith x.enc.starts i = true := by
  rw [← Opt.getWith_starts]
  by_cases h : x.isNulWith x.enc.starts i = true <;> simp [Opt.getWith, h]

/-- **`leafFill` that returned owns every row `own` owns (where `dense`) and nulls every row it does not.** -/
theorem leafFill_ok {t : QAtomicType} {n : USize} {path : String} {own : Array Bool} {dense : Bool} {x : Opt t n}
    {u : PUnit} {s s' : Void IO.RealWorld} (h : leafFill path own dense x s = .ok u s') (i : Fin n.toNat) :
    (own.getD i true = true → dense = true → x.get i ≠ none) ∧ (own.getD i true = false → x.get i = none) := by
  unfold leafFill at h
  have hi := rowsOk_ok h i.1 i.2
  simp only [ne_eq, Opt.get_none_iff]
  refine ⟨fun ho hd hn => ?_, fun ho => ?_⟩
  · simp [ho, hd, hn] at hi
  · refine Classical.byContradiction fun hn => ?_
    simp [ho, hn] at hi

/-- **`colFill` that returned gives `ColB.OwnedOn`** over the rows `own` owns. -/
theorem colFill_ok {o : Bool} {t : QAtomicType} {n : USize} {path : String} {own : Array Bool} {x : ColB o t n}
    {u : PUnit} {s s' : Void IO.RealWorld} (h : colFill path own x s = .ok u s') {P : Fin n.toNat → Prop}
    (hP : ∀ i, P i ↔ own.getD i.1 true = true) : ColB.OwnedOn x P := by
  cases o
  · trivial
  · simp only [colFill] at h
    intro i
    refine ⟨fun hp => (leafFill_ok h i).1 ((hP i).1 hp) rfl, fun hp => ?_⟩
    have ho : own.getD i.1 true = false := by
      cases e : own.getD i.1 true
      · rfl
      · exact absurd ((hP i).2 e) hp
    rw [(leafFill_ok h i).2 ho]
    have hg := Opt.ne_general x
    clear h hP hp x
    cases t <;> first | exact absurd rfl hg | rfl

/-- A sum side's `Shape` from the view of its columns (`sx`, `sy` the summands'): the band has none, a tag and two
summands each its own. -/
def _root_.Rel.sumShapeOf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType} (sx : va n → Prop)
    (sy : vb n → Prop) : SV va vb n bd → Prop
  | .opt _ _ => True
  | .gen _ _ x y => sx x ∧ sy y

/-- The bound of row `i` of a cell column at ownership `o`, a null row read as `0` (the empty cell `[0, 0)`), where
`ColB.get` reads it as `i64` min: the reading `Shape` states every row's cell in; a spec only, never run. -/
noncomputable def ColB.cellBound : {o : Bool} → {n : USize} → ColB o .i64 n → Fin n.toNat → Int64
  | false, _, x, i => x.get i
  | true, _, x, i => (Opt.get x i).getD 0

/-- At an owned row the bound is the row (`ColB.get`): an `Opt`'s `some` is read as it is. -/
theorem ColB.get_cellBound {o : Bool} {n : USize} {x : ColB o .i64 n} {P : Fin n.toNat → Prop} (h : ColB.OwnedOn x P)
    {i : Fin n.toNat} (hp : P i) : ColB.get x i = ColB.cellBound x i := by
  cases o
  · rfl
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((h i).1 hp)
    simp [ColB.get, ColB.cellBound, hv]

/-- A side whose cells are slices of its payload on every row, as `readValsB` checks them (`checkCells`) and with the
payload `WFOn`, and whose summands hold such sides; what `readValsB` reads before `fillBad` says which rows are owned.
A `fix F` side is an `arr` side whose payload is its shape rows; its trees are checked over the owned rows (`fillBad`). -/
def _root_.Rel.ValsB.Shape : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Prop
  | _, .atom _, _, _ => True
  | _, .one, _, _ => True
  | _, .fix _, _, ⟨m, lo, hi, _, f⟩ => (∀ i, 0 ≤ (ColB.cellBound lo i).toInt ∧
      (ColB.cellBound lo i).toInt ≤ (ColB.cellBound hi i).toInt ∧ (ColB.cellBound hi i).toInt ≤ (m.toNat : Int)) ∧
      Lang.PF.WFOn f fun _ => True
  | _, .prod _ _, _, x => ValsB.Shape x.1 ∧ ValsB.Shape x.2
  | _, .arr _, _, ⟨m, lo, hi, f⟩ | _, .set _, _, ⟨m, lo, hi, f⟩ | _, .nonEmpty _, _, ⟨m, lo, hi, f⟩ => (∀ i,
      0 ≤ (ColB.cellBound lo i).toInt ∧ (ColB.cellBound lo i).toInt ≤ (ColB.cellBound hi i).toInt ∧
      (ColB.cellBound hi i).toInt ≤ (m.toNat : Int)) ∧
      ValsB.WFOn f fun _ => True
  | _, .sum a b, _, s => sumShapeOf (fun x => ValsB.Shape (o := true) (A := a) x)
      (fun y => ValsB.Shape (o := true) (A := b) y) (ValsB.view s)

/-- `ValsB.Shape` of the columns of `F`'s shape rows. -/
def _root_.Rel.Lang.PF.Shape : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → Prop
  | _, _, .one, _, _ => True
  | _, _, .const _, _, x => ValsB.Shape x
  | _, _, .X _, _, _ => True
  | _, _, .sum f g _, _, s => sumShapeOf (fun x => Lang.PF.Shape (o := true) (F := f) x)
      (fun y => Lang.PF.Shape (o := true) (F := g) y) (scView _ s)
  | _, _, .prod _ _ _, _, x => Lang.PF.Shape x.1 ∧ Lang.PF.Shape x.2


theorem tags_getD {n : USize} (tag : Arr .u1 n) (i : Fin n.toNat) : (Arr.rowsImpl tag).getD i.1 false = tag.get i := by
  rw [Arr.rowsImpl_eq]; simp [Array.getD, i.2]

theorem owns_getD {n : USize} (own tags : Array Bool) (v : Bool) (i : Fin n.toNat) :
    ((Array.range n.toNat).map fun j => own.getD j true && tags.getD j false == v).getD i.1 true =
      (own.getD i.1 true && tags.getD i.1 false == v) := by
  simp [Array.getD, i.2]

/-- `cellsFill` that returned gives `ColB.OwnedOn` of both bounds over the rows `own` owns. -/
theorem cellsFill_ok {dir p : String} {o : Bool} {n : USize} {own : Array Bool} {lo hi : ColB o .i64 n} {u : PUnit}
    {s s' : Void IO.RealWorld} (h : cellsFill dir p own lo hi s = .ok u s') {P : Fin n.toNat → Prop}
    (hP : ∀ i, P i ↔ own.getD i.1 true = true) : ColB.OwnedOn lo P ∧ ColB.OwnedOn hi P := by
  unfold cellsFill at h
  obtain ⟨u1, s1, h1, h⟩ := io_bind_ok h
  exact ⟨colFill_ok h1 hP, colFill_ok h hP⟩

/-- `checkTrees` that returned found no cell `own` owns that is not one tree. -/
theorem checkTrees_ok {dir p : String} {o : Bool} {n m : USize} {own : Array Bool} {F : Lang.PF Obj true}
    {lo hi : ColB o .i64 n} {d : Arr .i64 m} {f : Lang.PF.Cols false F m} {u : PUnit} {s s' : Void IO.RealWorld}
    (h : checkTrees dir p own F lo hi d f s = .ok u s') : cellTreeBad F lo hi f (fun i => own.getD i.1 true) = none ∧
      cellDepthBad F lo hi d f (fun i => own.getD i.1 true) = none := by
  unfold checkTrees at h
  cases hc : cellTreeBad F lo hi f (fun i => own.getD i.1 true) with
  | some i => simp only [hc] at h; exact (io_throw_ne h).elim
  | none =>
    simp only [hc] at h
    cases hd : cellDepthBad F lo hi d f (fun i => own.getD i.1 true) with
    | none => exact ⟨rfl, rfl⟩
    | some i => simp only [hd] at h; exact (io_throw_ne h).elim

/-- `checkSet` that returned found every cell `own` owns ascending. -/
theorem checkSet_ok {dir p : String} {b : Obj} {o : Bool} {n m : USize} {own : Array Bool} {lo hi : ColB o .i64 n}
    {e : ValsB false b m} {u : PUnit} {s s' : Void IO.RealWorld} (h : checkSet dir p b own lo hi e s = .ok u s')
    (i : Fin n.toNat) (hi' : own.getD i.1 true = true) : (sliceRows lo hi i (ValsB.row e)).Pairwise b.lt := by
  unfold checkSet at h
  cases hc : (List.finRange n.toNat).find? fun i =>
      own.getD i.1 true && !decide ((sliceRows lo hi i (ValsB.row e)).Pairwise b.lt) with
  | some j => simp only [hc] at h; exact (io_throw_ne h).elim
  | none => simpa [hi'] using List.find?_eq_none.1 hc i (List.mem_finRange i)

/-- `checkNonEmpty` that returned found every cell `own` owns non-empty. -/
theorem checkNonEmpty_ok {dir p : String} {b : Obj} {o : Bool} {n m : USize} {own : Array Bool} {lo hi : ColB o .i64 n}
    {e : ValsB false b m} {u : PUnit} {s s' : Void IO.RealWorld} (h : checkNonEmpty dir p own lo hi e s = .ok u s')
    (i : Fin n.toNat) (hi' : own.getD i.1 true = true) : sliceRows lo hi i (ValsB.row e) ≠ [] := by
  unfold checkNonEmpty at h
  cases hc : (List.finRange n.toNat).find? fun i =>
      own.getD i.1 true && (sliceRows lo hi i (ValsB.row e)).isEmpty with
  | some j => simp only [hc] at h; exact (io_throw_ne h).elim
  | none => simpa [hi'] using List.find?_eq_none.1 hc i (List.mem_finRange i)

/-- `sumFill` that returned gives `sumWFOf` over the rows `own` owns, where each summand's filler (`fx`, `fy`) gives
its clause (`wx`, `wy`) of a summand `Shape`d by `sx`, `sy`. -/
theorem sumFill_wf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType} {dir p : String} {own : Array Bool}
    {fx : String → Array Bool → va n → IO Unit} {fy : String → Array Bool → vb n → IO Unit}
    {sx : va n → Prop} {sy : vb n → Prop}
    {wx : va n → (Fin n.toNat → Prop) → Prop} {wy : vb n → (Fin n.toNat → Prop) → Prop}
    (hx : ∀ q w x, sx x → ∀ {u : PUnit} {st st' : Void IO.RealWorld}, fx q w x st = .ok u st' →
      ∀ P : Fin n.toNat → Prop, (∀ i, P i ↔ w.getD i.1 true = true) → wx x P)
    (hy : ∀ q w y, sy y → ∀ {u : PUnit} {st st' : Void IO.RealWorld}, fy q w y st = .ok u st' →
      ∀ P : Fin n.toNat → Prop, (∀ i, P i ↔ w.getD i.1 true = true) → wy y P)
    (v : SV va vb n bd) (hS : sumShapeOf sx sy v) {u : PUnit} {st st' : Void IO.RealWorld}
    (h : sumFill dir p own fx fy v st = .ok u st') (P : Fin n.toNat → Prop)
    (hP : ∀ i, P i ↔ own.getD i.1 true = true) : sumWFOf wx wy P v := by
  cases v with
  | opt hb x =>
    rw [sumFill] at h
    simp only [sumWFOf]
    intro i hp
    refine (leafFill_ok h i).2 ?_
    cases e : own.getD i.1 true
    · rfl
    · exact absurd ((hP i).2 e) hp
  | gen hb tag x y =>
    rw [sumFill] at h
    simp only [sumShapeOf] at hS
    simp only [sumWFOf]
    obtain ⟨u1, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨u2, s2, h2, h3⟩ := io_bind_ok h
    refine ⟨fun i hp => ?_, hx _ _ x hS.1 h2 _ fun i => ?_, hy _ _ y hS.2 h3 _ fun i => ?_⟩
    · have ht := rowsOk_ok h1 i.1 i.2
      have ho : own.getD i.1 true = false := by
        cases e : own.getD i.1 true
        · rfl
        · exact absurd ((hP i).2 e) hp
      refine Classical.byContradiction fun hn => ?_
      rw [tags_getD] at ht
      simp [ho, hn] at ht
    · rw [owns_getD, tags_getD, hP i]; simp
    · rw [owns_getD, tags_getD, hP i]; simp

/-- **`fillBad` that returned gives `ValsB.WFOn`** over the rows `own` owns, of a side whose cells and payloads are
`Shape`d. -/
theorem fillBad_wf (dir : String) : {o : Bool} → (A : Obj) → {n : USize} → (p : String) → (own : Array Bool) →
    (s : ValsB o A n) → ValsB.Shape s → ∀ {u : PUnit} {st st' : Void IO.RealWorld}, fillBad dir p own s st = .ok u st' →
    ∀ P : Fin n.toNat → Prop, (∀ i, P i ↔ own.getD i.1 true = true) → ValsB.WFOn s P
  | _, .atom _, _, p, own, x, _, _, st, st', h, P, hP => by
    rw [fillBad] at h
    exact colFill_ok h hP
  | _, .one, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, .fix _, _, p, own, ⟨m, lo, hi, d, f⟩, hS, _, st, st', h, P, hP => by
    rw [fillBad] at h
    obtain ⟨u1, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨hl, hh⟩ := cellsFill_ok h1 hP
    obtain ⟨ht, hd⟩ := checkTrees_ok h
    exact ⟨hl, hh, fun i hp => by rw [ColB.get_cellBound hl hp, ColB.get_cellBound hh hp]; exact hS.1 i, hS.2,
      fun i hp => cellTreeBad_none ht i ((hP i).1 hp), fun i hp => cellDepthBad_none hd i ((hP i).1 hp)⟩
  | _, .prod a b, _, p, own, x, hS, _, st, st', h, P, hP => by
    rw [fillBad] at h
    obtain ⟨u1, s1, h1, h⟩ := io_bind_ok h
    exact ⟨fillBad_wf dir a (p ++ ".1") own x.1 hS.1 h1 P hP, fillBad_wf dir b (p ++ ".2") own x.2 hS.2 h P hP⟩
  | _, .arr b, _, p, own, ⟨m, lo, hi, f⟩, hS, _, st, st', h, P, hP => by
    rw [fillBad] at h
    obtain ⟨hl, hh⟩ := cellsFill_ok h hP
    exact ⟨hl, hh, fun i hp => by rw [ColB.get_cellBound hl hp, ColB.get_cellBound hh hp]; exact hS.1 i, hS.2⟩
  | _, .set b, _, p, own, ⟨m, lo, hi, f⟩, hS, _, st, st', h, P, hP => by
    rw [fillBad] at h
    obtain ⟨u1, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨hl, hh⟩ := cellsFill_ok h1 hP
    exact ⟨hl, hh, fun i hp => by rw [ColB.get_cellBound hl hp, ColB.get_cellBound hh hp]; exact hS.1 i, hS.2,
      fun i hp => checkSet_ok h i ((hP i).1 hp)⟩
  | _, .nonEmpty b, _, p, own, ⟨m, lo, hi, f⟩, hS, _, st, st', h, P, hP => by
    rw [fillBad] at h
    obtain ⟨u1, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨hl, hh⟩ := cellsFill_ok h1 hP
    exact ⟨hl, hh, fun i hp => by rw [ColB.get_cellBound hl hp, ColB.get_cellBound hh hp]; exact hS.1 i, hS.2,
      fun i hp => checkNonEmpty_ok h i ((hP i).1 hp)⟩
  | _, .sum a b, n, p, own, s, hS, _, st, st', h, P, hP => by
    rw [fillBad] at h
    simp only [ValsB.Shape] at hS
    simp only [ValsB.WFOn]
    exact sumFill_wf (fun q w x hs _ _ _ h P hP => fillBad_wf dir a q w x hs h P hP)
      (fun q w y hs _ _ _ h P hP => fillBad_wf dir b q w y hs h P hP) _ hS h P hP

/-- **`Lang.PF.fillBad` that returned gives `Lang.PF.WFOn`**: `fillBad_wf` over the columns of `F`'s shape rows. -/
theorem _root_.Rel.Lang.PF.fillBad_wf (dir : String) : {o b : Bool} → (F : Lang.PF Obj b) → {n : USize} →
    (p : String) → (own : Array Bool) → (s : Lang.PF.Cols o F n) → Lang.PF.Shape s →
    ∀ {u : PUnit} {st st' : Void IO.RealWorld}, Lang.PF.fillBad dir p own s st = .ok u st' →
    ∀ P : Fin n.toNat → Prop, (∀ i, P i ↔ own.getD i.1 true = true) → Lang.PF.WFOn s P
  | _, _, .one, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .X _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .const A, _, p, own, x, hS, _, st, st', h, P, hP => by
    rw [Lang.PF.fillBad] at h
    exact Rel.Lang.Table.fillBad_wf dir A p own x hS h P hP
  | _, _, .prod f g _, _, p, own, x, hS, _, st, st', h, P, hP => by
    rw [Lang.PF.fillBad] at h
    obtain ⟨u1, s1, h1, h⟩ := io_bind_ok h
    exact ⟨Lang.PF.fillBad_wf dir f (p ++ ".1") own x.1 hS.1 h1 P hP,
      Lang.PF.fillBad_wf dir g (p ++ ".2") own x.2 hS.2 h P hP⟩
  | _, _, .sum f g _, _, p, own, s, hS, _, st, st', h, P, hP => by
    rw [Lang.PF.fillBad] at h
    simp only [Lang.PF.Shape] at hS
    simp only [Lang.PF.WFOn]
    exact sumFill_wf (fun q w x hs _ _ _ h P hP => Lang.PF.fillBad_wf dir f q w x hs h P hP)
      (fun q w y hs _ _ _ h P hP => Lang.PF.fillBad_wf dir g q w y hs h P hP) _ hS h P hP

/-- `checkCells` that returned found every cell a slice: at `o = false` no row in `cellBadMask`; at `o = true`
`cellsBoundsOk` over the rows `valMask` holds, and off them both bounds are null (`ColB.ownedOk_on`), read as `[0, 0)`. -/
theorem checkCells_ok {o : Bool} {n : USize} {dir p fe : String} {m : USize} {lo hi : ColB o .i64 n} {u : PUnit}
    {s s' : Void IO.RealWorld} (h : checkCells dir p fe m lo hi s = .ok u s') : ∀ i, 0 ≤ (ColB.cellBound lo i).toInt ∧
      (ColB.cellBound lo i).toInt ≤ (ColB.cellBound hi i).toInt ∧ (ColB.cellBound hi i).toInt ≤ (m.toNat : Int) := by
  unfold checkCells at h
  cases hk : cellsOk m lo hi with
  | error e =>
    simp only [hk] at h
    obtain ⟨a, s1, -, h⟩ := io_bind_ok h
    split at h <;> exact (io_throw_ne h).elim
  | ok u =>
  cases o with
  | false =>
    cases hb : cellBadMask m lo hi with
    | error e => rw [cellsOk, hb] at hk; cases hk
    | ok b =>
    rw [cellsOk, hb] at hk
    intro i
    exact cellBadMask_get hb i (Arr.noneK_get hk i)
  | true =>
    cases hP : valMask lo with
    | error e => rw [cellsOk, hP] at hk; cases hk
    | ok P =>
    rw [cellsOk, hP] at hk
    have hc : cellsBoundsOkK m lo hi P = .ok () := hk
    have hb := cellsBoundsOkK_ok hc
    simp only [cellsBoundsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hb
    obtain ⟨⟨hl, hh⟩, hb⟩ := hb
    have ol := ColB.ownedOk_on (Q := fun i => P.get i = true) lo (fun _ => Iff.rfl) hl
    have oh := ColB.ownedOk_on (Q := fun i => P.get i = true) hi (fun _ => Iff.rfl) hh
    intro i
    rcases Bool.eq_false_or_eq_true (P.get i) with hp | hp
    · rw [← ColB.get_cellBound ol hp, ← ColB.get_cellBound oh hp]; simpa [hp] using hb i
    · have e₁ := (ol i).2 (by simp [hp]); have e₂ := (oh i).2 (by simp [hp])
      simp only [ColB.cellBound, e₁, e₂, Opt.filler]
      exact ⟨by decide, Int.le_refl _, Int.le_trans (by decide) (Int.natCast_nonneg _)⟩

/-- `readSumOf` that returned holds the summands' `Shape` (`sx`, `sy`) where each summand reader (`rl`, `rr`) does. -/
theorem readSumOf_shape {va vb : USize → Type} {bd : Option QAtomicType} {dir p : String}
    {rl : String → IO (String × (n : USize) × va n)} {rr : String → IO (String × (n : USize) × vb n)}
    {sx : (l : USize) → va l → Prop} {sy : (l : USize) → vb l → Prop}
    (hl : ∀ q s s' r, rl q s = .ok r s' → sx r.2.1 r.2.2) (hr : ∀ q s s' r, rr q s = .ok r s' → sy r.2.1 r.2.2)
    {s s' : Void IO.RealWorld} {r : String × (n : USize) × SV va vb n bd} (h : readSumOf bd dir p rl rr s = .ok r s') :
    sumShapeOf (sx r.2.1) (sy r.2.1) r.2.2 := by
  cases bd with
  | some t =>
    rw [readSumOf] at h
    obtain ⟨⟨n, x⟩, s1, h1, h⟩ := io_bind_ok h
    have := io_pure_ok h; subst this; trivial
  | none =>
    rw [readSumOf] at h
    obtain ⟨⟨n, tag⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨⟨fa, x⟩, s2, h2, h⟩ := io_bind_ok h
    obtain ⟨⟨fb, y⟩, s3, h3, h⟩ := io_bind_ok h
    obtain ⟨x', s4, h4, h⟩ := io_bind_ok h
    obtain ⟨y', s5, h5, h⟩ := io_bind_ok h
    have := io_pure_ok h; subst this
    have hx := hl _ _ _ _ h2
    have hy := hr _ _ _ _ h3
    obtain ⟨ha, rfl⟩ := same_ok h4
    obtain ⟨hb, rfl⟩ := same_ok h5
    obtain ⟨na, x⟩ := x
    obtain ⟨nb, y⟩ := y
    simp only at ha hb hx hy; subst ha; subst hb
    exact ⟨hx, hy⟩

mutual
theorem readValsB_wf : (o : Bool) → (A : Obj) → ∀ {dir p : String} {s s' : Void IO.RealWorld}
    {r : String × (n : USize) × ValsB o A n}, readValsB o A dir p s = .ok r s' →
    ValsB.Shape r.2.2 ∧ (o = false → ValsB.WFOn r.2.2 fun _ => True)
  | o, .atom t, dir, p, s, s', r, h => by
    rw [readValsB] at h
    obtain ⟨a, s1, -, h⟩ := io_bind_ok h
    have := io_pure_ok h; subst this
    exact ⟨trivial, fun ho => by subst ho; trivial⟩
  | o, .one, dir, p, s, s', r, h => ⟨trivial, fun _ => trivial⟩
  | o, .prod a b, dir, p, s, s', r, h => by
    rw [readValsB] at h
    obtain ⟨⟨fx, n, x⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨⟨fy, y⟩, s2, h2, h⟩ := io_bind_ok h
    obtain ⟨z, s3, h3, h⟩ := io_bind_ok h
    have := io_pure_ok h; subst this
    obtain ⟨hh, rfl⟩ := same_ok h3
    obtain ⟨m, y⟩ := y
    simp only at hh; subst hh
    have h1' := readValsB_wf o a h1
    have h2' := readValsB_wf o b h2
    exact ⟨⟨h1'.1, h2'.1⟩, fun ho => ⟨h1'.2 ho, h2'.2 ho⟩⟩
  | o, .arr b, dir, p, s, s', r, h => by
    rw [readValsB] at h
    obtain ⟨⟨n, lo, hi⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨⟨fe, m, e⟩, s2, h2, h⟩ := io_bind_ok h
    obtain ⟨z, s3, h3, h⟩ := io_bind_ok h
    have := io_pure_ok h; subst this
    have hb := checkCells_ok h3
    have h2' := (readValsB_wf false b h2).2 rfl
    exact ⟨⟨hb, h2'⟩, fun ho => by subst ho; exact ⟨trivial, trivial, fun i _ => hb i, h2'⟩⟩
  | o, .set b, dir, p, s, s', r, h => by
    rw [readValsB] at h
    obtain ⟨⟨n, lo, hi⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨⟨fe, m, e⟩, s2, h2, h⟩ := io_bind_ok h
    obtain ⟨z, s3, h3, h⟩ := io_bind_ok h
    have hb := checkCells_ok h3
    have h2' := (readValsB_wf false b h2).2 rfl
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, s5, h5, h⟩ := io_bind_ok h
      have := io_pure_ok h; subst this
      exact ⟨⟨hb, h2'⟩, fun _ => ⟨trivial, trivial, fun i _ => hb i, h2', fun i _ => checkSet_ok h5 i (by simp)⟩⟩
    · simp only [↓reduceIte] at h
      obtain ⟨u, s5, h5, h⟩ := io_bind_ok h
      have := io_pure_ok h; subst this
      exact ⟨⟨hb, h2'⟩, fun ho => absurd ho (by simp)⟩
  | o, .nonEmpty b, dir, p, s, s', r, h => by
    rw [readValsB] at h
    obtain ⟨⟨n, lo, hi⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨⟨fe, m, e⟩, s2, h2, h⟩ := io_bind_ok h
    obtain ⟨z, s3, h3, h⟩ := io_bind_ok h
    have hb := checkCells_ok h3
    have h2' := (readValsB_wf false b h2).2 rfl
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, s5, h5, h⟩ := io_bind_ok h
      have := io_pure_ok h; subst this
      exact ⟨⟨hb, h2'⟩, fun _ => ⟨trivial, trivial, fun i _ => hb i, h2', fun i _ => checkNonEmpty_ok h5 i (by simp)⟩⟩
    · simp only [↓reduceIte] at h
      obtain ⟨u, s5, h5, h⟩ := io_bind_ok h
      have := io_pure_ok h; subst this
      exact ⟨⟨hb, h2'⟩, fun ho => absurd ho (by simp)⟩
  | o, .sum a b, dir, p, s, s', r, h => by
    rw [readValsB] at h
    obtain ⟨⟨ft, n, v⟩, s1, h1, h⟩ := io_bind_ok h
    have hv := readSumOf_shape (sx := fun l x => ValsB.Shape (o := true) (A := a) (n := l) x)
      (sy := fun l y => ValsB.Shape (o := true) (A := b) (n := l) y)
      (fun _ _ _ _ h => (readValsB_wf true a h).1) (fun _ _ _ _ h => (readValsB_wf true b h).1) h1
    have hS : ValsB.Shape (o := o) (A := .sum a b) (SV.cols v) := by
      simp only [ValsB.Shape, ValsB.view_cols]; exact hv
    cases v with
    | opt hb x =>
      have := io_pure_ok h; subst this
      refine ⟨hS, fun _ => ?_⟩
      simp only [ValsB.WFOn, ValsB.view_cols, sumWFOf]
      exact fun i hi => absurd trivial hi
    | gen hb tag x y =>
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨u, s6, h6, h⟩ := io_bind_ok h
        have := io_pure_ok h; subst this
        exact ⟨hS, fun _ => fillBad_wf dir (.sum a b) p _ _ hS h6 _ fun i => iff_of_true trivial (by simp)⟩
      · simp only [↓reduceIte] at h
        obtain ⟨u, s6, h6, h⟩ := io_bind_ok h
        have := io_pure_ok h; subst this
        exact ⟨hS, fun ho => absurd ho (by simp)⟩
  | o, .fix F, dir, p, s, s', r, h => by
    rw [readValsB] at h
    obtain ⟨⟨n, lo, hi⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨⟨m, d⟩, s2, h2, h⟩ := io_bind_ok h
    obtain ⟨e, s3, h3, h⟩ := io_bind_ok h
    obtain ⟨z, s4, h4, h⟩ := io_bind_ok h
    have hb := checkCells_ok h4
    have he := (Lang.PF.readCols_wf false F h3).2 rfl
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, s5, h5, h⟩ := io_bind_ok h
      have := io_pure_ok h; subst this
      obtain ⟨ht, hd⟩ := checkTrees_ok h5
      exact ⟨⟨hb, he⟩, fun _ => ⟨trivial, trivial, fun i _ => hb i, he, fun i _ => cellTreeBad_none ht i (by simp),
        fun i _ => cellDepthBad_none hd i (by simp)⟩⟩
    · simp only [↓reduceIte] at h
      obtain ⟨u, s5, h5, h⟩ := io_bind_ok h
      have := io_pure_ok h; subst this
      exact ⟨⟨hb, he⟩, fun ho => absurd ho (by simp)⟩
/-- `Lang.PF.readCols` holds `Lang.PF.Shape` of the columns it reads, and `WFOn` every row where they are owned:
`readValsB_wf` over the columns of `F`'s shape rows. -/
theorem _root_.Rel.Lang.PF.readCols_wf : (o : Bool) → {b : Bool} → (F : Lang.PF Obj b) →
    ∀ {dir fd p : String} {m : USize} {s s' : Void IO.RealWorld} {r : Lang.PF.Cols o F m},
    Lang.PF.readCols o F dir fd p m s = .ok r s' → Lang.PF.Shape r ∧ (o = false → Lang.PF.WFOn r fun _ => True)
  | o, _, .one, dir, fd, p, m, s, s', r, h => ⟨trivial, fun _ => trivial⟩
  | o, _, .X _, dir, fd, p, m, s, s', r, h => ⟨trivial, fun _ => trivial⟩
  | o, _, .const A, dir, fd, p, m, s, s', r, h => by
    rw [Lang.PF.readCols] at h
    obtain ⟨⟨fx, x⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨hh, rfl⟩ := same_ok h
    obtain ⟨k, x⟩ := x
    have hx := Rel.Lang.Table.readValsB_wf o A h1
    simp only at hh hx; subst hh
    exact hx
  | o, _, .prod f g _, dir, fd, p, m, s, s', r, h => by
    rw [Lang.PF.readCols] at h
    obtain ⟨x, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨y, s2, h2, h⟩ := io_bind_ok h
    have := io_pure_ok h; subst this
    have hx := Lang.PF.readCols_wf o f h1
    have hy := Lang.PF.readCols_wf o g h2
    exact ⟨⟨hx.1, hy.1⟩, fun ho => ⟨hx.2 ho, hy.2 ho⟩⟩
  | o, _, .sum f g hc, dir, fd, p, m, s, s', r, h => by
    rw [Lang.PF.readCols] at h
    obtain ⟨⟨ft, n, v⟩, s1, h1, h⟩ := io_bind_ok h
    have hv := readSumOf_shape (sx := fun l x => Lang.PF.Shape (o := true) (F := f) (n := l) x)
      (sy := fun l y => Lang.PF.Shape (o := true) (F := g) (n := l) y)
      (fun _ _ _ _ h => by
        obtain ⟨x, s1, h1, h⟩ := io_bind_ok h
        have := io_pure_ok h; subst this; exact (Lang.PF.readCols_wf true f h1).1)
      (fun _ _ _ _ h => by
        obtain ⟨y, s1, h1, h⟩ := io_bind_ok h
        have := io_pure_ok h; subst this; exact (Lang.PF.readCols_wf true g h1).1) h1
    obtain ⟨v', s2, h2, h⟩ := io_bind_ok h
    obtain ⟨hh, rfl⟩ := same_ok h2
    simp only at hh hv; subst hh
    have hS : Lang.PF.Shape (o := o) (F := .sum f g hc) (SV.cols v) := by
      simp only [Lang.PF.Shape, scView_cols]; exact hv
    cases v with
    | opt hb x =>
      have := io_pure_ok h; subst this
      refine ⟨hS, fun _ => ?_⟩
      simp only [Lang.PF.WFOn, scView_cols, sumWFOf]
      exact fun i hi => absurd trivial hi
    | gen hb tag x y =>
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨u, s6, h6, h⟩ := io_bind_ok h
        have := io_pure_ok h; subst this
        exact ⟨hS, fun _ => Lang.PF.fillBad_wf dir (.sum f g hc) p _ _ hS h6 _
          fun i => iff_of_true trivial (by simp)⟩
      · simp only [↓reduceIte] at h
        obtain ⟨u, s6, h6, h⟩ := io_bind_ok h
        have := io_pure_ok h; subst this
        exact ⟨hS, fun ho => absurd ho (by simp)⟩
end


/-- `IO.ofExcept` that returns ran an `Except` that returned the same. -/
theorem ofExcept_ok {α : Type} {e : Except String α} {a : α} {s s' : Void IO.RealWorld}
    (h : IO.ofExcept e s = .ok a s') : e = .ok a := by
  unfold IO.ofExcept at h
  cases e with
  | error m => simp [throw, throwThe, MonadExceptOf.throw, EST.throw] at h
  | ok u => simp only [pure, EST.pure] at h; cases h; rfl

/-- `readCols` establishes `Vals.WF` of the columns it reads. -/
theorem readCols_wf : (R : Schema) → ∀ {dir : String} {s s' : Void IO.RealWorld}
    {r : String × (n : USize) × Vals (Schema.objR .long .prod R) n}, readCols dir R s = .ok r s' →
    ValsB.WFOn r.2.2 fun _ => True
  | [], dir, s, s', r, h => by rw [readCols] at h; exact (io_throw_ne h).elim
  | [f], dir, s, s', r, h => by
    rw [readCols] at h; exact (readValsB_wf false f.2 h).2 rfl
  | f :: g :: R, dir, s, s', r, h => by
    rw [readCols] at h
    obtain ⟨⟨fx, n, x⟩, s1, h1, h⟩ := io_bind_ok h
    obtain ⟨⟨fy, y⟩, s2, h2, h⟩ := io_bind_ok h
    obtain ⟨z, s3, h3, h⟩ := io_bind_ok h
    have := io_pure_ok h; subst this
    obtain ⟨hh, rfl⟩ := same_ok h3
    obtain ⟨m, y⟩ := y
    simp only at hh; subst hh
    exact ⟨readCols_wf (g :: R) h1,
      (readValsB_wf false f.2 h2).2 rfl⟩

/-- `readSide` establishes `Vals.WF` of the side it reads. -/
theorem readSide_wf {S : Schema} {dir : String} {s s' : Void IO.RealWorld}
    {r : String × (n : USize) × Vals S.obj n} (h : readSide S dir s = .ok r s') : ValsB.WFOn r.2.2 fun _ => True := by
  rw [readSide] at h
  obtain ⟨-, s1, -, h⟩ := io_bind_ok h
  obtain ⟨-, s2, -, h⟩ := io_bind_ok h
  exact readCols_wf S.reverse h

/-- `frame` of a side holds `Tab.WF` of it. -/
theorem frame_wf {B : Obj} {n : USize} {x : Vals B n} {t : Tab .long B} (h : frame x = .ok t) (hx : Vals.WF x) :
    Tab.WF t := by
  unfold frame at h
  cases hp : Arr.pos n with
  | error m => rw [hp] at h; cases h
  | ok P => rw [hp] at h; cases h; exact ⟨trivial, hx⟩

/-- **`Table.read` establishes `Tab.WF`**: the cell bounds of its arrays are
checked at load (`checkCells`) and a dense sum's summands by `fillBad`. -/
theorem read_wf {S : Schema} {dir : String} {s s' : Void IO.RealWorld}
    {t : Tab .long S.obj} (h : read S dir s = .ok t s') : Tab.WF t := by
  rw [read] at h
  obtain ⟨⟨fe, m, x⟩, s1, h1, h⟩ := io_bind_ok h
  exact frame_wf (ofExcept_ok h) (readSide_wf h1)

/-- **`Table.readKeyed` establishes `Tab.WF`.** -/
theorem readKeyed_wf {K S : Schema} {dir : String}
    {s s' : Void IO.RealWorld} {t : Tab K.obj S.obj} (h : readKeyed K S dir s = .ok t s') : Tab.WF t := by
  rw [readKeyed] at h
  obtain ⟨⟨fk, n, k⟩, s1, h1, h⟩ := io_bind_ok h
  obtain ⟨⟨fv, v⟩, s2, h2, h⟩ := io_bind_ok h
  obtain ⟨z, s3, h3, h⟩ := io_bind_ok h
  obtain ⟨hh, rfl⟩ := same_ok h3
  obtain ⟨m, v⟩ := v
  simp only at hh; subst hh
  have hc := ofExcept_ok h
  unfold canon at hc
  cases hq : Tab.canon ⟨m, k, v⟩ with
  | error e => simp [hq, Except.mapError] at hc
  | ok u => simp only [hq, Except.mapError] at hc; cases hc; exact Tab.canon_wf hq ⟨readSide_wf h1, readSide_wf h2⟩

/-- **`Table.readOwn` keeps `Tab.WF`** of the reader it wraps. -/
theorem readOwn_wf {A B : Obj} {D : Dict} {dir : String} {r : IO (Tab A B)}
    (hr : ∀ s s' t, r s = .ok t s' → Tab.WF t) {s s' : Void IO.RealWorld} {t : Tab A B}
    (h : readOwn D dir r s = .ok t s') : Tab.WF t := by
  rw [readOwn] at h
  obtain ⟨u, s1, h1, h⟩ := io_bind_ok h
  obtain ⟨-, s2, -, h⟩ := io_bind_ok h
  have := io_pure_ok h; subst this
  exact hr s s1 u h1

end Rel.Lang.Table
