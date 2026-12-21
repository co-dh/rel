module

public import Rel.Programs.Prelude.Lean
public import Rel.Lang.Laws.Elems
public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeTails
public import Rel.Lang.GenKFold
public import Rel.Lang.Laws.Prog
public import Rel.Lang.PreludeLeanDen
public import Rel.Lang.PreludeLoop
public import Rel.RepDistinct

@[expose] public section

/-! The binding theorems of the fused rows (den-functor design step 4d, §3.2): a row `r` whose `Prim.prelude` names
    the definition `d` means `d` at the objects the row runs at, `Prim.den r A B ss = d …`. They are leaves (any
    tactic): the leaf law `Prim.den_<r>` gives the row's meaning; where `d` unfolds to it (`dom`, `ran`, `pull`,
    `setify`) that is all, elsewhere a fact about the meaning remains, one per row (`nil`: two laws; `est`: the calc
    `estList`; `filter`: `snoc`'s and `cat`'s first), so no single unfolding yields them all. The plan case
    "definition call ↦ row" cites one with `d.src` at the call's valuation. `TestPreludeBind` enumerates the
    obligations from `prims`. -/

namespace Rel.Lang

open Rel.Prog Rel.Prelude

/-- `nil ≜ Λ(⊥) elems` is `nilDen`: the empty set's array is `[]` (`lamDen_bot`). -/
theorem nil_eq_nilDen {A B : Obj} : (nil : A ⟶ B.L) = nilDen := by
  rw [nil, Λ, elems, Relation.comp_assoc, lamDen_elems, lamDen_bot]

/-- `nil` is the row `nil` at every object. -/
theorem Prim.den_nilRow_def {A B : Obj} : Prim.den nilRow A (.arr B) [] = (nil : A ⟶ B.L) :=
  Prim.den_nilRow.trans nil_eq_nilDen.symm

/-- `est` of a list's set is the row `est` on the list given `Q` as its pair test `cor(Q)` (`Rel.Prelude.estList`):
    the definition is on `P(B)`, the row on `[B]`, so it binds through `setify`. -/
theorem Prim.den_estRow_def {B : Obj} (Q : B ⟶ B) :
    Prim.den estRow (.arr B) B [⟨.prod B B, .prod B B, dom (π₁ ≫ Q ⊓ π₂)⟩] = setify ≫ est Q := by
  rw [Prim.den_estRow, estList]; rfl

/-- `dom`, `ran`, `pull`, `setify`: the definition unfolds to the leaf law's meaning, so the theorem is the leaf law. -/
theorem Prim.den_domRow_def {A B : Obj} (T : A ⟶ B) : Prim.den domRow A A [⟨A, B, T⟩] = dom T := by
  rw [Prim.den_domRow]; rfl

theorem Prim.den_ranRow_def {A B : Obj} (T : A ⟶ B) : Prim.den ranRow B B [⟨A, B, T⟩] = ran T := by
  rw [Prim.den_ranRow]; rfl

theorem Prim.den_pullRow_def {A B : Obj} (f : A ⟶ B) (Q : B ⟶ B) :
    Prim.den pullRow A A [⟨A, B, f⟩, ⟨B, B, Q⟩] = pull f Q := by
  rw [Prim.den_pullRow]; rfl

theorem Prim.den_setifyRow_def {B : Obj} : Prim.den setifyRow (.arr B) (.set B) [] = (setify : B.L ⟶ B.P) := by
  rw [Prim.den_setify]; rfl

/-- `cat ≜ ⦇𝟙, cons⦈ʳₚ` is append (`catRow`). -/
theorem cat_eq_append {A : Obj} : (cat : A.L × A.L ⟶ A.L) = fun p zs => zs = p.1 ++ p.2 := by
  rw [cat, catRow]; rfl

/-- `snoc ≜ (𝟙 × τ) cat` puts the element last (`snocRow`). -/
theorem snoc_eq_append {A : Obj} : (snoc : A.L × A ⟶ A.L) = fun p ys => ys = p.1 ++ [p.2] := by
  rw [snoc, cat, snocRow]; rfl

/-- A fold reads its seed only through its range: seeds with one range give one fold. -/
theorem foldDen_seed_ran {E V : Obj} {Te Te' : _root_.Rel V.El V.El} (S : _root_.Rel (V.prod E).El V.El)
    (h : ∀ w, (∃ v, Te v w) ↔ (∃ v, Te' v w)) : foldDen Te S = foldDen Te' S := by
  have hs : (Eq ⊓ flip Te ≫ ⊤ : _root_.Rel V.El V.El) = Eq ⊓ flip Te' ≫ ⊤ := by
    funext a b; apply propext
    show (a = b ∧ ∃ v, Te v a ∧ True) ↔ (a = b ∧ ∃ v, Te' v a ∧ True)
    simpa only [and_true] using and_congr_right fun _ => h a
  unfold foldDen foldStep; rw [hs]

/-- `concat ≜ ⦇nil, cat⦈ₗ` flattens (`foldDen_foldl`). -/
theorem concat_eq_flatten {A : Obj} : (concat : A.L.L ⟶ A.L) = fun xss ys => ys = xss.flatten := by
  funext xss ys; apply propext
  rw [concat, Prog.foldL, cat_eq_append, foldDen_seed_ran (Te' := fun _ b => b = []) _ fun w => by
    rw [nil_eq_nilDen]; simp [Prog.ran, nilDen, Relation.Comp, flip, Core.Rel.graph, eq_comm]]
  refine (foldDen_foldl (TS := fun (p : A.L.El × A.L.El) (zs : A.L.El) => zs = p.1 ++ p.2)
    (f := fun acc x => acc ++ x) (fun _ _ _ => Iff.rfl) xss [] ys).trans ?_
  suffices h : ∀ acc : List A.El, xss.foldl (· ++ ·) acc = acc ++ xss.flatten by rw [h]; simp
  induction xss with
  | nil => intro acc; simp
  | cons x xss ih => intro acc; simp [ih]

/-- `tails ≜ ⦇nil τ, ⟨⟨π₁, π₂ head⟩ cons, π₂⟩ cons⦈ʳ` lists the suffixes, longest first (`tails_foldr`). -/
theorem tails_eq_drops {A : Obj} : tails (A := A) =
    fun (xs : List A.El) (yss : List (List A.El)) => yss = (List.range (xs.length + 1)).map fun k => xs.drop k := by
  funext xs yss; apply propext
  rw [tails, Prog.foldR, foldrDen_start, nil_eq_nilDen, Prog.tauRow]
  have he : ∀ v : A.L.L.El, (∃ a, Prog.ran (nilDen ≫ Core.Rel.graph fun a => [a] : Prog.Hom Obj.one A.L.L) a v) ↔ v = [[]] := by
    intro v; simp [Prog.ran, nilDen, Relation.Comp, Core.Rel.graph, flip, eq_comm]
  simp only [he, exists_eq_left]
  refine (foldrDen_foldr (I := fun a => a ≠ []) (f := fun (x : A.El) (acc : List (List A.El)) => (x :: acc.headD []) :: acc) ?_
    (fun _ _ _ => List.cons_ne_nil _ _) xs [[]] (List.cons_ne_nil _ _) yss).trans (by rw [tails_foldr])
  rintro x (_ | ⟨a, as⟩) h w
  · exact absurd rfl h
  simp [Relation.Comp, Prog.pair, Prog.at, Prog.cons, Prog.π₁, Prog.π₂, Core.Rel.graph, Core.Rel.rpair]

/-- `cat`, `snoc`, `prefix`, `suffix`, `concat`, `tails`: the row's leaf law, then the definition's meaning. -/
theorem Prim.den_catRow_def {B : Obj} : Prim.den (rowOf "cat") (.prod (.arr B) (.arr B)) (.arr B) [] = (cat : B.L × B.L ⟶ B.L) :=
  Prim.den_cat.trans cat_eq_append.symm

theorem Prim.den_snocRow_def {B : Obj} : Prim.den (rowOf "snoc") (.prod (.arr B) B) (.arr B) [] = (snoc : B.L × B ⟶ B.L) :=
  Prim.den_snoc.trans snoc_eq_append.symm

theorem Prim.den_prefixRow_def {B : Obj} : Prim.den (rowOf "prefix") (.arr B) (.arr B) [] = («prefix» : B.L ⟶ B.L) := by
  rw [show rowOf "prefix" = rowOf (if true then "prefix" else "suffix") from rfl, Prim.den_splitRow, «prefix», cat, catRow]; rfl

theorem Prim.den_suffixRow_def {B : Obj} : Prim.den (rowOf "suffix") (.arr B) (.arr B) [] = (suffix : B.L ⟶ B.L) := by
  rw [show rowOf "suffix" = rowOf (if false then "prefix" else "suffix") from rfl, Prim.den_splitRow, suffix, cat, catRow]; rfl

theorem Prim.den_concatRow_def {B : Obj} : Prim.den (rowOf "concat") (.arr (.arr B)) (.arr B) [] = (concat : B.L.L ⟶ B.L) :=
  Prim.den_concat.trans concat_eq_flatten.symm

theorem Prim.den_tailsRow_def {B : Obj} : Prim.den (rowOf "tails") (.arr B) (.arr (.arr B)) [] = (tails : B.L ⟶ B.L.L) :=
  Prim.den_tails.trans tails_eq_drops.symm

/-- `flat R ≜ ⟨π₁ R, π₂⟩ cor(π₁) π₁ π₂` pairs `R`'s output with the key it was asked at: the row `flat`. -/
theorem Prim.den_flatRow_def {I A B : Obj} (R : I ⟶ A × B) : Prim.den flatRow (.prod I A) B [⟨I, .prod A B, R⟩] = flat R := by
  rw [Prim.den_flatRow]; funext x b; apply propext
  rw [flatDen_iff]; simp [flat, cor, Relation.Comp, Prog.pair, Prog.π₁, Prog.π₂, Core.Rel.rpair, Prog.dom, Core.Rel.graph]

/-- `star R ≜ μX. 𝟙 ⊔ R ≫ X` is the row `star` (Mathlib's Kleene star, `Prim.den_starRow`). -/
theorem Prim.den_starRow_def {A : Obj} (R : A ⟶ A) : Prim.den starRow A A [⟨A, A, R⟩] = star R := by
  rw [Prim.den_starRow]; rfl

/-- `sum ≜ ⦇0, plus⦈` at `long` is the row `sum` (`sumAt_long`); at a float atom the row rounds once, no fold. -/
theorem Prim.den_sumRow_def : Prim.den sumRow (.arr .long) .long [] = (sum : Obj.long.L ⟶ Obj.long) := by
  have ho : ∀ ps, sumRow.objs (.arr .long) .long ps = some [.long] := by
    simp [Prim.objs, Option.orElse, sumRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == sumRow.sym) = some ⟨RowCode.sum, fun σ _ => sumAt (σ₁ σ)⟩ := rfl
  unfold Prim.den; rw [hf, ho]; exact (dif_pos ⟨rfl, rfl⟩).trans sumAt_long

/-- `foldI e S` is the row `foldI` (`Prim.den_foldIRow`, the definition read as the row by the theorem `foldIRow`). -/
theorem Prim.den_foldIRow_def {I A B : Obj} (e : I ⟶ B × B) (S : (I × B) × A ⟶ I × B) :
    Prim.den Rel.Lang.foldIRow (.prod I (.arr A)) B [⟨I, .prod B B, e⟩, ⟨.prod (.prod I B) A, .prod I B, S⟩] =
      (foldI e S : I × A.L ⟶ B) :=
  -- the theorem `foldIRow` shares its name with the row `Rel.Lang.foldIRow`, which the namespace reads first
  open Rel.Prelude renaming foldIRow → foldIRowLaw in (Prim.den_foldIRow e S).trans (foldIRowLaw e S).symm

/-- `loop` is the row `loop` (`loopRow`). -/
theorem Prim.den_loopRow_def {X Y : Obj} (T : X × Y ⟶ X) :
    Prim.den (rowOf "loop") (.prod X (.arr Y)) X [⟨.prod X Y, X, T⟩] = (loop T : X × Y.L ⟶ X) :=
  (Prim.den_loopRow T).trans (loopRow T).symm

/-- `length` at a universe `lo…hi` holding `0` is the row `length` cut to that universe: the count rises from `0`
    through the universe, and `<` in its step stops it where `succ` would wrap to null, so no bound on the list is
    needed: past `hi`, or past the largest word, neither side has an image. -/
@[rel] theorem length_range {E : Obj} (lo hi : Int) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    (length (range lo hi) : E.L ⟶ Obj.long) = Row.length ≫ range lo hi := by
  -- from a count `u ≥ 0` the step adds one inside the universe
  have step : ∀ u w : Int64, 0 ≤ u.toInt → ((succ (range lo hi) ⊓ «<» (range lo hi)) u w ↔
      lo ≤ u.toInt ∧ u.toInt + 1 ≤ hi ∧ w.toInt = u.toInt + 1) := by
    intro u w h0
    have hnul : (Alg.nul : Int64).toInt = -2 ^ 63 := rfl
    have hn' : ¬ (u = Alg.nul ∨ (1 : Int64) = Alg.nul) := by
      rintro (h | h)
      · rw [h, hnul] at h0; omega
      · exact absurd h (by decide)
    have hu := Int64.toInt_lt u
    have hw := Int64.toInt_lt w
    have hw' := Int64.le_toInt w
    have hs : (Rel.Kernel.Ew.intStep Rel.Kernel.Ew.add Alg.nul u 1).toInt =
        if u.toInt + 1 < 2 ^ 63 then u.toInt + 1 else -2 ^ 63 := by
      simp [Rel.Kernel.Ew.intStep, Rel.Kernel.Ew.add, hn']
      rw [Int.bmod]; split_ifs <;> omega
    change (succ (range lo hi) u w ∧ Lang.ltDen QAtomicType.i64 (range lo hi) u w) ↔ _
    rw [Lang.ltDen_iff]
    simp only [succ, Relation.Comp, range, Core.Rel.corefl, Lang.succOn, Core.Rel.graph, Lang.ltAt,
      Int64.lt_iff_toInt_lt]
    constructor
    · rintro ⟨⟨u', ⟨rfl, h1, h2⟩, v, rfl, rfl, h3, h4⟩, -, -, hlt⟩
      rw [hs] at h3 h4 hlt ⊢
      split_ifs at h3 h4 hlt ⊢ <;> omega
    · rintro ⟨h1, h2, h3⟩
      have hv : Rel.Kernel.Ew.intStep Rel.Kernel.Ew.add Alg.nul u 1 = w := by
        apply Int64.toInt_inj.1; rw [hs]; split_ifs <;> omega
      exact ⟨⟨u, ⟨rfl, h1, by omega⟩, w, hv.symm, rfl, by omega, by omega⟩, ⟨u, rfl, h1, by omega⟩,
        ⟨w, rfl, by omega, by omega⟩, by omega⟩
  funext xs w; apply propext
  simp only [length, foldL]
  rw [Rel.Lang.foldDen_iff]
  have hR : ∀ b : Int64, (Row.length ≫ range lo hi : E.L ⟶ Obj.long) xs b ↔
      b = Int64.ofNat xs.length ∧ xs.length < 2 ^ 63 ∧ lo ≤ b.toInt ∧ b.toInt ≤ hi := by
    intro b; simp only [Relation.Comp, Row.length, Lang.lengthDen_iff, range, Core.Rel.corefl]
    constructor
    · rintro ⟨c, ⟨rfl, h⟩, rfl, h2⟩; exact ⟨rfl, h, h2⟩
    · rintro ⟨rfl, h, h2⟩; exact ⟨_, ⟨rfl, h⟩, rfl, h2⟩
  rw [hR]
  constructor
  · rintro ⟨ys, hy, ⟨a, h0⟩, hs, rfl⟩
    have h0' : (ys[0]'(by omega)).toInt = 0 := by
      simp only [ran, Relation.Comp, flip, Pi.inf_apply, inf_Prop_eq] at h0
      obtain ⟨-, b, -, hb⟩ := h0
      simp [Singleton.singleton, lit] at hb
      rw [hb]; rfl
    -- the counts are `0…n`, each past `0` inside the universe
    have key : ∀ t (ht : t ≤ xs.length), (ys[t]'(by omega)).toInt = t ∧ (0 < t → (t : Int) ≤ hi) := by
      intro t
      induction t with
      | zero => intro _; exact ⟨h0', by omega⟩
      | succ t ih =>
        intro ht
        obtain ⟨p, hp, hsucc⟩ := hs t (by omega)
        simp only [π₁, Core.Rel.graph] at hp
        subst hp
        obtain ⟨-, h2, h3⟩ := (step _ _ (by rw [(ih (by omega)).1]; omega)).1 hsucc
        rw [(ih (by omega)).1] at h2 h3
        exact ⟨by rw [h3]; push_cast; rfl, fun _ => by omega⟩
    obtain ⟨k1, k2⟩ := key _ le_rfl
    have hl : (xs.length : Int) ≤ hi := by
      rcases Nat.eq_zero_or_pos xs.length with h | h
      · omega
      · exact k2 h
    have h63 : xs.length < 2 ^ 63 := by have := Int64.toInt_lt (ys[xs.length]'(by omega)); omega
    refine ⟨Int64.toInt_inj.1 ?_, h63, by omega, by omega⟩
    rw [k1, Int64.toInt_ofNat_of_lt (by omega)]
  · rintro ⟨rfl, h63, h1, h2⟩
    have hw : (Int64.ofNat xs.length).toInt = xs.length := Int64.toInt_ofNat_of_lt (by omega)
    refine ⟨(List.range (xs.length + 1)).map Int64.ofNat, by simp, ⟨0, ?_⟩, fun t ht => ?_, by simp⟩
    · simp [List.getElem_map, List.getElem_range, ran, Relation.Comp, flip, Singleton.singleton, lit]
    · simp only [List.getElem_map, List.getElem_range]
      have ht0 : (Int64.ofNat t).toInt = t := Int64.toInt_ofNat_of_lt (by omega)
      have ht1 : (Int64.ofNat (t + 1)).toInt = t + 1 := Int64.toInt_ofNat_of_lt (by omega)
      exact ⟨Int64.ofNat t, rfl, (step _ _ (by omega)).2 ⟨by omega, by omega, by rw [ht0, ht1]; push_cast; rfl⟩⟩

/-- `length 𝟙` is the row `length`: `length_range` at the universe of every word. -/
@[rel] theorem length_id {E : Obj} : (length 𝟙 : E.L ⟶ Obj.long) = Row.length := by
  have h : (range (-9223372036854775808) 9223372036854775807 : Obj.long ⟶ Obj.long) = 𝟙 := by
    funext a b; apply propext
    have := Int64.toInt_lt a; have := Int64.le_toInt a
    simp only [range, Core.Rel.corefl]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · rintro rfl; exact ⟨rfl, by omega, by omega⟩
  have e := length_range (E := E) (-9223372036854775808) 9223372036854775807 (by decide) (by decide)
  rwa [h, Relation.comp_eq] at e


/-- `τ ≜ Λ(𝟙)` of an element is its singleton set, the row's `[a]` read as a set: the definition is on `P(A)`, the row
    on `[A]`, so it binds through `elems` (as `est` through `setify`). -/
theorem Prim.den_τRow_def {A : Obj} : Prim.den (rowOf "τ") A (.arr A) [] = (τ ≫ elems : A ⟶ A.L) := by
  simp only [rowDen]
  rw [τ, Λ, elems, Relation.comp_assoc, lamDen_elems]
  funext a ys; apply propext
  rw [lamDen_eq (L := [a]) (List.pairwise_singleton _ _) (fun b => by simp [eq_comm])]
  simp [Core.Rel.graph, eq_comm]

open Classical in
/-- `filter p ≜ ⦇nil, dom(π₂ p) snoc ∪ (𝟙 − dom(π₂ p)) π₁⦈` keeps the elements in `dom p` (`List.filter`). -/
theorem filter_eq_row {A : Obj} (p : A ⟶ A) : (filter p : A.L ⟶ A.L) = Row.filter p := by
  funext xs ys; apply propext
  rw [filter, Prog.foldL, foldDen_seed_ran (Te' := fun _ b => b = []) _ fun w => by
    rw [nil_eq_nilDen]; simp [Prog.ran, nilDen, Relation.Comp, flip, Core.Rel.graph, eq_comm]]
  refine (foldDen_foldl (f := fun acc x => if inDom p x then acc ++ [x] else acc) (fun a x w => ?_) xs [] ys).trans ?_
  · by_cases h : inDom p x
    · simp [h, snoc_eq_append, Relation.Comp, Prog.dom, Prog.π₂, Prog.π₁, Core.Rel.graph, rel_den, rel_hom]
    · have h' := h; simp only [inDom, not_exists] at h'
      simp [h, h', snoc_eq_append, Relation.Comp, Prog.dom, Prog.π₂, Prog.π₁, Core.Rel.graph, rel_den, rel_hom, eq_comm]
  · suffices e : ∀ acc : List A.El, xs.foldl (fun acc x => if inDom p x then acc ++ [x] else acc) acc = acc ++ xs.filter fun x => decide (inDom p x) by
      rw [e]; simp [Row.filter, Core.Rel.graph]
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; by_cases h : inDom p x <;> simp [h, ih, List.filter_cons]

theorem Prim.den_filterRow_def {B : Obj} (p : B ⟶ B) : Prim.den (rowOf "filter") (.arr B) (.arr B) [⟨B, B, p⟩] = filter p := by
  rw [filter_eq_row]; simp only [rowDen]; rfl

open Classical in
/-- `takewhile p ≜ ⦇nil, dom(π₁ p) cons ∪ (𝟙 − dom(π₁ p)) nil⦈ʳ` keeps the longest prefix in `dom p` (`List.takeWhile`). -/
theorem takewhile_eq_row {A : Obj} (p : A ⟶ A) : (takewhile p : A.L ⟶ A.L) = Row.takewhile p := by
  funext xs ys; apply propext
  rw [takewhile, Prog.foldR, foldrDen_start, nil_eq_nilDen]
  have he : ∀ v : A.L.El, (∃ a, Prog.ran (nilDen : Prog.Hom Obj.one A.L) a v) ↔ v = [] := by
    intro v; simp [Prog.ran, nilDen, Relation.Comp, Core.Rel.graph, flip, eq_comm]
  simp only [he, exists_eq_left]
  refine (foldrDen_foldr (I := fun _ => True) (f := fun x acc => if inDom p x then x :: acc else []) (fun x a _ w => ?_)
    (fun _ _ _ => trivial) xs [] trivial ys).trans ?_
  · by_cases h : inDom p x
    · simp [h, Relation.Comp, Prog.dom, Prog.π₂, Prog.π₁, Prog.cons, Core.Rel.graph, rel_den, rel_hom, nilDen]
    · have h' := h; simp only [inDom, not_exists] at h'
      simp [h, h', nil_eq_nilDen, Relation.Comp, Prog.dom, Prog.π₂, Prog.π₁, Prog.cons, Core.Rel.graph, rel_den, rel_hom, nilDen, eq_comm]
  · suffices e : xs.foldr (fun x acc => if inDom p x then x :: acc else []) [] = xs.takeWhile fun x => decide (inDom p x) by
      rw [e]; simp [Row.takewhile, Core.Rel.graph]
    induction xs with
    | nil => simp
    | cons x xs ih => by_cases h : inDom p x <;> simp [h, ih, List.takeWhile_cons]

theorem Prim.den_takewhileRow_def {B : Obj} (p : B ⟶ B) :
    Prim.den (rowOf "takewhile") (.arr B) (.arr B) [⟨B, B, p⟩] = takewhile p := by
  rw [takewhile_eq_row]; simp only [rowDen]; rfl

open Classical in
/-- `thinL Q`'s right fold of bumps is the row's chain (`Rep.thinLDen`) given `Q` as its pair test `cor(Q)`. -/
theorem thinL_eq_row {A : Obj} (Q : A ⟶ A) : (thinL Q : A.L ⟶ A.L) = Row.thinL (dom (π₁ ≫ Q ⊓ π₂)) := by
  have hd : ∀ (xs : A.L.El) b, («at» 0 : A.L ⟶ A) xs b ↔ xs.head? = some b := fun xs b => by
    cases xs <;> simp [rel_den, rel_hom]
  unfold thinL nil
  rw [Prog.nilGraph]
  simp only [rel_den, rel_hom]
  funext xs w; apply propext
  show Lang.foldrDen _ _ xs w ↔ Rep.thinLDen _ xs w
  rw [foldrDen_iff]
  unfold Rep.thinLDen
  refine exists_congr fun ys => exists_congr fun hy => and_congr ?_ (and_congr (forall_congr' fun t => forall_congr' fun ht => ?_) Iff.rfl)
  · simp [Relation.Comp, Core.Rel.graph, flip, Prog.ran]
  · generalize xs[t] = x; generalize ys[t+1] = u; generalize ys[t] = v
    rcases u with _ | ⟨b, bs⟩
    · simp [Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph, Core.Rel.diff_apply, hd, flip]
    · by_cases h1 : Q x b <;> by_cases h2 : Q b x <;>
        simp [h1, h2, Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph, Core.Rel.diff_apply, hd, flip] <;> aesop

theorem Prim.den_thinLRow_def {B : Obj} (Q : B ⟶ B) :
    Prim.den (rowOf "thinL") (.arr B) (.arr B) [⟨.prod B B, .prod B B, dom (π₁ ≫ Q ⊓ π₂)⟩] = thinL Q := by
  rw [thinL_eq_row]; simp only [rowDen]; rfl

/-- `merge Q` is the row `merge` given `Q` as its pair test `cor(Q)` (`mergeRow`). -/
theorem Prim.den_mergeRow_def {B : Obj} (Q : B ⟶ B) :
    Prim.den (rowOf "merge") (.prod (.arr B) (.arr B)) (.arr B) [⟨.prod B B, .prod B B, dom (π₁ ≫ Q ⊓ π₂)⟩] = merge Q := by
  rw [mergeRow]; simp only [rowDen]; rfl

/-- `inits ≜ Λ(prefix) elems`: the prefixes by increasing length are the one ascending list of them (`lamDen_inits`). -/
theorem Prim.den_initsRow_def {B : Obj} : Prim.den (rowOf "inits") (.arr B) (.arr (.arr B)) [] = (inits : B.L ⟶ B.L.L) := by
  simp only [rowDen]
  rw [inits, Λ, elems, Relation.comp_assoc, lamDen_elems]
  funext xs zss; apply propext
  rw [lamDen_inits xs (fun ys => ?_)]
  · simp [Core.Rel.graph, eq_comm]
  · simp [«prefix», cat_eq_append, Relation.Comp, flip, Prog.π₁, Core.Rel.graph, List.IsPrefix, eq_comm]

/-- `front Q ≜ Λ(∋ − ∋ (Q − Q°)) elems` is the row `front` given `Q` as its pair test (`frontDen_iff`). -/
theorem Prim.den_frontRow_def {B : Obj} (Q : B ⟶ B) :
    Prim.den frontRow (.arr B) (.arr B) [⟨.prod B B, .prod B B, dom (π₁ ≫ Q ⊓ π₂)⟩] = front Q := by
  simp only [rowDen]
  rw [front, Λ, elems, Relation.comp_assoc, lamDen_elems]
  funext xs ys; apply propext
  rw [frontDen_iff, lamDen_iff]
  refine and_congr_right fun _ => forall_congr' fun c => Iff.rfl.trans ?_
  simp [rel_den, rel_hom, Relation.Comp, flip, Core.Rel.graph]

/-- `iasc c ≜ asc(ran ⟨c, 𝟙⟩) π₂` is the row `iasc`: both number the pairs `(c i, i)` in `Obj.lt` (`iascDen`). -/
theorem Prim.den_iascRow_def {I A : Obj} (c : I ⟶ A) : Prim.den iascRow .long I [⟨I, A, c⟩] = iasc c := by
  have hp : inDom (ran ⟨c, 𝟙⟩ : A × I ⟶ A × I) = fun p => c p.2 p.1 := by
    funext p; apply propext
    simp [inDom, Prog.ran, Relation.Comp, Core.Rel.rpair, Prog.pair, flip]
  rw [Prim.den_iascRow]; funext j i; apply propext
  simp only [iasc, Row.asc, hp, iascDen, Relation.Comp, Prog.π₂, Core.Rel.graph]
  constructor
  · rintro ⟨v, h⟩; exact ⟨(v, i), h, rfl⟩
  · rintro ⟨⟨v, i'⟩, h, rfl⟩; exact ⟨v, h⟩

end Rel.Lang
