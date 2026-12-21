module

public import Rel.Lang.GenKFold
public meta import Lean

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The rows of `prims` a prelude definition's text names (`τ`, `cons`, `uncat`, `snoc`), each at its list object as
    `rowDens` gives it, for the theorems "the definition's `Tm.den` is the row's `rowDens` term" (B10b). A row's
    signature is restated once, by `rfl`, so a drift of `prims` from it fails here. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

open Lean Elab Term Meta in
/-- Extract the term from an instantiated prelude body for a denotation equation. The instance must reduce to
    `Except.ok`, so a change to the body or its objects is checked when the equation is elaborated. -/
elab "rel_body% " e:term : term => do
  let value ← elabTerm e none
  let value ← withTransparency .default (whnf value)
  let some (_, _, body) := value.app3? ``Except.ok
    | throwErrorAt e "expected a successfully instantiated Rel body, got {value}"
  return body

/-- The row of `prims` named `s`; a name no row has gives `default`, which no `rowDens` entry answers to, so a
    theorem about it fails to hold rather than holding of the wrong row. -/
def rowOf (s : String) : Prim := (prims.find? (·.sym == s)).getD default

theorem Prim.den_splitRow (first : Bool) {A : Obj} :
    Prim.den (rowOf (if first then "prefix" else "suffix")) A.arr A.arr [] = splitDen first A.El := by
  let r := rowOf (if first then "prefix" else "suffix")
  have hs : r.sig = ([], .list (.var {} "B"), .list (.var {} "B")) := by cases first <;> rfl
  have ho : r.objs A.arr A.arr [] = some [A] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  let c : RowCode := ⟨r.sym, fun σ => ((σ₁ σ).arr, (σ₁ σ).arr)⟩
  have hf : rowDens.find? (·.1.sym == r.sym) = some ⟨c, fun σ _ => splitDen first (σ₁ σ).El⟩ := by
    cases first <;> rfl
  change Prim.den r A.arr A.arr [] = _
  unfold Prim.den
  simp only [List.map_nil, hf, ho]
  exact dite_eq_left (show _ ∧ _ from ⟨rfl, rfl⟩)

private abbrev B1 : OExp := .var {} "B"

local macro "list_row_objs" : tactic =>
  `(tactic| simp [Prim.objs, Option.orElse, Prim.vars, OExp.vars, OExp.unify, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop, List.lookup, toListRow, toNonEmptyRow,
    alphaNonEmpty, alphaNonEmptyConv, bagifyRow])

theorem Prim.den_toListRow {B : Obj} : Prim.den toListRow B.L⁺ (.arr B) [] = toListDen := by
  have ho : toListRow.objs B.L⁺ (.arr B) [] = some [B] := by list_row_objs
  unfold Prim.den
  rw [show rowDens.find? (·.1.sym == toListRow.sym) = some ⟨RowCode.toList, fun _ _ => toListDen⟩ from rfl]
  simp only [List.map_nil, ho]; exact dif_pos ⟨rfl, rfl⟩

theorem Prim.den_bagifyRow {B : Obj} : Prim.den bagifyRow (.arr B) (.bag B) [] = bagifyDen := by
  have ho : bagifyRow.objs (.arr B) (.bag B) [] = some [B] := by list_row_objs
  unfold Prim.den
  rw [show rowDens.find? (·.1.sym == bagifyRow.sym) = some ⟨RowCode.bagify, fun _ _ => bagifyDen⟩ from rfl]
  simp only [List.map_nil, ho]; exact dif_pos ⟨rfl, rfl⟩

theorem Prim.den_toNonEmptyRow {B : Obj} : Prim.den toNonEmptyRow (.arr B) B.L⁺ [] = toListDen° := by
  have ho : toNonEmptyRow.objs (.arr B) B.L⁺ [] = some [B] := by list_row_objs
  unfold Prim.den
  rw [show rowDens.find? (·.1.sym == toNonEmptyRow.sym) = some ⟨RowCode.toNonEmpty, fun _ _ => toListDen°⟩ from rfl]
  simp only [List.map_nil, ho]; exact dif_pos ⟨rfl, rfl⟩

theorem Prim.den_alphaNonEmpty {B : Obj} :
    Prim.den alphaNonEmpty (.sum B (.prod B B.L⁺)) B.L⁺ [] = graph alphaNonEmptyEl := by
  have ho : alphaNonEmpty.objs (.sum B (.prod B B.L⁺)) B.L⁺ [] = some [B] := by list_row_objs
  unfold Prim.den
  rw [show rowDens.find? (·.1.sym == alphaNonEmpty.sym) =
    some ⟨RowCode.alphaNonEmpty, fun _ _ => graph alphaNonEmptyEl⟩ from rfl]
  simp only [List.map_nil, ho]; exact dif_pos ⟨rfl, rfl⟩

theorem Prim.den_alphaNonEmptyConv {B : Obj} :
    Prim.den alphaNonEmptyConv B.L⁺ (.sum B (.prod B B.L⁺)) [] = (graph alphaNonEmptyEl)° := by
  have ho : alphaNonEmptyConv.objs B.L⁺ (.sum B (.prod B B.L⁺)) [] = some [B] := by list_row_objs
  unfold Prim.den
  rw [show rowDens.find? (·.1.sym == alphaNonEmptyConv.sym) =
    some ⟨RowCode.alphaNonEmptyConv, fun _ _ => (graph alphaNonEmptyEl)°⟩ from rfl]
  simp only [List.map_nil, ho]; exact dif_pos ⟨rfl, rfl⟩

/-- A left fold whose step relation is the function `f` is `List.foldl f`. -/
theorem foldDen_foldl {E V : Obj} {TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)} {f : V.El → E.El → V.El}
    (hS : ∀ a x w, TS (a, x) w ↔ w = f a x) :
    ∀ (xs : List E.El) (v w : V.El), foldDen (fun _ b => b = v) TS xs w ↔ w = xs.foldl f v
  | [], v, w => foldDen_nil TS v w
  | x :: xs, v, w => by
    erw [foldDen_cons]; rw [List.foldl_cons, ← foldDen_foldl hS xs (f v x) w]
    constructor
    · rintro ⟨v₁, v', ⟨_, rfl⟩, hs, h⟩
      rw [(hS _ _ _).1 hs] at h; exact h
    · intro h; exact ⟨v, f v x, ⟨v, rfl⟩, (hS v x _).2 rfl, h⟩

/-- A right fold whose step relation is the function `f` on the values satisfying the invariant `I` (kept by `f`,
    true of the seed) is `List.foldr f`. -/
theorem foldrDen_foldr {E V : Obj} {TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)} {f : E.El → V.El → V.El}
    {I : V.El → Prop} (hS : ∀ x a, I a → ∀ w, TS (x, a) w ↔ w = f x a) (hI : ∀ x a, I a → I (f x a)) :
    ∀ (xs : List E.El) (v : V.El), I v → ∀ w, foldrDen (fun _ b => b = v) TS xs w ↔ w = xs.foldr f v := by
  suffices ∀ n (xs : List E.El), xs.length = n → ∀ v, I v → ∀ w,
      foldrDen (fun _ b => b = v) TS xs w ↔ w = xs.foldr f v from fun xs => this _ xs rfl
  intro n
  induction n with
  | zero =>
    intro xs h v _ w
    obtain rfl := List.length_eq_zero_iff.1 h
    simpa using foldrDen_nil TS v w
  | succ n ih =>
    intro xs h v hv w
    have hne : xs ≠ [] := by rintro rfl; simp at h
    obtain ⟨xs', x, rfl⟩ : ∃ xs' x, xs = xs' ++ [x] :=
      ⟨xs.dropLast, xs.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hl : xs'.length = n := by simpa using h
    erw [foldrDen_snoc]
    constructor
    · rintro ⟨v₀, v', ⟨_, rfl⟩, hs, h'⟩
      rw [(hS x _ hv v').1 hs] at h'
      simpa [List.foldr_append] using (ih xs' hl _ (hI x _ hv) w).1 h'
    · intro hw
      exact ⟨v, f x v, ⟨v, rfl⟩, (hS x v hv _).2 rfl, (ih xs' hl _ (hI x _ hv) w).2 (by simpa [List.foldr_append] using hw)⟩

theorem Prim.den_tau {B : Obj} : Prim.den (rowOf "τ") B (.arr B) [] = fun a Y => Y = [a] := by
  have hs : (rowOf "τ").sig = ([], .var {} "A", .list (.var {} "A")) := rfl
  have ho : (rowOf "τ").objs B (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "τ").sym) = some ⟨RowCode.tau, fun _ _ a Y => Y = [a]⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

theorem Prim.den_cons {B : Obj} :
    Prim.den (rowOf "cons") (.prod B (.arr B)) (.arr B) [] = fun p ys => ys = p.1 :: p.2 := by
  have hs : (rowOf "cons").sig = ([], .prod B1 (.list B1), .list B1) := rfl
  have ho : (rowOf "cons").objs (.prod B (.arr B)) (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "cons").sym) = some ⟨RowCode.cons, fun _ _ p ys => ys = p.1 :: p.2⟩ :=
    rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

theorem Prim.den_uncons {B : Obj} :
    Prim.den (rowOf "uncons") (.arr B) (.prod B (.arr B)) [] =
      flip (Core.Rel.graph fun p => p.1 :: p.2) := by
  have hs : (rowOf "uncons").sig = ([], .list B1, .prod B1 (.list B1)) := rfl
  have ho : (rowOf "uncons").objs (.arr B) (.prod B (.arr B)) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "uncons").sym) =
      some ⟨RowCode.uncons, fun _ _ => flip (Core.Rel.graph fun p => p.1 :: p.2)⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

theorem Prim.den_cat {B : Obj} :
    Prim.den (rowOf "cat") (.prod (.arr B) (.arr B)) (.arr B) [] = fun p zs => zs = p.1 ++ p.2 := by
  have hs : (rowOf "cat").sig = ([], .prod (.list (.var {} "B")) (.list (.var {} "B")), .list (.var {} "B")) := rfl
  have ho : (rowOf "cat").objs (.prod (.arr B) (.arr B)) (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "cat").sym) =
      some ⟨RowCode.cat, fun _ _ p zs => zs = p.1 ++ p.2⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

theorem Prim.den_zip {A B : Obj} :
    Prim.den (rowOf "zip") (.prod (.arr A) (.arr B)) (.arr (.prod A B)) [] =
      Core.Rel.graph fun p : List A.El × List B.El => p.1.zip p.2 := by
  have hs : (rowOf "zip").sig = ([], .prod (.list (.var {} "A")) (.list (.var {} "B")),
      .list (.prod (.var {} "A") (.var {} "B"))) := rfl
  have ho : (rowOf "zip").objs (.prod (.arr A) (.arr B)) (.arr (.prod A B)) [] = some [A, B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "zip").sym) =
      some ⟨RowCode.zip, fun _ _ => Core.Rel.graph fun p => p.1.zip p.2⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `F(T)` at `[A] ⟶ [B]`: `mapDen`. -/
@[rel_den] theorem Prim.den_mapRow {A B : Obj} (T : _root_.Rel (Obj.El A) (Obj.El B)) :
    Prim.den mapRow (.arr A) (.arr B) [⟨A, B, T⟩] = mapDen T := by
  have ho : ∀ ps, mapRow.objs (.arr A) (.arr B) ps = some [A, B] := by
    simp [Prim.objs, Option.orElse, mapRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == mapRow.sym) =
      some ⟨RowCode.map, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) mapDen⟩ := rfl
  unfold Prim.den; rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one, σ₁, σ₂, List.headD, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, dite_true, and_self]; erw [dif_pos ⟨rfl, rfl⟩]

theorem Prim.den_uncat {B : Obj} :
    Prim.den (rowOf "uncat") (.arr B) (.prod (.arr B) (.arr B)) [] = fun xs p => xs = p.1 ++ p.2 := by
  have hs : (rowOf "uncat").sig = ([], .list B1, .prod (.list B1) (.list B1)) := rfl
  have ho : (rowOf "uncat").objs (.arr B) (.prod (.arr B) (.arr B)) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "uncat").sym) =
      some ⟨RowCode.uncat, fun _ _ xs p => xs = p.1 ++ p.2⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

theorem Prim.den_snoc {B : Obj} :
    Prim.den (rowOf "snoc") (.prod (.arr B) B) (.arr B) [] = fun p ys => ys = p.1 ++ [p.2] := by
  have hs : (rowOf "snoc").sig = ([], .prod (.list B1) B1, .list B1) := rfl
  have ho : (rowOf "snoc").objs (.prod (.arr B) B) (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "snoc").sym) =
      some ⟨RowCode.snoc, fun _ _ p ys => ys = p.1 ++ [p.2]⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

theorem Prim.den_unsnoc {B : Obj} :
    Prim.den (rowOf "unsnoc") (.arr B) (.prod (.arr B) B) [] =
      flip (Core.Rel.graph fun p => p.1 ++ [p.2]) := by
  have hs : (rowOf "unsnoc").sig = ([], .list B1, .prod (.list B1) B1) := rfl
  have ho : (rowOf "unsnoc").objs (.arr B) (.prod (.arr B) B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "unsnoc").sym) =
      some ⟨RowCode.unsnoc, fun _ _ => flip (Core.Rel.graph fun p => p.1 ++ [p.2])⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- `setify = Λ(∋)`: a list to the set of its members. -/
theorem Prim.den_setify {B : Obj} : Prim.den setifyRow (.arr B) (.set B) [] = lamDen memDen ≫ elemsDen° := by
  have ho : setifyRow.objs (.arr B) (.set B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, setifyRow, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == setifyRow.sym) =
      some ⟨RowCode.setify, fun σ _ => lamDen (memDen (A := σ₁ σ)) ≫ elemsDen°⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]; rfl

end Rel.Lang
