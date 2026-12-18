import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.RelCompile

rel_module

/-! # The dataframe library, part 1 (`doc/dataframe-design.zh.typ` §2, §3.1), as Lean declarations

The rows of `Rel.Programs.frame` (`agg` … `matchAll`), ported; `pos` (the identity cast) has no Lean reading apart
from `𝟙`. `splitOn`'s `take(-1) at(0)` and `drop(-1)` are the prelude's `last` and `snoc° ≫ π₁`. What stays in
`Rel.Programs.frame`:
- the old `rel_program frame` and `frameLean` with their `eq_rel` theorems: Bench/CmpMeet, Bench/Tick and the tests
  TestCmpMeet TestDateLit TestGenericN TestIO TestPivotDisk TestNullMaxMin TestGenericNum TestFrame* import them.

`#rel_compile` proves no `.den` for (the warnings below), by cause:
- the prelude's `asc` (`(· > ·)` against `ordRelDen true`): `filterBy` `filterJust` `filterNothing` `nulls`;
- `«at»` (`atOn` under `rpair`): `firstOrNothing`, and with `length` (`List.length`) `rows` `Take` `Drop` `RTake` `RDrop`
  `range`;
- the fold `⦇q, T⦈` (`graph`, `Prod.fst`, `Prod.snd`): `match`.

A frame's positions are an object `P` with a `0` (`[OfNat P.El 0]`, as `asc` and `length` take it): `Obj.long`, or a
declared object with a universe (`TestFrameScale`'s `M`), which bounds what `⊤` and `<` read. Counts are at `P`;
`take`'s `n` and the value tests `below` … `atLeast` stay at `Obj.long`.

The fixtures are `FrameCalcTest`: one `#rel_compile` of the library and its fixtures runs past a declaration's
heartbeats at the command. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.FrameCalc

variable {A B C D E N S P : Obj} [OfNat P.El 0]

def agg (R : A ⟶ N) (f : N.L ⟶ D) : A ⟶ D := Row.dom R ≫ Λ R ≫ Row.elems ≫ f
def summarize (f : N.L ⟶ D) (x : N ⟶ B) : Obj.one ⟶ D := agg (Row.dom x ≫ (⊤ : N ⟶ Obj.one))° f
def count (U : P ⟶ P) (x : P ⟶ B) : Obj.one ⟶ P := summarize (length U) x
/-- The row count and the total of the column `c` (q's `(count x; sum x c)`). -/
def countSum (U : P ⟶ P) (c : B ⟶ Obj.long) (x : P ⟶ B) : Obj.one ⟶ P × Obj.long :=
  pair (count U x) (summarize (L (x ≫ c) ≫ sum) x)
def over (a : B ⟶ C) (f : N.L ⟶ D) (x : N ⟶ B) : N ⟶ B × D := pair x (x ≫ a ≫ agg (x ≫ a)° f)
-- `count − n`: the first position of the last `n` rows
def cut (U : P ⟶ P) (n : Obj.one ⟶ P) (x : P ⟶ B) : Obj.one ⟶ P :=
  pair (count U x) n ≫ minus
/-- A list word `w` on positions as a frame verb: `w` of `x`'s ascending positions is a run of them (`take` … keep
    one), so its rows are those below its length, moved up by its first; no `asc`, no membership test per row. -/
def rows (U : P ⟶ P) (w : P.L ⟶ P.L) (x : P ⟶ B) : P ⟶ B :=
  Row.dom x ≫ Row.dom («<» U ≫ (summarize (w ≫ length U) x)°) ≫
    pair 𝟙 ((⊤ : P ⟶ Obj.one) ≫ summarize (w ≫ «at» 0) x) ≫ plus ≫ x
-- q's `n#x`, `n_x`, `(−n)#x`, `(−n)_x` (owner M): no frame when `n` exceeds the count
def Take (U : P ⟶ P) (n : Obj.one ⟶ Obj.long) (x : P ⟶ B) : P ⟶ B := rows U (take n) x
def Drop (U : P ⟶ P) (n : Obj.one ⟶ Obj.long) (x : P ⟶ B) : P ⟶ B := rows U (drop n) x
def RTake (U : P ⟶ P) (n : Obj.one ⟶ Obj.long) (x : P ⟶ B) : P ⟶ B := rows U (rtake n) x
def RDrop (U : P ⟶ P) (n : Obj.one ⟶ Obj.long) (x : P ⟶ B) : P ⟶ B := rows U (rdrop n) x

def range (U : P ⟶ P) (a b : Obj.one ⟶ Obj.long) (x : P ⟶ B) : P ⟶ B :=
  Take U (pair b a ≫ minus) (Drop U a x)
def filterBy (U : P ⟶ P) (p : B ⟶ B) (x : P ⟶ B) : P ⟶ B := Row.dom x ≫ asc U (pull x p) ≫ x
/-- The values below, at most, above or at least the one value `k` of `{(k, ∗)}`, as tests (q's `x < k` … `x >= k`). -/
def below (k : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long := Row.dom («<» (𝟙 : Obj.long ⟶ Obj.long) ≫ k)
def atMost (k : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long :=
  Row.dom ((«<» (𝟙 : Obj.long ⟶ Obj.long) ⊔ (𝟙 : Obj.long ⟶ Obj.long)) ≫ k)
def above (k : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long := Row.dom ((«<» (𝟙 : Obj.long ⟶ Obj.long))° ≫ k)
def atLeast (k : Obj.long ⟶ Obj.one) : Obj.long ⟶ Obj.long :=
  Row.dom (((«<» (𝟙 : Obj.long ⟶ Obj.long))° ⊔ (𝟙 : Obj.long ⟶ Obj.long)) ≫ k)
def win (U : P ⟶ P) (w : Obj.one ⟶ P) (x : P ⟶ B) : P ⟶ P :=
  (Row.dom x ≫ pair 𝟙 ((⊤ : P ⟶ Obj.one) ≫ (Row.dom x ≫ «<» U ≫ w°)°) ≫ plus ≫ Row.dom x)°
def rolling (U : P ⟶ P) (w : Obj.one ⟶ P) (f : P.L ⟶ D) (x : P ⟶ B) : P ⟶ D :=
  agg (win U w x) f
def cumAgg (U : P ⟶ P) (f : P.L ⟶ D) (x : P ⟶ B) : P ⟶ D :=
  agg (Row.dom x ≫ (leq U)° ≫ Row.dom x) f
def sumsBy (g : P ⟶ B) (c : P ⟶ C) : P ⟶ C := pair g 𝟙 ≫ Row.sums ((pair g 𝟙)° ≫ c)
-- the one group's key is a constant at `long`: nothing else fixes its object
def cumSum (c : P ⟶ P) : P ⟶ P := sumsBy (Row.dom c ≫ (⊤ : P ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) c
def counts (S : P ⟶ P) (D : A ⟶ A) (R : A ⟶ P) : A ⟶ P :=
  agg R (length S) ⊔ (D - Row.dom R) ≫ (⊤ : A ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ P)
def tot (R : A ⟶ B) : A ⟶ Obj.one + B := R ≫ inr ⊔ (𝟙 - Row.dom R) ≫ (⊤ : A ⟶ Obj.one) ≫ inl
def filterJust (U : P ⟶ P) (c : B ⟶ Obj.one + C) (x : P ⟶ B) : P ⟶ B :=
  filterBy U (Row.dom (c ≫ inr°)) x
def filterNothing (U : P ⟶ P) (c : B ⟶ Obj.one + C) (x : P ⟶ B) : P ⟶ B :=
  filterBy U (Row.dom (c ≫ inl°)) x
def shift (n : Obj.one ⟶ P) (x : P ⟶ B) : P ⟶ Obj.one + B :=
  Row.dom x ≫ tot (pair 𝟙 ((⊤ : P ⟶ Obj.one) ≫ n) ≫ minus ≫ x)
def diff (n : Obj.one ⟶ P) (x : P ⟶ Obj.long) : P ⟶ Obj.one + Obj.long :=
  Row.dom x ≫ tot (pair x (pair 𝟙 ((⊤ : P ⟶ Obj.one) ≫ n) ≫ minus ≫ x) ≫ minus)
def next (n : Obj.one ⟶ P) (x : P ⟶ B) : P ⟶ Obj.one + B :=
  Row.dom x ≫ tot (pair 𝟙 ((⊤ : P ⟶ Obj.one) ≫ n) ≫ plus ≫ x)

def firstOrNothing (x : P ⟶ B) : Obj.one ⟶ Obj.one + B := tot (summarize («at» 0) x ≫ x)
def lastOrNothing (U : P ⟶ P) (x : P ⟶ B) : Obj.one ⟶ Obj.one + B := tot (summarize last x ≫ x)
def nulls (U : P ⟶ P) (c : B ⟶ Obj.one + C) (x : P ⟶ B) : Obj.one ⟶ P :=
  count U (filterNothing U c x)
def fills (S : P ⟶ P) (c : P ⟶ Obj.one + C) : P ⟶ Obj.one + C :=
  let r := cumSum (counts S (Row.dom c) (Row.dom (c ≫ inr°)))
  let p := r ≫ (Row.dom (c ≫ inr°) ≫ r)°
  (p ⊔ (Row.dom c - Row.dom p)) ≫ c
def hstack (U : P ⟶ P) (x : P ⟶ B) (y : P ⟶ D) : P ⟶ B × D :=
  Row.dom (pair x y ≫ (⊤ : B × D ⟶ Obj.one) ≫ count U x ≫ (count U y)°) ≫ pair x y
def applyWhere (p e : B ⟶ B) : B ⟶ B := p ≫ e ⊔ (𝟙 - p)
def lift (f : C ⟶ D) (c : B ⟶ C) : B ⟶ D := c ≫ f
def lift2 (f : C × D ⟶ E) (a : B ⟶ C) (b : B ⟶ D) : B ⟶ E := pair a b ≫ f
def apply (f : C ⟶ E) (a : B ⟶ C) (b : B ⟶ D) (x : N ⟶ B) : N ⟶ E × D := x ≫ pair (lift f a) b
def bind (f : C ⟶ Obj.one + D) (c : B ⟶ Obj.one + C) : B ⟶ Obj.one + D := c ≫ [inl, f]
def nullLift (f : C ⟶ D) (c : B ⟶ Obj.one + C) : B ⟶ Obj.one + D := bind (f ≫ inr) c
def nullLift2 (f : C × D ⟶ E) (a : B ⟶ Obj.one + C) (b : B ⟶ Obj.one + D) : B ⟶ Obj.one + E :=
  lift2 f (a ≫ inr°) (b ≫ inr°) ≫ inr ⊔
    (Row.dom (pair a b) - Row.dom (pair (a ≫ inr°) (b ≫ inr°))) ≫ (⊤ : B ⟶ Obj.one) ≫ inl
def «match» (T : S × B ⟶ S) (q : Obj.one ⟶ S) (F : S ⟶ S) : B.L ⟶ B.L := Row.dom (⦇q, T⦈ ≫ F)
/-- Each list one of whose contiguous pieces (`suffix ≫ «prefix»`) is in the coreflexive `s`. -/
def contains (s : A.L ⟶ A.L) : A.L ⟶ A.L := Row.dom (suffix ≫ «prefix» ≫ s)
/-- q's `vs` at the separator `s` (a coreflexive, as `contains` takes it): a left fold appends each element to the last
    piece (`a`) and cuts that piece where it ends in `s` (`e`); a fold, not the matches, because q keeps the leftmost
    non-overlapping ones, which only a left-to-right scan picks. The seed `[[]]` keeps the pieces non-empty. -/
def splitOn (s : A.L ⟶ A.L) : A.L ⟶ A.L.L :=
  let a : A.L.L × A ⟶ A.L.L × A.L := pair (π₁ ≫ snoc° ≫ π₁) (pair (π₁ ≫ last) π₂ ≫ snoc)
  let e : A.L.L × A.L ⟶ A.L.L := (𝟙 × (cat° ≫ (𝟙 × s))) ≫ pair (pair π₁ (π₂ ≫ π₁) ≫ snoc) nil ≫ snoc
  ⦇(nil : Obj.one ⟶ A.L) ≫ τ ≫ elems, a ≫ (e ⊔ (𝟙 - Row.dom e) ≫ snoc)⦈
/-- Each cell to each of its contiguous pieces (`suffix ≫ «prefix»`, as `contains` forms them) that `match` accepts. -/
def matchAll (T : S × B ⟶ S) (q : Obj.one ⟶ S) (F : S ⟶ S) : B.L ⟶ B.L := suffix ≫ «prefix» ≫ «match» T q F


#rel_compile prog

end Rel.Programs.FrameCalc
