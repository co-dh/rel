import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.RelCompile

rel_module

/-! # The dataframe library, part 1 (`doc/dataframe-design.zh.typ` §2, §3.1), as Lean declarations

The rows of `Rel.Programs.frame` (`agg` … `match`), ported. What stays in `Rel.Programs.frame`:
- `contains` `splitOn` `matchAll`: they call the prelude's `cat` `snoc` `prefix` `suffix`, which `#rel_compile prelude`
  leaves out; `pos` (the identity cast) has no Lean reading apart from `𝟙`.
- the old `rel_program frame` and `frameLean` with their `eq_rel` theorems: Bench/CmpMeet, Bench/Tick and the tests
  TestCmpMeet TestDateLit TestGenericN TestIO TestPivotDisk TestNullMaxMin TestGenericNum TestFrame* import them.

`#rel_compile` proves no `.den` for (the warnings below), by cause:
- the prelude's `asc` (`(· > ·)` against `ordRelDen true`): `Take` `range` `filterBy` `filterJust` `filterNothing` `nulls`;
- `«at»` (`atOn` under `rpair`): `firstOrNothing`;
- the fold `⦇q, T⦈` (`graph`, `Prod.fst`, `Prod.snd`): `match`.

The fixtures are `FrameCalcTest`: one `#rel_compile` of the library and its fixtures runs past a declaration's
heartbeats at the command. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.FrameCalc

variable {A B C D E N S : Obj}

def agg (R : A ⟶ N) (f : N.L ⟶ D) : A ⟶ D := Row.dom R ≫ Λ R ≫ Row.elems ≫ f
def summarize (f : N.L ⟶ D) (x : N ⟶ B) : Obj.one ⟶ D := agg (Row.dom x ≫ (⊤ : N ⟶ Obj.one))° f
def count (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long := summarize (length U) x
def over (a : B ⟶ C) (f : N.L ⟶ D) (x : N ⟶ B) : N ⟶ B × D := pair x (x ≫ a ≫ agg (x ≫ a)° f)
def cut (U : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long :=
  pair (count U x) n ≫ plus
def Take (U : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Row.dom (Row.dom x ≫ (⊤ : Obj.long ⟶ Obj.one) ≫ Row.dom (n ≫ (leq (𝟙 : Obj.long ⟶ Obj.long))° ≫ ({((), 0)} : Obj.one ⟶ Obj.long)°)) ≫
      Row.dom («<» U ≫ n°) ≫ x ⊔
    Row.dom (Row.dom x ≫ (⊤ : Obj.long ⟶ Obj.one) ≫ Row.dom (n ≫ «<» (𝟙 : Obj.long ⟶ Obj.long) ≫ ({((), 0)} : Obj.one ⟶ Obj.long)°)) ≫
      Row.dom x ≫ asc U (Row.dom (Row.dom x ≫ Row.dom ((leq (𝟙 : Obj.long ⟶ Obj.long))° ≫ (cut U n x)°))) ≫ x
def Drop (U : Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Row.dom (Row.dom x ≫ (⊤ : Obj.long ⟶ Obj.one) ≫ Row.dom (n ≫ (leq (𝟙 : Obj.long ⟶ Obj.long))° ≫ ({((), 0)} : Obj.one ⟶ Obj.long)°)) ≫
      (Row.dom x ≫ Row.dom ((leq U)° ≫ n°) ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ n) ≫ minus)° ≫ x ⊔
    Row.dom (Row.dom x ≫ (⊤ : Obj.long ⟶ Obj.one) ≫ Row.dom (n ≫ «<» (𝟙 : Obj.long ⟶ Obj.long) ≫ ({((), 0)} : Obj.one ⟶ Obj.long)°)) ≫
      Row.dom (Row.dom x ≫ Row.dom («<» (𝟙 : Obj.long ⟶ Obj.long) ≫ (cut U n x)°)) ≫ x

def range (U : Obj.long ⟶ Obj.long) (a b : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  Take U (pair b a ≫ minus) (Drop U a x)
def filterBy (U : Obj.long ⟶ Obj.long) (p : B ⟶ B) (x : Obj.long ⟶ B) : Obj.long ⟶ B := Row.dom x ≫ asc U (pull x p) ≫ x
def win (U : Obj.long ⟶ Obj.long) (w : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ Obj.long :=
  (Row.dom x ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ (Row.dom x ≫ «<» U ≫ w°)°) ≫ plus ≫ Row.dom x)°
def rolling (U : Obj.long ⟶ Obj.long) (w : Obj.one ⟶ Obj.long) (f : Obj.long.L ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ D :=
  agg (win U w x) f
def cumAgg (U : Obj.long ⟶ Obj.long) (f : Obj.long.L ⟶ D) (x : Obj.long ⟶ B) : Obj.long ⟶ D :=
  agg (Row.dom x ≫ (leq U)° ≫ Row.dom x) f
def sumsBy (g : Obj.long ⟶ B) (c : Obj.long ⟶ C) : Obj.long ⟶ C := pair g 𝟙 ≫ Row.sums ((pair g 𝟙)° ≫ c)
def cumSum (c : Obj.long ⟶ Obj.long) : Obj.long ⟶ Obj.long := sumsBy (Row.dom c ≫ (⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) c
def counts (S : Obj.long ⟶ Obj.long) (D : A ⟶ A) (R : A ⟶ Obj.long) : A ⟶ Obj.long :=
  agg R (length S) ⊔ (D - Row.dom R) ≫ (⊤ : A ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ Obj.long)
def tot (R : A ⟶ B) : A ⟶ Obj.one + B := R ≫ inr ⊔ (𝟙 - Row.dom R) ≫ (⊤ : A ⟶ Obj.one) ≫ inl
def filterJust (U : Obj.long ⟶ Obj.long) (c : B ⟶ Obj.one + C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  filterBy U (Row.dom (c ≫ inr°)) x
def filterNothing (U : Obj.long ⟶ Obj.long) (c : B ⟶ Obj.one + C) (x : Obj.long ⟶ B) : Obj.long ⟶ B :=
  filterBy U (Row.dom (c ≫ inl°)) x
def shift (n : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ Obj.one + B :=
  Row.dom x ≫ tot (pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ n) ≫ minus ≫ x)
def diff (n : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ Obj.long) : Obj.long ⟶ Obj.one + Obj.long :=
  Row.dom x ≫ tot (pair x (pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ n) ≫ minus ≫ x) ≫ minus)
def next (n : Obj.one ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.long ⟶ Obj.one + B :=
  Row.dom x ≫ tot (pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ n) ≫ plus ≫ x)

def firstOrNothing (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.one + B := tot (summarize («at» 0) x ≫ x)
def lastOrNothing (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.one + B := tot (cut U {((), -1)} x ≫ x)
def nulls (U : Obj.long ⟶ Obj.long) (c : B ⟶ Obj.one + C) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long :=
  count U (filterNothing U c x)
def fills (S : Obj.long ⟶ Obj.long) (c : Obj.long ⟶ Obj.one + C) : Obj.long ⟶ Obj.one + C :=
  let r := cumSum (counts S (Row.dom c) (Row.dom (c ≫ inr°)))
  let p := r ≫ (Row.dom (c ≫ inr°) ≫ r)°
  (p ⊔ (Row.dom c - Row.dom p)) ≫ c
def hstack (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) (y : Obj.long ⟶ D) : Obj.long ⟶ B × D :=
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


#rel_compile prog

end Rel.Programs.FrameCalc
