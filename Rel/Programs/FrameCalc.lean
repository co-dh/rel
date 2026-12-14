import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.RelCompile

rel_module

/-! # The dataframe library, part 1 (`doc/dataframe-design.zh.typ` §2, §3.1), as Lean declarations -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.FrameCalc

variable {A B C D N : Obj}

def agg (R : A ⟶ N) (f : N.L ⟶ D) : A ⟶ D := ((Row.dom R ≫ Λ R) ≫ Row.elems) ≫ f
def summarize (f : N.L ⟶ D) (x : N ⟶ B) : Obj.one ⟶ D := agg (Row.dom x ≫ (⊤ : N ⟶ Obj.one))° f
def count (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long := summarize (length U) x
def over (a : B ⟶ C) (f : N.L ⟶ D) (x : N ⟶ B) : N ⟶ B × D := pair x ((x ≫ a) ≫ agg (x ≫ a)° f)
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

def x : Obj.long ⟶ Obj.long := {(0, 5), (1, 3), (2, 5), (3, 1)}
def c : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) x
def t2 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} x
def tm1 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) {((), -1)} x
def d1 : Obj.long ⟶ Obj.long := Drop (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} x

#rel_compile prog

#eval (prog.x.map Tab.toList, prog.c.map Tab.toList, prog.t2.map Tab.toList, prog.tm1.map Tab.toList, prog.d1.map Tab.toList)

end Rel.Programs.FrameCalc
