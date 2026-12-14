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

def x : Obj.long ⟶ Obj.long := {(0, 5), (1, 3), (2, 5), (3, 1)}
def c : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) x
def t2 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} x
def tm1 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) {((), -1)} x
def d1 : Obj.long ⟶ Obj.long := Drop (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} x

def rg : Obj.long ⟶ Obj.long := range (𝟙 : Obj.long ⟶ Obj.long) {((), 1)} {((), 3)} x
def fb : Obj.long ⟶ Obj.long := filterBy (𝟙 : Obj.long ⟶ Obj.long) ({(5, 5)} : Obj.long ⟶ Obj.long) x
def rl : Obj.long ⟶ Obj.long := rolling (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} Rel.Prelude.sum x
def cs : Obj.long ⟶ Obj.long := cumSum x
def sh : Obj.long ⟶ Obj.one + Obj.long := shift {((), 1)} x
def df : Obj.long ⟶ Obj.one + Obj.long := diff {((), 1)} x
def nx : Obj.long ⟶ Obj.one + Obj.long := next {((), 1)} x


#rel_compile prog

#eval (prog.x.map Tab.toList, prog.c.map Tab.toList, prog.t2.map Tab.toList, prog.tm1.map Tab.toList, prog.d1.map Tab.toList)
#eval (prog.rg.map Tab.toList, prog.fb.map Tab.toList, prog.rl.map Tab.toList, prog.cs.map Tab.toList)
#eval (prog.sh.map Tab.toList, prog.df.map Tab.toList, prog.nx.map Tab.toList)

end Rel.Programs.FrameCalc
