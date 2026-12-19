import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean.Compile

rel_module

/-! # Planning a company party

B&dM §7.3 (diag/aop/07-optimisation.typ, "Planning a company party"): a party is a set of employees with none beside
his boss; `party = fold choose` and `best` picks one of greatest total rating. The efficient version carries the cost
as the relation `c` and recovers the guests with `win` and `guests`. Design: doc/finished/rel-party-design.md.

The employees `E` and the ratings `N` are `long` cut to their universes `E.U`, `N.U`: every fold runs on `E.U`, every
sum, `+`, `max` and `≤` at `N` is cut by `N.U`, as the text front end cut each one by `obj N = 0…40`. -/

namespace Rel.Programs.companyParty
open Rel Rel.Prog Rel.Prelude

/-- The employees a…m (no j), coded 0…11: one forest: a…f under a, a chain g h i, a tie k l, one employee m. -/
abbrev E : Obj := Obj.long
def E.U : E ⟶ E := range 0 11
/-- Ratings and their totals, non-negative. -/
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40

/-- b, c under a; d, e under b; f under c; h under g, i under h; l under k. -/
def boss : E ⟶ E := {(1,0),(2,0),(3,1),(4,1),(5,2),(7,6),(8,7),(10,9)}
def rating : E ⟶ N := {(0,3),(1,7),(2,2),(3,5),(4,1),(5,8),(6,4),(7,5),(8,4),(9,2),(10,2),(11,0)}

/-- `e` and everyone below `e`. -/
def under (B : E ⟶ E) : E ⟶ E := star B°
def kids (B : E ⟶ E) : E ⟶ E.L := Λ B° ≫ elems
/-- A party's total rating, in `N`. -/
def cost (r : E ⟶ N) : E.L ⟶ N := L r ≫ L N.U ≫ sum ≫ N.U
def R (r : E ⟶ N) : E.L ⟶ E.L := cost r ≫ leq N.U ≫ (cost r)°

/-! The book's fold (p. 177): unfold by `⟨𝟙, kids⟩`, fold by `S`, the tree never built. -/

def choose : E.L × E.L ⟶ E.L := π₁ ⊔ π₂
def incl : E × (E.L × E.L).L ⟶ E.L := (𝟙 × (L π₂ ≫ concat)) ≫ cons
def exclude : E × (E.L × E.L).L ⟶ E.L := π₂ ≫ L choose ≫ concat
def S : E × (E.L × E.L).L ⟶ E.L × E.L := ⟨incl, exclude⟩
def fold (B : E ⟶ E) : E ⟶ E.L × E.L := Core.Rel.mu fun X => E.U ≫ ⟨𝟙, kids B⟩ ≫ (𝟙 × L X) ≫ S
def party (B : E ⟶ E) : E ⟶ E.L := fold B ≫ choose
def best (B : E ⟶ E) (r : E ⟶ N) : E ⟶ E.L := Λ (party B) ≫ est (R r)°

/-! The greedy form (p. 178): exclude keeps only the best party of each child. -/

def exclude₁ (r : E ⟶ N) : E × (E.L × E.L).L ⟶ E.L := π₂ ≫ L (Λ choose ≫ est (R r)°) ≫ concat
def gfold (B : E ⟶ E) (r : E ⟶ N) : E ⟶ E.L × E.L :=
  Core.Rel.mu fun X => E.U ≫ ⟨𝟙, kids B⟩ ≫ (𝟙 × L X) ≫ ⟨incl, exclude₁ r⟩

/-! The efficient form: `c` is (cost with `e`, cost without `e`), `win` the employees whose best party holds them, ties
    to include, and `guests` the party as a relation into `E`. -/

def tally (r : E ⟶ N) : E × (N × N).L ⟶ N × N :=
  ⟨⟨π₁ ≫ r, π₂ ≫ L π₂ ≫ L N.U ≫ sum ≫ N.U⟩ ≫ (N.U × N.U) ≫ plus ≫ N.U,
    π₂ ≫ L ((N.U × N.U) ≫ Row.max ≫ N.U) ≫ L N.U ≫ sum ≫ N.U⟩
def c (B : E ⟶ E) (r : E ⟶ N) : E ⟶ N × N := Core.Rel.mu fun X => E.U ≫ ⟨𝟙, kids B⟩ ≫ (𝟙 × L X) ≫ tally r
def win (B : E ⟶ E) (r : E ⟶ N) : E ⟶ E := dom ((c B r ≫ π₁ ≫ (leq N.U)°) ⊓ (c B r ≫ π₂))
/-- `μX : win (𝟙 ∪ boss° boss° X) ∪ ((𝟙 − win) boss° X)`. -/
def guests (B : E ⟶ E) (r : E ⟶ N) : E ⟶ E := star (win B r ≫ B° ≫ B° ⊔ (𝟙 - win B r) ≫ B°) ≫ win B r

/-! The checks at the sample, each a relation that is empty when it holds. -/

/-- `party(boss) setify = Λ(under(boss)) elems subseq (𝟙 − dom(∋ ∩ (∋ boss))) setify`: the sets with no employee
    beside his boss. -/
def partySetL : E ⟶ E.P := E.U ≫ party boss ≫ setify
def partySetR : E ⟶ E.P := E.U ≫ Λ (under boss) ≫ elems ≫ subseq ≫ (𝟙 - dom (∋ ⊓ ∋ ≫ boss)) ≫ setify
/-- The premises of `partySet` at the sample: each employee has at most one boss, and a party. -/
def bossSimple : E ⟶ E := boss° ≫ boss - 𝟙
def partyDom : E ⟶ E := E.U - dom (party boss)
def gfoldBest : E ⟶ E.L := gfold boss rating ≫ Λ choose ≫ est (R rating)° - best boss rating
def guestsBest : E ⟶ E.L := Λ (guests boss rating) ≫ elems - best boss rating
def cMaxL : E ⟶ N := c boss rating ≫ (N.U × N.U) ≫ Row.max ≫ N.U
def cMaxR : E ⟶ N := best boss rating ≫ cost rating
/-- The premises of `cMax` at the sample: rating simple, boss inside `E`, parties a list, every party a cost. -/
def ratingSimple : N ⟶ N := rating° ≫ rating - 𝟙
def bossIn : E ⟶ E := boss - E.U ≫ boss
def partyLam : E ⟶ E := E.U - dom (Λ (party boss))
def partyCost : E ⟶ E.L := E.U ≫ party boss - party boss ≫ dom (cost rating)
/-- Law 53 compared as sets (the list orders differ). -/
def guestsSet : E ⟶ E.P := Λ (guests boss rating) - best boss rating ≫ setify
def root : E ⟶ E := {(0,0)}
def rootBest : E ⟶ E.L := root ≫ best boss rating
def rootCost : E ⟶ N := root ≫ c boss rating ≫ (N.U × N.U) ≫ Row.max ≫ N.U

-- the den simp set closes neither the sums, the flattens nor est these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.companyParty.cost.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.R.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.incl.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.exclude.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.S.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.fold.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.party.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.best.den`: simp leaves the run term's side with [List.flatten, Rel.Lang.estDen, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.exclude₁.den`: simp leaves the run term's side with [Rel.Lang.estDen, Rel.Lang.sumAt, List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.gfold.den`: simp leaves the run term's side with [List.flatten, Rel.Lang.estDen, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.tally.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Obj.prod, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.companyParty.c.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Obj.prod, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.companyParty.win.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Obj.prod, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.companyParty.guests.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Obj.prod, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Programs.companyParty.partySetL.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.partySetR.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.companyParty.partyDom.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.gfoldBest.den`: simp leaves the run term's side with [List.flatten, Rel.Lang.estDen, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.guestsBest.den`: simp leaves the run term's side with [Rel.Lang.sumAt, List.flatten, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.companyParty.cMaxL.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Obj.prod, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.companyParty.cMaxR.den`: simp leaves the run term's side with [List.flatten, Rel.Lang.estDen, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.partyLam.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Programs.companyParty.partyCost.den`: simp leaves the run term's side with [List.flatten, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.guestsSet.den`: simp leaves the run term's side with [Rel.Obj.set, Rel.Lang.sumAt, List.flatten, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.companyParty.rootBest.den`: simp leaves the run term's side with [List.flatten, Rel.Lang.estDen, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.companyParty.rootCost.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Obj.prod, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra] -/
#guard_msgs in
#rel_compile prog

#guard (prog.partySetL.map Tab.toList).toOption.isSome && prog.partySetL.map Tab.toList == prog.partySetR.map Tab.toList
#guard (prog.bossSimple.map Tab.toList).toOption == some []
#guard (prog.partyDom.map Tab.toList).toOption == some []
#guard (prog.gfoldBest.map Tab.toList).toOption == some []
#guard (prog.guestsBest.map Tab.toList).toOption == some []
#guard (prog.cMaxL.map Tab.toList).toOption.isSome && prog.cMaxL.map Tab.toList == prog.cMaxR.map Tab.toList
#guard (prog.ratingSimple.map Tab.toList).toOption == some []
#guard (prog.bossIn.map Tab.toList).toOption == some []
#guard (prog.partyLam.map Tab.toList).toOption == some []
#guard (prog.partyCost.map Tab.toList).toOption == some []
#guard (prog.guestsSet.map Tab.toList).toOption == some []
#guard (prog.rootBest.map Tab.toList).toOption == some [(0, [0, 3, 4, 5])]
#guard (prog.rootCost.map Tab.toList).toOption == some [(0, 17)]

end Rel.Programs.companyParty
