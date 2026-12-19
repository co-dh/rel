module public import Rel.Lang.RelCompile
public import Rel.Programs.PartyCalc
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.PartyCalc public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.companyParty
open Rel Rel.Prog Rel.Prelude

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
#rel_compile prog from Rel.Programs.PartyCalc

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
