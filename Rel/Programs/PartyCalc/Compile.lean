module 
public import Rel.Programs.PartyCalc
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.PartyCalc public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.companyParty
open Rel Rel.Prog Rel.Prelude

-- the den simp set closes neither the sums, the flattens nor est these rows unfold to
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
