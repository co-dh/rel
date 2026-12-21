module 
public import Rel.Programs.FrameJoinCalc
public import Rel.Programs.FrameGroupCalc.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameGroupCalc.Compile @[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc
namespace Rel.Programs.FrameJoinCalc
variable {B D H K P T W : Obj} [OfNat P.El 0]

/--
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.semiJoin.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.semiJoin`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.antiJoin.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.antiJoin`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.joinOn.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.joinOn`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.innerJoin.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.innerJoin`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.crossJoin.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.crossJoin`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.append.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.append`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.aj.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.aj`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.unionRows.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.unionRows`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.intersect.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.intersect`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.difference.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.difference`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.symmetricDifference.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.symmetricDifference`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.pivotLong.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.pivotLong`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.melt.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.melt`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.pivotOn.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.pivotOn`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameJoinCalc.pivotWide.den`: #rel_compile reify: `Rel.Programs.FrameJoinCalc.pivotWide`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.FrameJoinCalc


end Rel.Programs.FrameJoinCalc
