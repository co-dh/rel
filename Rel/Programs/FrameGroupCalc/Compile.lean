module 
public import Rel.Programs.FrameGroupCalc
public import Rel.Programs.FrameCalc.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.FrameGroupCalc public meta import Rel.Programs.FrameCalc.Compile @[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc
namespace Rel.Programs.FrameGroupCalc
variable {A B C D P : Obj} [OfNat P.El 0]

/--
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.firstOcc.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.firstOcc`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.group.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.group`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.distinct.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.distinct`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.groups.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.groups`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.aggregateCol.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.aggregateCol`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.aggregate.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.aggregate`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.collect.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.collect`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.valueCounts.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.valueCounts`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.countDistinct.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.countDistinct`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.lastOcc.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.lastOcc`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.idesc.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.idesc`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.sortBy.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.sortBy`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.topBy.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.topBy`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.sortByDesc.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.sortByDesc`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.topK.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.topK`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameGroupCalc.mode.den`: #rel_compile reify: `Rel.Programs.FrameGroupCalc.mode`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.FrameGroupCalc


end Rel.Programs.FrameGroupCalc
