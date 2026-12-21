module 
public import Rel.Programs.FrameCalc



public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.FrameCalc  public meta import Rel.Lang.Hom  public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

open Rel Rel.Prog Rel.Prelude
namespace Rel.Programs.FrameCalc
variable {A B C D E N S P : Obj} [OfNat P.El 0]

/--
error: #rel_compile: no `Rel.Programs.FrameCalc.count.den`: #rel_compile reify: `Rel.Programs.FrameCalc.count`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.countSum.den`: #rel_compile reify: `Rel.Programs.FrameCalc.countSum`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.cut.den`: #rel_compile reify: `Rel.Programs.FrameCalc.cut`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.rows.den`: #rel_compile reify: `Rel.Programs.FrameCalc.rows`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.Take.den`: #rel_compile reify: `Rel.Programs.FrameCalc.Take`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.Drop.den`: #rel_compile reify: `Rel.Programs.FrameCalc.Drop`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.RTake.den`: #rel_compile reify: `Rel.Programs.FrameCalc.RTake`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.RDrop.den`: #rel_compile reify: `Rel.Programs.FrameCalc.RDrop`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.range.den`: #rel_compile reify: `Rel.Programs.FrameCalc.range`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.filterBy.den`: #rel_compile reify: `Rel.Programs.FrameCalc.filterBy`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.counts.den`: #rel_compile reify: `Rel.Programs.FrameCalc.counts`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.filterJust.den`: #rel_compile reify: `Rel.Programs.FrameCalc.filterJust`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.filterNothing.den`: #rel_compile reify: `Rel.Programs.FrameCalc.filterNothing`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.nulls.den`: #rel_compile reify: `Rel.Programs.FrameCalc.nulls`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.fills.den`: #rel_compile reify: `Rel.Programs.FrameCalc.fills`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Programs.FrameCalc.hstack.den`: #rel_compile reify: `Rel.Programs.FrameCalc.hstack`: a literal at Obj.one ⟶ P, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.FrameCalc


end Rel.Programs.FrameCalc
