module

public import Rel.Lang.RelCompile
public import Rel.Programs.Mss
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Programs.Aop.A7_7_MSS
public import Rel.Lang.Laws.AopA7_7_TakeWhile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Mss
public meta import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Programs.Aop.A7_7_MSS
public meta import Rel.Lang.Laws.AopA7_7_TakeWhile

@[expose] public section

namespace Rel.Programs.Mss
open Rel Rel.Prog Rel.Prelude

/--
error: #rel_compile: `Rel.Programs.Mss.yScan`: rel_program Rel.Programs.Mss.prog.try: yScan: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: #rel_compile: `Rel.Programs.Mss.yFused`: rel_program Rel.Programs.Mss.prog.try: yFused: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: #rel_compile: `Rel.Programs.Mss.yGreedy`: rel_program Rel.Programs.Mss.prog.try: yGreedy: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
warning: #rel_compile: no `Rel.Programs.Mss.segment.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true]
---
warning: #rel_compile: no `Rel.Programs.Mss.mss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.oplus.den`: simp leaves the run term's side with [Rel.Lang.estDen, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.g.den`: simp leaves the run term's side with [Rel.Lang.estDen, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.w.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Prod.snd, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.shape.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.fused.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.greedy.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.scan.den`: simp leaves the run term's side with [List.cons, List.nil, Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.xMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.xScan.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.xShape.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.xFused.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.xGreedy.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.smallMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.smallScan.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.yMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.yShape.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.zMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.zScan.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.zFused.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.zGreedy.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Mss

#guard (prog.xMss.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xScan.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xShape.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xFused.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xGreedy.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.yMss.map Tab.toList).toOption == some [(0, 9223372036854775800), (1, 6917529027641081850), (2, 6917529027641081850)]
#guard (prog.yShape.map Tab.toList).toOption == some [(0, 9223372036854775800), (1, 6917529027641081850), (2, 6917529027641081850)]
#guard (prog.zMss.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zScan.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zFused.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zGreedy.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]

end Rel.Programs.Mss
