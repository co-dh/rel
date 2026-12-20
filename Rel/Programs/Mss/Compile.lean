module public import Rel.Lang.RelCompile
public import Rel.Programs.Mss
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Programs.Aop.A7_7_MSS
public import Rel.Lang.Laws.AopA7_7_TakeWhile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Mss public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Aop.A7_7_MSS public meta import Rel.Lang.Laws.AopA7_7_TakeWhile @[expose] public section

namespace Rel.Programs.Mss
open Rel Rel.Prog Rel.Prelude

/--
error: #rel_compile: `Rel.Programs.Mss.yScan`: rel_program Rel.Programs.Mss.prog.try: yScan: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: #rel_compile: `Rel.Programs.Mss.yFused`: rel_program Rel.Programs.Mss.prog.try: yFused: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: #rel_compile: `Rel.Programs.Mss.yGreedy`: rel_program Rel.Programs.Mss.prog.try: yGreedy: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: #rel_compile: no `Rel.Programs.Mss.mss.den`: #rel_compile reify: `Rel.Programs.Mss.mss`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.oplus.den`: #rel_compile reify: `Rel.Programs.Mss.oplus`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.g.den`: #rel_compile reify: `Rel.Programs.Mss.g`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.w.den`: #rel_compile reify: `Rel.Programs.Mss.w`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.shape.den`: #rel_compile reify: `Rel.Programs.Mss.shape`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.fused.den`: #rel_compile reify: `Rel.Programs.Mss.fused`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.greedy.den`: #rel_compile reify: `Rel.Programs.Mss.greedy`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.scan.den`: #rel_compile reify: `Rel.Programs.Mss.scan`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.xMss.den`: #rel_compile reify: `Rel.Programs.Mss.xMss`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.xScan.den`: #rel_compile reify: `Rel.Programs.Mss.xScan`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.xShape.den`: #rel_compile reify: `Rel.Programs.Mss.xShape`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.xFused.den`: #rel_compile reify: `Rel.Programs.Mss.xFused`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.xGreedy.den`: #rel_compile reify: `Rel.Programs.Mss.xGreedy`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.smallMss.den`: #rel_compile reify: `Rel.Programs.Mss.smallMss`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.smallScan.den`: #rel_compile reify: `Rel.Programs.Mss.smallScan`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.yMss.den`: #rel_compile reify: `Rel.Programs.Mss.yMss`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.yShape.den`: #rel_compile reify: `Rel.Programs.Mss.yShape`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.zMss.den`: #rel_compile reify: `Rel.Programs.Mss.zMss`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.zScan.den`: #rel_compile reify: `Rel.Programs.Mss.zScan`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.zFused.den`: #rel_compile reify: `Rel.Programs.Mss.zFused`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
---
error: #rel_compile: no `Rel.Programs.Mss.zGreedy.den`: #rel_compile reify: `Rel.Programs.Mss.zGreedy`: no row law's right side is it: fun
    x2 x1 =>
  x2 ≤ x1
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
