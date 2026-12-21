module public import Rel.Lang.RelCompile
public import Rel.Programs.Mss
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Programs.Aop.A7_7_MSS
public import Rel.Lang.Laws.AopA7_7_TakeWhile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Mss public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Aop.A7_7_MSS public meta import Rel.Lang.Laws.AopA7_7_TakeWhile @[expose] public section

set_option rel_compile.plan true

namespace Rel.Programs.Mss
open Rel Rel.Prog Rel.Prelude

/--
error: #rel_compile: `Rel.Programs.Mss.yMss`: rel_program Rel.Programs.Mss.prog.try: yMss: sum: i64 overflow at plus(9223372036854775800, 6917529027641081850)
a leaf on demand ran with its domain unknown: setify ← (Λ(((_ ≫ _) ≫ sum)) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
---
error: #rel_compile: `Rel.Programs.Mss.yShape`: rel_program Rel.Programs.Mss.prog.try: yShape: sum: i64 overflow at plus(9223372036854775800, 6917529027641081850)
a leaf on demand ran with its domain unknown: setify ← (Λ((prefix ≫ sum)) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: setify ← (Λ(((_ ≫ _) ≫ (_ ≫ _))) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.0 ≫ (_ ≫ _))
---
error: #rel_compile: `Rel.Programs.Mss.yScan`: rel_program Rel.Programs.Mss.prog.try: yScan: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850)
a leaf on demand ran with its domain unknown: setify ← (Λ(((_ ≫ _) ⊔ (_ ≫ _))) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (⟨_, _⟩ ≫ (_ ≫ _)) ← ⟨(_ ≫ _), (_ ≫ _)⟩ ← ⦇_slot.3, ⟨_, _⟩⦈ʳ ← (⦇_, _⦈ʳ ≫ π₂) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (⟨_, _⟩ ≫ (_ ≫ _)) ← ⟨(_ ≫ _), (_ ≫ _)⟩ ← ⦇_slot.3, ⟨_, _⟩⦈ʳ ← (⦇_, _⦈ʳ ≫ π₂) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (⟨_, _⟩ ≫ (_ ≫ _)) ← ⟨(_ ≫ _), (_ ≫ _)⟩ ← ⦇_slot.3, ⟨_, _⟩⦈ʳ ← (⦇_, _⦈ʳ ≫ π₂) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
---
error: #rel_compile: `Rel.Programs.Mss.yFused`: rel_program Rel.Programs.Mss.prog.try: yFused: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850)
a leaf on demand ran with its domain unknown: setify ← (Λ(⦇_slot.2, (_ ⊔ _)⦈ʳ) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: setify ← (Λ(((_ ≫ _) ≫ (_ ≫ _))) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
---
error: #rel_compile: `Rel.Programs.Mss.yGreedy`: rel_program Rel.Programs.Mss.prog.try: yGreedy: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850)
a leaf on demand ran with its domain unknown: setify ← (Λ(((_ ≫ _) ⊔ (_ ≫ _))) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ⦇_slot.2, (_ ≫ _)⦈ʳ ← ((_ ≫ _) ≫ ⦇_, _⦈ʳ) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ⦇_slot.2, (_ ≫ _)⦈ʳ ← ((_ ≫ _) ≫ ⦇_, _⦈ʳ) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ⦇_slot.2, (_ ≫ _)⦈ʳ ← ((_ ≫ _) ≫ ⦇_, _⦈ʳ) ← Λ((_ ≫ _)) ← (Λ(_) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: setify ← (Λ(((_ ≫ _) ≫ ⦇_, _⦈ʳ)) ≫ setify) ← ((_ ≫ _) ≫ (_ ≫ _)) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: elems ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
a leaf on demand ran with its domain unknown: est(dom((π₂ ⊓ (_ ≫ _)))) ← (elems ≫ est(dom((_ ⊓ _)))) ← ((_ ≫ _) ≫ (_ ≫ _)) ← (_slot.1 ≫ (_ ≫ _))
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Mss

#guard (prog.xMss.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xScan.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xShape.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xFused.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xGreedy.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.zMss.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zScan.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zFused.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zGreedy.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]

end Rel.Programs.Mss
