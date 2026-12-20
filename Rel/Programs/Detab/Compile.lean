module public import Rel.Lang.RelCompile
public import Rel.Programs.Detab
 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Detab  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

namespace Rel.Programs.Detab
open Rel Rel.Prog Rel.Prelude
variable {A F G : Obj}

/--
error: #rel_compile: `Rel.Programs.Detab.R`: the lazy converse of a row, R° reads R on its source's universe: [Ch] has no universe; compose a set of its elements before it (§a)
---
error: #rel_compile: no `Rel.Programs.Detab.blanks.den`: #rel_compile reify: `Rel.Programs.Detab.blanks`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.step.den`: #rel_compile reify: `Rel.Programs.Detab.step`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.detab.den`: #rel_compile reify: `Rel.Programs.Detab.detab`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.H.den`: #rel_compile reify: `Rel.Programs.Detab.H`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.D.den`: #rel_compile reify: `Rel.Programs.Detab.D`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.op.den`: #rel_compile reify: `Rel.Programs.Detab.op`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.triple.den`: #rel_compile reify: `Rel.Programs.Detab.triple`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.entab.den`: #rel_compile reify: `Rel.Programs.Detab.entab`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.xDetab.den`: #rel_compile reify: `Rel.Programs.Detab.xDetab`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.xEntab.den`: #rel_compile reify: `Rel.Programs.Detab.xEntab`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.pEntab.den`: #rel_compile reify: `Rel.Programs.Detab.pEntab`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.qEntab.den`: #rel_compile reify: `Rel.Programs.Detab.qEntab`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.yEntab.den`: #rel_compile reify: `Rel.Programs.Detab.yEntab`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Programs.Detab.dRound.den`: #rel_compile reify: `Rel.Programs.Detab.dRound`: no row law's right side is it: fun
    a b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Detab

-- the note's run: detab expands the tab to the stop at column 4, entab gives it back
#guard match prog.xDetab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.b, Ch.BL, Ch.BL, Ch.c, Ch.BL, Ch.d])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
#guard match prog.xEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.b, Ch.TB, Ch.c, Ch.BL, Ch.d])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
-- each candidate's entab: blanks up to a tab stop become a tab, the shortest preimage the old spec rows printed
#guard match prog.pEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.TB])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
#guard match prog.qEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.a, Ch.a, Ch.TB, Ch.a])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
#guard match prog.yEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.TB, Ch.BL])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
-- detab after entab is 𝟙 on detab's outputs: every row of D ≫ entab ≫ detab is a pair (s, s)
#guard match prog.dRound with
  | .ok t => !t.toList.isEmpty && t.toList.all fun (s, s') => s == s'
  | .error _ => false
-- a column's successor stays in `Col`'s universe 0…24: no 25
#guard (prog.kTop.map Tab.toList).toOption == some [((), 24)]


end Rel.Programs.Detab
