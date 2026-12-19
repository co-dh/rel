module public import Rel.Programs.Prelude.Lean
public import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The program of `Rel.Programs.Prelude.Lean` compiled: kept apart so the prelude's declarations, which every
    program imports, do not depend on the compiler. -/

open Rel Rel.Prog
open scoped Computability

namespace Rel.Prelude

-- the declarations the pipeline cannot run yet, each with why, and those naming them: the program is the rest, and
-- this list may only shrink (/data/tmp/e1/gaps.md)
/-- error: #rel_compile: `Rel.Prelude.cat`: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a); with the number checks left to each use: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a)
---
error: #rel_compile: `Rel.Prelude.snag`: Bag(B) has no object in a rel_program; write the program as a rel_module; with the number checks left to each use: Bag(B) has no object in a rel_program; write the program as a rel_module
---
error: #rel_compile: `Rel.Prelude.P`: #rel_compile: `Rel.Core.MonoRelator.map`: its type Type u is no relation `A ⟶ B`
---
error: #rel_compile: `Rel.Prelude.lplus`: #rel_compile: `Rel.Core.MonoRelator.map`: its type Type u is no relation `A ⟶ B`
---
error: #rel_compile: `Rel.Prelude.N`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.zipN`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.zipF`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.trans`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.setifyN`: the binder n is neither an object nor an explicit relation
---
warning: #rel_compile: no `Rel.Prelude.foldI.den`: simp leaves the run term's side with [Rel.Obj.arr]
---
warning: #rel_compile: no `Rel.Prelude.loop.den`: simp leaves the run term's side with [Rel.Lang.foldIDen]
---
warning: #rel_compile: no `Rel.Prelude.est.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, Rel.Obj.set, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Prelude.lt.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Prelude.asc.den`: simp leaves the run term's side with [Int64.ofNat, List.length, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Prelude.iasc.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Prelude.rank.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Prelude.snoc.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.cpl.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Prod.mk, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.cpF.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Prod.mk, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.fold1.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Prod.snd]
---
warning: #rel_compile: no `Rel.Prelude.nonEmpty.den`: simp leaves the run term's side with [Rel.Obj.arr, Prod, Rel.Dep.Carrier, Rel.QAtomicType.i64, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.prefix.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.suffix.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.last.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.inits.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.true]
---
warning: #rel_compile: no `Rel.Prelude.cup.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.cp.den`: simp leaves the run term's side with [CompleteLattice.toLattice, Prop.instCompleteLattice, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Prelude.concat.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Prelude.subseq.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.tails.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Dep.Carrier, Rel.QAtomicType.i64, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.filter.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.takewhile.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Prelude.thinL.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Dep.Carrier, Rel.QAtomicType.i64, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, Rel.Obj.atom, BooleanAlgebra.toTop, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Prelude.positions.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.atOn, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Prelude.merge.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Prod.mk, Rel.Dep.Carrier, Rel.QAtomicType.i64, Rel.Obj.atom, Singleton.singleton, Rel.Prog.instSingletonProd_rel, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.perm.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.ok.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.Rel.rpair, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Prelude.ordered.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Prelude.sort.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff] -/
#guard_msgs (whitespace := lax) in
#rel_compile prelude from Rel.Programs.Prelude.Lean

end Rel.Prelude
