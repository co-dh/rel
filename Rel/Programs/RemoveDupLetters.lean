module public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile public import Rel.Lang.Laws.RemoveDup public import Rel.Programs.Aop.A7_1 public meta import Rel.Programs.Aop.A7_1 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.Laws.RemoveDup @[expose] public section

/-! # Remove duplicate letters (LeetCode 316)

The lexicographically least subsequence of `s` holding each of its letters exactly once, derived from its
specification by calc (`derive`): on the candidates `<` is the prefix-last order `before`; the candidates are a left
fold over the letters with the sets of letters after them; the greedy theorem moves `est` into the fold; on the
reachable stacks the greedy step is the monotone-stack step. -/

rel_module

namespace Rel.Programs.RemoveDupLetters
open Rel Rel.Prog Rel.Prelude Rel.Prog.RemoveDup

/-- a letter, `a` as 0 -/
abbrev A : Obj := Obj.long

/-- the candidates: the subsequences with the same letters, none repeated -/
def cand : A.L ⟶ A.L := (subseq ⊓ setify ≫ setify°) ≫ pairwise ((· < ·) ⊔ (· > ·))
/-- the specification: the least candidate -/
noncomputable def spec : A.L ⟶ A.L := Λ cand ≫ est (· < ·)

/-- `z` before `w`: lexicographic, a proper prefix after (`u ⧺ a::x` before `u ⧺ b::y` for `a < b`; `u ⧺ v` before `u`) -/
noncomputable def before : A.L ⟶ A.L :=
  cat° ≫ (𝟙 × (cons° ≫ π₁ ≫ (· < ·) ≫ ⟨𝟙, ⊤⟩ ≫ cons)) ≫ cat ⊔ cat° ≫ (𝟙 × dom (cons°)) ≫ π₁
/-- each letter with the set of the letters after it, by the suffixes (a right-to-left pass) -/
def later : A.L ⟶ (A × A.P).L := tails ≫ snoc° ≫ π₁ ≫ L (cons° ≫ (𝟙 × setify))
/-- the inputs the fold meets: prefixes of a `later` list -/
noncomputable def guard : (A × A.P).L ⟶ (A × A.P).L := ran (later ≫ «prefix»)
/-- the candidates after one more letter `c` with `R` after it: duplicate-free subsequences of `z ⧺ [c]` keeping every
    letter not in `R` -/
noncomputable def Gstep : A.L × (A × A.P) ⟶ A.L :=
  ⟨⟨π₁, π₂ ≫ π₁⟩ ≫ snoc, π₂ ≫ π₂⟩ ≫ ⟨𝟙, π₁ ≫ subseq ≫ pairwise ((· < ·) ⊔ (· > ·))⟩ ≫
    ((π₂ ≫ ∋ ⊔ π₁ ≫ π₂ ≫ elems ≫ ∋) / (π₁ ≫ π₁ ≫ ∋) ⊓ 𝟙) ≫ π₂
/-- the letters that may go at `(c, R)`: above `c` and in `R`, so they occur again later -/
def above : A × A.P ⟶ A := π₁ ≫ (· < ·) ⊓ π₂ ≫ elems ≫ ∋
/-- the stack without its top run of letters that may go -/
def pop : A.L × (A × A.P) ⟶ A.L :=
  ⟨π₁ ≫ cat°, π₂⟩ ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor ((above / ∋)°)) ≫ (𝟙 - dom (π₁ ≫ π₁ ≫ last ⊓ π₂ ≫ above)) ≫ π₁ ≫ π₁
/-- one letter `c` with the set `R` after it: skip it when on the stack, else pop and push it -/
def step : A.L × (A × A.P) ⟶ A.L :=
  dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ ⟨pop, π₂ ≫ π₁⟩ ≫ snoc
/-- the candidates of the stack itself with `c` and `R` still to come -/
noncomputable def keep : A.L × (A × A.P) ⟶ A.L :=
  ⟨𝟙, π₁ ≫ subseq ≫ pairwise ((· < ·) ⊔ (· > ·))⟩ ≫
    ((π₂ ≫ ∋ ⊔ π₁ ≫ π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ π₁ ≫ π₂ ≫ π₁) / (π₁ ≫ π₁ ≫ ∋) ⊓ 𝟙) ≫ π₂
/-- the reachable inputs of the step: the stack is its own least candidate -/
noncomputable def inv : A.L × (A × A.P) ⟶ A.L × (A × A.P) := dom (Λ keep ≫ est before ⊓ π₁)
/-- the stack without a top run of letters that may go -/
noncomputable def cut : A.L × (A × A.P) ⟶ A.L := ⟨π₁ ≫ cat°, π₂⟩ ≫ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor ((above / ∋)°)) ≫ π₁ ≫ π₁
/-- the stack split under a top run of letters that may go, with `c` -/
noncomputable def tops : A.L × (A × A.P) ⟶ A.L × A := ⟨cut, π₂ ≫ π₁⟩

/-- B&dM ch. 7's greedy step on the reachable stacks: the least candidate after `c` is the pop-while step. The
    candidates narrow to the stack (`c` on it) or a split under a top run that may go, with `c`, which beat the rest;
    by cases, the stack is its own choice, and on the splits `before` is a shorter kept part, `est` passes the injective `snoc` and the fixed `c`, and the shortest
    kept part is the one whose last letter stays (`pop`, `cutShortest`). -/
theorem stepDerive : inv ≫ Λ Gstep ≫ est before = inv ≫ step := calc
  inv ≫ Λ Gstep ≫ est before
  _ = inv ≫ Λ (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ tops ≫ snoc) ≫ est before := by
      rel_step [inv, keep, Gstep, before, tops, cut, above]
        (lamEstDominate _ _ _ _ (domLeId _) GstepLam HLam HGle GHdom beforeTr beforeAnti)
  _ = inv ≫ (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ Λ π₁ ≫ est before ⊔
        (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ Λ (tops ≫ snoc) ≫ est before) := by
      rel_step [] (lamCaseEst (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) (domLeId _) π₁ (tops ≫ snoc) before)
  _ = inv ≫ (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ Λ (tops ≫ snoc) ≫ est before) := by
      rel_step [] (Rel.Programs.Aop.estMap (π₁ : A.L × (A × A.P) ⟶ A.L) before outlSimple)
  _ = inv ≫ (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ Λ (tops ≫ snoc) ≫ est (snoc° ≫ π₁ ≫ (cat° ≫ (𝟙 × dom (cons°)) ≫ π₁)° ≫ π₁° ≫ snoc)) := by
      rel_step [tops, cut, above, before] (lamEstSwap _ _ _ topsShorter)
  _ = inv ≫ (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ Λ tops ≫ est (π₁ ≫ (cat° ≫ (𝟙 × dom (cons°)) ≫ π₁)° ≫ π₁°) ≫ snoc) := by
      rel_step [tops, cut, above] (lamEstInj tops snoc (π₁ ≫ (cat° ≫ (𝟙 × dom (cons°)) ≫ π₁)° ≫ π₁°) snocSimple snocInj snocEntire topsLam topsSnocLam)
  _ = inv ≫ (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ ⟨Λ cut ≫ est (cat° ≫ (𝟙 × dom (cons°)) ≫ π₁)°, π₂ ≫ π₁⟩ ≫ snoc) := by
      rel_step [tops, cut, above] (lamEstPair cut (π₂ ≫ π₁) (cat° ≫ (𝟙 × dom (cons°)) ≫ π₁)° (simpleComp outrSimple outlSimple) (cutLam _) topsLam)
  _ = inv ≫ (dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁) ≫ π₁ ⊔ (𝟙 - dom (π₁ ≫ ∋ ⊓ π₂ ≫ π₁)) ≫ ⟨pop, π₂ ≫ π₁⟩ ≫ snoc) := by
      rel_step [cut, pop, above] (cutShortest above)
  _ = inv ≫ step := by rel_step [step] rfl

/-- the program: the stack over the letters, left to right -/
def rdl : A.L ⟶ A.L := later ≫ ⦇nil, step⦈

/-- B&dM ch. 7's greedy derivation of LeetCode 316: the specification is the monotone stack -/
theorem derive : spec = rdl := calc
  spec = Λ cand ≫ est (· < ·) := by rel_step [spec] rfl
  _ = Λ cand ≫ est before := by rel_step [cand, before] (lamEstSwap _ _ _ candSwap)
  _ = Λ (later ≫ ⦇nil, Gstep⦈) ≫ est before := by rel_step [cand, later, Gstep] candFold
  _ = later ≫ Λ ⦇nil, Gstep⦈ ≫ est before := by rel_step [later] (lamFun later ⦇nil, Gstep⦈ laterSimple laterEntire)
  _ = later ≫ guard ≫ Λ ⦇nil, Gstep⦈ ≫ est before := by rel_step [later, guard] (compRanComp later «prefix» idLePrefix)
  _ = later ≫ guard ≫ ⦇Λ nil ≫ est before, Λ Gstep ≫ est before⦈ := by
      rel_step [guard, later, Gstep, before] (greedyFoldL nil Gstep before guard _ guardLe guardInit beforeTotal beforeTrans
        beforeAsymm foldNodup greedyMono nilLam GstepLam foldLam)
  _ = later ≫ guard ≫ ⦇nil, Λ Gstep ≫ est before⦈ := by rel_step [] (lamFunEst (nil : Obj.one ⟶ A.L) before nilSimple nilEntire)
  _ = later ≫ guard ≫ ⦇nil, step⦈ := by
      rel_step [guard, later, Gstep, before, step, pop, above, inv, keep] (foldLCongr nil (Λ Gstep ≫ est before) step guard inv guardLe guardInit (domLeId _) stackInv stepDerive)
  _ = later ≫ ⦇nil, step⦈ := by rel_step [later, guard] (compRanComp later «prefix» idLePrefix)
  _ = rdl := by rel_step [rdl] rfl

def s0 : Obj.one ⟶ A.L := {((), [2, 1, 0, 2, 3, 2, 1, 2])}
def prog0 : Obj.one ⟶ A.L := s0 ≫ rdl
def s1 : Obj.one ⟶ A.L := {((), [1, 2, 0, 1, 2])}
def prog1 : Obj.one ⟶ A.L := s1 ≫ rdl
def s2 : Obj.one ⟶ A.L := {((), [0, 1, 0, 2, 1])}
def prog2 : Obj.one ⟶ A.L := s2 ≫ rdl

/--
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.cand.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Finset, Rel.Lang.elemsDen, Rel.Obj.set, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.later.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.above.den`: simp leaves the run term's side with [Rel.Obj.set, Rel.Lang.ordRelDen, Bool.true, Eq]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.pop.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Obj.set, Rel.Lang.ordRelDen, Bool.true, List.nil]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.step.den`: simp leaves the run term's side with [Rel.Obj.set, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.ordRelDen, Bool.true, List.nil]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.rdl.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.nilDen, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.prog0.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.nilDen, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.prog1.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.nilDen, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Programs.RemoveDupLetters.prog2.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.nilDen, Rel.Lang.ordRelDen, Bool.true]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.prog0.map Tab.toList).toOption == some [((), [0, 2, 3, 1])]
#guard (prog.prog1.map Tab.toList).toOption == some [((), [0, 1, 2])]
#guard (prog.prog2.map Tab.toList).toOption == some [((), [0, 1, 2])]

end Rel.Programs.RemoveDupLetters
