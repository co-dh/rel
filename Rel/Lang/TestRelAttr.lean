module

public import Rel.Lang.RelAttr
public import Rel.Run.Lang.Embed
public import Rel.Lang.GenSound
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public meta import Rel.Lang.RelAttr
public meta import Rel.Run.Lang.Embed
public meta import Rel.Lang.GenSound
public meta import Rel.Lang.Hom
public meta import Rel.Lang.Laws.Prog

@[expose] public section

/-! The `@[rel]` attribute and the program-module linter (`Rel.Lang.RelAttr`, `doc/rel-lean-subset.zh.typ` §6): an
    accepted ported module and an accepted old one, and each refused form, pinned to its exact message. -/

namespace Rel.Lang.TestRelAttr
open Rel.Lang

variable {α : Type}

/-! A law module: base laws a program cites, and one unmarked theorem. -/

@[rel law] def r : α → α → Prop := Eq
@[rel law] theorem rEq : (r : α → α → Prop) = Eq := rfl
theorem rEq' : (r : α → α → Prop) = Eq := rfl

-- (2) the vocabulary is checked by the attribute, in any module
/--
error: @[rel] `Rel.Lang.TestRelAttr.offVocab`: its body uses [True], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
@[rel] def offVocab : α → α → Prop := fun _ _ => True

/-! A program module: `RelAttr` decides it by `env.mainModule` under `Rel.Programs`, so the test
    sets that; after `rel_module` its declarations are Rel, unmarked. -/

run_cmd Lean.modifyEnv fun e => e.setMainModule (`Rel.Programs ++ e.mainModule)

-- (0) a declaration of a program module before its `rel_module`
/--
error: `Rel.Lang.TestRelAttr.early` is declared in the program module Rel.Programs.Rel.Lang.TestRelAttr, which has no `rel_module`
-/
#guard_msgs in
def early : α → α → Prop := r

-- the declarations above `rel_module` go unchecked: named, and the module is a rel_module all the same
/--
error: rel_module: [Rel.Lang.TestRelAttr.early,
 Rel.Lang.TestRelAttr.offVocab,
 Rel.Lang.TestRelAttr.r,
 Rel.Lang.TestRelAttr.rEq,
 Rel.Lang.TestRelAttr.rEq'] are declared before it and go unchecked; put `rel_module` first
-/
#guard_msgs in
rel_module

-- accepted: unmarked declarations, a calc of a cited law and a `rel_step` unfolding a definition of the module
#guard_msgs in
def s : α → α → Prop := r

#guard_msgs in
theorem sEq : (s : α → α → Prop) = Eq := calc
  s = r  := by rel_step [s] rfl
  _ = Eq := rEq

-- (1) a declaration outside the vocabulary: the linter checks every declaration, marked or not
/--
error: `Rel.Lang.TestRelAttr.handProg`: its statement uses [Rel.Lang.Program], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
def handProg : Program := []

-- (2) `@[rel]` in a ported module
/--
error: @[rel] `Rel.Lang.TestRelAttr.marked`: the declarations of the rel_module Rel.Programs.Rel.Lang.TestRelAttr are Rel without it; drop the attribute
-/
#guard_msgs in
@[rel] def marked : α → α → Prop := r

-- (3) a base law declared in a program
/--
error: @[rel law] `Rel.Lang.TestRelAttr.lawHere`: the program module Rel.Programs.Rel.Lang.TestRelAttr cites base laws and declares none; prove it by a calc as `@[rel] theorem`, or move it to a law module outside `Rel.Programs`
---
error: `Rel.Lang.TestRelAttr.lawHere`: a Rel theorem is proved by one `calc` (`:= calc …`)
-/
#guard_msgs in
@[rel law] theorem lawHere : (s : α → α → Prop) = r := rfl

-- (4) a proof that is not one calc
/--
error: `Rel.Lang.TestRelAttr.notCalc`: a Rel theorem is proved by one `calc` (`:= calc …`)
-/
#guard_msgs in
theorem notCalc : (s : α → α → Prop) = r := rfl

-- (5) a calc step by another tactic
/--
error: `Rel.Lang.TestRelAttr.otherTactic`, calc step at line 96: a step is a cited Rel theorem or `by rel_step [d, …] h`; no other tactic
-/
#guard_msgs in
theorem otherTactic : (s : α → α → Prop) = r := calc
  s = r := by rfl

-- (6) a calc step citing a theorem that is no Rel declaration
/--
error: `Rel.Lang.TestRelAttr.citesOther`, calc step at line 104: `Eq.refl` resolves to [Eq.refl], no Rel declaration
-/
#guard_msgs in
theorem citesOther : (r : α → α → Prop) = Eq := calc
  r = r  := Eq.refl _
  _ = Eq := rEq

-- (20) a citation resolves in the scope it was written in: an `open … in` is closed before the linter runs
/--
error: `Rel.Lang.TestRelAttr.openIn`, calc step at line 115: `mpr` resolves to [Eq.mpr], no Rel declaration
-/
#guard_msgs in
open Eq in
theorem openIn : (r : α → α → Prop) = Eq := calc
  r = r  := rfl
  _ = Eq := mpr rfl rEq

-- (7) `@[rel den]` in a ported module
/--
error: @[rel] `Rel.Lang.TestRelAttr.sEqDen`: the declarations of the rel_module Rel.Programs.Rel.Lang.TestRelAttr are Rel without it; drop the attribute
---
error: `Rel.Lang.TestRelAttr.sEqDen`: a Rel theorem is proved by one `calc` (`:= calc …`)
-/
#guard_msgs in
@[rel den] theorem sEqDen : (s : α → α → Prop) = Eq := by
  funext a b
  rfl

-- (8) a one-step calc citing one theorem: a restatement
/--
error: `Rel.Lang.TestRelAttr.wrap`: a one-step calc citing `rEq` restates it; delete `Rel.Lang.TestRelAttr.wrap` and cite `rEq`
-/
#guard_msgs in
theorem wrap : (r : α → α → Prop) = Eq := calc
  r = Eq := rEq

-- (9) a one-step calc that only unfolds a definition: true by definition
/--
error: `Rel.Lang.TestRelAttr.unfoldOnly`: a one-step calc `rel_step [[s]] rfl` holds by definition; delete `Rel.Lang.TestRelAttr.unfoldOnly` and unfold at the use (`by rel_step [[s]] …`)
-/
#guard_msgs in
theorem unfoldOnly : (s : α → α → Prop) = r := calc
  s = r := by rel_step [s] rfl

-- (13) a calc inside a step: the chain is one flat calc
/--
error: `Rel.Lang.TestRelAttr.nested`, calc step at line 151: a calc inside a step; flatten it into the chain, or prove the side fact as its own theorem and cite it
-/
#guard_msgs in
theorem nested : (s : α → α → Prop) = Eq := calc
  s = r  := by rel_step [s] rfl
  _ = Eq := by rel_step [] (calc r = Eq := rEq)

-- (14) a step that is a bare Lean term
/--
error: `Rel.Lang.TestRelAttr.bare`, calc step at line 160: `Lean.Parser.Term.show` is a bare Lean term; a step is a cited Rel theorem applied to Rel terms, or `by rel_step [d, …] h`
-/
#guard_msgs in
theorem bare : (s : α → α → Prop) = Eq := calc
  s = r  := by rel_step [s] rfl
  _ = Eq := show r = Eq from rEq

-- (17) one direction of a cited `↔` is a step; an `And` projection, written the same way, is not
theorem iffDir (h : (r : α → α → Prop) = Eq ↔ (r : α → α → Prop) = Eq) : (s : α → α → Prop) = Eq := calc
  s = r  := by rel_step [s] rfl
  _ = Eq := (h).1 rEq

/--
error: `Rel.Lang.TestRelAttr.andProj`, calc step at line 173: `(h).1` elaborates to [And.left], no direction of an `↔` or a Galois connection ([Iff.mp, Iff.mpr, GaloisConnection.le_u, GaloisConnection.l_le, GaloisConnection.le_iff_le])
-/
#guard_msgs in
theorem andProj (h : (r : α → α → Prop) = Eq ∧ (r : α → α → Prop) = Eq) : (s : α → α → Prop) = Eq := calc
  s = r  := by rel_step [s] rfl
  _ = Eq := (h).1

-- (18) a written named implicit is read like an explicit argument; an implicit type or Core structure is not
def withImpl {R : α → α → Prop} : α → α → Prop := R

/--
error: `Rel.Lang.TestRelAttr.useImpl`: its body uses [True], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
def useImpl : α → α → Prop := withImpl (R := fun _ _ => True)

open Rel.Prog in
#guard_msgs in
def snocAlpha (C : Obj) : Obj.one + (C.L × C) ⟶ C.L := Core.Rel.graph (Lang.listSnoc C).alpha

-- (19) a Char literal at the `char` atom is vocabulary (owner A, 2026-12-17); `Char.ofNat` of a variable is not
open Rel.Prog in
#guard_msgs in
def charOk : Obj.long ⟶ Obj.atom .char := {(0, 'a')}

open Rel.Prog in
/--
error: `Rel.Lang.TestRelAttr.charVar`: its body uses [Char.toUInt8,
 Char.ofNat], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
def charVar (n : Nat) : Obj.long ⟶ Obj.atom .char := {(0, Char.toUInt8 (Char.ofNat n))}

-- a field of a Core structure and a Core constant at a written universe are cited as Core vocabulary
open Rel.Prog in
#guard_msgs in
theorem supCompObj {A B C : Obj} (R S : A ⟶ B) (T : B ⟶ C) : (R ⊔ S) ≫ T = S ≫ T ⊔ R ≫ T := calc
  (R ⊔ S) ≫ T = R ≫ T ⊔ S ≫ T := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj.{0}) R S T)
  _ = S ≫ T ⊔ R ≫ T := by rel_step [] (sup_comm (R ≫ T) (S ≫ T))

-- (21) type ascriptions, `@f`, and order sections `(· ≤ ·)` / `(· ≥ ·)` are admitted in calc steps;
-- off-vocabulary types, `@Eq.refl`, and non-order `·` sections are still rejected
#guard_msgs in
theorem typeAscOk : (s : α → α → Prop) = Eq := calc
  s = r  := by rel_step [s] rfl
  _ = Eq := by rel_step [] (@rEq α)

open Rel.Prog in
#guard_msgs in
theorem ordSectionOk {X : Obj} (f : X ⟶ Obj.long) (S : Obj.long ⟶ Obj.long) (hf : f° ≫ f ≤ 𝟙) :
    Λ (f ≫ S) ≫ ((elems ≫ ∋) ⊓ (((· ≤ ·) ⊔ 𝟙) / (elems ≫ ∋))°) =
    f ≫ Λ S ≫ ((elems ≫ ∋) ⊓ (((· ≤ ·) ⊔ 𝟙) / (elems ≫ ∋))°) := calc
  Λ (f ≫ S) ≫ ((elems ≫ ∋) ⊓ (((· ≤ ·) ⊔ 𝟙) / (elems ≫ ∋))°)
      = f ≫ Λ S ≫ ((elems ≫ ∋) ⊓ (((· ≤ ·) ⊔ 𝟙) / (elems ≫ ∋))°) := by
      rel_step [] (lamSimpleEst (S : Obj.long ⟶ Obj.long) (· ≤ ·) hf)
  _ = f ≫ Λ S ≫ ((elems ≫ ∋) ⊓ (((· ≤ ·) ⊔ 𝟙) / (elems ≫ ∋))°) := rfl

open Rel.Prog in
#guard_msgs in
theorem ordGeSectionOk {X : Obj} (f : X ⟶ Obj.long) (S : Obj.long ⟶ Obj.long) (hf : f° ≫ f ≤ 𝟙) :
    Λ (f ≫ S) ≫ ((elems ≫ ∋) ⊓ (((· ≥ ·) ⊔ 𝟙) / (elems ≫ ∋))°) =
    f ≫ Λ S ≫ ((elems ≫ ∋) ⊓ (((· ≥ ·) ⊔ 𝟙) / (elems ≫ ∋))°) := calc
  Λ (f ≫ S) ≫ ((elems ≫ ∋) ⊓ (((· ≥ ·) ⊔ 𝟙) / (elems ≫ ∋))°)
      = f ≫ Λ S ≫ ((elems ≫ ∋) ⊓ (((· ≥ ·) ⊔ 𝟙) / (elems ≫ ∋))°) := by
      rel_step [] (lamSimpleEst (S : Obj.long ⟶ Obj.long) (· ≥ ·) hf)
  _ = f ≫ Λ S ≫ ((elems ≫ ∋) ⊓ (((· ≥ ·) ⊔ 𝟙) / (elems ≫ ∋))°) := rfl

/--
error: `Rel.Lang.TestRelAttr.badTypeAsc`: its statement uses [Rel.Lang.Program], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
---
error: `Rel.Lang.TestRelAttr.badTypeAsc`, calc step at line 242: `Program` resolves to [Rel.Lang.Program], no Rel declaration
-/
#guard_msgs in
theorem badTypeAsc (x : Program) : x = x := calc
  x = x := by rel_step [] (rfl : (x : Program) = x)

/--
error: `Rel.Lang.TestRelAttr.badExplicit`, calc step at line 249: `Eq.refl` resolves to [Eq.refl], no Rel declaration
-/
#guard_msgs in
theorem badExplicit : (r : α → α → Prop) = Eq := calc
  r = r  := @Eq.refl _ r
  _ = Eq := rEq

/--
error: `Rel.Lang.TestRelAttr.badCdot`, calc step at line 257: `Lean.Parser.Term.cdot` is a bare Lean term; a step is a cited Rel theorem applied to Rel terms, or `by rel_step [d, …] h`
-/
#guard_msgs in
theorem badCdot : (r : α → α → Prop) = Eq := calc
  r = r  := (·) rfl
  _ = Eq := rEq

-- (16) a one-step calc that only normalises: true by definition
/--
error: `Rel.Lang.TestRelAttr.normOnly`: a one-step calc `rel_step [[]] rfl` holds by definition; delete `Rel.Lang.TestRelAttr.normOnly` and unfold at the use (`by rel_step [[]] …`)
-/
#guard_msgs in
theorem normOnly : (r : α → α → Prop) = r := calc
  r = r := by rel_step [] rfl

-- (15) a one-step calc whose `rel_step` only normalises one cited theorem: a restatement
/--
error: `Rel.Lang.TestRelAttr.wrapStep`: a one-step calc citing `rEq` restates it; delete `Rel.Lang.TestRelAttr.wrapStep` and cite `rEq`
-/
#guard_msgs in
theorem wrapStep : (r : α → α → Prop) = Eq := calc
  r = Eq := by rel_step [] rEq

/-! `rel_step` sees through the program shells `⟨R,S⟩ [R,S] R × S π₁ π₂ inl inr`: a Core law closes on them alone and
    inside a context, with no unfold list. -/

section Shells
open Rel Rel.Prog
variable {A B C D : Obj}

example (R : A ⟶ B) (S : A ⟶ C) : ⟨R, S⟩ ≫ ⟨π₂, π₁⟩ = ⟨S, R⟩ := by rel_step [] (Core.Rel.rpair_swap R S)

example (X : D ⟶ A) (R : A ⟶ B) (S : A ⟶ C) (Y : C × B ⟶ D) : X ≫ ⟨R, S⟩ ≫ ⟨π₂, π₁⟩ ≫ Y = X ≫ ⟨S, R⟩ ≫ Y := by
  rel_step [] (Core.Rel.rpair_swap R S)

example (X : D ⟶ A + B) (R : A ⟶ C) (S : B ⟶ C) (T : C ⟶ D) : X ≫ [R, S] ≫ T = X ≫ [R ≫ T, S ≫ T] := by
  rel_step [] (Core.Rel.junc_comp R S T)

example (X : D ⟶ A) (R : A ⟶ B) (S : A ⟶ C) (T : B ⟶ D) (U : C ⟶ D) : X ≫ ⟨R, S⟩ ≫ (T × U) = X ≫ ⟨R ≫ T, S ≫ U⟩ := by
  rel_step [] (Core.Rel.rpair_rprodMap R S T U)

end Shells

end Rel.Lang.TestRelAttr
