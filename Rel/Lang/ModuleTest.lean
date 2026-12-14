import Rel.Programs.Prelude

/-! Rel's module system (`doc/finished/rel-module-design.md` §4): a program's definitions are Lean constants `n.x`, a name
    not the program's own is resolved by Lean (`open`, the namespace, `m.x`) and must be a registered Rel
    definition, and which constants exist never changes how a run of letters is cut. -/

namespace Rel.Programs

open Lean Elab Command Rel.Lang

/-- The `print` terms of the statements `src` read here (the current namespace and `open`s), each composite and
    infix term in parentheses; nothing elaborated. -/
elab "#rel_read " s:str : command => do
  let txt := "rel_program t where " ++ s.getString
  match Parser.runParserCategory (← getEnv) `command txt with
  | .error e => logInfo e
  | .ok stx => match Embed.program (FileMap.ofString txt) (← Embed.scopeHere) stx[4].getArgs with
    | .ok (ds, _) => ds.forM fun | .print _ e _ => logInfo (e.render 0 true) | _ => pure ()
    | .error e => logInfo s!"{e}"

/-- Fails unless the constant `c` exists. -/
elab "#has " c:ident : command => do
  discard <| resolveGlobalConstNoOverload c

/-! A program the tests below import from: AC-3, as `SudokuAC` uses it. -/
open Rel.Programs.prelude in
rel_program arc where
    AC3(A : B ⟶ B, C : D ⟶ D, s : B ⟶ D) : B ⟶ D ≜ νX : s ∩ (A\(X C))

open Rel.Programs.prelude in
rel_program mh where
    obj A = 0…2
    f : A ⟶ A ≜ succ
    peer : A ⟶ A ≜ ≠
    ≺ : B ⟶ B ≜ <

open Rel.Programs.prelude in
rel_program mk where
    obj A = 0…2
    peer : A ⟶ A ≜ 𝟙

/-! Each definition is the constant `n.x`; a symbol's is `n.«≠»`. -/
#has arc.AC3
#has mh.f
#has mh.«≺»
#has prelude.«≠»

/-! Qualified names do not collide: a program defines its own `AC3` beside `arc.AC3` and uses both. -/
open Rel.Programs.prelude in
rel_program qual where
    obj A = 0…2
    obj D = 1…3
    s₀ : A ⟶ D ≜ ⊤
    AC3(X : A ⟶ D) : A ⟶ D ≜ X
    s : A ⟶ D ≜ arc.AC3(≠, ≠, s₀)
    t : A ⟶ D ≜ AC3(s₀)
    test s ⊑ t


/-! Selective: `open arc (AC3)` brings `AC3`; without it `AC3` is unknown. -/
section
open Rel.Programs.prelude
open arc (AC3)
rel_program sel where
    obj A = 0…2
    s : A ⟶ A ≜ AC3(≠, ≠, 𝟙)

end

/-- error: line 75, col 17: unknown name 'AC3' -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program selNo where
    obj A = 0…2
    s : A ⟶ A ≜ AC3(≠, ≠, 𝟙)

/-! Two `open`s that give one name: ambiguous. -/
/-- error: line 83, col 17: ambiguous name `peer`: it is [Rel.Programs.mh.peer, Rel.Programs.mk.peer] -/
#guard_msgs in
open mh mk in
rel_program amb where
    obj A = 0…2
    s : A ⟶ A ≜ peer

/-! Without `open prelude`, `≠` is unknown; `prelude.«≠»` exists (above). -/
/-- error: line 90, col 17: unknown name '≠' -/
#guard_msgs in
rel_program noPrelude where
    obj A = 0…2
    s : A ⟶ A ≜ ≠

/-! Closedness: a Lean constant that is not a Rel definition is an error, qualified or opened, whatever its
    type; a kernel name stays the kernel's. -/
/-- error: line 98, col 17: `Nat.add` is not a Rel definition: Lean resolves it to [Nat.add] -/
#guard_msgs in
rel_program closedQ where
    obj A = 0…2
    s : A ⟶ A ≜ Nat.add

/-- error: line 105, col 17: unknown name 'add' -/
#guard_msgs in
open _root_.Nat Lean.Nat in
rel_program closedOpen where
    obj A = 0…2
    s : A ⟶ A ≜ add

/-- info: succ -/
#guard_msgs in
open _root_.Nat Lean.Nat in
#rel_read "print succ"

def fake : Except String (Tab .long .long) := .error "fake"

/-- error: line 118, col 17: `fake` is not a Rel definition: Lean resolves it to [Rel.Programs.fake] -/
#guard_msgs in
rel_program closedType where
    obj A = 0…2
    s : A ⟶ A ≜ fake

/-! Cutting a run of letters reads only the program's own names, the kernel's and the Rel definitions in scope:
    `open Nat` (which has `Nat.add`) leaves `add` the program's `ad` then `d`. -/
/-- info: (ad d) -/
#guard_msgs in
#rel_read "obj A = 0…2\nad : A ⟶ A ≜ 𝟙\nd : A ⟶ A ≜ 𝟙\nprint add"

/-- info: (ad d) -/
#guard_msgs in
open _root_.Nat Lean.Nat in
#rel_read "obj A = 0…2\nad : A ⟶ A ≜ 𝟙\nd : A ⟶ A ≜ 𝟙\nprint add"

/-! Symbol names: `open mh («≺»)` makes `≺` readable; `mh.≺` reads unopened. -/
section
open mh («≺»)
/-- info: ≺ -/
#guard_msgs in
#rel_read "print ≺"
end

/-- info: mh.≺ -/
#guard_msgs in
#rel_read "print mh.≺"

/-! A run of letters with a qualified name in it: `mh.fpeer` is `mh.f` then `peer`, `Rmh.f` is `R` then `mh.f`. -/
/--
info: (mh.f peer)
---
info: (R mh.f)
-/
#guard_msgs in
#rel_read "obj A = 0…2\npeer : A ⟶ A ≜ 𝟙\nR : A ⟶ A ≜ 𝟙\nprint mh.fpeer\nprint Rmh.f"

/-! A keyed family-form constant: `kf.refl` given the family `m : [A×A] ⟶ A×A`, whose index has no universe, does
    not build whole (the lifted `𝟙` is `⊤ : I ⟶ α` onto `⟨𝟙,𝟙⟩`), so it is built once keyed, `[A×A]×α ⟶ α`, run on
    the (key, source) pairs in demand; its `Sig` says so, and the use keys it. -/
rel_program kf where
    refl(R : B ⟶ B) : B ⟶ B ≜ R ∪ 𝟙

open Rel.Programs.prelude in
rel_program kfUse where
    obj A = 0…2
    m : [A×A] ⟶ A×A ≜ ∋
    print {(∗, (0,1) (1,2))} kf.refl(m)

#guard kfUse.printed ==
  [("{(∗, (0, 1) (1, 2))} kf.refl(m) = {(∗, (0, 0)), (∗, (0, 1)), (∗, (1, 1)), (∗, (1, 2)), (∗, (2, 2))}", true)]

run_cmd do
  let cs := (Expand.relRegistry.getState (← getEnv)).calls.filter (`Rel.Programs.kf.refl.form |>.isPrefixOf ·.1)
  unless !cs.isEmpty && cs.all (·.2.kf) do
    throwError "`kf.refl` at a family has no keyed constant: {cs.map (·.1)}"

end Rel.Programs
