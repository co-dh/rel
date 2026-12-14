import Rel.Core.Step
import Rel.Run.Lang.Embed
import Rel.Programs.Prelude
/-! The Rel language written inside Lean (`Embed`): the grammar's closedness, a Lean term in a body is an
    error (a keyword in it is a Rel name). The programs written with it are `Rel.Programs`, run by the
    `Test*` modules. -/

namespace Rel.Lang.EmbedTest

open Lean

/-! Closedness: a Lean term in a body is an error, never a term elaborated; a keyword in it is a Rel name. -/

elab "#rel_parse " s:str : command => do
  match Parser.runParserCategory (← getEnv) `relStmt s.getString with
  | .ok t => logInfo m!"parsed {t}"
  | .error e => logInfo e

/-- info: parsed f:A⟶A≜R∩∼S° -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ R ∩ ∼S°"
/-- info: <input>:1:18: expected end of input -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ fun x => x"
/-- info: <input>:1:18: expected end of input -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ let x := R; x"
/-- info: parsed f:A⟶A≜do R -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ do R"
/-- info: <input>:1:17: expected end of input -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ if R then S else T"
/-- info: <input>:1:14: expected ')' -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ (R, S)"
/-- info: <input>:1:12: expected a name -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ 1 + 1"
/-- info: <input>:1:15: expected a name -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ R (1 + 1)"
/-- info: <input>:1:20: expected ')' -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ R(fun x => x)"
/-- info: <input>:1:22: expected '≜' -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ R where x := 1"

-- Lean gives every category the antiquotation `$x`, `$(…)` at any quotation depth, so these parse; reading the
-- program refuses them. Only where a term starts: after a term, `$` is the cast row (`x $ F`), so `𝟙 $x` is a cast
-- whose object is missing.
/-- info: parsed f:A⟶A≜$x -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ $x"
/-- info: parsed f:A⟶A≜$(fun x => x) -/
#guard_msgs in #rel_parse "f : A ⟶ A ≜ $(fun x => x)"
/-- error: line 51, col 17: `$` is no term of the Rel language: an antiquotation has no place in a program -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program antiquot where
    f : 1 ⟶ 1 ≜ $x
/-- error: line 56, col 17: expected a term -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program antiquot2 where
    f : 1 ⟶ 1 ≜ 𝟙 $x

/-! `theorem n : e = f := calc` (`doc/rel-mss-proof-design.md` §3, §8): the chain alternates terms and reason lines
    `:= n` (`⊑ := n` for `⊑`); `n` cites a theorem, `≜ n` a definition; `on A` evaluates each step as a `check`. -/

private theorem compIdDen {A B : Rel.Obj} {R : Rel.Lang.Tm A B} (ρ : Rel.Lang.Val) :
    (Rel.Lang.Tm.comp R Rel.Lang.Tm.id).den ρ = R.den ρ := by
  simp only [Rel.Lang.Tm.den]; exact Relation.comp_eq

open Rel.Programs.prelude in
rel_program thm where
    obj N = 0…3
    obj K = {a,b}
    two : N ⟶ N ≜ {(1,2),(2,2)}
    up : N ⟶ N ≜ {(1,2)}
    x : K ⟶ N ≜ {(a,1),(b,2)}
    theorem unit : two 𝟙 = two by compIdDen
    theorem good on x : two 𝟙 = two := calc
      two 𝟙
        := unit
      two
        := ≜ two
      {(1,2),(2,2)}
        := ≜ two
      two
    theorem le on x : two 𝟙 ⊑ two := calc
      two 𝟙
        := unit
      two
    test up ∩ two = up                -- `up ⊑ two`, a fact of these literals

-- the chains stay in the program's constant, so a reader of the program can recover each theorem's steps
#guard (thm.filterMap fun | .«theorem» _ n _ _ _ _ _ _ ss _ => some (n, ss.length) | _ => none) ==
  [("unit", 0), ("good", 3), ("le", 1)]

/-- error: line 98, col 7: theorem `t`: this step x is K ⟶ N, the statement's two is N ⟶ N -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmType where
    theorem t : two = two := calc
      two
        := unit
      x
        := unit
      two

/-- error: line 109, col 7: `unit` is a theorem, not a relation -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmAsRel where
    theorem t : two = two := calc
      two
        := unit
      unit

/-- error: line 117, col 12: `two` is a definition; write `≜ two` -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program relAsThm where
    theorem t : two = two := calc
      two
        := two
      two

/-- error: line 126, col 14: `unit` is a theorem, not a definition -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmAsDef where
    theorem t : two = two := calc
      two
        := ≜ unit
      two

/-- error: line 135, col 12: unknown theorem 'nope' -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmUnknown where
    theorem t : two = two := calc
      two
        := nope
      two

/-- error: line 145, col 7: the chain of `t` ends at two 𝟙, not at its right side two -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmEnds where
    theorem t : two 𝟙 = two := calc
      two 𝟙
        := unit
      two 𝟙

/-- error: line 152, col 7: the chain starts at `up`, the statement's left side is `two` -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmStarts where
    theorem t : two = two := calc
      up
        := unit
      two

/-- error: line 162, col 9: `t` states `=`: a step `⊑` proves only `⊑` -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmLe where
    theorem t : up = two := calc
      up
        ⊑ := unit
      two

/-! A juxtaposed antiquotation ends its statement at its line, as a name does: the next line, a statement or a Lean
    command, is not read into it. `#rel_stmts` shows each statement a program's lines parse to. -/

syntax (name := relStmtsCmd) "#rel_stmts" Embed.relStmts : command
open Elab Command in
@[command_elab relStmtsCmd] def elabRelStmts : CommandElab := fun stx => do
  for s in stx[1].getArgs do logInfo m!"{s}"

/-- info: f:1⟶1≜𝟙$x
---
info: g:1⟶1≜𝟙
---
info: h:1⟶1≜𝟙$(fun x => x)
---
info: k:1⟶1≜𝟙 -/
#guard_msgs in
#rel_stmts
    f : 1 ⟶ 1 ≜ 𝟙 $x
    g : 1 ⟶ 1 ≜ 𝟙
    h : 1 ⟶ 1 ≜ 𝟙 $(fun x => x)
    k : 1 ⟶ 1 ≜ 𝟙

section antiquot
/-- info: f:1⟶1≜𝟙$x -/
#guard_msgs in
#rel_stmts
    f : 1 ⟶ 1 ≜ 𝟙 $x
end antiquot

/-! A name may end in the superscript mark `⁺` (`L⁺`, the non-empty list functor): `Embed.relIdent` keeps it in the
    identifier. -/
/-- info: parsed «f⁺»:A⟶A≜«R⁺»∩S -/
#guard_msgs in #rel_parse "f⁺ : A ⟶ A ≜ R⁺ ∩ S"

open Rel.Programs.prelude in
rel_program supName where
    obj N = 0…3
    obj L⁺(A, X) = A + (A×X)
    f⁺ : N ⟶ N ≜ {(1,2)}
    g : L⁺(N,N) ⟶ L⁺(N,N) ≜ 𝟙
    test f⁺ 𝟙 = {(1,2)}

/-! In a type, juxtaposition is functor application nested to the right: `N P L A` is `N(P(L(A)))`; a connective
    (`⟶ × ≜`) or the next statement's name is no argument. -/
/-- info: parsed f:N P L A⟶A≜𝟙 -/
#guard_msgs in #rel_parse "f : N P L A ⟶ A ≜ 𝟙"
/-- info: parsed f:N(P(L(A)))⟶A≜𝟙 -/
#guard_msgs in #rel_parse "f : N(P(L(A))) ⟶ A ≜ 𝟙"
/-- info: parsed f:N A×B⟶N[A]≜𝟙 -/
#guard_msgs in #rel_parse "f : N A × B ⟶ N [A] ≜ 𝟙"

-- the juxtaposed type is the object of the parenthesised one: `𝟙` composes only at equal objects
open Rel.Programs.prelude in
rel_program juxType where
    obj N(X) = [X]
    obj P(X) = X×X
    obj L(X) = X+X
    obj L⁺(A, X) = A + (A×X)
    f : N P L A ⟶ N(P(L(A))) ≜ 𝟙
    g : L⁺(N A, N P L A) ⟶ L⁺(N(A), N(P(L(A)))) ≜ 𝟙

/-! `P(A)` is the power object `Obj.set` where the program declares no `P` of its own; a parameter named `P` is no
    object. `elems : P(B) ⟶ [B]` is a row; `Λ(∋)` (the prelude's `setify`) takes any array to the set of its
    members, so `Λ(∋) elems` sorts and drops repeats. -/
rel_program setElems where
    obj N = 0…3
    s : [N] ⟶ P(N) ≜ Λ(∋)
    e : P(N) ⟶ [N] ≜ elems
    q(P : N ⟶ N) : N ⟶ N ≜ P
    test {([1 2],[1 2]),([2 1],[2 1]),([1 1],[1 1]),([],[])} Λ(∋) elems = {([1 2],[1 2]),([2 1],[1 2]),([1 1],[1]),([],[])}
    test {([0 3],[0 3]),([3 0],[3 0])} s e = {([0 3],[0 3]),([3 0],[0 3])}
    test {(1,1)} q({(1,2)}) = {(1,2)}

/-! The set literal `{…}` in a row's side (`lSet`, `doc/set-type.zh.typ` §S8): any order and repeats in, the
    canonical form stored (ascending in `Obj.lt`, each element once), so `elems` reads it back sorted. The term-level
    `{…}` is still a relation, its rows pairs. -/
/-- info: parsed f:A⟶B≜{(a,1), (b,2)} -/
#guard_msgs in #rel_parse "f : A ⟶ B ≜ {(a,1),(b,2)}"
/-- info: parsed f:A⟶P(B)≜{(a,{1,2}), (b,{})} -/
#guard_msgs in #rel_parse "f : A ⟶ P(B) ≜ {(a,{1,2}),(b,{})}"

rel_program setLit where
    obj N = 0…3
    k : N ⟶ P(N) ≜ {(0,{2,1,2}),(1,{})}
    test k = {(0,{1,2}),(1,{})}
    test k elems = {(0,[1 2]),(1,[])}
    test {(0,{{3},{2,1},{3}})} elems = {(0,[{1,2} {3}])}
    test {(0,{3 1,0 2})} elems = {(0,[[0 2] [3 1]])}
    -- unsorted pairs with a duplicate, and a set holding the empty set, in two rows
    test {(0,{(1,0),(0,2),(1,0)}),(1,{(0,1)})} elems = {(0,[(0,2) (1,0)]),(1,[(0,1)])}
    test {(0,{{2,1},{},{1,2},{}}),(1,{{}})} elems = {(0,[{} {1,2}]),(1,[{}])}
    -- a set level with no element at all: every column step runs on 0 rows
    z : N ⟶ P(N) ≜ {(0,{})}
    test z elems = {(0,[])}
    zz : N ⟶ P(P(N)) ≜ {(0,{{}})}
    test zz elems = {(0,[{}])}
    -- `∋` at a set source is `elems ∋` (`elemsDen_memDen`): a set to each of its members
    test k ∋(P(N),N) = {(0,1),(0,2)}
    test {([2 1 2],[2 1 2])} ∋ = {([2 1 2],1),([2 1 2],2)}

/-! A bare `∋` takes its source from the context (`settleMem`): after a `P(N)`-typed term it is `elems ∋`, after an
    `[N]`-typed one, or where nothing fixes it, the array's `∋`. -/
rel_program setMem where
    obj N = 0…3
    k : N ⟶ P(N) ≜ {(0,{2,1,2}),(1,{})}
    a : N ⟶ [N] ≜ {(0,[2 1 2]),(1,[])}
    m : N ⟶ N ≜ k ∋
    w : N ⟶ N ≜ a ∋
    e : P(N) ⟶ N ≜ ∋
    test m = {(0,1),(0,2)}
    test k ∋ succ = {(0,2),(0,3)}
    test k e = {(0,1),(0,2)}
    test w = {(0,1),(0,2)}
    -- a set literal's `P(N)` fixes the bare `∋` after it, inside a composition too; a term-level `{1,2}` is no
    -- relation (`doc/set-type.zh.typ` S8), its point is `{(0,{1,2})}`
    v : N ⟶ N ≜ {(0,{1,2})} ∋
    test v = {(0,1),(0,2)}
    test {(0,{1,2})} ∋ = {(0,1),(0,2)}
    test {(0,0)} {(0,{1,2})} ∋ succ = {(0,2),(0,3)}
    test {(0,{{1,2},{3}})} ∋ ∋ = {(0,1),(0,2),(0,3)}

/-! A premise `G° ⊑ H` cited at `G := F(R,S)` reads the relator conversed whole, `⟦F(R,S)⟧°`; a sibling stated at
    `F(R°,S°)`, how a row reads `F(R,S)°` (`convTm`), proves it once `denSimp` pushes `°` into the product's pair
    (`Rel.rpair_proj_recip`). -/
private theorem leRefl_den {A B : Rel.Obj} {T : Rel.Lang.Tm A B} (ρ : Rel.Lang.Val) :
    LE.le (T.den ρ) (T.den ρ) := _root_.le_refl _

private theorem convHyp_den {A B : Rel.Obj} {G : Rel.Lang.Tm A B} {H : Rel.Lang.Tm B A} (ρ : Rel.Lang.Val)
    (h : LE.le (G.conv.den ρ) (H.den ρ)) : LE.le (G.conv.den ρ) (H.den ρ) := h

open Rel.Programs.prelude in
rel_program convPair where
    obj N = 0…3
    obj F(A, X) = A + (A×X)
    theorem viaConv(G : A ⟶ B, H : B ⟶ A) if G° ⊑ H then G° ⊑ H by convHyp_den
    theorem fRefl(R : A ⟶ B, S : D ⟶ E) : F(R°,S°) ⊑ F(R°,S°) by leRefl_den
    lean theorem t' {A B D E : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel D.El E.El) : LE.le (α := _root_.Rel (B.El ⊕ B.El × E.El) (A.El ⊕ A.El × D.El)) (@«⊕».rel B A (B.prod E) (A.prod D) (flip R0) (Core.Rel.rprodMap (flip R0) (flip R1))) (@«⊕».rel B A (B.prod E) (A.prod D) (flip R0) (Core.Rel.rprodMap (flip R0) (flip R1))) := calc
        (@«⊕».rel B A (B.prod E) (A.prod D) (flip R0) (Core.Rel.rprodMap (flip R0) (flip R1)) : _root_.Rel (B.El ⊕ B.El × E.El) (A.El ⊕ A.El × D.El))
        _ ≤ (@«⊕».rel B A (B.prod E) (A.prod D) (flip R0) (Core.Rel.rprodMap (flip R0) (flip R1)) : _root_.Rel (B.El ⊕ B.El × E.El) (A.El ⊕ A.El × D.El)) := by rel_step [«⊕»] (viaConv.rel (A := A.sum (A.prod D)) (B := B.sum (B.prod E)) (@«⊕».rel A B (A.prod D) (B.prod E) R0 (Core.Rel.rprodMap R0 R1)) (@«⊕».rel B A (B.prod E) (A.prod D) (flip R0) (Core.Rel.rprodMap (flip R0) (flip R1))) (by rel_step [«⊕»] (fRefl.rel (A := A) (B := B) (D := D) (E := E) R0 R1)))

/-! A sibling's `X°` against a premise whose `°` `denSimp` pushed into a union, `(R ∪ S)°` read as `R° ∪ S°`: `unifyConv`
    takes `X := (R° ∪ S°)°`, which the reducible unifier cannot invert from `flip`. -/
private theorem convMeetLe_den {A B : Rel.Obj} {G : Rel.Lang.Tm A B} {H : Rel.Lang.Tm B A} (ρ : Rel.Lang.Val) :
    LE.le ((G.conv.meet H).den ρ) (H.den ρ) := inf_le_right

private theorem leHyp_den {A B : Rel.Obj} {G H : Rel.Lang.Tm A B} (ρ : Rel.Lang.Val)
    (h : LE.le (G.den ρ) (H.den ρ)) : LE.le (G.den ρ) (H.den ρ) := h

open Rel.Programs.prelude in
rel_program convUnion where
    theorem via(G : B ⟶ A, H : B ⟶ A) if G ⊑ H then G ⊑ H by leHyp_den
    theorem meetLe(X : A ⟶ B, Y : B ⟶ A) : X° ∩ Y ⊑ Y by convMeetLe_den
    lean theorem t' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel A.El B.El) (R2 : _root_.Rel B.El A.El) : (flip R0 ⊔ flip R1) ⊓ R2 ≤ R2 := calc
        ((flip R0 ⊔ flip R1) ⊓ R2 : _root_.Rel B.El A.El)
        _ ≤ (R2 : _root_.Rel B.El A.El) := by rel_step [] (via.rel (B := B) (A := A) ((flip R0 ⊔ flip R1) ⊓ R2) R2 (by rel_step [] (convUnion.meetLe.rel (A := A) (B := B) (R0 ⊔ R1) R2)))

/-! A law `cons X = Y` cited under `°`: the step spells `(cons X)°` as the elaborator does, `X° uncons` (`cons`'s
    `conv` row), which `calcMatch` reads by `Prim.den_conv`. -/
private theorem eqHyp_den {A B : Rel.Obj} {G H : Rel.Lang.Tm A B} (ρ : Rel.Lang.Val)
    (h : G.den ρ = H.den ρ) : G.den ρ = H.den ρ := h

open Rel.Programs.prelude in
rel_program convLaw where
    lean theorem t' {A B C : Obj} (R0 : _root_.Rel (List A.El) B.El) (R1 : _root_.Rel (A.El × List A.El) B.El) (R2 : _root_.Rel C.El B.El) (h1 : Relation.Comp (Core.Rel.graph fun p => p.1 :: p.2) R0 = R1) : Relation.Comp R2 (Relation.Comp (flip R0) (flip (Core.Rel.graph fun p => p.1 :: p.2))) = Relation.Comp R2 (flip R1) := calc
        (Relation.Comp R2 (Relation.Comp (flip R0) (flip (Core.Rel.graph fun p => p.1 :: p.2))) : _root_.Rel C.El (A.El × List A.El))
        _ = (Relation.Comp R2 (flip R1) : _root_.Rel C.El (A.El × List A.El)) := by rel_step [] h1

-- a bare `∋` on an array (`ran(sched ∋)`) keeps its plan: `sched` then the array's `∋`, no `elems`
open Rel.Programs.prelude in
rel_program memArr where
    obj N = 0…3
    sched : 1 ⟶ [N] ≜ Λ(⊤(1,N)) elems
    s : N ⟶ N ≜ ran(sched ∋)

/--
info: def Rel.Lang.EmbedTest.memArr.c.t3 : Tm Obj.one (Obj.atom QAtomicType.i64) :=
(Tm.call [] `_slot.2 none [] memArr.c.t2).comp Tm.mem
-/
#guard_msgs in #print Rel.Lang.EmbedTest.memArr.c.t3

-- The declaration supplies the outer container after the two memberships were composed.
rel_program setSurface where
    members : [P(A)] ⟶ P(A) ≜ Λ(∋ ∋)
    enumerate : [A] ⟶ [A] ≜ Λ(∋) elems
    both(R : A ⟶ B) : A×A ⟶ B×B ≜ R×R
    productMembers : P(A)×P(A) ⟶ P(A×A) ≜ Λ(both(∋))

example : setSurface.enumerate.body = Tm.lam Tm.mem := rfl
example : setSurface.members.body =
    Tm.comp (.lam (B := .atom .general) (.comp .mem (.comp (.prim elemsRow) .mem))) (.prim setifyRow) := rfl

-- a step's `by` says how its law is used: the tactic gets the law as `h` and the step as its goal, and nothing is searched
open Rel.Programs.prelude thm in
rel_program thmBy where
    theorem eq on x : two 𝟙 = two := calc
      two 𝟙
        := unit by exact h
      two
    theorem le on x : two 𝟙 ⊑ two := calc
      two 𝟙
        ⊑ := unit by exact h.le
      two

/-- error: line 372, col 5: t: step at line 375, col 7: Rel.Lang.EmbedTest.thm.proof.unit, by its tactic: Unknown identifier `nope` -/
#guard_msgs in
open Rel.Programs.prelude thm in
rel_program thmByFails where
    theorem t : two 𝟙 ⊑ two := calc
      two 𝟙
        ⊑ := unit by exact nope
      two

end Rel.Lang.EmbedTest

-- push-flip (`isRecipComb`) unfolds a `.rel` def under `°` when its head is a relator map: the heads are read off the
-- converse laws `@[relator]` generates, so the sum relator counts as the product one does, with no case of its own
/-- info: [Sum.LiftRel, Rel.Core.Rel.rprodMap] -/
#guard_msgs in run_meta Lean.logInfo m!"{(← Rel.Lang.Embed.relatorHeads).toList}"

-- `foldSet` reads each relator's spelling fold off the `relator_fold` label, not a list of names
/--
info: [Rel.Core.Rel.rpair_comp_eq_rprodMap,
 Rel.Core.Rel.rpair_fst_eq_rprodMap,
 Rel.Core.Rel.rpair_snd_eq_rprodMap,
 Rel.Core.Rel.junc_inl_inr_eq_liftRel]
-/
#guard_msgs in run_meta Lean.logInfo m!"{← Rel.Lang.Embed.relatorLabelled `relator_fold}"
