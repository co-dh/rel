import Rel.Lang.Test.Common

namespace Rel.Lang.Test

open Tab Rel.Lang Rel

/-- `plan`'s moves in the order of their step. -/
def moves (gs : List (String × Gen.Gv)) : Option (List (Int64 × Int64)) :=
  (get gs "plan" .long XX).bind fun R => R.canon.toOption.map fun C =>
    (C.toList.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)

open Rel.Programs.prelude Programs.blocks in
rel_program given where
    qR : P(X×X) ⟶ X×X ≜ QR(∋)
    qM : P(X×X) ⟶ X×X ≜ QM(∋)
    qF : P(X×X) ⟶ X×X ≜ Qc⇝
    qh : P(X×X) ⟶ P(X×X) ≜ Qh(∋)

-- the program with the start state and the goal replaced
rel_program table from Programs.blocks where
    S₀ : X ⟶ X ≜ {(A,A),(B,B),(C,C)}
    G : X ⟶ X ≜ {(A,B),(B,C)}
rel_program cycle from Programs.blocks where
    S₀ : X ⟶ X ≜ {(A,A),(B,B),(C,C)}
    G : X ⟶ X ≜ {(A,B),(B,A)}

open Rel.Programs.prelude Programs.blocks in
rel_program printPlan where
    print plan

-- the file's own `check plan = …` holds and it prints nothing; `plan` printed here is the move list below
#guard Programs.blocks.prints == [] && given.prints == []
#guard printPlan.prints == ["plan = {(0, (C, C)), (1, (B, C)), (2, (A, B))}"]
#guard moves Programs.blocks.expanded == some [(2, 2), (1, 2), (0, 1)]
#guard moves table.expanded == some [(1, 2), (0, 1)]
#guard moves cycle.expanded == some []

/-! The elaborated definitions, as sets, on the reachable states. -/

/-- A state `P(X×X)`, read as the ascending list of its members. -/
abbrev Ps : Obj := .set XX

/-- The definition `n` of `given` or of the program it extends at `P(X×X) ⟶ B` holds the rows `xs` (a state as its
    members, a target read through `g`), whatever their order and multiplicity. -/
def rowsAre {B : Obj} {D : Type} [BEq D] (n : String) (g : B.El → D) (xs : List (List XX.El × D)) : Bool :=
  match get (given.expanded ++ Programs.blocks.expanded) n Ps B with
  | some R => let ys := R.toList.map fun p => ((p.1 : Ps.El).1, g p.2); ys.all xs.contains && xs.all ys.contains
  | none => false

/-- The 13 states reachable from `S₀`. -/
def reach : List (List XX.El) := [[(0, 0), (1, 1), (2, 0)], [(0, 0), (1, 2), (2, 0)], [(0, 0), (1, 1), (2, 1)],
  [(0, 0), (1, 1), (2, 2)], [(0, 2), (1, 1), (2, 1)], [(0, 1), (1, 1), (2, 2)], [(0, 2), (1, 1), (2, 2)],
  [(0, 0), (1, 0), (2, 2)], [(0, 0), (1, 2), (2, 2)], [(0, 1), (1, 1), (2, 0)], [(0, 2), (1, 0), (2, 2)],
  [(0, 0), (1, 0), (2, 1)], [(0, 1), (1, 2), (2, 2)]]

#guard rowsAre (B := Ps) "Q" (·.1) (reach.map fun s => (s, s))
#guard rowsAre (B := XX) "qR" id [([(0, 0), (1, 1), (2, 0)], 2, 0), ([(0, 0), (1, 2), (2, 0)], 1, 2),
  ([(0, 0), (1, 2), (2, 0)], 2, 0), ([(0, 0), (1, 1), (2, 1)], 2, 1), ([(0, 2), (1, 1), (2, 1)], 0, 2),
  ([(0, 2), (1, 1), (2, 1)], 2, 1), ([(0, 1), (1, 1), (2, 2)], 0, 1), ([(0, 2), (1, 1), (2, 2)], 0, 2),
  ([(0, 0), (1, 0), (2, 2)], 1, 0), ([(0, 0), (1, 2), (2, 2)], 1, 2), ([(0, 1), (1, 1), (2, 0)], 0, 1),
  ([(0, 1), (1, 1), (2, 0)], 2, 0), ([(0, 2), (1, 0), (2, 2)], 0, 2), ([(0, 2), (1, 0), (2, 2)], 1, 0),
  ([(0, 0), (1, 0), (2, 1)], 1, 0), ([(0, 0), (1, 0), (2, 1)], 2, 1), ([(0, 1), (1, 2), (2, 2)], 0, 1),
  ([(0, 1), (1, 2), (2, 2)], 1, 2)]
#guard rowsAre (B := Ps) "qh" (·.1) [([(0, 1), (1, 2), (2, 2)], [(0, 1), (1, 2), (2, 2)])]

/-! The parser on each line of `Programs.blocks`: every composite and infix term in parentheses, as the note reads the
    formula (§c), not as the parser happens to print it. -/

#guard Programs.blocks.filterMap reading == [
    ("S₀", "{(C, A), (A, A), (B, B)}"),
    ("G", "{(A, B), (B, C)}"),
    ("R", "(S ∩ ∼𝟙)"),
    ("M", "∼((R(S)° ⊤) ∪ (⊤ R(S)))"),
    ("S'", "((S ∩ ∼(p ⊤)) ∪ p)"),
    ("h", "G ⊑ S"),
    ("c", "⟨𝟙, M(∋)⟩"),
    ("⇝", "S'((π₁ ∋), π₂)"),
    ("t", "(c Λ(⇝))"),
    ("s₀", "ran(Λ((⊤(X, X) ⟨𝟙, S₀⟩)))"),
    ("r", "((dom(s₀) Λ(⊤)) elems)"),
    ("steps", "ran((r ⦇[⟨D, ((D ⊤) {(0, 0)})⟩, (π₁ ∪ (π₁ ⟨(π₁ B), (π₂ succ)⟩))]⦈))"),
    ("Q", "ran((steps(s₀, t) π₁))"),
    ("H", "(Q h(∋))"),
    ("C", "steps(H, (Q t)°)"),
    ("W", "((C π₁)° (C π₂))"),
    ("δ", "((Λ(W) elems) est(≤))"),
    ("K", "((Q c) dom((((Λ(⇝) δ) succ) ∩ (π₁ δ))))"),
    ("≼", "(((π₁ <) π₁°) ∪ ((π₁ π₁°) ∩ ((π₂ ≤) π₂°)))"),
    ("σ", "((Λ((K π₂)) elems) est(≼))"),
    ("nx", "(⟨dom(σ), σ⟩ Λ(⇝))"),
    ("Z", "steps(s₀, nx)"),
    ("ζ", "((Z π₂)° (Z π₁))"),
    ("plan", "(ζ σ)"),
    ("test", "plan = {(0, (C, C)), (1, (B, C)), (2, (A, B))}")]


end Rel.Lang.Test
