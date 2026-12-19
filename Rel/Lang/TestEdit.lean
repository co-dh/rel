module public import Rel.Programs.Edit.Compile public meta import Rel.Programs.Edit.Compile public import Rel.Programs.Edit public meta import Rel.Programs.Edit @[expose] public section

/-! The Rel language on B&dM's string edit (§9.2), the program `Programs.edit`: the specification
    `Λ(edit°) est(R)` on every pair of strings of length ≤ 1 over `{a,b}`, and the tabulation `mle`, their lengths
    against the edit-distance recursion on `List` below. -/

namespace Rel.Lang.TestEdit

open Rel.Programs.Edit

/-- The least length of an edit sequence of `(xs, ys)`, each of `cpy`, `del`, `ins` costing one: every
    operation that applies at the heads, the cheapest rest taken. A copy is one choice among three, not
    taken greedily, so this does not assume the note's derivation. -/
def cost : List Char → List Char → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | a :: xs, b :: ys =>
    let d := 1 + min (cost xs (b :: ys)) (cost (a :: xs) ys)
    if a = b then min d (1 + cost xs ys) else d

/-- A string of `A` (`a = 0`, `b = 1`) as characters. -/
def chars (s : List A.El) : List Char := s.map fun c => if c == 0 then 'a' else 'b'

/-- The pairs `D` holds, the strings of length ≤ 1 over `{a,b}`. -/
def pairs : List (List A.El × List A.El) :=
  let s : List (List A.El) := [[], [0], [1]]
  s.flatMap fun x => s.map (x, ·)

-- `mle` on `D`: one sequence per pair, of the recursion's length
#guard match prog.Dmle₁ with
  | .ok t => pairs.all (fun p => (t.toList.filter (·.1 == p)).length == 1) &&
      t.toList.all fun ((x, y), e) => e.length == cost (chars x) (chars y)
  | .error _ => false
-- the program's `test D mle ⊑ spec` and `test D mle length 𝟙(N) = (spec length 𝟙(N))`, and its `print spec length 𝟙(N)`:
-- every pair has shortest sequences, each of the recursion's length, and `mle`'s is one of them
#guard match prog.Dmle₁, prog.spec₁ with
  | .ok m, .ok s => pairs.all (fun p => s.toList.any (·.1 == p)) &&
      s.toList.all (fun ((x, y), e) => e.length == cost (chars x) (chars y)) && m.toList.all s.toList.contains
  | _, _ => false

-- the program's second `print`: the shortest sequences of the pairs of one-letter strings
#eval (prog.spec₁.map fun t => t.toList.filter fun ((x, y), _) => x.length == 1 && y.length == 1).toOption

end Rel.Lang.TestEdit
