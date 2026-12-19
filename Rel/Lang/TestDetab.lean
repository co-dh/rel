module

public import Rel.Programs.Detab.Compile
public meta import Rel.Programs.Detab.Compile

@[expose] public section

/-! B&dM §10.2 detab-entab, the module `Rel.Programs.Detab`: its `detab` and derived `entab` against a direct
    `detab` on lists and a brute-force shortest preimage. -/

namespace Rel.Lang.TestDetab

open Rel.Programs.Detab

/-- The tab width, the program's `m`. -/
def n : Nat := 4

/-- The column a string ends at: the characters since the last `NL`. -/
def col (xs : List Ch.El) : Nat := (xs.reverse.takeWhile (· ≠ Ch.NL)).length

/-- `detab`, character by character from the left: a tab pads with blanks to the next multiple of `n`. -/
def detabL (xs : List Ch.El) : List Ch.El :=
  xs.foldl (fun out c => if c = Ch.TB then out ++ List.replicate (n - col out % n) Ch.BL else out ++ [c]) []

/-- Every string of length at most `k` over the characters `cs`. -/
def strings (cs : List Ch.El) : Nat → List (List Ch.El)
  | 0 => [[]]
  | k + 1 => [] :: (strings cs k).flatMap fun s => cs.map (s ++ [·])

/-- The shortest strings `detabL` takes to `y`, by trying every string no longer than `y` over `y`'s characters
    and the tab: `detab` never shortens and copies every character but the tab. -/
def shortest (y : List Ch.El) : List (List Ch.El) :=
  let ps := (strings ((Ch.TB :: y).eraseDups) y.length).filter (detabL · == y)
  let k := (ps.map List.length).foldl min y.length
  ps.filter (·.length == k)

-- the note's run: detab of ab, a tab, c d; the reference has q's two shortest preimages
#guard match prog.xDetab with
  | .ok t => t.toList.map (·.2) == [detabL [Ch.a, Ch.b, Ch.TB, Ch.c, Ch.BL, Ch.d]]
  | .error _ => false
#guard (shortest [Ch.a, Ch.a, Ch.a, Ch.BL, Ch.a]).length == 2
-- the program gives one shortest preimage of each detab output
#guard [(prog.xEntab, detabL [Ch.a, Ch.b, Ch.TB, Ch.c, Ch.BL, Ch.d]), (prog.pEntab, [Ch.a, Ch.BL, Ch.BL, Ch.BL]),
    (prog.qEntab, [Ch.a, Ch.a, Ch.a, Ch.BL, Ch.a]), (prog.yEntab, List.replicate 5 Ch.BL)].all fun (r, y) =>
  match r with
  | .ok t => match t.toList with | [((), s)] => (shortest y).contains s | _ => false
  | .error _ => false

end Rel.Lang.TestDetab
