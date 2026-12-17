import Rel.Lang.Test.Common

/-! The rows of `Rel.Lang.Test.Literals` that read the `rel_program` text front end: its errors (`errAt`), its printer
    and reader (`print`, `trips`, `typesOf`), the object it infers for an empty array or a word two objects hold, a
    failing `test`, the shared number object of an unlisted word and a literal outside a range. In a `rel_module` a
    literal is a Lean term typed by its ascription, so none of these has a form there. -/

namespace Rel.Lang.Test.LiteralsText

open Tab Rel.Lang Rel.Alg Rel Rel.Lang.Test

#eval errAt "obj X = {A,B}\nLs ≜ {((A,B),A),(A,B)}\n" 2 "nest alike"

/-! Declared types (§e). -/

-- a body that is not the declared type; a definition with none, told the type it has
#eval errAt "obj X = {A,B}\nobj N = 0…1\nf : X ⟶ N ≜ 𝟙(X)\n" 3 "`f` is declared X ⟶ N, but its body is X ⟶ X"
#eval errAt "obj X = {A,B}\nf ≜ 𝟙(X)\n" 2 "`f` has no type; it is f : X ⟶ X"
#eval errAt "obj X = {A,B}\nf(R : X ⟶ X) ≜ R°\n" 2 "`f` has no type; it is f(R : X ⟶ X) : X ⟶ X"
-- `typesOf` prints each definition's head as it is declared
def heads : List String := ["f : X ⟶ X", "g(R : A ⟶ B) : B ⟶ A", "_≼_(R : A ⟶ B, S : B ⟶ C) : A ⟶ C"]
def headsSrc : String := "obj X = {A,B}\n" ++
  String.join ((heads.zip ["𝟙", "R°", "R S"]).map fun (h, b) => s!"{h} ≜ {b}\n")
#eval do
  let p ← match ← readIn (preludeScope) headsSrc with | .ok p => pure p | .error e => throwError "{e}"
  match ← Lean.Elab.Command.liftTermElabM (typesOf (some p)).run with
  | .ok ts => unless ts == heads do throwError "the heads print as {ts}"
  | .error e => throwError "{e}"
#eval errAt "obj X = {A,B}\nh(S : X ⟶ X) : X ⟶ X ≜ 𝟙 ⊑ S\n" 2 "the test `h` has no type of its own"

-- the printer and reader of array literals: each literal printed as it is read
open Rel.Programs.prelude in
rel_program arrs where
    obj N = -3…9
    obj K = {a,b}
    print {(a b,1)}
    print {(∗,(1,2) (3,4))}
    print {(∗,[1] [2 3])}
    print {((a,1 2),[3])}
    print {(a,-1 2),(b,[])}
    print {(∗,[1 2] [])}
    print {(3 1 2,a b)}
    print {(∗,[[]] [[1]])}

#guard printed arrs.prints == ["{(a b, 1)}", "{(∗, (1, 2) (3, 4))}", "{(∗, [1] [2 3])}",
  "{((a, 1 2), [3])}", "{(a, -1 2), (b, [])}", "{(∗, [1 2] [])}", "{(3 1 2, a b)}", "{(∗, [[]] [[1]])}"]
-- a printed literal reads back as itself
#eval trips ["{(∗, 3 1 2)}", "{(∗, [1] [2 3])}", "{((a, 1 2), [3])}", "{(b, [])}", "{(∗, (1, 2) (3, 4))}"]
-- an element position whose arrays are all empty, a word in no object, rows nesting differently, a comma
def arrE : String := "obj N = 0…9\n"
def emptyErr : String := "the object of [] cannot be read off an empty array: write nil(A,[O])"
-- nothing determines the object: the error at the literal
#eval errAt (arrE ++ "print {(∗,[])}\n") 2 emptyErr (col := some 7)
#eval errAt (arrE ++ "print {(∗,[[]] [])}\n") 2 emptyErr (col := some 7)
#eval errAt (arrE ++ "print {(∗,[])} ∪ {(∗,[])}\n") 2 emptyErr (col := some 7)
-- an untyped definition names the type its body has, the object left open a variable
#eval errAt (arrE ++ "e ≜ {(∗,[])}\n") 2 "`e` has no type; it is e : 1 ⟶ [A]"
-- the context determines it (§c): the other side of a check, the other operand, the declared type, the
-- composition, the pair
open Rel.Programs.prelude in
rel_program arrCtx where
    obj N = 0…9
    obj K = {a,b}
    e : 1 ⟶ [N] ≜ nil
    x : 1 ⟶ [N] ≜ {(∗,1 2)}
    test e = {(∗,[])}
    test {(∗,[])} = e
    test e ⊑ {(∗,[])}
    test x ∪ {(∗,[])} = {(∗,1 2),(∗,[])}
    test x ∩ {(∗,[])} = 𝟘(1,[N])
    test x − {(∗,[])} = x
    d : 1 ⟶ [N] ≜ {(∗,[])}
    test d = e
    nn : 1 ⟶ [[N]] ≜ {(∗,[[]])}
    test nn = ⟨e,nil⟩cons
    c : 1 ⟶ N ≜ {(∗,[])}{([],3),([1],4)}
    test c = {(∗,3)}
    test ⟨{(∗,[])},{(∗,a)}⟩ = ⟨e,{(∗,a)}⟩
    test {(∗,[] [3])} = ⟨e,⟨{(∗,[3])},nil⟩cons⟩cons
    print d
    print nn
#guard printed arrCtx.prints == ["{(∗, [])}", "{(∗, [[]])}"]
-- words two objects hold: open too, fixed by the context, else the error at the literal
def twoObjs : String := "obj A = {a,b}\nobj B = {a,c}\n"
open Rel.Programs.prelude in
rel_program twoObjsX where
    obj A = {a,b}
    obj B = {a,c}
    x : A ⟶ B ≜ {(a,a)}
    print x
#guard printed twoObjsX.prints == ["{(a, a)}"]
#eval errAt (twoObjs ++ "print {(a,c)}\n") 3 "the elements [a] are in [B, A]; write the literal after its object" (col := some 7)
-- a wrong expectation is a failed check, not an object error
/-- error: rel_program Rel.Lang.Test.LiteralsText.wrongCheck: line 100, col 5: claim failed: x = {(∗, 1 2)}, {(∗, [])} = {(∗, [])} -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program wrongCheck where
    obj N = 0…9
    x : 1 ⟶ [N] ≜ {(∗,1 2)}
    test x = {(∗,[])}
-- `test` is decided by the run as a `check` is: it holds here, and a wrong one is an error
open Rel.Programs.prelude in
rel_program testHolds where
    obj N = 0…9
    x : 1 ⟶ [N] ≜ {(∗,1 2)}
    test x = {(∗,1 2)}
/-- error: rel_program Rel.Lang.Test.LiteralsText.testFails: line 113, col 5: claim failed: x = {(∗, 1 2)}, {(∗, [])} = {(∗, [])} -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program testFails where
    obj N = 0…9
    x : 1 ⟶ [N] ≜ {(∗,1 2)}
    test x = {(∗,[])}
-- integer words no declared object holds take the one shared unlisted number object (`litBase`, as `at(k)`'s)
open Rel.Programs.prelude in
rel_program defaulted where
    obj N = 0…9
    print {(∗,1 12)}
#guard defaulted.prints == ["{(∗, 1 12)} = {(∗, 1 12)}"]
#eval errAt (arrE ++ "e ≜ {(∗,1 2),(∗,3)}\n") 2
  "the rows of a literal nest alike: found 3, expected the form of 1 2"
#eval errAt (arrE ++ "e ≜ {(∗,(1,2) 3)}\n") 2 "the rows of a literal nest alike: found 3, expected the form of (1, 2)"

#eval errAt "obj X = {A}\nobj Z = 3…-3\n" 2 "the range 3…-3 is empty: -3 is below 3" (col := some 11)
open Rel.Programs.prelude in
rel_program outRange where
    obj Z = -3…3
    print {(-4,0)}
#guard outRange.prints == ["{(-4, 0)} = {(-4, 0)}"]
#eval trips ["{(A, -1)}", "{((-1, B), -20)}", "R − S"]


end Rel.Lang.Test.LiteralsText
