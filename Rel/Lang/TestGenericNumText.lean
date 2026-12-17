import Rel.Programs.Frame

/-! The rows of `Rel.Lang.TestGenericNum` that test the text front end's generic elaboration: an object variable
    nothing fixes (in a `check`, at a `print`), and a float literal of a generic body read at an `i64` call, which
    Lean's elaborator answers itself in a `rel_module` (no `OfScientific` at `i64`). -/

namespace Rel.Lang.TestGenericNumText

-- a `check` is no definition: an object open in it is still refused
/-- error: line 17, col 12: in `Rel.Programs.prelude.length`: in `Rel.Programs.prelude.ran`: `dom` at this use: nothing here fixes its object variable 'A' (`dom` : A ⟶ A); give the use an expected type: a typed definition, a check against a typed term, or a composition that fixes A -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program openCheckT where
    obj K = {A,B,C}
    obj F : f64
    x : 1 ⟶ [K] ≜ {(∗,[A B C])}
    test x length $ F = {(∗,3.0)}

-- an object variable only the result names (dataframe request 10): each use's expected type puts an object at it,
-- a typed definition's or a check's other side, and the number checks run there (`Elab.settleUses`)
open Rel.Programs.prelude in
rel_program avgGG where
    obj Z
    avgG : [Z] ⟶ H ≜ ⟨sum $ H, length $ H⟩%

open Rel.Programs.prelude avgGG in
rel_program avgGT where
    obj N
    obj F : f64
    obj G : f64
    x : N ⟶ [Z] ≜ {(0,[1 2 3 4]),(1,[5])}
    m : N ⟶ F ≜ x avgG
    test m = {(0,2.5),(1,5.0)}
    test x avgG = m
    g : N ⟶ G ≜ x avgG
    test g = {(0,2.5),(1,5.0)}

-- by hand: (1+2+3+4)/4 = 2.5, 5/1 = 5


-- a use nothing fixes the variable at is refused, naming the variable, the definition and the use
/-- error: line 48, col 13: `avgG` at this use: nothing here fixes its object variable 'H' (`avgG` : [Z] ⟶ H); give the use an expected type: a typed definition, a check against a typed term, or a composition that fixes H -/
#guard_msgs in
open Rel.Programs.prelude avgGG in
rel_program avgGOpen where
    obj N
    x : N ⟶ [Z] ≜ {(0,[1 2 3 4])}
    print x avgG

open Rel.Programs.prelude in
rel_program litGG where
    inc(a : 1 ⟶ H) : 1 ⟶ H ≜ ⟨a, {(∗,0.5)}⟩plus

/-- error: line 60, col 10: `inc` at this call, where H is N: '0.5' is not an element of N, an object of i64 -/
#guard_msgs in
open Rel.Programs.prelude litGG in
rel_program litGN where
    obj N
    k : 1 ⟶ N ≜ {(∗,3)}
    test inc(k) = {(∗,3)}

end Rel.Lang.TestGenericNumText
