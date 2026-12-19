module

public import Rel.Programs.Knapsack.Compile
public meta import Rel.Programs.Knapsack.Compile

@[expose] public section

/-! The Rel language on B&dM's 0/1 knapsack (§8.4), the module `Programs.knapsack`: the specification `s`
    and its fold `p` against a brute force over `List.sublists` on the same items — the best value of each instance,
    and every printed packing within the capacity and of that value. -/

namespace Rel.Lang.TestKnapsack

open Rel Rel.Programs.knapsack

/-- The instances of `X`, `K = {a,b,c,d}` coded `0 … 3`, each its items `(value, weight)`. -/
def items : List (Int64 × List (Int64 × Int64)) :=
  [(0, [(6,5),(5,4),(4,6),(3,3)]), (1, [(7,4),(2,2),(9,8)]), (2, [(1,9)]), (3, [(5,5),(5,6),(5,4)])]

def cap : Int64 := 10
def value (xs : List (Int64 × Int64)) : Int64 := (xs.map (·.1)).foldl (· + ·) 0
def weight (xs : List (Int64 × Int64)) : Int64 := (xs.map (·.2)).foldl (· + ·) 0

/-- Every sublist, each element kept or dropped (core has no `List.sublists`). -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := sublists xs; r.map (x :: ·) ++ r

/-- The best value of an instance: the greatest total value among its sublists within the capacity. -/
def best (xs : List (Int64 × Int64)) : Int64 :=
  (((sublists xs).filter (weight · ≤ cap)).map value).foldl max 0

/-- The packings a definition of the module gives each instance. -/
def packs (t : Except String (Tab K Item.L)) : Option (List (Int64 × List (Int64 × Int64))) :=
  (t.map Tab.toList).toOption

/-- Every instance has a packing, and every packing is a selection of its items, within the capacity, of the best
    value; the number of packings of each instance is the number of best sublists up to order. -/
def agrees (t : Except String (Tab K Item.L)) : Bool := match packs t with
  | none => false
  | some ps => items.all fun (k, xs) =>
    let mine := (ps.filter (·.1 == k)).map (·.2)
    let bestL : List (List (Int64 × Int64)) :=
      ((sublists xs).filter fun ys => weight ys ≤ cap && value ys == best xs).map (·.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
    !mine.isEmpty && mine.all (fun ys => weight ys ≤ cap && value ys == best xs && ys.all xs.contains) &&
      mine.length == bestL.eraseDups.length

#guard items.map (best ·.2) == [11, 11, 1, 10]
#guard agrees prog.s
#guard agrees prog.p
-- instance d has two best packings: the specification is a relation
#guard (((packs prog.s).getD []).filter (·.1 == 3)).length == 2
-- the derived program: one best packing of each instance, among the specification's
#guard ((packs prog.knap).getD []).map (·.1) == [0, 1, 2, 3]
#guard ((packs prog.knap).getD []).all ((packs prog.s).getD []).contains

end Rel.Lang.TestKnapsack
