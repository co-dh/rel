module public import Rel.Programs.Wumpus.Compile public meta import Rel.Programs.Wumpus.Compile public import Rel.Programs.Wumpus public meta import Rel.Programs.Wumpus @[expose] public section

rel_module

/-! The Wumpus world's views, `Rel.Programs.wumpus`: each view of the knowledge base after every step of the route is a
    family `f⟪V, …⟫` over the steps `N`, checked by value against the design page's tables (a cell `xy` as its code
    `4(x-1)+(y-1)`); `frontier` has none, as `frontier.den` describes it. Five namespaces, one `#rel_compile` each,
    because one command over more families exceeds the heartbeat limit. -/

namespace Rel.TestWumpus.breeze
open Rel Rel.Prog Rel.Prelude Rel.Programs.wumpus

def noB' : N ⟶ C × C := noB⟪V, B⟫
def noPit' : N ⟶ C × C := noPit⟪V, B⟫
def cand' : N ⟶ C × C := cand⟪V, B⟫
def pit' : N ⟶ C × C := pit⟪V, B⟫

#rel_compile given

#guard (given.noB'.map fun R => R.toList).toOption.any fun l =>
  l.length == 11 && ([(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (3, 1, 1), (4, 0, 0), (4, 1, 1), (4, 5, 5), (5, 0, 0), (5, 1, 1), (5, 5, 5)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (given.noPit'.map fun R => R.toList).toOption.any fun l =>
  l.length == 28 && ([(0, 0, 0), (0, 1, 1), (0, 4, 4), (1, 0, 0), (1, 1, 1), (1, 4, 4), (2, 0, 0), (2, 1, 1), (2, 4, 4), (3, 0, 0), (3, 1, 1), (3, 2, 2), (3, 4, 4), (3, 5, 5), (4, 0, 0), (4, 1, 1), (4, 2, 2), (4, 4, 4), (4, 5, 5), (4, 6, 6), (4, 9, 9), (5, 0, 0), (5, 1, 1), (5, 2, 2), (5, 4, 4), (5, 5, 5), (5, 6, 6), (5, 9, 9)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (given.cand'.map fun R => R.toList).toOption.any fun l =>
  l.length == 9 && ([(1, 4, 5), (1, 4, 8), (2, 4, 5), (2, 4, 8), (3, 4, 8), (4, 4, 8), (5, 4, 8), (5, 6, 7), (5, 6, 10)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (given.pit'.map fun R => R.toList).toOption.any fun l =>
  l.length == 3 && ([(3, 8, 8), (4, 8, 8), (5, 8, 8)] : List (Int64 × Int64 × Int64)).all l.contains

end Rel.TestWumpus.breeze

namespace Rel.TestWumpus.stench
open Rel Rel.Prog Rel.Prelude Rel.Programs.wumpus

def noS' : N ⟶ C × C := noS⟪V, S⟫
def noW' : N ⟶ C × C := noW⟪V, S⟫

#rel_compile given

#guard (given.noS'.map fun R => R.toList).toOption.any fun l =>
  l.length == 13 && ([(0, 0, 0), (1, 0, 0), (1, 4, 4), (2, 0, 0), (2, 4, 4), (3, 0, 0), (3, 4, 4), (4, 0, 0), (4, 4, 4), (4, 5, 5), (5, 0, 0), (5, 4, 4), (5, 5, 5)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (given.noW'.map fun R => R.toList).toOption.any fun l =>
  l.length == 32 && ([(0, 0, 0), (0, 1, 1), (0, 4, 4), (1, 0, 0), (1, 1, 1), (1, 4, 4), (1, 5, 5), (1, 8, 8), (2, 0, 0), (2, 1, 1), (2, 4, 4), (2, 5, 5), (2, 8, 8), (3, 0, 0), (3, 1, 1), (3, 4, 4), (3, 5, 5), (3, 8, 8), (4, 0, 0), (4, 1, 1), (4, 4, 4), (4, 5, 5), (4, 6, 6), (4, 8, 8), (4, 9, 9), (5, 0, 0), (5, 1, 1), (5, 4, 4), (5, 5, 5), (5, 6, 6), (5, 8, 8), (5, 9, 9)] : List (Int64 × Int64 × Int64)).all l.contains

end Rel.TestWumpus.stench

namespace Rel.TestWumpus.wmay
open Rel Rel.Prog Rel.Prelude Rel.Programs.wumpus

def wmay' : N ⟶ Obj.one × C := wmay⟪S⟫
def wcand' : N ⟶ Obj.one × C := wcand⟪V, S⟫

#rel_compile given

#guard (given.wmay'.map fun R => R.toList.map fun (i, _, b) => (i, b)).toOption.any fun l =>
  l.length == 56 && ([(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (3, 0), (3, 2), (3, 5), (4, 0), (4, 2), (4, 5), (5, 2), (5, 5)] : List (Int64 × Int64)).all l.contains
#guard (given.wcand'.map fun R => R.toList.map fun (i, _, b) => (i, b)).toOption.any fun l =>
  l.length == 38 && ([(0, 2), (0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (1, 2), (1, 3), (1, 6), (1, 7), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (2, 2), (2, 3), (2, 6), (2, 7), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (3, 2), (4, 2), (5, 2)] : List (Int64 × Int64)).all l.contains

end Rel.TestWumpus.wmay

namespace Rel.TestWumpus.wumpus
open Rel Rel.Prog Rel.Prelude Rel.Programs.wumpus

def wumpus' : N ⟶ C × C := wumpusCell⟪V, S⟫
def noWumpus' : N ⟶ C × C := noWumpus⟪V, S⟫

#rel_compile given

#guard (given.wumpus'.map fun R => R.toList).toOption.any fun l =>
  l.length == 3 && ([(3, 2, 2), (4, 2, 2), (5, 2, 2)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (given.noWumpus'.map fun R => R.toList).toOption.any fun l =>
  l.length == 58 && ([(0, 0, 0), (0, 1, 1), (0, 4, 4), (1, 0, 0), (1, 1, 1), (1, 4, 4), (1, 5, 5), (1, 8, 8), (2, 0, 0), (2, 1, 1), (2, 4, 4), (2, 5, 5), (2, 8, 8), (3, 0, 0), (3, 1, 1), (3, 3, 3), (3, 4, 4), (3, 5, 5), (3, 6, 6), (3, 7, 7), (3, 8, 8), (3, 9, 9), (3, 10, 10), (3, 11, 11), (3, 12, 12), (3, 13, 13), (3, 14, 14), (3, 15, 15), (4, 0, 0), (4, 1, 1), (4, 3, 3), (4, 4, 4), (4, 5, 5), (4, 6, 6), (4, 7, 7), (4, 8, 8), (4, 9, 9), (4, 10, 10), (4, 11, 11), (4, 12, 12), (4, 13, 13), (4, 14, 14), (4, 15, 15), (5, 0, 0), (5, 1, 1), (5, 3, 3), (5, 4, 4), (5, 5, 5), (5, 6, 6), (5, 7, 7), (5, 8, 8), (5, 9, 9), (5, 10, 10), (5, 11, 11), (5, 12, 12), (5, 13, 13), (5, 14, 14), (5, 15, 15)] : List (Int64 × Int64 × Int64)).all l.contains

end Rel.TestWumpus.wumpus

namespace Rel.TestWumpus.safe
open Rel Rel.Prog Rel.Prelude Rel.Programs.wumpus

def safe' : N ⟶ C × C := safe⟪V, B, S⟫

#rel_compile given

#guard (given.safe'.map fun R => R.toList).toOption.any fun l =>
  l.length == 25 && ([(0, 0, 0), (0, 1, 1), (0, 4, 4), (1, 0, 0), (1, 1, 1), (1, 4, 4), (2, 0, 0), (2, 1, 1), (2, 4, 4), (3, 0, 0), (3, 1, 1), (3, 4, 4), (3, 5, 5), (4, 0, 0), (4, 1, 1), (4, 4, 4), (4, 5, 5), (4, 6, 6), (4, 9, 9), (5, 0, 0), (5, 1, 1), (5, 4, 4), (5, 5, 5), (5, 6, 6), (5, 9, 9)] : List (Int64 × Int64 × Int64)).all l.contains

end Rel.TestWumpus.safe

namespace Rel.TestWumpus
open Rel Rel.Programs.wumpus

#guard (prog.V.map fun R => R.toList).toOption.any fun l =>
  l.length == 17 && ([(0, 0, 0), (1, 0, 0), (1, 4, 4), (2, 0, 0), (2, 4, 4), (3, 0, 0), (3, 1, 1), (3, 4, 4), (4, 0, 0), (4, 1, 1), (4, 4, 4), (4, 5, 5), (5, 0, 0), (5, 1, 1), (5, 4, 4), (5, 5, 5), (5, 6, 6)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (prog.B.map fun R => R.toList).toOption.any fun l =>
  l.length == 6 && ([(1, 4, 4), (2, 4, 4), (3, 4, 4), (4, 4, 4), (5, 4, 4), (5, 6, 6)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (prog.S.map fun R => R.toList).toOption.any fun l =>
  l.length == 4 && ([(3, 1, 1), (4, 1, 1), (5, 1, 1), (5, 6, 6)] : List (Int64 × Int64 × Int64)).all l.contains
#guard (prog.G.map fun R => R.toList).toOption.any fun l =>
  l.length == 1 && ([(5, 6, 6)] : List (Int64 × Int64 × Int64)).all l.contains

end Rel.TestWumpus
