module public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean @[expose] public section

rel_module

/-! # The Wumpus world

The views of one knowledge base (KB): `V` visited, `B` breeze, `S` stench, each a coreflexive on the cells;
`R ≫ (𝟙 - X)` keeps the rows of `R` whose value is not in `X`. The KB after each step of the route is a family
`N ⟶ C×C`, and `next⟪V, B, S⟫` applies `next` to it step by step (§e). -/

namespace Rel.Programs.wumpus
open Rel Rel.Prog Rel.Prelude

/-- The cells `[x,y]`, `x, y ∈ 1…4`, coded `4(x-1)+(y-1)`: the universe must be a range, and every code in it a
    cell, or a left division `R \ C.U` reaches a code that is no cell. -/
abbrev C : Obj := Obj.long
def C.U : C ⟶ C := range 0 15
/-- The steps of the route. -/
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5

/-- Each cell to the next along a column or a row. -/
def a : C ⟶ C := {(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(0,4),(4,8),(8,12),(1,5),(5,9),(9,13),(2,6),(6,10),(10,14),(3,7),(7,11),(11,15)}
/-- The cells beside each cell. -/
def adj : C ⟶ C := a ⊔ a°

/-- The rows whose key has one value. -/
def uniq {A : Obj} (R : A ⟶ C) : A ⟶ C := R ⊓ R° \ C.U
def noB (V B : C ⟶ C) : C ⟶ C := V ≫ (𝟙 - B)
def noPit (V B : C ⟶ C) : C ⟶ C := V ⊔ ran (noB V B ≫ adj)
def cand (V B : C ⟶ C) : C ⟶ C := B ≫ adj ≫ (𝟙 - noPit V B)
def pit (V B : C ⟶ C) : C ⟶ C := ran (uniq (cand V B))
def noS (V S : C ⟶ C) : C ⟶ C := V ≫ (𝟙 - S)
def noW (V S : C ⟶ C) : C ⟶ C := V ⊔ ran (noS V S ≫ adj)
/-- The cells beside every stench. -/
def wmay (S : C ⟶ C) : Obj.one ⟶ C := ((S ≫ ⊤) \ adj) ≫ C.U
def wcand (V S : C ⟶ C) : Obj.one ⟶ C := wmay S ≫ (𝟙 - noW V S)
def wumpusCell (V S : C ⟶ C) : C ⟶ C := ran (uniq (wcand V S))
def noWumpus (V S : C ⟶ C) : C ⟶ C := C.U - ran (wcand V S)
def safe (V B S : C ⟶ C) : C ⟶ C := noPit V B ⊓ noWumpus V S
def frontier (V : C ⟶ C) : C ⟶ C := ran (V ≫ adj) ≫ (𝟙 - V)
def next (V B S : C ⟶ C) : C ⟶ C := frontier V ⊓ safe V B S

/-! The world and the route walked through it. -/

def pits : C ⟶ C := {(8,8),(10,10),(15,15)}
/-- The wumpus. -/
def w : C ⟶ C := {(2,2)}
/-- The gold. -/
def g : C ⟶ C := {(6,6)}
/-- The cell of each step. -/
def route : N ⟶ C := {(0,0),(1,4),(2,0),(3,1),(4,5),(5,6)}

/-- The KB after each step, a family `N ⟶ C×C`: the route's cells up to step `k` where the percept `p` held. -/
def K (p : C ⟶ C) : N ⟶ C × C := ((route ≫ p)° ≫ leq N.U)° ≫ ⟨𝟙, 𝟙⟩
def V : N ⟶ C × C := K 𝟙
/-- Breeze beside a pit. -/
def B : N ⟶ C × C := K (pull adj pits)
/-- Stench beside the wumpus. -/
def S : N ⟶ C × C := K (pull adj w)
/-- Glitter on the gold. -/
def G : N ⟶ C × C := K g
/-- The safe unvisited cells beside the visited ones, after each step. -/
def nx : N ⟶ C × C := next⟪V, B, S⟫

end Rel.Programs.wumpus
