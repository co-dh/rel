module
public import Rel.Run.Lang.TmGen
public meta import Rel.Run.Lang.TmGen
@[expose] public section

/-! A table's readings (`Defs.read`, `Defs.dem`, `Defs.code`) compute each entry once, as compiled: on a chain of `n`
entries, each reading the next one twice, a reading the compiler turned back into a function runs `2^n` entries. -/

namespace Rel.Lang.TestHeld
open Lean Rel Rel.Lang

/-- Slot `k + 1` is `X ∪ X`, `X` the slot `k`. -/
meta def slotChain : Nat → Defs
  | 0 => []
  | 1 => [⟨slotName 0, [], [], .long, .long, .conv .zero⟩]
  | n + 2 => ⟨slotName (n + 1), [], [], .long, .long, .join (.slot n) (.slot n)⟩ :: slotChain (n + 1)

/-- The small allocations of `act`, which grow with the entries it runs. -/
meta def allocs (act : IO Unit) : IO Nat := do
  let h ← IO.getNumHeartbeats; act; return (← IO.getNumHeartbeats) - h

/-- Reads the last of `n` entries twice, the index through a cell so that the compiler cannot merge the two reads. -/
meta def readTwice {α : Type} (n : Nat) (get : Nat → α) : IO Unit := do
  let i ← IO.mkRef (n - 1)
  let a ← IO.mkRef (get (← i.get))
  a.set (get (← i.get))

/-- Four times the entries take at most eight times the allocations: linear, where `2^n` takes `2^(3n)`. -/
meta def linear (what : String) (run : Nat → IO Unit) : IO Unit := do
  let (a, b) := (← allocs (run 4), ← allocs (run 16))
  unless b ≤ 8 * a do
    throw (.userError s!"{what}: {a} allocations at 4 entries, {b} at 16: the reading is not held")

#eval linear "Defs.read" fun n => do
  let r : Calls fun _ _ => Nat := (slotChain n).read (fun _ _ => 0) fun e m => match e.c.slot? with
    | some (k + 1) => m (slotName k) [] .long .long + m (slotName k) [] e.A e.B
    | _ => 1
  readTwice n fun k => r (slotName k) [] .long .long

#eval linear "Defs.dem" fun n => do
  let d := (slotChain n).dem
  readTwice n fun k => d (slotName k) [] .long .long [] false

#eval linear "Defs.code" fun n => do
  let D := slotChain n
  if hw : Defs.wf D = true then
    let η := Code.ofDefs D hw
    readTwice n fun k => η.cl (slotName k) [] .long .long [] []
  else throw (.userError "slotChain is not Defs.wf")

-- `Pre.demBits`: asking 100 variables' bits walks the term no more often than asking one
#eval show IO Unit from do
  let x : Pre := (List.range 300).foldl (fun x _ => .conv x) (.var {} 7 (.base "ℕ") (.base "ℕ") (some false))
  let ask (n : Nat) : IO Unit := do
    let d := x.demBits
    for k in List.range n do discard <| IO.mkRef (d k)
  let (a, b) := (← allocs (ask 1), ← allocs (ask 100))
  unless b ≤ a + 5000 do throw (.userError s!"Pre.demBits: {a} allocations to ask one bit, {b} to ask 100: the list is not held")

-- the second read of a slot's code runs no entry
#eval show IO Unit from do
  let D := slotChain 16
  if hw : Defs.wf D = true then
    let η ← IO.mkRef (Code.ofDefs D hw)
    let η ← η.get
    let a ← allocs (readTwice 16 fun k => η.cl (slotName k) [] .long .long [] [])
    unless a ≤ 200 do throw (.userError s!"Defs.code: {a} allocations to read one slot twice: its code is built again")
  else throw (.userError "slotChain is not Defs.wf")


-- `Entry.cut`: a call of an entry with parameters read twice in a body is computed once, through the derived entry
-- `g._part` given `g`'s parameter and the call; a row's part (`dom x`, which `asc` reads by its form) stays inline;
-- a parameter read at two pairs of objects leaves the body whole and is reported (`Defs.uncut`)
#guard
  let fx : Tm .long .long := .arg (.call `f none []) (.var (A := .long) (B := .long) 1)
  let D : Defs := [⟨`g, [], [1], .long, .long, .join fx fx⟩, ⟨`f, [], [0], .long, .long, .var 0⟩]
  let (D', _) := Code.program D []
  Defs.wf D' && D'.any (·.c.part? == some `g) && Defs.uncut D == []
#guard
  let dx : Tm .long .long := .arg (.prim domRow) (.var (A := .long) (B := .long) 1)
  let D : Defs := [⟨`g, [], [1], .long, .long, .join dx dx⟩]
  (Code.program D []).1.length == 1
#guard
  let fx : Tm .long .long := .arg (.call `f none []) (.var (A := .long) (B := .long) 1)
  let D : Defs := [⟨`g, [], [1], .long, .long, .join (.join fx fx) (.join (.var 1) (.comp (.var (A := .long) (B := .one) 1) (.top (A := .one) .id)))⟩,
    ⟨`f, [], [0], .long, .long, .var 0⟩]
  (Code.program D []).1.length == 2 && Defs.uncut D == [(`g, "parameter 1 read at two pairs of objects")]

/-- The calls of `c` in `t`, its parts' included. -/
meta partial def callsOf (c : Name) : Res → Nat
  | ⟨_, _, t⟩ => (match t with | .call c' _ _ => if c' == c then 1 else 0 | _ => 0) + (t.parts.map (callsOf c)).sum

-- a part read inside a cut one and once more outside (`q` in `f(q)` twice and `g(q)` once) is cut in a second round:
-- `q` is computed once, so the numbered table calls `h` once
#guard
  let v : Tm .long .long := .var 1
  let q : Tm .long .long := .arg (.call `h none []) v
  let ap (c : Name) : Tm .long .long := .arg (.call c none []) q
  let id' (c : Name) : Entry := ⟨c, [], [0], .long, .long, .var 0⟩
  let D : Defs := [⟨`m, [], [1], .long, .long, .join (.join (ap `f) (ap `f)) (ap `g)⟩, id' `f, id' `g, id' `h]
  let (D', _) := Code.program D []
  Defs.wf D' && (D'.map fun e => callsOf `h ⟨_, _, e.t⟩).sum == 1 && Defs.uncut D' == []

end Rel.Lang.TestHeld
