module
public import Rel.Run.Lang.TmGen
public meta import Rel.Run.Lang.TmGen
@[expose] public section

/-! A table's readings (`Defs.read`, `Defs.dem`, `Defs.code`) compute each entry once, as compiled: on a chain of `n`
entries, each reading the next one twice, a reading the compiler turned back into a function runs `2^n` entries. -/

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

/-- One entry's value, counted in `runs`. -/
meta unsafe def counted (runs : IO.Ref Nat) (e : Entry) (m : Calls fun _ _ => Nat) : Nat :=
  match unsafeIO (runs.modify (· + 1)), e.c.slot? with
  | .ok _, some (k + 1) => m (slotName k) [] .long .long + m (slotName k) [] e.A e.B
  | _, _ => 1

/-- `Defs.read`: `n` entries, `n` runs, however often it is read. -/
meta unsafe def readRuns : IO Unit := do
  for n in [4, 16, 64] do
    let runs ← IO.mkRef 0
    let r : Calls fun _ _ => Nat := (slotChain n).read (fun _ _ => 0) (counted runs)
    readTwice n fun k => r (slotName k) [] .long .long
    let c ← runs.get
    unless c == n do throw (.userError s!"Defs.read: {n} entries, {c} entry runs, expected {n}: the reading is not held")

#eval readRuns

/-- Four times the entries take at most eight times the allocations: linear, where `2^n` takes `2^(3n)`. -/
meta def linear (what : String) (run : Nat → IO Unit) : IO Unit := do
  let (a, b) := (← allocs (run 4), ← allocs (run 16))
  unless b ≤ 8 * a do
    throw (.userError s!"{what}: {a} allocations at 4 entries, {b} at 16: the reading is not held")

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
