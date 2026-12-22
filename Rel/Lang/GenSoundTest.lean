module public import Rel.Lang.GenSound
public import Rel.Run.Lang.Embed
public import Rel.Lang.AllPrograms
public import Rel.ObjOrder public meta import Rel.Lang.GenSound public meta import Rel.Run.Lang.Embed public meta import Rel.Lang.AllPrograms public meta import Rel.ObjOrder @[expose] public section

/-! `Tm.gen_sound` is not vacuous: each registered program re-read (`Expand.read`, at the homes and scope the
    registry recorded), the definitions whose code has no error table (`Tm.hasCode`) counted, and four of them, from a
    one-row literal to a definition of several hundred nodes, required to be among them. -/

namespace Rel.Lang.GenSoundTest

open Lean Elab Command Rel.Lang Rel.Lang.Embed
open Rel.Lang.Expand (reread)

run_cmd do
  let reg := Expand.relRegistry.getState (← getEnv)
  -- `call?` throws unless each key registered again has its first registration's body
  let _ ← liftTermElabM reg.call?
  logInfo m!"{(reg.again.map (·.key)).toList.eraseDups.length} keys registered more than once \
    ({reg.again.size} registrations after the first), each the same definition as its first"
  -- every definition: each program's, and each one elaborated once, by its constant: the registry's (which the
  -- re-read finds, so builds no other) and any the re-read builds
  -- each with the call table it reads its calls in (`Tm.hasCode`): its program's; a registered definition no program
  -- re-read reads every program's, each key the one body `call?` checked
  let mut defs : List (String × Res × Defs) := []
  let mut all : Defs := []
  for (n, _, _) in reg.progs do
    match ← liftTermElabM (reread n) with
    | .error e => throwError "GenSoundTest: re-reading {n}: {e}"
    | .ok r =>
      -- a program run on the plan is counted as it ran: its read's terms planned, calls by key (`Reify.planRun`)
      let (ds, _, _, _, _, fs, _, _, _, _, D) ← liftTermElabM (Compile.Reify.planAsRan n r)
      all := all ++ D
      defs := defs ++ ds.map (fun (x, r) => (s!"{n}.{x}", r, D)) ++ fs.map fun o => (toString o.const, o.res, D)
  for c in (reg.calls.map (·.2.const)).eraseDups do
    if let some (_, o) := reg.calls.find? (·.2.const == c) then
      unless defs.any (·.1 == toString c) do defs := defs ++ [(toString c, o.res, all)]
  let mut ok : List String := []
  let mut noCode : List String := []
  let mut nonmono : List String := []
  -- the counted terms' largest `Tm.size`, a call one node (its body is its table entry)
  let mut big := 0
  for (x, ⟨_, _, t⟩, D) in defs do
    -- an error table represents every meaning, and `monoOK` false makes `GenHyp` false (`Tm.monoOK_iff`):
    -- in either case `gen_sound` says nothing about a run
    if !t.hasCode (Defs.hasCode D) then noCode := noCode ++ [x]
    else if t.monoOK then
      ok := ok ++ [x]
      big := max big t.size
    else nonmono := nonmono ++ [x]
  logInfo m!"{ok.length} of {defs.length} definitions of {reg.progs.size} programs have code at every node and pass \
    Tm.monoOK; the largest has {big} nodes"
  logInfo m!"{noCode.length} have an error table at some node (Tm.hasCode): {noCode}"
  logInfo m!"{nonmono.length} with code fail Tm.monoOK (a fixed point's body not positive): {nonmono}"
  for x in ["Rel.Programs.blocks.prog.r", "Rel.Programs.blocks.prog.plan", "Rel.Programs.Edit.prog.ne", "Rel.Programs.Edit.prog.column"] do
    unless ok.contains x do throwError "GenSoundTest: {x} has an error table, fails Tm.monoOK, or is no definition"

mutual
/-- Whether `Obj.key` reads `A`'s elements as values: every atom but `general`, which keys as `[]` (all tie). A
    float's key merges NaNs and `±0`, as q's equality does. -/
def keyed : Obj → Bool
  | .atom t => t != .general
  | .prod a b | .sum a b => keyed a && keyed b
  | .arr b | .set b | .nonEmpty b | .vec _ b | .bag b => keyed b
  | .one => true -- `1` has one element, so its one key reads it exactly
  | .fix F => keyedPF F -- the array of its preorder shape rows (`Lang.PF.shKey`)
/-- Whether `Lang.PF.shKey` reads a shape row of `F` as a value: where every constant of `F` is `keyed`. -/
def keyedPF : {b : Bool} → Lang.PF Obj b → Bool
  | _, .one | _, .X _ => true
  | _, .const A => keyed A
  | _, .sum f g _ | _, .prod f g _ => keyedPF f && keyedPF g
end

/-- `R`'s rows as a set of values: each row `Obj.key` of the pair (the order code q's `asc` sorts by, independent
    of row order and of the storage encoding), sorted, each once. -/
def rowsOf {A B : Obj} (R : Tab A B) : List (List Nat) :=
  ((R.toList.map fun (x, y) => (Obj.prod A B).key (x, y)).mergeSort fun a b => !decide (b < a)).eraseReps

/-! `Expand.tmE` round-trips: of the definitions with code and a keyed ok table, the smallest holding a constant, the
    smallest holding a fold and the smallest calling a generic definition (a call at objects), each rebuilt from its
    `Expr` is its term (`Tm.diffAt`) and runs (`Tm.code`) to the rows of the constant `rel_program` generated
    (`n.expanded`). -/
run_cmd do
  let reg := Expand.relRegistry.getState (← getEnv)
  let mut cands : Array (Nat × String × Res × Gen.Gv × Defs) := #[]
  for (n, _, _) in reg.progs do
    let gs ← unsafe IO.ofExcept ((← getEnv).evalConst (List (String × Gen.Gv)) (← getOptions) (n ++ `expanded))
    let r ← match ← liftTermElabM (reread n) with
      | .ok r => pure r
      | .error e => throwError "GenSoundTest: re-reading {n}: {e}"
    let (ds, _, _, _, _, _, _, _, _, _, D) ← liftTermElabM (Compile.Reify.planAsRan n r)
    for (x, v@⟨A, B, c⟩) in gs do
      if let some r@⟨_, _, t⟩ := ds.lookup x then
        if t.hasCode (Defs.hasCode D) && keyed A && keyed B && c matches .ok _ then cands := cands.push (t.size, s!"{n}.{x}", r, v, D)
  -- a constant whose payload `valsE` cannot rebuild (symbol, general, ALP) is counted, not sampled
  let (built, refused) := (cands.qsort (·.1 < ·.1)).toList.partitionMap fun (k, nm, r, v, D) =>
    match (Expand.tmE r.2.2).run' {} with | .ok e => .inl (k, nm, r, v, D, e) | .error m => .inr s!"`{nm}`: {m}"
  logInfo m!"Expand.tmE rebuilds {built.length} of {cands.size} definitions; refuses {refused.length}: {refused.take 3}"
  let has (p : Lean.Expr → Bool) (e : Lean.Expr) := (e.find? p).isSome
  let objs (i : Nat) (x : Lean.Expr) := x.getAppArgs[i]?.any fun o => !o.isAppOf ``List.nil
  -- `Tm.call`'s arity and the place of its objects `os`, read from the constructor: a count written here would match
  -- nothing once the constructor changes, and the search below would test no call
  let (callN, callOs) ← liftTermElabM do
    Meta.forallTelescope (← getConstInfoCtor ``Tm.call).type fun xs _ => do
      let some i ← xs.findIdxM? fun x => return (← x.fvarId!.getUserName) == `os
        | throwError "GenSoundTest: `Tm.call` has no argument `os`"
      return (xs.size, i)
  let wants : List (String × (Lean.Expr → Bool)) :=
    [("a constant", has fun x => x.isAppOf ``Tm.val || x.isAppOf ``Tm.uni),
     ("a fold", has fun x => x.isAppOf ``Tm.fold || x.isAppOf ``Tm.foldr),
     ("a call to a generic definition", has fun x =>
       x.isAppOfArity ``Tm.call callN && objs callOs x)]
  for (what, p) in wants do
    let some (k, nm, ⟨A, B, t⟩, ⟨A', B', c⟩, D, e) := built.find? (p ·.2.2.2.2.2)
      | throwError "GenSoundTest: no definition with code and a keyed ok table holds {what}"
    unless A == A' && B == B' do throwError "GenSoundTest: `{nm}` is re-read at other objects than it is generated at"
    let t' ← liftTermElabM do unsafe Meta.evalExpr (Tm A B) (Expand.g ``Tm #[Expand.oE A, Expand.oE B]) e
    match Expand.Tm.diffAt id toString [] ⟨A, B, t⟩ ⟨A, B, t'⟩ with
    | .ok none => pure ()
    | .ok (some d) => throwError "GenSoundTest: `{nm}` rebuilt from `Expand.tmE` is not its term: {d}"
    | .error e => throwError "GenSoundTest: comparing `{nm}` with its rebuilt term: {e}"
    -- run under its program's table, each call its entry's code (`Code.ofDefs`)
    let η ← if hw : Defs.wf D = true then pure (Code.ofDefs D hw) else
      throwError "GenSoundTest: the call table of `{nm}` is not `Defs.wf`: {Defs.wfErr D}"
    match c, (Tm.code η t').runE {} with
    | .ok T, .ok T' => unless rowsOf T == rowsOf T' do
        throwError "GenSoundTest: `{nm}` rebuilt runs to other rows than its generated constant"
    | _, .error m => throwError "GenSoundTest: `{nm}` rebuilt fails: {m}"
    | .error m, _ => throwError "GenSoundTest: `{nm}`'s generated constant fails: {m}"
    logInfo m!"{what}: `{nm}`, {k} nodes, round-trips"

/-- Two modules' registrations of the keys `j` and `k`, as `a.*` and `b.*`: each `k` calls its own module's `j`. -/
def twice (k' : Tm .long .long) : Expand.Registry :=
  let o (k c : Name) (t : Tm .long .long) : Once :=
    { key := k, const := c, gen := [], ph := [], params := [], forms := [], res := ⟨_, _, t⟩, den := .ok ⟨_, _, t⟩, tst := false, kf := false, uni := [] }
  [.call `j (o `j `a.j .id), .call `k (o `k `a.k (.call `a.j none [])),
   .call `j (o `j `b.j .id), .call `k (o `k `b.k k')].foldl Expand.Registry.add {}

-- the same body but for the name of the call's constant: one definition, read at its first constant
#guard_msgs in
run_meta do
  let f ← (twice (.call `b.j none [])).call?
  unless (f `k).map (·.const) == some `a.k do throwError "not the first registered"

/-- error: rel registry: the key `k` is held by `a.k` and by `b.k`, built by two modules neither importing the other, with different bodies: at call: its fields differ -/
#guard_msgs in
run_meta discard (twice (.call `b.k none [])).call?

-- a lifted fold (the row `foldI`) whose start and step both read the μ variable `0` is positive in it, so `monoOK`:
-- `Tm.spinePol` reads the row's `mono`, as for a row of one relation
#guard
  let x : Tm (.prod .long (.arr .long)) .long := .var 0
  let e : Tm .long (.prod .long .long) := .comp (.conv .outl) (.pair x x)
  let S : Tm (.prod (.prod .long .long) .long) (.prod .long .long) :=
    .comp (.comp .outl .outl) (.comp (.conv .outl) (.pair .outl x))
  (Tm.mu 0 "foldI" 1 (.arg (.arg (.prim foldIRow) e) S : Tm (.prod .long (.arr .long)) .long)).monoOK

/-- The placeholders of a constant built where an object `F` is stored at `.f64` (no form declares one yet), and
    twelve call objects for its variables. -/
def phF : List Rel.QAtomicType := placeholdersOf [("F", { ty := .base "F", obj := .atom .f64 })]
def σ12 : List Obj := List.replicate 12 (.arr .long)

-- `F`'s atom is none of the constant's placeholders: `F` passes through `Obj.inst` unchanged, where the global
-- `varAtoms` took it for variable 6; each placeholder is its variable's object, and `.long` stays
#guard !phF.contains .f64 ∧ phF.length + 1 = varAtoms.length
#guard (Obj.prod (.atom .f64) .long).inst phF σ12 == .prod (.atom .f64) .long
#guard (Obj.atom .f64).inst varAtoms σ12 == .arr .long
#guard phF.all fun t => (Obj.atom t).inst phF σ12 == .arr .long

end Rel.Lang.GenSoundTest
