module

public import Rel.Run.Lang.Syntax

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The scope and the words of the Rel language, read by `Embed` from the tokens of a `rel_program` (§c).

    A run of letters is split at the longest prefix that is a name in scope (`Qc` is `Q` then `c`, `π₁B` is
    `π₁` then `B`), as the note writes composition by juxtaposition; a run no prefix of which is in scope is one
    name, which the elaborator reports. The descent is `partial`: it recurses on the input, never past its end. -/

namespace Rel.Lang.Parse

open Rel.Lang

structure S where
  cs : Array Char
  i : Nat := 0
  line : Nat := 1
  col : Nat := 1
  /-- The program's names in scope, with their arities: definitions so far and the parameters. -/
  known : List (String × Nat) := []
  /-- The declared objects. -/
  objs : List String := []
  /-- Every name the program defines or declares, with where ("at line 3"): a second definition of it is an
      error; a name another program gives is no clash (it is shadowed). -/
  taken : List (String × String) := []
  /-- The parametric objects `obj G(xs) = …` whose relator is not defined yet, each with its arity and line: the next
      definition of `G` is that relator, not a second definition of the name (architecture §7). -/
  relOpen : List (String × (Nat × String)) := []
  /-- The resolver (module design §2.3): a written name to another program's registered definition or object,
      by Lean's namespace and `open`s; `ns`, whether a written prefix (`csp`) is a namespace. -/
  res : String → Found := fun _ => .none
  ns : String → Bool := fun _ => false
  /-- The constants the resolver gave a name read so far, each with where the name is written and its length: the
      program's names that reach other programs, each use recorded in Lean's info tree (`Embed.define`). -/
  used : List (Lean.Name × Pos × Nat) := []
  /-- The theorems so far: a `calc` step cites them, a term may not name them (§3). -/
  thms : List String := []
  /-- Inside a parameter's type: an object may be an object variable (§e). -/
  vars : Bool := false
  /-- The object variables of the definition whose body is being read: an object there may name one (`x $ φ`, §e). -/
  ovars : List String := []
  /-- The schemas `schema S from "dir"` reads, read from disk before the program is (`Embed.diskOf`, F1): each
      directory, its columns as the program writes them, and the atoms whose objects they are at. -/
  disk : List (String × List (String × OExp) × List Rel.QAtomicType) := []
  /-- The columns `obj V from "dir" c` reads, read with `disk`: each `(dir, c)`, its atom and the stored words, distinct,
      in the atom's order. -/
  diskVals : List ((String × String) × (Rel.QAtomicType × List UInt64)) := []
  /-- The program's finite objects, each with its elements as a literal writes them, in order: what a product or
      schema generated over an object (`⟨v ∈ V ↦ e⟩`, `schema D = {c ∈ V : A}`, F1) ranges over. -/
  finHere : List (String × List String) := []
  /-- The words of the elements of an imported object, by its registry constant, read from the `Decl` the constant
      holds (`Expand.finOfConst`): an error is why that constant cannot be read; none, it is no finite object. -/
  finExt : Lean.Name → Except String (Option (List String)) := fun _ => .ok none

abbrev P := StateT S (Except Err)

instance {α : Type} : Inhabited (P α) := ⟨fun _ => .error default⟩

def pos : P Pos := do let s ← get; pure ⟨s.line, s.col⟩
def peek : P (Option Char) := do let s ← get; pure s.cs[s.i]?
-- the text is one Lean token, so no newline: Lean's tokenizer has read the lines, spaces and comments
def adv : P Unit := modify fun s => { s with i := s.i + 1, col := s.col + 1 }

def found : P String := do
  match ← peek with
  | none => pure "the end of the text"
  | some c => pure s!"'{c}'"

def expected {α : Type} (what : String) : P α := do throw ⟨← pos, s!"expected {what}, found {← found}"⟩

def isSub (c : Char) : Bool := 0x2080 ≤ c.val && c.val ≤ 0x2089
/-- A letter: Latin or Greek (`π`, `Λ`, `σ`, …). -/
def isLetter (c : Char) : Bool := c.isAlpha || (0x370 ≤ c.val && c.val ≤ 0x3FF)
/-- The superscript marks a name may end in (`L⁺`, the non-empty list functor); Lean's `ident` stops before one. -/
def isSup (c : Char) : Bool := c == '⁺'
def isIdCont (c : Char) : Bool := isLetter c || c.isDigit || isSub c || c == '\'' || isSup c
/-- An identifier character at `i`: `_` only between two others (`inf_comm`, a Mathlib law), so an infix key `_n_` still
    reads `_`, `n`, `_`. -/
def S.idAt (s : S) (i : Nat) : Bool :=
  s.cs[i]?.any isIdCont || s.cs[i]? == some '_' && i > 0 && s.cs[i - 1]?.any isIdCont && s.cs[i + 1]?.any isIdCont
/-- The characters of the grammar itself; any other non-letter is a one-character name (`⊤ ≤ ≼ ∋`). -/
def reserved : List Char :=
  ['(', ')', ',', '⟨', '⟩', '⟦', '⟧', '[', ']', '⦇', '⦈', '{', '}', '°', '*', '∼', '≜', '⊑', '=', ':', '⟶', '…', '-', '|', '.'] ++
    Bin.table.map (·.1)
def isSym (c : Char) : Bool := !(c.isWhitespace || isIdCont c || reserved.contains c)

def tok (c : Char) : P Unit := do
  if (← peek) == some c then adv else expected s!"'{c}'"

/-- The run of identifier characters at the cursor. -/
partial def run : P (List Char) := do
  let s ← get
  match s.cs[s.i]? with
  | some c => if s.idAt s.i then do adv; pure (c :: (← run)) else pure []
  | none => pure []

/-- A word, whole: an object name, an element, a number, a defined name at its definition. The sign of `-3` is
    Lean's (`Embed.wNeg`). -/
def word : P String := do
  match ← peek with
  | some c =>
    if isIdCont c then pure (String.ofList (← run))
    else if isSym c then (do adv; pure c.toString)
    else expected "a name"
  | none => expected "a name"

def builtin (n : String) : Option (Op × Nat) := (Op.table.find? (·.1 == n)).map (·.2)

/-- The key of the infix operator `n`, as its declaration `_n_(R,S)` names it (§c). -/
def infixKey (n : String) : String := s!"_{n}_"

/-- The operator `n` of an infix key `_n_`, read back by the reader that reads its declaration; none for a name. -/
def unInfix (k : String) : Option String :=
  match (do tok '_'; let n ← word; tok '_'; if (← peek).isSome then expected "the end" else pure n : P String).run'
    { cs := k.toList.toArray } with
  | .ok n => some n
  | .error _ => none

/-- The constant of the definition or object `k` (an infix key `_n_` is `n`, the infix bit kept in the registry)
    of the program `home`. -/
def constOf (home : Lean.Name) (k : String) : Lean.Name := home.str ((unInfix k).getD k)

/-- The entry of the program `home`'s declaration `d`, when it is a definition, an input (or dictionary: a run-time
    name, a definition of no parameters to the resolver, so an importer's `where` names it as any name), an object or a theorem. -/
def extOf (home : Lean.Name) : Decl → Option (String × Ext)
  | .defn _ k ps .. => some (k, { const := constOf home k, arity := ps.length, isInfix := (unInfix k).isSome })
  | .input _ k .. | .dict _ k .. => some (k, { const := home.str k })
  | .obj _ k d => some (k, { const := home.str k, obj := true, arity := match d with | .pf xs _ => xs.length | _ => 0 })
  | .«theorem» _ k .. => some (k, { const := home.str k, thm := true })
  | _ => none

/-- The parts of a written name `m.x` (`csp.AC3`, `csp.≼`), as `name` reads them: words between `.`s. -/
partial def parts (t : String) : List String :=
  match go.run' { cs := t.toList.toArray } with | .ok ps => ps | .error _ => [t]
where go : P (List String) := do
  let w ← word
  if (← peek) == some '.' then do adv; pure (w :: (← go)) else pure [w]

/-- The resolver of a text read outside any Lean scope (a test, `typesOf`): every name of the programs `homes`
    unqualified, a later one shadowing, as if each were `open`ed in order. -/
def openAll (homes : List (Lean.Name × Program)) (n : String) : Found :=
  match (homes.flatMap fun (h, prog) => (prog.filterMap (extOf h)).filter fun (k, _) => k == n || k == infixKey n).getLast? with
  | some (_, e) => .ext e
  | none => .none

end Rel.Lang.Parse
