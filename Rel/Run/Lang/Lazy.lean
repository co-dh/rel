module

public import Rel.Run.Gather

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! A relation computed now (`tab`) or on what its context already knows of its two sides (`lazy`): the
    replacement for the demand bit of `Gen.Fn`. A `tab` holds its table or the message of the op that could not
    compute it, so a kernel composition's error reaches `check` and `print`. -/

namespace Rel

/-- What a context knows of a relation's two sides: the values its domain and its range are confined to,
    `none` where a side is unconstrained. -/
structure Known (A B : Obj) where
  dom : Option ((n : USize) × Vals A n) := none
  ran : Option ((n : USize) × Vals B n) := none
  /-- The pairs the context meets the result with (`GenK.meetOn`): off them the result is never read, so a relation
      that tests a pair at a time (a comparison) tests these instead of building `dom × ran`. -/
  pairs : Option (Tab A B) := none

/-- A relation as a table, or as a function of what is `Known` of its sides; a function, not a demand bit,
    so a lazy term reads its keys from the context it runs in. -/
inductive Rel (A B : Obj) where
  | tab (t : Except String (Tab A B))
  | lazy (f : Known A B → Rel A B)
  /-- `Tab.ofBits g w o x ra y rc` not yet read back as rows: an op with a rule for a bit matrix (`GenK.meet`, `≫`)
      reads `o` as bits; any other reads the rows (`runE`). The one form a result flows up in that is not rows:
      `Known` flows down, and `tab` holds rows. -/
  | bits {n m : USize} (g w : USize) (o : Enc) (x : Vals A n) (ra : Enc) (y : Vals B m) (rc : Enc)

/-- The table `r` computes in the context `K`, or the message of the op that could not: a `lazy` one is run on
    `K` until it is a table. -/
def Rel.runE {A B : Obj} : Rel A B → Known A B → Except String (Tab A B)
  | .tab t, _ => t
  | .lazy f, K => (f K).runE K
  | .bits g w o x ra y rc, _ => Tab.ofBits g w o x ra y rc

/-- `r` run on `K` until it is no `lazy`: a `bits` kept as bits. -/
def Rel.force {A B : Obj} : Rel A B → Known A B → Rel A B
  | .lazy f, K => (f K).force K
  | r, _ => r

/-- The failures of two runs, one line each (a failing leaf with its own path to the program, `Tm.under`): `e`'s
    lines, then those of `e'` not among them, so a message is linear in the failing leaves however often a retry reran
    them. -/
def errJoin (e e' : String) : String :=
  let ls := e.splitOn "\n"
  "\n".intercalate (ls ++ (e'.splitOn "\n").filter (!ls.contains ·))

/-- `f` of two results, both computed: where both fail, both failures (`errJoin`), so one build names every
    independent failing operand, not only the first. -/
def both {α β γ : Type} (f : α → β → Except String γ) : Except String α → Except String β → Except String γ
  | .ok a, .ok b => f a b
  | .error e, .error e' => .error (errJoin e e')
  | .error e, .ok _ | .ok _, .error e => .error e

/-- `t`, computed in the order tried second after the first failed with `e`: its failure names `e`, since its own
    message alone hides why the first order could not run (a bound it passed, `crossMax`). -/
def retryE {α : Type} (e : String) (t : Except String α) : Except String α :=
  t.mapError (errJoin e)

/-- `r` with each message it fails with rewritten by `f`, what it computes unchanged: `retryE`'s message
    (`errJoin`), or the path from a failing leaf up to the program (`Tm.code`). -/
def Rel.mapErr {A B : Obj} (f : String → String) : Rel A B → Rel A B
  | .tab t => .tab (t.mapError f)
  | .lazy g => .lazy fun K => (g K).mapErr f
  | .bits g w o x ra y rc => .bits g w o x ra y rc

/-- The failures a program reports at most, one line each, then how many more: one build shows every independent
    failure without a page per retry. -/
def errMax : Nat := 20

/-- The message of the op that could not compute `r` closed (at most `errMax` failures); none where it computed. -/
def Rel.err {A B : Obj} (r : Rel A B) : Option String := match r.runE {} with
  | .error e => some (let ls := e.splitOn "\n"
      if ls.length ≤ errMax then e else "\n".intercalate (ls.take errMax) ++ s!"\nand {ls.length - errMax} more failures")
  | .ok _ => none

end Rel
